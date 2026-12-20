'use strict';
/* ================= KONSTANTA & STATE ================= */
const W=1000,H=572,R=13,TABLE={x:72,y:72,w:856,h:428}; // area main 856x428 = 2:1 standar, border 72px seragam semua sisi
const POCKETS=[[72,72],[500,64],[928,72],[72,500],[500,508],[928,500]]; // 4 sudut di perpotongan cushion, 2 tengah simetris
const COLORS={1:'#f7c948',2:'#2456c8',3:'#d63a2f',4:'#6c3483',5:'#e67e22',6:'#1e8449',7:'#7b241c',8:'#151515',9:'#f7c948',10:'#2456c8',11:'#d63a2f',12:'#6c3483',13:'#e67e22',14:'#1e8449',15:'#7b241c'};
const canvas=document.getElementById('game');
const $=id=>document.getElementById(id);
let balls=[],mode=null; // 'bot' | 'online'
let myIndex=0,botDiff=1,peer=null,conn=null,roomCode='';
let G=null; // game state
let aimAngle=0,charging=false,chargeStart=0,power=0,spin={x:0,y:0}; // spin.y>0 follow, <0 draw; spin.x side english
let shot=null; // data tembakan berjalan
let remoteAim=null;
let started=false,nextShotSeq=0,lastShotSeq=-1,stateSeq=0,lastStateSeq=-1;
let violations=0,desyncCount=0,expectSync=false,lastLocalHash=null,lastSettledSeq=-1,pendingPeerHash=null;
let lastAimSent=0,lastPlaceSent=0;


/* ================= KEAMANAN / ANTI-CHEAT =================
   Semua pesan peer TIDAK dipercaya: whitelist tipe, validasi skema+range,
   penegakan giliran+sequence, host otoritatif untuk state, hash sinkronisasi
   untuk mendeteksi state yang dimanipulasi. Fungsi murni di bawah diuji
   terpisah (tes eksploitasi) tanpa DOM. */
/*SEC-VALIDATORS-BEGIN*/
const SEC_TABLE={x:72,y:72,w:856,h:428},SEC_R=13;
function secIsNum(v){return typeof v==='number'&&Number.isFinite(v);}
function secSanitizeName(v){
  if(typeof v!=='string')return null;
  const s=v.replace(/[<>&"'`\\]/g,'').replace(/[\u0000-\u001f\u007f]/g,'').trim().slice(0,16);
  return s||null;
}
function secInTable(x,y){
  return secIsNum(x)&&secIsNum(y)&&x>=SEC_TABLE.x+SEC_R&&x<=SEC_TABLE.x+SEC_TABLE.w-SEC_R
      &&y>=SEC_TABLE.y+SEC_R&&y<=SEC_TABLE.y+SEC_TABLE.h-SEC_R;
}
function secValidateShot(d){
  if(!d||typeof d!=='object'||Array.isArray(d))return null;
  if('balls' in d)return null; // posisi bola dari peer tidak pernah dipercaya
  if(!secIsNum(d.angle)||Math.abs(d.angle)>Math.PI*4)return null;
  if(!secIsNum(d.pw)||d.pw<0.03||d.pw>1)return null;
  if(!d.spin||typeof d.spin!=='object'||Array.isArray(d.spin))return null;
  if(!secIsNum(d.spin.x)||!secIsNum(d.spin.y))return null;
  if(Math.abs(d.spin.x)>0.85||Math.abs(d.spin.y)>0.85||Math.hypot(d.spin.x,d.spin.y)>0.9)return null;
  if(!Number.isInteger(d.seq)||d.seq<0||d.seq>100000)return null;
  let cuePos=null;
  if(d.cue!==undefined&&d.cue!==null){
    if(!d.cue||typeof d.cue!=='object'||!secInTable(d.cue.x,d.cue.y))return null;
    cuePos={x:d.cue.x,y:d.cue.y};
  }
  return{angle:d.angle,pw:d.pw,spin:{x:d.spin.x,y:d.spin.y},seq:d.seq,cue:cuePos};
}
function secValidatePlace(d){
  if(!d||typeof d!=='object'||!secInTable(d.x,d.y))return null;
  return{x:d.x,y:d.y};
}
function secValidateAim(d){
  if(!d||typeof d!=='object'||!secIsNum(d.angle)||Math.abs(d.angle)>Math.PI*4)return null;
  return d.angle;
}
function secValidateHello(d){
  if(!d||typeof d!=='object')return null;
  return{name:secSanitizeName(d.name)||'Lawan',avatar:secValidateAvatar(d.avatar)||'preset:0'};
}
function secValidateState(s){
  if(!s||typeof s!=='object'||Array.isArray(s))return null;
  if(!Array.isArray(s.balls)||s.balls.length!==16)return null;
  const seen=new Set(),balls=[];
  for(const b of s.balls){
    if(!b||typeof b!=='object'||!Number.isInteger(b.id)||b.id<0||b.id>15||seen.has(b.id))return null;
    if(!secIsNum(b.x)||!secIsNum(b.y)||Math.abs(b.x)>1200||Math.abs(b.y)>800)return null;
    if(typeof b.alive!=='boolean')return null;
    seen.add(b.id);balls.push({id:b.id,x:b.x,y:b.y,alive:b.alive});
  }
  const grpOk=g=>g===null||g==='solid'||g==='stripe';
  if(!Array.isArray(s.groups)||s.groups.length!==2||!grpOk(s.groups[0])||!grpOk(s.groups[1]))return null;
  if(s.groups[0]&&s.groups[0]===s.groups[1])return null;
  if(s.turn!==0&&s.turn!==1)return null;
  if(!(s.winner===null||s.winner===0||s.winner===1))return null;
  if(typeof s.open!=='boolean'||typeof s.ballInHand!=='boolean'||typeof s.breakShot!=='boolean')return null;
  if(!Array.isArray(s.names)||s.names.length!==2)return null;
  const names=[secSanitizeName(s.names[0]),secSanitizeName(s.names[1])];
  if(!names[0]||!names[1])return null;
  const msg=typeof s.msg==='string'?s.msg.replace(/[\u0000-\u001f\u007f]/g,'').slice(0,200):'';
  return{balls,groups:[s.groups[0],s.groups[1]],turn:s.turn,open:s.open,ballInHand:s.ballInHand,
         winner:s.winner,breakShot:s.breakShot,msg,names};
}
function secShotAllowed(ctx,senderIdx){
  return !!ctx.started&&ctx.winner===null&&!ctx.moving&&ctx.turn===senderIdx&&ctx.seq===ctx.expectedSeq;
}
function secStateHash(balls,G){
  let h=0x811c9dc5;
  const mix=str=>{for(let i=0;i<str.length;i++){h^=str.charCodeAt(i);h=Math.imul(h,0x01000193)>>>0;}};
  const sorted=[...balls].sort((a,b)=>a.id-b.id);
  for(const b of sorted)mix(b.id+':'+(b.alive?1:0)+':'+Math.round(b.x*10)+','+Math.round(b.y*10)+';');
  mix('t'+G.turn+'g'+G.groups.join('/')+'w'+G.winner+'o'+(G.open?1:0));
  return ('0000000'+h.toString(16)).slice(-8);
}
function secRateLimiter(maxPerSec){
  let hits=[];
  return now=>{hits=hits.filter(t=>now-t<1000);if(hits.length>=maxPerSec)return false;hits.push(now);return true;};
}

function secValidateAvatar(v){
  if(typeof v!=='string')return null;
  if(/^preset:[0-5]$/.test(v))return v;
  if(v.length>24000)return null;
  if(!/^data:image\/(jpeg|png|webp);base64,[A-Za-z0-9+/=]+$/.test(v))return null;
  return v;
}
function secSanitizeChat(v){
  if(typeof v!=='string')return null;
  const t=v.replace(/[\u0000-\u001f\u007f]/g,' ').replace(/\s+/g,' ').trim().slice(0,200);
  return t||null;
}
function secValidateChat(d){
  if(!d||typeof d!=='object'||Array.isArray(d))return null;
  if(typeof d.id!=='string'||!/^[a-f0-9]{16}$/.test(d.id))return null;
  const text=secSanitizeChat(d.text);if(!text)return null;
  let replyTo=null;
  if(d.replyTo!==undefined&&d.replyTo!==null){
    const r=d.replyTo;
    if(!r||typeof r!=='object'||typeof r.id!=='string'||!/^[a-f0-9]{16}$/.test(r.id))return null;
    const rn=secSanitizeName(r.name),rt=secSanitizeChat(r.text);
    if(!rn||!rt)return null;
    replyTo={id:r.id,name:rn,text:rt.slice(0,120)};
  }
  return{id:d.id,text,replyTo};
}
function secValidatePresence(d){
  if(!d||typeof d!=='object'||Array.isArray(d))return null;
  if(typeof d.id!=='string'||!/^[a-f0-9]{16}$/.test(d.id))return null;
  const name=secSanitizeName(d.name);if(!name)return null;
  if(!['lobby','room','playing','offline'].includes(d.status))return null;
  return{id:d.id,name,status:d.status};
}
function secValidateProfileMsg(d){
  if(!d||typeof d!=='object'||Array.isArray(d))return null;
  if(typeof d.id!=='string'||!/^[a-f0-9]{16}$/.test(d.id))return null;
  const name=secSanitizeName(d.name);if(!name)return null;
  return{id:d.id,name,avatar:secValidateAvatar(d.avatar)||'preset:0'};
}
function secValidateInvite(d){
  if(!d||typeof d!=='object'||Array.isArray(d))return null;
  if(typeof d.inviteId!=='string'||!/^[a-f0-9]{16}$/.test(d.inviteId))return null;
  if(typeof d.from!=='string'||!/^[a-f0-9]{16}$/.test(d.from))return null;
  const name=secSanitizeName(d.name);if(!name)return null;
  if(typeof d.roomCode!=='string'||!/^[ABCDEFGHJKMNPQRSTUVWXYZ23456789]{8}$/.test(d.roomCode))return null;
  return{inviteId:d.inviteId,from:d.from,name,avatar:secValidateAvatar(d.avatar)||'preset:0',roomCode:d.roomCode};
}
function secValidateInviteResponse(d){
  if(!d||typeof d!=='object'||Array.isArray(d))return null;
  if(typeof d.from!=='string'||!/^[a-f0-9]{16}$/.test(d.from))return null;
  const name=secSanitizeName(d.name);if(!name)return null;
  if(typeof d.accepted!=='boolean')return null;
  const reason=['','busy','declined','timeout'].includes(d.reason)?d.reason:'';
  return{from:d.from,name,accepted:d.accepted,reason};
}
// bidik relatif: seret untuk memutar, tap tidak mengubah arah.
// dx,dy = delta gerakan layar (px). Portrait terotasi: sumbu efektif bertukar.
function secAimDeltaAngle(dx,dy,portrait){
  const eff=portrait?dy:dx;
  return eff*0.0032;
}
/*SEC-VALIDATORS-END*/

function rack(){
  balls=[{id:0,x:286,y:286,vx:0,vy:0,px:286,py:286,alive:true}];
  const order=[1,9,2,8,10,3,11,4,14,5,13,6,15,7,12];
  let i=0;const ax=714,ay=286,dx=R*2*0.87,dy=R*2+0.6;
  for(let col=0;col<5;col++)for(let row=0;row<=col;row++){
    const id=order[i++],x=ax+col*dx,y=ay+(row-col/2)*dy;
    balls.push({id,x,y,vx:0,vy:0,px:x,py:y,alive:true});
  }
}
function newGame(names){
  rack();
  G={names,groups:[null,null],turn:0,open:true,ballInHand:false,winner:null,breakShot:true,msg:''};
  shot=null;nextShotSeq=0;lastShotSeq=-1;lastSettledSeq=-1;expectSync=false;lastLocalHash=null;pendingPeerHash=null;
  updateHUD();
}
const cue=()=>balls[0];
const groupOf=id=>id===0?'cue':id===8?'eight':(id<8?'solid':'stripe');
const remaining=g=>balls.filter(b=>b.alive&&groupOf(b.id)===g).length;
function cleared(p){const g=G.groups[p];return g&&remaining(g)===0;}

/* ================= FISIKA: fixed timestep + interpolasi =================
   - dt tetap 1/240 dtk, akumulator, render interpolasi prev->curr (smooth 60fps+)
   - anti-tunneling: substep kecil, bola tercepat 1500px/s bergerak 6.25px/substep < R
   - tabrakan bola-bola elastis (momentum+energi kekal, restitusi 0.96)
   - gesekan rolling: deselerasi konstan + drag kecil; cushion restitusi 0.78
   - spin: follow/draw = akselerasi searah tembakan awal yg meluruh, bekerja
     terutama setelah kontak; side english = kurva lateral kecil + efek cushion */
const DT=1/240,REST_BALL=0.96,REST_CUSH=0.78,ROLL_DECEL=150,DRAG=0.12,STOP_V=6;
let acc=0,lastT=performance.now(),simTime=0;
function anyMoving(){return balls.some(b=>b.alive&&(b.vx||b.vy));}
function physicsStep(dt){
  simTime+=dt;
  for(const b of balls){
    if(!b.alive)continue;
    b.px=b.x;b.py=b.y;
    if(b.id===0&&shot&&shot.spinActive){
      const decay=Math.exp(-(simTime-shot.t0)*0.9)*(shot.firstContact!==null?1:0.22);
      // follow/draw
      b.vx+=shot.dirx*shot.spinY*520*decay*dt;
      b.vy+=shot.diry*shot.spinY*520*decay*dt;
      // side english: gaya lateral kecil (kurva)
      b.vx+=-shot.diry*shot.spinX*330*(decay/(shot.firstContact!==null?1:0.22))*dt;
      b.vy+= shot.dirx*shot.spinX*330*(decay/(shot.firstContact!==null?1:0.22))*dt;
    }
    b.x+=b.vx*dt;b.y+=b.vy*dt;
    // gesekan rolling
    let sp=Math.hypot(b.vx,b.vy);
    if(sp>0){
      let ns=Math.max(0,sp-ROLL_DECEL*dt-sp*DRAG*dt);
      if(ns<STOP_V&&sp<40&&!(b.id===0&&shot&&Math.abs(shot.spinY)>0.25&&simTime-shot.t0<1.6))ns=0;
      if(sp>0){b.vx*=ns/sp;b.vy*=ns/sp;}
    }
    // pocket
    for(const [qx,qy] of POCKETS){
      const d=Math.hypot(b.x-qx,b.y-qy);
      if(d<25){pocketBall(b);break;}
    }
    if(!b.alive)continue;
    // cushion (dengan celah pocket)
    const nearPocket=POCKETS.some(([qx,qy])=>Math.hypot(b.x-qx,b.y-qy)<40);
    if(!nearPocket){
      if(b.x<TABLE.x+R){b.x=TABLE.x+R;if(b.vx<0){b.vx=-b.vx*REST_CUSH;applyEnglish(b,'x');railHit(b);}}
      if(b.x>TABLE.x+TABLE.w-R){b.x=TABLE.x+TABLE.w-R;if(b.vx>0){b.vx=-b.vx*REST_CUSH;applyEnglish(b,'x');railHit(b);}}
      if(b.y<TABLE.y+R){b.y=TABLE.y+R;if(b.vy<0){b.vy=-b.vy*REST_CUSH;applyEnglish(b,'y');railHit(b);}}
      if(b.y>TABLE.y+TABLE.h-R){b.y=TABLE.y+TABLE.h-R;if(b.vy>0){b.vy=-b.vy*REST_CUSH;applyEnglish(b,'y');railHit(b);}}
    } else { // tetap di dalam meja dekat pocket
      b.x=Math.max(TABLE.x-6,Math.min(TABLE.x+TABLE.w+6,b.x));
      b.y=Math.max(TABLE.y-6,Math.min(TABLE.y+TABLE.h+6,b.y));
    }
  }
  // tabrakan bola-bola elastis
  for(let i=0;i<balls.length;i++)for(let j=i+1;j<balls.length;j++){
    const a=balls[i],b=balls[j];
    if(!a.alive||!b.alive)continue;
    let dx=b.x-a.x,dy=b.y-a.y,d2=dx*dx+dy*dy,min=2*R;
    if(d2>=min*min||d2===0)continue;
    const d=Math.sqrt(d2),nx=dx/d,ny=dy/d,overlap=(min-d)/2;
    a.x-=nx*overlap;a.y-=ny*overlap;b.x+=nx*overlap;b.y+=ny*overlap;
    const rvx=b.vx-a.vx,rvy=b.vy-a.vy,vn=rvx*nx+rvy*ny;
    if(vn>=0)continue;
    const imp=-(1+REST_BALL)*vn/2; // massa sama
    a.vx-=imp*nx;a.vy-=imp*ny;b.vx+=imp*nx;b.vy+=imp*ny;
    if(shot){
      if(shot.firstContact===null&&(a.id===0||b.id===0))shot.firstContact=a.id===0?b.id:a.id;
      playClick(Math.min(1,Math.abs(vn)/700));
    }
  }
}
function applyEnglish(b,axis){
  if(b.id!==0||!shot)return;
  // side english mengubah pantulan cushion secara nyata
  const e=shot.spinX*430*Math.exp(-(simTime-shot.t0)*1.2);
  if(axis==='x')b.vy+=e;else b.vx+=e;
}
function railHit(b){if(shot&&shot.firstContact!==null)shot.railAfter=true;playClick(0.15);}
function pocketBall(b){
  const px=b.x,py=b.y;
  b.alive=false;b.vx=b.vy=0;
  spawnBurst(px,py,b.id===8?70:42,b.id===8?0xe63946:0xf4b942);fxBurst(px,py);
  if(b.id!==0)fxWord(b.id===8?'FINISH!':'BANG!',px,py-46,b.id===8?46:38,b.id===8?'#ff8fab':'#ffe9bd');
  if(shot){shot.pocketed.push(b.id);if(b.id===0)shot.scratch=true;}
  if(G)updateHUD();
  playPocket();
}

/* ================= ATURAN ================= */
function shoot(angle,pw,sp){
  if(!G||G.winner!==null||anyMoving())return;
  const speed=180+pw*1320;
  cue().vx=Math.cos(angle)*speed;cue().vy=Math.sin(angle)*speed;
  shot={player:G.turn,firstContact:null,pocketed:[],scratch:false,railAfter:false,
        dirx:Math.cos(angle),diry:Math.sin(angle),spinX:sp.x,spinY:sp.y,spinActive:true,t0:simTime,
        wasBreak:G.breakShot,wasOpen:G.open,clearedBefore:cleared(G.turn)};
  G.ballInHand=false;remoteAim=null;lastShotSeq=nextShotSeq;nextShotSeq++;updateHUD();
  if(pw>0.72)fxSpeedLines(700);
  if(shot.wasBreak&&pw>0.55)fxWord('DON!',cue().x+230,cue().y-90,58,'#f4b942');
}
function settleShot(){
  const s=shot;shot=null;if(!s||!G)return;
  const p=s.player,opp=1-p;
  const pocketed=s.pocketed.filter(id=>id!==0);
  const eight=pocketed.includes(8);
  // --- foul dinilai dari keadaan SEBELUM tembakan ini ---
  let foul=null;
  if(s.scratch)foul='Scratch! Bola putih masuk.';
  else if(s.firstContact===null)foul='Tidak kena bola apa pun.';
  else{
    const fc=groupOf(s.firstContact);
    if(s.wasOpen){ if(fc==='eight'&&!s.wasBreak)foul='Kontak pertama bola 8 saat meja terbuka.'; }
    else if(G.groups[p]){
      const legal=s.clearedBefore?fc==='eight':fc===G.groups[p];
      if(!legal)foul='Kontak pertama salah bola.';
    }
  }
  if(!foul&&pocketed.length===0&&!s.railAfter&&!s.wasBreak)foul='Tidak ada bola kena rel setelah kontak.';
  // --- bola 8: menang hanya bila grup sudah habis SEBELUM tembakan dan tanpa foul ---
  if(eight){
    const win=s.clearedBefore&&!foul;
    G.winner=win?p:opp;
    G.msg=win?`${G.names[p]} memasukkan bola 8 — menang!`
      :s.clearedBefore?`Foul saat bola 8 (${foul}) — ${G.names[opp]} menang!`
      :`${G.names[p]} memasukkan bola 8 sebelum grupnya habis — ${G.names[opp]} menang!`;
    G.breakShot=false;
    finishGame();afterSettleSync();return;
  }
  // --- meja terbuka: bola pertama yang masuk SECARA SAH (bukan break, tanpa foul)
  //     menentukan grup penembak; lawan otomatis grup satunya ---
  let assigned=null;
  if(G.open&&!s.wasBreak&&!foul){
    const first=pocketed.find(id=>id!==8);
    if(first!==undefined){
      G.groups[p]=groupOf(first);
      G.groups[opp]=G.groups[p]==='solid'?'stripe':'solid';
      G.open=false;assigned=G.groups[p];
    }
  }
  const ownPocketed=G.open?pocketed.length>0:pocketed.some(id=>groupOf(id)===G.groups[p]);
  G.breakShot=false;
  if(foul){
    G.turn=opp;G.ballInHand=true;respawnCue();
    G.msg=`Foul: ${foul} ${G.names[opp]} ball-in-hand.`;
  }else if(ownPocketed){
    G.msg=assigned
      ?`${G.names[p]} dapat ${assigned==='solid'?'Solid (1–7)':'Stripe (9–15)'}! Masuk, giliran lagi.`
      :cleared(p)?`${G.names[p]} masuk! Grup habis — target bola 8.`
      :`${G.names[p]} masuk! Giliran lagi.`;
  }else{
    G.turn=opp;G.msg=`Giliran ${G.names[opp]}.`;
  }
  updateHUD();afterSettleSync();
  maybeBot();
}
function respawnCue(){
  const c=cue();c.alive=true;c.vx=c.vy=0;
  let x=286,y=286;
  outer:for(let dx=0;dx<300;dx+=14)for(const dy of[0,-30,30,-60,60]){
    x=286+dx;y=286+dy;
    if(!balls.some(b=>b.alive&&b.id!==0&&Math.hypot(b.x-x,b.y-y)<2*R+2))break outer;
  }
  c.x=c.px=x;c.y=c.py=y;
}
function finishGame(){
  updateHUD();
  $('winTitle').textContent=(mode==='bot'&&G.winner===1)?'Bot Menang':G.names[G.winner]+' Menang!';
  $('winMsg').textContent=G.msg;
  showCard('gameover');
}

/* ================= BOT AI ================= */
function botThink(){
  const p=G.turn,g=G.groups[p];
  let targets=balls.filter(b=>b.alive&&b.id!==0&&(G.open||cleared(p)?(cleared(p)?b.id===8:b.id!==8):groupOf(b.id)===g));
  if(!targets.length)targets=balls.filter(b=>b.alive&&b.id!==0);
  const c=cue();let best=null;
  const clearPath=(x1,y1,x2,y2,ignore)=>{
    for(const b of balls){if(!b.alive||ignore.includes(b.id))continue;
      const dx=x2-x1,dy=y2-y1,L2=dx*dx+dy*dy;let t=L2?((b.x-x1)*dx+(b.y-y1)*dy)/L2:0;t=Math.max(0,Math.min(1,t));
      if(Math.hypot(b.x-(x1+t*dx),b.y-(y1+t*dy))<2*R-2)return false;}
    return true;
  };
  for(const t of targets)for(const [qx,qy] of POCKETS){
    const dBP=Math.hypot(qx-t.x,qy-t.y),ux=(qx-t.x)/dBP,uy=(qy-t.y)/dBP;
    const gx=t.x-ux*2*R,gy=t.y-uy*2*R;
    if(gx<TABLE.x+R||gx>TABLE.x+TABLE.w-R||gy<TABLE.y+R||gy>TABLE.y+TABLE.h-R)continue;
    const dCG=Math.hypot(gx-c.x,gy-c.y);
    const cut=Math.acos(Math.max(-1,Math.min(1,((gx-c.x)*ux+(gy-c.y)*uy)/dCG)));
    if(cut>1.25)continue;
    if(!clearPath(c.x,c.y,gx,gy,[0,t.id]))continue;
    if(!clearPath(t.x,t.y,qx,qy,[0,t.id]))continue;
    const score=dCG+dBP+cut*420;
    if(!best||score<best.score)best={score,angle:Math.atan2(gy-c.y,gx-c.x),dist:dCG+dBP};
  }
  let angle,pw;
  if(best){angle=best.angle;pw=Math.min(0.92,0.28+best.dist/1500);}
  else{
    const t=targets.sort((a,b)=>Math.hypot(a.x-c.x,a.y-c.y)-Math.hypot(b.x-c.x,b.y-c.y))[0];
    angle=Math.atan2(t.y-c.y,t.x-c.x);pw=0.45;
  }
  const err=[0.035,0.016,0.006][botDiff];
  angle+=(Math.random()*2-1)*err;
  pw=Math.max(0.15,Math.min(1,pw+(Math.random()*2-1)*0.06));
  return{angle,pw};
}
function maybeBot(){
  if(mode!=='bot'||!G||G.winner!==null||G.turn!==1)return;
  setTimeout(()=>{if(mode!=='bot'||G.turn!==1||anyMoving())return;
    const s=botThink();aimAngle=s.angle;
    setTimeout(()=>{if(mode==='bot'&&G.turn===1&&!anyMoving())shoot(s.angle,s.pw,{x:0,y:0.2});},450);
  },650);
}

/* ================= ONLINE (PeerJS P2P) =================
   Model kepercayaan: host otoritatif untuk state resmi. Guest tidak pernah
   boleh mengirim state; host memvalidasi tembakan guest terhadap state
   resminya sendiri (posisi bola dari guest diabaikan/ditolak). Guest
   memvalidasi host sejauh mungkin: skema, giliran, sequence, dan hash
   hasil simulasi lokalnya sendiri vs state host. */
function serialize(){
  return{balls:balls.map(b=>({id:b.id,x:b.x,y:b.y,alive:b.alive})),
    groups:G.groups,turn:G.turn,open:G.open,ballInHand:G.ballInHand,winner:G.winner,breakShot:G.breakShot,msg:G.msg,names:G.names};
}
function applyState(s){
  for(const sb of s.balls){const b=balls.find(x=>x.id===sb.id);if(b){b.x=b.px=sb.x;b.y=b.py=sb.y;b.vx=b.vy=0;b.alive=sb.alive;}}
  Object.assign(G,{groups:s.groups,turn:s.turn,open:s.open,ballInHand:s.ballInHand,winner:s.winner,breakShot:s.breakShot,msg:s.msg,names:s.names});
  shot=null;expectSync=false;updateHUD();
  if(G.winner!==null)finishGame();
}
function syncState(){ // hanya host yang boleh mengirim state resmi
  if(mode==='online'&&myIndex===0&&conn&&conn.open)
    conn.send({t:'state',seq:++stateSeq,s:serialize(),h:secStateHash(balls,G)});
}
function afterSettleSync(){
  if(mode!=='online'||!conn||!conn.open)return;
  lastSettledSeq=lastShotSeq;lastLocalHash=secStateHash(balls,G);
  if(myIndex===0){
    if(pendingPeerHash&&pendingPeerHash.seq===lastSettledSeq){
      if(pendingPeerHash.h!==lastLocalHash){desyncCount++;toast('State lawan tidak sinkron — disinkronkan ulang dari host');}
      pendingPeerHash=null;
    }
    syncState();
  }else{
    expectSync=true;
    conn.send({t:'hash',seq:lastSettledSeq,h:lastLocalHash});
  }
}
function cueOverlap(x,y){
  return balls.some(b=>b.alive&&b.id!==0&&Math.hypot(b.x-x,b.y-y)<2*R-0.5);
}
function setupConn(c,role){ // role = peran saya: 'host' | 'guest'
  conn=c;violations=0;
  const senderIdx=role==='host'?1:0;
  const limitAll=secRateLimiter(80),limitAim=secRateLimiter(35),limitPlace=secRateLimiter(35);
  const reject=()=>{
    violations++;
    if(violations>30){toast('Lawan mengirim data tidak valid berulang — koneksi ditutup');try{c.close();}catch(e){}}
  };
  if(role==='host'){
    setTimeout(()=>{if(conn===c&&!started){try{c.close();}catch(e){}}},20000);
  }
  c.on('data',d=>{
    // --- gerbang umum: bentuk, ukuran, rate ---
    if(!d||typeof d!=='object'||Array.isArray(d)||typeof d.t!=='string')return reject();
    let size=0;try{size=JSON.stringify(d).length;}catch(e){return reject();}
    if(size>16384)return reject();
    if(!limitAll(Date.now()))return; // spam: buang diam-diam
    switch(d.t){
      case 'hello':{ // hanya host, hanya sekali, sebelum mulai
        if(role!=='host'||started)return reject();
        const v=secValidateHello(d);if(!v)return reject();
        started=true;G.names[1]=v.name;playerAvatars[1]=v.avatar;hideOverlay();updateHUD();toast(v.name+' bergabung!');
        chatSystem(v.name+' bergabung ke room.');
        c.send({t:'start',seq:++stateSeq,s:serialize(),h:secStateHash(balls,G),
          hostAvatar:profile?profile.avatar:'preset:0'});
        presencePublish();
        break;}
      case 'start':{ // hanya guest, hanya sekali
        if(role!=='guest'||started)return reject();
        const s=secValidateState(d.s);if(!s||!Number.isInteger(d.seq))return reject();
        started=true;lastStateSeq=d.seq;
        playerAvatars[0]=secValidateAvatar(d.hostAvatar)||'preset:0';
        applyState(s);hideOverlay();
        toast('Terhubung! Giliran '+G.names[G.turn]);
        chatSystem('Terhubung dengan '+G.names[0]+'. Selamat main!');
        presencePublish();
        break;}
      case 'shot':{
        const v=secValidateShot(d);if(!v)return reject();
        const ok=secShotAllowed({started,winner:G?G.winner:0,moving:anyMoving(),
          turn:G?G.turn:-1,seq:v.seq,expectedSeq:nextShotSeq},senderIdx);
        if(!ok)return reject();
        if(G.ballInHand){
          const cp=v.cue||{x:cue().x,y:cue().y};
          if(!secInTable(cp.x,cp.y)||cueOverlap(cp.x,cp.y)){reject();if(role==='host')syncState();return;}
          const cu=cue();cu.alive=true;cu.x=cu.px=cp.x;cu.y=cu.py=cp.y;cu.vx=cu.vy=0;
        }else if(v.cue)return reject(); // posisi cue hanya saat ball-in-hand
        shoot(v.angle,v.pw,v.spin);
        break;}
      case 'state':{ // hanya guest menerima, hanya dari host, sequence naik
        if(role!=='guest'||!started)return reject();
        if(!Number.isInteger(d.seq)||d.seq<=lastStateSeq)return reject();
        const s=secValidateState(d.s);if(!s)return reject();
        if(expectSync&&typeof d.h==='string'&&lastLocalHash&&d.h!==lastLocalHash){
          desyncCount++;
          if(desyncCount>=2)toast('Peringatan: state host tidak cocok dengan simulasi lokalmu');
        }
        lastStateSeq=d.seq;applyState(s);
        break;}
      case 'hash':{ // hanya host menerima hash guest
        if(role!=='host'||!started)return reject();
        if(!Number.isInteger(d.seq)||typeof d.h!=='string'||!/^[0-9a-f]{8}$/.test(d.h))return reject();
        if(lastSettledSeq===d.seq&&lastLocalHash){
          if(d.h!==lastLocalHash){desyncCount++;toast('State lawan tidak sinkron — disinkronkan ulang dari host');syncState();}
        }else pendingPeerHash={seq:d.seq,h:d.h};
        break;}
      case 'aim':{
        if(!started||!G||G.turn!==senderIdx||anyMoving())return;
        if(!limitAim(Date.now()))return;
        const a=secValidateAim(d);if(a===null)return reject();
        remoteAim=a;
        break;}
      case 'place':{
        if(!started||!G||G.turn!==senderIdx||!G.ballInHand||anyMoving())return reject();
        if(!limitPlace(Date.now()))return;
        const p=secValidatePlace(d);if(!p)return reject();
        const cu=cue();cu.x=cu.px=p.x;cu.y=cu.py=p.y;
        break;}
      case 'chat':{
        if(!started)return reject();
        receiveChat(d,G?G.names[senderIdx]:'Lawan',playerAvatars[senderIdx]);
        break;}
      case 'rematch':{ // hanya setelah game selesai
        if(!started||!G||G.winner===null)return reject();
        newGame(G.names);hideOverlay();
        break;}
      default:return reject();
    }
  });
  c.on('close',()=>{if(conn===c){started=false;toast('Lawan terputus');}});
  c.on('error',()=>toast('Koneksi bermasalah'));
}
function makeCode(){
  const ch='ABCDEFGHJKMNPQRSTUVWXYZ23456789'; // 31 simbol, tanpa 0/O/1/I/L
  const buf=new Uint32Array(8);crypto.getRandomValues(buf);
  let s='';for(let i=0;i<8;i++)s+=ch[buf[i]%ch.length];
  return s; // 31^8 ≈ 8,5e11 kombinasi, CSPRNG
}
function createRoom(){
  cleanupPeer();mode='online';myIndex=0;started=false;roomCode=makeCode();
  playerAvatars=[profile?profile.avatar:'preset:0',null];chatReset();
  newGame([myName(),'Menunggu…']);
  peer=new Peer('izka8ball-'+roomCode,{debug:0});
  peer.on('open',()=>{$('codeBig').textContent=roomCode;showCard('waiting');presencePublish();
    if(inviteTargetAfterRoom){const t=inviteTargetAfterRoom;inviteTargetAfterRoom=null;sendInvite(t);
      toast('Undangan dikirim ke '+t.name);}});
  peer.on('connection',c=>{
    if(conn){try{c.close();}catch(e){}return;} // room penuh: peer ketiga ditolak
    setupConn(c,'host');
  });
  peer.on('error',e=>{$('lobbyMsg').textContent='Gagal buat room: '+e.type;showCard('lobby');});
}
function joinRoom(){
  const code=$('codeIn').value.trim().toUpperCase();
  if(!/^[ABCDEFGHJKMNPQRSTUVWXYZ23456789]{8}$/.test(code)){$('lobbyMsg').textContent='Invite code harus 8 karakter.';return;}
  cleanupPeer();mode='online';myIndex=1;started=false;roomCode=code;
  playerAvatars=[null,profile?profile.avatar:'preset:0'];chatReset();
  newGame(['Host',myName()]);presencePublish();
  peer=new Peer(undefined,{debug:0});
  peer.on('connection',c=>{try{c.close();}catch(e){}}); // guest tidak menerima koneksi masuk
  peer.on('open',()=>{
    const c=peer.connect('izka8ball-'+code,{reliable:true});
    setupConn(c,'guest');
    c.on('open',()=>{c.send({t:'hello',name:myName(),avatar:profile?profile.avatar:'preset:0'});$('lobbyMsg').textContent='Terhubung, menunggu host…';});
  });
  peer.on('error',e=>{$('lobbyMsg').textContent='Gagal gabung: '+(e.type==='peer-unavailable'?'room tidak ditemukan':e.type);});
}
function cleanupPeer(){try{conn&&conn.close();}catch(e){}try{peer&&peer.destroy();}catch(e){}conn=null;peer=null;started=false;if(typeof presencePublish==='function')setTimeout(presencePublish,50);}
const myName=()=>(profile&&profile.name)||secSanitizeName($('nameIn').value)||'Pemain';

/* ================= INPUT =================
   Anti-jank: pointermove bisa ~120 event/detik di HP. Jalur drag bidik
   relatif TIDAK boleh menyentuh layout (getBoundingClientRect/matchMedia)
   atau mengalokasi objek Three.js per event — cukup akumulasi dx/dy lalu
   terapkan sekali per frame (rAF). Rect + status portrait di-cache dan
   di-invalidate saat resize/rotasi/fullscreen (fitCanvas/fitViewport);
   objek raycast dipakai ulang. */
const portraitMQ=window.matchMedia('(orientation:portrait) and (max-width:900px)');
let cachedRect=null;
function invalidateInputCache(){cachedRect=null;}
if(portraitMQ.addEventListener)portraitMQ.addEventListener('change',invalidateInputCache);
const _raycaster=(typeof THREE!=='undefined')?new THREE.Raycaster():null;
const _feltPlane=(typeof THREE!=='undefined')?new THREE.Plane(new THREE.Vector3(0,1,0),0):null;
const _hitPoint=(typeof THREE!=='undefined')?new THREE.Vector3():null;
const _ndc={x:0,y:0};
function canvasPos(e){
  if(!cachedRect)cachedRect=canvas.getBoundingClientRect();
  const r=cachedRect;
  let nx,ny;
  if(portraitMQ.matches){nx=((e.clientY-r.top)/r.height)*2-1;ny=-(((r.right-e.clientX)/r.width)*2-1);}
  else{nx=((e.clientX-r.left)/r.width)*2-1;ny=-(((e.clientY-r.top)/r.height)*2-1);}
  if(camera&&_raycaster){
    _ndc.x=nx;_ndc.y=ny;
    _raycaster.setFromCamera(_ndc,camera);
    if(_raycaster.ray.intersectPlane(_feltPlane,_hitPoint))return{x:_hitPoint.x/S+500,y:_hitPoint.z/S+286};
  }
  return{x:(nx+1)/2*W,y:(1-ny)/2*H};
}
const myTurn=()=>G&&G.winner===null&&!anyMoving()&&(mode==='bot'?G.turn===0:G.turn===myIndex);
let draggingCue=false,aimDrag=null;
function sendAimThrottled(){
  const nowA=Date.now();
  if(mode==='online'&&conn&&conn.open&&nowA-lastAimSent>33){lastAimSent=nowA;conn.send({t:'aim',angle:aimAngle});}
}
canvas.addEventListener('pointerdown',e=>{
  initAudio();
  if(!myTurn()||charging)return;
  const p=canvasPos(e),c=cue();
  if(G.ballInHand&&Math.hypot(p.x-c.x,p.y-c.y)<46){draggingCue=true;return;}
  // mulai seret bidik relatif: tap biasa TIDAK mengubah arah
  aimDrag={id:e.pointerId,lastX:e.clientX,lastY:e.clientY,moved:0,pdx:0,pdy:0};
  try{canvas.setPointerCapture(e.pointerId);}catch(err){}
});
// Coalesce pointermove ke satu penerapan per frame: event hanya mencatat
// delta/koordinat terakhir (tanpa layout, tanpa alokasi), flushInput()
// menerapkannya di rAF — atau segera saat pointerup/charge supaya tidak
// ada gerakan yang hilang.
let inputRaf=0,pendingPlace=null,pendingMouseAim=null;
function scheduleInputFlush(){
  if(!inputRaf)inputRaf=requestAnimationFrame(()=>{inputRaf=0;flushInput();});
}
function flushInput(){
  if(aimDrag&&(aimDrag.pdx||aimDrag.pdy)){
    aimAngle+=secAimDeltaAngle(aimDrag.pdx,aimDrag.pdy,portraitMQ.matches);
    aimDrag.pdx=0;aimDrag.pdy=0;
    sendAimThrottled();
  }
  if(pendingPlace&&G&&G.ballInHand&&draggingCue){
    const p=canvasPos(pendingPlace),c=cue();
    c.x=c.px=Math.max(TABLE.x+R,Math.min(TABLE.x+TABLE.w-R,p.x));
    c.y=c.py=Math.max(TABLE.y+R,Math.min(TABLE.y+TABLE.h-R,p.y));
    const nowP=Date.now();
    if(mode==='online'&&conn&&conn.open&&nowP-lastPlaceSent>33){lastPlaceSent=nowP;conn.send({t:'place',x:c.x,y:c.y});}
  }
  pendingPlace=null;
  if(pendingMouseAim&&myTurn()&&!charging){
    const p=canvasPos(pendingMouseAim),c=cue();
    aimAngle=Math.atan2(p.y-c.y,p.x-c.x);
    sendAimThrottled();
  }
  pendingMouseAim=null;
}
canvas.addEventListener('pointermove',e=>{
  if(!myTurn()||charging)return;
  // 1) drag bidik relatif: jalur terpanas — hanya delta, nol layout/alokasi
  if(aimDrag&&e.pointerId===aimDrag.id&&e.buttons){
    const dx=e.clientX-aimDrag.lastX,dy=e.clientY-aimDrag.lastY;
    aimDrag.lastX=e.clientX;aimDrag.lastY=e.clientY;
    aimDrag.moved+=Math.abs(dx)+Math.abs(dy);
    aimDrag.pdx+=dx;aimDrag.pdy+=dy;
    scheduleInputFlush();
    return;
  }
  // 2) geser bola putih (ball-in-hand): simpan koordinat terakhir saja
  if(G.ballInHand&&draggingCue){
    pendingPlace={clientX:e.clientX,clientY:e.clientY};
    scheduleInputFlush();
    return;
  }
  // 3) mouse desktop tanpa tombol: bidik mengikuti kursor (bukan tap sentuh)
  if(e.pointerType==='mouse'&&!e.buttons){
    pendingMouseAim={clientX:e.clientX,clientY:e.clientY};
    scheduleInputFlush();
  }
});
window.addEventListener('pointerup',()=>{flushInput();draggingCue=false;aimDrag=null;});
window.addEventListener('pointercancel',()=>{flushInput();draggingCue=false;aimDrag=null;});
document.addEventListener('keydown',e=>{
  if(e.target&&/INPUT|SELECT|TEXTAREA/.test(e.target.tagName))return;
  if(!myTurn())return;
  if(e.key==='ArrowLeft'){aimAngle-=0.004;sendAimThrottled();}
  if(e.key==='ArrowRight'){aimAngle+=0.004;sendAimThrottled();}
  if(e.key===' '&&!charging){e.preventDefault();startCharge();}
});
document.addEventListener('keyup',e=>{if(e.key===' ')releaseCharge();});
function startCharge(){flushInput();if(!myTurn()||charging)return;initAudio();charging=true;chargeStart=performance.now();sb.classList.add('charging');}
function releaseCharge(){
  if(!charging)return;charging=false;sb.classList.remove('charging');$('powerWrap').classList.remove('full');
  const pw=Math.max(0.06,power);power=0;$('powerFill').style.height='0%';
  if(!myTurn())return;
  if(G.ballInHand&&cueOverlap(cue().x,cue().y)){toast('Bola putih menempel bola lain — geser dulu');return;}
  if(mode==='online'&&conn&&conn.open)
    conn.send({t:'shot',seq:nextShotSeq,angle:aimAngle,pw,spin:{...spin},
      cue:G.ballInHand?{x:cue().x,y:cue().y}:null});
  shoot(aimAngle,pw,{...spin});
}
const sb=$('shootBtn');
sb.addEventListener('pointerdown',e=>{e.preventDefault();sb.setPointerCapture(e.pointerId);startCharge();});
sb.addEventListener('pointerup',releaseCharge);
sb.addEventListener('pointercancel',releaseCharge);
// spin pad
const pad=$('spinPad');
function setSpin(e){
  const r=pad.getBoundingClientRect();
  let x=((e.clientX-r.left)/r.width)*2-1,y=-(((e.clientY-r.top)/r.height)*2-1);
  const m=Math.hypot(x,y);if(m>0.85){x*=0.85/m;y*=0.85/m;}
  spin={x,y};
  $('spinDot').style.left=(50+x*42)+'%';$('spinDot').style.top=(50-y*42)+'%';
}
pad.addEventListener('pointerdown',e=>{pad.setPointerCapture(e.pointerId);setSpin(e);});
pad.addEventListener('pointermove',e=>{if(e.buttons)setSpin(e);});

/* ================= AUDIO ================= */
let AC=null;
function initAudio(){if(!AC){try{AC=new(window.AudioContext||window.webkitAudioContext)();}catch(e){}}if(AC&&AC.state==='suspended')AC.resume();}
let lastClick=0;
function playClick(v){
  if(!AC||v<0.03)return;const now=performance.now();if(now-lastClick<35)return;lastClick=now;
  const o=AC.createOscillator(),g=AC.createGain();
  o.frequency.value=1800+Math.random()*600;g.gain.setValueAtTime(v*0.25,AC.currentTime);
  g.gain.exponentialRampToValueAtTime(0.001,AC.currentTime+0.05);
  o.connect(g).connect(AC.destination);o.start();o.stop(AC.currentTime+0.06);
}
function playPocket(){if(!AC)return;const o=AC.createOscillator(),g=AC.createGain();o.frequency.setValueAtTime(320,AC.currentTime);o.frequency.exponentialRampToValueAtTime(90,AC.currentTime+0.18);g.gain.setValueAtTime(0.3,AC.currentTime);g.gain.exponentialRampToValueAtTime(0.001,AC.currentTime+0.2);o.connect(g).connect(AC.destination);o.start();o.stop(AC.currentTime+0.22);}

/* ================= RENDER 3D ANIME (Three.js, cel-shading) =================
   POV: anime pool hall orisinal — felt hijau turnamen, walnut, brass,
   outline tinta di bola, lampu gantung, halftone backdrop.
   Fisika tetap 2D fixed-timestep; 3D hanya membaca posisi terinterpolasi. */
const S=0.01; // px game -> unit dunia
const wx=x=>(x-500)*S, wz=y=>(y-286)*S;
let renderer=null,scene=null,camera=null,ballMeshes={},cueStick=null,aimLine=null,ghostRing=null,chargeRing=null;
let sparkles=[],particles=null,particleData=[];
let quality={pr:Math.min(2,window.devicePixelRatio||1),shadow:true};
let frameEMA=16,frameCount=0;

function gradientMap(steps){
  const c=document.createElement('canvas');c.width=steps;c.height=1;
  const g=c.getContext('2d');
  for(let i=0;i<steps;i++){const v=Math.round(90+165*i/(steps-1));g.fillStyle=`rgb(${v},${v},${v})`;g.fillRect(i,0,1,1);}
  const t=new THREE.CanvasTexture(c);t.minFilter=t.magFilter=THREE.NearestFilter;return t;
}
let GM=null;
function toon(color,map){return new THREE.MeshToonMaterial({color,map:map||null,gradientMap:GM});}
function feltTexture(){
  const c=document.createElement('canvas');c.width=1024;c.height=512;const g=c.getContext('2d');
  g.fillStyle='#04663f';g.fillRect(0,0,1024,512);
  for(let i=0;i<26000;i++){g.fillStyle=Math.random()<.5?'rgba(255,255,255,.05)':'rgba(0,40,25,.09)';g.fillRect(Math.random()*1024,Math.random()*512,1.6,1.6);}
  const rg=g.createRadialGradient(512,256,60,512,256,640);rg.addColorStop(0,'rgba(255,240,190,.14)');rg.addColorStop(1,'rgba(0,30,20,.20)');
  g.fillStyle=rg;g.fillRect(0,0,1024,512);
  g.strokeStyle='rgba(255,246,229,.55)';g.lineWidth=3;
  g.beginPath();g.moveTo(271,26);g.lineTo(271,486);g.stroke();
  g.beginPath();g.ellipse(271,256,110,105,-0,-Math.PI/2,Math.PI/2);g.stroke();
  g.fillStyle='rgba(255,246,229,.8)';g.beginPath();g.arc(271,256,5,0,7);g.fill();
  g.beginPath();g.arc(753,256,5,0,7);g.fill();
  // bintang anime samar di tengah
  g.save();g.translate(512,256);g.fillStyle='rgba(244,185,66,.13)';
  g.beginPath();for(let i=0;i<8;i++){const a=i*Math.PI/4,r=i%2?26:86;g.lineTo(Math.cos(a)*r,Math.sin(a)*r);}g.closePath();g.fill();g.restore();
  const t=new THREE.CanvasTexture(c);t.anisotropy=4;return t;
}
function woodTexture(){
  const c=document.createElement('canvas');c.width=512;c.height=128;const g=c.getContext('2d');
  g.fillStyle='#5a2d16';g.fillRect(0,0,512,128);
  for(let i=0;i<46;i++){const y=Math.random()*128;g.strokeStyle=`rgba(${30+Math.random()*60|0},${14+Math.random()*26|0},8,${.35+Math.random()*.4})`;g.lineWidth=1+Math.random()*3;
    g.beginPath();g.moveTo(0,y);for(let x=0;x<=512;x+=32)g.lineTo(x,y+Math.sin(x*.02+i)*3);g.stroke();}
  for(let i=0;i<10;i++){g.strokeStyle='rgba(255,190,120,.16)';g.lineWidth=1;const y=Math.random()*128;g.beginPath();g.moveTo(0,y);g.lineTo(512,y+4);g.stroke();}
  const t=new THREE.CanvasTexture(c);t.wrapS=t.wrapT=THREE.RepeatWrapping;return t;
}
function backdropTexture(){
  const c=document.createElement('canvas');c.width=1024;c.height=512;const g=c.getContext('2d');
  g.fillStyle='#241640';g.fillRect(0,0,1024,512);
  g.fillStyle='rgba(255,246,229,.10)';
  for(let y=14;y<512;y+=26)for(let x=14;x<1024;x+=26){g.beginPath();g.arc(x+(y%52?13:0),y,2.4,0,7);g.fill();}
  // jendela neon orisinal
  for(const [x,col] of [[90,'#ff8fab'],[760,'#57c7b8']]){
    g.fillStyle='rgba(10,8,24,.85)';g.fillRect(x,70,170,250);
    g.strokeStyle=col;g.lineWidth=5;g.strokeRect(x,70,170,250);
    g.beginPath();g.moveTo(x+85,70);g.lineTo(x+85,320);g.moveTo(x,195);g.lineTo(x+170,195);g.stroke();
  }
  g.fillStyle='#f4b942';g.font='800 44px sans-serif';g.textAlign='center';
  g.fillText('POOL',512,120);g.fillStyle='#ff8fab';g.font='800 30px sans-serif';g.fillText('HALL',512,162);
  return new THREE.CanvasTexture(c);
}
function ballTexture(id){
  const c=document.createElement('canvas');c.width=256;c.height=128;const g=c.getContext('2d');
  if(id===0){g.fillStyle='#fff8ea';g.fillRect(0,0,256,128);
    g.fillStyle='#e63946';for(const x of[64,192]){g.beginPath();g.arc(x,64,7,0,7);g.fill();}}
  else if(id>8){g.fillStyle='#fff8ea';g.fillRect(0,0,256,128);g.fillStyle=COLORS[id];g.fillRect(0,34,256,60);}
  else{g.fillStyle=COLORS[id];g.fillRect(0,0,256,128);}
  if(id!==0)for(const x of[64,192]){
    g.fillStyle='#fff8ea';g.beginPath();g.arc(x,64,25,0,7);g.fill();
    g.strokeStyle='#14101f';g.lineWidth=3;g.stroke();
    g.fillStyle='#14101f';g.font='800 30px sans-serif';g.textAlign='center';g.textBaseline='middle';
    g.fillText(id,x,66);
  }
  const t=new THREE.CanvasTexture(c);t.anisotropy=4;return t;
}
function starTexture(){
  const c=document.createElement('canvas');c.width=c.height=64;const g=c.getContext('2d');
  g.translate(32,32);g.fillStyle='#ffe9bd';g.strokeStyle='#14101f';g.lineWidth=3;
  g.beginPath();for(let i=0;i<8;i++){const a=i*Math.PI/4,r=i%2?9:29;g.lineTo(Math.cos(a)*r,Math.sin(a)*r);}g.closePath();g.fill();g.stroke();
  return new THREE.CanvasTexture(c);
}
function box(w,h,d,mat,x,y,z,parent){
  const m=new THREE.Mesh(new THREE.BoxGeometry(w,h,d),mat);
  m.position.set(x,y,z);m.castShadow=true;m.receiveShadow=true;(parent||scene).add(m);return m;
}
function initThree(){
  if(typeof THREE==='undefined')return;
  GM=gradientMap(4);
  renderer=new THREE.WebGLRenderer({canvas,antialias:true,alpha:true});
  renderer.shadowMap.enabled=true;renderer.shadowMap.type=THREE.PCFSoftShadowMap;
  renderer.outputEncoding=THREE.sRGBEncoding;
  scene=new THREE.Scene();scene.fog=new THREE.Fog(0x1b1230,16,30);
  // Kamera tegak lurus top-down seperti POV 2D lama: ortografik dari atas,
  // meja tetap 3D (bola, bayangan, rail) tanpa distorsi perspektif miring.
  camera=new THREE.OrthographicCamera(-5.25,5.25,3.003,-3.003,0.1,60);
  camera.up.set(0,0,-1);
  camera.position.set(0,12,0);camera.lookAt(0,0,0);
  scene.add(new THREE.HemisphereLight(0xfff2d8,0x2a1a3e,0.5));
  const key=new THREE.DirectionalLight(0xffe6b8,0.78);
  key.position.set(2.5,8,2);key.castShadow=true;
  key.shadow.mapSize.set(2048,2048);
  key.shadow.camera.left=-6;key.shadow.camera.right=6;key.shadow.camera.top=4;key.shadow.camera.bottom=-4;
  key.shadow.bias=-0.0004;scene.add(key);
  const fill=new THREE.PointLight(0xff8fab,0.35,18);fill.position.set(-5,3.4,-2);scene.add(fill);
  const fill2=new THREE.PointLight(0x57c7b8,0.3,18);fill2.position.set(5,3.4,-2);scene.add(fill2);

  // lantai + backdrop
  const floor=new THREE.Mesh(new THREE.PlaneGeometry(34,20),toon(0x170f2b));
  floor.rotation.x=-Math.PI/2;floor.position.y=-1.55;floor.receiveShadow=true;scene.add(floor);
  const back=new THREE.Mesh(new THREE.PlaneGeometry(24,9),new THREE.MeshBasicMaterial({map:backdropTexture()}));
  back.position.set(0,2.6,-6.4);scene.add(back);

  const woodTex=woodTexture();
  const wood=toon(0xffffff,woodTex);
  const woodTexV=woodTex.clone();woodTexV.center.set(0.5,0.5);woodTexV.rotation=Math.PI/2;woodTexV.needsUpdate=true;
  const woodV=toon(0xffffff,woodTexV); // urat kayu rail pendek searah rail
  const woodDark=toon(0x4a2410);
  const brass=new THREE.MeshStandardMaterial({color:0xf4b942,roughness:0.32,metalness:0.85});
  /* Geometri meja simetris presisi (unit dunia, S=0.01):
     area main setengah 4.28 x 2.14 (856x428px = 2:1), cushion tebal 0.26,
     rail kayu lebar 0.46 seragam semua sisi, luar meja 10.00 x 5.72 persis. */
  const PW=4.28,PH=2.14,CT=0.26,RT=0.46;
  const felt=box(2*(PW+CT),0.2,2*(PH+CT),toon(0x3f8f66,feltTexture()),0,-0.1,0);felt.castShadow=false;
  // cushion: 6 segmen sama panjang 3.68, celah pocket seragam 0.30 dari pusat pocket
  const cushMat=toon(0x03331f); // diselaraskan dgn tone felt ter-render
  const segLen=PW-0.30-0.30; // dari celah pocket tengah (0.30) s.d. celah pocket sudut (PW-0.30)
  for(const zs of[-1,1])for(const xs of[-1,1])
    box(segLen,0.2,CT,cushMat,xs*(0.30+segLen/2),0.1,zs*(PH+CT/2));
  for(const xs of[-1,1])
    box(CT,0.2,2*(PH-0.30),cushMat,xs*(PW+CT/2),0.1,0);
  // rail kayu: panjang penuh 10.00, pendek terjepit di antaranya — sudut rata persis
  for(const zs of[-1,1])box(2*(PW+CT+RT),0.34,RT,wood,0,0.03,zs*(PH+CT+RT/2));
  for(const xs of[-1,1])box(RT,0.34,2*(PH+CT),woodV,xs*(PW+CT+RT/2),0.03,0);
  // trim brass di batas cushion/rail, membentuk persegi panjang tertutup
  for(const zs of[-1,1])box(2*(PW+CT)+0.04,0.03,0.045,brass,0,0.205,zs*(PH+CT));
  for(const xs of[-1,1])box(0.045,0.03,2*(PH+CT)+0.04,brass,xs*(PW+CT),0.205,0);
  // diamond sight sejajar di garis tengah rail: jarak 1.07 (=1/8 panjang main)
  const sightGeo=new THREE.OctahedronGeometry(0.055);
  for(const zs of[-1,1])for(const i of[-3,-2,-1,1,2,3]){
    const s=new THREE.Mesh(sightGeo,brass);s.position.set(i*1.07,0.21,zs*(PH+CT+RT/2));s.scale.y=0.45;scene.add(s);}
  for(const xs of[-1,1])for(const i of[-1,0,1]){
    const s=new THREE.Mesh(sightGeo,brass);s.position.set(xs*(PW+CT+RT/2),0.21,i*1.07);s.scale.y=0.45;scene.add(s);}
  // apron + kaki simetris
  box(9.6,0.5,5.32,woodDark,0,-0.45,0);
  for(const xs of[-1,1])for(const zs of[-1,1]){
    const leg=new THREE.Mesh(new THREE.CylinderGeometry(0.17,0.24,1.0,10),wood);
    leg.position.set(xs*4.3,-1.05,zs*2.3);leg.castShadow=true;scene.add(leg);
    const foot=new THREE.Mesh(new THREE.CylinderGeometry(0.27,0.27,0.09,14),brass);
    foot.position.set(xs*4.3,-1.5,zs*2.3);scene.add(foot);
  }
  // pocket: lubang hitam + rim brass, 6 titik simetris cermin dua sumbu
  for(const [qx,qy] of POCKETS){
    const hole=new THREE.Mesh(new THREE.CylinderGeometry(0.24,0.19,0.3,24),new THREE.MeshBasicMaterial({color:0x05050a}));
    hole.position.set(wx(qx),0.02,wz(qy));scene.add(hole);
    const rim=new THREE.Mesh(new THREE.TorusGeometry(0.25,0.03,10,28),brass);
    rim.rotation.x=Math.PI/2;rim.position.set(wx(qx),0.19,wz(qy));rim.castShadow=true;scene.add(rim);
  }
  // (lampu gantung dihilangkan: kamera top-down, lampu di atas meja akan menutupi pandangan)
  // bola + outline tinta
  const ballGeo=new THREE.SphereGeometry(R*S,30,22);
  const outGeo=new THREE.SphereGeometry(R*S*1.05,20,14);
  const outMat=new THREE.MeshBasicMaterial({color:0x14101f,side:THREE.BackSide});
  for(let id=0;id<=15;id++){
    const grp=new THREE.Group();
    const m=new THREE.Mesh(ballGeo,new THREE.MeshStandardMaterial({map:ballTexture(id),roughness:0.16,metalness:0.05}));
    m.castShadow=true;m.receiveShadow=true;
    const o=new THREE.Mesh(outGeo,outMat);
    grp.add(o);grp.add(m);scene.add(grp);
    ballMeshes[id]={grp,mesh:m,lastX:null,lastZ:null};
  }
  // stik cue 3D
  cueStick=new THREE.Group();
  const shaft=new THREE.Mesh(new THREE.CylinderGeometry(0.04,0.056,2.5,12),toon(0xd99a55));
  shaft.rotation.z=Math.PI/2;shaft.position.x=-1.25;shaft.castShadow=true;cueStick.add(shaft);
  const wrap=new THREE.Mesh(new THREE.CylinderGeometry(0.06,0.064,0.85,12),toon(0xb81f30));
  wrap.rotation.z=Math.PI/2;wrap.position.x=-2.05;cueStick.add(wrap);
  const tip=new THREE.Mesh(new THREE.CylinderGeometry(0.022,0.022,0.05,10),toon(0x57c7b8));
  tip.rotation.z=Math.PI/2;tip.position.x=-0.02;cueStick.add(tip);
  scene.add(cueStick);
  // garis bidik + ghost ring + charge ring
  aimLine=new THREE.Line(new THREE.BufferGeometry().setFromPoints([new THREE.Vector3(),new THREE.Vector3()]),
    new THREE.LineDashedMaterial({color:0xfff6e5,dashSize:0.09,gapSize:0.07,transparent:true,opacity:0.9}));
  scene.add(aimLine);
  ghostRing=new THREE.Mesh(new THREE.TorusGeometry(R*S,0.012,8,28),new THREE.MeshBasicMaterial({color:0xf4b942}));
  ghostRing.rotation.x=Math.PI/2;scene.add(ghostRing);
  chargeRing=new THREE.Mesh(new THREE.TorusGeometry(R*S*1.7,0.02,8,36),new THREE.MeshBasicMaterial({color:0xf4b942,transparent:true,opacity:0}));
  chargeRing.rotation.x=Math.PI/2;scene.add(chargeRing);
  // sparkle bintang di bola
  const st=starTexture();
  for(let i=0;i<7;i++){
    const sp=new THREE.Sprite(new THREE.SpriteMaterial({map:st,transparent:true,depthWrite:false}));
    sp.scale.set(0.22,0.22,1);sp.userData={ball:1+(i*2)%15,phase:i*1.7};scene.add(sp);sparkles.push(sp);
  }
  // partikel burst
  const N=320,pos=new Float32Array(N*3);
  const pg=new THREE.BufferGeometry();pg.setAttribute('position',new THREE.BufferAttribute(pos,3));
  particles=new THREE.Points(pg,new THREE.PointsMaterial({color:0xf4b942,size:0.075,transparent:true,opacity:0.95,depthWrite:false}));
  particles.frustumCulled=false;scene.add(particles);
  for(let i=0;i<N;i++)particleData.push({life:0,vx:0,vy:0,vz:0});
}
function spawnBurst(x,y,n,color){
  if(!particles)return;
  particles.material.color.set(color||0xf4b942);
  const pos=particles.geometry.attributes.position.array;let spawned=0;
  for(let i=0;i<particleData.length&&spawned<n;i++){
    const p=particleData[i];if(p.life>0)continue;
    const a=Math.random()*Math.PI*2,sp=0.8+Math.random()*2.2;
    p.life=0.55+Math.random()*0.4;p.vx=Math.cos(a)*sp;p.vz=Math.sin(a)*sp;p.vy=1.6+Math.random()*2.4;
    pos[i*3]=wx(x);pos[i*3+1]=0.18;pos[i*3+2]=wz(y);spawned++;
  }
}
function updateParticles(dt){
  if(!particles)return;
  const pos=particles.geometry.attributes.position.array;
  for(let i=0;i<particleData.length;i++){
    const p=particleData[i];if(p.life<=0){pos[i*3+1]=-10;continue;}
    p.life-=dt;p.vy-=6.5*dt;
    pos[i*3]+=p.vx*dt;pos[i*3+1]+=p.vy*dt;pos[i*3+2]+=p.vz*dt;
    if(pos[i*3+1]<0.03){pos[i*3+1]=0.03;p.vy*=-0.45;}
  }
  particles.geometry.attributes.position.needsUpdate=true;
}
/* ---- efek DOM anime ---- */
function projectToStage(x,y){
  if(!camera)return null;
  const v=new THREE.Vector3(wx(x),0.15,wz(y)).project(camera);
  const stage=$('stage'),cr=canvas.getBoundingClientRect(),sr=stage.getBoundingClientRect();
  const portrait=portraitMQ.matches;
  let px=(v.x*0.5+0.5)*cr.width,py=(-v.y*0.5+0.5)*cr.height;
  if(portrait){const t=px;px=cr.height-py;py=t;
    return{x:(cr.left-sr.left)+px,y:(cr.top-sr.top)+py};}
  return{x:(cr.left-sr.left)+px,y:(cr.top-sr.top)+py};
}
function fxWord(text,x,y,size,color){
  const p=projectToStage(x,y);if(!p)return;
  const el=document.createElement('div');el.className='fxWord';el.textContent=text;
  el.style.left=p.x+'px';el.style.top=p.y+'px';el.style.fontSize=(size||44)+'px';
  if(color)el.style.color=color;
  $('fxLayer').appendChild(el);setTimeout(()=>el.remove(),900);
}
function fxBurst(x,y){
  const p=projectToStage(x,y);if(!p)return;
  const el=document.createElement('div');el.className='fxBurst';
  el.style.left=p.x+'px';el.style.top=p.y+'px';
  el.innerHTML='<svg viewBox="0 0 100 100" width="90" height="90"><path d="M50 2 L58 34 L92 18 L66 44 L98 50 L66 58 L90 84 L58 66 L50 98 L42 66 L10 84 L34 58 L2 50 L34 44 L8 18 L42 34 Z" fill="#f4b942" stroke="#14101f" stroke-width="3"/></svg>';
  $('fxLayer').appendChild(el);setTimeout(()=>el.remove(),600);
}
let speedTimer=null;
function fxSpeedLines(ms){
  const el=$('speedLines');el.classList.add('on');
  clearTimeout(speedTimer);speedTimer=setTimeout(()=>el.classList.remove('on'),ms||650);
}
function fxWipe(){
  const w=$('wipe');w.classList.remove('go');void w.offsetWidth;w.classList.add('go');
  setTimeout(()=>w.classList.remove('go'),950);
}
function fitCanvas(){
  invalidateInputCache();
  const stage=$('stage');
  const aw=stage.clientWidth,ah=stage.clientHeight;
  const scale=Math.min(aw/W,ah/H);
  canvas.style.width=(W*scale)+'px';canvas.style.height=(H*scale)+'px';
  if(renderer){renderer.setPixelRatio(quality.pr);renderer.setSize(W*scale,H*scale,false);}
}
function fitViewport(){
  invalidateInputCache();
  const vv=window.visualViewport;
  const w=Math.round(vv?vv.width:window.innerWidth),h=Math.round(vv?vv.height:window.innerHeight);
  document.documentElement.style.setProperty('--appW',w+'px');
  document.documentElement.style.setProperty('--appH',h+'px');
  requestAnimationFrame(fitCanvas);
}
window.addEventListener('resize',fitViewport);
window.addEventListener('orientationchange',()=>{setTimeout(fitViewport,60);setTimeout(fitViewport,350);});
document.addEventListener('fullscreenchange',()=>{setTimeout(fitViewport,60);setTimeout(fitViewport,350);});
if(window.visualViewport)window.visualViewport.addEventListener('resize',fitViewport);
async function goFullscreen(){
  try{
    const el=document.documentElement;
    if(!document.fullscreenElement&&el.requestFullscreen)await el.requestFullscreen({navigationUI:'hide'}).catch(()=>el.requestFullscreen());
  }catch(e){}
  try{if(screen.orientation&&screen.orientation.lock)await screen.orientation.lock('landscape');}catch(e){}
  fitViewport();setTimeout(fitViewport,300);
}
const _v=new THREE.Vector3(),_axis=new THREE.Vector3(),_q=new THREE.Quaternion();
function draw(alpha){
  if(!renderer)return;
  const pos=b=>({x:b.px+(b.x-b.px)*alpha,y:b.py+(b.y-b.py)*alpha});
  for(const b of balls){
    const bm=ballMeshes[b.id];if(!bm)continue;
    bm.grp.visible=b.alive;
    if(!b.alive){bm.lastX=null;continue;}
    const p=pos(b),X=wx(p.x),Z=wz(p.y);
    bm.grp.position.set(X,R*S,Z);
    if(bm.lastX!==null){
      const dx=X-bm.lastX,dz=Z-bm.lastZ,len=Math.hypot(dx,dz);
      if(len>0.0004){
        _axis.set(dz/len,0,-dx/len);
        _q.setFromAxisAngle(_axis,len/(R*S));
        bm.mesh.quaternion.premultiply(_q);
      }
    }
    bm.lastX=X;bm.lastZ=Z;
  }
  // sparkle (dilewati saat drag bidik: hemat frame untuk aim mulus)
  const t=performance.now()/1000;
  for(const sp of sparkles){if(aimDrag)break;
    const b=balls[sp.userData.ball];
    if(!b||!b.alive){sp.material.opacity=0;continue;}
    const p=pos(b),tw=Math.max(0,Math.sin(t*2.6+sp.userData.phase));
    sp.position.set(wx(p.x)+0.1,0.34+tw*0.05,wz(p.y)-0.08);
    sp.material.opacity=tw>0.82?(tw-0.82)*5:0;
    const sc=0.14+tw*0.12;sp.scale.set(sc,sc,1);
  }
  // bidik + stik
  const showAim=G&&G.winner===null&&!anyMoving()&&(myTurn()||remoteAim!==null||(mode==='bot'&&G.turn===1));
  cueStick.visible=!!(showAim&&cue().alive);
  aimLine.visible=cueStick.visible;ghostRing.visible=false;
  if(cueStick.visible){
    const ang=myTurn()?aimAngle:(remoteAim!==null?remoteAim:aimAngle);
    const c=pos(cue());let hit=null,hitD=1e9;
    for(const b of balls){if(!b.alive||b.id===0)continue;const bp=pos(b);
      const dx=bp.x-c.x,dy=bp.y-c.y,tt=dx*Math.cos(ang)+dy*Math.sin(ang);
      if(tt<=0)continue;const perp=Math.abs(-dx*Math.sin(ang)+dy*Math.cos(ang));
      if(perp<2*R){const d=tt-Math.sqrt(4*R*R-perp*perp);if(d<hitD){hitD=d;hit=b;}}}
    const ex=c.x+Math.cos(ang)*(hit?hitD:520),ey=c.y+Math.sin(ang)*(hit?hitD:520);
    const pts=aimLine.geometry.attributes.position.array;
    pts[0]=wx(c.x);pts[1]=0.16;pts[2]=wz(c.y);pts[3]=wx(ex);pts[4]=0.16;pts[5]=wz(ey);
    aimLine.geometry.attributes.position.needsUpdate=true;aimLine.computeLineDistances();
    if(hit){ghostRing.visible=true;ghostRing.position.set(wx(ex),0.16,wz(ey));}
    const pull=0.16+power*0.75;
    cueStick.position.set(wx(c.x)-Math.cos(ang)*(R*S+pull),0.2,wz(c.y)-Math.sin(ang)*(R*S+pull));
    cueStick.rotation.set(0,-ang,0);
    cueStick.rotateZ(0.045); // ujung stik sedikit menurun ke bola
  }
  // aura charge
  if(chargeRing){
    const c=pos(cue());
    chargeRing.position.set(wx(c.x),0.05,wz(c.y));
    const full=charging&&power>0.97;
    chargeRing.material.opacity=charging?0.25+power*0.65:0;
    chargeRing.material.color.set(full?0xe63946:0xf4b942);
    const s=1+Math.sin(t*(full?16:7))*0.09+(full?0.22:0);
    chargeRing.scale.set(s,s,1);
  }
  updateParticles(1/60);
  renderer.render(scene,camera);
  // kualitas adaptif: jaga 60fps HP
  frameCount++;
  if(frameCount%30===0){
    if(frameEMA>21&&quality.pr>1){quality.pr=Math.max(1,quality.pr-0.35);fitCanvas();}
    else if(frameEMA>26&&quality.shadow){quality.shadow=false;renderer.shadowMap.enabled=false;
      scene.traverse(o=>{if(o.material)o.material.needsUpdate=true;});}
  }
}

/* ================= LOOP ================= */
function frame(now){
  requestAnimationFrame(frame);
  let ft=Math.min(0.1,(now-lastT)/1000);lastT=now;frameEMA=frameEMA*0.95+(ft*1000)*0.05;
  if(charging){power=Math.min(1,(now-chargeStart)/1300);$('powerFill').style.height=(power*100)+'%';$('powerWrap').classList.toggle('full',power>0.97);if(power>0.72)fxSpeedLines(180);}
  acc+=ft;let steps=0;
  while(acc>=DT&&steps<60){physicsStep(DT);acc-=DT;steps++;}
  if(steps===60)acc=0;
  if(shot&&!anyMoving())settleShot();
  draw(Math.max(0,Math.min(1,acc/DT)));
}

/* ================= UI ================= */
function targetBalls(p){
  // deretan bola yang harus dimasukkan pemain p saat ini
  if(G.open)return null; // meja terbuka: belum ada grup
  if(cleared(p))return[8];
  const g=G.groups[p];
  return balls.filter(b=>b.alive&&groupOf(b.id)===g).map(b=>b.id).sort((a,b)=>a-b);
}
function renderTargetBalls(el,p){
  el.textContent='';
  const ids=targetBalls(p);
  if(ids===null){
    const t=document.createElement('span');t.className='openTag';
    t.textContent='— meja terbuka —';el.appendChild(t);return;
  }
  for(const id of ids){
    const d=document.createElement('span');
    d.className='miniBall'+(id===8?' eight':'');
    d.title='Bola '+id;
    if(id===8)d.style.background='radial-gradient(circle at 35% 30%,#4a4a55,#101014 65%)';
    else if(id>8)d.style.background=`linear-gradient(to bottom,#fff8ea 22%,${COLORS[id]} 22%,${COLORS[id]} 78%,#fff8ea 78%)`;
    else d.style.background=COLORS[id];
    const n=document.createElement('span');n.textContent=id;d.appendChild(n);
    el.appendChild(d);
  }
}
function updateHUD(){
  if(!G)return;
  $('n0').textContent=G.names[0];$('n1').textContent=G.names[1];
  $('av0').src=avatarSrc(playerAvatars[0]);$('av1').src=avatarSrc(playerAvatars[1]);
  const gl=p=>G.open?'Meja terbuka'
    :cleared(p)?'Grup habis — target bola 8'
    :(G.groups[p]==='solid'?'Solid (1–7)':'Stripe (9–15)')+' · sisa '+remaining(G.groups[p]);
  $('g0').textContent=gl(0);$('g1').textContent=gl(1);
  renderTargetBalls($('b0'),0);renderTargetBalls($('b1'),1);
  $('p0').classList.toggle('active',G.turn===0&&G.winner===null);
  $('p1').classList.toggle('active',G.turn===1&&G.winner===null);
  $('msg').textContent=G.msg||('Giliran '+G.names[G.turn]+(G.ballInHand?' — seret bola putih':'' ));
  sb.disabled=!myTurn();
}
let toastTimer=null;
function toast(t){const el=$('toast');el.textContent=t;el.style.opacity=1;clearTimeout(toastTimer);toastTimer=setTimeout(()=>el.style.opacity=0,2600);}
function showCard(id){$('overlay').classList.remove('hidden');for(const c of['lobby','waiting','pauseMenu','gameover','profileSetup'])$(c).classList.toggle('hidden',c!==id);}
function hideOverlay(){$('overlay').classList.add('hidden');}
$('botBtn').onclick=()=>{initAudio();goFullscreen();cleanupPeer();mode='bot';myIndex=0;botDiff=+$('diffSel').value;
  playerAvatars=[profile?profile.avatar:'preset:0','preset:3'];chatReset();
  newGame([myName(),['Bot Mudah','Bot Sedang','Bot Sulit'][botDiff]]);hideOverlay();fxWipe();toast('Kamu break duluan!');
  chatSystem('Main lawan '+G.names[1]+'. Chat di sini, bot bisa balas!');presencePublish();};
$('createBtn').onclick=()=>{initAudio();goFullscreen();createRoom();};
$('joinBtn').onclick=()=>{initAudio();goFullscreen();joinRoom();};
$('copyBtn').onclick=()=>{navigator.clipboard&&navigator.clipboard.writeText(roomCode);toast('Code disalin: '+roomCode);};
$('cancelBtn').onclick=()=>{cleanupPeer();mode=null;inviteTargetAfterRoom=null;showCard('lobby');presencePublish();};
$('menuBtn').onclick=()=>{
  if(mode&&$('overlay').classList.contains('hidden'))showCard('pauseMenu');
  else if(!mode)showCard('lobby');
};
$('resumeBtn').onclick=()=>hideOverlay();
$('pauseCloseBtn').onclick=()=>hideOverlay();
$('pauseFullscreenBtn').onclick=()=>{goFullscreen();};
$('pauseLobbyBtn').onclick=()=>{cleanupPeer();mode=null;remoteAim=null;showCard('lobby');presencePublish();renderOnlineList();};
$('overlay').addEventListener('pointerdown',e=>{
  if(e.target===$('overlay')&&!$('pauseMenu').classList.contains('hidden'))hideOverlay();
});
document.addEventListener('keydown',e=>{
  if(e.key==='Escape'&&!$('pauseMenu').classList.contains('hidden'))hideOverlay();
});
let splashDone=false;
function dismissSplash(){
  if(splashDone)return;splashDone=true;
  initAudio();goFullscreen();
  if(!profile)openProfileSetup(true);
  else{presenceStart();}
  const sp=$('splash');sp.classList.add('gone');
  setTimeout(()=>{sp.remove();fitViewport();},360);
  fitViewport();setTimeout(fitViewport,350);
}
$('splash').addEventListener('click',dismissSplash);
$('splash').addEventListener('keydown',e=>{
  if(e.key==='Enter'||e.key===' '){e.preventDefault();dismissSplash();}
});
$('toLobbyBtn').onclick=()=>{cleanupPeer();mode=null;remoteAim=null;showCard('lobby');presencePublish();renderOnlineList();};
$('rematchBtn').onclick=()=>{
  if(!G||G.winner===null)return;
  if(mode==='online'){if(conn&&conn.open)conn.send({t:'rematch'});newGame(G.names);hideOverlay();}
  else{newGame(G.names);hideOverlay();}
};

/* ================= PROFIL (nama + foto) =================
   Disimpan lokal (localStorage). Foto dikompres kecil (<=~20KB) dan hanya
   dikirim sebagai data-URL tervalidasi ketat; render selalu lewat <img src>
   + textContent, tidak pernah innerHTML dari data peer. */
const PROFILE_KEY='izka8ball-profile-v1';
let profile=null; // {id,name,avatar} avatar = 'preset:N' | dataURL
let playerAvatars=[null,null]; // avatar per indeks pemain di HUD
const PRESET_COLORS=[['#fff6e5','#e63946'],['#ffe9bd','#0e7c66'],['#ffd6e0','#6c3483'],['#d6ecff','#2456c8'],['#e2ffd6','#e67e22'],['#2a1a3e','#f4b942']];
function presetAvatarURI(i){
  const[fur,hat]=PRESET_COLORS[i%PRESET_COLORS.length];
  const ink=i===5?'#fff6e5':'#14101f';
  const svg=`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100"><rect width="100" height="100" fill="${hat}"/><path d="M24 36 L18 12 L42 24 Z" fill="${fur}" stroke="#14101f" stroke-width="3.5" stroke-linejoin="round"/><path d="M76 36 L82 12 L58 24 Z" fill="${fur}" stroke="#14101f" stroke-width="3.5" stroke-linejoin="round"/><ellipse cx="50" cy="56" rx="33" ry="29" fill="${fur}" stroke="#14101f" stroke-width="3.5"/><path d="M31 34 Q50 23 69 34 L65 45 Q50 38 35 45 Z" fill="${hat}" stroke="#14101f" stroke-width="3"/><circle cx="50" cy="32" r="6" fill="#fff6e5" stroke="#14101f" stroke-width="2.5"/><text x="50" y="36" text-anchor="middle" font-size="9" font-weight="800" fill="#14101f" font-family="sans-serif">8</text><ellipse cx="38" cy="58" rx="4.4" ry="6.4" fill="${ink}"/><ellipse cx="62" cy="58" rx="4.4" ry="6.4" fill="${ink}"/><ellipse cx="28" cy="68" rx="6" ry="3.6" fill="#ff8fab" opacity=".8"/><ellipse cx="72" cy="68" rx="6" ry="3.6" fill="#ff8fab" opacity=".8"/><path d="M46 68 Q50 72 54 68" fill="none" stroke="${ink}" stroke-width="2.6" stroke-linecap="round"/></svg>`;
  return 'data:image/svg+xml;charset=utf-8,'+encodeURIComponent(svg);
}
function avatarSrc(av){
  if(typeof av==='string'&&/^preset:[0-5]$/.test(av))return presetAvatarURI(+av.slice(7));
  const v=secValidateAvatar(av);return v||presetAvatarURI(0);
}
function randomHex(n){const b=new Uint8Array(n);crypto.getRandomValues(b);return[...b].map(x=>x.toString(16).padStart(2,'0')).join('');}
function loadProfile(){
  try{
    const raw=localStorage.getItem(PROFILE_KEY);if(!raw)return null;
    const p=JSON.parse(raw);
    if(!p||typeof p!=='object')return null;
    const name=secSanitizeName(p.name);if(!name)return null;
    const avatar=(typeof p.avatar==='string'&&/^preset:[0-5]$/.test(p.avatar))?p.avatar:secValidateAvatar(p.avatar);
    const id=(typeof p.id==='string'&&/^[a-f0-9]{16}$/.test(p.id))?p.id:randomHex(8);
    return{id,name,avatar:avatar||'preset:0'};
  }catch(e){return null;}
}
function saveProfile(){
  try{localStorage.setItem(PROFILE_KEY,JSON.stringify(profile));}catch(e){}
  $('nameIn').value=profile.name;
  $('myAvatarImg').src=avatarSrc(profile.avatar);
  presencePublishProfile();presencePublish();
}
let draftAvatar='preset:0';
function openProfileSetup(first){
  draftAvatar=profile?profile.avatar:'preset:0';
  $('profileNameIn').value=profile?profile.name:($('nameIn').value||'');
  $('profileSetupMsg').textContent=first
    ?'Pertama kali main? Atur nama + foto profilmu. Pemain online lain akan melihatnya di lobby.'
    :'Ganti nama atau foto profilmu. Pemain online lain akan melihatnya di lobby.';
  renderPresetRow();$('profilePreview').src=avatarSrc(draftAvatar);
  showCard('profileSetup');
}
function renderPresetRow(){
  const row=$('presetRow');row.textContent='';
  for(let i=0;i<6;i++){
    const img=document.createElement('img');
    img.src=presetAvatarURI(i);img.alt='Avatar bawaan '+(i+1);
    img.className=draftAvatar==='preset:'+i?'sel':'';
    img.onclick=()=>{draftAvatar='preset:'+i;$('profilePreview').src=avatarSrc(draftAvatar);renderPresetRow();};
    row.appendChild(img);
  }
}
$('editProfileBtn').onclick=()=>openProfileSetup(false);
$('uploadPhotoBtn').onclick=()=>$('photoIn').click();
$('photoIn').addEventListener('change',e=>{
  const f=e.target.files&&e.target.files[0];e.target.value='';
  if(!f)return;
  if(!/^image\//.test(f.type)||f.size>8*1024*1024){toast('File harus gambar, maks 8MB');return;}
  const url=URL.createObjectURL(f);const img=new Image();
  img.onload=()=>{
    URL.revokeObjectURL(url);
    for(const[size,q]of[[96,.72],[80,.65],[64,.58],[48,.5]]){
      const c=document.createElement('canvas');c.width=c.height=size;
      const ctx=c.getContext('2d');const side=Math.min(img.naturalWidth,img.naturalHeight);
      ctx.drawImage(img,(img.naturalWidth-side)/2,(img.naturalHeight-side)/2,side,side,0,0,size,size);
      const data=c.toDataURL('image/jpeg',q);
      if(secValidateAvatar(data)){draftAvatar=data;$('profilePreview').src=data;renderPresetRow();return;}
    }
    toast('Foto gagal dikompres, coba foto lain');
  };
  img.onerror=()=>{URL.revokeObjectURL(url);toast('Foto tidak bisa dibaca');};
  img.src=url;
});
$('saveProfileBtn').onclick=()=>{
  const name=secSanitizeName($('profileNameIn').value);
  if(!name){toast('Isi nama dulu ya');return;}
  profile={id:profile?profile.id:randomHex(8),name,avatar:draftAvatar};
  saveProfile();showCard('lobby');presenceStart();
  toast('Profil tersimpan, '+name+'!');
};

/* ================= PRESENCE + INVITE (MQTT publik) =================
   Lobby online tanpa server sendiri: broker MQTT publik gratis (EMQX,
   fallback HiveMQ) hanya membawa presence + undangan. Gameplay tetap
   PeerJS P2P. Semua pesan presence/invite TIDAK dipercaya: validasi
   skema, rate limit, dedupe, anti-spam. Siapa pun bisa publish ke broker
   publik, jadi identitas di sini hanya nama+foto tampilan, bukan akun. */
const PRES_PREFIX='izka8ball/v1/';
const PRES_BROKERS=['wss://broker.emqx.io:8084/mqtt','wss://broker.hivemq.com:8884/mqtt'];
let presWs=null,presConnected=false,presBrokerIdx=0,presReconnectTimer=null,presPingTimer=null,presHeartbeatTimer=null;
const onlinePlayers=new Map(); // id -> {id,name,avatar,status,seen}
let pendingInvite=null,pendingInviteTimer=null; // undangan masuk yang sedang ditampilkan
let inviteTargetAfterRoom=null; // pemain yang mau di-invite begitu room terbuka
const inviteCooldown=new Map(),inviteSeen=new Set(),inviteBlockUntil=new Map(),inviteDeclineCount=new Map();
const presLastSeenMsg=new Map();
function myStatus(){return mode==='online'?(started?'playing':'room'):mode==='bot'?'playing':'lobby';}
function mqttEncStr(s){const b=new TextEncoder().encode(s);return[b.length>>8,b.length&255,...b];}
function mqttVarint(n){const o=[];do{let d=n%128;n=Math.floor(n/128);if(n>0)d|=128;o.push(d);}while(n>0);return o;}
function mqttPkt(type,body){return new Uint8Array([type,...mqttVarint(body.length),...body]);}
function mqttPublish(topic,payload,retain){
  if(!presWs||presWs.readyState!==1)return false;
  try{presWs.send(mqttPkt(0x30|(retain?1:0),[...mqttEncStr(topic),...new TextEncoder().encode(payload)]));return true;}
  catch(e){return false;}
}
function presencePublish(){
  if(!profile||!presConnected)return;
  mqttPublish(PRES_PREFIX+'presence/'+profile.id,
    JSON.stringify({id:profile.id,name:profile.name,status:myStatus(),ts:Date.now()}),true);
}
function presencePublishProfile(){
  if(!profile||!presConnected)return;
  mqttPublish(PRES_PREFIX+'profile/'+profile.id,
    JSON.stringify({id:profile.id,name:profile.name,avatar:profile.avatar}),true);
}
function presenceStart(){
  if(!profile||presWs)return;
  const url=PRES_BROKERS[presBrokerIdx%PRES_BROKERS.length];
  let ws;try{ws=new WebSocket(url,'mqtt');}catch(e){presenceScheduleReconnect();return;}
  presWs=ws;ws.binaryType='arraybuffer';
  const connectTimeout=setTimeout(()=>{if(presWs===ws&&!presConnected){try{ws.close();}catch(e){}}},12000);
  ws.onopen=()=>{
    const willTopic=PRES_PREFIX+'presence/'+profile.id;
    const willPayload=JSON.stringify({id:profile.id,name:profile.name,status:'offline',ts:Date.now()});
    const body=[...mqttEncStr('MQTT'),4,0x02|0x04|0x20,0,30,
      ...mqttEncStr('izka8-'+profile.id+'-'+randomHex(3)),
      ...mqttEncStr(willTopic),...mqttEncStr(willPayload)];
    try{ws.send(mqttPkt(0x10,body));}catch(e){}
  };
  ws.onmessage=ev=>{
    const buf=new Uint8Array(ev.data);if(buf.length<2)return;
    const type=buf[0]>>4;
    if(type===2){ // CONNACK
      clearTimeout(connectTimeout);presConnected=true;
      const subs=[PRES_PREFIX+'presence/+',PRES_PREFIX+'profile/+',PRES_PREFIX+'inbox/'+profile.id];
      let body=[0,7];for(const t of subs)body.push(...mqttEncStr(t),0);
      try{ws.send(mqttPkt(0x82,body));}catch(e){}
      presencePublishProfile();presencePublish();renderOnlineList();
      clearInterval(presPingTimer);clearInterval(presHeartbeatTimer);
      presPingTimer=setInterval(()=>{try{ws.send(new Uint8Array([0xc0,0]));}catch(e){}},25000);
      presHeartbeatTimer=setInterval(()=>{presencePublish();pruneOnline();},8000);
    }else if(type===3){ // PUBLISH
      const qos=(buf[0]>>1)&3;let i=1;
      while(i<buf.length&&(buf[i]&128))i++;i++;
      if(i+2>buf.length)return;
      const tl=(buf[i]<<8)|buf[i+1];i+=2;
      if(i+tl>buf.length)return;
      const topic=new TextDecoder().decode(buf.slice(i,i+tl));i+=tl;
      if(qos>0){const pid=buf.slice(i,i+2);i+=2;
        if(qos===1){try{ws.send(mqttPkt(0x40,[pid[0],pid[1]]));}catch(e){}}}
      const payload=new TextDecoder().decode(buf.slice(i));
      if(payload.length>32768)return;
      presenceHandle(topic,payload);
    }
  };
  ws.onclose=()=>{
    clearTimeout(connectTimeout);
    if(presWs===ws){presWs=null;presConnected=false;clearInterval(presPingTimer);clearInterval(presHeartbeatTimer);}
    renderOnlineList();presenceScheduleReconnect();
  };
  ws.onerror=()=>{try{ws.close();}catch(e){}};
}
function presenceScheduleReconnect(){
  if(presReconnectTimer||!profile)return;
  presBrokerIdx++;
  presReconnectTimer=setTimeout(()=>{presReconnectTimer=null;presenceStart();},4000);
}
function pruneOnline(){
  const now=Date.now();let changed=false;
  for(const[id,p]of onlinePlayers)if(now-p.seen>22000){onlinePlayers.delete(id);changed=true;}
  if(changed)renderOnlineList();
}
function presenceHandle(topic,payload){
  let d;try{d=JSON.parse(payload);}catch(e){return;}
  if(topic.startsWith(PRES_PREFIX+'presence/')){
    const v=secValidatePresence(d);if(!v)return;
    if(topic!==PRES_PREFIX+'presence/'+v.id)return; // id harus cocok topik
    if(profile&&v.id===profile.id)return;
    const now=Date.now();
    if(now-(presLastSeenMsg.get(v.id)||0)<1500&&onlinePlayers.has(v.id))return; // anti-flood
    presLastSeenMsg.set(v.id,now);
    if(v.status==='offline'){if(onlinePlayers.delete(v.id))renderOnlineList();return;}
    if(onlinePlayers.size>=100&&!onlinePlayers.has(v.id))return;
    const prev=onlinePlayers.get(v.id)||{};
    onlinePlayers.set(v.id,{...prev,...v,seen:now});
    renderOnlineList();
  }else if(topic.startsWith(PRES_PREFIX+'profile/')){
    const v=secValidateProfileMsg(d);if(!v)return;
    if(topic!==PRES_PREFIX+'profile/'+v.id)return;
    if(profile&&v.id===profile.id)return;
    const prev=onlinePlayers.get(v.id);
    if(prev){prev.name=v.name;prev.avatar=v.avatar;renderOnlineList();}
    else onlinePlayers.set(v.id,{id:v.id,name:v.name,avatar:v.avatar,status:'lobby',seen:0});
  }else if(profile&&topic===PRES_PREFIX+'inbox/'+profile.id){
    if(!d||typeof d!=='object')return;
    if(d.type==='invite')handleInvite(d);
    else if(d.type==='invite-response')handleInviteResponse(d);
  }
}
function renderOnlineList(){
  const list=$('onlineList');if(!list)return;
  pruneSilent();
  const players=[...onlinePlayers.values()].filter(p=>Date.now()-p.seen<=22000)
    .sort((a,b)=>a.name.localeCompare(b.name));
  $('presenceStatus').textContent=!profile?'Atur profil dulu untuk tampil online'
    :!presConnected?'Menghubungkan ke lobby online…'
    :(players.length+1)+' pemain online (termasuk kamu)';
  list.textContent='';
  if(!players.length){
    const e=document.createElement('div');e.className='onlineEmpty';
    e.textContent=presConnected?'Belum ada pemain lain online. Ajak teman buka link ini!':'Mencari pemain…';
    list.appendChild(e);return;
  }
  for(const p of players){
    const row=document.createElement('div');row.className='onlineRow';
    const img=document.createElement('img');img.src=avatarSrc(p.avatar);img.alt='';
    const mid=document.createElement('div');mid.className='onm';
    const nm=document.createElement('div');nm.textContent=p.name;
    const st=document.createElement('div');st.className='ost';
    st.textContent=p.status==='playing'?'Sedang main':p.status==='room'?'Di room, menunggu lawan':'Di lobby';
    mid.appendChild(nm);mid.appendChild(st);
    const btn=document.createElement('button');btn.type='button';btn.textContent='Invite';
    btn.disabled=p.status==='playing';
    btn.onclick=()=>invitePlayer(p);
    row.appendChild(img);row.appendChild(mid);row.appendChild(btn);
    list.appendChild(row);
  }
}
function pruneSilent(){const now=Date.now();for(const[id,p]of onlinePlayers)if(p.seen&&now-p.seen>22000)onlinePlayers.delete(id);}
function invitePlayer(p){
  if(!profile)return;
  const now=Date.now();
  if(now-(inviteCooldown.get(p.id)||0)<15000){toast('Tunggu sebentar sebelum invite '+p.name+' lagi');return;}
  inviteCooldown.set(p.id,now);
  if(mode==='online'&&roomCode&&peer&&!started){sendInvite(p);toast('Undangan dikirim ke '+p.name);return;}
  inviteTargetAfterRoom=p;
  initAudio();goFullscreen();createRoom();
  toast('Membuat room untuk invite '+p.name+'…');
}
function sendInvite(p){
  if(!profile||!roomCode)return;
  mqttPublish(PRES_PREFIX+'inbox/'+p.id,JSON.stringify({
    type:'invite',inviteId:randomHex(8),from:profile.id,name:profile.name,
    avatar:profile.avatar,roomCode,ts:Date.now()}),false);
}
function handleInvite(d){
  const v=secValidateInvite(d);if(!v||!profile||v.from===profile.id)return;
  if(inviteSeen.has(v.inviteId))return;inviteSeen.add(v.inviteId);
  if(inviteSeen.size>200)inviteSeen.clear();
  const now=Date.now();
  if(now<(inviteBlockUntil.get(v.from)||0))return;
  if(now-(inviteCooldown.get('in:'+v.from)||0)<8000)return; // anti-spam masuk
  inviteCooldown.set('in:'+v.from,now);
  const busy=(mode&&started)||pendingInvite;
  if(busy){sendInviteResponse(v,false,'busy');return;}
  pendingInvite=v;
  $('inviteAvatar').src=avatarSrc(v.avatar);
  $('inviteTitle').textContent=v.name+' mengajak main!';
  $('inviteText').textContent=v.name+' mengundangmu masuk room 8 ball. Terima? (30 dtk)';
  $('inviteModal').classList.remove('hidden');
  initAudio();playPocket();
  clearTimeout(pendingInviteTimer);
  pendingInviteTimer=setTimeout(()=>{if(pendingInvite===v)declineInvite('timeout');},30000);
}
function sendInviteResponse(v,accepted,reason){
  if(!profile)return;
  mqttPublish(PRES_PREFIX+'inbox/'+v.from,JSON.stringify({
    type:'invite-response',inviteId:v.inviteId,from:profile.id,name:profile.name,
    accepted:!!accepted,reason:reason||'',ts:Date.now()}),false);
}
function declineInvite(reason){
  if(!pendingInvite)return;
  const v=pendingInvite;pendingInvite=null;clearTimeout(pendingInviteTimer);
  $('inviteModal').classList.add('hidden');
  const n=(inviteDeclineCount.get(v.from)||0)+1;inviteDeclineCount.set(v.from,n);
  if(n>=3)inviteBlockUntil.set(v.from,Date.now()+5*60*1000);
  sendInviteResponse(v,false,reason);
}
$('inviteDeclineBtn').onclick=()=>declineInvite('declined');
$('inviteAcceptBtn').onclick=()=>{
  if(!pendingInvite)return;
  const v=pendingInvite;pendingInvite=null;clearTimeout(pendingInviteTimer);
  $('inviteModal').classList.add('hidden');
  sendInviteResponse(v,true,'');
  $('codeIn').value=v.roomCode;
  initAudio();goFullscreen();joinRoom();
};
function handleInviteResponse(d){
  const v=secValidateInviteResponse(d);if(!v||!profile||v.from===profile.id)return;
  if(v.accepted)centerNotif(v.name+' menerima undanganmu!');
  else centerNotif(v.name+(v.reason==='busy'?' sedang main, tidak bisa di-invite':' menolak undanganmu'));
}
let centerNotifTimer=null;
function centerNotif(t){
  const el=$('centerNotif');el.textContent=t;el.style.opacity=1;
  clearTimeout(centerNotifTimer);
  centerNotifTimer=setTimeout(()=>{el.style.opacity=0;},3200);
}
window.addEventListener('beforeunload',()=>{
  if(profile&&presConnected)
    mqttPublish(PRES_PREFIX+'presence/'+profile.id,
      JSON.stringify({id:profile.id,name:profile.name,status:'offline',ts:Date.now()}),true);
});

/* ================= CHAT + REPLY ================= */
let chatMsgs=new Map(),chatUnread=0,replyingTo=null,lastChatSentAt=0;
const limitChatIn=secRateLimiter(4);
function chatReset(){
  chatMsgs=new Map();chatUnread=0;replyingTo=null;
  $('chatMsgs').textContent='';updateChatBadge();updateReplyBar();
}
function updateChatBadge(){
  const b=$('chatBadge');b.textContent=chatUnread>9?'9+':chatUnread;
  b.classList.toggle('hidden',chatUnread===0);
}
function updateReplyBar(){
  $('replyBar').classList.toggle('on',!!replyingTo);
  if(replyingTo)$('replyBarText').textContent='Membalas '+replyingTo.name+': '+replyingTo.text;
}
$('replyCancelBtn').onclick=()=>{replyingTo=null;updateReplyBar();};
function chatAppend(m){ // m {id,name,avatar,text,replyTo,me}
  if(chatMsgs.has(m.id))return;
  chatMsgs.set(m.id,m);
  if(chatMsgs.size>200){const first=chatMsgs.keys().next().value;chatMsgs.delete(first);}
  const wrap=document.createElement('div');wrap.className='cmsg'+(m.me?' me':'');
  const img=document.createElement('img');img.src=avatarSrc(m.avatar);img.alt='';
  const bub=document.createElement('div');bub.className='cbub';
  const nm=document.createElement('div');nm.className='cname';nm.textContent=m.name;
  bub.appendChild(nm);
  if(m.replyTo){
    const q=document.createElement('div');q.className='cquote';
    q.textContent=m.replyTo.name+': '+m.replyTo.text;bub.appendChild(q);
  }
  const tx=document.createElement('div');tx.className='ctext';tx.textContent=m.text;bub.appendChild(tx);
  const rb=document.createElement('button');rb.type='button';rb.className='creplyBtn';rb.textContent='Balas';
  rb.onclick=()=>{replyingTo={id:m.id,name:m.name,text:m.text.slice(0,120)};updateReplyBar();$('chatIn').focus();};
  bub.appendChild(rb);
  wrap.appendChild(img);wrap.appendChild(bub);
  const box=$('chatMsgs');box.appendChild(wrap);box.scrollTop=box.scrollHeight;
  if(!m.me&&!$('chatPanel').classList.contains('open')){chatUnread++;updateChatBadge();}
}
function chatSystem(t){
  const d=document.createElement('div');d.className='csys';d.textContent=t;
  const box=$('chatMsgs');box.appendChild(d);box.scrollTop=box.scrollHeight;
}
function sendChat(){
  const text=secSanitizeChat($('chatIn').value);
  if(!text)return;
  const now=Date.now();
  if(now-lastChatSentAt<600){toast('Jangan spam chat ya');return;}
  lastChatSentAt=now;
  $('chatIn').value='';
  const m={id:randomHex(8),name:myName(),avatar:profile?profile.avatar:'preset:0',
           text,replyTo:replyingTo,me:true};
  replyingTo=null;updateReplyBar();
  chatAppend(m);
  if(mode==='online'&&conn&&conn.open)
    conn.send({t:'chat',id:m.id,text:m.text,
      replyTo:m.replyTo?{id:m.replyTo.id,name:m.replyTo.name,text:m.replyTo.text}:null});
  else if(mode==='bot')botChatReply(m);
  else chatSystem('Chat aktif saat main lawan bot atau di room online.');
}
$('chatSend').onclick=sendChat;
$('chatIn').addEventListener('keydown',e=>{if(e.key==='Enter')sendChat();e.stopPropagation();});
$('chatIn').addEventListener('keyup',e=>e.stopPropagation());
$('chatBtn').onclick=()=>{
  $('chatPanel').classList.add('open');chatUnread=0;updateChatBadge();
  const box=$('chatMsgs');box.scrollTop=box.scrollHeight;
};
$('chatCloseBtn').onclick=()=>$('chatPanel').classList.remove('open');
function receiveChat(d,senderName,senderAvatar){
  if(!limitChatIn(Date.now()))return;
  const v=secValidateChat(d);if(!v)return;
  let replyTo=v.replyTo;
  if(replyTo&&chatMsgs.has(replyTo.id)){ // kutipan asli dari riwayat lokal, anti kutipan palsu
    const orig=chatMsgs.get(replyTo.id);
    replyTo={id:orig.id,name:orig.name,text:orig.text.slice(0,120)};
  }
  chatAppend({id:v.id,name:senderName,avatar:senderAvatar,text:v.text,replyTo,me:false});
}
const BOT_CHAT=[
  ['halo|hai|hello|p\b','Halo juga! Siap break?'],
  ['bagus|nice|mantap|keren|gg','Makasih! Kamu juga jago.'],
  ['maaf|sorry','Santai aja, lanjut!'],
  ['menang|kalah','Belum selesai, bola 8 yang menentukan!'],
  ['cepat|lama','Sabar, aku mikir sudutnya dulu.'],
  ['bot','Iya aku bot, tapi jangan remehkan.'],
];
function botChatReply(userMsg){
  const lower=userMsg.text.toLowerCase();
  let reply=null;
  for(const[pat,ans]of BOT_CHAT)if(new RegExp(pat).test(lower)){reply=ans;break;}
  if(!reply){
    const pool=['Hmm, menarik.','Fokus, giliranmu tuh.','Ayo, tunjukkan tembakan terbaikmu.','Meja ini seru juga ya.','Jangan sampai scratch ya!'];
    reply=pool[Math.floor(Math.random()*pool.length)];
  }
  const quote=Math.random()<0.45?{id:userMsg.id,name:userMsg.name,text:userMsg.text.slice(0,120)}:null;
  setTimeout(()=>{
    if(mode!=='bot')return;
    chatAppend({id:randomHex(8),name:G?G.names[1]:'Bot',avatar:'preset:3',text:reply,replyTo:quote,me:false});
  },700+Math.random()*900);
}

$('nameIn').addEventListener('change',()=>{
  const n=secSanitizeName($('nameIn').value);if(!n)return;
  if(!profile)profile={id:randomHex(8),name:n,avatar:'preset:0'};
  else profile.name=n;
  saveProfile();
});
profile=loadProfile();
if(profile){$('nameIn').value=profile.name;$('myAvatarImg').src=avatarSrc(profile.avatar);
  playerAvatars[0]=profile.avatar;}
else $('myAvatarImg').src=presetAvatarURI(0);
renderOnlineList();
initThree();
newGame(['Pemain 1','Bot']);
fitViewport();setTimeout(fitViewport,300);
requestAnimationFrame(frame);