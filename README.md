# 🎱 8 Ball Pool Online

Game biliar 8-ball online: main lawan teman pakai room + invite code (PeerJS WebRTC P2P, tanpa server), atau lawan bot AI 3 tingkat kesulitan.

- Fisika fixed-timestep 240Hz + interpolasi render, tabrakan elastis, spin follow/draw/english, anti-tunneling
- Aturan 8-ball: break, Solid/Stripe, foul ball-in-hand, bola 8 penentu
- HP portrait otomatis landscape, responsive mobile/tablet/desktop
- Keamanan/anti-cheat: validasi ketat semua pesan P2P (skema, range, giliran, sequence anti-replay), host otoritatif untuk state, hash sinkronisasi deteksi manipulasi, rate limit + batas payload, invite code 8 karakter CSPRNG, CSP ketat, dependensi di-vendor lokal (PeerJS 1.5.4, Three.js r149)

Main: https://codermisaki.github.io/8ball-pool-online/
