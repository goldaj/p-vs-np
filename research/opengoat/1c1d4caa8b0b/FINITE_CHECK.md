# Finite GF(2) reproduction

`node verify_gf2.js` exhausts all 256 binary three-position tensors, tests 2,048 fixed pseudorandom draws of four-position tensors, and compares every old/new cut pair. There are 540,672 cut-pair checks. It independently checks all 16 cuts of the four-position doubled-word tensor, including the extreme cuts. The executable uses exact bitwise elimination over GF(2). This is a finite check only; the general argument is in README.md.
