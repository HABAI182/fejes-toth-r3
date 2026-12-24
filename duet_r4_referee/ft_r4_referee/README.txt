Fejes Toth R^4 referee package (channel fejes-toth-r4-nogo-referee)
PART A
  partA.py      fresh Arb check of the ten-triple certificate (python3 partA.py 3000), three alternative Legendre tail bounds. needs python-flint
  partA_J.py    J1-J6: linear-algebra uniqueness test + explicit Hilbert-space model test of all ten slacks. needs numpy, partA.py
  three.py      independent three-point SDP (d=3 feasible, d=4 infeasible)
PART B
  verify4.py    python3 verify4.py kernel4_w8.npz : checks a four-point witness from vectors in R^4 only (numpy only, no solver import)
  kernel4_*.npz the witnesses (w8 = sides 0,5,5.2,10.2 + complements; w10 adds 0.2, 89.8; w14 = full requested set)
  four.py ipm.py cut.py witness.py export4.py schur.cpp   four-point SDP (build: g++ -O3 -march=native -ffast-math -fopenmp -shared -fPIC schur.cpp -o libschur.so)
  uniq4.py      free parameters left by the four-point forced identities ; val.py  values forced on K_xx
  eqonly.py     equality-only obstruction test by dimension ; scan.py ctl5.py  other side sets, d=5 control
Set OPENBLAS_NUM_THREADS=1 for the SDP scripts.
