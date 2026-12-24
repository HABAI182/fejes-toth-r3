Channel P gate, Fejes Toth R^3, 8<=M<M0
smax.cpp   independent search: max S-f (mode 0), max min_T Delta(T) (mode 1); args: M starts mode seed
vol.py     box counts for M=8..13, constant chain for M0
lp.py      finite-set LP: pole-dependent random 3-cell cut kernel (cube13, cube25, ico31 feasible)
cg2.py, act3.py, law.cpp  continuous version with step-function laws (env RMIN = min distance to equality set)
cg3.py, pl.cpp            same with piecewise-linear laws
t1.py      geometry helpers. Build: g++ -O3 -march=native -fopenmp -shared -fPIC law.cpp -o liblaw.so (same for pl.cpp -> libpl.so)
