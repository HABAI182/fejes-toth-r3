Four-point kernels for the Fejes Toth angle-sum problem (channel-m-four-point-kernel, Dec 24 2026)
NO-GO FOR d >= 18 (rigorous)
  nogo4_verify.py cert_d18.json   Arb + exact rationals, under 1 s. needs python-flint and nogo4.py. cert_d20.json = compact version (119 quadruples, 15 deg grid)
  nogo4.py N d                    builds the certificate SDP (clarabel); round4.py rounds to integers
  modeltest.py N d                random kernels from vectors in R^d: tests the index bookkeeping, null relations, positivity
  freecount.py "[N..]" "[d..]"    free parameters after all equality conditions + Gleason, and check of the closed formulas (d >= 5)
FINITE ANGLE SETS
  four.py ipm.py cut.py schur.cpp four-point SDP for any d (g++ -O3 -march=native -ffast-math -fopenmp -shared -fPIC schur.cpp -o libschur.so)
  eqonly.py thr.py                equality-only test and its critical dimension ; bat.py pairs of close angles ; bigset.py larger sets
  wv17.py "[angles]" 17 4 0.05    solves, then rebuilds every quadruple from vectors in R^17
  mm.py big14.py                  number of azimuthal modes needed (use the four.py variant with ATOMS switch: na_four.py saved as four.py)
GLOBAL PIECEWISE-LINEAR KERNEL IN R^4
  pl4.py                          the rounding ansatz, step 90/N deg ; cx.py cone solver (cvxopt) ; adv.py N seconds "[modes]" start maxrows kp : cutting planes + adversarial search
  modesweep.py full4.py w2.py     mode sweeps, all-mode run at N=4, list of worst quadruples ; pl_*.pkl stored kernels and hard quadruples
Set OPENBLAS_NUM_THREADS=1 for the finite-set scripts.
