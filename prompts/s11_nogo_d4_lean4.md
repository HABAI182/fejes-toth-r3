# Step 11: Independent Verification & Lean 4 Formalization of the $d \ge 4$ Three-Point No-Go Theorem

Working directory: `D:\AutoMath\fejes_toth` (Windows PowerShell, 30 CPU cores, 32 GB RAM, Lean 4 `v4.36.0` / Mathlib `v4.36.0`).
Language requirement: **100% pure English** everywhere.

## 1. Ground Rules (CRITICAL — DO NOT BREAK EXISTING FORMALIZATION!)
- **NEVER MODIFY** `FejesToth/Statement.lean` (frozen SHA256 `801d472f0503c4864df8b64994564d61e3b09527c50f8bf65e102b6584e2f3e9`) or ANY of the 106 already-compiled `.lean` files under `FejesToth/`!
- Put ALL new Lean 4 files strictly inside a new sub-namespace/directory: `FejesToth/NoGoDim4/` and root module `FejesToth/NoGoDim4.lean` (and build via `lake build FejesToth.NoGoDim4` — do NOT add it to `FejesToth.lean` yet so the existing 106-module build and `src/check_fejes_toth_paper.py` stay 100% green and unchanged!).
- **ZERO** `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, `extern`, or custom `axiom` anywhere!

## 2. Source Material Already on Disk
Read these verified files first:
- `workspace/duet_chanJ_d4_nogo.md` and `duet_nogo_d4/nogo.py`
- `workspace/duet_chanK_r4_nogo_referee.md` and `duet_r4_referee/ft_r4_referee/` (`partA.py`, `partA_J.py`, `verify4.py`, `README.txt`)

## 3. Your Mission (Two Phases)

### Phase 1: Independent Local Verification of Channel K Artifacts (First 5 Minutes)
- Run `D:\python\python.exe duet_r4_referee\ft_r4_referee\partA_J.py` and `D:\python\python.exe duet_r4_referee\ft_r4_referee\verify4.py duet_r4_referee\ft_r4_referee\kernel4_w14.npz` (and `partA.py` if `flint` is installed, otherwise verify the exact 10-triple certificate and modes $0 \le m \le 1600$ + Laplace tail bound $|P_m(\cos\Delta)| \le \sqrt{\pi/(2m)}/\sin\Delta$ in `mpmath` / pure integer arithmetic!).
- Record exact outputs in `workspace/step11_local_verify.json`.

### Phase 2: Complete Zero-`sorry` Lean 4 Formalization (`FejesToth/NoGoDim4.lean`)
Formalize the **Sharp Dimension Dichotomy / $d \ge 4$ Three-Point No-Go Theorem**:
For every integer $d \ge 4$, with $C_d = \frac{(d-1)\pi}{2d}$, there is NO Borel family of PSD kernels $K_x(y,z)$ on unit vectors in $\mathbb{R}^d$ (even under $O(d)$-invariance) satisfying
$$K_x(y,z) + K_y(x,z) + K_z(x,y) \le 3 C_d - \theta(x,y) - \theta(y,z) - \theta(x,z) \quad \forall x, y, z \in S^{d-1}.$$

Structure cleanly into modular files under `FejesToth/NoGoDim4/`:
1. **Boundedness & Forced Identities (`FejesToth/NoGoDim4/Identities.lean`)**:
   - Prove uniform boundedness $|K_x(y, z)| \le 9 C_d$ from $(x,x,x)$, $(x,y,y)$, $(y,x,x)$, and Cauchy-Schwarz (Channel K Patch 1.1) — 100% unconditional!
   - Prove forced identities J1, J3, J4, J5, J6 cleanly from finite-support equality measures + J2.
   - **Handling Gleason's Theorem (J2)**:
     - First check whether Mathlib already has Gleason's theorem (likely not). Do NOT waste 50 turns getting stuck on an unfinishable full proof of Gleason's theorem if it risks leaving `sorry`!
     - Instead:
       - Option A (Best if clean and fast, e.g., via Cooke–Keane–Moran elementary proof of Gleason in $\mathbb{R}^3$!): Prove Gleason's theorem for bounded frame functions on $S^2$ (since $S^2 \subset S^{d-2}$ for all $d \ge 4$ suffices for J2!) with ZERO `sorry`!
       - Option B (Zero-`sorry` guaranteed fallback if full Gleason would exceed turn budget): Define `def GleasonFrameProperty : Prop := ...` cleanly as an **explicit theorem hypothesis** (NEVER a global `axiom`!) AND ALSO prove an **unconditional** theorem for all continuous/quadratic-on-equators kernels (or all kernels satisfying J2), so BOTH `no_three_point_kernel_of_gleason (hG : GleasonFrameProperty) (d : Nat) (hd : 4 <= d)` AND `no_three_point_kernel_of_J2` compile with **ZERO `sorry`, ZERO custom `axiom`, ONLY `{propext, Classical.choice, Quot.sound}`**! (You can still attempt proving `GleasonFrameProperty` in a separate leaf file `Gleason.lean` ONLY AFTER the entire certificate + identities + tail bound already compile cleanly!)
2. **Legendre Expansion & Jump Exclusion (`FejesToth/NoGoDim4/Expansion.lean`)**:
   - Prove the $S^2$ representation $\Gamma(\cos\Delta) = \sum_{m \ge 0} S_m P_m(\cos\Delta) + J_0 \mathbf{1}_{\Delta=0} + J_\pi \mathbf{1}_{\Delta=\pi}$ with $S_m \succeq 0$, $J_0 \pm J_\pi \succeq 0$, $J_\pi$ symmetric (Channel K Patch 1.3), and the jump inequality $\langle Y_0, J_0 \rangle + \langle Y_\pi, J_\pi \rangle = \frac{1}{2}\langle Y_0+Y_\pi, J_0+J_\pi \rangle + \frac{1}{2}\langle Y_0-Y_\pi, J_0-J_\pi \rangle \ge 0$ (Patch 1.4).
   - Prove the **1-line citation-free Legendre bound** $|P_m(\cos\Delta)| \le \frac{\sqrt{\pi/(2m)}}{\sin\Delta}$ (Patch 1.5, via Laplace's integral $P_m(\cos\Delta) = \frac{1}{\pi}\int_0^\pi (\cos\Delta + i \sin\Delta \cos\phi)^m\, d\phi$ and $\sin\phi \ge 2\phi/\pi$ on $[0, \pi/2]$)!
3. **Pure-Integer Certificate & `decide +kernel` Verification (`FejesToth/NoGoDim4/Cert.lean`)**:
   - Note that with the 1-line bound $\sqrt{\pi/(2m)}/\sin\Delta$, modes only need checking up to **`m <= 1600`** (half as many as 3000!)!
   - Use fast fixed-point `Int` arithmetic + `decide +kernel` (with `seqI` strict evaluation if needed, sharded into 2–4 small files if faster) to verify:
     - `Y_0 + Y_pi > 0` and `Y_0 - Y_pi > 0` (exact integer $2 \times 2$ trace/det checks),
     - `L_m + Y_0 + (-1)^m Y_pi > 0` for all $0 \le m \le 1600$ (rigorous dyadic interval enclosures of $P_m(\cos\Delta)$ for the 10 triples),
     - Tail bound for all $m \ge 1601$ strictly below $\lambda_{\min}(Y_0 \pm Y_\pi)$,
     - Exact negative value at $d = 4$ (`-0.00132867... < 0`) and negative $d$-slope (`-0.00033514... < 0`), hence strictly negative for ALL $d \ge 4$!
4. **Master Assembly & Verification (`FejesToth/NoGoDim4.lean`)**:
   - Export the main no-go theorem(s) cleanly.
   - Run `lake build FejesToth.NoGoDim4` (0 errors, 0 `sorry`), forbidden-token scan (`FORBIDDEN_HITS = 0`), `#print axioms` (ONLY `{propext, Classical.choice, Quot.sound}`), and confirm `FejesToth/Statement.lean` SHA256 is unchanged.
   - Write `workspace/step11_report.md` and `workspace/step11_verdict.json`.
