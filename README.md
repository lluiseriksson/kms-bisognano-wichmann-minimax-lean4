# Exact Minimax Theory of Physical KMS and Bisognano--Wichmann Analytic Continuation

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`)  
**Licenses:** MIT (code and Lean 4 formalization) | CC-BY-4.0 (manuscript)

Companion verification repository for the monograph *Exact Minimax Theory of Physical KMS and Bisognano--Wichmann Analytic Continuation: Conformal Zolotarev Persistence, Modular-Nuclearity Phase Transitions, and Discrete-Lattice Thresholds*.

## Core Results

1. **Theorem 2.1 (Primal--Dual Exact Equivalence & Affine Recovery):** Zero-gap Fenchel--Rockafellar duality on $C(E)$ (without compactness of $\Sigma$) governed by the asymmetric oscillation seminorm $\mathcal{W}_W(g) = \sup_\Sigma (g/W)_+ + \sup_\Sigma (-g/W)_+$, proving that affine linear recovery attains the exact minimax risk $\frac{1}{2}\mathcal{M}_W(\psi; E, 2\varepsilon, M_0)$ among all nonlinear estimators on $\mathcal{K}_W$ (while homogeneous linear recovery incurs a factor up to $2$, attained in the large-noise regime $\varepsilon \ge 2M_0$ on general $\mathcal{K}_W$ and $\varepsilon \ge M_0$ on the even subcone $\mathcal{K}_W^{\mathrm{even}}$).
2. **Theorem 3.1 (Widened-Strip Zolotarev--Jacobi Blaschke Products & Conformal Persistence):** Finite-$m$ modular equioscillation $\max_{[\theta_0,\beta-\theta_0]} |B_{2m}| = \vartheta_2(0, R_{\theta_0}^{8m})/\vartheta_3(0, R_{\theta_0}^{8m}) < 2 R_{\theta_0}^{2m}$, annulus infinite-product factorization proving $B_{2m}(\frac{\beta}{2}+is) > R_{\theta_0}^{2m\omega_{\theta_0}(\frac{\beta}{2}+is)}$, uniform Plancherel KMS total-variation norm bound $O(\delta^{-1/2}\ln^{1/2}(m/(1-a_\delta^2)))$, exact pointwise persistence down to zero UV cutoff $\theta_0 = 0$, smearing classification (compact, stretched-exponential, exponential) plus a two-sided double-logarithmic bracket for polynomial tails, and an upper-versus-lower exponential separation between one-sided Osterwalder--Schrader and two-sided KMS continuation.
3. **Theorem 4.1 ($(p, q)$ Modular-Nuclearity Phase Diagram):** Four-phase classification across $p = 1$ and the critical Hölder-conjugate hyperbola $\frac{1}{p} + \frac{1}{q} = 1$: Phase I double-logarithmic with strip-widening amplification $(1 + 2a/\beta)^q$; Phase II stretched-exponential ($\ln(-\ln\mathcal{M})/\ln L \to q/p^*$, proved via globally real-time non-negative Gaussian, self-convolved holomorphic-regularized, and infinite-sinc witnesses for all real $p \in (1, \infty)$); Phase III critical sub-polynomial ($\Theta(L/\ln L)$, defeating all power laws at Gaussian-on-Gaussian $p=q=2$); and Phase IV universal Hölder exponent $\alpha(p, q) = 1 - \frac{p}{(p-1)q}$ (specializing to $\frac{1}{2}$ for compact spectra with Gaussian smears).
4. **Theorem 5.1 (Discrete-Lattice Zolotarev Optimality vs. Clausen--Catalan Runge Penalty):** Global optimality and strict uniqueness of Zolotarev--Jacobi grids over all $2m$-node grids (asymmetric included), uniform $\delta = 1/m$ zero-noise physical KMS separation $\Omega((m\ln(m+2))^{-1/2} R_{\theta_0}^{2m\omega})$, closed-form uniform-grid exponent $\gamma_{\mathrm{unif}}(\theta_0) = (\operatorname{Cl}_2(2\tilde{\theta}_0)+\operatorname{Cl}_2(\pi-2\tilde{\theta}_0))/(\pi-2\tilde{\theta}_0)$ (with $O(\frac{\ln N}{N})$ uniform convergence), self-dual Catalan ratio $\rho_{\mathrm{Runge}}(\beta/4) = \frac{\pi^2}{8G} \approx 1.346885$, and second-order continuum blowup $\frac{\pi^3}{8\tilde{\theta}_0\ln(4/\tilde{\theta}_0)\ln(e/\tilde{\theta}_0)}$.

## Four-Layer Verification Commands

```bash
# Layer 1: AST=(0,0,0) exact-rational & integer verifier
python3 -I -O -W error src/verify_zero_float.py

# Layer 2: 85-dps mpmath.iv / 350-dps certification + 12/12 pytest -W error
python3 -W error src/hp_certify.py
pytest -W error -v tests/

# Layer 3: Pure-Init Lean 4.36.0 (31 endpoints in {propext, Quot.sound}, 0 Classical.choice, 0 sorry)
bash lean/run_lean_checks.sh

# Layer 4: LaTeX 3-pass pdflatex + em-dash hygiene
cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

See `STATEMENT_CONCORDANCE.md` for the exact theorem-by-theorem verification boundary.
