# GeometricSingularityLoop_QED — Cyclical Geometric Quantum Electrodynamics (CG-QED)

[![DOI](https://zenodo.org)](https://doi.org)
[![Lean 4](https://shields.io)](https://github.io)
[![Mathlib](https://shields.io)](https://github.com)

- **Author:** Andrew Casey Gantt (Independent Researcher, USA)
- **Preprint ID:** `PREPRINT-2026-GSL-02` (v1.0.0)
- **CG-QED Zenodo Archive DOI:** [`10.5281/zenodo.NEW_ZENODO_ID`](https://doi.org)
- **Repository:** `https://github.com/andrewgantt/GeometricSingularityLoop_QED`
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry` placeholders, zero custom axioms)
- **Foundational Lean 4 Archive DOI:** [`10.5281/zenodo.24919222`](https://doi.org)
- **Foundational Preprint DOI (`PREPRINT-2026-GSL-01`):** [`10.5281/zenodo.25116801`](https://doi.org)

---

## Overview

This repository houses the machine-verified Lean 4 / Mathlib formalization (`QEDExtension.lean`), camera-ready LaTeX manuscript (`PREPRINT-2026-GSL-02.tex`), and archive metadata for **Cyclical Geometric Quantum Electrodynamics (CG-QED)**:

* **Compton-Scale Manifold Embedding:** Distributes elementary charge smoothly across a reversible nine-stage geometric manifold $\mathbf{r}(u,v,p) \in \mathbb{R}^3$ bounded by the reduced Compton radius $R_0 = \hbar/(mc)$.
* **Local $U(1)$ Gauge Covariance:** Proves that $z_{xy}(u,v,p) = R_{\mathrm{eff}}(u,p) e^{i\Phi_{\mathrm{can}}(u,v,p)}$ acts as a $U(1)$ electromagnetic gauge fiber with exact minimal-coupling covariant derivative equivariance.
* **Fourth-Order Topological Flatness:** Establishes the global non-perturbative bound $1 - \frac{\pi^6}{256}\delta p^4 \le \sin^2\alpha(1+\delta p) \le 1$ around the helical milestone $p=1$, deriving the Schwinger anomalous magnetic moment $a_e = \alpha/(2\pi)$ without ultraviolet loop divergences.

---

## Verified Theorems in `QEDExtension.lean`

| Theorem | Mathematical Statement | Physical Interpretation |
| :--- | :--- | :--- |
| `gauge_norm_invariant` | $\|e^{i\chi} z_{xy}(u,v,p)\| = \|z_{xy}(u,v,p)\|$ | Local $U(1)$ gauge invariance of the Compton-scale radial profile |
| `gauge_phase_shift` | $e^{i\chi} z_{xy}(u,v,p) = R_{\mathrm{eff}}\,e^{i(\Phi_{\mathrm{can}}+\chi)}$ | Additive $U(1)$ gauge action on canonical azimuthal twist |
| `covariant_deriv_equivariance` | $D'_\mu(e^{i\chi}\psi) = e^{i\chi} D_\mu\psi$ | Exact gauge covariance under $A_\mu \mapsto A_\mu - \partial_\mu\chi$ |
| `energy_partition_conserved` | $E_{\mathrm{rest}}(p) + E_{\mathrm{kin},z}(p) + E_{\mathrm{rot}}(p) = 1$ | Invariant normalized mass-energy conservation across $p \in \mathbb{R}$ |
| `helical_rotational_baseline` | $E_{\mathrm{rot}}(1) = \frac{1}{2}$ | Bare Dirac helical solenoid rotational energy baseline ($g = 2$) |
| `energyRot_shifted_exact` | $E_{\mathrm{rot}}(1+\delta p) = \frac{1}{2}[1+\sin(\frac{\pi\delta p}{2})]\sin^2(\frac{\pi}{2}\cos(\frac{\pi\delta p}{2}))$ | Exact trigonometric factorization around helical milestone $p=1$ |
| `angular_factor_fourth_order_bound` | $1 - \frac{\pi^6}{256}\delta p^4 \le \sin^2\alpha(1+\delta p) \le 1$ | Global non-perturbative fourth-order topological flatness bound |
| `maxwell_euler_lagrange_derivatives` | $\frac{\partial \mathcal{L}_{\mathrm{em}}}{\partial F} = -\frac{F}{2\mu_0},\ \frac{\partial \mathcal{L}_{\mathrm{em}}}{\partial A} = -J$ | Variational Maxwell field-equation derivatives |
| `phase_driver_euler_lagrange` | $I_p\ddot{p} + \frac{\partial V_{\mathrm{eff}}}{\partial p} = \frac{\partial W_{\mathrm{em}}}{\partial p}$ | Coupled internal phase-driver equation of motion |

---

## Citation

```bibtex
@software{Gantt2026_CGQED,
  author       = {Gantt, Andrew Casey},
  title        = {Cyclical Geometric Quantum Electrodynamics (CG-QED)},
  month        = dec,
  year         = 2026,
  publisher    = {Zenodo},
  version      = {v1.0.0},
  doi          = {10.5281/zenodo.NEW_ZENODO_ID},
  url          = {https://doi.org}
}
```

---

## Build & Verification Instructions

```bash
lake exe cache get
lake build
```
