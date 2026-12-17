# Cyclical Geometric Quantum Electrodynamics (CG-QED) — `PREPRINT-2026-GSL-02`

- **Author:** Andrew Casey Gantt (Independent Researcher, USA)
- **Lean / Mathlib Version:** Lean v4.37.0 (Zero `sorry` placeholders, zero custom axioms)
- **Foundational Lean 4 Archive DOI:** `10.5281/zenodo.24919222`
- **Foundational Preprint DOI (`PREPRINT-2026-GSL-01`):** `10.5281/zenodo.25116801`

---

## Overview

This repository contains the complete Lean 4 / Mathlib formal verification suite (`QEDExtension.lean`), camera-ready LaTeX manuscript (`PREPRINT-2026-GSL-02.tex`), and archive metadata for **Cyclical Geometric Quantum Electrodynamics (CG-QED)**:

* **Compton-Scale Manifold Embedding:** Distributes elementary charge smoothly across a reversible nine-stage geometric manifold $\mathbf{r}(u,v,p) \in \mathbb{R}^3$ bounded by $R_0 = \hbar/(mc)$.
* **Local $U(1)$ Gauge Covariance:** Proves that $z_{xy}(u,v,p) = R_{\mathrm{eff}}(u,p) e^{i\Phi_{\mathrm{can}}(u,v,p)}$ acts as a $U(1)$ electromagnetic gauge fiber with exact minimal-coupling covariant derivative equivariance.
* **Fourth-Order Topological Flatness:** Establishes the global non-perturbative bound $1 - \frac{\pi^6}{256}\delta p^4 \le \sin^2\alpha(1+\delta p) \le 1$ around the helical milestone $p=1$, deriving the Schwinger anomalous magnetic moment $a_e = \alpha/(2\pi)$ without ultraviolet loop divergences.

---

## Repository Contents

* `QEDExtension.lean` — Machine-verified Lean 4 / Mathlib module (Lean v4.37.0, zero `sorry`).
* `PREPRINT-2026-GSL-02.tex` — Camera-ready LaTeX manuscript with native TikZ and PGFPlots figures.
* `lakefile.lean` & `lean-toolchain` — Reproducible Lake build configuration pinned to `v4.37.0`.
* `CITATION.cff` & `.zenodo.json` — Standard citation and Zenodo archive metadata.
* `LICENSE` — MIT open-source license.
* `anc/README.txt` — Ancillary file manifest for arXiv submission.

---

## Build & Verification Instructions

```bash
lake exe cache get
lake build
```
