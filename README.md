# Cyclical Geometric Field Theory — Unified Lean 4 Formalization Suite (`v2.0.0`)

[![DOI](https://zenodo.org)](https://doi.org)

- **Author:** Andrew Casey Gantt (Independent Researcher, USA)
- **Permanent Archive DOI (All Versions):** `10.5281/zenodo.25362921` (https://doi.org)
- **Verification Environment:** Lean `v4.37.0` + Mathlib (Zero `sorry` placeholders, zero custom axioms)

## Verified Lean 4 Modules (9 Modules)
1. `QEDExtension.lean` — $U(1)$ gauge covariance, energy partition conservation, and Maxwell–manifold Euler–Lagrange conditions (`PREPRINT-2026-GSL-02`)
2. `TaylorFlatnessExtension.lean` — Explicit fourth-order Taylor expansion ($\pi^3/96$ cubic term) and $O(|\delta p|^5)$ remainder bound (`PREPRINT-2026-GSL-02`)
3. `ElectroweakExtension.lean` — Non-Abelian $SU(2)_L$ unitary doublet norm preservation, matrix covariant derivative equivariance, and chiral parity breaking (`PREPRINT-2026-GSL-03`)
4. `QuantizedActionFlux.lean` — Integer winding quantization ($n \in \mathbb{Z}$), Bohr–Sommerfeld action quantization ($J_\phi = nh$), superconducting flux quantum $\Phi_0 = h/(2e)$, and unimodular symplectic invariance (`PREPRINT-2026-GSL-04`)
5. `SpinStatisticsDiracSpinor.lean` — Clifford algebra $\mathrm{Cl}_{1,3}(\mathbb{R})$ Dirac $\gamma^\mu$ anticommutators, 4-component bispinor lift, $4\pi$ rotational periodicity, and Pauli exclusion (`PREPRINT-2026-GSL-05`)
6. `StrongColorSU3Extension.lean` — $\mathbb{Z}_3$ color-singlet neutrality ($1 + \omega + \omega^2 = 0$), balanced $\mathbb{C}^3$ color triplet, all 8 traceless Gell-Mann matrices, $\mathfrak{su}(3)$ commutators, and gluon gauge covariance (`PREPRINT-2026-GSL-06`)
7. `GeneralRelativityCurvature.lean` — Invariant $T^{00} = \rho_0$ stress-energy density, Dominant Energy Condition, 4D Einstein trace-reversal identity, and finite $r = 0$ potential/Kretschmann curvature (`PREPRINT-2026-GSL-07`)
8. `MultiBodyEntanglementScattering.lean` — Two-manifold $\mathbb{C}^2 \otimes \mathbb{C}^2$ tensor products, Bell singlet non-separability, linear-pinch ($p \in \{2,6\}$) pure kinetic channel, and Compton scattering shift bounds (`PREPRINT-2026-GSL-08`)
9. `CosmologicalVacuumExpansion.lean` — Odd-harmonic cosmic driver clock ($p = 0 \to 4 \to 8$), FLRW cosmic acceleration criterion ($w < -1/3$), de Sitter vacuum tension, and UV-finite Compton vacuum energy density (`PREPRINT-2026-GSL-09`)

## Citation
```bibtex
@software{gantt_2026_cyclical_geometric_suite,
  author       = {Gantt, Andrew Casey},
  title        = {Cyclical Geometric Field Theory: Unified Lean 4 Formalization Suite (v2.0.0)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2.0.0},
  doi          = {10.5281/zenodo.25362921},
  url          = {https://doi.org}
}
```

### Lattice Yang–Mills Extension (Module 10)
10. `LatticeSU3MassGapToy.lean` — Finite-volume Wilson plaquette gauge invariance, fundamental $SU(3)$ Casimir spectrum $C_2(\mathbf{3}) = \frac{4}{3}I_3$, and strong-coupling glueball mass gap $\Delta_{\text{gap}} = 3g_s^2 / R_0 > 0$ at Compton lattice spacing $a = R_0$.
12. `KoteckyPreissClusterExpansion.lean` — Kotecký–Preiss polymer convergence criterion ($\sum_{\gamma' 
ot\sim \gamma} \|z(\gamma')\|e^{a(\gamma')} \le a(\gamma)$), sub-unity activity suppression ($\|z(\gamma)\| < 1$), and volume-uniform strong-coupling bounds.
13. `AsymptoticFreedomRGScale.lean` — Pure-glue $SU(3)$ one-loop beta coefficient ($b_0 = 11/(16\pi^2) > 0$), monotonic asymptotic freedom ($g_s^2(a_1) < g_s^2(a_2)$ for $a_1 < a_2$), and dimensional transmutation scale invariance ($\Delta_{	ext{phys}} = c_{	ext{gap}}\Lambda_{	ext{QCD}} > 0$).
14. `BlockSpinRGStep.lean` — Gauge-covariant block-spin link composition, coarse plaquette trace invariance, and exponential Peierls suppression ($xp(-c/g_s^2)$) of large-field fluctuations.
15. `RGTransferMatrixGap.lean` — Transfer-matrix strict contraction ($\lambda_1 = e^{-a\Delta} \in (0,1)$), Kato–Weyl spectral gap stability ($\Delta_{	ext{eff}} \ge \Delta_0 - 2arepsilon$), and multi-scale infrared lower bound ($\Delta_N \ge \Delta_0 - arepsilon_{	ext{tot}} > 0$).
16. `RGRemainderContraction.lean` — Geometric contraction of irrelevant RG remainders ($arepsilon_{k+1} \le qarepsilon_k \implies \sum arepsilon_k \le rac{arepsilon_0}{1-q} < \Delta_0$), discharging Module 15's summability hypothesis.
17. `ContinuumSchwingerSO4.lean` — Dyadic continuum convergence ($a_k = a_0/2^k 	o 0$), exact $SO(4)$ rotational invariance restoration ($S_\infty(Rx) = S_\infty(x)$), and continuum Osterwalder–Schrader reflection positivity.
18. `OSReconstructionWightman.lean` — Osterwalder–Schrader Cauchy–Schwarz inequality, GNS null-subspace linearity, strict contraction semigroup ($e^{-\Delta_{	ext{phys}}t}\Vert\psi\Vert < \Vert\psi\Vert$), and connected 4-point non-triviality ($S_4^c 
eq 0$).
19. `HaarPlaquetteAnisotropyBound.lean` — Normalized Haar-measure triangle bound, quadratic-to-linear hypercubic anisotropy domination ($K_{	ext{aniso}} a_k^2 \le K_{	ext{rot}} a_k$), and Haar-integrated Schwinger anisotropy bound discharging Module 17.
20. `ConnectedFourPointNonTriviality.lean` — Ursell connected 4-point cumulant ($S_4^c = S_4 - 3S_2^2$), compact group excess-kurtosis bound ($S_4^c < 0$), and continuum persistence of interacting non-triviality ($|S_4^{c,\infty}| \ge c_{	ext{int}} > 0$).
21. `TwoLinkRGDecimationToy.lean` — Discrete 2-link Migdal–Kadanoff RG decimation flow ($c_{k+1} = c_k^2 \le q c_k$) and numerical crossover benchmark ($c_0 = q = 1/4, \Delta_0 = 1/2 \implies \Delta_\infty \ge 1/6 > 0$).
22. `FourDPlaquetteBianchiToy.lean` — 4D hypercubic 6-plaquette incidence ($2(D-1) = 6$), transverse Bianchi-perturbed RG decimation ($c^2 + \delta_{	ext{4D}} \le (q_0 + ta_{	ext{Bianchi}})c$), and 4D numerical contraction benchmark.
23. `LatticeBianchiIdentity3Cube.lean` — Exact non-Abelian 3-cube lattice Bianchi identity ($P_1 P_2 P_3 P_4 P_5 P_6 = I_3$) across all 12 directed edges and 6 oriented faces.
24. `CenterVortexZ3PlaquetteBound.lean` — Exact $Z_3$ center-vortex plaquette action barrier ($\Delta S_W = rac{3}{2}eta > 0$) and center-disordered confinement cancellation ($(1 + \omega + \omega^2)\mathrm{Tr}(U_\square)/3 = 0$).
