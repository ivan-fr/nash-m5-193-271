# Improved Bounds on Regular Nash Equilibria in Five- and Higher-Player Binary Games

[![CI](https://github.com/ivan-fr/nash-m5-193-271/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/nash-m5-193-271/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24853534.svg)](https://doi.org/10.5281/zenodo.24853534)

**Author:** Ivan Besevic (ESIEE-IT, Pontoise, France — ORCID `0009-0004-4124-1465`)

This repository contains the paper, certified box data, standalone exact Python cross-checkers, and a **complete end-to-end Lean 4.36.0 formalization** (11 modules, 38 audited theorems, zero `sorry`, zero `native_decide`, standard axioms only) establishing:

$$193 \;\le\; \mu_5 \;\le\; 271$$

together with a self-contained formal proof of $\mu_3 = 9$ and strictly improved upper bounds on $\mu_m$ (the maximum number of regular Nash equilibria in a nondegenerate $m$-player binary-action normal-form game) for **every** $m \ge 5$. In particular, $193 \le \mu_5$ strictly refutes the optimality conjecture of Hertling and Vujić (`arXiv:2412.17890`, December 2024; $37$ for $m = 4$ and $185$ for $m = 5$, printed as $187$ in their summary table), and $193 \le \mu_5 \le 271$ tightens both sides of $191 \le \mu_5 \le 275$ reported by `twinheterodox` (`hexagon:2612.00235v1`, December 2026). Every proof in this repository—including $\mu_3 = 9$, all six cases $k \in \{0, \dots, 5\}$ of $\mu_5 \le 271$, the global 3-face baseline $L_m \le U_m$, and our all-$m$ Vandermonde lifting—is completely self-contained and verified inside the Lean 4 kernel with zero Python, MILP, or SAT dependence.

---

## Main Results

### 1. New Lower Bound: $193 \le \mu_5$

An explicit integer 5-player binary payoff-difference table $T_{193}$ (stored in [`cert_193_boxes.json`](cert_193_boxes.json), [`lean/NashM5/Basic.lean`](lean/NashM5/Basic.lean), and Table 1 of [`paper/nash_m5_193_271.tex`](paper/nash_m5_193_271.tex)) achieves **193 regular Nash equilibria**:

| Support size $k$ | 0 (pure) | 1 | 2 | 3 | 4 | 5 (completely mixed) | **Total** |
|---|---:|---:|---:|---:|---:|---:|---:|
| Count $n_k$ | 16 | 0 | 40 | 40 | 56 | 41 | **193** |

- 4-mixer facet breakdown across the 10 four-faces: `[2, 7, 6, 8, 6, 7, 2, 7, 2, 9]` (sum `56`, including a maximal `9`-equilibrium facet).
- Minimum strict inactive margin $> 10.87$, minimum $|\det J_S| > 4.59 \times 10^6$, minimum pairwise separation $> 0.0094$, Harsanyi topological index sum $+1$.
- Strictly refutes the Hertling–Vujić optimality conjecture (`arXiv:2412.17890`, $185$ for $m = 5$) and improves upon `twinheterodox` ($191$).
- End-to-end certified in **pure Lean 4.36.0** (`NashM5/Krawczyk.lean` + `NashM5/Cert193.lean`, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) AND independently verified in exact rational arithmetic by [`verify_193_exact.py`](verify_193_exact.py) (`< 0.5s`, worst Krawczyk contraction $q \le 8.24 \times 10^{-9}$).

### 2. New Upper Bound: $\mu_5 \le 271$ ($L_5 \le 138$) — 100% Pure Lean 4

Using an unconditional universal additive square charge $2 s_{\min}(F) \ge c_{\mathrm{univ},2}(F)$ across all 4096 sign patterns of $Q_3$, the exact tight-face congruence $2 s_{\min}(F) = c_{\mathrm{univ},2}(F) \implies h_F \equiv s_{\min}(F) \pmod{4}$, an asymmetric Pareto one-constant charge, a formal Type-A-to-Type-B square-coupling lower bound on `ValidQ5Game`, an analytic edge-isoperimetric dichotomy on $Q_4$, and exact $B_5$/$\mathbb{Z}_2^4$ symmetry reduction across all six nonconstant-player regimes $k \in \{0, 1, 2, 3, 4, 5\}$, we prove completely inside the Lean 4 kernel (`q5_coupled_defect_ge_31`, `q5_valid_defect_ge_36`, `mu5_le_271_master`):

$$\sum_{F \in \mathcal{F}_3(Q_5)} s_F + \sum_{v \in Q_5} e_5(d_v) \;\ge\; 36 \implies L_5 = n_0 + n_2 + n_3 \;\le\; 138 \implies \mu_5 \;\le\; 271.$$

### 3. All-$m$ Vandermonde 5-Face Defect Lifting ($m \ge 5$)

Summing the 5-face defect lower bound $36$ over all $2^{m-5}\binom{m}{5}$ five-faces of $Q_m$ and applying the Vandermonde identity $E_5(m, d) = 2\binom{m}{5} - d\binom{m-1}{4} + \binom{d}{3}\binom{m-3}{2} - 6\binom{d}{5}$ cancels the cubic vertex term $\binom{d}{3}\binom{m-3}{2}$ identically and yields the closed-form reduction below the self-contained 3-face baseline $U_m$ (derived from scratch in Proposition 8 of the paper, with $e_m(d) \ge 0$ proved in Lean 4 as `em_nonneg` and chained directly from `ValidQ5Game` on every 5-face via `vandermonde_lift_from_valid_q5`):

$$10\,(U_m - L_m) \;\ge\; \begin{cases} 2^{m-5}\,m(m+9) & (m \ge 6 \text{ even}), \\ 2^{m-5}\,(m-1)(m+10) & (m \ge 5 \text{ odd}), \end{cases}$$

giving a strict $\Theta(2^{m-5} m^2)$ improvement for **every** $m \ge 5$ (formalized completely in [`lean/NashM5/VandermondeLift.lean`](lean/NashM5/VandermondeLift.lean) and [`lean/NashM5/MasterBound.lean`](lean/NashM5/MasterBound.lean)):

| $m$ | $U_m$ | Drop $\Delta_m$ | New $L_m \le$ | 3-face baseline $\mu_m \le$ ($U_m$) | **New $\mu_m \le$** | Gain vs $U_m$ |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 144 | 6 | 138 | 277 *(275 in `twinheterodox`)* | **271** | $-6$ *($-4$)* |
| 6 | 512 | 18 | 494 | 1845 | **1827** | $-18$ |
| 7 | 1648 | 41 | 1607 | 13427 | **13387** | $-40$ |
| 8 | 4992 | 109 | 4883 | 108961 | **108851** | $-110$ |
| 9 | 14336 | 244 | 14092 | 984873 | **984629** | $-244$ |
| 10 | 39680 | 608 | 39072 | 9860517 | **9859909** | $-608$ |

---

## Verification Scope

Every proof step is verified end-to-end inside the **Lean 4.36.0 kernel** (no `sorry`, no `admit`, no `native_decide`, standard axioms only); standalone exact Python scripts provide independent cross-checks:

| Result / Component | Lean 4.36.0 (kernel, no `native_decide`) | Independent Exact Python Cross-Check |
|---|---|---|
| Self-contained $\mu_3 = 9$ ($9 \le \mu_3 \le 9$) | End-to-end (`Mu3Lower.lean`: `lower_bound_mu3_9` via $T_9 = (-2,3,3,-4)$; `UpperBound271.lean`: `mu3_le_nine`) | `verify_upper_bound_271_independent.py` |
| Lower bound $193 \le \mu_5$ (`T193`) | End-to-end (`Basic.lean`, `Krawczyk.lean`, `Cert193.lean`: `lower_bound_193`) | `verify_193_exact.py` (`< 0.5s`, exact `Fraction`) |
| $Q_3$ 4096-pattern audit, charges, mod-4 law, `ValidQ5Game`, Type-A/B coupling, $B_5$ invariance, $Q_4$ dichotomy | End-to-end (`UpperBound271.lean`, `Q5Model.lean`: `parallel_triple_coupling_le_sum_slack`, `maxCouplingBonus_le_sum_slack`) | `verify_upper_bound_271.py` + `verify_upper_bound_271_independent.py` |
| All six cases $k \in \{0, 1, 2, 3, 4, 5\}$ & unified $\mu_5 \le 271$ | End-to-end (`CaseK2.lean`, `CaseK3.lean`, `CaseK4.lean`, `MasterBound.lean`: `q5_coupled_defect_ge_31`, `q5_valid_defect_ge_36`, `mu5_le_271_master`) | `verify_upper_bound_271.py` (`~10s`, NumPy) + `verify_upper_bound_271_independent.py` (`~4s`, pure stdlib) |
| Self-contained $e_m(d) \ge 0$ & all-$m$ Vandermonde lifting ($\forall m \ge 5$) | End-to-end (`VandermondeLift.lean` + `MasterBound.lean`: `em_nonneg`, `vandermonde_lift_from_valid_q5`, `concrete_upper_bounds`) | `verify_upper_bound_271.py` + `verify_upper_bound_271_independent.py` |

---

## Reproducing All Checks

### 1. Exact Python verifiers (zero external solvers)

```bash
python3 verify_193_exact.py
python3 verify_upper_bound_271.py
python3 verify_upper_bound_271_independent.py
```

### 2. Lean 4.36.0 formalization & axiom audit

```bash
cd lean
lake exe cache get
lake build NashM5
```

All **38 audited theorems** across all **11 modules** in `lean/NashM5.lean` depend exclusively on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.

---

## Repository Contents

- [`paper/nash_m5_193_271.tex`](paper/nash_m5_193_271.tex), [`paper/nash_m5_193_271.pdf`](paper/nash_m5_193_271.pdf): Complete self-contained paper with full proofs and Table of $T_{193}$.
- [`cert_193_boxes.json`](cert_193_boxes.json): Exact dyadic rational box certificates ($2^{-48}$ radius, $2^{96}$ denominator) for all 193 equilibria of $T_{193}$.
- [`verify_193_exact.py`](verify_193_exact.py): Standalone exact rational $\ell_\infty$-Krawczyk cross-checker (zero floats, zero external solvers).
- [`verify_upper_bound_271.py`](verify_upper_bound_271.py): Standalone exact integer cross-checker (NumPy) for all cases $k \in \{0, \dots, 5\}$ and all-$m$ lifting (zero MILP/SAT).
- [`verify_upper_bound_271_independent.py`](verify_upper_bound_271_independent.py): Completely independent zero-dependency pure-stdlib cross-checker verifying $\mu_3 \le 9$, all 4096 $Q_3$ patterns, all 65,534 $Q_4$ functions, all six cases $k \in \{0, \dots, 5\}$, and all-$m$ bounds from scratch.
- [`lean/NashM5/`](lean/NashM5/): Self-contained Lean 4.36.0 formalization across 11 modules (`Basic.lean`, `Mu3Lower.lean`, `Krawczyk.lean`, `Cert193.lean`, `UpperBound271.lean`, `VandermondeLift.lean`, `Q5Model.lean`, `CaseK2.lean`, `CaseK3.lean`, `CaseK4.lean`, `MasterBound.lean`, and root audit `NashM5.lean`).
- [`.github/workflows/ci.yml`](.github/workflows/ci.yml): Automated CI running all three Python cross-checkers, full 11-module Lean 4 build, 38-theorem strict axiom audit, and forbidden-keyword checks.
