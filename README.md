# Strict Asymptotic Wilf Density Gap and Refutation of Zhai's Limit Question

A standalone Lean 4 (`v4.35.0`) formalization over Mathlib proving a **strict asymptotic density gap** above $1/e$ for Wilf's conjecture in every fixed embedding dimension $e \ge 3$, establishing **finiteness of Wilf counterexamples at every fixed embedding dimension**, and **negatively resolving Question 1 of Zhai (2011, Section 5)**.

## Mathematical Results

Let $S \subseteq \mathbb{N}$ be a numerical semigroup (an additive submonoid of $\mathbb{N}$ with finite complement), with:

- conductor $c(S) = \min \{ c \in \mathbb{N} : \forall x \ge c,\ x \in S \}$,
- left-element (sporadic) count $n(S) = |S \cap [0, c(S))|$,
- multiplicity $m(S) = \min (S \setminus \{0\})$,
- embedding dimension $e(S)$, the cardinality of its unique minimal generating set.

Wilf's conjecture (1978) asserts that $c(S) \le e(S)\, n(S)$, equivalently $n(S)/c(S) \ge 1/e(S)$ whenever $c(S) > 0$. Zhai (2011, `arXiv:1111.2779`, Theorem 2) proved that for each fixed $e$ and $\varepsilon > 0$, all but finitely many numerical semigroups of embedding dimension $e$ satisfy $n(S)/c(S) > 1/e - \varepsilon$, and asked (Section 5, Question 1) whether
$$F(M, e) := \inf \left\{ \frac{n(S)}{c(S)} : e(S) = e,\ m(S) > M \right\}$$
converges to $1/e$ as $M \to \infty$.

This formalization establishes explicit positive rational constants $b_e = \mathrm{wilfGap}(e) > 0$ and $C_e = \mathrm{conductorCutoff}(e) > 0$ (for $e \ge 3$) and proves:

1. **Strict asymptotic Wilf density gap** (`WilfDensityGap.strict_wilf_density_gap`, `WilfDensityGap.strict_wilf_density_gap_real`): for every $e \ge 3$ and every numerical semigroup $S$ with $e(S) = e$, $m(S) > e$, and $c(S) > C_e$,
   $$\frac{n(S)}{c(S)} > \frac{1}{e} + b_e.$$
   The hypothesis $m(S) > e(S)$ is sharp: maximal-embedding-dimension semigroups $\langle e, ke+1, \dots, ke+e-1 \rangle$ have $e(S) = m(S) = e$, $c(S) = ke \to \infty$, and $n(S)/c(S) = 1/e$ identically, while `wilf_of_multiplicity_eq_embeddingDim` proves $c(S) \le e(S)\, n(S)$ directly whenever $m(S) = e(S)$.
2. **Finiteness of Wilf counterexamples at fixed embedding dimension** (`WilfDensityGap.finite_wilf_counterexamples_fixed_embedding_dim`): for every $e \in \mathbb{N}$, the set
   $$\{ S \text{ numerical semigroup} : e(S) = e \text{ and } e \cdot n(S) < c(S) \}$$
   is finite.
3. **Negative resolution of Zhai's limit question** (`WilfDensityGap.zhai_limit_exists_and_ge`, `WilfDensityGap.zhai_limit_ne_inv`, `WilfDensityGap.zhaiF_eq_half_of_dim_two`):
   - For $e = 2$, $F(M, 2) = 1/2$ for all $M$.
   - For every $e \ge 3$, $L = \lim_{M \to \infty} F(M, e)$ exists in $\mathbb{R}$ and satisfies $L \ge 1/e + b_e > 1/e$, hence $L \ne 1/e$.
4. **Finite quadratic conductor threshold** (`WilfDensityGap.wilf_of_conductor_ge_quadratic_threshold`): for every numerical semigroup $S$ with $e(S) \ge 3$ and $c(S) + m(S) - 1 \ge m(S)(e(S) - 2)(m(S) - 1)$, $c(S) \le e(S)\, n(S)$.
5. **Definition and non-vacuity certifications** (`WilfDensityGap.isMinimalGen_spec`, `WilfDensityGap.exists_numericalSemigroup_with_embeddingDim_and_multiplicity`, `WilfDensityGap.wilfGap_pos`, `WilfDensityGap.two_mul_leftCount_eq_conductor_of_embeddingDim_eq_two`).

## Proof Architecture

| Module | Role |
|---|---|
| `Challenge.lean` | Self-contained, Mathlib-only specification of all definitions and the 12 headline theorems (0 `_private` constants). |
| `WilfDensityGap/ChallengeDefs.lean` | Byte-identical copy of the header and definitions in `Challenge.lean`. |
| `WilfDensityGap/Basic.lean` | Numerical semigroups, conductor, multiplicity, minimal generators, interval semigroup witness, and bridge equalities to the proof-free `Challenge.lean` definitions. |
| `WilfDensityGap/Apery.lean` | Apéry set modulo $m(S)$, genus formula, Sylvester symmetry for $e = 2$, lexicographically first Apéry downset $B \subseteq \mathbb{N}^d$, fiber-reflection involution, and exact Wilf surplus / left-count identities. |
| `WilfDensityGap/FiniteDefect.lean` | Discrete simplices, sharp weighted defect lower bound $H \ge \beta / 2$ for non-simplex downsets, discrete simplex SDR obstruction, and the quadratic conductor threshold. |
| `WilfDensityGap/MeshSweep.lean` | Explicit rational constants, mesh-regularity bound (`all_mesh_lt_gamma`), and the discrete two-sweep fiber-refresh covering lemma (`mesh_simplex_subset_downset`). |
| `WilfDensityGap/UniformDeficit.lean` | Signed-bipyramid binomial packing contradiction and the uniform relative deficit theorem $\eta \ge \delta_d > 0$ independent of $m(S)$. |
| `WilfDensityGap/Main.lean` | Zhai's factorization bound, strict asymptotic density gap, finiteness of counterexamples, Zhai's limit theorems, and the 12 public `WilfDensityGap.*` theorems. |
| `WilfDensityGap.lean` / `Solution.lean` | Root library and Palomar Comparator solution entry point. |

## Scope Boundaries

- The explicit rational cutoff $C_e = \mathrm{conductorCutoff}(e)$ grows rapidly with $e$ (for instance, $C_5$ has over 160 decimal digits), so enumerating the finite range $c(S) \le C_e$ for general $e \ge 5$ is out of scope.
- Computing the exact value of $\lim_{M \to \infty} F(M, e)$ for $e \ge 3$ and resolving Wilf's conjecture for all $e \ge 5$ remain open and outside the scope of this formalization.

## Verification

Requires Lean 4 `v4.35.0` (managed by `elan` via `lean-toolchain`):

```bash
lake build Challenge Solution
lake comparator --config comparator.json
```

All 12 theorems in `comparator.json` depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` outside `Challenge.lean` and zero `native_decide`.

## License

MIT License (see `LICENSE`).
