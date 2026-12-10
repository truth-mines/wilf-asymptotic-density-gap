module

public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Strict Asymptotic Wilf Density Gap and Refutation of Zhai's Limit Question

This challenge file states the machine-checked theorems establishing a strict asymptotic density
gap above `1 / e` for Wilf's conjecture in every fixed embedding dimension `e ≥ 3`:

- **Strict asymptotic Wilf density gap** (`strict_wilf_density_gap` and
  `strict_wilf_density_gap_real`): for every `e ≥ 3`, explicit rational constants `wilfGap e > 0`
  and `conductorCutoff e` satisfy `1 / e + wilfGap e < n(S) / c(S)` for every numerical semigroup
  `S` with `e(S) = e`, `m(S) > e`, and `c(S) > conductorCutoff e`.
- **Finiteness of Wilf counterexamples at fixed embedding dimension**
  (`finite_wilf_counterexamples_fixed_embedding_dim`): for every `e : ℕ`, only finitely many
  numerical semigroups of embedding dimension `e` violate `c(S) ≤ e * n(S)`.
- **Negative resolution of Zhai (2011, arXiv:1111.2779, §5, Question 1)**
  (`zhai_limit_exists_and_ge`, `zhai_limit_ne_inv`, and `zhaiF_eq_half_of_dim_two`): for every
  `e ≥ 3`, `L = lim_{M → ∞} F(M, e)` exists and satisfies `L ≥ 1 / e + wilfGap e > 1 / e`
  (hence `L ≠ 1 / e`), whereas `F(M, 2) = 1 / 2` identically for all `M`.
- **Finite quadratic conductor threshold** (`wilf_of_conductor_ge_quadratic_threshold`): for
  `e(S) ≥ 3` and `c(S) + m(S) - 1 ≥ m(S) * (e(S) - 2) * (m(S) - 1)`, `c(S) ≤ e(S) * n(S)`.

## Scope and definition notes

- `conductor`, `leftCount`, `multiplicity`, and `embeddingDim` are totalized on arbitrary
  `S : AddSubmonoid ℕ` via `sInf` and `Set.ncard`; all theorems restrict to genuine numerical
  semigroups `IsNumericalSemigroup S`, and `isMinimalGen_spec` certifies that
  `{x | IsMinimalGen S x}` is the unique finite minimal generating set of `S`.
- `exists_numericalSemigroup_with_embeddingDim_and_multiplicity` witnesses non-vacuity of the
  quantifier domains for all `2 ≤ e ≤ m` (including arbitrarily large `m ≤ c(S)`).
- The hypothesis `e(S) < m(S)` in `strict_wilf_density_gap` is sharp: the boundary family
  `⟨e, k*e + 1, …, k*e + e - 1⟩` has `e(S) = m(S) = e`, `c(S) = k*e → ∞`, and `n(S)/c(S) = 1/e`,
  while `wilf_of_multiplicity_eq_embeddingDim` proves `c(S) ≤ e(S) * n(S)` directly when `m = e`.
- In `zhaiDensitySet M e`, every `e ≥ 2` forces `0 < conductor S`, so no `0 / 0` division occurs
  for `e ≥ 2` (`zhaiF M 0` and `zhaiF M 1` are outside the scope of the theorems).
- Determining the exact value of `lim_{M → ∞} F(M, e)` for `e ≥ 3` and resolving Wilf's
  conjecture for all `e ≥ 5` (below the finite cutoff `conductorCutoff e`) remain open and
  outside the scope of this formalization.
-/

@[expose] public section

namespace WilfDensityGap

/-- A numerical semigroup is an additive submonoid of `ℕ` with finite complement in `ℕ`. -/
def IsNumericalSemigroup (S : AddSubmonoid ℕ) : Prop :=
  (Set.univ \ (S : Set ℕ)).Finite

/-- The conductor `c(S)`: the least `c : ℕ` such that every `x ≥ c` belongs to `S`
(totalized via `sInf` on `ℕ`). -/
noncomputable def conductor (S : AddSubmonoid ℕ) : ℕ :=
  sInf {c : ℕ | ∀ x : ℕ, c ≤ x → x ∈ S}

/-- The left-element count `n(S) = |S ∩ [0, c(S))|` (the number of sporadic elements of `S`). -/
noncomputable def leftCount (S : AddSubmonoid ℕ) : ℕ :=
  Set.ncard {x : ℕ | x < conductor S ∧ x ∈ S}

/-- The multiplicity `m(S)`: the least positive element of `S` (totalized via `sInf` on `ℕ`). -/
noncomputable def multiplicity (S : AddSubmonoid ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ x ∈ S}

/-- An irreducible (minimal) positive generator of `S`: a positive element of `S` not
expressible as a sum of two positive elements of `S`. -/
def IsMinimalGen (S : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x ∈ S ∧ ∀ a b : ℕ, a ∈ S → b ∈ S → 0 < a → 0 < b → x ≠ a + b

/-- The embedding dimension `e(S)`: the cardinality of `{x | IsMinimalGen S x}`. -/
noncomputable def embeddingDim (S : AddSubmonoid ℕ) : ℕ :=
  Set.ncard {x : ℕ | IsMinimalGen S x}

/-- Explicit mesh threshold `γ_d = 1 / (128 d (d + 1))`. -/
def wilfGamma (d : ℕ) : ℚ :=
  1 / (128 * (d : ℚ) * ((d : ℚ) + 1))

/-- Explicit simplex-volume ratio parameter `v_d = 1 / (4 (d + 1))`. -/
def wilfV (d : ℕ) : ℚ :=
  1 / (4 * ((d : ℚ) + 1))

/-- Explicit small-radius parameter `r_d = v_d * γ_d / 32`. -/
def wilfR (d : ℕ) : ℚ :=
  wilfV d * wilfGamma d / 32

/-- Explicit multiplicity threshold `M_0(d) = (1 + 1 / r_d)^d`. -/
def wilfM0 (d : ℕ) : ℚ :=
  (1 + 1 / wilfR d) ^ d

/-- Explicit uniform relative deficit constant
`δ_d = min { 1 / (2 M_0(d)), v_d, 2 v_d r_d, (γ_d / d) (γ_d^2 / 2)^d }` for `d = e - 1 ≥ 2`. -/
def wilfDelta (d : ℕ) : ℚ :=
  min (1 / (2 * wilfM0 d))
    (min (wilfV d)
      (min (2 * wilfV d * wilfR d)
        (wilfGamma d / (d : ℚ) * (wilfGamma d ^ 2 / 2) ^ d)))

/-- Explicit rational Wilf density gap `b_e = δ_{e - 1} / (2 e) > 0` (`e ≥ 3`). -/
def wilfGap (e : ℕ) : ℚ :=
  wilfDelta (e - 1) / (2 * (e : ℚ))

/-- Explicit rational conductor cutoff `C_e = (1 + 2 e / δ_{e - 1})^e - 1` (`e ≥ 3`). -/
def conductorCutoff (e : ℕ) : ℚ :=
  (1 + 2 * (e : ℚ) / wilfDelta (e - 1)) ^ e - 1

/-- Set of Wilf densities `n(S) / c(S)` over all numerical semigroups `S` of embedding
dimension `e` and multiplicity `m(S) > M`. For `e ≥ 2`, every such `S` has `0 < conductor S`. -/
def zhaiDensitySet (M e : ℕ) : Set ℝ :=
  {x : ℝ | ∃ S : AddSubmonoid ℕ,
    IsNumericalSemigroup S ∧
    embeddingDim S = e ∧
    M < multiplicity S ∧
    x = (leftCount S : ℝ) / (conductor S : ℝ)}

/-- Zhai's asymptotic density function `F(M, e) = inf { n(S) / c(S) : e(S) = e, m(S) > M }`
(Zhai 2011, arXiv:1111.2779, §5, Question 1). -/
noncomputable def zhaiF (M e : ℕ) : ℝ :=
  sInf (zhaiDensitySet M e)

/-- Minimal-generator certification: for every numerical semigroup `S`, `{x | IsMinimalGen S x}`
is finite, generates `S`, and is contained in every generating set of `S`. -/
theorem isMinimalGen_spec (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    {x : ℕ | IsMinimalGen S x}.Finite ∧
    AddSubmonoid.closure {x : ℕ | IsMinimalGen S x} = S ∧
    ∀ G : Set ℕ, AddSubmonoid.closure G = S → {x : ℕ | IsMinimalGen S x} ⊆ G := by
  sorry

/-- Non-vacuity witness: for all `2 ≤ e ≤ m`, there exists a numerical semigroup `S` with
embedding dimension `e`, multiplicity `m`, and conductor `c(S) ≥ m`. -/
theorem exists_numericalSemigroup_with_embeddingDim_and_multiplicity {e m : ℕ}
    (he : 2 ≤ e) (hme : e ≤ m) :
    ∃ S : AddSubmonoid ℕ,
      IsNumericalSemigroup S ∧
      embeddingDim S = e ∧
      multiplicity S = m ∧
      m ≤ conductor S := by
  sorry

/-- Strict positivity of the explicit rational density gap `b_e = wilfGap e` for every `e ≥ 3`. -/
theorem wilfGap_pos {e : ℕ} (he : 3 ≤ e) : 0 < wilfGap e := by
  sorry

/-- Maximal-embedding-dimension boundary case: if `m(S) = e(S)`, then Wilf's inequality
`c(S) ≤ e(S) * n(S)` holds directly. -/
theorem wilf_of_multiplicity_eq_embeddingDim (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (hme : multiplicity S = embeddingDim S) :
    conductor S ≤ embeddingDim S * leftCount S := by
  sorry

/-- Classical Sylvester symmetry in embedding dimension `e(S) = 2`: `2 * n(S) = c(S)`. -/
theorem two_mul_leftCount_eq_conductor_of_embeddingDim_eq_two (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (he : embeddingDim S = 2) :
    2 * leftCount S = conductor S := by
  sorry

/-- Explicit finite quadratic conductor threshold: for every numerical semigroup `S` with
`e(S) ≥ 3` and `c(S) + m(S) - 1 ≥ m(S) * (e(S) - 2) * (m(S) - 1)`, Wilf's inequality
`c(S) ≤ e(S) * n(S)` holds. -/
theorem wilf_of_conductor_ge_quadratic_threshold (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (he3 : 3 ≤ embeddingDim S)
    (hcond : multiplicity S * (embeddingDim S - 2) * (multiplicity S - 1) ≤
      conductor S + multiplicity S - 1) :
    conductor S ≤ embeddingDim S * leftCount S := by
  sorry

/-- **Strict Asymptotic Wilf Density Gap (in `ℚ`)**: for every `e ≥ 3`, every numerical semigroup
`S` with `e(S) = e`, `m(S) > e`, and `c(S) > conductorCutoff e` satisfies
`1 / e + wilfGap e < n(S) / c(S)`. -/
theorem strict_wilf_density_gap (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (he : 3 ≤ embeddingDim S)
    (hm_gt : embeddingDim S < multiplicity S)
    (hc_gt : conductorCutoff (embeddingDim S) < (conductor S : ℚ)) :
    1 / (embeddingDim S : ℚ) + wilfGap (embeddingDim S) <
      (leftCount S : ℚ) / (conductor S : ℚ) := by
  sorry

/-- Real-valued formulation of the strict asymptotic Wilf density gap. -/
theorem strict_wilf_density_gap_real (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (he : 3 ≤ embeddingDim S)
    (hm_gt : embeddingDim S < multiplicity S)
    (hc_gt : (conductorCutoff (embeddingDim S) : ℝ) < (conductor S : ℝ)) :
    1 / (embeddingDim S : ℝ) + (wilfGap (embeddingDim S) : ℝ) <
      (leftCount S : ℝ) / (conductor S : ℝ) := by
  sorry

/-- **Finiteness of Wilf counterexamples at every fixed embedding dimension**: for every `e : ℕ`,
the set of numerical semigroups of embedding dimension `e` violating `c(S) ≤ e * n(S)` is
finite. -/
theorem finite_wilf_counterexamples_fixed_embedding_dim (e : ℕ) :
    ({S : AddSubmonoid ℕ | IsNumericalSemigroup S ∧
      embeddingDim S = e ∧ e * leftCount S < conductor S}).Finite := by
  sorry

/-- For embedding dimension `e = 2`, Zhai's function satisfies `F(M, 2) = 1 / 2` identically for
every `M`, hence `lim_{M → ∞} F(M, 2) = 1 / 2`. -/
theorem zhaiF_eq_half_of_dim_two (M : ℕ) : zhaiF M 2 = 1 / 2 := by
  sorry

/-- Existence and strict lower bound for Zhai's limiting density: for every `e ≥ 3`,
`lim_{M → ∞} F(M, e)` exists in `ℝ` and is at least `1 / e + wilfGap e`. -/
theorem zhai_limit_exists_and_ge {e : ℕ} (he : 3 ≤ e) :
    ∃ L : ℝ,
      Filter.Tendsto (fun M => zhaiF M e) Filter.atTop (nhds L) ∧
      1 / (e : ℝ) + (wilfGap e : ℝ) ≤ L := by
  sorry

/-- **Negative resolution of Zhai (2011, arXiv:1111.2779, §5, Question 1)**: for every `e ≥ 3`,
the limit `L = lim_{M → ∞} F(M, e)` satisfies `L ≠ 1 / e` (specifically `1 / e < L`). -/
theorem zhai_limit_ne_inv {e : ℕ} (he : 3 ≤ e) {L : ℝ}
    (hL : Filter.Tendsto (fun M => zhaiF M e) Filter.atTop (nhds L)) :
    L ≠ 1 / (e : ℝ) := by
  sorry

end WilfDensityGap
