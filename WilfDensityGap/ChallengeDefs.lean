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
# Shared definitions for the strict asymptotic Wilf density gap

This module mirrors the imports and definitions of `Challenge.lean` byte-for-byte
so that `Solution.lean` proves declarations with definitionally identical types
while keeping `Challenge.lean` free of project-local imports.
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

end WilfDensityGap
