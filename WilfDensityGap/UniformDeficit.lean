module

public import WilfDensityGap.MeshSweep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
open Classical

namespace WilfDensityGap.Internal

open WilfDensityGap (IsNumericalSemigroup IsMinimalGen wilfGamma wilfV wilfR wilfM0 wilfDelta wilfGap conductorCutoff)

/-!
## Section 4.3: Signed-Bipyramid Binomial Packing Contradiction and `η ≥ δ_d`
-/

theorem pow_le_factorial_mul_choose_sub {n k c : ℕ} (hkc : k ≤ c) :
    (n - c) ^ k ≤ k.factorial * n.choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.descFactorial_succ]
    refine Nat.mul_le_mul (by omega) (ih (by omega))

theorem factorial_mul_choose_add_le_pow (u d : ℕ) :
    d.factorial * (u + d).choose d ≤ (u + d) ^ d := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have hgen : ∀ k : ℕ, (u + d).descFactorial k ≤ (u + d) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih
  exact hgen d

theorem sum_choose_card_eq_centralBinom (d : ℕ) :
    ∑ S : Finset (Fin d), d.choose S.card = (2 * d).choose d := by
  have huniv : (Finset.range (d + 1)).biUnion
      (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin d))) = Finset.univ := by
    ext S
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.mem_univ, iff_true]
    have hle : S.card ≤ d := by
      simpa using Finset.card_le_univ S
    exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1) : Set ℕ)
      (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin d))) := by
    intro j1 _ j2 _ hne
    change Disjoint (Finset.powersetCard j1 (Finset.univ : Finset (Fin d)))
      (Finset.powersetCard j2 (Finset.univ : Finset (Fin d)))
    rw [Finset.disjoint_left]
    intro S h1 h2
    have hc1 := (Finset.mem_powersetCard.mp h1).2
    have hc2 := (Finset.mem_powersetCard.mp h2).2
    exact hne (hc1.symm.trans hc2)
  rw [← huniv, Finset.sum_biUnion hdisj]
  have hinner : ∀ j ∈ Finset.range (d + 1),
      ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin d)), d.choose S.card =
        d.choose j * d.choose j := by
    intro j _
    have hcongr : ∀ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin d)),
        d.choose S.card = d.choose j :=
      fun S hS => congrArg d.choose (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner]
  have h2d : 2 * d = d + d := by ring
  rw [h2d, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj_le : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [Nat.choose_symm hj_le]

/-- Discrete signed bipyramid `K^ℤ_H = {k : Fin d → ℤ | ∑ k_i^+ ≤ H ∧ ∑ k_i^- ≤ H}`. -/
def signedBipyramid (d H : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(H : ℤ)) (H : ℤ))).filter
    (fun k => (∑ i : Fin d, (k i).toNat ≤ H) ∧ (∑ i : Fin d, (-k i).toNat ≤ H))

theorem mem_signedBipyramid {d H : ℕ} {k : Fin d → ℤ} :
    k ∈ signedBipyramid d H ↔
      (∑ i : Fin d, (k i).toNat ≤ H) ∧ (∑ i : Fin d, (-k i).toNat ≤ H) := by
  unfold signedBipyramid
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨hpos, hneg⟩
    refine ⟨fun i => ?_, hpos, hneg⟩
    have hi_pos : (k i).toNat ≤ H :=
      le_trans (Finset.single_le_sum (f := fun j : Fin d => (k j).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hpos
    have hi_neg : (-k i).toNat ≤ H :=
      le_trans (Finset.single_le_sum (f := fun j : Fin d => (-k j).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hneg
    omega

/-- Signed-bipyramid binomial lower bound:
`binom(2 d, d) * (H - d)^d ≤ d! * |signedBipyramid d H|` whenever `d ≤ H`. -/
theorem centralBinom_mul_pow_le_factorial_mul_card_signedBipyramid {d H : ℕ} (hdH : d ≤ H) :
    (2 * d).choose d * (H - d) ^ d ≤ d.factorial * (signedBipyramid d H).card := by
  let mkVec : ∀ (S : Finset (Fin d)),
      ((Fin S.card → ℕ) × (Fin Sᶜ.card → ℕ)) → (Fin d → ℤ) :=
    fun S p i =>
      if hi : i ∈ S then
        -(((p.1 (S.equivFin ⟨i, hi⟩) : ℕ) : ℤ) + 1)
      else
        ((p.2 (Sᶜ.equivFin ⟨i, Finset.mem_compl.mpr hi⟩) : ℕ) : ℤ)
  let fib : Finset (Fin d) → Finset (Fin d → ℤ) := fun S =>
    (simplex S.card (H - S.card) ×ˢ simplex Sᶜ.card H).image (mkVec S)
  have hnegSupp : ∀ (S : Finset (Fin d)) (p : (Fin S.card → ℕ) × (Fin Sᶜ.card → ℕ)),
      Finset.univ.filter (fun i : Fin d => mkVec S p i < 0) = S := by
    intro S p
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkVec]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceDIte]
      exact iff_of_true (by omega) trivial
    · simp only [hi, ↓reduceDIte]
      exact iff_of_false (by omega) not_false
  have hfib_sub : (Finset.univ : Finset (Finset (Fin d))).biUnion fib ⊆ signedBipyramid d H := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨S, _, hkS⟩
    rcases Finset.mem_image.mp hkS with ⟨⟨u, w⟩, huw, rfl⟩
    rcases Finset.mem_product.mp huw with ⟨hu, hw⟩
    have hu_sum : ∑ t : Fin S.card, u t ≤ H - S.card := mem_simplex_iff.mp hu
    have hw_sum : ∑ t : Fin Sᶜ.card, w t ≤ H := mem_simplex_iff.mp hw
    have hS_le_d : S.card ≤ d := by simpa using Finset.card_le_univ S
    rw [mem_signedBipyramid]
    constructor
    · rw [← Finset.sum_add_sum_compl S]
      have hS0 : ∑ i ∈ S, (mkVec S (u, w) i).toNat = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        dsimp only [mkVec]; simp only [hi, ↓reduceDIte]; omega
      have hSc : ∑ i ∈ Sᶜ, (mkVec S (u, w) i).toNat = ∑ t : Fin Sᶜ.card, w t := by
        rw [← Finset.sum_coe_sort Sᶜ]
        refine Fintype.sum_equiv Sᶜ.equivFin _ _ (fun x => ?_)
        have hx_not : x.1 ∉ S := Finset.mem_compl.mp x.2
        dsimp only [mkVec]
        simp only [hx_not, ↓reduceDIte]
        have hsub : (⟨x.1, Finset.mem_compl.mpr hx_not⟩ : {i // i ∈ Sᶜ}) = x := Subtype.ext rfl
        rw [hsub]
        omega
      rw [hS0, zero_add, hSc]
      exact hw_sum
    · rw [← Finset.sum_add_sum_compl S]
      have hSc0 : ∑ i ∈ Sᶜ, (-mkVec S (u, w) i).toNat = 0 := by
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have hi_not : i ∉ S := Finset.mem_compl.mp hi
        dsimp only [mkVec]; simp only [hi_not, ↓reduceDIte]; omega
      have hS1 : ∑ i ∈ S, (-mkVec S (u, w) i).toNat = (∑ t : Fin S.card, u t) + S.card := by
        have h1 : ∑ i ∈ S, (-mkVec S (u, w) i).toNat =
            ∑ t : Fin S.card, (u t + 1) := by
          rw [← Finset.sum_coe_sort S]
          refine Fintype.sum_equiv S.equivFin _ _ (fun x => ?_)
          have hx_in : x.1 ∈ S := x.2
          dsimp only [mkVec]
          simp only [hx_in, ↓reduceDIte]
          have hsub : (⟨x.1, hx_in⟩ : {i // i ∈ S}) = x := Subtype.ext rfl
          rw [hsub]
          omega
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      rw [hS1, hSc0, add_zero]
      omega
  have hfib_disj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Finset (Fin d))) : Set (Finset (Fin d))) fib := by
    intro S1 _ S2 _ hne
    change Disjoint (fib S1) (fib S2)
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rcases Finset.mem_image.mp hk1 with ⟨p1, _, rfl⟩
    rcases Finset.mem_image.mp hk2 with ⟨p2, _, heq⟩
    apply hne
    rw [← hnegSupp S1 p1, ← heq, hnegSupp S2 p2]
  have hfib_inj : ∀ S : Finset (Fin d),
      Set.InjOn (mkVec S)
        ((simplex S.card (H - S.card) ×ˢ simplex Sᶜ.card H : Finset _) : Set _) := by
    intro S ⟨u1, w1⟩ _ ⟨u2, w2⟩ _ heq
    have hu_eq : u1 = u2 := by
      funext t
      let x := S.equivFin.symm t
      have hx : x.1 ∈ S := x.2
      have hval := congrFun heq x.1
      dsimp only [mkVec] at hval
      simp only [hx, ↓reduceDIte] at hval
      have hsub : (⟨x.1, hx⟩ : {i // i ∈ S}) = x := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply] at hval
      omega
    have hw_eq : w1 = w2 := by
      funext t
      let x := Sᶜ.equivFin.symm t
      have hx_not : x.1 ∉ S := Finset.mem_compl.mp x.2
      have hval := congrFun heq x.1
      dsimp only [mkVec] at hval
      simp only [hx_not, ↓reduceDIte] at hval
      have hsub : (⟨x.1, Finset.mem_compl.mpr hx_not⟩ : {i // i ∈ Sᶜ}) = x := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply] at hval
      omega
    exact Prod.ext hu_eq hw_eq
  have hterm_le : ∀ S : Finset (Fin d),
      d.choose S.card * (H - d) ^ d ≤ d.factorial * (fib S).card := by
    intro S
    set j := S.card
    have hj_le : j ≤ d := by simpa [j] using Finset.card_le_univ S
    have hSc_card : Sᶜ.card = d - j := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hfib_c : (fib S).card = H.choose j * (H + (d - j)).choose (d - j) := by
      dsimp only [fib]
      rw [Finset.card_image_of_injOn (hfib_inj S), Finset.card_product,
        card_simplex, card_simplex, hSc_card]
      have hHj : H - j + j = H := by omega
      rw [hHj]
    have hfact_split : d.factorial = d.choose j * j.factorial * (d - j).factorial :=
      (Nat.choose_mul_factorial_mul_factorial hj_le).symm
    have h1 : (H - d) ^ j ≤ j.factorial * H.choose j :=
      pow_le_factorial_mul_choose_sub hj_le
    have h2 : (H - d) ^ (d - j) ≤ (d - j).factorial * (H + (d - j)).choose (d - j) := by
      have hsub_eq : (H + (d - j)) - (2 * d - j) = H - d := by omega
      rw [← hsub_eq]
      exact pow_le_factorial_mul_choose_sub (by omega)
    have hpow_split : (H - d) ^ d = (H - d) ^ j * (H - d) ^ (d - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_le]
    calc d.choose j * (H - d) ^ d
        = d.choose j * ((H - d) ^ j * (H - d) ^ (d - j)) := by rw [hpow_split]
      _ ≤ d.choose j * ((j.factorial * H.choose j) *
            ((d - j).factorial * (H + (d - j)).choose (d - j))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = (d.choose j * j.factorial * (d - j).factorial) *
            (H.choose j * (H + (d - j)).choose (d - j)) := by ring
      _ = d.factorial * (fib S).card := by rw [← hfact_split, ← hfib_c]
  calc (2 * d).choose d * (H - d) ^ d
      = (∑ S : Finset (Fin d), d.choose S.card) * (H - d) ^ d := by
          rw [sum_choose_card_eq_centralBinom]
    _ = ∑ S : Finset (Fin d), d.choose S.card * (H - d) ^ d := Finset.sum_mul _ _ _
    _ ≤ ∑ S : Finset (Fin d), d.factorial * (fib S).card :=
          Finset.sum_le_sum (fun S _ => hterm_le S)
    _ = d.factorial * ∑ S : Finset (Fin d), (fib S).card := (Finset.mul_sum _ _ _).symm
    _ = d.factorial * ((Finset.univ : Finset (Finset (Fin d))).biUnion fib).card := by
          rw [Finset.card_biUnion hfib_disj]
    _ ≤ d.factorial * (signedBipyramid d H).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hfib_sub)

theorem centralBinom_div_two_pow_ge {d : ℕ} (hd : 2 ≤ d) :
    (3 : ℚ) / 2 ≤ ((2 * d).choose d : ℚ) / (2 : ℚ) ^ d := by
  have hnat : ∀ n : ℕ, 2 ≤ n → 3 * 2 ^ (n - 1) ≤ (2 * n).choose n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    clear hn
    induction m with
    | zero => decide
    | succ m ih =>
      have hstep : 2 * (2 * (m + 2)).choose (m + 2) ≤ (2 * (m + 3)).choose (m + 3) := by
        have htop : 2 * (m + 3) = (2 * (m + 2) + 1) + 1 := by omega
        have hbot : m + 3 = (m + 2) + 1 := by omega
        have hm2 : m + 2 = (m + 1) + 1 := by omega
        rw [htop, hbot, Nat.choose_succ_succ]
        have hL : (2 * (m + 2) + 1).choose (m + 2) =
            (2 * (m + 2)).choose (m + 1) + (2 * (m + 2)).choose (m + 2) := by
          conv_lhs => rw [hm2, Nat.choose_succ_succ, ← hm2]
        have hR : (2 * (m + 2) + 1).choose ((m + 2) + 1) =
            (2 * (m + 2)).choose (m + 2) + (2 * (m + 2)).choose ((m + 2) + 1) :=
          Nat.choose_succ_succ _ _
        rw [hL, hR]
        omega
      have hexp : m + 3 - 1 = (m + 2 - 1) + 1 := by omega
      rw [hexp, pow_succ]
      calc 3 * (2 ^ (m + 2 - 1) * 2)
          = 2 * (3 * 2 ^ (m + 2 - 1)) := by ring
        _ ≤ 2 * (2 * (m + 2)).choose (m + 2) := Nat.mul_le_mul_left 2 ih
        _ ≤ (2 * (m + 3)).choose (m + 3) := hstep
  have hcast : (3 : ℚ) * (2 : ℚ) ^ (d - 1) ≤ ((2 * d).choose d : ℚ) := by
    exact_mod_cast hnat d hd
  have hpow : (2 : ℚ) ^ d = 2 * (2 : ℚ) ^ (d - 1) := by
    have hd_eq : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd_eq, pow_succ']
  rw [div_le_div_iff₀ (by norm_num) (by positivity), hpow]
  linarith only [hcast]

theorem one_sub_pow_ge_one_sub_mul {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℚ) * x ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := one_sub_pow_ge_one_sub_mul hx0 hx1 k
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hprod : (1 - (k : ℚ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith only [hx1])
      have hkx : 0 ≤ (k : ℚ) * (x * x) := by positivity
      nlinarith only [hprod, hkx]

theorem telescoping_upper_pow {d : ℕ} (hd : 2 ≤ d) :
    (1 + 1 / (128 * ((d : ℚ) + 1))) ^ d ≤ 128 / 127 := by
  set Mq : ℚ := 128 * ((d : ℚ) + 1)
  have hdQ : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hMq_pos : 0 < Mq := by dsimp only [Mq]; linarith only [hdQ]
  have hgen : ∀ k : ℕ, k ≤ d → (1 + 1 / Mq) ^ k ≤ Mq / (Mq - (k : ℚ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [ne_of_gt hMq_pos]
    | succ k ih =>
      intro hkd
      have hkQ : (k : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : k < d)
      have hden1 : 0 < Mq - (k : ℚ) := by dsimp only [Mq]; linarith only [hdQ, hkQ]
      have hden2 : 0 < Mq - ((k : ℚ) + 1) := by dsimp only [Mq]; linarith only [hdQ, hkQ]
      have hstep1 : 1 + 1 / Mq ≤ (Mq - (k : ℚ)) / (Mq - ((k : ℚ) + 1)) := by
        have h1 : 1 + 1 / Mq = (Mq + 1) / Mq := by field_simp [ne_of_gt hMq_pos]
        rw [h1, div_le_div_iff₀ hMq_pos hden2]
        have hnn : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
        nlinarith only [hnn]
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      calc (1 + 1 / Mq) ^ k * (1 + 1 / Mq)
          ≤ (Mq / (Mq - (k : ℚ))) * ((Mq - (k : ℚ)) / (Mq - ((k : ℚ) + 1))) :=
              mul_le_mul (ih (by omega)) hstep1 (by positivity) (by positivity)
        _ = Mq / (Mq - ((k : ℚ) + 1)) := by
              field_simp [ne_of_gt hden1, ne_of_gt hden2]
  have h_at_d := hgen d (le_refl d)
  refine le_trans h_at_d ?_
  have hden_d : 0 < Mq - (d : ℚ) := by dsimp only [Mq]; linarith only [hdQ]
  rw [div_le_div_iff₀ hden_d (by norm_num)]
  dsimp only [Mq]
  linarith only [hdQ]

/-- **Sub-lemma 4.3** (Residue injectivity contradicts the inner mesh simplex `t_d Δ`):
If `d ≥ 2`, `|B| = m > 0`, `g : Fin d → ℕ_{>0}`, `β > 0`, `w_g ≤ β` on `B`,
`λ_i = g_i / β < γ_d` for all `i`, `x ↦ w_g(x) mod m` is injective on `B`, and every
`y : Fin d → ℕ` with `w_λ(y) ≤ t_d` belongs to `B`, we obtain a contradiction. -/
theorem no_mesh_simplex_residue_sdr {d m β : ℕ} (hd : 2 ≤ d) (hm_pos : 0 < m) (hβ_pos : 0 < β)
    {B : Finset (Fin d → ℕ)} (hcard : B.card = m)
    {g : Fin d → ℕ} (hg_pos : ∀ i : Fin d, 0 < g i)
    (hB_ub : ∀ x ∈ B, weightN g x ≤ β)
    (hres_inj : Set.InjOn (fun x => weightN g x % m) (B : Set (Fin d → ℕ)))
    (hlam_lt : ∀ i : Fin d, ((g i : ℝ) / (β : ℝ)) < (wilfGamma d : ℝ))
    (hmesh_in : ∀ y : Fin d → ℕ,
      weightR (fun i => (g i : ℝ) / (β : ℝ)) y ≤ (wilfT d : ℝ) → y ∈ B) :
    False := by
  -- Integer scaling parameters:
  -- N = 131072 * d * (d + 1) * β, A_i = 131072 * d * (d + 1) * g_i
  let S0 : ℕ := 131072 * d * (d + 1)
  have hS0_pos : 0 < S0 := by dsimp only [S0]; positivity
  let N : ℕ := S0 * β
  have hN_pos : 0 < N := Nat.mul_pos hS0_pos hβ_pos
  let A : Fin d → ℕ := fun i => S0 * g i
  have hA_pos : ∀ i : Fin d, 0 < A i := fun i => Nat.mul_pos hS0_pos (hg_pos i)
  have hA_lt : ∀ i : Fin d, A i < 1024 * β := by
    intro i
    have hli := hlam_lt i
    have hγ_eq : (wilfGamma d : ℝ) = 1 / (128 * (d : ℝ) * ((d : ℝ) + 1)) := by
      dsimp only [wilfGamma]; push_cast; rfl
    rw [hγ_eq, div_lt_div_iff₀ (Nat.cast_pos.mpr hβ_pos) (by positivity)] at hli
    have hnat1 : 128 * d * (d + 1) * g i < β := by
      have hR : ((128 * d * (d + 1) * g i : ℕ) : ℝ) < (β : ℝ) := by
        push_cast; linarith only [hli]
      exact_mod_cast hR
    have hmul := Nat.mul_lt_mul_of_pos_left hnat1 (by decide : 0 < 1024)
    have hAi_eq : 1024 * (128 * d * (d + 1) * g i) = A i := by dsimp only [A, S0]; ring
    omega
  -- Signed bipyramid integer half-height H_s = N * (t_d - 2 d γ_d) / 2
  have hsub_ok : 4096 * (d + 1) + 1024 * d ≤ 65536 * d * (d + 1) := by
    nlinarith only [hd]
  let Hs : ℕ := (65536 * d * (d + 1) - (4096 * (d + 1) + 1024 * d)) * β
  have hd_le_Hs : d ≤ Hs := by
    have h0 : d + (4096 * (d + 1) + 1024 * d) ≤ 65536 * d * (d + 1) := by
      nlinarith only [hd]
    have h1 : d ≤ 65536 * d * (d + 1) - (4096 * (d + 1) + 1024 * d) := by omega
    calc d = d * 1 := (Nat.mul_one d).symm
      _ ≤ (65536 * d * (d + 1) - (4096 * (d + 1) + 1024 * d)) * β :=
          Nat.mul_le_mul h1 hβ_pos
  have hNt_eq : 2 * (Hs + 1024 * d * β) = (131072 * d * (d + 1) - 8192 * (d + 1)) * β := by
    dsimp only [Hs]
    have hP : 4096 * (d + 1) + 1024 * d ≤ 65536 * (d * (d + 1)) := by nlinarith only [hd]
    have h1 : 2 * ((65536 * (d * (d + 1)) - (4096 * (d + 1) + 1024 * d)) + 1024 * d) =
        131072 * (d * (d + 1)) - 8192 * (d + 1) := by omega
    have h2 : 65536 * d * (d + 1) = 65536 * (d * (d + 1)) := by ring
    have h3 : 131072 * d * (d + 1) = 131072 * (d * (d + 1)) := by ring
    rw [h2, h3]
    calc 2 * ((65536 * (d * (d + 1)) - (4096 * (d + 1) + 1024 * d)) * β + 1024 * d * β)
        = 2 * ((65536 * (d * (d + 1)) - (4096 * (d + 1) + 1024 * d)) + 1024 * d) * β := by ring
      _ = (131072 * (d * (d + 1)) - 8192 * (d + 1)) * β := by rw [h1]
  have hmesh_nat : ∀ y : Fin d → ℕ,
      ∑ i : Fin d, A i * y i ≤ 2 * (Hs + 1024 * d * β) → y ∈ B := by
    intro y hy
    apply hmesh_in y
    have hyR : ((∑ i : Fin d, A i * y i : ℕ) : ℝ) ≤
        (((131072 * d * (d + 1) - 8192 * (d + 1)) * β : ℕ) : ℝ) := by
      rw [← hNt_eq]; exact_mod_cast hy
    have hsub2 : 8192 * (d + 1) ≤ 131072 * d * (d + 1) := by nlinarith only [hd]
    have hLHS : ((∑ i : Fin d, A i * y i : ℕ) : ℝ) =
        (N : ℝ) * weightR (fun i => (g i : ℝ) / (β : ℝ)) y := by
      unfold weightR
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [A, N, S0]
      have hβ_ne : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hβ_ne]
    have hRHS : (((131072 * d * (d + 1) - 8192 * (d + 1)) * β : ℕ) : ℝ) =
        (N : ℝ) * (wilfT d : ℝ) := by
      dsimp only [N, S0, wilfT]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast [Nat.cast_sub hsub2]
      field_simp [hd_ne]
      ring
    rw [hLHS, hRHS] at hyR
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    nlinarith only [hyR, hNR_pos]
  -- Euclidean quotient/remainder decomposition of k ∈ signedBipyramid d Hs
  let KZ := signedBipyramid d Hs
  let quotVec : (Fin d → ℤ) → (Fin d → ℤ) := fun k i => k i / (A i : ℤ)
  have hquot_bounds : ∀ k ∈ KZ,
      (∑ i : Fin d, A i * (quotVec k i).toNat ≤ Hs + 1024 * d * β) ∧
      (∑ i : Fin d, A i * (-quotVec k i).toNat ≤ Hs + 1024 * d * β) := by
    intro k hk
    rcases mem_signedBipyramid.mp hk with ⟨hk_pos, hk_neg⟩
    have hpt : ∀ i : Fin d,
        A i * (quotVec k i).toNat ≤ (k i).toNat ∧
        A i * (-quotVec k i).toNat ≤ (-k i).toNat + 1024 * β := by
      intro i
      have hAiZ_pos : (0 : ℤ) < (A i : ℤ) := Int.natCast_pos.mpr (hA_pos i)
      have hdivmod : (A i : ℤ) * (k i / (A i : ℤ)) + k i % (A i : ℤ) = k i :=
        Int.mul_ediv_add_emod (k i) (A i : ℤ)
      have hrem0 : 0 ≤ k i % (A i : ℤ) := Int.emod_nonneg (k i) (ne_of_gt hAiZ_pos)
      have hrem1 : k i % (A i : ℤ) < (A i : ℤ) := Int.emod_lt_of_pos (k i) hAiZ_pos
      have hAlt := hA_lt i
      dsimp only [quotVec]
      set qi : ℤ := k i / (A i : ℤ)
      set ri : ℤ := k i % (A i : ℤ)
      constructor
      · by_cases hq0 : 0 ≤ qi
        · have hqi_eq : ((qi.toNat : ℕ) : ℤ) = qi := Int.toNat_of_nonneg hq0
          have hki0 : 0 ≤ k i := by
            have : 0 ≤ (A i : ℤ) * qi := mul_nonneg (le_of_lt hAiZ_pos) hq0
            omega
          have hki_eq : (((k i).toNat : ℕ) : ℤ) = k i := Int.toNat_of_nonneg hki0
          have hZ : ((A i * qi.toNat : ℕ) : ℤ) ≤ ((k i).toNat : ℤ) := by
            push_cast; rw [hqi_eq, hki_eq]; omega
          exact_mod_cast hZ
        · have hqi_zero : qi.toNat = 0 := by omega
          rw [hqi_zero, mul_zero]; exact Nat.zero_le _
      · by_cases hq0 : qi < 0
        · have hmqi : (((-qi).toNat : ℕ) : ℤ) = -qi := Int.toNat_of_nonneg (by omega)
          have hmk_le : -k i ≤ (((-k i).toNat : ℕ) : ℤ) := by omega
          have hZ : ((A i * (-qi).toNat : ℕ) : ℤ) ≤ (((-k i).toNat + 1024 * β : ℕ) : ℤ) := by
            push_cast
            rw [hmqi]
            have h1 : (A i : ℤ) * (-qi) = -k i + ri := by linarith only [hdivmod]
            have hAltZ : (A i : ℤ) < 1024 * (β : ℤ) := by exact_mod_cast hAlt
            linarith only [h1, hmk_le, hrem1, hAltZ]
          exact_mod_cast hZ
        · have hmqi_zero : (-qi).toNat = 0 := by omega
          rw [hmqi_zero, mul_zero]; exact Nat.zero_le _
    constructor
    · calc ∑ i : Fin d, A i * (quotVec k i).toNat
          ≤ ∑ i : Fin d, (k i).toNat := Finset.sum_le_sum (fun i _ => (hpt i).1)
        _ ≤ Hs := hk_pos
        _ ≤ Hs + 1024 * d * β := Nat.le_add_right _ _
    · calc ∑ i : Fin d, A i * (-quotVec k i).toNat
          ≤ ∑ i : Fin d, ((-k i).toNat + 1024 * β) := Finset.sum_le_sum (fun i _ => (hpt i).2)
        _ = (∑ i : Fin d, (-k i).toNat) + 1024 * d * β := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
              ring
        _ ≤ Hs + 1024 * d * β := Nat.add_le_add_right hk_neg _
  -- Quotient vectors inject into ZMod m (`|Qset| ≤ m`)
  have : NeZero m := ⟨ne_of_gt hm_pos⟩
  let Qset : Finset (Fin d → ℤ) := KZ.image quotVec
  let phiZ : (Fin d → ℤ) → ZMod m :=
    fun q => ∑ i : Fin d, (g i : ZMod m) * (q i : ZMod m)
  have hphi_inj : Set.InjOn phiZ (Qset : Set (Fin d → ℤ)) := by
    intro q1 hq1 q2 hq2 hphi
    rcases Finset.mem_image.mp hq1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp hq2 with ⟨k2, hk2, rfl⟩
    let yPos : Fin d → ℕ := fun i => (quotVec k1 i - quotVec k2 i).toNat
    let yNeg : Fin d → ℕ := fun i => (quotVec k2 i - quotVec k1 i).toNat
    have hyPos_B : yPos ∈ B := by
      apply hmesh_nat yPos
      calc ∑ i : Fin d, A i * yPos i
          ≤ ∑ i : Fin d, (A i * (quotVec k1 i).toNat + A i * (-quotVec k2 i).toNat) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hle : yPos i ≤ (quotVec k1 i).toNat + (-quotVec k2 i).toNat := by
                dsimp only [yPos]; omega
              calc A i * yPos i ≤ A i * ((quotVec k1 i).toNat + (-quotVec k2 i).toNat) :=
                    Nat.mul_le_mul_left _ hle
                _ = A i * (quotVec k1 i).toNat + A i * (-quotVec k2 i).toNat := Nat.mul_add _ _ _
        _ = (∑ i : Fin d, A i * (quotVec k1 i).toNat) +
              (∑ i : Fin d, A i * (-quotVec k2 i).toNat) := Finset.sum_add_distrib
        _ ≤ (Hs + 1024 * d * β) + (Hs + 1024 * d * β) :=
              Nat.add_le_add (hquot_bounds k1 hk1).1 (hquot_bounds k2 hk2).2
        _ = 2 * (Hs + 1024 * d * β) := by ring
    have hyNeg_B : yNeg ∈ B := by
      apply hmesh_nat yNeg
      calc ∑ i : Fin d, A i * yNeg i
          ≤ ∑ i : Fin d, (A i * (quotVec k2 i).toNat + A i * (-quotVec k1 i).toNat) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hle : yNeg i ≤ (quotVec k2 i).toNat + (-quotVec k1 i).toNat := by
                dsimp only [yNeg]; omega
              calc A i * yNeg i ≤ A i * ((quotVec k2 i).toNat + (-quotVec k1 i).toNat) :=
                    Nat.mul_le_mul_left _ hle
                _ = A i * (quotVec k2 i).toNat + A i * (-quotVec k1 i).toNat := Nat.mul_add _ _ _
        _ = (∑ i : Fin d, A i * (quotVec k2 i).toNat) +
              (∑ i : Fin d, A i * (-quotVec k1 i).toNat) := Finset.sum_add_distrib
        _ ≤ (Hs + 1024 * d * β) + (Hs + 1024 * d * β) :=
              Nat.add_le_add (hquot_bounds k2 hk2).1 (hquot_bounds k1 hk1).2
        _ = 2 * (Hs + 1024 * d * β) := by ring
    have hdiff_ZMod : (weightN g yPos : ZMod m) = (weightN g yNeg : ZMod m) := by
      have h0 : phiZ (quotVec k1) - phiZ (quotVec k2) = 0 := sub_eq_zero.mpr hphi
      have h1 : phiZ (quotVec k1) - phiZ (quotVec k2) =
          (weightN g yPos : ZMod m) - (weightN g yNeg : ZMod m) := by
        dsimp only [phiZ, weightN]
        push_cast
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hsplit : quotVec k1 i - quotVec k2 i = (yPos i : ℤ) - (yNeg i : ℤ) := by
          dsimp only [yPos, yNeg]; omega
        have hcastZ : (quotVec k1 i : ZMod m) - (quotVec k2 i : ZMod m) =
            (yPos i : ZMod m) - (yNeg i : ZMod m) := by
          have := congrArg (Int.cast : ℤ → ZMod m) hsplit
          push_cast at this
          exact this
        rw [← mul_sub, hcastZ]
        ring
      rw [h1] at h0
      exact sub_eq_zero.mp h0
    have hmod_eq : weightN g yPos % m = weightN g yNeg % m :=
      (ZMod.natCast_eq_natCast_iff' _ _ m).mp hdiff_ZMod
    have hy_eq : yPos = yNeg := hres_inj hyPos_B hyNeg_B hmod_eq
    funext i
    have hi_eq : yPos i = yNeg i := congrFun hy_eq i
    dsimp only [yPos, yNeg] at hi_eq
    omega
  have hQset_le_m : Qset.card ≤ m := by
    calc Qset.card
        = (Qset.image phiZ).card := (Finset.card_image_of_injOn hphi_inj).symm
      _ ≤ (Finset.univ : Finset (ZMod m)).card := Finset.card_le_univ _
      _ = m := by rw [Finset.card_univ, ZMod.card]
  -- Bound |KZ| ≤ m * ∏ i, A i
  let RemBox : Finset (Fin d → ℕ) := Fintype.piFinset (fun i : Fin d => Finset.range (A i))
  have hRemBox_card : RemBox.card = ∏ i : Fin d, A i := by
    dsimp only [RemBox]; rw [Fintype.card_piFinset]; simp
  let qrMap : (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℕ) :=
    fun k => (quotVec k, fun i => (k i % (A i : ℤ)).toNat)
  have hqr_mem : ∀ k ∈ KZ, qrMap k ∈ Qset ×ˢ RemBox := by
    intro k hk
    refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem quotVec hk, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    dsimp only [qrMap]
    have hAiZ_pos : (0 : ℤ) < (A i : ℤ) := Int.natCast_pos.mpr (hA_pos i)
    have h0 : 0 ≤ k i % (A i : ℤ) := Int.emod_nonneg (k i) (ne_of_gt hAiZ_pos)
    have h1 : k i % (A i : ℤ) < (A i : ℤ) := Int.emod_lt_of_pos (k i) hAiZ_pos
    omega
  have hqr_inj : Set.InjOn qrMap (KZ : Set (Fin d → ℤ)) := by
    intro k1 _ k2 _ heq
    have hq : quotVec k1 = quotVec k2 := congrArg Prod.fst heq
    have hr : (fun i => (k1 i % (A i : ℤ)).toNat) =
        (fun i => (k2 i % (A i : ℤ)).toNat) := congrArg Prod.snd heq
    funext i
    have hAiZ_pos : (0 : ℤ) < (A i : ℤ) := Int.natCast_pos.mpr (hA_pos i)
    have h1 := Int.mul_ediv_add_emod (k1 i) (A i : ℤ)
    have h2 := Int.mul_ediv_add_emod (k2 i) (A i : ℤ)
    have hqi : k1 i / (A i : ℤ) = k2 i / (A i : ℤ) := congrFun hq i
    have hri_nat : (k1 i % (A i : ℤ)).toNat = (k2 i % (A i : ℤ)).toNat := congrFun hr i
    have hr1_nn : 0 ≤ k1 i % (A i : ℤ) := Int.emod_nonneg (k1 i) (ne_of_gt hAiZ_pos)
    have hr2_nn : 0 ≤ k2 i % (A i : ℤ) := Int.emod_nonneg (k2 i) (ne_of_gt hAiZ_pos)
    have hri : k1 i % (A i : ℤ) = k2 i % (A i : ℤ) := by omega
    rw [← h1, ← h2, hqi, hri]
  have hKZ_le_mProd : KZ.card ≤ m * ∏ i : Fin d, A i := by
    calc KZ.card
        = (KZ.image qrMap).card := (Finset.card_image_of_injOn hqr_inj).symm
      _ ≤ (Qset ×ˢ RemBox).card := Finset.card_le_card (Finset.image_subset_iff.mpr hqr_mem)
      _ = Qset.card * RemBox.card := Finset.card_product _ _
      _ = Qset.card * ∏ i : Fin d, A i := by rw [hRemBox_card]
      _ ≤ m * ∏ i : Fin d, A i := Nat.mul_le_mul_right _ hQset_le_m
  -- Inject B ×ˢ RemBox into simplex d Us' where Us' + d = N + 1024 * d * β
  have hd_le_Nadd : d ≤ N + 1024 * d * β := by
    have : d ≤ 1024 * d * β := by
      calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ 1024 * d * β := by
            have h1 : d ≤ 1024 * d := by omega
            exact Nat.mul_le_mul h1 hβ_pos
    omega
  let Us' : ℕ := N + 1024 * d * β - d
  have hUs'_add : Us' + d = N + 1024 * d * β := Nat.sub_add_cancel hd_le_Nadd
  let packMap : (Fin d → ℕ) × (Fin d → ℕ) → (Fin d → ℕ) :=
    fun p i => A i * p.1 i + p.2 i
  have hpack_mem : ∀ p ∈ B ×ˢ RemBox, packMap p ∈ simplex d Us' := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hb, hr⟩
    rw [mem_simplex_iff]
    have hAb : ∑ i : Fin d, A i * p.1 i ≤ N := by
      have h1 : ∑ i : Fin d, A i * p.1 i = S0 * weightN g p.1 := by
        unfold weightN
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        dsimp only [A]; ring
      rw [h1]
      exact Nat.mul_le_mul_left S0 (hB_ub p.1 hb)
    have hr_sum : (∑ i : Fin d, p.2 i) + d ≤ 1024 * d * β := by
      have h1 : (∑ i : Fin d, p.2 i) + d = ∑ i : Fin d, (p.2 i + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      rw [h1]
      calc ∑ i : Fin d, (p.2 i + 1)
          ≤ ∑ _i : Fin d, (1024 * β) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hri_lt : p.2 i < A i :=
                Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr) i)
              have hAi_lt := hA_lt i
              omega
        _ = 1024 * d * β := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hsum_add : (∑ i : Fin d, packMap p i) + d ≤ N + 1024 * d * β := by
      dsimp only [packMap]
      rw [Finset.sum_add_distrib]
      omega
    omega
  have hpack_inj : Set.InjOn packMap ((B ×ˢ RemBox : Finset _) : Set _) := by
    intro p1 hp1 p2 hp2 heq
    rcases Finset.mem_product.mp hp1 with ⟨_, hr1⟩
    rcases Finset.mem_product.mp hp2 with ⟨_, hr2⟩
    have hb_eq : p1.1 = p2.1 := by
      funext i
      have hi := congrFun heq i
      dsimp only [packMap] at hi
      have hr1_lt : p1.2 i < A i := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr1) i)
      have hr2_lt : p2.2 i < A i := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr2) i)
      rcases lt_trichotomy (p1.1 i) (p2.1 i) with hlt | h_eq | hgt
      · have hle1 : p1.1 i + 1 ≤ p2.1 i := hlt
        have hmul : A i * (p1.1 i + 1) ≤ A i * p2.1 i := Nat.mul_le_mul_left _ hle1
        linarith only [hi, hmul, hr1_lt]
      · exact h_eq
      · have hle1 : p2.1 i + 1 ≤ p1.1 i := hgt
        have hmul : A i * (p2.1 i + 1) ≤ A i * p1.1 i := Nat.mul_le_mul_left _ hle1
        linarith only [hi, hmul, hr2_lt]
    have hr_eq : p1.2 = p2.2 := by
      funext i
      have hi := congrFun heq i
      have hbi : p1.1 i = p2.1 i := congrFun hb_eq i
      dsimp only [packMap] at hi
      rw [hbi] at hi
      omega
    exact Prod.ext hb_eq hr_eq
  have hmProd_le_simplex : m * ∏ i : Fin d, A i ≤ (Us' + d).choose d := by
    rw [← hcard, ← hRemBox_card, ← Finset.card_product, ← card_simplex d Us',
      ← Finset.card_image_of_injOn hpack_inj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hpack_mem)
  -- Combine lower and upper bounds on d! * |KZ|
  have hcomb_nat : (2 * d).choose d * (Hs - d) ^ d ≤ (N + 1024 * d * β) ^ d := by
    calc (2 * d).choose d * (Hs - d) ^ d
        ≤ d.factorial * KZ.card :=
            centralBinom_mul_pow_le_factorial_mul_card_signedBipyramid hd_le_Hs
      _ ≤ d.factorial * (m * ∏ i : Fin d, A i) := Nat.mul_le_mul_left _ hKZ_le_mProd
      _ ≤ d.factorial * (Us' + d).choose d := Nat.mul_le_mul_left _ hmProd_le_simplex
      _ ≤ (Us' + d) ^ d := factorial_mul_choose_add_le_pow Us' d
      _ = (N + 1024 * d * β) ^ d := by rw [hUs'_add]
  -- Rational contradiction: (3/2) * (117/128) = 351/256 ≤ 128/127
  have hNQ_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN_pos
  have hNd_pos : (0 : ℚ) < (N : ℚ) ^ d := pow_pos hNQ_pos d
  have hcomb_Q : (((2 * d).choose d : ℚ) / (2 : ℚ) ^ d) *
      ((2 * ((Hs : ℚ) - (d : ℚ)) / (N : ℚ)) ^ d) ≤
      (((N : ℚ) + 1024 * (d : ℚ) * (β : ℚ)) / (N : ℚ)) ^ d := by
    have hcast : (((2 * d).choose d : ℚ) * ((Hs : ℚ) - (d : ℚ)) ^ d) ≤
        ((N : ℚ) + 1024 * (d : ℚ) * (β : ℚ)) ^ d := by
      have h1 : (((2 * d).choose d * (Hs - d) ^ d : ℕ) : ℚ) ≤
          (((N + 1024 * d * β) ^ d : ℕ) : ℚ) := by exact_mod_cast hcomb_nat
      push_cast [Nat.cast_sub hd_le_Hs] at h1
      exact h1
    have hLHS_eq : (((2 * d).choose d : ℚ) / (2 : ℚ) ^ d) *
        ((2 * ((Hs : ℚ) - (d : ℚ)) / (N : ℚ)) ^ d) =
        (((2 * d).choose d : ℚ) * ((Hs : ℚ) - (d : ℚ)) ^ d) / (N : ℚ) ^ d := by
      rw [div_pow, mul_pow]
      have h2_ne : (2 : ℚ) ^ d ≠ 0 := by positivity
      field_simp [h2_ne, ne_of_gt hNd_pos]
    rw [hLHS_eq, div_pow]
    exact div_le_div_of_nonneg_right hcast (le_of_lt hNd_pos)
  have hub_Q : (((N : ℚ) + 1024 * (d : ℚ) * (β : ℚ)) / (N : ℚ)) ^ d ≤ 128 / 127 := by
    have hratio : ((N : ℚ) + 1024 * (d : ℚ) * (β : ℚ)) / (N : ℚ) =
        1 + 1 / (128 * ((d : ℚ) + 1)) := by
      dsimp only [N, S0]
      push_cast
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd1_ne : (d : ℚ) + 1 ≠ 0 := by positivity
      have hβ_ne : (β : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd_ne, hd1_ne, hβ_ne]
      ring
    rw [hratio]
    exact telescoping_upper_pow hd
  have hbase_lb : 1 - 11 / (128 * (d : ℚ)) ≤ 2 * ((Hs : ℚ) - (d : ℚ)) / (N : ℚ) := by
    have hd_posQ : (0 : ℚ) < 128 * (d : ℚ) := by positivity
    have h1 : 1 - 11 / (128 * (d : ℚ)) = (128 * (d : ℚ) - 11) / (128 * (d : ℚ)) := by
      field_simp [ne_of_gt hd_posQ]
    rw [h1, div_le_div_iff₀ hd_posQ hNQ_pos]
    have hHsQ : (Hs : ℚ) =
        (65536 * (d : ℚ) * ((d : ℚ) + 1) - (4096 * ((d : ℚ) + 1) + 1024 * (d : ℚ))) * (β : ℚ) := by
      dsimp only [Hs]
      push_cast [Nat.cast_sub hsub_ok]
      ring
    have hNQ_eq : (N : ℚ) = 131072 * (d : ℚ) * ((d : ℚ) + 1) * (β : ℚ) := by
      dsimp only [N, S0]; push_cast; ring
    rw [hHsQ, hNQ_eq]
    have hdQ : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hβQ : (1 : ℚ) ≤ (β : ℚ) := by exact_mod_cast hβ_pos
    have hdiff_id :
        2 * ((65536 * (d : ℚ) * ((d : ℚ) + 1) -
              (4096 * ((d : ℚ) + 1) + 1024 * (d : ℚ))) * (β : ℚ) - (d : ℚ)) *
          (128 * (d : ℚ)) -
        (128 * (d : ℚ) - 11) * (131072 * (d : ℚ) * ((d : ℚ) + 1) * (β : ℚ)) =
        (128 * (d : ℚ)) * ((1024 * (d : ℚ) + 3072) * ((β : ℚ) - 1) +
          (1022 * (d : ℚ) + 3072)) := by ring
    have hpos_rhs : (0 : ℚ) ≤
        (128 * (d : ℚ)) * ((1024 * (d : ℚ) + 3072) * ((β : ℚ) - 1) +
          (1022 * (d : ℚ) + 3072)) := by
      refine mul_nonneg (le_of_lt hd_posQ) ?_
      have hβ1 : 0 ≤ (β : ℚ) - 1 := by linarith only [hβQ]
      have hcoeff : 0 ≤ 1024 * (d : ℚ) + 3072 := by linarith only [hdQ]
      have hconst : 0 ≤ 1022 * (d : ℚ) + 3072 := by linarith only [hdQ]
      nlinarith only [hβ1, hcoeff, hconst]
    linarith only [hdiff_id, hpos_rhs]
  have hpow_lb : (117 : ℚ) / 128 ≤ (2 * ((Hs : ℚ) - (d : ℚ)) / (N : ℚ)) ^ d := by
    have hdQ : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hx0 : (0 : ℚ) ≤ 11 / (128 * (d : ℚ)) := by positivity
    have hx1 : (11 : ℚ) / (128 * (d : ℚ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [hdQ]
    have hbern := one_sub_pow_ge_one_sub_mul hx0 hx1 d
    have hd_cancel : 1 - (d : ℚ) * (11 / (128 * (d : ℚ))) = 117 / 128 := by
      have hd_ne : (d : ℚ) ≠ 0 := by linarith only [hdQ]
      field_simp [hd_ne]
      norm_num
    rw [hd_cancel] at hbern
    have hbase_nn : (0 : ℚ) ≤ 1 - 11 / (128 * (d : ℚ)) := by linarith only [hx1]
    exact le_trans hbern (pow_le_pow_left₀ hbase_nn hbase_lb d)
  have hcb_lb := centralBinom_div_two_pow_ge hd
  have hprod_lb : (351 : ℚ) / 256 ≤
      (((2 * d).choose d : ℚ) / (2 : ℚ) ^ d) *
      ((2 * ((Hs : ℚ) - (d : ℚ)) / (N : ℚ)) ^ d) := by
    calc (351 : ℚ) / 256
        = ((3 : ℚ) / 2) * ((117 : ℚ) / 128) := by norm_num
      _ ≤ (((2 * d).choose d : ℚ) / (2 : ℚ) ^ d) *
            ((2 * ((Hs : ℚ) - (d : ℚ)) / (N : ℚ)) ^ d) :=
          mul_le_mul hcb_lb hpow_lb (by norm_num) (by positivity)
  have habsurd : (351 : ℚ) / 256 ≤ 128 / 127 := le_trans hprod_lb (le_trans hcomb_Q hub_Q)
  norm_num at habsurd

/-- **Uniform Relative Deficit Theorem** on the Apéry lexicographic downset:
For every numerical semigroup `S` with `e(S) = d + 1 ≥ 3` (`d ≥ 2`) and `m(S) > e(S)`,
its relative Apéry downset defect `η(S) = H / (m(S) * β(S))` satisfies `δ_d ≤ η(S)`. -/
theorem apery_eta_ge_wilfDelta (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (hd : 2 ≤ d) (hm_gt : d + 1 < multiplicity S hS)
    (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_min : ∀ j : Fin d, g j ∈ (minGens S hS).erase (multiplicity S hS))
    (hg_inj : Function.Injective g) :
    have hg_pos : ∀ j : Fin d, 0 < g j :=
      fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
    let m := multiplicity S hS
    let β := maxApery S hS
    let B := aperyDownset S hS g hg_closure hg_pos
    let H := unnormDefectR B (fun i => (g i : ℝ)) (β : ℝ)
    (wilfDelta d : ℝ) ≤ H / ((m : ℝ) * (β : ℝ)) := by
  intro hg_pos m β B H
  have hm_pos : 0 < m := by omega
  have hc_pos : 0 < conductor S hS := by
    by_contra hc0
    have hc0' : conductor S hS = 0 := by omega
    have hm1 := (multiplicity_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
    omega
  have hβ_eq : β = conductor S hS + m - 1 := maxApery_eq S hS hc_pos
  have hβ_pos : 0 < β := by omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hβR_pos : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr hβ_pos
  -- Case 1: m ≤ M_0(d)
  by_cases hm_le_M0 : (m : ℝ) ≤ (wilfM0 d : ℝ)
  · have heta_1 := apery_eta_ge_one_div_two_mul_multiplicity S hS hd hm_gt
      g hg_closure hg_min hg_inj
    have hdelta_le : (wilfDelta d : ℝ) ≤ 1 / (2 * (wilfM0 d : ℝ)) := by
      have hq := Rat.cast_le (K := ℝ).mpr (wilfDelta_le_inv_two_M0 d)
      push_cast at hq; exact hq
    have h1 : 1 / (2 * (wilfM0 d : ℝ)) ≤ 1 / (2 * (m : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hm_le_M0])
    exact le_trans hdelta_le (le_trans h1 heta_1)
  · -- Case 2: m > M_0(d)
    push Not at hm_le_M0
    by_contra heta_lt
    push Not at heta_lt
    let lam : Fin d → ℝ := fun i => (g i : ℝ) / (β : ℝ)
    have hlam_pos : ∀ i : Fin d, 0 < lam i :=
      fun i => div_pos (Nat.cast_pos.mpr (hg_pos i)) hβR_pos
    have hB_isDownset : IsDownset B := aperyDownset_isDownset S hS g hg_closure hg_pos
    have hB_card : B.card = m := card_aperyDownset S hS g hg_closure hg_pos
    have hB_ubN : ∀ x ∈ B, weightN g x ≤ β := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      rw [weightN_aperyLexVec]
      exact apery_le_maxApery S hS (Finset.mem_range.mp hr)
    have hB_ubR : ∀ x ∈ B, weightR lam x ≤ 1 := by
      intro x hx
      have hN := hB_ubN x hx
      have hNR : (weightN g x : ℝ) ≤ (β : ℝ) := by exact_mod_cast hN
      have hw : weightR lam x = (weightN g x : ℝ) / (β : ℝ) := by
        unfold weightR weightN
        dsimp only [lam]
        push_cast
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      rw [hw, div_le_one hβR_pos]
      exact hNR
    have hH_scale : H = (β : ℝ) * unnormDefectR B lam 1 := by
      dsimp only [H]
      unfold unnormDefectR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      unfold weightR
      dsimp only [lam]
      have hsum : ∑ j : Fin d, ((g j : ℝ) / (β : ℝ)) *
            ((Function.update x i (fiberLen B i x) j : ℕ) : ℝ) =
          (∑ j : Fin d, (g j : ℝ) *
            ((Function.update x i (fiberLen B i x) j : ℕ) : ℝ)) / (β : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
      rw [hsum]
      field_simp [ne_of_gt hβR_pos]
    have heta1_eq : H / ((m : ℝ) * (β : ℝ)) = unnormDefectR B lam 1 / (m : ℝ) := by
      rw [hH_scale]
      field_simp [ne_of_gt hmR_pos, ne_of_gt hβR_pos]
    have heta1_lt : unnormDefectR B lam 1 / (m : ℝ) < (wilfDelta d : ℝ) := by
      rwa [← heta1_eq]
    have hlam_lt : ∀ i : Fin d, lam i < (wilfGamma d : ℝ) :=
      all_mesh_lt_gamma hd hB_isDownset hB_card hlam_pos hB_ubR hm_le_M0 heta1_lt
    have hmesh_in : ∀ y : Fin d → ℕ, weightR lam y ≤ (wilfT d : ℝ) → y ∈ B :=
      fun y hy => mesh_simplex_subset_downset hd hB_isDownset hB_card hm_pos
        hlam_pos hlam_lt hB_ubR heta1_lt hy
    have hres_inj := aperyDownset_residue_injOn S hS g hg_closure hg_pos
    exact no_mesh_simplex_residue_sdr hd hm_pos hβ_pos hB_card hg_pos hB_ubN
      hres_inj hlam_lt hmesh_in


end WilfDensityGap.Internal
