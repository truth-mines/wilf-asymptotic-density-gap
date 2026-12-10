module

public import WilfDensityGap.Apery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
open Classical

namespace WilfDensityGap.Internal

open WilfDensityGap (IsNumericalSemigroup IsMinimalGen)

/-!
# Section 3: Discrete Simplices, Lemma 1 (Weighted Downset Defect), and Lemma 2 (Simplex SDR)
-/

/-- The discrete standard simplex `P_h = {x ∈ ℕ^d : ∑_i x_i ≤ h}`. -/
def simplex (d h : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (h + 1))).filter
    (fun x => ∑ i : Fin d, x i ≤ h)

theorem mem_simplex_iff {d h : ℕ} {x : Fin d → ℕ} :
    x ∈ simplex d h ↔ ∑ i : Fin d, x i ≤ h := by
  unfold simplex
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun hx => hx.2
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    have hxi : x i ≤ ∑ j : Fin d, x j :=
      Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

theorem card_simplex (d h : ℕ) : (simplex d h).card = Nat.choose (h + d) d := by
  induction d generalizing h with
  | zero =>
    have heq : simplex 0 h = {0} := by
      ext x
      rw [mem_simplex_iff, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro _; simp
    rw [heq, Finset.card_singleton, Nat.choose_zero_right]
  | succ d ih =>
    let sig := (Finset.range (h + 1)).sigma (fun t => simplex d (h - t))
    have hbij : sig.card = (simplex (d + 1) h).card := by
      refine Finset.card_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨ht, hp2⟩
        have htle : p.1 ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hsum2 : ∑ i : Fin d, p.2 i ≤ h - p.1 := mem_simplex_iff.mp hp2
        rw [mem_simplex_iff, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro p1 _ p2 _ heq
        have h1 : p1.1 = p2.1 := by
          have := congrFun heq 0
          simpa using this
        have h2 : p1.2 = p2.2 := by
          funext i
          have := congrFun heq i.succ
          simpa using this
        cases p1; cases p2
        simp only [Sigma.mk.inj_iff] at h1 h2 ⊢
        exact ⟨h1, h2.recOn (by rfl)⟩
      · intro x hx
        have hsum : ∑ i : Fin (d + 1), x i ≤ h := mem_simplex_iff.mp hx
        rw [Fin.sum_univ_succ] at hsum
        refine ⟨⟨x 0, fun i => x i.succ⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
        · dsimp only; exact Finset.mem_range.mpr (by omega)
        · dsimp only; rw [mem_simplex_iff]; omega
        · funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
    have hockey : ∀ H : ℕ, ∑ s ∈ Finset.range (H + 1), Nat.choose (s + d) d =
        Nat.choose (H + (d + 1)) (d + 1) := by
      intro H
      induction H with
      | zero => simp
      | succ H ihH =>
        rw [Finset.sum_range_succ, ihH]
        have h1 : H + 1 + (d + 1) = (H + d + 1) + 1 := by omega
        have h2 : H + (d + 1) = H + d + 1 := by omega
        have h3 : H + 1 + d = H + d + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ (H + d + 1) d, add_comm]
    rw [← hbij, Finset.card_sigma]
    have hcongr : ∑ t ∈ Finset.range (h + 1), (simplex d (h - t)).card =
        ∑ t ∈ Finset.range (h + 1), Nat.choose ((h - t) + d) d :=
      Finset.sum_congr rfl (fun t _ => ih (h - t))
    rw [hcongr]
    have hrefl := Finset.sum_range_reflect (fun s => Nat.choose (s + d) d) (h + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hrefl, hockey h]

theorem card_simplex_zero (d : ℕ) : (simplex d 0).card = 1 := by
  rw [card_simplex, zero_add, Nat.choose_self]

theorem card_simplex_one (d : ℕ) : (simplex d 1).card = d + 1 := by
  rw [card_simplex, add_comm 1 d, Nat.choose_succ_self_right]

/-- **Lemma 1** (Finite weighted downset endpoint-defect bound):
Let `B ⊆ ℕ^d` (`d ≥ 1`) be any finite downset containing the coordinate units `e_i`,
let `g_i > 0` be positive real weights, and let `β` satisfy `w(x) ≤ β` on `B`
(in particular `β = max_{x ∈ B} w(x)`). If `B ≠ P_h` for every simplex `P_h`, then
`H := ∑_i ∑_{x ∈ B} (β - w(update x i L_i(x))) ≥ β / 2`. -/
theorem weighted_downset_defect_ge_half_max {d : ℕ} (hd : 1 ≤ d)
    (B : Finset (Fin d → ℕ)) (hB : IsDownset B)
    (hunits : ∀ i : Fin d, unitVec i ∈ B)
    (g : Fin d → ℝ) (hg : ∀ i : Fin d, 0 < g i)
    (β : ℝ) (hβ_ub : ∀ x ∈ B, weightR g x ≤ β)
    (hnot_simplex : ∀ h : ℕ, B ≠ simplex d h) :
    β / 2 ≤ unnormDefectR B g β := by
  let i0 : Fin d := ⟨0, hd⟩
  have hgi_le_β : ∀ i : Fin d, g i ≤ β := by
    intro i
    rw [← weightR_unitVec g i]
    exact hβ_ub (unitVec i) (hunits i)
  have hβ_pos : 0 < β := lt_of_lt_of_le (hg i0) (hgi_le_β i0)
  have hslack_nonneg : ∀ (i : Fin d) {x : Fin d → ℕ}, x ∈ B →
      0 ≤ β - weightR g (Function.update x i (fiberLen B i x)) := by
    intro i x hx
    have hmem := update_fiberLen_mem hB i hx
    linarith [hβ_ub _ hmem]
  have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  let gmin := Finset.univ.inf' huniv_ne g
  have hgmin_pos : 0 < gmin := by
    rcases Finset.exists_mem_eq_inf' huniv_ne g with ⟨i, _, heq⟩
    change 0 < Finset.inf' Finset.univ huniv_ne g
    rw [heq]; exact hg i
  have hgmin_le : ∀ i : Fin d, gmin ≤ g i := fun i => Finset.inf'_le g (Finset.mem_univ i)
  let K := Nat.floor (β / gmin) + 1
  let Below := (Fintype.piFinset (fun _ : Fin d => Finset.range K)).filter
    (fun z => weightR g z ≤ β)
  have hmem_Below : ∀ z : Fin d → ℕ, z ∈ Below ↔ weightR g z ≤ β := by
    intro z
    unfold Below
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · exact fun hz => hz.2
    · intro hw
      refine ⟨fun i => ?_, hw⟩
      have hsingle : g i * (z i : ℝ) ≤ weightR g z := by
        unfold weightR
        exact Finset.single_le_sum (f := fun j => g j * (z j : ℝ))
          (fun j _ => mul_nonneg (le_of_lt (hg j)) (Nat.cast_nonneg _)) (Finset.mem_univ i)
      have hgm : gmin * (z i : ℝ) ≤ β := by
        have h1 : gmin * (z i : ℝ) ≤ g i * (z i : ℝ) :=
          mul_le_mul_of_nonneg_right (hgmin_le i) (Nat.cast_nonneg _)
        linarith
      have hdiv : (z i : ℝ) ≤ β / gmin := (le_div_iff₀ hgmin_pos).mpr (by linarith)
      have hlt_fl : β / gmin < (Nat.floor (β / gmin) : ℝ) + 1 :=
        Nat.lt_floor_add_one (β / gmin)
      have hcast : (z i : ℝ) < (K : ℝ) := by
        dsimp only [K]
        push_cast
        linarith
      exact_mod_cast hcast
  by_cases hhole : (Below \ B).Nonempty
  · -- Case 1: Minimal missing point z₀ ∈ Below \ B
    rcases Finset.exists_min_image (Below \ B) (fun z => ∑ i : Fin d, z i) hhole with
      ⟨z0, hz0_diff, hz0_min⟩
    have hz0_Below : z0 ∈ Below := (Finset.mem_sdiff.mp hz0_diff).1
    have hz0_notB : z0 ∉ B := (Finset.mem_sdiff.mp hz0_diff).2
    have hwz0 : weightR g z0 ≤ β := (hmem_Below z0).mp hz0_Below
    have hdeg_pos : 1 ≤ ∑ i : Fin d, z0 i := by
      by_contra h0
      have hall0 : ∀ i : Fin d, z0 i = 0 := by
        intro i
        have := Finset.single_le_sum (f := z0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hz0_eq : z0 = 0 := funext hall0
      rw [hz0_eq] at hz0_notB
      exact hz0_notB hB.1
    have hcoord_lb : ∀ i : Fin d,
        (z0 i : ℝ) * (β - weightR g z0 + g i) ≤
          ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))) := by
      intro i
      rcases Nat.eq_zero_or_pos (z0 i) with hzi0 | hzipos
      · rw [hzi0, Nat.cast_zero, zero_mul]
        exact Finset.sum_nonneg (fun x hx => hslack_nonneg i hx)
      · let y := Function.update z0 i (z0 i - 1)
        have hwy : weightR g y = weightR g z0 - g i := by
          rw [weightR_update]
          have hcast : ((z0 i - 1 : ℕ) : ℝ) = (z0 i : ℝ) - 1 := by
            rw [Nat.cast_sub hzipos, Nat.cast_one]
          rw [hcast]; ring
        have hy_Below : y ∈ Below := (hmem_Below y).mpr (by linarith [hg i])
        have hdegy : ∑ j : Fin d, y j < ∑ j : Fin d, z0 j := by
          have h1 : ∑ j : Fin d, y j = (z0 i - 1) + ∑ j ∈ Finset.univ.erase i, z0 j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            simp only [y, Function.update_self]
            congr 1
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          have h2 : ∑ j : Fin d, z0 j = z0 i + ∑ j ∈ Finset.univ.erase i, z0 j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          omega
        have hy_B : y ∈ B := by
          by_contra hy_notB
          exact not_le_of_gt hdegy (hz0_min y (Finset.mem_sdiff.mpr ⟨hy_Below, hy_notB⟩))
        have hLy : fiberLen B i y = z0 i - 1 := by
          apply le_antisymm
          · by_contra hgt
            have hge : z0 i ≤ fiberLen B i y := by omega
            have hz0_in : Function.update y i (z0 i) ∈ B :=
              (update_mem_iff_le_fiberLen hB i hy_B (z0 i)).mpr hge
            have hupd : Function.update y i (z0 i) = z0 := by
              dsimp only [y]
              rw [Function.update_idem, Function.update_eq_self]
            rw [hupd] at hz0_in
            exact hz0_notB hz0_in
          · have hy_upd : Function.update y i (z0 i - 1) ∈ B := by
              dsimp only [y]; rw [Function.update_idem]; exact hy_B
            exact (update_mem_iff_le_fiberLen hB i hy_B (z0 i - 1)).mp hy_upd
        let Fi := (Finset.range (z0 i)).image (fun t => Function.update z0 i t)
        have hFi_sub : Fi ⊆ B := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          have htle : t ≤ z0 i - 1 := by
            have := Finset.mem_range.mp ht; omega
          have heq_upd : Function.update z0 i t = Function.update y i t := by
            dsimp only [y]; rw [Function.update_idem]
          rw [heq_upd, update_mem_iff_le_fiberLen hB i hy_B, hLy]
          exact htle
        have hFi_inj : Set.InjOn (fun t : ℕ => Function.update z0 i t) (Finset.range (z0 i)) := by
          intro t1 _ t2 _ heq
          have := congrFun heq i
          simpa using this
        have hFi_sum : ∑ x ∈ Fi, (β - weightR g (Function.update x i (fiberLen B i x))) =
            (z0 i : ℝ) * (β - weightR g z0 + g i) := by
          rw [Finset.sum_image hFi_inj]
          have hcongr : ∑ t ∈ Finset.range (z0 i),
              (β - weightR g (Function.update (Function.update z0 i t) i
                (fiberLen B i (Function.update z0 i t)))) =
              ∑ _t ∈ Finset.range (z0 i), (β - weightR g z0 + g i) := by
            refine Finset.sum_congr rfl (fun t _ => ?_)
            have hL : fiberLen B i (Function.update z0 i t) = z0 i - 1 := by
              rw [fiberLen_update]; dsimp only [y] at hLy; rw [fiberLen_update] at hLy; exact hLy
            rw [hL, Function.update_idem]
            change β - weightR g y = β - weightR g z0 + g i
            linarith [hwy]
          rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (z0 i : ℝ) * (β - weightR g z0 + g i)
            = ∑ x ∈ Fi, (β - weightR g (Function.update x i (fiberLen B i x))) := hFi_sum.symm
          _ ≤ ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hFi_sub (fun x hx _ => hslack_nonneg i hx)
    have hsum_lb : ∑ i : Fin d, (z0 i : ℝ) * (β - weightR g z0 + g i) ≤ unnormDefectR B g β :=
      Finset.sum_le_sum (fun i _ => hcoord_lb i)
    have hident : ∑ i : Fin d, (z0 i : ℝ) * (β - weightR g z0 + g i) =
        (∑ i : Fin d, (z0 i : ℝ)) * (β - weightR g z0) + weightR g z0 := by
      have h1 : ∑ i : Fin d, (z0 i : ℝ) * (β - weightR g z0 + g i) =
          (∑ i : Fin d, (z0 i : ℝ) * (β - weightR g z0)) +
            ∑ i : Fin d, g i * (z0 i : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [h1, ← Finset.sum_mul]
      rfl
    have hdegR : (1 : ℝ) ≤ ∑ i : Fin d, (z0 i : ℝ) := by exact_mod_cast hdeg_pos
    have hge_β : β ≤ (∑ i : Fin d, (z0 i : ℝ)) * (β - weightR g z0) + weightR g z0 := by
      nlinarith [hwz0, hdegR]
    linarith
  · -- Case 2: Full sublevel set B = {z : w(z) ≤ β}
    have hB_iff : ∀ z : Fin d → ℕ, z ∈ B ↔ weightR g z ≤ β := by
      intro z
      constructor
      · exact fun hz => hβ_ub z hz
      · intro hw
        have hzB : z ∈ Below := (hmem_Below z).mpr hw
        by_contra hnotB
        exact hhole ⟨z, Finset.mem_sdiff.mpr ⟨hzB, hnotB⟩⟩
    let hc : Fin d → ℕ := fun i => Nat.floor (β / g i)
    have hhc_pos : ∀ i : Fin d, 1 ≤ hc i := by
      intro i
      have : ((1 : ℕ) : ℝ) ≤ β / g i := by
        simpa using (one_le_div (hg i)).mpr (hgi_le_β i)
      exact Nat.le_floor this
    have hhc_le : ∀ i : Fin d, (hc i : ℝ) * g i ≤ β := by
      intro i
      have hpos : 0 ≤ β / g i := div_nonneg (le_of_lt hβ_pos) (le_of_lt (hg i))
      exact (le_div_iff₀ (hg i)).mp (Nat.floor_le hpos)
    have hhc_gt : ∀ i : Fin d, β < ((hc i : ℝ) + 1) * g i := by
      intro i
      exact (div_lt_iff₀ (hg i)).mp (Nat.lt_floor_add_one (β / g i))
    rcases Finset.exists_mem_eq_inf' huniv_ne hc with ⟨iG, _, hiG_eq⟩
    let h := hc iG
    have hh_pos : 1 ≤ h := hhc_pos iG
    have hh_le_all : ∀ i : Fin d, h ≤ hc i := by
      intro i
      dsimp only [h]
      rw [← hiG_eq]
      exact Finset.inf'_le hc (Finset.mem_univ i)
    by_cases hall_eq : ∀ i : Fin d, hc i = h
    · -- Subcase 2a: All ⌊β / g_i⌋ = h forces B = P_h, contradiction!
      exfalso
      apply hnot_simplex h
      ext x
      rw [hB_iff, mem_simplex_iff]
      constructor
      · intro hw
        by_contra hsum_gt
        have hsum_ge : h + 1 ≤ ∑ i : Fin d, x i := by omega
        have hsumR : ((h : ℝ) + 1) ≤ ∑ i : Fin d, (x i : ℝ) := by exact_mod_cast hsum_ge
        have hhex : ∃ j : Fin d, 0 < x j := by
          by_contra hall0
          push Not at hall0
          have h0 : ∑ i : Fin d, x i = 0 :=
            Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall0 i))
          omega
        rcases hhex with ⟨j0, hj0⟩
        have hstrict : (β / ((h : ℝ) + 1)) * (∑ i : Fin d, (x i : ℝ)) < weightR g x := by
          rw [Finset.mul_sum]
          unfold weightR
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j0, Finset.mem_univ j0, ?_⟩
          · have hgi_gt : β / ((h : ℝ) + 1) < g i := by
              have := hhc_gt i; rw [hall_eq i] at this
              exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
            exact mul_le_mul_of_nonneg_right (le_of_lt hgi_gt) (Nat.cast_nonneg _)
          · have hgj_gt : β / ((h : ℝ) + 1) < g j0 := by
              have := hhc_gt j0; rw [hall_eq j0] at this
              exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
            have hxj_pos : (0 : ℝ) < (x j0 : ℝ) := Nat.cast_pos.mpr hj0
            exact mul_lt_mul_of_pos_right hgj_gt hxj_pos
        have h1 : β ≤ (β / ((h : ℝ) + 1)) * (∑ i : Fin d, (x i : ℝ)) := by
          have hh1pos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
          have : (β / ((h : ℝ) + 1)) * ((h : ℝ) + 1) = β := div_mul_cancel₀ β (ne_of_gt hh1pos)
          nlinarith [mul_le_mul_of_nonneg_left hsumR (div_nonneg (le_of_lt hβ_pos) (le_of_lt hh1pos))]
        linarith
      · intro hsum_le
        have hsumR : (∑ i : Fin d, (x i : ℝ)) ≤ (h : ℝ) := by exact_mod_cast hsum_le
        have hhRpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
        calc weightR g x
            = ∑ i : Fin d, g i * (x i : ℝ) := rfl
          _ ≤ ∑ i : Fin d, (β / (h : ℝ)) * (x i : ℝ) := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hgi_le : g i ≤ β / (h : ℝ) := by
                have := hhc_le i; rw [hall_eq i] at this
                exact (le_div_iff₀ hhRpos).mpr (by linarith)
              exact mul_le_mul_of_nonneg_right hgi_le (Nat.cast_nonneg _)
          _ = (β / (h : ℝ)) * ∑ i : Fin d, (x i : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ (β / (h : ℝ)) * (h : ℝ) :=
              mul_le_mul_of_nonneg_left hsumR (div_nonneg (le_of_lt hβ_pos) (le_of_lt hhRpos))
          _ = β := div_mul_cancel₀ β (ne_of_gt hhRpos)
    · -- Subcase 2b: Distinct coordinate floors h_{i_a} > h_{i_G} = h ≥ 1
      push Not at hall_eq
      rcases hall_eq with ⟨ia, hia_ne⟩
      have hia_gt : h < hc ia := lt_of_le_of_ne (hh_le_all ia) (Ne.symm hia_ne)
      have hia_ge : h + 1 ≤ hc ia := hia_gt
      have hia_ne_iG : ia ≠ iG := by
        intro heq; subst heq; exact Nat.lt_irrefl h hia_gt
      let a := g ia
      let G := g iG
      have ha_pos : 0 < a := hg ia
      have hG_pos : 0 < G := hg iG
      have ha_bound : ((h : ℝ) + 1) * a ≤ β := by
        have h1 : ((h : ℝ) + 1) ≤ (hc ia : ℝ) := by exact_mod_cast hia_ge
        nlinarith [hhc_le ia]
      have hG_le : (h : ℝ) * G ≤ β := hhc_le iG
      have hG_gt : β < ((h : ℝ) + 1) * G := hhc_gt iG
      have ha_lt_G : a < G := by
        have : ((h : ℝ) + 1) * a < ((h : ℝ) + 1) * G := lt_of_le_of_lt ha_bound hG_gt
        have hh1pos : (0 : ℝ) < (h : ℝ) + 1 := by positivity
        nlinarith
      -- Single coordinate iG contribution lower-bounds H
      have hiG_le_H : ∑ x ∈ B, (β - weightR g (Function.update x iG (fiberLen B iG x))) ≤
          unnormDefectR B g β := by
        unfold unnormDefectR
        exact Finset.single_le_sum
          (f := fun i => ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))))
          (fun i _ => Finset.sum_nonneg (fun x hx => hslack_nonneg i hx))
          (Finset.mem_univ iG)
      let s : ℕ → ℕ := fun k => Nat.floor ((β - ((k : ℝ) + 1) * G) / a) + 1
      have hs_pos : ∀ k : ℕ, 1 ≤ s k := fun _ => by dsimp only [s]; omega
      have hs_bounds : ∀ k < h,
          ((k : ℝ) + 1) * G - a ≤ β - (s k : ℝ) * a ∧
          β - (s k : ℝ) * a < ((k : ℝ) + 1) * G := by
        intro k hk
        have hk1 : (k : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hk
        have hnum_nn : 0 ≤ (β - ((k : ℝ) + 1) * G) / a := by
          apply div_nonneg _ (le_of_lt ha_pos)
          nlinarith
        have hfl_le := Nat.floor_le hnum_nn
        have hfl_lt := Nat.lt_floor_add_one ((β - ((k : ℝ) + 1) * G) / a)
        have hsk_cast : (s k : ℝ) = (Nat.floor ((β - ((k : ℝ) + 1) * G) / a) : ℝ) + 1 := by
          dsimp only [s]; push_cast; rfl
        have hmul1 : (Nat.floor ((β - ((k : ℝ) + 1) * G) / a) : ℝ) * a ≤
            β - ((k : ℝ) + 1) * G := (le_div_iff₀ ha_pos).mp hfl_le
        have hmul2 : β - ((k : ℝ) + 1) * G < (s k : ℝ) * a := by
          rw [hsk_cast]; exact (div_lt_iff₀ ha_pos).mp hfl_lt
        constructor <;> nlinarith
      have hs_inj : ∀ k1 < h, ∀ k2 < h, s k1 = s k2 → k1 = k2 := by
        intro k1 hk1 k2 hk2 hseq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hk12 : (k1 : ℝ) + 1 ≤ (k2 : ℝ) := by exact_mod_cast hlt
          have hb1 := (hs_bounds k1 hk1).2
          have hb2 := (hs_bounds k2 hk2).1
          rw [hseq] at hb1
          nlinarith
        · have hk21 : (k2 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast hgt
          have hb1 := (hs_bounds k1 hk1).1
          have hb2 := (hs_bounds k2 hk2).2
          rw [hseq] at hb1
          nlinarith
      -- Two-axis point constructor p(u, t) = u * e_{ia} + t * e_{iG}
      let pt : ℕ → ℕ → (Fin d → ℕ) :=
        fun u t => Function.update (Function.update 0 ia u) iG t
      have hpt_ia : ∀ u t : ℕ, pt u t ia = u := by
        intro u t; simp [pt, Function.update_of_ne hia_ne_iG]
      have hpt_iG : ∀ u t : ℕ, pt u t iG = t := by
        intro u t; simp [pt]
      have hpt_weight : ∀ u t : ℕ, weightR g (pt u t) = (u : ℝ) * a + (t : ℝ) * G := by
        intro u t
        dsimp only [pt]
        rw [weightR_update, weightR_update, weightR_zero]
        simp only [Function.update_of_ne hia_ne_iG.symm, Pi.zero_apply, Nat.cast_zero]
        ring
      -- Axis fiber (u = 0, 0 ≤ t ≤ h) and off-axis fibers (u = s k, 0 ≤ t ≤ k for k < h)
      let Faxis : Finset (Fin d → ℕ) := (Finset.range (h + 1)).image (pt 0)
      let Foff : ℕ → Finset (Fin d → ℕ) := fun k => (Finset.range (k + 1)).image (pt (s k))
      have hL_axis : ∀ t ≤ h, fiberLen B iG (pt 0 t) = h := by
        intro t _
        have h0h_B : pt 0 h ∈ B := (hB_iff (pt 0 h)).mpr (by rw [hpt_weight]; simp [hG_le])
        have h0h1_notB : pt 0 (h + 1) ∉ B := by
          rw [hB_iff, hpt_weight]; push_cast; linarith
        have hupd_eq : ∀ r : ℕ, Function.update (pt 0 t) iG r = pt 0 r := by
          intro r; dsimp only [pt]; rw [Function.update_idem]
        have hpt0t_B : pt 0 t ∈ B := (hB_iff (pt 0 t)).mpr (by
          rw [hpt_weight]
          simp only [Nat.cast_zero, zero_mul, zero_add]
          have htR : (t : ℝ) ≤ (h : ℝ) := by exact_mod_cast ‹t ≤ h›
          nlinarith)
        apply le_antisymm
        · by_contra hgt
          have hge : h + 1 ≤ fiberLen B iG (pt 0 t) := by omega
          have hin := (update_mem_iff_le_fiberLen hB iG hpt0t_B (h + 1)).mpr hge
          rw [hupd_eq] at hin
          exact h0h1_notB hin
        · have hin : Function.update (pt 0 t) iG h ∈ B := by rw [hupd_eq]; exact h0h_B
          exact (update_mem_iff_le_fiberLen hB iG hpt0t_B h).mp hin
      have hL_off : ∀ k < h, ∀ t ≤ k, fiberLen B iG (pt (s k) t) = k := by
        intro k hk t htk
        have hb := hs_bounds k hk
        have hsk_k_B : pt (s k) k ∈ B := (hB_iff _).mpr (by
          rw [hpt_weight]; linarith [hb.1, ha_lt_G])
        have hsk_k1_notB : pt (s k) (k + 1) ∉ B := by
          rw [hB_iff, hpt_weight]; push_cast; linarith [hb.2]
        have hupd_eq : ∀ r : ℕ, Function.update (pt (s k) t) iG r = pt (s k) r := by
          intro r; dsimp only [pt]; rw [Function.update_idem]
        have hpt_B : pt (s k) t ∈ B := (hB_iff _).mpr (by
          rw [hpt_weight]
          have htR : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htk
          nlinarith [hb.1, ha_lt_G])
        apply le_antisymm
        · by_contra hgt
          have hge : k + 1 ≤ fiberLen B iG (pt (s k) t) := by omega
          have hin := (update_mem_iff_le_fiberLen hB iG hpt_B (k + 1)).mpr hge
          rw [hupd_eq] at hin
          exact hsk_k1_notB hin
        · have hin : Function.update (pt (s k) t) iG k ∈ B := by rw [hupd_eq]; exact hsk_k_B
          exact (update_mem_iff_le_fiberLen hB iG hpt_B k).mp hin
      have hFaxis_sub : Faxis ⊆ B := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        have htle : t ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have htR : (t : ℝ) ≤ (h : ℝ) := by exact_mod_cast htle
        rw [hB_iff, hpt_weight]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        nlinarith
      have hFoff_sub : ∀ k ∈ Finset.range h, Foff k ⊆ B := by
        intro k hk x hx
        have hklt : k < h := Finset.mem_range.mp hk
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        have htle : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have htR : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast htle
        rw [hB_iff, hpt_weight]; nlinarith [(hs_bounds k hklt).1, ha_lt_G]
      let Uoff := (Finset.range h).biUnion Foff
      have hdisj_off : Set.PairwiseDisjoint (Finset.range h : Set ℕ) Foff := by
        intro k1 hk1 k2 hk2 hne
        change Disjoint (Foff k1) (Foff k2)
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨t1, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨t2, _, heq⟩
        have hia_eq : s k1 = s k2 := by
          have := congrFun heq ia
          rw [hpt_ia, hpt_ia] at this
          exact this.symm
        exact hne (hs_inj k1 (Finset.mem_range.mp hk1) k2 (Finset.mem_range.mp hk2) hia_eq)
      have hdisj_axis : Disjoint Faxis Uoff := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨t1, _, rfl⟩
        rcases Finset.mem_biUnion.mp hx2 with ⟨k, _, hxk⟩
        rcases Finset.mem_image.mp hxk with ⟨t2, _, heq⟩
        have hia_eq := congrFun heq ia
        rw [hpt_ia, hpt_ia] at hia_eq
        have := hs_pos k
        omega
      have hU_sub : Faxis ∪ Uoff ⊆ B := by
        rw [Finset.union_subset_iff]
        exact ⟨hFaxis_sub, Finset.biUnion_subset.mpr hFoff_sub⟩
      let slk : (Fin d → ℕ) → ℝ :=
        fun x => β - weightR g (Function.update x iG (fiberLen B iG x))
      have hsum_axis : ∑ x ∈ Faxis, slk x = ((h : ℝ) + 1) * (β - (h : ℝ) * G) := by
        have hinj0 : Set.InjOn (pt 0) (Finset.range (h + 1)) := by
          intro t1 _ t2 _ heq
          have := congrFun heq iG; rwa [hpt_iG, hpt_iG] at this
        rw [Finset.sum_image hinj0]
        have hcongr : ∑ t ∈ Finset.range (h + 1), slk (pt 0 t) =
            ∑ _t ∈ Finset.range (h + 1), (β - (h : ℝ) * G) := by
          refine Finset.sum_congr rfl (fun t ht => ?_)
          have htle : t ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          dsimp only [slk]
          rw [hL_axis t htle]
          have : Function.update (pt 0 t) iG h = pt 0 h := by
            dsimp only [pt]; rw [Function.update_idem]
          rw [this, hpt_weight]
          simp
        rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      have hsum_off_k : ∀ k ∈ Finset.range h,
          ((k : ℝ) + 1) * (G - a) ≤ ∑ x ∈ Foff k, slk x := by
        intro k hk
        have hklt : k < h := Finset.mem_range.mp hk
        have hinjk : Set.InjOn (pt (s k)) (Finset.range (k + 1)) := by
          intro t1 _ t2 _ heq
          have := congrFun heq iG; rwa [hpt_iG, hpt_iG] at this
        rw [Finset.sum_image hinjk]
        calc ((k : ℝ) + 1) * (G - a)
            = ∑ _t ∈ Finset.range (k + 1), (G - a) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
          _ ≤ ∑ t ∈ Finset.range (k + 1), slk (pt (s k) t) := by
                refine Finset.sum_le_sum (fun t ht => ?_)
                have htle : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
                dsimp only [slk]
                rw [hL_off k hklt t htle]
                have : Function.update (pt (s k) t) iG k = pt (s k) k := by
                  dsimp only [pt]; rw [Function.update_idem]
                rw [this, hpt_weight]
                linarith [(hs_bounds k hklt).1]
      have hsum_Uoff : (∑ k ∈ Finset.range h, ((k : ℝ) + 1)) * (G - a) ≤ ∑ x ∈ Uoff, slk x := by
        rw [Finset.sum_mul, Finset.sum_biUnion hdisj_off]
        exact Finset.sum_le_sum hsum_off_k
      have htri : 2 * (∑ k ∈ Finset.range h, ((k : ℝ) + 1)) = (h : ℝ) * ((h : ℝ) + 1) := by
        have hnat : (∑ k ∈ Finset.range h, k) * 2 + 2 * h = h * (h + 1) := by
          rw [Finset.sum_range_id_mul_two]
          rcases h with _ | h'
          · simp
          · simp only [Nat.add_sub_cancel]; ring
        have hcast : ((∑ k ∈ Finset.range h, k : ℕ) : ℝ) * 2 + 2 * (h : ℝ) =
            (h : ℝ) * ((h : ℝ) + 1) := by exact_mod_cast hnat
        have hsplit : ∑ k ∈ Finset.range h, ((k : ℝ) + 1) =
            (∑ k ∈ Finset.range h, (k : ℝ)) + (h : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        push_cast at hcast
        linarith
      have htotal_iG : ((h : ℝ) + 1) * β - ((h : ℝ) * ((h : ℝ) + 1) / 2) * (a + G) ≤
          ∑ x ∈ B, slk x := by
        have h1 : ∑ x ∈ Faxis ∪ Uoff, slk x ≤ ∑ x ∈ B, slk x :=
          Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun x hx _ => hslack_nonneg iG hx)
        rw [Finset.sum_union hdisj_axis, hsum_axis] at h1
        nlinarith [h1, hsum_Uoff, htri]
      have hhalf : β / 2 ≤ ((h : ℝ) + 1) * β - ((h : ℝ) * ((h : ℝ) + 1) / 2) * (a + G) := by
        have hhR_nn : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
        nlinarith [ha_bound, hG_le, mul_le_mul_of_nonneg_left ha_bound hhR_nn,
          mul_le_mul_of_nonneg_left hG_le (by linarith : (0 : ℝ) ≤ (h : ℝ) + 1)]
      linarith

/-- Signed test set `D = {z ∈ ℤ^d : |z^+|_1 ≤ h - 1, |z^-|_1 ≤ 1}` for Lemma 2. -/
def signedSimplexTest (d h : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-1 : ℤ) (h : ℤ))).filter
    (fun z => (∑ i : Fin d, Int.toNat (z i) ≤ h - 1) ∧
              (∑ i : Fin d, Int.toNat (-z i) ≤ 1))

theorem int_eq_toNat_sub_toNat_neg (z : ℤ) :
    (Int.toNat z : ℤ) - (Int.toNat (-z) : ℤ) = z := by
  omega

theorem toNat_sub_le_add (a b : ℤ) :
    Int.toNat (a - b) ≤ Int.toNat a + Int.toNat (-b) := by
  omega

theorem card_simplex_lt_signedSimplexTest {d h : ℕ} (hd : 2 ≤ d) (hh : 2 ≤ h) :
    (simplex d h).card < (signedSimplexTest d h).card := by
  let S0 := simplex d (h - 1)
  let Fh := (simplex d h).filter (fun y => ∑ j : Fin d, y j = h)
  have hsplit_Ph : simplex d h = S0 ∪ Fh := by
    ext y
    simp only [Finset.mem_union, S0, Fh, Finset.mem_filter, mem_simplex_iff]
    omega
  have hdisj_Ph : Disjoint S0 Fh := by
    rw [Finset.disjoint_left]
    intro y hy0 hyF
    have h1 := mem_simplex_iff.mp hy0
    have h2 := (Finset.mem_filter.mp hyF).2
    omega
  have hcard_Ph : (simplex d h).card = S0.card + Fh.card := by
    rw [hsplit_Ph, Finset.card_union_of_disjoint hdisj_Ph]
  let SigA : Finset (Fin d × (Fin d → ℕ)) :=
    ((Finset.univ : Finset (Fin d)) ×ˢ S0).filter (fun p => p.2 p.1 = 0)
  let emb0 : (Fin d → ℕ) → (Fin d → ℤ) := fun x j => (x j : ℤ)
  let emb1 : (Fin d × (Fin d → ℕ)) → (Fin d → ℤ) :=
    fun p => Function.update (fun j => (p.2 j : ℤ)) p.1 (-1)
  let D0 := S0.image emb0
  let D1 := SigA.image emb1
  have hD0_card : D0.card = S0.card := by
    refine Finset.card_image_of_injOn (fun x1 _ x2 _ heq => ?_)
    funext j
    have := congrFun heq j
    dsimp only [emb0] at this
    exact_mod_cast this
  have hD1_card : D1.card = SigA.card := by
    refine Finset.card_image_of_injOn (fun p1 hp1 p2 hp2 heq => ?_)
    have hx1_0 : p1.2 p1.1 = 0 := (Finset.mem_filter.mp hp1).2
    have hx2_0 : p2.2 p2.1 = 0 := (Finset.mem_filter.mp hp2).2
    have hi_eq : p1.1 = p2.1 := by
      by_contra hne
      have hval := congrFun heq p1.1
      dsimp only [emb1] at hval
      rw [Function.update_self, Function.update_of_ne hne] at hval
      omega
    have hx_eq : p1.2 = p2.2 := by
      funext j
      by_cases hj : j = p1.1
      · rw [hj, hx1_0, hi_eq, hx2_0]
      · have hval := congrFun heq j
        dsimp only [emb1] at hval
        have hj2 : j ≠ p2.1 := by rwa [← hi_eq]
        rw [Function.update_of_ne hj, Function.update_of_ne hj2] at hval
        exact_mod_cast hval
    exact Prod.ext hi_eq hx_eq
  have hdisj_D : Disjoint D0 D1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_image.mp hz0 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz1 with ⟨p, _, heq⟩
    have hval := congrFun heq p.1
    dsimp only [emb0, emb1] at hval
    rw [Function.update_self] at hval
    omega
  have hD_sub : D0 ∪ D1 ⊆ signedSimplexTest d h := by
    rw [Finset.union_subset_iff]
    constructor
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      have hsum : ∑ i : Fin d, x i ≤ h - 1 := mem_simplex_iff.mp hx
      unfold signedSimplexTest
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        have hxi : x i ≤ ∑ j : Fin d, x j :=
          Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        dsimp only [emb0]; omega
      · have : ∀ i : Fin d, Int.toNat (emb0 x i) = x i := fun i => by simp [emb0]
        simp only [this]; exact hsum
      · have : ∀ i : Fin d, Int.toNat (-emb0 x i) = 0 := fun i => by dsimp only [emb0]; omega
        simp [this]
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hxi0⟩
      have hxS0 : p.2 ∈ S0 := (Finset.mem_product.mp hp_prod).2
      have hsum : ∑ j : Fin d, p.2 j ≤ h - 1 := mem_simplex_iff.mp hxS0
      unfold signedSimplexTest
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_), ?_, ?_⟩
      · rw [Finset.mem_Icc]
        by_cases hjp : j = p.1
        · subst hjp; simp [emb1]
        · dsimp only [emb1]; rw [Function.update_of_ne hjp]
          have hxj : p.2 j ≤ ∑ l : Fin d, p.2 l :=
            Finset.single_le_sum (f := p.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
      · have hpos_eq : ∀ j : Fin d, Int.toNat (emb1 p j) = p.2 j := by
          intro j
          by_cases hjp : j = p.1
          · subst hjp; simp [emb1, hxi0]
          · dsimp only [emb1]; rw [Function.update_of_ne hjp]; simp
        simp only [hpos_eq]; exact hsum
      · have hneg_sum : ∑ j : Fin d, Int.toNat (-emb1 p j) = 1 := by
          rw [Finset.sum_eq_single p.1]
          · simp [emb1]
          · intro j _ hjp
            dsimp only [emb1]; rw [Function.update_of_ne hjp]; omega
          · intro ha; exact False.elim (ha (Finset.mem_univ p.1))
        omega
  -- Strict injection Fh → SigA missing (1, unitVec 0)
  have hFh_lt_SigA : Fh.card < SigA.card := by
    have hpos_Fh : ∀ y ∈ Fh, (Finset.univ.filter (fun j : Fin d => 0 < y j)).Nonempty := by
      intro y hy
      have hsum : ∑ j : Fin d, y j = h := (Finset.mem_filter.mp hy).2
      by_contra hempty
      have hall0 : ∀ j : Fin d, y j = 0 := by
        intro j
        by_contra hjne
        exact hempty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hjne⟩⟩
      have h0 : ∑ j : Fin d, y j = 0 := Finset.sum_eq_zero (fun j _ => hall0 j)
      omega
    let phi : (Fin d → ℕ) → (Fin d × (Fin d → ℕ)) := fun y =>
      if hy : y ∈ Fh then
        let imin := (Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy)
        (imin, Function.update y imin 0)
      else (⟨0, by omega⟩, 0)
    have hphi_maps : Fh.image phi ⊆ SigA := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
      have hphi_eq : phi y =
          ((Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy),
           Function.update y ((Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy)) 0) :=
        dite_eq_left_of_eq_true (eq_true hy)
      rw [hphi_eq]
      let Spos := Finset.univ.filter (fun j : Fin d => 0 < y j)
      let imin := Spos.min' (hpos_Fh y hy)
      have himin_mem : imin ∈ Spos := Finset.min'_mem Spos (hpos_Fh y hy)
      have hy_imin_pos : 0 < y imin := (Finset.mem_filter.mp himin_mem).2
      have hy_sum : ∑ j : Fin d, y j = h := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ imin, ?_⟩, ?_⟩
      · rw [mem_simplex_iff]
        have h1 : (∑ j : Fin d, Function.update y imin 0 j) + y imin = ∑ j : Fin d, y j := by
          have ha := Finset.add_sum_erase Finset.univ (Function.update y imin 0)
            (Finset.mem_univ imin)
          have hb := Finset.add_sum_erase Finset.univ y (Finset.mem_univ imin)
          simp only [Function.update_self, zero_add] at ha
          have hcongr : ∑ j ∈ Finset.univ.erase imin, Function.update y imin 0 j =
              ∑ j ∈ Finset.univ.erase imin, y j :=
            Finset.sum_congr rfl (fun j hj =>
              Function.update_of_ne (Finset.ne_of_mem_erase hj) 0 y)
          omega
        change ∑ j : Fin d, Function.update y imin 0 j ≤ h - 1
        omega
      · simp
    have hphi_inj : Set.InjOn phi (Fh : Set (Fin d → ℕ)) := by
      intro y1 hy1 y2 hy2 heq
      have hy1' : y1 ∈ Fh := hy1
      have hy2' : y2 ∈ Fh := hy2
      have hp1 : phi y1 =
          ((Finset.univ.filter (fun j : Fin d => 0 < y1 j)).min' (hpos_Fh y1 hy1'),
           Function.update y1 ((Finset.univ.filter (fun j : Fin d => 0 < y1 j)).min' (hpos_Fh y1 hy1')) 0) :=
        dite_eq_left_of_eq_true (eq_true hy1')
      have hp2 : phi y2 =
          ((Finset.univ.filter (fun j : Fin d => 0 < y2 j)).min' (hpos_Fh y2 hy2'),
           Function.update y2 ((Finset.univ.filter (fun j : Fin d => 0 < y2 j)).min' (hpos_Fh y2 hy2')) 0) :=
        dite_eq_left_of_eq_true (eq_true hy2')
      rw [hp1, hp2] at heq
      let i := (Finset.univ.filter (fun j : Fin d => 0 < y1 j)).min' (hpos_Fh y1 hy1')
      have himin_eq : i = (Finset.univ.filter (fun j : Fin d => 0 < y2 j)).min' (hpos_Fh y2 hy2') :=
        congrArg Prod.fst heq
      have hupd_eq : Function.update y1 i 0 = Function.update y2 i 0 := by
        have hsnd := congrArg Prod.snd heq
        dsimp only at hsnd
        rwa [← himin_eq] at hsnd
      have hother : ∀ j : Fin d, j ≠ i → y1 j = y2 j := by
        intro j hji
        have := congrFun hupd_eq j
        rwa [Function.update_of_ne hji, Function.update_of_ne hji] at this
      have hsum1 : ∑ j : Fin d, y1 j = h := (Finset.mem_filter.mp hy1').2
      have hsum2 : ∑ j : Fin d, y2 j = h := (Finset.mem_filter.mp hy2').2
      have hyi_eq : y1 i = y2 i := by
        have ha := Finset.add_sum_erase Finset.univ y1 (Finset.mem_univ i)
        have hb := Finset.add_sum_erase Finset.univ y2 (Finset.mem_univ i)
        have hcongr : ∑ j ∈ Finset.univ.erase i, y1 j = ∑ j ∈ Finset.univ.erase i, y2 j :=
          Finset.sum_congr rfl (fun j hj => hother j (Finset.ne_of_mem_erase hj))
        omega
      funext j
      by_cases hji : j = i
      · subst hji; exact hyi_eq
      · exact hother j hji
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, hd⟩
    have hi0_lt_i1 : i0 < i1 := by show (0 : ℕ) < 1; omega
    have hi0_ne_i1 : i1 ≠ i0 := ne_of_gt hi0_lt_i1
    let pstar : Fin d × (Fin d → ℕ) := (i1, unitVec i0)
    have hpstar_mem : pstar ∈ SigA := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i1, ?_⟩, ?_⟩
      · rw [mem_simplex_iff]
        have hsum1 : ∑ j : Fin d, unitVec i0 j = 1 := by
          rw [Finset.sum_eq_single i0]
          · simp
          · intro j _ hj; simp [unitVec_ne hj]
          · intro ha; exact False.elim (ha (Finset.mem_univ i0))
        dsimp only [pstar]; omega
      · exact unitVec_ne hi0_ne_i1
    have hpstar_not : pstar ∉ Fh.image phi := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hy, heq⟩
      have hp : phi y =
          ((Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy),
           Function.update y ((Finset.univ.filter (fun j : Fin d => 0 < y j)).min' (hpos_Fh y hy)) 0) :=
        dite_eq_left_of_eq_true (eq_true hy)
      rw [hp] at heq
      let Spos := Finset.univ.filter (fun j : Fin d => 0 < y j)
      let imin := Spos.min' (hpos_Fh y hy)
      have himin_eq : imin = i1 := congrArg Prod.fst heq
      have hupd_eq : Function.update y i1 0 = unitVec i0 := by
        have hsnd := congrArg Prod.snd heq
        dsimp only [pstar] at hsnd
        change Function.update y imin 0 = unitVec i0 at hsnd
        rwa [himin_eq] at hsnd
      have hy0 : y i0 = 1 := by
        have := congrFun hupd_eq i0
        rw [Function.update_of_ne hi0_ne_i1.symm, unitVec_self] at this
        exact this
      have hi0_Spos : i0 ∈ Spos :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i0, by omega⟩
      have hmin_le : imin ≤ i0 := Finset.min'_le Spos i0 hi0_Spos
      rw [himin_eq] at hmin_le
      exact not_le_of_gt hi0_lt_i1 hmin_le
    have hssub : Fh.image phi ⊂ SigA :=
      Finset.ssubset_iff_of_subset hphi_maps |>.mpr ⟨pstar, hpstar_mem, hpstar_not⟩
    calc Fh.card = (Fh.image phi).card := (Finset.card_image_of_injOn hphi_inj).symm
      _ < SigA.card := Finset.card_lt_card hssub
  have hD_ge : S0.card + SigA.card ≤ (signedSimplexTest d h).card := by
    calc S0.card + SigA.card
        = D0.card + D1.card := by rw [hD0_card, hD1_card]
      _ = (D0 ∪ D1).card := (Finset.card_union_of_disjoint hdisj_D).symm
      _ ≤ (signedSimplexTest d h).card := Finset.card_le_card hD_sub
  omega

/-- **Lemma 2** (Simplex residue obstruction):
For `d ≥ 2` and `h ≥ 2`, the discrete simplex `P_h = simplex d h` cannot be a system of
distinct representatives for an additive group `G` of order `|P_h|` under an additive
map from `ℤ^d`. -/
theorem simplex_not_residue_sdr {d h : ℕ} (hd : 2 ≤ d) (hh : 2 ≤ h)
    {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : Fintype.card G = (simplex d h).card)
    (φ : (Fin d → ℤ) →+ G) :
    ¬ Set.InjOn (fun x : Fin d → ℕ => φ (fun i => (x i : ℤ)))
        (simplex d h : Set (Fin d → ℕ)) := by
  intro hinj
  let D := signedSimplexTest d h
  have hlt : (Finset.univ : Finset G).card < D.card := by
    rw [Finset.card_univ, hG]
    exact card_simplex_lt_signedSimplexTest hd hh
  have hnot_injD : ¬ Set.InjOn φ (D : Set (Fin d → ℤ)) := by
    intro hinjD
    have hle : D.card ≤ (Finset.univ : Finset G).card := by
      rw [← Finset.card_image_of_injOn hinjD]
      exact Finset.card_le_card (Finset.subset_univ _)
    omega
  unfold Set.InjOn at hnot_injD
  push Not at hnot_injD
  rcases hnot_injD with ⟨z1, hz1, z2, hz2, hphi_eq, hzne⟩
  have hz1' := (Finset.mem_filter.mp hz1).2
  have hz2' := (Finset.mem_filter.mp hz2).2
  let u1 : Fin d → ℕ := fun i => Int.toNat (z1 i - z2 i)
  let u2 : Fin d → ℕ := fun i => Int.toNat (z2 i - z1 i)
  have hu1_mem : u1 ∈ simplex d h := by
    rw [mem_simplex_iff]
    calc ∑ i : Fin d, Int.toNat (z1 i - z2 i)
        ≤ ∑ i : Fin d, (Int.toNat (z1 i) + Int.toNat (-z2 i)) :=
            Finset.sum_le_sum (fun i _ => toNat_sub_le_add (z1 i) (z2 i))
      _ = (∑ i : Fin d, Int.toNat (z1 i)) + ∑ i : Fin d, Int.toNat (-z2 i) :=
            Finset.sum_add_distrib
      _ ≤ (h - 1) + 1 := Nat.add_le_add hz1'.1 hz2'.2
      _ = h := by omega
  have hu2_mem : u2 ∈ simplex d h := by
    rw [mem_simplex_iff]
    calc ∑ i : Fin d, Int.toNat (z2 i - z1 i)
        ≤ ∑ i : Fin d, (Int.toNat (z2 i) + Int.toNat (-z1 i)) :=
            Finset.sum_le_sum (fun i _ => toNat_sub_le_add (z2 i) (z1 i))
      _ = (∑ i : Fin d, Int.toNat (z2 i)) + ∑ i : Fin d, Int.toNat (-z1 i) :=
            Finset.sum_add_distrib
      _ ≤ (h - 1) + 1 := Nat.add_le_add hz2'.1 hz1'.2
      _ = h := by omega
  have hdiff_eq : (fun i => (u1 i : ℤ)) - (fun i => (u2 i : ℤ)) = z1 - z2 := by
    funext i
    simp only [Pi.sub_apply, u1, u2]
    have hneg : -(z1 i - z2 i) = z2 i - z1 i := by ring
    rw [← hneg]
    exact int_eq_toNat_sub_toNat_neg (z1 i - z2 i)
  have hphi_u : φ (fun i => (u1 i : ℤ)) = φ (fun i => (u2 i : ℤ)) := by
    have hsub0 : φ ((fun i => (u1 i : ℤ)) - (fun i => (u2 i : ℤ))) = 0 := by
      rw [hdiff_eq, map_sub, hphi_eq, sub_self]
    rwa [map_sub, sub_eq_zero] at hsub0
  have hu_eq : u1 = u2 := hinj hu1_mem hu2_mem hphi_u
  apply hzne
  funext i
  have h0 : (u1 i : ℤ) - (u2 i : ℤ) = 0 := by rw [hu_eq, sub_self]
  have hi := congrFun hdiff_eq i
  simp only [Pi.sub_apply] at hi
  linarith

/-- For `d ≥ 2` and `m(S) > d + 1`, Zhai's Apéry downset `B` differs from every `P_h`. -/
theorem aperyDownset_ne_simplex (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (hd : 2 ≤ d) (hm_gt : d + 1 < multiplicity S hS)
    (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (h : ℕ) :
    aperyDownset S hS g hg_closure hg_pos ≠ simplex d h := by
  intro heq
  set m := multiplicity S hS
  have hcard : (simplex d h).card = m := by
    rw [← heq, card_aperyDownset]
  rcases h with _ | _ | h'
  · rw [card_simplex_zero] at hcard; omega
  · rw [card_simplex_one] at hcard; omega
  · have hh2 : 2 ≤ h' + 2 := by omega
    have : NeZero m := ⟨by omega⟩
    let φ : (Fin d → ℤ) →+ ZMod m :=
      { toFun := fun z => ∑ i : Fin d, (g i : ZMod m) * (z i : ZMod m)
        map_zero' := by simp
        map_add' := fun z1 z2 => by
          simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib] }
    have hnot := simplex_not_residue_sdr hd hh2 (G := ZMod m)
      (by rw [ZMod.card, hcard]) φ
    apply hnot
    rw [← heq]
    intro x1 hx1 x2 hx2 hphi
    dsimp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hphi
    have hcast : ∀ x : Fin d → ℕ,
        (∑ i : Fin d, (g i : ZMod m) * ((x i : ℤ) : ZMod m)) =
          ((weightN g x : ℕ) : ZMod m) := by
      intro x
      unfold weightN
      push_cast
      rfl
    rw [hcast x1, hcast x2] at hphi
    have hmod : weightN g x1 % m = weightN g x2 % m := by
      have h1 := (ZMod.natCast_eq_natCast_iff (weightN g x1) (weightN g x2) m).mp hphi
      exact h1
    exact aperyDownset_residue_injOn S hS g hg_closure hg_pos hx1 hx2 hmod

/-- Finite-multiplicity deficit bound from Lemmas 1 and 2:
for `d = e(S) - 1 ≥ 2` and `m(S) > e(S)`, `η ≥ 1 / (2 * m(S))`. -/
theorem apery_eta_ge_one_div_two_mul_multiplicity (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) {d : ℕ} (hd : 2 ≤ d)
    (hm_gt : d + 1 < multiplicity S hS)
    (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_min : ∀ i : Fin d, g i ∈ (minGens S hS).erase (multiplicity S hS))
    (hg_inj : Function.Injective g) :
    let hg_pos : ∀ i : Fin d, 0 < g i :=
      fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
    let m := multiplicity S hS
    let β := maxApery S hS
    let B := aperyDownset S hS g hg_closure hg_pos
    let H := unnormDefectR B (fun i => (g i : ℝ)) (β : ℝ)
    (1 : ℝ) / (2 * (m : ℝ)) ≤ H / ((m : ℝ) * (β : ℝ)) := by
  intro hg_pos m β B H
  have hc_pos : 0 < conductor S hS := by
    by_contra hc0
    have hc0' : conductor S hS = 0 := by omega
    have hm1 := (multiplicity_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
    omega
  have hβ_eq : β = conductor S hS + m - 1 := maxApery_eq S hS hc_pos
  have hβ_pos : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_ub : ∀ x ∈ B, weightR (fun i => (g i : ℝ)) x ≤ (β : ℝ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hw : weightR (fun i => (g i : ℝ)) (aperyLexVec S hS g hg_closure hg_pos r) =
        (weightN g (aperyLexVec S hS g hg_closure hg_pos r) : ℝ) := by
      unfold weightR weightN; push_cast; rfl
    rw [hw, weightN_aperyLexVec]
    exact_mod_cast apery_le_maxApery S hS (Finset.mem_range.mp hr)
  have hH_lb : (β : ℝ) / 2 ≤ H :=
    weighted_downset_defect_ge_half_max (by omega) B
      (aperyDownset_isDownset S hS g hg_closure hg_pos)
      (unitVec_mem_aperyDownset S hS g hg_closure hg_min hg_inj)
      (fun i => (g i : ℝ)) (fun i => Nat.cast_pos.mpr (hg_pos i))
      (β : ℝ) hB_ub (aperyDownset_ne_simplex S hS hd hm_gt g hg_closure hg_pos)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Helper extracting an injective enumeration `g : Fin d → ℕ` of `(minGens S hS).erase m(S)`
whenever `embeddingDim S hS = d + 1`. -/
theorem exists_nonMultiplicity_gen_enum (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (he : embeddingDim S hS = d + 1) :
    ∃ g : Fin d → ℕ,
      Function.Injective g ∧
      (∀ i : Fin d, g i ∈ (minGens S hS).erase (multiplicity S hS)) ∧
      AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S := by
  set m := multiplicity S hS
  have hm_mem : m ∈ minGens S hS := multiplicity_mem_minGens S hS
  have hcard : ((minGens S hS).erase m).card = d := by
    rw [Finset.card_erase_of_mem hm_mem]
    change embeddingDim S hS - 1 = d
    omega
  let eqv : Fin d ≃ {x // x ∈ (minGens S hS).erase m} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let g : Fin d → ℕ := fun i => (eqv i).1
  have hg_inj : Function.Injective g := fun i1 i2 h12 => eqv.injective (Subtype.ext h12)
  have hg_mem : ∀ i : Fin d, g i ∈ (minGens S hS).erase m := fun i => (eqv i).2
  have hset_eq : insert m (Set.range g) = (minGens S hS : Set ℕ) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_range, Finset.mem_coe]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact hm_mem
      · exact Finset.mem_of_mem_erase (hg_mem i)
    · intro hx
      by_cases hxm : x = m
      · exact Or.inl hxm
      · right
        have hxe : x ∈ (minGens S hS).erase m := Finset.mem_erase.mpr ⟨hxm, hx⟩
        refine ⟨eqv.symm ⟨x, hxe⟩, ?_⟩
        dsimp only [g]
        simp
  refine ⟨g, hg_inj, hg_mem, ?_⟩
  rw [hset_eq]
  exact closure_minGens S hS

/-- Finite fixed-multiplicity conductor corollary of Lemmas 1 and 2:
for `e(S) ≥ 3` and `c(S) + m(S) - 1 ≥ m(S) * (e(S) - 2) * (m(S) - 1)`, Wilf's inequality
`c(S) ≤ e(S) * n(S)` holds. -/
theorem wilf_of_conductor_ge_quadratic_threshold (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (he3 : 3 ≤ embeddingDim S hS)
    (hcond : multiplicity S hS * (embeddingDim S hS - 2) * (multiplicity S hS - 1) ≤
      conductor S hS + multiplicity S hS - 1) :
    conductor S hS ≤ embeddingDim S hS * leftCount S hS := by
  set m := multiplicity S hS
  set e := embeddingDim S hS
  set c := conductor S hS
  set n := leftCount S hS
  have he_le_m : e ≤ m := embeddingDim_le_multiplicity S hS
  rcases eq_or_lt_of_le he_le_m with hme | hm_gt
  · exact wilf_of_multiplicity_eq_embeddingDim S hS hme.symm
  · let d := e - 1
    have hd : 2 ≤ d := by omega
    have he_eq : e = d + 1 := by omega
    have hc_pos : 0 < c := by
      by_contra hc0
      have hc0' : c = 0 := by omega
      have he1 := (embeddingDim_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
      omega
    rcases exists_nonMultiplicity_gen_enum S hS he_eq with ⟨g, hg_inj, hg_min, hg_cl⟩
    have hg_pos : ∀ i : Fin d, 0 < g i :=
      fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
    have heta := apery_eta_ge_one_div_two_mul_multiplicity S hS hd (by omega)
      g hg_cl hg_min hg_inj
    have hid := (wilf_surplus_and_leftCount_identities S hS hc_pos he_eq g hg_cl hg_pos).1
    set β := maxApery S hS
    have hβ_eq : β = c + m - 1 := maxApery_eq S hS hc_pos
    have hβ_pos : (0 : ℝ) < (β : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hβ_eta : (β : ℝ) / (2 * (m : ℝ)) ≤
        (β : ℝ) * (unnormDefectR (aperyDownset S hS g hg_cl hg_pos)
          (fun i => (g i : ℝ)) (β : ℝ) / ((m : ℝ) * (β : ℝ))) := by
      have := mul_le_mul_of_nonneg_left heta (le_of_lt hβ_pos)
      linarith [show (β : ℝ) * ((1 : ℝ) / (2 * (m : ℝ))) = (β : ℝ) / (2 * (m : ℝ)) by ring]
    have hcondR : (m : ℝ) * ((e : ℝ) - 2) * ((m : ℝ) - 1) ≤ (β : ℝ) := by
      have hcast : ((m * (e - 2) * (m - 1) : ℕ) : ℝ) ≤ (β : ℝ) := by
        rw [hβ_eq]; exact_mod_cast hcond
      have he2 : 2 ≤ e := by omega
      have hm1 : 1 ≤ m := by omega
      push_cast [Nat.cast_sub he2, Nat.cast_sub hm1] at hcast
      exact hcast
    have hdiv : ((e : ℝ) - 2) * ((m : ℝ) - 1) / 2 ≤ (β : ℝ) / (2 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hsurp_nn : (0 : ℝ) ≤ (e : ℝ) * (n : ℝ) - (c : ℝ) := by
      linarith [hid, hβ_eta, hdiv]
    have hcast_le : (c : ℝ) ≤ ((e * n : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast_le


end WilfDensityGap.Internal
