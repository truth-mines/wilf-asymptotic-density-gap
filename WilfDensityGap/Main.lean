module

public import WilfDensityGap.UniformDeficit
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
# Section 5: Conductor Cutoff, Strict Asymptotic Wilf Density Gap, Finiteness of Counterexamples, and Zhai's Limit Question
-/

theorem exists_linear_comb_of_mem_closure_range {e : ℕ} (gen : Fin e → ℕ)
    {t : ℕ} (ht : t ∈ AddSubmonoid.closure (Set.range gen)) :
    ∃ coeff : Fin e → ℕ, ∑ i : Fin e, gen i * coeff i = t := by
  refine AddSubmonoid.closure_induction
    (fun a ha => ?_)
    ⟨fun _ => 0, by simp⟩
    (fun a b _ _ iha ihb => ?_) ht
  · rcases ha with ⟨i0, rfl⟩
    refine ⟨unitVec i0, ?_⟩
    rw [Finset.sum_eq_single i0]
    · simp [unitVec]
    · intro j _ hne; simp [unitVec, hne]
    · intro h; exact (h (Finset.mem_univ i0)).elim
  · rcases iha with ⟨ca, rfl⟩
    rcases ihb with ⟨cb, rfl⟩
    refine ⟨fun i => ca i + cb i, ?_⟩
    simp only [Nat.mul_add, Finset.sum_add_distrib]

/-- Zhai's Lemma 4 factorization bound:
every integer in `[c(S), 2 c(S)]` has a representation in the `e(S)` minimal generators with
each coefficient at most `(2 c(S)) / m(S)`, giving `c(S) + 1 ≤ ((2 c(S)) / m(S) + 1)^{e(S)}`. -/
theorem conductor_succ_le_pow_factorizations (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) :
    conductor S hS + 1 ≤
      ((2 * conductor S hS) / multiplicity S hS + 1) ^ embeddingDim S hS := by
  set c := conductor S hS
  set m := multiplicity S hS
  set e := embeddingDim S hS
  have hm_pos : 0 < m := multiplicity_pos S hS
  let eqv : Fin e ≃ {x // x ∈ minGens S hS} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm
  let gen : Fin e → ℕ := fun i => (eqv i).1
  have hgen_ge_m : ∀ i : Fin e, m ≤ gen i := by
    intro i
    have hmin : IsMinimalGen S (gen i) := (mem_minGens_iff S hS).mp (eqv i).2
    exact multiplicity_le_of_pos_mem S hS hmin.1 hmin.2.1
  have hrange_eq : Set.range gen = (minGens S hS : Set ℕ) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩; exact (eqv i).2
    · intro hx; exact ⟨eqv.symm ⟨x, hx⟩, by dsimp only [gen]; simp⟩
  have hcl : AddSubmonoid.closure (Set.range gen) = S := by
    rw [hrange_eq]; exact closure_minGens S hS
  let Qmax : ℕ := (2 * c) / m
  let Box : Finset (Fin e → ℕ) := Fintype.piFinset (fun _ : Fin e => Finset.range (Qmax + 1))
  have hBox_card : Box.card = (Qmax + 1) ^ e := by
    dsimp only [Box]; rw [Fintype.card_piFinset]; simp
  have hex_rep : ∀ t ∈ Finset.Icc c (2 * c),
      ∃ coeff : Fin e → ℕ, coeff ∈ Box ∧ ∑ i : Fin e, gen i * coeff i = t := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨hct, ht2c⟩
    have htS : t ∈ S := mem_of_conductor_le S hS hct
    rcases exists_linear_comb_of_mem_closure_range gen (hcl.symm ▸ htS) with ⟨coeff, hsum⟩
    refine ⟨coeff, Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr ?_), hsum⟩
    have hsingle : gen i * coeff i ≤ t := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun j => gen j * coeff j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hm_mul : coeff i * m ≤ 2 * c := by
      calc coeff i * m = m * coeff i := mul_comm _ _
        _ ≤ gen i * coeff i := Nat.mul_le_mul_right _ (hgen_ge_m i)
        _ ≤ t := hsingle
        _ ≤ 2 * c := ht2c
    have hdiv : coeff i ≤ (2 * c) / m := (Nat.le_div_iff_mul_le hm_pos).mpr hm_mul
    omega
  let chooseRep : ℕ → (Fin e → ℕ) := fun t =>
    if ht : t ∈ Finset.Icc c (2 * c) then Classical.choose (hex_rep t ht) else fun _ => 0
  have hrep_mem : ∀ t ∈ Finset.Icc c (2 * c), chooseRep t ∈ Box := by
    intro t ht; dsimp only [chooseRep]; simp only [ht, ↓reduceDIte]
    exact (Classical.choose_spec (hex_rep t ht)).1
  have hrep_sum : ∀ t ∈ Finset.Icc c (2 * c), ∑ i : Fin e, gen i * chooseRep t i = t := by
    intro t ht; dsimp only [chooseRep]; simp only [ht, ↓reduceDIte]
    exact (Classical.choose_spec (hex_rep t ht)).2
  have hrep_inj : Set.InjOn chooseRep (Finset.Icc c (2 * c) : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    rw [← hrep_sum t1 ht1, ← hrep_sum t2 ht2, heq]
  have hIcc_card : (Finset.Icc c (2 * c)).card = c + 1 := by
    rw [Nat.card_Icc]; omega
  calc c + 1
      = (Finset.Icc c (2 * c)).card := hIcc_card.symm
    _ = ((Finset.Icc c (2 * c)).image chooseRep).card :=
          (Finset.card_image_of_injOn hrep_inj).symm
    _ ≤ Box.card := Finset.card_le_card (Finset.image_subset_iff.mpr hrep_mem)
    _ = (Qmax + 1) ^ e := hBox_card

theorem conductor_succ_le_pow_rat (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    (conductor S hS : ℚ) + 1 ≤
      (1 + 2 * (conductor S hS : ℚ) / (multiplicity S hS : ℚ)) ^ embeddingDim S hS := by
  set c := conductor S hS
  set m := multiplicity S hS
  set e := embeddingDim S hS
  have hm_pos : 0 < m := multiplicity_pos S hS
  have hmQ_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  have hnat := conductor_succ_le_pow_factorizations S hS
  have hcast : (c : ℚ) + 1 ≤ (((2 * c) / m : ℕ) + 1 : ℚ) ^ e := by
    exact_mod_cast hnat
  have hdiv_le : (((2 * c) / m : ℕ) : ℚ) ≤ 2 * (c : ℚ) / (m : ℚ) := by
    rw [le_div_iff₀ hmQ_pos]
    have h1 : ((2 * c) / m) * m ≤ 2 * c := Nat.div_mul_le_self (2 * c) m
    have h2 : ((((2 * c) / m) * m : ℕ) : ℚ) ≤ ((2 * c : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    exact h2
  have hbase_le : (((2 * c) / m : ℕ) + 1 : ℚ) ≤ 1 + 2 * (c : ℚ) / (m : ℚ) := by
    linarith only [hdiv_le]
  exact le_trans hcast (pow_le_pow_left₀ (by positivity) hbase_le e)

/-- **Main Theorem 1** (Strict Asymptotic Wilf Density Gap in `ℚ`):
For every `e ≥ 3`, there are explicit rational constants `b_e = wilfGap e > 0` and
`C_e = conductorCutoff e` such that every numerical semigroup `S` of embedding dimension `e`
with `m(S) > e` and `c(S) > C_e` satisfies
`1 / e + b_e < n(S) / c(S)`. -/
theorem strict_wilf_density_gap (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (he : 3 ≤ embeddingDim S hS)
    (hm_gt : embeddingDim S hS < multiplicity S hS)
    (hc_gt : conductorCutoff (embeddingDim S hS) < (conductor S hS : ℚ)) :
    1 / (embeddingDim S hS : ℚ) + wilfGap (embeddingDim S hS) <
      (leftCount S hS : ℚ) / (conductor S hS : ℚ) := by
  set e := embeddingDim S hS
  set m := multiplicity S hS
  set c := conductor S hS
  set n := leftCount S hS
  let d := e - 1
  have hd : 2 ≤ d := by omega
  have he_eq : e = d + 1 := by omega
  have hm_pos : 0 < m := by omega
  have hdelta_pos : 0 < wilfDelta d := wilfDelta_pos (by omega)
  have hcutoff_pos : 0 < conductorCutoff e := by
    unfold conductorCutoff
    have heQ_pos : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.mpr (by omega)
    set Bq : ℚ := 1 + 2 * (e : ℚ) / wilfDelta (e - 1)
    have hbase_gt1 : (1 : ℚ) < Bq := by
      dsimp only [Bq]
      have : (0 : ℚ) < 2 * (e : ℚ) / wilfDelta (e - 1) := by
        change 0 < 2 * (e : ℚ) / wilfDelta d
        positivity
      linarith only [this]
    have hpow_gt1 : (1 : ℚ) < Bq ^ e := by
      have hexp : e = 1 + (e - 1) := by omega
      have hge1 : 1 ≤ Bq ^ (e - 1) := one_le_pow₀ (le_of_lt hbase_gt1)
      have h1 : Bq ≤ Bq ^ e := by
        conv_rhs => rw [hexp, pow_add, pow_one]
        nlinarith only [hbase_gt1, hge1]
      linarith only [hbase_gt1, h1]
    linarith only [hpow_gt1]
  have hcQ_pos : (0 : ℚ) < (c : ℚ) := lt_trans hcutoff_pos hc_gt
  have hc_pos : 0 < c := Nat.cast_pos.mp hcQ_pos
  -- Deduce m / c < δ_d / e from c > C_e and conductor_succ_le_pow_rat
  have hpow_lt : (1 + 2 * (e : ℚ) / wilfDelta d) ^ e <
      (1 + 2 * (c : ℚ) / (m : ℚ)) ^ e := by
    have h1 : (1 + 2 * (e : ℚ) / wilfDelta d) ^ e = conductorCutoff e + 1 := by
      unfold conductorCutoff; change (1 + 2 * (e : ℚ) / wilfDelta d) ^ e =
        (1 + 2 * (e : ℚ) / wilfDelta d) ^ e - 1 + 1; ring
    have h2 := conductor_succ_le_pow_rat S hS
    linarith only [h1, hc_gt, h2]
  have hbase_lt : 1 + 2 * (e : ℚ) / wilfDelta d < 1 + 2 * (c : ℚ) / (m : ℚ) := by
    by_contra hge
    push Not at hge
    have hmQ_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
    have hnn : (0 : ℚ) ≤ 1 + 2 * (c : ℚ) / (m : ℚ) := by positivity
    have hpow_ge := pow_le_pow_left₀ hnn hge e
    linarith only [hpow_lt, hpow_ge]
  have hmc_lt : (m : ℚ) / (c : ℚ) < wilfDelta d / (e : ℚ) := by
    have hmQ_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
    have heQ_pos : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.mpr (by omega)
    have h1 : 2 * (e : ℚ) / wilfDelta d < 2 * (c : ℚ) / (m : ℚ) := by linarith only [hbase_lt]
    rw [div_lt_div_iff₀ hdelta_pos hmQ_pos] at h1
    rw [div_lt_div_iff₀ hcQ_pos heQ_pos]
    linarith only [h1]
  -- Combine with Eq. (2) and apery_eta_ge_wilfDelta in ℝ
  rcases exists_nonMultiplicity_gen_enum S hS he_eq with ⟨g, hg_inj, hg_min, hg_cl⟩
  have hg_pos : ∀ i : Fin d, 0 < g i :=
    fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
  have heta := apery_eta_ge_wilfDelta S hS hd (by omega) g hg_cl hg_min hg_inj
  have hid2 := (wilf_surplus_and_leftCount_identities S hS hc_pos he_eq g hg_cl hg_pos).2
  set β := maxApery S hS
  have hβ_eq : β = c + m - 1 := maxApery_eq S hS hc_pos
  have hβ_ge_c : (c : ℝ) ≤ (β : ℝ) := by
    have : c ≤ β := by omega
    exact_mod_cast this
  have hcR_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  have heR_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdeltaR_pos : (0 : ℝ) < (wilfDelta d : ℝ) := Rat.cast_pos.mpr hdelta_pos
  set ηR : ℝ := unnormDefectR (aperyDownset S hS g hg_cl hg_pos)
    (fun i => (g i : ℝ)) (β : ℝ) / ((m : ℝ) * (β : ℝ))
  have hβ_prod : (c : ℝ) * (1 + (wilfDelta d : ℝ)) ≤ (β : ℝ) * (1 + ηR) :=
    mul_le_mul hβ_ge_c (by linarith only [heta]) (by positivity) (by positivity)
  have hn_lb : (c : ℝ) * (1 + (wilfDelta d : ℝ)) / (e : ℝ) - ((m : ℝ) - 1) / 2 ≤ (n : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hβ_prod (le_of_lt heR_pos)
    linarith only [hid2, hdiv]
  have hmcR_lt : (m : ℝ) / (c : ℝ) < (wilfDelta d : ℝ) / (e : ℝ) := by
    have hq := Rat.cast_lt (K := ℝ).mpr hmc_lt
    push_cast at hq; exact hq
  have hgapR : 1 / (e : ℝ) + (wilfGap e : ℝ) < (n : ℝ) / (c : ℝ) := by
    have hgap_eq : (wilfGap e : ℝ) = (wilfDelta d : ℝ) / (2 * (e : ℝ)) := by
      unfold wilfGap; change (((wilfDelta d / (2 * (e : ℚ))) : ℚ) : ℝ) = _; push_cast; rfl
    rw [hgap_eq]
    have hdiv_n : ((c : ℝ) * (1 + (wilfDelta d : ℝ)) / (e : ℝ) - ((m : ℝ) - 1) / 2) / (c : ℝ) ≤
        (n : ℝ) / (c : ℝ) :=
      div_le_div_of_nonneg_right hn_lb (le_of_lt hcR_pos)
    have halg : ((c : ℝ) * (1 + (wilfDelta d : ℝ)) / (e : ℝ) - ((m : ℝ) - 1) / 2) / (c : ℝ) =
        (1 + (wilfDelta d : ℝ)) / (e : ℝ) - (1 / 2) * ((m : ℝ) / (c : ℝ)) +
          1 / (2 * (c : ℝ)) := by
      field_simp [ne_of_gt hcR_pos, ne_of_gt heR_pos]
      ring
    have hpos_2c : (0 : ℝ) < 1 / (2 * (c : ℝ)) := by positivity
    have halg2 : 1 / (e : ℝ) + (wilfDelta d : ℝ) / (2 * (e : ℝ)) =
        (1 + (wilfDelta d : ℝ)) / (e : ℝ) - (1 / 2) * ((wilfDelta d : ℝ) / (e : ℝ)) := by
      field_simp [ne_of_gt heR_pos]
      ring
    linarith only [hdiv_n, halg, hpos_2c, halg2, hmcR_lt]
  have hcastQ : (((1 / (e : ℚ) + wilfGap e : ℚ)) : ℝ) < (((n : ℚ) / (c : ℚ) : ℚ) : ℝ) := by
    push_cast; exact hgapR
  exact Rat.cast_lt.mp hcastQ

/-- Real-valued formulation of **Main Theorem 1** (`strict_wilf_density_gap`). -/
theorem strict_wilf_density_gap_real (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (he : 3 ≤ embeddingDim S hS)
    (hm_gt : embeddingDim S hS < multiplicity S hS)
    (hc_gt : (conductorCutoff (embeddingDim S hS) : ℝ) < (conductor S hS : ℝ)) :
    1 / (embeddingDim S hS : ℝ) + (wilfGap (embeddingDim S hS) : ℝ) <
      (leftCount S hS : ℝ) / (conductor S hS : ℝ) := by
  have hcQ : conductorCutoff (embeddingDim S hS) < (conductor S hS : ℚ) := by
    have hR : (conductorCutoff (embeddingDim S hS) : ℝ) <
        ((conductor S hS : ℚ) : ℝ) := by simpa using hc_gt
    exact Rat.cast_lt.mp hR
  have hq := strict_wilf_density_gap S hS he hm_gt hcQ
  have hR := Rat.cast_lt (K := ℝ).mpr hq
  push_cast at hR
  exact hR

/-- **Main Corollary 1** (Finitely many Wilf counterexamples at any fixed embedding dimension,
fixed embedding dimension):
For every `e : ℕ`, the set of numerical semigroups of embedding dimension `e` violating
Wilf's inequality `c(S) ≤ e * n(S)` is finite. -/
theorem finite_wilf_counterexamples_fixed_embedding_dim (e : ℕ) :
    ({S : AddSubmonoid ℕ | ∃ hS : IsNumericalSemigroup S,
      embeddingDim S hS = e ∧ e * leftCount S hS < conductor S hS}).Finite := by
  let C_nat : ℕ := if e < 3 then 0 else Nat.floor (conductorCutoff e) + 1
  have hcond_bound : ∀ S : AddSubmonoid ℕ,
      (∃ hS : IsNumericalSemigroup S,
        embeddingDim S hS = e ∧ e * leftCount S hS < conductor S hS) →
      ∃ hS : IsNumericalSemigroup S, conductor S hS ≤ C_nat := by
    rintro S ⟨hS, he_eq, hviol⟩
    refine ⟨hS, ?_⟩
    have he1 : 1 ≤ embeddingDim S hS := one_le_embeddingDim S hS
    rcases lt_trichotomy e 2 with he_lt2 | rfl | he_gt2
    · -- e = 1: conductor = 0, impossible
      have he_is1 : embeddingDim S hS = 1 := by omega
      have hc0 := (embeddingDim_eq_one_iff_conductor_eq_zero S hS).mp he_is1
      omega
    · -- e = 2: 2 * n = c, impossible
      have h2n := two_mul_leftCount_eq_conductor_of_embeddingDim_eq_two S hS he_eq
      omega
    · -- e ≥ 3
      have he3 : 3 ≤ embeddingDim S hS := by omega
      have he_not_lt3 : ¬ e < 3 := by omega
      dsimp only [C_nat]
      simp only [he_not_lt3, ↓reduceIte]
      have he_le_m := embeddingDim_le_multiplicity S hS
      rcases eq_or_lt_of_le he_le_m with hme | hm_gt
      · have hwilf := wilf_of_multiplicity_eq_embeddingDim S hS hme.symm
        rw [he_eq] at hwilf
        omega
      · have hle_cut : (conductor S hS : ℚ) ≤ conductorCutoff e := by
          by_contra hgt
          push Not at hgt
          rw [← he_eq] at hgt
          have hgap := strict_wilf_density_gap S hS he3 hm_gt hgt
          have hb_pos : 0 < wilfGap (embeddingDim S hS) := wilfGap_pos he3
          have hc_pos : 0 < conductor S hS := by omega
          have hcQ_pos : (0 : ℚ) < (conductor S hS : ℚ) := Nat.cast_pos.mpr hc_pos
          have heQ_pos : (0 : ℚ) < (embeddingDim S hS : ℚ) := Nat.cast_pos.mpr (by omega)
          have h1 : 1 / (embeddingDim S hS : ℚ) <
              (leftCount S hS : ℚ) / (conductor S hS : ℚ) := by linarith only [hgap, hb_pos]
          rw [div_lt_div_iff₀ heQ_pos hcQ_pos] at h1
          have hviolQ : ((embeddingDim S hS : ℚ) * (leftCount S hS : ℚ)) <
              (conductor S hS : ℚ) := by
            rw [he_eq]
            exact_mod_cast hviol
          linarith only [h1, hviolQ]
        have hfl : conductor S hS ≤ Nat.floor (conductorCutoff e) := Nat.le_floor hle_cut
        omega
  -- Inject into the finite powerset of Finset.range C_nat
  let lowTrace : AddSubmonoid ℕ → Finset ℕ :=
    fun S => (Finset.range C_nat).filter (· ∈ S)
  let ViolSet : Set (AddSubmonoid ℕ) :=
    {S : AddSubmonoid ℕ | ∃ hS : IsNumericalSemigroup S,
      embeddingDim S hS = e ∧ e * leftCount S hS < conductor S hS}
  have hmaps : Set.MapsTo lowTrace ViolSet
      (((Finset.range C_nat).powerset : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro S _
    change lowTrace S ∈ (Finset.range C_nat).powerset
    rw [Finset.mem_powerset]
    exact Finset.filter_subset _ _
  have hinj : Set.InjOn lowTrace ViolSet := by
    intro S1 h1 S2 h2 heq
    rcases hcond_bound S1 h1 with ⟨hS1, hc1⟩
    rcases hcond_bound S2 h2 with ⟨hS2, hc2⟩
    ext x
    by_cases hlt : x < C_nat
    · have hm1 : x ∈ lowTrace S1 ↔ x ∈ S1 := by
        dsimp only [lowTrace]; simp [Finset.mem_filter, Finset.mem_range, hlt]
      have hm2 : x ∈ lowTrace S2 ↔ x ∈ S2 := by
        dsimp only [lowTrace]; simp [Finset.mem_filter, Finset.mem_range, hlt]
      rw [← hm1, ← hm2, heq]
    · have hge : C_nat ≤ x := Nat.le_of_not_lt hlt
      exact iff_of_true
        (mem_of_conductor_le S1 hS1 (le_trans hc1 hge))
        (mem_of_conductor_le S2 hS2 (le_trans hc2 hge))
  exact ((Finset.range C_nat).powerset.finite_toSet.subset (Set.mapsTo_iff_image_subset.mp hmaps)).of_finite_image hinj

/-- Set of Wilf densities `n(S) / c(S)` over all numerical semigroups `S` of embedding
dimension `e` and multiplicity `m(S) > M`. -/
def zhaiDensitySet (M e : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S),
    embeddingDim S hS = e ∧ M < multiplicity S hS ∧
    x = (leftCount S hS : ℝ) / (conductor S hS : ℝ)}

/-- Zhai's asymptotic density function `F(M, e) = inf { n(S)/c(S) : e(S) = e, m(S) > M }`. -/
noncomputable def zhaiF (M e : ℕ) : ℝ :=
  sInf (zhaiDensitySet M e)

theorem zhaiDensitySet_nonempty {e : ℕ} (he : 2 ≤ e) (M : ℕ) :
    (zhaiDensitySet M e).Nonempty := by
  let m : ℕ := max (M + 1) e
  have hme : e ≤ m := le_max_right _ _
  have hMm : M < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _)
  let S := intervalSemigroup m e
  let hS := intervalSemigroup_isNumerical m e he hme
  rcases intervalSemigroup_multiplicity_and_embeddingDim m e he hme with ⟨hmult, hemb⟩
  refine ⟨(leftCount S hS : ℝ) / (conductor S hS : ℝ), S, hS, hemb, ?_, rfl⟩
  change M < multiplicity (intervalSemigroup m e) hS
  rw [hmult]
  exact hMm

theorem zhaiDensitySet_bddBelow (M e : ℕ) : BddBelow (zhaiDensitySet M e) := by
  refine ⟨0, ?_⟩
  rintro x ⟨S, hS, _, _, rfl⟩
  positivity

theorem zhaiDensitySet_le_one {M e : ℕ} {x : ℝ} (hx : x ∈ zhaiDensitySet M e) : x ≤ 1 := by
  rcases hx with ⟨S, hS, _, _, rfl⟩
  rcases Nat.eq_zero_or_pos (conductor S hS) with hc0 | hc_pos
  · simp [hc0]
  · rw [div_le_one (Nat.cast_pos.mpr hc_pos)]
    exact_mod_cast leftCount_le_conductor S hS

theorem zhaiF_monotone {e : ℕ} (he : 2 ≤ e) : Monotone (fun M => zhaiF M e) := by
  intro M1 M2 h12
  unfold zhaiF
  refine csInf_le_csInf (zhaiDensitySet_bddBelow M1 e) (zhaiDensitySet_nonempty he M2) ?_
  rintro x ⟨S, hS, hemb, hM2, rfl⟩
  exact ⟨S, hS, hemb, lt_of_le_of_lt h12 hM2, rfl⟩

theorem zhaiF_bddAbove {e : ℕ} (he : 2 ≤ e) : BddAbove (Set.range (fun M => zhaiF M e)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨M, rfl⟩
  rcases zhaiDensitySet_nonempty he M with ⟨x, hx⟩
  exact le_trans (csInf_le (zhaiDensitySet_bddBelow M e) hx) (zhaiDensitySet_le_one hx)

/-- For embedding dimension `e = 2`, `F(M, 2) = 1 / 2` identically for every `M`, so
`lim_{M → ∞} F(M, 2) = 1 / 2`. -/
theorem zhaiF_eq_half_of_dim_two (M : ℕ) : zhaiF M 2 = 1 / 2 := by
  have hset : zhaiDensitySet M 2 = {1 / 2} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, hS, he2, _, rfl⟩
      have hc_pos : 0 < conductor S hS := by
        by_contra hc0
        have hc0' : conductor S hS = 0 := by omega
        have he1 := (embeddingDim_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
        omega
      have h2n := two_mul_leftCount_eq_conductor_of_embeddingDim_eq_two S hS he2
      have h2nR : 2 * (leftCount S hS : ℝ) = (conductor S hS : ℝ) := by exact_mod_cast h2n
      have hcR_ne : (conductor S hS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hcR_ne]
      linarith only [h2nR]
    · rintro rfl
      rcases zhaiDensitySet_nonempty (by decide : 2 ≤ 2) M with ⟨y, hy⟩
      rcases hy with ⟨S, hS, he2, hMm, rfl⟩
      have hc_pos : 0 < conductor S hS := by
        by_contra hc0
        have hc0' : conductor S hS = 0 := by omega
        have he1 := (embeddingDim_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
        omega
      have h2n := two_mul_leftCount_eq_conductor_of_embeddingDim_eq_two S hS he2
      have h2nR : 2 * (leftCount S hS : ℝ) = (conductor S hS : ℝ) := by exact_mod_cast h2n
      have hcR_ne : (conductor S hS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq_half : (1 : ℝ) / 2 = (leftCount S hS : ℝ) / (conductor S hS : ℝ) := by
        field_simp [hcR_ne]; linarith only [h2nR]
      exact ⟨S, hS, he2, hMm, heq_half⟩
  unfold zhaiF
  rw [hset, csInf_singleton]

/-- **Main Corollary 2** (Existence and strict lower bound for Zhai's limit `lim_{M → ∞} F(M, e)`,
fixed embedding dimension):
For every `e ≥ 3`, `lim_{M → ∞} F(M, e)` exists in `ℝ` and is at least `1 / e + b_e`. -/
theorem zhai_limit_exists_and_ge {e : ℕ} (he : 3 ≤ e) :
    ∃ L : ℝ,
      Filter.Tendsto (fun M => zhaiF M e) Filter.atTop (nhds L) ∧
      1 / (e : ℝ) + (wilfGap e : ℝ) ≤ L := by
  have he2 : 2 ≤ e := by omega
  let L : ℝ := ⨆ M : ℕ, zhaiF M e
  have htend : Filter.Tendsto (fun M => zhaiF M e) Filter.atTop (nhds L) :=
    tendsto_atTop_ciSup (zhaiF_monotone he2) (zhaiF_bddAbove he2)
  let M_cut : ℕ := max e (Nat.floor (conductorCutoff e) + 1)
  have hlb_Mcut : 1 / (e : ℝ) + (wilfGap e : ℝ) ≤ zhaiF M_cut e := by
    unfold zhaiF
    refine le_csInf (zhaiDensitySet_nonempty he2 M_cut) ?_
    rintro x ⟨S, hS, hemb, hM_lt, rfl⟩
    have hm_gt_e : embeddingDim S hS < multiplicity S hS := by
      have : e ≤ M_cut := le_max_left _ _
      omega
    have hc_pos : 0 < conductor S hS := by
      by_contra hc0
      have hc0' : conductor S hS = 0 := by omega
      have he1 := (embeddingDim_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
      omega
    have hm_le_c : multiplicity S hS ≤ conductor S hS := conductor_ge_multiplicity S hS hc_pos
    have hc_gt_cut : (conductorCutoff (embeddingDim S hS) : ℝ) < (conductor S hS : ℝ) := by
      rw [hemb]
      have hfl_lt : conductorCutoff e < (Nat.floor (conductorCutoff e) : ℚ) + 1 :=
        Nat.lt_floor_add_one (conductorCutoff e)
      have hfl_R : (conductorCutoff e : ℝ) < ((Nat.floor (conductorCutoff e) + 1 : ℕ) : ℝ) := by
        have hq := Rat.cast_lt (K := ℝ).mpr hfl_lt
        push_cast at hq ⊢; exact hq
      have hM_ge : Nat.floor (conductorCutoff e) + 1 ≤ M_cut := le_max_right _ _
      have hc_ge : M_cut < conductor S hS := lt_of_lt_of_le hM_lt hm_le_c
      have hc_R : ((Nat.floor (conductorCutoff e) + 1 : ℕ) : ℝ) < (conductor S hS : ℝ) := by
        exact_mod_cast lt_of_le_of_lt hM_ge hc_ge
      exact lt_trans hfl_R hc_R
    have hstrict := strict_wilf_density_gap_real S hS (by omega) hm_gt_e hc_gt_cut
    rw [hemb] at hstrict
    exact le_of_lt hstrict
  have hMcut_le_L : zhaiF M_cut e ≤ L := le_ciSup (zhaiF_bddAbove he2) M_cut
  exact ⟨L, htend, le_trans hlb_Mcut hMcut_le_L⟩

/-- **Negative resolution of Zhai §5, Question 1**:
For every `e ≥ 3`, the limit `L = lim_{M → ∞} F(M, e)` satisfies `L ≠ 1 / e`
(specifically `1 / e < L`). -/
theorem zhai_limit_ne_inv {e : ℕ} (he : 3 ≤ e) {L : ℝ}
    (hL : Filter.Tendsto (fun M => zhaiF M e) Filter.atTop (nhds L)) :
    L ≠ 1 / (e : ℝ) := by
  rcases zhai_limit_exists_and_ge he with ⟨L', hL', hge⟩
  have heq : L = L' := tendsto_nhds_unique hL hL'
  have hb_pos : (0 : ℝ) < (wilfGap e : ℝ) := Rat.cast_pos.mpr (wilfGap_pos he)
  subst heq
  linarith only [hge, hb_pos]


theorem zhaiDensitySet_eq (M e : ℕ) :
    WilfDensityGap.zhaiDensitySet M e = zhaiDensitySet M e := by
  ext x
  constructor
  · rintro ⟨S, hS, he, hM, rfl⟩
    refine ⟨S, hS, ?_, ?_, ?_⟩
    · rwa [← embeddingDim_eq S hS]
    · rwa [← multiplicity_eq S hS]
    · rw [leftCount_eq S hS, conductor_eq S hS]
  · rintro ⟨S, hS, he, hM, rfl⟩
    refine ⟨S, hS, ?_, ?_, ?_⟩
    · rwa [embeddingDim_eq S hS]
    · rwa [multiplicity_eq S hS]
    · rw [leftCount_eq S hS, conductor_eq S hS]

theorem zhaiF_eq (M e : ℕ) :
    WilfDensityGap.zhaiF M e = zhaiF M e := by
  unfold WilfDensityGap.zhaiF zhaiF
  rw [zhaiDensitySet_eq]

end WilfDensityGap.Internal

namespace WilfDensityGap

/-- Minimal-generator certification: for every numerical semigroup `S`, `{x | IsMinimalGen S x}`
is finite, generates `S`, and is contained in every generating set of `S`. -/
theorem isMinimalGen_spec (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    {x : ℕ | IsMinimalGen S x}.Finite ∧
    AddSubmonoid.closure {x : ℕ | IsMinimalGen S x} = S ∧
    ∀ G : Set ℕ, AddSubmonoid.closure G = S → {x : ℕ | IsMinimalGen S x} ⊆ G := by
  have hset : {x : ℕ | IsMinimalGen S x} = ((Internal.minGens S hS : Finset ℕ) : Set ℕ) := by
    ext x
    simp [Internal.mem_minGens_iff S hS]
  refine ⟨?_, ?_, ?_⟩
  · rw [hset]
    exact (Internal.minGens S hS).finite_toSet
  · rw [hset]
    exact Internal.closure_minGens S hS
  · intro G hG
    rw [hset]
    exact Internal.minGens_subset_of_closure_eq S hS hG

/-- Non-vacuity witness: for all `2 ≤ e ≤ m`, there exists a numerical semigroup `S` with
embedding dimension `e`, multiplicity `m`, and conductor `c(S) ≥ m`. -/
theorem exists_numericalSemigroup_with_embeddingDim_and_multiplicity {e m : ℕ}
    (he : 2 ≤ e) (hme : e ≤ m) :
    ∃ S : AddSubmonoid ℕ,
      IsNumericalSemigroup S ∧
      embeddingDim S = e ∧
      multiplicity S = m ∧
      m ≤ conductor S := by
  let S := Internal.intervalSemigroup m e
  let hS : IsNumericalSemigroup S := Internal.intervalSemigroup_isNumerical m e he hme
  rcases Internal.intervalSemigroup_multiplicity_and_embeddingDim m e he hme with ⟨hmult, hemb⟩
  change Internal.multiplicity S hS = m at hmult
  change Internal.embeddingDim S hS = e at hemb
  have hc_pos : 0 < Internal.conductor S hS := by
    by_contra hc0
    have hc0' : Internal.conductor S hS = 0 := by omega
    have he1 := (Internal.embeddingDim_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
    omega
  have hm_le_c : m ≤ Internal.conductor S hS := by
    rw [← hmult]
    exact Internal.conductor_ge_multiplicity S hS hc_pos
  refine ⟨S, hS, ?_, ?_, ?_⟩
  · rw [Internal.embeddingDim_eq S hS]; exact hemb
  · rw [Internal.multiplicity_eq S hS]; exact hmult
  · rw [Internal.conductor_eq S hS]; exact hm_le_c

/-- Strict positivity of the explicit rational density gap `b_e = wilfGap e` for every `e ≥ 3`. -/
theorem wilfGap_pos {e : ℕ} (he : 3 ≤ e) : 0 < wilfGap e :=
  Internal.wilfGap_pos he

/-- Maximal-embedding-dimension boundary case: if `m(S) = e(S)`, then Wilf's inequality
`c(S) ≤ e(S) * n(S)` holds directly. -/
theorem wilf_of_multiplicity_eq_embeddingDim (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (hme : multiplicity S = embeddingDim S) :
    conductor S ≤ embeddingDim S * leftCount S := by
  rw [Internal.multiplicity_eq S hS, Internal.embeddingDim_eq S hS] at hme
  rw [Internal.conductor_eq S hS, Internal.embeddingDim_eq S hS, Internal.leftCount_eq S hS]
  exact Internal.wilf_of_multiplicity_eq_embeddingDim S hS hme

/-- Classical Sylvester symmetry in embedding dimension `e(S) = 2`: `2 * n(S) = c(S)`. -/
theorem two_mul_leftCount_eq_conductor_of_embeddingDim_eq_two (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (he : embeddingDim S = 2) :
    2 * leftCount S = conductor S := by
  rw [Internal.embeddingDim_eq S hS] at he
  rw [Internal.leftCount_eq S hS, Internal.conductor_eq S hS]
  exact Internal.two_mul_leftCount_eq_conductor_of_embeddingDim_eq_two S hS he

/-- Explicit finite quadratic conductor threshold: for every numerical semigroup `S` with
`e(S) ≥ 3` and `c(S) + m(S) - 1 ≥ m(S) * (e(S) - 2) * (m(S) - 1)`, Wilf's inequality
`c(S) ≤ e(S) * n(S)` holds. -/
theorem wilf_of_conductor_ge_quadratic_threshold (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (he3 : 3 ≤ embeddingDim S)
    (hcond : multiplicity S * (embeddingDim S - 2) * (multiplicity S - 1) ≤
      conductor S + multiplicity S - 1) :
    conductor S ≤ embeddingDim S * leftCount S := by
  rw [Internal.embeddingDim_eq S hS] at he3
  rw [Internal.multiplicity_eq S hS, Internal.embeddingDim_eq S hS,
      Internal.conductor_eq S hS] at hcond
  rw [Internal.conductor_eq S hS, Internal.embeddingDim_eq S hS, Internal.leftCount_eq S hS]
  exact Internal.wilf_of_conductor_ge_quadratic_threshold S hS he3 hcond

/-- **Strict Asymptotic Wilf Density Gap (in `ℚ`)**: for every `e ≥ 3`, every numerical semigroup
`S` with `e(S) = e`, `m(S) > e`, and `c(S) > conductorCutoff e` satisfies
`1 / e + wilfGap e < n(S) / c(S)`. -/
theorem strict_wilf_density_gap (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (he : 3 ≤ embeddingDim S)
    (hm_gt : embeddingDim S < multiplicity S)
    (hc_gt : conductorCutoff (embeddingDim S) < (conductor S : ℚ)) :
    1 / (embeddingDim S : ℚ) + wilfGap (embeddingDim S) <
      (leftCount S : ℚ) / (conductor S : ℚ) := by
  rw [Internal.embeddingDim_eq S hS] at he
  rw [Internal.embeddingDim_eq S hS, Internal.multiplicity_eq S hS] at hm_gt
  rw [Internal.embeddingDim_eq S hS, Internal.conductor_eq S hS] at hc_gt
  rw [Internal.embeddingDim_eq S hS, Internal.leftCount_eq S hS, Internal.conductor_eq S hS]
  exact Internal.strict_wilf_density_gap S hS he hm_gt hc_gt

/-- Real-valued formulation of the strict asymptotic Wilf density gap. -/
theorem strict_wilf_density_gap_real (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (he : 3 ≤ embeddingDim S)
    (hm_gt : embeddingDim S < multiplicity S)
    (hc_gt : (conductorCutoff (embeddingDim S) : ℝ) < (conductor S : ℝ)) :
    1 / (embeddingDim S : ℝ) + (wilfGap (embeddingDim S) : ℝ) <
      (leftCount S : ℝ) / (conductor S : ℝ) := by
  rw [Internal.embeddingDim_eq S hS] at he
  rw [Internal.embeddingDim_eq S hS, Internal.multiplicity_eq S hS] at hm_gt
  rw [Internal.embeddingDim_eq S hS, Internal.conductor_eq S hS] at hc_gt
  rw [Internal.embeddingDim_eq S hS, Internal.leftCount_eq S hS, Internal.conductor_eq S hS]
  exact Internal.strict_wilf_density_gap_real S hS he hm_gt hc_gt

/-- **Finiteness of Wilf counterexamples at every fixed embedding dimension**: for every `e : ℕ`,
the set of numerical semigroups of embedding dimension `e` violating `c(S) ≤ e * n(S)` is
finite. -/
theorem finite_wilf_counterexamples_fixed_embedding_dim (e : ℕ) :
    ({S : AddSubmonoid ℕ | IsNumericalSemigroup S ∧
      embeddingDim S = e ∧ e * leftCount S < conductor S}).Finite := by
  have hset :
      {S : AddSubmonoid ℕ | IsNumericalSemigroup S ∧
        embeddingDim S = e ∧ e * leftCount S < conductor S} =
      {S : AddSubmonoid ℕ | ∃ hS : IsNumericalSemigroup S,
        Internal.embeddingDim S hS = e ∧ e * Internal.leftCount S hS < Internal.conductor S hS} := by
    ext S
    constructor
    · rintro ⟨hS, he, hlt⟩
      refine ⟨hS, ?_, ?_⟩
      · rwa [← Internal.embeddingDim_eq S hS]
      · rwa [← Internal.leftCount_eq S hS, ← Internal.conductor_eq S hS]
    · rintro ⟨hS, he, hlt⟩
      refine ⟨hS, ?_, ?_⟩
      · rwa [Internal.embeddingDim_eq S hS]
      · rwa [Internal.leftCount_eq S hS, Internal.conductor_eq S hS]
  rw [hset]
  exact Internal.finite_wilf_counterexamples_fixed_embedding_dim e

/-- For embedding dimension `e = 2`, Zhai's function satisfies `F(M, 2) = 1 / 2` identically for
every `M`, hence `lim_{M → ∞} F(M, 2) = 1 / 2`. -/
theorem zhaiF_eq_half_of_dim_two (M : ℕ) : zhaiF M 2 = 1 / 2 := by
  rw [Internal.zhaiF_eq]
  exact Internal.zhaiF_eq_half_of_dim_two M

/-- Existence and strict lower bound for Zhai's limiting density: for every `e ≥ 3`,
`lim_{M → ∞} F(M, e)` exists in `ℝ` and is at least `1 / e + wilfGap e`. -/
theorem zhai_limit_exists_and_ge {e : ℕ} (he : 3 ≤ e) :
    ∃ L : ℝ,
      Filter.Tendsto (fun M => zhaiF M e) Filter.atTop (nhds L) ∧
      1 / (e : ℝ) + (wilfGap e : ℝ) ≤ L := by
  have hfun : (fun M => zhaiF M e) = (fun M => Internal.zhaiF M e) := by
    funext M
    exact Internal.zhaiF_eq M e
  rw [hfun]
  exact Internal.zhai_limit_exists_and_ge he

/-- **Negative resolution of Zhai (2011, arXiv:1111.2779, §5, Question 1)**: for every `e ≥ 3`,
the limit `L = lim_{M → ∞} F(M, e)` satisfies `L ≠ 1 / e` (specifically `1 / e < L`). -/
theorem zhai_limit_ne_inv {e : ℕ} (he : 3 ≤ e) {L : ℝ}
    (hL : Filter.Tendsto (fun M => zhaiF M e) Filter.atTop (nhds L)) :
    L ≠ 1 / (e : ℝ) := by
  have hfun : (fun M => zhaiF M e) = (fun M => Internal.zhaiF M e) := by
    funext M
    exact Internal.zhaiF_eq M e
  rw [hfun] at hL
  exact Internal.zhai_limit_ne_inv he hL

end WilfDensityGap
