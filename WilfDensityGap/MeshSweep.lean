module

public import WilfDensityGap.FiniteDefect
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
# Section 4: Explicit Rational Constants and the Uniform Relative Deficit Theorem (`η ≥ δ_d`)
-/

/-- `t_d = 1 - 1 / (16 d)`. -/
def wilfT (d : ℕ) : ℚ :=
  1 - 1 / (16 * (d : ℚ))

theorem wilfGamma_pos {d : ℕ} (hd : 1 ≤ d) : 0 < wilfGamma d := by
  unfold wilfGamma
  have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem wilfV_pos (d : ℕ) : 0 < wilfV d := by
  unfold wilfV; positivity

theorem wilfR_pos {d : ℕ} (hd : 1 ≤ d) : 0 < wilfR d := by
  unfold wilfR
  have := wilfGamma_pos hd
  have := wilfV_pos d
  positivity

theorem wilfM0_pos {d : ℕ} (hd : 1 ≤ d) : 0 < wilfM0 d := by
  unfold wilfM0
  have := wilfR_pos hd
  positivity

theorem wilfDelta_pos {d : ℕ} (hd : 1 ≤ d) : 0 < wilfDelta d := by
  unfold wilfDelta
  have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  have h1 := wilfGamma_pos hd
  have h2 := wilfV_pos d
  have h3 := wilfR_pos hd
  have h4 := wilfM0_pos hd
  refine lt_min (by positivity) (lt_min h2 (lt_min (by positivity) (by positivity)))

theorem wilfGap_pos {e : ℕ} (he : 3 ≤ e) : 0 < wilfGap e := by
  unfold wilfGap
  have hd : 1 ≤ e - 1 := by omega
  have h1 := wilfDelta_pos hd
  have heQ : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem wilfDelta_le_inv_two_M0 (d : ℕ) : wilfDelta d ≤ 1 / (2 * wilfM0 d) :=
  min_le_left _ _

theorem wilfDelta_le_V (d : ℕ) : wilfDelta d ≤ wilfV d :=
  le_trans (min_le_right _ _) (min_le_left _ _)

theorem wilfDelta_le_two_V_R (d : ℕ) : wilfDelta d ≤ 2 * wilfV d * wilfR d :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))

theorem wilfDelta_le_markov (d : ℕ) :
    wilfDelta d ≤ wilfGamma d / (d : ℚ) * (wilfGamma d ^ 2 / 2) ^ d :=
  le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

/-- Normalized fiber capacity `C_i(x) = 1 - ∑_{j ≠ i} λ_j x_j`. -/
def normCap {d : ℕ} (lam : Fin d → ℝ) (i : Fin d) (x : Fin d → ℕ) : ℝ :=
  1 - weightR lam (Function.update x i 0)

/-- Normalized fiber-endpoint slack `S_i(x) = 1 - w_λ(update x i L_i(x)) = C_i(x) - λ_i L_i(x)`. -/
def normSlack {d : ℕ} (B : Finset (Fin d → ℕ)) (lam : Fin d → ℝ)
    (i : Fin d) (x : Fin d → ℕ) : ℝ :=
  1 - weightR lam (Function.update x i (fiberLen B i x))

theorem normSlack_eq_cap_sub {d : ℕ} (B : Finset (Fin d → ℕ)) (lam : Fin d → ℝ)
    (i : Fin d) (x : Fin d → ℕ) :
    normSlack B lam i x = normCap lam i x - lam i * (fiberLen B i x : ℝ) := by
  unfold normSlack normCap
  rw [weightR_update lam x i (fiberLen B i x), weightR_update lam x i 0]
  simp only [Nat.cast_zero, mul_zero]
  ring

theorem normSlack_nonneg {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {lam : Fin d → ℝ} (hB_ub : ∀ x ∈ B, weightR lam x ≤ 1)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) :
    0 ≤ normSlack B lam i x := by
  unfold normSlack
  have hmem := update_fiberLen_mem hB i hx
  linarith [hB_ub _ hmem]

theorem normCap_le_one {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ j : Fin d, 0 < lam j)
    (i : Fin d) (x : Fin d → ℕ) :
    normCap lam i x ≤ 1 := by
  unfold normCap
  have hnn : 0 ≤ weightR lam (Function.update x i 0) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (le_of_lt (hlam j)) (Nat.cast_nonneg _))
  linarith

/-- **Sub-lemma 4.1** (Uniform upper bound on mesh sizes):
If `d ≥ 2`, `|B| = m > M_0(d)`, and `η = H_1 / m < δ_d`, then every normalized weight
satisfies `λ_i < γ_d`. -/
theorem all_mesh_lt_gamma {d m : ℕ} (hd : 2 ≤ d)
    {B : Finset (Fin d → ℕ)} (hB : IsDownset B) (hcard : B.card = m)
    {lam : Fin d → ℝ} (hlam : ∀ i : Fin d, 0 < lam i)
    (hB_ub : ∀ x ∈ B, weightR lam x ≤ 1)
    (hm_gt : (wilfM0 d : ℝ) < (m : ℝ))
    (heta_lt : unnormDefectR B lam 1 / (m : ℝ) < (wilfDelta d : ℝ)) :
    ∀ i : Fin d, lam i < (wilfGamma d : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hM0_pos : (0 : ℝ) < (wilfM0 d : ℝ) := by exact_mod_cast wilfM0_pos hd1
  have hmR_pos : (0 : ℝ) < (m : ℝ) := lt_trans hM0_pos hm_gt
  have hm_pos : 0 < m := Nat.cast_pos.mp hmR_pos
  set γ : ℝ := (wilfGamma d : ℝ)
  set v : ℝ := (wilfV d : ℝ)
  set r : ℝ := (wilfR d : ℝ)
  have hγ_pos : 0 < γ := Rat.cast_pos.mpr (wilfGamma_pos hd1)
  have hv_pos : 0 < v := Rat.cast_pos.mpr (wilfV_pos d)
  have hr_pos : 0 < r := Rat.cast_pos.mpr (wilfR_pos hd1)
  have hv_eq : v = 1 / (4 * ((d : ℝ) + 1)) := by
    dsimp only [v, wilfV]; push_cast; rfl
  have hγ_eq : γ = 1 / (128 * (d : ℝ) * ((d : ℝ) + 1)) := by
    dsimp only [γ, wilfGamma]; push_cast; rfl
  have hr_eq : r = v * γ / 32 := by
    dsimp only [r, v, γ, wilfR]; push_cast; rfl
  -- Step 4.1a: Existence of some j with lam j ≤ r
  have hex_small : ∃ j : Fin d, lam j ≤ r := by
    by_contra hall_gt
    push Not at hall_gt
    let K : Fin d → ℕ := fun l => Nat.floor (1 / lam l)
    have hB_box : B ⊆ Fintype.piFinset (fun l => Finset.range (K l + 1)) := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro l
      rw [Finset.mem_range]
      have hsingle : lam l * (x l : ℝ) ≤ weightR lam x :=
        Finset.single_le_sum (f := fun t => lam t * (x t : ℝ))
          (fun t _ => mul_nonneg (le_of_lt (hlam t)) (Nat.cast_nonneg _))
          (Finset.mem_univ l)
      have hle1 : lam l * (x l : ℝ) ≤ 1 := le_trans hsingle (hB_ub x hx)
      have hdiv : (x l : ℝ) ≤ 1 / lam l := (le_div_iff₀ (hlam l)).mpr (by linarith only [hle1])
      have hfl : x l ≤ K l := Nat.le_floor hdiv
      omega
    have hcard_box : (m : ℝ) ≤ ∏ l : Fin d, ((K l : ℝ) + 1) := by
      have hnat : m ≤ ∏ l : Fin d, (K l + 1) := by
        rw [← hcard]
        calc B.card
            ≤ (Fintype.piFinset (fun l => Finset.range (K l + 1))).card :=
                Finset.card_le_card hB_box
          _ = ∏ l : Fin d, (Finset.range (K l + 1)).card := Fintype.card_piFinset _
          _ = ∏ l : Fin d, (K l + 1) := by simp
      exact_mod_cast hnat
    have hprod_bound : ∀ S : Finset (Fin d),
        ∏ l ∈ S, ((K l : ℝ) + 1) ≤ (1 + 1 / r) ^ S.card := by
      intro S
      refine Finset.induction_on S (by simp) (fun {l0 s} hl0 ih => ?_)
      rw [Finset.prod_insert hl0, Finset.card_insert_of_notMem hl0, pow_succ']
      have h1 : (K l0 : ℝ) ≤ 1 / lam l0 :=
        Nat.floor_le (div_nonneg zero_le_one (le_of_lt (hlam l0)))
      have h2 : 1 / lam l0 ≤ 1 / r :=
        one_div_le_one_div_of_le hr_pos (le_of_lt (hall_gt l0))
      have hterm : (K l0 : ℝ) + 1 ≤ 1 + 1 / r := by linarith only [h1, h2]
      exact mul_le_mul hterm ih (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
    have hprod_le : ∏ l : Fin d, ((K l : ℝ) + 1) ≤ (wilfM0 d : ℝ) := by
      have hM0_eq : (wilfM0 d : ℝ) = (1 + 1 / r) ^ d := by
        dsimp only [wilfM0, r]; push_cast; rfl
      rw [hM0_eq]
      simpa using hprod_bound Finset.univ
    linarith only [hm_gt, hcard_box, hprod_le]
  rcases hex_small with ⟨j, hj_le_r⟩
  -- Step 4.1b: Contradiction if any coordinate i has lam i ≥ γ
  intro i
  by_contra hi_ge_γ
  push Not at hi_ge_γ
  set a := lam j
  set b := lam i
  have ha_pos : 0 < a := hlam j
  have hb_pos : 0 < b := hlam i
  have hr_lt_γ : r < γ := by
    have hv_lt1 : v < 1 := by rw [hv_eq]; rw [div_lt_one (by positivity)]; linarith
    rw [hr_eq]; nlinarith only [hv_lt1, hγ_pos, hv_pos]
  have hij : i ≠ j := by
    intro heq; subst heq
    change γ ≤ a at hi_ge_γ
    linarith only [hj_le_r, hi_ge_γ, hr_lt_γ]
  -- Lower bound on ∑_{x ∈ B} a * L_j(x) ≥ 6 * v * m
  have hH_lt_mdelta : unnormDefectR B lam 1 < (m : ℝ) * (wilfDelta d : ℝ) := by
    have := (div_lt_iff₀ hmR_pos).mp heta_lt
    linarith only [this]
  have hdelta_le_v : (wilfDelta d : ℝ) ≤ v := Rat.cast_le.mpr (wilfDelta_le_V d)
  have hdelta_le_2vr : (wilfDelta d : ℝ) ≤ 2 * v * r := by
    have hq := Rat.cast_le (K := ℝ).mpr (wilfDelta_le_two_V_R d)
    push_cast at hq
    exact hq
  have hSj_le_H : ∑ x ∈ B, normSlack B lam j x ≤ unnormDefectR B lam 1 := by
    unfold unnormDefectR normSlack
    exact Finset.single_le_sum
      (f := fun l => ∑ x ∈ B, (1 - weightR lam (Function.update x l (fiberLen B l x))))
      (fun l _ => Finset.sum_nonneg (fun x hx => normSlack_nonneg hB hB_ub l hx))
      (Finset.mem_univ j)
  have hH_nonneg : 0 ≤ unnormDefectR B lam 1 :=
    le_trans (Finset.sum_nonneg (fun x hx => normSlack_nonneg hB hB_ub j hx)) hSj_le_H
  have hsum_aL : 6 * v * (m : ℝ) ≤ ∑ x ∈ B, a * (fiberLen B j x : ℝ) := by
    have hSj_eq := sum_fiber_slack_eq hB lam 1 j
    have hH_eq := unnormDefectR_eq hB lam 1
    rw [hcard, mul_one] at hSj_eq hH_eq
    change ∑ x ∈ B, normSlack B lam j x =
      (m : ℝ) - (∑ x ∈ B, weightR lam x) - a * (∑ x ∈ B, (x j : ℝ)) at hSj_eq
    have hSj_lt_mv : ∑ x ∈ B, normSlack B lam j x < (m : ℝ) * v := by
      calc ∑ x ∈ B, normSlack B lam j x
          ≤ unnormDefectR B lam 1 := hSj_le_H
        _ < (m : ℝ) * (wilfDelta d : ℝ) := hH_lt_mdelta
        _ ≤ (m : ℝ) * v := mul_le_mul_of_nonneg_left hdelta_le_v (le_of_lt hmR_pos)
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have h4v : 4 * ((d : ℝ) + 1) * v = 1 := by
      rw [hv_eq]; field_simp
    have hax_lb : 3 * v * (m : ℝ) ≤ a * ∑ x ∈ B, (x j : ℝ) := by
      have hmul : ((d : ℝ) + 1) * (3 * v * (m : ℝ)) ≤
          ((d : ℝ) + 1) * (a * ∑ x ∈ B, (x j : ℝ)) := by
        nlinarith [hSj_eq, hH_eq, hH_nonneg, hSj_lt_mv, h4v]
      nlinarith
    have hfib : (∑ x ∈ B, (fiberLen B j x : ℝ)) = 2 * ∑ x ∈ B, (x j : ℝ) := by
      exact_mod_cast (two_mul_sum_coord_eq_sum_fiberLen hB j).symm
    rw [← Finset.mul_sum, hfib]
    nlinarith
  -- Wide subset B_wide = {x ∈ B : 2 v ≤ a * L_j(x)} has |B_wide| ≥ 4 v m
  let Bwide := B.filter (fun x => 2 * v ≤ a * (fiberLen B j x : ℝ))
  have haL_le1 : ∀ x ∈ B, a * (fiberLen B j x : ℝ) ≤ 1 := by
    intro x hx
    have hmem := update_fiberLen_mem hB j hx
    have hsingle : a * (fiberLen B j x : ℝ) ≤
        weightR lam (Function.update x j (fiberLen B j x)) := by
      have := Finset.single_le_sum
        (f := fun l => lam l * ((Function.update x j (fiberLen B j x) l : ℕ) : ℝ))
        (fun l _ => mul_nonneg (le_of_lt (hlam l)) (Nat.cast_nonneg _))
        (Finset.mem_univ j)
      simpa [weightR, a] using this
    exact le_trans hsingle (hB_ub _ hmem)
  have hBwide_card : 4 * v * (m : ℝ) ≤ (Bwide.card : ℝ) := by
    let Brest := B.filter (fun x => ¬ (2 * v ≤ a * (fiberLen B j x : ℝ)))
    have hsplit : ∑ x ∈ B, a * (fiberLen B j x : ℝ) =
        (∑ x ∈ Bwide, a * (fiberLen B j x : ℝ)) +
          ∑ x ∈ Brest, a * (fiberLen B j x : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not B (fun x => 2 * v ≤ a * (fiberLen B j x : ℝ))
        (fun x => a * (fiberLen B j x : ℝ))).symm
    have h1 : ∑ x ∈ Bwide, a * (fiberLen B j x : ℝ) ≤ (Bwide.card : ℝ) := by
      calc ∑ x ∈ Bwide, a * (fiberLen B j x : ℝ)
          ≤ ∑ _x ∈ Bwide, (1 : ℝ) :=
              Finset.sum_le_sum (fun x hx => haL_le1 x (Finset.mem_of_mem_filter x hx))
        _ = (Bwide.card : ℝ) := by simp
    have h2 : ∑ x ∈ Brest, a * (fiberLen B j x : ℝ) ≤ (m : ℝ) * (2 * v) := by
      have hcard_rest : (Brest.card : ℝ) ≤ (m : ℝ) := by
        rw [← hcard]; exact_mod_cast Finset.card_filter_le B _
      calc ∑ x ∈ Brest, a * (fiberLen B j x : ℝ)
          ≤ ∑ _x ∈ Brest, (2 * v) := by
              refine Finset.sum_le_sum (fun x hx => ?_)
              have := (Finset.mem_filter.mp hx).2
              linarith
        _ = (Brest.card : ℝ) * (2 * v) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (2 * v) := by nlinarith
    linarith
  -- Partition Bwide into j-fibers over Bases = Bwide.image (fun x => update x j 0)
  let Bases := Bwide.image (fun x => Function.update x j 0)
  let Fib : (Fin d → ℕ) → Finset (Fin d → ℕ) :=
    fun x0 => (Finset.range (fiberLen B j x0 + 1)).image (Function.update x0 j)
  have hBases_B : ∀ x0 ∈ Bases, x0 ∈ B ∧ x0 j = 0 ∧ 2 * v ≤ a * (fiberLen B j x0 : ℝ) := by
    intro x0 hx0
    rcases Finset.mem_image.mp hx0 with ⟨x, hx, rfl⟩
    have hxB : x ∈ B := (Finset.mem_filter.mp hx).1
    have hwide : 2 * v ≤ a * (fiberLen B j x : ℝ) := (Finset.mem_filter.mp hx).2
    refine ⟨?_, Function.update_self j 0 x, by rwa [fiberLen_update]⟩
    exact (update_mem_iff_le_fiberLen hB j hxB 0).mpr (Nat.zero_le _)
  have hBwide_eq : Bwide = Bases.biUnion Fib := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hwide⟩
      let x0 := Function.update x j 0
      have hx0_Bases : x0 ∈ Bases := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨x0, hx0_Bases, ?_⟩
      refine Finset.mem_image.mpr ⟨x j, ?_, ?_⟩
      · rw [Finset.mem_range]
        have hle := coord_le_fiberLen hB j hxB
        dsimp only [x0]; rw [fiberLen_update]; omega
      · dsimp only [x0]; rw [Function.update_idem, Function.update_eq_self]
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨x0, hx0, hxf⟩
      rcases hBases_B x0 hx0 with ⟨hx0B, _, hwide0⟩
      rcases Finset.mem_image.mp hxf with ⟨k, hk, rfl⟩
      have hkle : k ≤ fiberLen B j x0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.mem_filter.mpr ⟨(update_mem_iff_le_fiberLen hB j hx0B k).mpr hkle, ?_⟩
      rwa [fiberLen_update]
  have hFib_disj : Set.PairwiseDisjoint (Bases : Set (Fin d → ℕ)) Fib := by
    intro x1 _ x2 _ hne
    change Disjoint (Fib x1) (Fib x2)
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨k1, _, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨k2, _, heq⟩
    have hx10 : x1 j = 0 := (hBases_B x1 ‹_›).2.1
    have hx20 : x2 j = 0 := (hBases_B x2 ‹_›).2.1
    have hrecover : Function.update (Function.update x1 j k1) j 0 =
        Function.update (Function.update x2 j k2) j 0 := by rw [← heq]
    simp only [Function.update_idem] at hrecover
    have h1 : Function.update x1 j 0 = x1 := by rw [← hx10, Function.update_eq_self]
    have h2 : Function.update x2 j 0 = x2 := by rw [← hx20, Function.update_eq_self]
    rw [h1, h2] at hrecover
    exact hne hrecover
  have hFib_card : ∀ x0 : Fin d → ℕ, (Fib x0).card = fiberLen B j x0 + 1 := by
    intro x0
    have hinj : Set.InjOn (Function.update x0 j) (Finset.range (fiberLen B j x0 + 1)) := by
      intro k1 _ k2 _ heq
      have := congrFun heq j
      simpa using this
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  -- Per-fiber bound: (Fib x0).card * r ≤ 2 * ∑_{y ∈ Fib x0} S_i(y)
  let Qmax : ℕ := 128 * d * (d + 1)
  have hQmax_γ : (Qmax : ℝ) * γ = 1 := by
    dsimp only [Qmax]; rw [hγ_eq]; push_cast
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hFib_slack : ∀ x0 ∈ Bases,
      ((Fib x0).card : ℝ) * r ≤ 2 * ∑ y ∈ Fib x0, normSlack B lam i y := by
    intro x0 hx0
    rcases hBases_B x0 hx0 with ⟨hx0B, hx0j, hwide0⟩
    let L := fiberLen B j x0
    have hinj : Set.InjOn (Function.update x0 j) (Finset.range (L + 1)) := by
      intro k1 _ k2 _ heq
      have := congrFun heq j; simpa using this
    let xk : ℕ → (Fin d → ℕ) := Function.update x0 j
    have hxk_B : ∀ k ∈ Finset.range (L + 1), xk k ∈ B := by
      intro k hk
      exact (update_mem_iff_le_fiberLen hB j hx0B k).mpr
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    let C0 : ℝ := normCap lam i x0
    have hCap_xk : ∀ k : ℕ, normCap lam i (xk k) = C0 - a * (k : ℝ) := by
      intro k
      dsimp only [C0, normCap, xk]
      have hcomm : Function.update (Function.update x0 j k) i 0 =
          Function.update (Function.update x0 i 0) j k :=
        Function.update_comm hij.symm k 0 x0
      rw [hcomm, weightR_update]
      have hx0i_j : Function.update x0 i 0 j = 0 := by
        rw [Function.update_of_ne hij.symm, hx0j]
      rw [hx0i_j]
      simp only [Nat.cast_zero, mul_zero]
      dsimp only [a]; ring
    have hLi_le_Qmax : ∀ k ∈ Finset.range (L + 1), fiberLen B i (xk k) ≤ Qmax := by
      intro k hk
      have hmem := update_fiberLen_mem hB i (hxk_B k hk)
      have hsingle : b * (fiberLen B i (xk k) : ℝ) ≤
          weightR lam (Function.update (xk k) i (fiberLen B i (xk k))) := by
        have := Finset.single_le_sum
          (f := fun l => lam l * ((Function.update (xk k) i (fiberLen B i (xk k)) l : ℕ) : ℝ))
          (fun l _ => mul_nonneg (le_of_lt (hlam l)) (Nat.cast_nonneg _))
          (Finset.mem_univ i)
        simpa [weightR, b] using this
      have hbL : b * (fiberLen B i (xk k) : ℝ) ≤ 1 := le_trans hsingle (hB_ub _ hmem)
      have hγL : γ * (fiberLen B i (xk k) : ℝ) ≤ (Qmax : ℝ) * γ := by
        rw [hQmax_γ]
        calc γ * (fiberLen B i (xk k) : ℝ)
            ≤ b * (fiberLen B i (xk k) : ℝ) :=
              mul_le_mul_of_nonneg_right hi_ge_γ (Nat.cast_nonneg _)
          _ ≤ 1 := hbL
      have hleR : (fiberLen B i (xk k) : ℝ) ≤ (Qmax : ℝ) := by
        nlinarith only [hγL, hγ_pos]
      exact_mod_cast hleR
    let Bad := (Finset.range (L + 1)).filter (fun k => normSlack B lam i (xk k) < r)
    let BadQ : ℕ → Finset ℕ := fun q => Bad.filter (fun k => fiberLen B i (xk k) = q)
    have hBad_sub : Bad ⊆ (Finset.range (Qmax + 1)).biUnion BadQ := by
      intro k hk
      have hk_range : k ∈ Finset.range (L + 1) := (Finset.mem_filter.mp hk).1
      have hqle : fiberLen B i (xk k) < Qmax + 1 :=
        Nat.lt_succ_of_le (hLi_le_Qmax k hk_range)
      exact Finset.mem_biUnion.mpr ⟨fiberLen B i (xk k), Finset.mem_range.mpr hqle,
        Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
    have hBadQ_card : ∀ q : ℕ, (BadQ q).card ≤ Nat.floor (r / a) + 1 := by
      intro q
      by_cases hne : (BadQ q).Nonempty
      · let kmin := (BadQ q).min' hne
        have hkmin_mem : kmin ∈ BadQ q := Finset.min'_mem (BadQ q) hne
        have hkmin_Bad : kmin ∈ Bad := (Finset.mem_filter.mp hkmin_mem).1
        have hkmin_q : fiberLen B i (xk kmin) = q := (Finset.mem_filter.mp hkmin_mem).2
        have hkmin_slk_lt : normSlack B lam i (xk kmin) < r := (Finset.mem_filter.mp hkmin_Bad).2
        rw [normSlack_eq_cap_sub, hCap_xk, hkmin_q] at hkmin_slk_lt
        have hsub_img : BadQ q ⊆ (Finset.range (Nat.floor (r / a) + 1)).image (fun t => kmin + t) := by
          intro k hk
          have hmin_le : kmin ≤ k := Finset.min'_le (BadQ q) k hk
          have hk_Bad : k ∈ Bad := (Finset.mem_filter.mp hk).1
          have hk_range : k ∈ Finset.range (L + 1) := (Finset.mem_filter.mp hk_Bad).1
          have hk_q : fiberLen B i (xk k) = q := (Finset.mem_filter.mp hk).2
          have hk_slk_nn : 0 ≤ normSlack B lam i (xk k) :=
            normSlack_nonneg hB hB_ub i (hxk_B k hk_range)
          rw [normSlack_eq_cap_sub, hCap_xk, hk_q] at hk_slk_nn
          have hdiff_a : a * ((k - kmin : ℕ) : ℝ) < r := by
            rw [Nat.cast_sub hmin_le]
            linarith only [hkmin_slk_lt, hk_slk_nn]
          have hdiff_div : ((k - kmin : ℕ) : ℝ) ≤ r / a :=
            le_of_lt ((lt_div_iff₀ ha_pos).mpr (by linarith only [hdiff_a]))
          have hfl : k - kmin ≤ Nat.floor (r / a) := Nat.le_floor hdiff_div
          exact Finset.mem_image.mpr ⟨k - kmin, Finset.mem_range.mpr (by omega), by omega⟩
        calc (BadQ q).card
            ≤ ((Finset.range (Nat.floor (r / a) + 1)).image (fun t => kmin + t)).card :=
                Finset.card_le_card hsub_img
          _ ≤ (Finset.range (Nat.floor (r / a) + 1)).card := Finset.card_image_le
          _ = Nat.floor (r / a) + 1 := Finset.card_range _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have hBad_card_R : 2 * (Bad.card : ℝ) ≤ (L : ℝ) + 1 := by
      have hnat : Bad.card ≤ (Qmax + 1) * (Nat.floor (r / a) + 1) := by
        calc Bad.card
            ≤ ((Finset.range (Qmax + 1)).biUnion BadQ).card := Finset.card_le_card hBad_sub
          _ ≤ ∑ q ∈ Finset.range (Qmax + 1), (BadQ q).card := Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ Finset.range (Qmax + 1), (Nat.floor (r / a) + 1) :=
                Finset.sum_le_sum (fun q _ => hBadQ_card q)
          _ = (Qmax + 1) * (Nat.floor (r / a) + 1) := by
                rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hcast : (Bad.card : ℝ) ≤ ((Qmax : ℝ) + 1) * ((Nat.floor (r / a) : ℝ) + 1) := by
        exact_mod_cast hnat
      have hQ1 : (Qmax : ℝ) + 1 ≤ 2 / γ := by
        have hQpos : 1 ≤ Qmax := by dsimp only [Qmax]; nlinarith only [hd]
        have hQposR : (1 : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast hQpos
        have hQeq : (Qmax : ℝ) = 1 / γ := (eq_div_iff (ne_of_gt hγ_pos)).mpr hQmax_γ
        have h2γ : 2 / γ = 1 / γ + 1 / γ := by ring
        linarith only [hQposR, hQeq, h2γ]
      have hfl_ra : (Nat.floor (r / a) : ℝ) + 1 ≤ 2 * r / a := by
        have h1 : (Nat.floor (r / a) : ℝ) ≤ r / a :=
          Nat.floor_le (div_nonneg (le_of_lt hr_pos) (le_of_lt ha_pos))
        have h2 : 1 ≤ r / a := (one_le_div ha_pos).mpr hj_le_r
        have h2ra : 2 * r / a = r / a + r / a := by ring
        linarith only [h1, h2, h2ra]
      have hprod : ((Qmax : ℝ) + 1) * ((Nat.floor (r / a) : ℝ) + 1) ≤ (2 / γ) * (2 * r / a) :=
        mul_le_mul hQ1 hfl_ra (by positivity) (by positivity)
      have hsimp : (2 / γ) * (2 * r / a) = v / (8 * a) := by
        rw [hr_eq]
        field_simp [ne_of_gt hγ_pos, ne_of_gt ha_pos]
        ring
      have hva_le : 2 * (v / (8 * a)) ≤ (L : ℝ) + 1 := by
        have h1 : 2 * v / a ≤ (L : ℝ) := (div_le_iff₀ ha_pos).mpr (by linarith only [hwide0])
        have h2 : 2 * (v / (8 * a)) = (2 * v / a) / 8 := by ring
        have h3 : 0 ≤ 2 * v / a := by positivity
        linarith only [h1, h2, h3]
      linarith only [hcast, hprod, hsimp, hva_le]
    let Good := (Finset.range (L + 1)).filter (fun k => ¬ (normSlack B lam i (xk k) < r))
    have hGood_Bad : Bad.card + Good.card = L + 1 := by
      have := Finset.card_filter_add_card_filter_not
        (s := Finset.range (L + 1)) (p := fun k => normSlack B lam i (xk k) < r)
      rwa [Finset.card_range] at this
    have hGood_R : (L : ℝ) + 1 ≤ 2 * (Good.card : ℝ) := by
      have hcast : (Bad.card : ℝ) + (Good.card : ℝ) = (L : ℝ) + 1 := by
        exact_mod_cast hGood_Bad
      linarith only [hBad_card_R, hcast]
    rw [hFib_card x0]
    change ((L + 1 : ℕ) : ℝ) * r ≤ 2 * ∑ y ∈ (Finset.range (L + 1)).image xk, normSlack B lam i y
    rw [Finset.sum_image hinj]
    have hGood_sub : Good ⊆ Finset.range (L + 1) := Finset.filter_subset _ _
    have hsum_good : (Good.card : ℝ) * r ≤ ∑ k ∈ Finset.range (L + 1), normSlack B lam i (xk k) := by
      calc (Good.card : ℝ) * r
          = ∑ _k ∈ Good, r := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Good, normSlack B lam i (xk k) := by
              refine Finset.sum_le_sum (fun k hk => ?_)
              have := (Finset.mem_filter.mp hk).2
              linarith
        _ ≤ ∑ k ∈ Finset.range (L + 1), normSlack B lam i (xk k) :=
              Finset.sum_le_sum_of_subset_of_nonneg hGood_sub
                (fun k hk _ => normSlack_nonneg hB hB_ub i (hxk_B k hk))
    have hcastL : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; rfl
    rw [hcastL]
    nlinarith only [hGood_R, hsum_good, hr_pos]
  -- Sum over all fibers in Bases to contradict H_1 / m < δ_d ≤ 2 v r
  have hBwide_sub : Bwide ⊆ B := Finset.filter_subset _ _
  have hSi_total : 2 * v * r * (m : ℝ) ≤ ∑ y ∈ B, normSlack B lam i y := by
    have h1 : (Bwide.card : ℝ) * r ≤ 2 * ∑ y ∈ Bwide, normSlack B lam i y := by
      rw [hBwide_eq, Finset.card_biUnion hFib_disj, Finset.sum_biUnion hFib_disj]
      push_cast
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_le_sum hFib_slack
    have h2 : ∑ y ∈ Bwide, normSlack B lam i y ≤ ∑ y ∈ B, normSlack B lam i y :=
      Finset.sum_le_sum_of_subset_of_nonneg hBwide_sub
        (fun y hy _ => normSlack_nonneg hB hB_ub i hy)
    nlinarith only [h1, h2, hBwide_card, hr_pos]
  have hSi_le_H : ∑ y ∈ B, normSlack B lam i y ≤ unnormDefectR B lam 1 := by
    unfold unnormDefectR normSlack
    exact Finset.single_le_sum
      (f := fun l => ∑ y ∈ B, (1 - weightR lam (Function.update y l (fiberLen B l y))))
      (fun l _ => Finset.sum_nonneg (fun y hy => normSlack_nonneg hB hB_ub l hy))
      (Finset.mem_univ i)
  have hm_2vr : (m : ℝ) * (wilfDelta d : ℝ) ≤ (m : ℝ) * (2 * v * r) :=
    mul_le_mul_of_nonneg_left hdelta_le_2vr (le_of_lt hmR_pos)
  nlinarith only [hSi_total, hSi_le_H, hH_lt_mdelta, hm_2vr]

/-!
## Sub-lemma 4.2: Discrete `Fin (Q * M)` Two-Sweep Refresh (`t Δ ∩ ∏ λ_i ℕ ⊆ λ B`)
-/

theorem fiberLen_succ_dvd_factorial {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) :
    (fiberLen B i x + 1) ∣ Nat.factorial B.card := by
  have hsub : (Finset.range (fiberLen B i x + 1)).image (Function.update x i) ⊆ B := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
    exact (update_mem_iff_le_fiberLen hB i hx k).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hinj : Set.InjOn (Function.update x i) (Finset.range (fiberLen B i x + 1)) := by
    intro k1 _ k2 _ heq
    have := congrFun heq i; simpa using this
  have hle : fiberLen B i x + 1 ≤ B.card := by
    calc fiberLen B i x + 1
        = (Finset.range (fiberLen B i x + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (fiberLen B i x + 1)).image (Function.update x i)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ B.card := Finset.card_le_card hsub
  exact Nat.dvd_factorial (Nat.succ_pos _) hle

/-- Single discrete Gibbs/fiber refresh of coordinate `i` driven by uniform clock `u ∈ [0, Nu)`. -/
def refreshStep {d : ℕ} (B : Finset (Fin d → ℕ)) (Nu : ℕ) (i : Fin d)
    (x : Fin d → ℕ) (u : ℕ) : Fin d → ℕ :=
  Function.update x i (u / (Nu / (fiberLen B i x + 1)))

theorem refreshStep_mem {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {Nu : ℕ} (hNu_pos : 0 < Nu) {i : Fin d} (hdvd : ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu)
    {x : Fin d → ℕ} (hx : x ∈ B) {u : ℕ} (hu : u < Nu) :
    refreshStep B Nu i x u ∈ B := by
  unfold refreshStep
  rw [update_mem_iff_le_fiberLen hB i hx]
  set L1 := fiberLen B i x + 1
  set D := Nu / L1
  have hDL1 : D * L1 = Nu := Nat.div_mul_cancel (hdvd x hx)
  have hD_pos : 0 < D := by
    by_contra h0
    have hD0 : D = 0 := Nat.eq_zero_of_not_pos h0
    rw [hD0, zero_mul] at hDL1
    omega
  have hq_lt : u / D < L1 := (Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [mul_comm, hDL1]; exact hu)
  omega

/-- Exact discrete measure preservation of `refreshStep` via the self-inverse fiber-clock swap
`Φ(x, u) = (update x i (u / D), x_i * D + u % D)`. -/
theorem refreshStep_sum_eq {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {Nu : ℕ} (hNu_pos : 0 < Nu) (i : Fin d)
    (hdvd : ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu)
    (f : (Fin d → ℕ) → ℝ) :
    ∑ x ∈ B, ∑ u ∈ Finset.range Nu, f (refreshStep B Nu i x u) =
      (Nu : ℝ) * ∑ y ∈ B, f y := by
  let Dom := B ×ˢ Finset.range Nu
  let Phi : ((Fin d → ℕ) × ℕ) → ((Fin d → ℕ) × ℕ) := fun p =>
    let D := Nu / (fiberLen B i p.1 + 1)
    (Function.update p.1 i (p.2 / D), p.1 i * D + p.2 % D)
  have hD_prop : ∀ x ∈ B, (Nu / (fiberLen B i x + 1)) * (fiberLen B i x + 1) = Nu ∧
      0 < Nu / (fiberLen B i x + 1) := by
    intro x hx
    have hmul := Nat.div_mul_cancel (hdvd x hx)
    refine ⟨hmul, ?_⟩
    by_contra h0
    have h0' : Nu / (fiberLen B i x + 1) = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hmul; omega
  have hPhi_mem : ∀ p ∈ Dom, Phi p ∈ Dom := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hx, hu⟩
    have hult : p.2 < Nu := Finset.mem_range.mp hu
    rcases hD_prop p.1 hx with ⟨hmul, hDpos⟩
    set D := Nu / (fiberLen B i p.1 + 1)
    refine Finset.mem_product.mpr ⟨refreshStep_mem hB hNu_pos hdvd hx hult, Finset.mem_range.mpr ?_⟩
    dsimp only [Phi]
    change p.1 i * D + p.2 % D < Nu
    have hxi_le : p.1 i ≤ fiberLen B i p.1 := coord_le_fiberLen hB i hx
    have hrem : p.2 % D < D := Nat.mod_lt p.2 hDpos
    have h1 : p.1 i * D + p.2 % D < (p.1 i + 1) * D := by
      have : (p.1 i + 1) * D = p.1 i * D + D := by ring
      omega
    have h2 : (p.1 i + 1) * D ≤ (fiberLen B i p.1 + 1) * D :=
      Nat.mul_le_mul_right D (Nat.add_le_add_right hxi_le 1)
    have h3 : (fiberLen B i p.1 + 1) * D = Nu := by rw [mul_comm]; exact hmul
    omega
  have hPhi_inv : ∀ p ∈ Dom, Phi (Phi p) = p := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hx, _⟩
    rcases hD_prop p.1 hx with ⟨_, hDpos⟩
    set D := Nu / (fiberLen B i p.1 + 1)
    have hD_upd : Nu / (fiberLen B i (Function.update p.1 i (p.2 / D)) + 1) = D := by
      rw [fiberLen_update]
    have hrem : p.2 % D < D := Nat.mod_lt p.2 hDpos
    have hdiv_eq : (p.1 i * D + p.2 % D) / D = p.1 i := by
      rw [mul_comm (p.1 i) D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hrem, add_zero]
    have hmod_eq : (p.1 i * D + p.2 % D) % D = p.2 % D := by
      rw [add_comm, mul_comm (p.1 i) D, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
    dsimp only [Phi]
    rw [hD_upd, hdiv_eq, hmod_eq]
    ext1
    · rw [Function.update_idem, Function.update_eq_self]
    · simp only [Function.update_self]
      change (p.2 / D) * D + p.2 % D = p.2
      rw [mul_comm]
      exact Nat.div_add_mod p.2 D
  have hsum_prod : ∑ p ∈ Dom, f (refreshStep B Nu i p.1 p.2) = ∑ q ∈ Dom, f q.1 := by
    refine Finset.sum_bij (fun p _ => Phi p) hPhi_mem ?_ ?_ ?_
    · intro p1 hp1 p2 hp2 heq
      rw [← hPhi_inv p1 hp1, heq, hPhi_inv p2 hp2]
    · intro q hq
      exact ⟨Phi q, hPhi_mem q hq, hPhi_inv q hq⟩
    · intro p _
      rfl
  rw [← Finset.sum_product']
  change ∑ p ∈ Dom, f (refreshStep B Nu i p.1 p.2) = (Nu : ℝ) * ∑ y ∈ B, f y
  rw [hsum_prod]
  dsimp only [Dom]
  rw [Finset.sum_product]
  calc ∑ y ∈ B, ∑ _u ∈ Finset.range Nu, f y
      = ∑ y ∈ B, (Nu : ℝ) * f y := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (Nu : ℝ) * ∑ y ∈ B, f y := (Finset.mul_sum _ _ _).symm

theorem refreshStep_rounding {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {lam : Fin d → ℝ} (hlam : ∀ j : Fin d, 0 < lam j)
    (hB_ub : ∀ x ∈ B, weightR lam x ≤ 1)
    {Nu : ℕ} (hNu_pos : 0 < Nu) (i : Fin d)
    (hdvd : ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu)
    {x : Fin d → ℕ} (hx : x ∈ B) {u : ℕ} (hu : u < Nu) :
    let U : ℝ := (u : ℝ) / (Nu : ℝ)
    let x' := refreshStep B Nu i x u
    lam i * (x' i : ℝ) ≤ U * (normCap lam i x - normSlack B lam i x + lam i) ∧
    U * normCap lam i x - lam i - normSlack B lam i x ≤ lam i * (x' i : ℝ) ∧
    lam i * (x' i : ℝ) ≤ U * normCap lam i x + lam i := by
  intro U x'
  set L := fiberLen B i x
  set D := Nu / (L + 1)
  have hDL : D * (L + 1) = Nu := Nat.div_mul_cancel (hdvd x hx)
  have hD_pos : 0 < D := by
    by_contra h0; have h0' : D = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', zero_mul] at hDL; omega
  have hNuR : (0 : ℝ) < (Nu : ℝ) := Nat.cast_pos.mpr hNu_pos
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hxi' : x' i = u / D := by simp [x', refreshStep, D, L]
  have hdivmod : D * (u / D) + u % D = u := Nat.div_add_mod u D
  have hrem_lt : u % D < D := Nat.mod_lt u hD_pos
  have hq_le : (D : ℝ) * ((u / D : ℕ) : ℝ) ≤ (u : ℝ) := by
    have : D * (u / D) ≤ u := by omega
    exact_mod_cast this
  have hq_gt : (u : ℝ) - (D : ℝ) < (D : ℝ) * ((u / D : ℕ) : ℝ) := by
    have : u < D * (u / D) + D := by omega
    have hcast : (u : ℝ) < (D : ℝ) * ((u / D : ℕ) : ℝ) + (D : ℝ) := by exact_mod_cast this
    linarith only [hcast]
  have hUD : (u : ℝ) / (D : ℝ) = U * ((L : ℝ) + 1) := by
    dsimp only [U]
    have hDL_R : (D : ℝ) * ((L : ℝ) + 1) = (Nu : ℝ) := by exact_mod_cast hDL
    rw [← hDL_R]
    field_simp [ne_of_gt hDR]
  have h_ub_q : ((x' i : ℕ) : ℝ) ≤ U * ((L : ℝ) + 1) := by
    rw [hxi', ← hUD, le_div_iff₀ hDR]
    linarith only [hq_le]
  have h_lb_q : U * ((L : ℝ) + 1) - 1 < ((x' i : ℕ) : ℝ) := by
    rw [hxi', ← hUD]
    have h1 : ((u : ℝ) - (D : ℝ)) / (D : ℝ) < ((u / D : ℕ) : ℝ) :=
      (div_lt_iff₀ hDR).mpr (by linarith only [hq_gt])
    have h2 : ((u : ℝ) - (D : ℝ)) / (D : ℝ) = (u : ℝ) / (D : ℝ) - 1 := by
      field_simp [ne_of_gt hDR]
    linarith only [h1, h2]
  have hL_id : lam i * ((L : ℝ) + 1) = normCap lam i x - normSlack B lam i x + lam i := by
    rw [normSlack_eq_cap_sub]
    ring
  have hslk_nn : 0 ≤ normSlack B lam i x := normSlack_nonneg hB hB_ub i hx
  have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
  have hU_lt1 : U < 1 := by
    dsimp only [U]; rw [div_lt_one hNuR]; exact_mod_cast hu
  have hli_pos : 0 < lam i := hlam i
  have hub1 : lam i * (x' i : ℝ) ≤ U * (normCap lam i x - normSlack B lam i x + lam i) := by
    have h1 := mul_le_mul_of_nonneg_left h_ub_q (le_of_lt hli_pos)
    have h2 : lam i * (U * ((L : ℝ) + 1)) = U * (lam i * ((L : ℝ) + 1)) := by ring
    rw [h2, hL_id] at h1
    exact h1
  have hlb1 : U * normCap lam i x - lam i - normSlack B lam i x ≤ lam i * (x' i : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left h_lb_q hli_pos
    have h2 : lam i * (U * ((L : ℝ) + 1) - 1) = U * (lam i * ((L : ℝ) + 1)) - lam i := by ring
    rw [h2, hL_id] at h1
    nlinarith only [h1, hslk_nn, hU_nn, hU_lt1, hli_pos]
  have hub2 : lam i * (x' i : ℝ) ≤ U * normCap lam i x + lam i := by
    nlinarith only [hub1, hslk_nn, hU_nn, hU_lt1, hli_pos]
  exact ⟨hub1, hlb1, hub2⟩

/-- Coordinate refreshed at step `t` in the cyclic two-sweep schedule (`t mod d`). -/
def sweepCoord {d : ℕ} (hd : 1 ≤ d) (t : ℕ) : Fin d :=
  ⟨t % d, Nat.mod_lt t (by omega)⟩

/-- `k`-step discrete refresh trajectory starting from `x0` driven by `u : Fin k → ℕ`. -/
def traj {d : ℕ} (hd : 1 ≤ d) (B : Finset (Fin d → ℕ)) (Nu : ℕ) :
    ∀ (k : ℕ), (Fin d → ℕ) → (Fin k → ℕ) → (Fin d → ℕ)
  | 0, x0, _ => x0
  | k + 1, x0, u =>
      refreshStep B Nu (sweepCoord hd k)
        (traj hd B Nu k x0 (fun s : Fin k => u s.castSucc))
        (u (Fin.last k))

/-- Clock box `[0, Nu)^k`. -/
def clockBox (Nu k : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ : Fin k => Finset.range Nu)

theorem card_clockBox (Nu k : ℕ) : (clockBox Nu k).card = Nu ^ k := by
  unfold clockBox
  rw [Fintype.card_piFinset]
  simp

theorem traj_mem {d : ℕ} {hd : 1 ≤ d} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {Nu : ℕ} (hNu_pos : 0 < Nu) (hdvd : ∀ (i : Fin d), ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu) :
    ∀ (k : ℕ) {x0 : Fin d → ℕ}, x0 ∈ B → ∀ {u : Fin k → ℕ}, u ∈ clockBox Nu k →
      traj hd B Nu k x0 u ∈ B
  | 0, _, hx0, _, _ => hx0
  | k + 1, _, hx0, u, hu => by
      have hu_all := Fintype.mem_piFinset.mp hu
      have hu_prev : (fun s : Fin k => u s.castSucc) ∈ clockBox Nu k :=
        Fintype.mem_piFinset.mpr (fun s => hu_all s.castSucc)
      have hu_last : u (Fin.last k) < Nu := Finset.mem_range.mp (hu_all (Fin.last k))
      exact refreshStep_mem hB hNu_pos (hdvd (sweepCoord hd k))
        (traj_mem hB hNu_pos hdvd k hx0 hu_prev) hu_last

/-- Splitting bijection `clockBox Nu (k + 1) ≃ clockBox Nu k ×ˢ Finset.range Nu`. -/
theorem sum_clockBox_succ {Nu k : ℕ} (F : (Fin (k + 1) → ℕ) → ℝ) :
    ∑ u ∈ clockBox Nu (k + 1), F u =
      ∑ v ∈ clockBox Nu k, ∑ w ∈ Finset.range Nu, F (Fin.snoc (α := fun _ => ℕ) v w) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => Fin.snoc (α := fun _ => ℕ) p.1 p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hv, hw⟩
    rw [clockBox, Fintype.mem_piFinset] at hv ⊢
    intro s
    refine Fin.lastCases ?_ ?_ s
    · simpa using hw
    · intro j; simpa using hv j
  · intro p1 _ p2 _ heq
    have h1 : p1.1 = p2.1 := by
      funext j
      have := congrFun heq j.castSucc
      simpa using this
    have h2 : p1.2 = p2.2 := by
      have := congrFun heq (Fin.last k)
      simpa using this
    exact Prod.ext h1 h2
  · intro u hu
    have hu_all := Fintype.mem_piFinset.mp hu
    refine ⟨(fun j : Fin k => u j.castSucc, u (Fin.last k)),
      Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun j => hu_all j.castSucc),
        hu_all (Fin.last k)⟩, ?_⟩
    funext s
    refine Fin.lastCases ?_ ?_ s
    · simp
    · intro j; simp
  · intro p _; rfl

theorem traj_sum_eq {d : ℕ} {hd : 1 ≤ d} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {Nu : ℕ} (hNu_pos : 0 < Nu) (hdvd : ∀ (i : Fin d), ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu) :
    ∀ (k : ℕ) (f : (Fin d → ℕ) → ℝ),
      ∑ x0 ∈ B, ∑ u ∈ clockBox Nu k, f (traj hd B Nu k x0 u) =
        ((Nu : ℝ) ^ k) * ∑ x ∈ B, f x
  | 0, f => by
      have h0 : clockBox Nu 0 = {fun i => Fin.elim0 i} := by
        ext u
        simp only [clockBox, Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact Fin.elim0 i
        · intro _ i; exact Fin.elim0 i
      simp [h0, traj]
  | k + 1, f => by
      have hstep : ∀ x0 ∈ B, ∑ u ∈ clockBox Nu (k + 1), f (traj hd B Nu (k + 1) x0 u) =
          ∑ v ∈ clockBox Nu k, ∑ w ∈ Finset.range Nu,
            f (refreshStep B Nu (sweepCoord hd k) (traj hd B Nu k x0 v) w) := by
        intro x0 _
        rw [sum_clockBox_succ]
        refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
        dsimp only [traj]
        have hprev : (fun s : Fin k => Fin.snoc (α := fun _ => ℕ) v w s.castSucc) = v := by
          funext s; simp
        have hlast : Fin.snoc (α := fun _ => ℕ) v w (Fin.last k) = w := by simp
        rw [hprev, hlast]
      rw [Finset.sum_congr rfl hstep]
      let g : (Fin d → ℕ) → ℝ :=
        fun x => ∑ w ∈ Finset.range Nu, f (refreshStep B Nu (sweepCoord hd k) x w)
      change ∑ x0 ∈ B, ∑ v ∈ clockBox Nu k, g (traj hd B Nu k x0 v) =
        ((Nu : ℝ) ^ (k + 1)) * ∑ x ∈ B, f x
      rw [traj_sum_eq hB hNu_pos hdvd k g]
      have hg : ∑ x ∈ B, g x = (Nu : ℝ) * ∑ y ∈ B, f y :=
        refreshStep_sum_eq hB hNu_pos (sweepCoord hd k) (hdvd (sweepCoord hd k)) f
      rw [hg, pow_succ]
      ring

/-- Prefix of `u : Fin n → ℕ` of length `k ≤ n`. -/
def prefixClock {n k : ℕ} (hkn : k ≤ n) (u : Fin n → ℕ) : Fin k → ℕ :=
  fun s => u ⟨s.1, lt_of_lt_of_le s.2 hkn⟩

theorem prefixClock_mem {Nu n k : ℕ} (hkn : k ≤ n) {u : Fin n → ℕ} (hu : u ∈ clockBox Nu n) :
    prefixClock hkn u ∈ clockBox Nu k := by
  have hu_all := Fintype.mem_piFinset.mp hu
  exact Fintype.mem_piFinset.mpr (fun s => hu_all ⟨s.1, lt_of_lt_of_le s.2 hkn⟩)

theorem sum_clockBox_prefix {Nu n k : ℕ} (hkn : k ≤ n) (G : (Fin k → ℕ) → ℝ) :
    ∑ u ∈ clockBox Nu n, G (prefixClock hkn u) =
      ((Nu : ℝ) ^ (n - k)) * ∑ v ∈ clockBox Nu k, G v := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    have hpref : ∀ u : Fin 0 → ℕ, prefixClock (le_refl 0) u = u := by
      intro u; funext s; exact Fin.elim0 s
    simp [hpref]
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hklt
    · have hpref : ∀ u : Fin (n + 1) → ℕ, prefixClock (le_refl (n + 1)) u = u := by
        intro u; funext s; rfl
      simp [hpref]
    · have hkn' : k ≤ n := by omega
      rw [sum_clockBox_succ]
      have hcongr : ∀ v ∈ clockBox Nu n,
          ∑ w ∈ Finset.range Nu, G (prefixClock hkn (Fin.snoc (α := fun _ => ℕ) v w)) =
            (Nu : ℝ) * G (prefixClock hkn' v) := by
        intro v _
        have heq : ∀ w : ℕ, prefixClock hkn (Fin.snoc (α := fun _ => ℕ) v w) =
            prefixClock hkn' v := by
          intro w; funext s
          dsimp only [prefixClock]
          have hslt : s.1 < n := lt_of_lt_of_le s.2 hkn'
          have hcast : (⟨s.1, lt_of_lt_of_le s.2 hkn⟩ : Fin (n + 1)) =
              (⟨s.1, hslt⟩ : Fin n).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]
        simp [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, ih hkn']
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, pow_succ]
      ring

/-- Every closed interval `[α * Nu, β' * Nu] ⊂ [0, Nu)` of length `≥ K` (with `0 ≤ α` and
`β' < 1`) contains at least `K` integer clocks in `Finset.range Nu`. -/
theorem interval_clock_count_ge {Nu K : ℕ} {α β' : ℝ}
    (hNu_pos : 0 < Nu) (hα_nn : 0 ≤ α) (hβ_lt1 : β' < 1)
    (hlen : (K : ℝ) ≤ (β' - α) * (Nu : ℝ)) :
    K ≤ ((Finset.range Nu).filter
      (fun u : ℕ => α ≤ (u : ℝ) / (Nu : ℝ) ∧ (u : ℝ) / (Nu : ℝ) ≤ β')).card := by
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · exact Nat.zero_le _
  · have hNuR : (0 : ℝ) < (Nu : ℝ) := Nat.cast_pos.mpr hNu_pos
    let a0 := Nat.ceil (α * (Nu : ℝ))
    have ha0_ge : α * (Nu : ℝ) ≤ (a0 : ℝ) := Nat.le_ceil _
    have ha0_lt : (a0 : ℝ) < α * (Nu : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    let img := (Finset.range K).image (fun j => a0 + j)
    have hinj : Set.InjOn (fun j : ℕ => a0 + j) (Finset.range K) := by
      intro j1 _ j2 _ heq
      dsimp only at heq
      omega
    have hsub : img ⊆ (Finset.range Nu).filter
        (fun u : ℕ => α ≤ (u : ℝ) / (Nu : ℝ) ∧ (u : ℝ) / (Nu : ℝ) ≤ β') := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      have hj_le : j ≤ K - 1 := by have := Finset.mem_range.mp hj; omega
      have hj_R : (j : ℝ) ≤ (K : ℝ) - 1 := by
        have h1 : (j : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hj_le
        rw [Nat.cast_sub hK_pos, Nat.cast_one] at h1
        exact h1
      have hub_β : ((a0 + j : ℕ) : ℝ) ≤ β' * (Nu : ℝ) := by
        push_cast; linarith only [ha0_lt, hj_R, hlen]
      have hub_Nu : ((a0 + j : ℕ) : ℝ) < (Nu : ℝ) := by
        have hβNu : β' * (Nu : ℝ) < 1 * (Nu : ℝ) := mul_lt_mul_of_pos_right hβ_lt1 hNuR
        linarith only [hub_β, hβNu]
      have hlb_α : α * (Nu : ℝ) ≤ ((a0 + j : ℕ) : ℝ) := by
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        push_cast; linarith only [ha0_ge, hj_nn]
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast hub_Nu), ?_, ?_⟩
      · exact (le_div_iff₀ hNuR).mpr hlb_α
      · exact (div_le_iff₀ hNuR).mpr hub_β
    calc K = (Finset.range K).card := (Finset.card_range K).symm
      _ = img.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range Nu).filter
            (fun u : ℕ => α ≤ (u : ℝ) / (Nu : ℝ) ∧ (u : ℝ) / (Nu : ℝ) ≤ β')).card :=
            Finset.card_le_card hsub

/-- Recursive Finset of `k`-step clock trajectories starting at `x0` satisfying step-by-step
requests `req`. -/
def goodClocks {d : ℕ} (hd : 1 ≤ d) (B : Finset (Fin d → ℕ)) (Nu : ℕ)
    (req : ℕ → (Fin d → ℕ) → ℕ → Prop)
    [∀ k x w, Decidable (req k x w)] :
    ∀ (k : ℕ), (Fin d → ℕ) → Finset (Fin k → ℕ)
  | 0, _ => clockBox Nu 0
  | k + 1, x0 =>
      (clockBox Nu (k + 1)).filter (fun u =>
        (fun s : Fin k => u s.castSucc) ∈ goodClocks hd B Nu req k x0 ∧
        req k (traj hd B Nu k x0 (fun s : Fin k => u s.castSucc)) (u (Fin.last k)))

theorem card_goodClocks_ge {d : ℕ} {hd : 1 ≤ d} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    {Nu : ℕ} (hNu_pos : 0 < Nu) (hdvd : ∀ (i : Fin d), ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu)
    (req : ℕ → (Fin d → ℕ) → ℕ → Prop) [∀ k x w, Decidable (req k x w)]
    (quota : ℕ → ℕ)
    (hstep : ∀ (k : ℕ) {x : Fin d → ℕ}, x ∈ B →
      quota k ≤ ((Finset.range Nu).filter (req k x)).card) :
    ∀ (k : ℕ) {x0 : Fin d → ℕ}, x0 ∈ B →
      (∏ t ∈ Finset.range k, quota t) ≤ (goodClocks hd B Nu req k x0).card := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp [goodClocks, card_clockBox]
  | succ k ih =>
    intro x0 hx0
    let prev := goodClocks hd B Nu req k x0
    have hprev_sub : prev ⊆ clockBox Nu k := by
      cases k with
      | zero => exact Finset.Subset.refl _
      | succ _ => exact Finset.filter_subset _ _
    let fib : (Fin k → ℕ) → Finset (Fin (k + 1) → ℕ) := fun v =>
      ((Finset.range Nu).filter (req k (traj hd B Nu k x0 v))).image
        (Fin.snoc (α := fun _ => ℕ) v)
    have hfib_sub : prev.biUnion fib ⊆ goodClocks hd B Nu req (k + 1) x0 := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨v, hv, huv⟩
      rcases Finset.mem_image.mp huv with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨hw_Nu, hw_req⟩
      have hv_box : v ∈ clockBox Nu k := hprev_sub hv
      have hsnoc_box : Fin.snoc (α := fun _ => ℕ) v w ∈ clockBox Nu (k + 1) := by
        rw [clockBox, Fintype.mem_piFinset] at hv_box ⊢
        intro s
        refine Fin.lastCases ?_ ?_ s
        · simpa using hw_Nu
        · intro j; simpa using hv_box j
      have hinit : (fun s : Fin k => Fin.snoc (α := fun _ => ℕ) v w s.castSucc) = v := by
        funext s; simp
      have hlast : Fin.snoc (α := fun _ => ℕ) v w (Fin.last k) = w := by simp
      dsimp only [goodClocks]
      refine Finset.mem_filter.mpr ⟨hsnoc_box, ?_, ?_⟩
      · rwa [hinit]
      · rwa [hinit, hlast]
    have hfib_disj : Set.PairwiseDisjoint (prev : Set (Fin k → ℕ)) fib := by
      intro v1 _ v2 _ hne
      change Disjoint (fib v1) (fib v2)
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨w1, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨w2, _, heq⟩
      apply hne
      funext j
      have := congrFun heq.symm j.castSucc
      simpa using this
    have hfib_card : ∀ v ∈ prev, quota k ≤ (fib v).card := by
      intro v hv
      have hinj : Set.InjOn (Fin.snoc (α := fun _ => ℕ) v)
          ((Finset.range Nu).filter (req k (traj hd B Nu k x0 v))) := by
        intro w1 _ w2 _ heq
        have := congrFun heq (Fin.last k)
        simpa using this
      rw [Finset.card_image_of_injOn hinj]
      exact hstep k (traj_mem hB hNu_pos hdvd k hx0 (hprev_sub hv))
    calc ∏ t ∈ Finset.range (k + 1), quota t
        = (∏ t ∈ Finset.range k, quota t) * quota k := Finset.prod_range_succ _ _
      _ ≤ prev.card * quota k := Nat.mul_le_mul_right _ (ih hx0)
      _ = ∑ _v ∈ prev, quota k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ prev, (fib v).card := Finset.sum_le_sum hfib_card
      _ = (prev.biUnion fib).card := (Finset.card_biUnion hfib_disj).symm
      _ ≤ (goodClocks hd B Nu req (k + 1) x0).card := Finset.card_le_card hfib_sub

/-- **Sub-lemma 4.2** (Every lattice point in `t_d Δ` belongs to the downset `B`):
Under `d ≥ 2`, `|B| = m > 0`, `∀ i, 0 < λ_i < γ_d`, `w_λ ≤ 1` on `B`, and
`η = H_1 / m < δ_d`, every `y : Fin d → ℕ` with `w_λ(y) ≤ t_d` belongs to `B`. -/
theorem mesh_simplex_subset_downset {d m : ℕ} (hd : 2 ≤ d)
    {B : Finset (Fin d → ℕ)} (hB : IsDownset B) (hcard : B.card = m) (hm_pos : 0 < m)
    {lam : Fin d → ℝ} (hlam_pos : ∀ i : Fin d, 0 < lam i)
    (hlam_lt : ∀ i : Fin d, lam i < (wilfGamma d : ℝ))
    (hB_ub : ∀ x ∈ B, weightR lam x ≤ 1)
    (heta_lt : unnormDefectR B lam 1 / (m : ℝ) < (wilfDelta d : ℝ))
    {y : Fin d → ℕ} (hy_t : weightR lam y ≤ (wilfT d : ℝ)) :
    y ∈ B := by
  have hd1 : 1 ≤ d := by omega
  set γ : ℝ := (wilfGamma d : ℝ)
  set t : ℝ := (wilfT d : ℝ)
  have hγ_pos : 0 < γ := Rat.cast_pos.mpr (wilfGamma_pos hd1)
  have hγ_eq : γ = 1 / (128 * (d : ℝ) * ((d : ℝ) + 1)) := by
    dsimp only [γ, wilfGamma]; push_cast; rfl
  have ht_eq : t = 1 - 1 / (16 * (d : ℝ)) := by
    dsimp only [t, wilfT]; push_cast; rfl
  have hγ_lt1 : γ < 1 := by
    rw [hγ_eq, div_lt_one (by positivity)]
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith only [hdR]
  let z : Fin d → ℝ := fun i => lam i * (y i : ℝ)
  have hz_nn : ∀ i : Fin d, 0 ≤ z i :=
    fun i => mul_nonneg (le_of_lt (hlam_pos i)) (Nat.cast_nonneg _)
  have hz_sum : ∑ i : Fin d, z i ≤ t := hy_t
  -- Discrete clock space Nu = (1024 * d^2 * (d + 1)) * m!
  let M : ℕ := Nat.factorial m
  have hM_pos : 0 < M := Nat.factorial_pos m
  let Q : ℕ := 1024 * d * d * (d + 1)
  let Nu : ℕ := Q * M
  have hNu_pos : 0 < Nu := by dsimp only [Nu, Q]; positivity
  have hNuR_pos : (0 : ℝ) < (Nu : ℝ) := Nat.cast_pos.mpr hNu_pos
  have hdvd : ∀ (i : Fin d), ∀ x ∈ B, (fiberLen B i x + 1) ∣ Nu := by
    intro i x hx
    have h1 : (fiberLen B i x + 1) ∣ M := by
      dsimp only [M]; rw [← hcard]; exact fiberLen_succ_dvd_factorial hB i hx
    exact dvd_mul_of_dvd_right h1 Q
  let K1 : ℕ := 4 * d * M
  let K2 : ℕ := 8 * d * M
  have hK1_lt_Nu : K1 ≤ Nu := by
    have h1 : 1 ≤ d * (d + 1) := by nlinarith only [hd]
    have h4 : 4 * d ≤ Q := by
      dsimp only [Q]
      calc 4 * d ≤ 1024 * d * 1 := by omega
        _ ≤ 1024 * d * (d * (d + 1)) := Nat.mul_le_mul_left _ h1
        _ = 1024 * d * d * (d + 1) := by ring
    exact Nat.mul_le_mul_right M h4
  have hK2_lt_Nu : K2 ≤ Nu := by
    have h1 : 1 ≤ d * (d + 1) := by nlinarith only [hd]
    have h8 : 8 * d ≤ Q := by
      dsimp only [Q]
      calc 8 * d ≤ 1024 * d * 1 := by omega
        _ ≤ 1024 * d * (d * (d + 1)) := Nat.mul_le_mul_left _ h1
        _ = 1024 * d * d * (d + 1) := by ring
    exact Nat.mul_le_mul_right M h8
  have hK2_eq : (K2 : ℝ) = (Nu : ℝ) * γ := by
    dsimp only [K2, Nu, Q]; rw [hγ_eq]; push_cast
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have hK1_eq : (K1 : ℝ) = (Nu : ℝ) * (γ / 2) := by
    have : (K2 : ℝ) = 2 * (K1 : ℝ) := by dsimp only [K1, K2]; push_cast; ring
    linarith only [hK2_eq, this]
  -- Step-request predicate for step k < 2 * d at current state x ∈ B and clock w < Nu
  let stepReq : ℕ → (Fin d → ℕ) → ℕ → Prop := fun k x w =>
    if k < d then
      w < K1
    else
      if z (sweepCoord hd1 k) + 5 * γ ≤ normCap lam (sweepCoord hd1 k) x then
        (z (sweepCoord hd1 k) + 2 * γ) / normCap lam (sweepCoord hd1 k) x ≤ (w : ℝ) / (Nu : ℝ) ∧
        (w : ℝ) / (Nu : ℝ) ≤ (z (sweepCoord hd1 k) + 3 * γ) / normCap lam (sweepCoord hd1 k) x
      else
        w < K2
  let stepQuota : ℕ → ℕ := fun k => if k < d then K1 else K2
  have hstep_count : ∀ (k : ℕ) {x : Fin d → ℕ}, x ∈ B →
      stepQuota k ≤ ((Finset.range Nu).filter (stepReq k x)).card := by
    intro k x _
    by_cases hkd : k < d
    · dsimp only [stepQuota, stepReq]
      simp only [hkd, ↓reduceIte]
      have hfilt : (Finset.range Nu).filter (· < K1) = Finset.range K1 := by
        ext w; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt, Finset.card_range]
    · dsimp only [stepQuota, stepReq]
      simp only [hkd, ↓reduceIte]
      by_cases hcap : z (sweepCoord hd1 k) + 5 * γ ≤ normCap lam (sweepCoord hd1 k) x
      · simp only [hcap, ↓reduceIte]
        have hC_le1 : normCap lam (sweepCoord hd1 k) x ≤ 1 :=
          normCap_le_one hlam_pos (sweepCoord hd1 k) x
        have hzi_nn : 0 ≤ z (sweepCoord hd1 k) := hz_nn (sweepCoord hd1 k)
        have hC_pos : 0 < normCap lam (sweepCoord hd1 k) x := by linarith only [hcap, hzi_nn, hγ_pos]
        apply interval_clock_count_ge hNu_pos
        · exact div_nonneg (by linarith only [hzi_nn, hγ_pos]) (le_of_lt hC_pos)
        · rw [div_lt_one hC_pos]; linarith only [hcap, hγ_pos]
        · have hdiff :
              (z (sweepCoord hd1 k) + 3 * γ) / normCap lam (sweepCoord hd1 k) x -
              (z (sweepCoord hd1 k) + 2 * γ) / normCap lam (sweepCoord hd1 k) x =
              γ / normCap lam (sweepCoord hd1 k) x := by field_simp [ne_of_gt hC_pos]; ring
          rw [hdiff]
          have hγ_le : γ ≤ γ / normCap lam (sweepCoord hd1 k) x := by
            rw [le_div_iff₀ hC_pos]
            nlinarith only [hC_le1, hγ_pos]
          have := mul_le_mul_of_nonneg_right hγ_le (le_of_lt hNuR_pos)
          linarith only [this, hK2_eq]
      · simp only [hcap, ↓reduceIte]
        have hfilt : (Finset.range Nu).filter (· < K2) = Finset.range K2 := by
          ext w; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt, Finset.card_range]
  have hgood_sub : ∀ (k : ℕ) (x0 : Fin d → ℕ),
      goodClocks hd1 B Nu stepReq k x0 ⊆ clockBox Nu k := by
    intro k x0
    cases k with
    | zero => exact Finset.Subset.refl _
    | succ _ => exact Finset.filter_subset _ _
  have hgood_card : ∀ (k : ℕ) {x0 : Fin d → ℕ}, x0 ∈ B →
      (∏ t ∈ Finset.range k, stepQuota t) ≤ (goodClocks hd1 B Nu stepReq k x0).card :=
    card_goodClocks_ge hB hNu_pos hdvd stepReq stepQuota hstep_count
  -- Full probability space Ω = B ×ˢ clockBox Nu (2 * d)
  let Om := B ×ˢ clockBox Nu (2 * d)
  let GoodReq := B.biUnion (fun x0 =>
    (goodClocks hd1 B Nu stepReq (2 * d) x0).image (fun u => (x0, u)))
  have hGoodReq_sub : GoodReq ⊆ Om := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨x0, hx0, hpu⟩
    rcases Finset.mem_image.mp hpu with ⟨u, hu, rfl⟩
    exact Finset.mem_product.mpr ⟨hx0, hgood_sub (2 * d) x0 hu⟩
  have hquota_prod : ∏ t ∈ Finset.range (2 * d), stepQuota t = K1 ^ d * K2 ^ d := by
    have hsplit : 2 * d = d + d := by ring
    rw [hsplit, Finset.prod_range_add]
    have hp1 : ∏ t ∈ Finset.range d, stepQuota t = K1 ^ d := by
      calc ∏ t ∈ Finset.range d, stepQuota t
          = ∏ _t ∈ Finset.range d, K1 := by
              refine Finset.prod_congr rfl (fun t ht => ?_)
              dsimp only [stepQuota]; simp only [Finset.mem_range.mp ht, ↓reduceIte]
        _ = K1 ^ d := by rw [Finset.prod_const, Finset.card_range]
    have hp2 : ∏ t ∈ Finset.range d, stepQuota (d + t) = K2 ^ d := by
      calc ∏ t ∈ Finset.range d, stepQuota (d + t)
          = ∏ _t ∈ Finset.range d, K2 := by
              refine Finset.prod_congr rfl (fun t _ => ?_)
              have hnt : ¬ d + t < d := by omega
              dsimp only [stepQuota]; simp only [hnt, ↓reduceIte]
        _ = K2 ^ d := by rw [Finset.prod_const, Finset.card_range]
    rw [hp1, hp2]
  have hGoodReq_card : (m : ℝ) * ((Nu : ℝ) ^ (2 * d)) * ((γ ^ 2 / 2) ^ d) ≤
      (GoodReq.card : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (B : Set (Fin d → ℕ))
        (fun x0 => (goodClocks hd1 B Nu stepReq (2 * d) x0).image (fun u => (x0, u))) := by
      intro x1 _ x2 _ hne
      change Disjoint ((goodClocks hd1 B Nu stepReq (2 * d) x1).image (fun u => (x1, u)))
        ((goodClocks hd1 B Nu stepReq (2 * d) x2).image (fun u => (x2, u)))
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨u2, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
    have hnat : m * (K1 ^ d * K2 ^ d) ≤ GoodReq.card := by
      rw [← hcard]
      calc B.card * (K1 ^ d * K2 ^ d)
          = ∑ _x0 ∈ B, (∏ t ∈ Finset.range (2 * d), stepQuota t) := by
              rw [hquota_prod, Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x0 ∈ B, ((goodClocks hd1 B Nu stepReq (2 * d) x0).image (fun u => (x0, u))).card := by
              refine Finset.sum_le_sum (fun x0 hx0 => ?_)
              have hinj : Set.InjOn (fun u : Fin (2 * d) → ℕ => (x0, u))
                  (goodClocks hd1 B Nu stepReq (2 * d) x0) := fun _ _ _ _ h => congrArg Prod.snd h
              rw [Finset.card_image_of_injOn hinj]
              exact hgood_card (2 * d) hx0
        _ = GoodReq.card := (Finset.card_biUnion hdisj).symm
    have hcast : (m : ℝ) * ((K1 : ℝ) ^ d * (K2 : ℝ) ^ d) ≤ (GoodReq.card : ℝ) := by
      exact_mod_cast hnat
    have halg : (m : ℝ) * ((K1 : ℝ) ^ d * (K2 : ℝ) ^ d) =
        (m : ℝ) * ((Nu : ℝ) ^ (2 * d)) * ((γ ^ 2 / 2) ^ d) := by
      have hpow2 : (Nu : ℝ) ^ (2 * d) = (Nu : ℝ) ^ d * (Nu : ℝ) ^ d := by
        rw [← pow_add, two_mul]
      have hγp : (γ / 2) ^ d * γ ^ d = (γ ^ 2 / 2) ^ d := by
        rw [← mul_pow]
        congr 1
        ring
      rw [hK1_eq, hK2_eq, mul_pow, mul_pow, hpow2]
      calc (m : ℝ) * ((Nu : ℝ) ^ d * (γ / 2) ^ d * ((Nu : ℝ) ^ d * γ ^ d))
          = (m : ℝ) * ((Nu : ℝ) ^ d * (Nu : ℝ) ^ d) * ((γ / 2) ^ d * γ ^ d) := by ring
        _ = (m : ℝ) * ((Nu : ℝ) ^ d * (Nu : ℝ) ^ d) * (γ ^ 2 / 2) ^ d := by rw [hγp]
    linarith only [hcast, halg]
  -- Bad second-sweep slack set and Markov bound
  let hle_2d : ∀ r : Fin d, d + r.1 ≤ 2 * d := fun r => by omega
  let BadR : Fin d → Finset ((Fin d → ℕ) × (Fin (2 * d) → ℕ)) := fun r =>
    Om.filter (fun p =>
      γ < normSlack B lam r (traj hd1 B Nu (d + r.1) p.1 (prefixClock (hle_2d r) p.2)))
  let BadSlack := Finset.univ.biUnion BadR
  have hBadR_bound : ∀ r : Fin d,
      γ * ((BadR r).card : ℝ) ≤
        ((Nu : ℝ) ^ (2 * d)) * ∑ x ∈ B, normSlack B lam r x := by
    intro r
    let F : ((Fin d → ℕ) × (Fin (2 * d) → ℕ)) → ℝ := fun p =>
      normSlack B lam r (traj hd1 B Nu (d + r.1) p.1 (prefixClock (hle_2d r) p.2))
    have hF_nn : ∀ p ∈ Om, 0 ≤ F p := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hx0, hu⟩
      exact normSlack_nonneg hB hB_ub r
        (traj_mem hB hNu_pos hdvd (d + r.1) hx0 (prefixClock_mem (hle_2d r) hu))
    have hmark : γ * ((BadR r).card : ℝ) ≤ ∑ p ∈ Om, F p := by
      calc γ * ((BadR r).card : ℝ)
          = ∑ _p ∈ BadR r, γ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ p ∈ BadR r, F p := by
              refine Finset.sum_le_sum (fun p hp => le_of_lt (Finset.mem_filter.mp hp).2)
        _ ≤ ∑ p ∈ Om, F p :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun p hp _ => hF_nn p hp)
    have hsum_Om : ∑ p ∈ Om, F p = ((Nu : ℝ) ^ (2 * d)) * ∑ x ∈ B, normSlack B lam r x := by
      dsimp only [Om, F]
      rw [Finset.sum_product]
      have hpref_sum : ∀ x0 ∈ B,
          ∑ u ∈ clockBox Nu (2 * d),
            normSlack B lam r (traj hd1 B Nu (d + r.1) x0 (prefixClock (hle_2d r) u)) =
          ((Nu : ℝ) ^ (2 * d - (d + r.1))) *
            ∑ v ∈ clockBox Nu (d + r.1), normSlack B lam r (traj hd1 B Nu (d + r.1) x0 v) :=
        fun x0 _ => @sum_clockBox_prefix Nu _ _ (hle_2d r)
          (fun v => normSlack B lam r (traj hd1 B Nu (d + r.1) x0 v))
      rw [Finset.sum_congr rfl hpref_sum, ← Finset.mul_sum,
        traj_sum_eq hB hNu_pos hdvd (d + r.1)]
      rw [← mul_assoc, ← pow_add]
      have hexp : 2 * d - (d + r.1) + (d + r.1) = 2 * d := by omega
      rw [hexp]
    linarith only [hmark, hsum_Om]
  have hBad_lt_Good : BadSlack.card < GoodReq.card := by
    have hnat_bi : (BadSlack.card : ℝ) ≤ ∑ r : Fin d, ((BadR r).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : BadSlack.card ≤ ∑ r ∈ Finset.univ, (BadR r).card)
    have hγ_Bad : γ * (BadSlack.card : ℝ) ≤
        ((Nu : ℝ) ^ (2 * d)) * unnormDefectR B lam 1 := by
      calc γ * (BadSlack.card : ℝ)
          ≤ γ * ∑ r : Fin d, ((BadR r).card : ℝ) :=
              mul_le_mul_of_nonneg_left hnat_bi (le_of_lt hγ_pos)
        _ = ∑ r : Fin d, γ * ((BadR r).card : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ r : Fin d, ((Nu : ℝ) ^ (2 * d)) * ∑ x ∈ B, normSlack B lam r x :=
              Finset.sum_le_sum (fun r _ => hBadR_bound r)
        _ = ((Nu : ℝ) ^ (2 * d)) * unnormDefectR B lam 1 := by
              rw [← Finset.mul_sum]; rfl
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hH_lt : unnormDefectR B lam 1 < (m : ℝ) * (wilfDelta d : ℝ) := by
      have := (div_lt_iff₀ hmR_pos).mp heta_lt; linarith only [this]
    have hdelta_mk : (wilfDelta d : ℝ) ≤ (γ / (d : ℝ)) * ((γ ^ 2 / 2) ^ d) := by
      have hq := Rat.cast_le (K := ℝ).mpr (wilfDelta_le_markov d)
      dsimp only [γ]; push_cast at hq; exact hq
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith only [this]
    have hp_pos : 0 < (γ ^ 2 / 2) ^ d := by positivity
    have hstrict_d : (γ / (d : ℝ)) * ((γ ^ 2 / 2) ^ d) < γ * ((γ ^ 2 / 2) ^ d) := by
      apply mul_lt_mul_of_pos_right _ hp_pos
      rw [div_lt_iff₀ (by linarith only [hd_gt1])]
      nlinarith only [hγ_pos, hd_gt1]
    have hNu2d_pos : 0 < (Nu : ℝ) ^ (2 * d) := by positivity
    have hγ_strict : γ * (BadSlack.card : ℝ) < γ * (GoodReq.card : ℝ) := by
      have h1 : ((Nu : ℝ) ^ (2 * d)) * unnormDefectR B lam 1 <
          ((Nu : ℝ) ^ (2 * d)) * ((m : ℝ) * (γ * ((γ ^ 2 / 2) ^ d))) := by
        apply mul_lt_mul_of_pos_left _ hNu2d_pos
        calc unnormDefectR B lam 1
            < (m : ℝ) * (wilfDelta d : ℝ) := hH_lt
          _ ≤ (m : ℝ) * ((γ / (d : ℝ)) * ((γ ^ 2 / 2) ^ d)) :=
                mul_le_mul_of_nonneg_left hdelta_mk (le_of_lt hmR_pos)
          _ < (m : ℝ) * (γ * ((γ ^ 2 / 2) ^ d)) :=
                mul_lt_mul_of_pos_left hstrict_d hmR_pos
      have h2 : ((Nu : ℝ) ^ (2 * d)) * ((m : ℝ) * (γ * ((γ ^ 2 / 2) ^ d))) =
          γ * ((m : ℝ) * ((Nu : ℝ) ^ (2 * d)) * ((γ ^ 2 / 2) ^ d)) := by ring
      have h3 := mul_le_mul_of_nonneg_left hGoodReq_card (le_of_lt hγ_pos)
      linarith only [hγ_Bad, h1, h2, h3]
    have hltR : (BadSlack.card : ℝ) < (GoodReq.card : ℝ) := by
      nlinarith only [hγ_strict, hγ_pos]
    exact_mod_cast hltR
  -- Pick a winning trajectory (x0, u) ∈ GoodReq \ BadSlack
  have hdiff_ne : (GoodReq \ BadSlack).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact not_le_of_gt hBad_lt_Good (Finset.card_le_card hempty)
  rcases hdiff_ne with ⟨⟨x0, u⟩, hwin⟩
  have hwin_good : (x0, u) ∈ GoodReq := (Finset.mem_sdiff.mp hwin).1
  have hwin_notbad : (x0, u) ∉ BadSlack := (Finset.mem_sdiff.mp hwin).2
  have hwin_Om : (x0, u) ∈ Om := hGoodReq_sub hwin_good
  have hx0_B : x0 ∈ B := (Finset.mem_product.mp hwin_Om).1
  have hu_box : u ∈ clockBox Nu (2 * d) := (Finset.mem_product.mp hwin_Om).2
  have hu_good2d : u ∈ goodClocks hd1 B Nu stepReq (2 * d) x0 := by
    rcases Finset.mem_biUnion.mp hwin_good with ⟨x0', _, hpu⟩
    rcases Finset.mem_image.mp hpu with ⟨u', hu', heq⟩
    have hx_eq : x0' = x0 := congrArg Prod.fst heq
    have hu_eq : u' = u := congrArg Prod.snd heq
    subst hx_eq hu_eq; exact hu'
  -- Unpack step-by-step prefix membership in goodClocks
  have hprefix_good : ∀ (k : ℕ) (hk : k ≤ 2 * d),
      prefixClock hk u ∈ goodClocks hd1 B Nu stepReq k x0 := by
    intro k hk
    let P : (n : ℕ) → n ≤ 2 * d → Prop := fun n hn =>
      prefixClock hn u ∈ goodClocks hd1 B Nu stepReq n x0
    suffices hdesc : ∀ m_rem : ℕ, ∀ (n : ℕ) (hn : n ≤ 2 * d), 2 * d - n = m_rem → P n hn from
      hdesc (2 * d - k) k hk rfl
    intro m_rem
    induction m_rem with
    | zero =>
      intro n hn hrem
      have hn_eq : n = 2 * d := by omega
      subst hn_eq
      have hpref_id : prefixClock hn u = u := by funext s; rfl
      dsimp only [P]; rwa [hpref_id]
    | succ m_rem ih =>
      intro n hn hrem
      have hn1 : n + 1 ≤ 2 * d := by omega
      have hnext : prefixClock hn1 u ∈ goodClocks hd1 B Nu stepReq (n + 1) x0 :=
        ih (n + 1) hn1 (by omega)
      dsimp only [goodClocks] at hnext
      have hinit := (Finset.mem_filter.mp hnext).2.1
      have heq_pref : (fun s : Fin n => prefixClock hn1 u s.castSucc) = prefixClock hn u := by
        funext s; rfl
      rw [heq_pref] at hinit
      exact hinit
  let st : (k : ℕ) → k ≤ 2 * d → (Fin d → ℕ) :=
    fun k hk => traj hd1 B Nu k x0 (prefixClock hk u)
  have hst_B : ∀ (k : ℕ) (hk : k ≤ 2 * d), st k hk ∈ B :=
    fun k hk => traj_mem hB hNu_pos hdvd k hx0_B (prefixClock_mem hk hu_box)
  have hst_step : ∀ (k : ℕ) (hk1 : k + 1 ≤ 2 * d),
      st (k + 1) hk1 =
        refreshStep B Nu (sweepCoord hd1 k) (st k (by omega)) (u ⟨k, hk1⟩) ∧
      stepReq k (st k (by omega)) (u ⟨k, hk1⟩) ∧
      u ⟨k, hk1⟩ < Nu := by
    intro k hk1
    have hg1 := hprefix_good (k + 1) hk1
    dsimp only [goodClocks] at hg1
    have hreq := (Finset.mem_filter.mp hg1).2.2
    have hinit : (fun s : Fin k => prefixClock hk1 u s.castSucc) =
        prefixClock (by omega : k ≤ 2 * d) u := by funext s; rfl
    have hlast : prefixClock hk1 u (Fin.last k) = u ⟨k, hk1⟩ := rfl
    rw [hinit, hlast] at hreq
    have hu_lt : u ⟨k, hk1⟩ < Nu :=
      Finset.mem_range.mp ((Fintype.mem_piFinset.mp hu_box) ⟨k, hk1⟩)
    refine ⟨?_, hreq, hu_lt⟩
    dsimp only [st, traj]
    rw [hinit, hlast]
  -- Sweep 1 invariant: after k ≤ d steps, coordinates j < k have lam j * st_k j < γ
  have hsweep1 : ∀ (k : ℕ) (hkd : k ≤ d) (j : Fin d), j.1 < k →
      lam j * (st k (by omega) j : ℝ) < γ := by
    intro k
    induction k with
    | zero => intro _ _ hj; omega
    | succ k ih =>
      intro hkd j hj
      have hk1 : k + 1 ≤ 2 * d := by omega
      rcases hst_step k hk1 with ⟨heq_st, hreq, hu_lt⟩
      have hkd_lt : k < d := by omega
      have hsc_val : (sweepCoord hd1 k).1 = k := Nat.mod_eq_of_lt hkd_lt
      by_cases hjk : j.1 = k
      · have hj_eq : j = sweepCoord hd1 k := Fin.ext (by omega)
        subst hj_eq
        dsimp only [stepReq] at hreq
        simp only [hkd_lt, ↓reduceIte] at hreq
        have hU_lt : ((u ⟨k, hk1⟩ : ℝ) / (Nu : ℝ)) < γ / 2 := by
          rw [div_lt_iff₀ hNuR_pos]
          have h1 : (u ⟨k, hk1⟩ : ℝ) < (K1 : ℝ) := by exact_mod_cast hreq
          linarith only [h1, hK1_eq]
        have hC_le1 : normCap lam (sweepCoord hd1 k) (st k (by omega)) ≤ 1 :=
          normCap_le_one hlam_pos _ _
        have hli_lt : lam (sweepCoord hd1 k) < γ := hlam_lt _
        have hU_nn : 0 ≤ ((u ⟨k, hk1⟩ : ℝ) / (Nu : ℝ)) := by positivity
        have hrnd1 := (refreshStep_rounding hB hlam_pos hB_ub hNu_pos (sweepCoord hd1 k)
          (hdvd (sweepCoord hd1 k)) (hst_B k (by omega)) hu_lt).1
        have hS_nn := normSlack_nonneg hB hB_ub (sweepCoord hd1 k) (hst_B k (by omega))
        rw [heq_st]
        nlinarith only [hrnd1, hC_le1, hS_nn, hli_lt, hU_nn, hU_lt, hγ_pos, hγ_lt1]
      · have hj_ne : j ≠ sweepCoord hd1 k := fun h => hjk (by rw [h, hsc_val])
        have hcoord : st (k + 1) hk1 j = st k (by omega) j := by
          rw [heq_st]; unfold refreshStep; rw [Function.update_of_ne hj_ne]
        rw [hcoord]
        exact ih (by omega) j (by omega)
  -- Key arithmetic margin: 5 * d * γ ≤ 1 - t
  have h5dγ_le : 5 * (d : ℝ) * γ ≤ 1 - t := by
    rw [hγ_eq, ht_eq]
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith only [hdR]
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith only [hdR]
    have h1 : 1 - (1 - 1 / (16 * (d : ℝ))) = 1 / (16 * (d : ℝ)) := by ring
    rw [h1]
    have h2 : 5 * (d : ℝ) * (1 / (128 * (d : ℝ) * ((d : ℝ) + 1))) =
        5 / (128 * ((d : ℝ) + 1)) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hd1_pos]
    rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hdR]
  -- Sweep 2 invariant: for 0 ≤ r ≤ d, at step d + r:
  -- j < r has z_j ≤ lam_j * st j ≤ z_j + 5 γ, and j ≥ r has lam_j * st j < γ
  have hsweep2 : ∀ (r : ℕ) (hrd : r ≤ d),
      (∀ j : Fin d, j.1 < r →
        z j ≤ lam j * (st (d + r) (by omega) j : ℝ) ∧
        lam j * (st (d + r) (by omega) j : ℝ) ≤ z j + 5 * γ) ∧
      (∀ j : Fin d, r ≤ j.1 →
        lam j * (st (d + r) (by omega) j : ℝ) < γ) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ hj => by omega, fun j _ => ?_⟩
      simpa using hsweep1 d (le_refl d) j j.2
    | succ r ih =>
      intro hrd
      have hrd_lt : r < d := by omega
      rcases ih (by omega) with ⟨hdone, hrem⟩
      have hk1 : (d + r) + 1 ≤ 2 * d := by omega
      rcases hst_step (d + r) hk1 with ⟨heq_st, hreq, hu_lt⟩
      let ir : Fin d := ⟨r, hrd_lt⟩
      have hsc_ir : sweepCoord hd1 (d + r) = ir := by
        apply Fin.ext
        dsimp only [sweepCoord, ir]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hrd_lt]
      -- Bound capacity C_{ir}(st (d + r)) ≥ z ir + 5 * γ
      have hcap_ge : z ir + 5 * γ ≤ normCap lam ir (st (d + r) (by omega)) := by
        have hpt : ∀ j ∈ Finset.univ.erase ir,
            lam j * ((Function.update (st (d + r) (by omega)) ir 0 j : ℕ) : ℝ) ≤ z j + 5 * γ := by
          intro j hj
          have hj_ne : j ≠ ir := Finset.ne_of_mem_erase hj
          rw [Function.update_of_ne hj_ne]
          by_cases hjlt : j.1 < r
          · exact (hdone j hjlt).2
          · have hjge : r ≤ j.1 := by omega
            have hltγ := hrem j hjge
            have hzj := hz_nn j
            linarith only [hltγ, hzj, hγ_pos]
        have hsum_er : weightR lam (Function.update (st (d + r) (by omega)) ir 0) ≤
            (∑ j : Fin d, z j) - z ir + ((d : ℝ) - 1) * (5 * γ) := by
          unfold weightR
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ir)]
          simp only [Function.update_self, Nat.cast_zero, mul_zero, zero_add]
          calc ∑ j ∈ Finset.univ.erase ir,
                lam j * ((Function.update (st (d + r) (by omega)) ir 0 j : ℕ) : ℝ)
              ≤ ∑ j ∈ Finset.univ.erase ir, (z j + 5 * γ) := Finset.sum_le_sum hpt
            _ = (∑ j ∈ Finset.univ.erase ir, z j) + ((d : ℝ) - 1) * (5 * γ) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const,
                    Finset.card_erase_of_mem (Finset.mem_univ ir), Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
            _ = (∑ j : Fin d, z j) - z ir + ((d : ℝ) - 1) * (5 * γ) := by
                  have := Finset.add_sum_erase Finset.univ z (Finset.mem_univ ir)
                  linarith only [this]
        unfold normCap
        nlinarith only [hsum_er, hz_sum, h5dγ_le]
      -- Slack at step d + r is ≤ γ because (x0, u) ∉ BadSlack
      have hslk_le_γ : normSlack B lam ir (st (d + r) (by omega)) ≤ γ := by
        by_contra hgt
        push Not at hgt
        apply hwin_notbad
        refine Finset.mem_biUnion.mpr ⟨ir, Finset.mem_univ ir, ?_⟩
        refine Finset.mem_filter.mpr ⟨hwin_Om, ?_⟩
        exact hgt
      -- Apply rounding + interval request on coordinate ir
      have hnot_lt_d : ¬ d + r < d := by omega
      dsimp only [stepReq] at hreq
      simp only [hnot_lt_d, ↓reduceIte, hsc_ir, hcap_ge] at hreq
      have hC_pos : 0 < normCap lam ir (st (d + r) (by omega)) := by
        have := hz_nn ir; linarith only [hcap_ge, this, hγ_pos]
      have hUC_lb : z ir + 2 * γ ≤
          ((u ⟨d + r, hk1⟩ : ℝ) / (Nu : ℝ)) * normCap lam ir (st (d + r) (by omega)) :=
        (div_le_iff₀ hC_pos).mp hreq.1
      have hUC_ub : ((u ⟨d + r, hk1⟩ : ℝ) / (Nu : ℝ)) *
          normCap lam ir (st (d + r) (by omega)) ≤ z ir + 3 * γ :=
        (le_div_iff₀ hC_pos).mp hreq.2
      rcases refreshStep_rounding hB hlam_pos hB_ub hNu_pos ir (hdvd ir)
        (hst_B (d + r) (by omega)) hu_lt with ⟨_, hrnd_lb, hrnd_ub⟩
      have hhir_lt : lam ir < γ := hlam_lt ir
      have hst_congr : ∀ {k1 k2 : ℕ} (h1 : k1 ≤ 2 * d) (h2 : k2 ≤ 2 * d),
          k1 = k2 → st k1 h1 = st k2 h2 := by
        intro k1 k2 h1 h2 hk; subst hk; rfl
      have hst_eq' : st (d + (r + 1)) (by omega) =
          refreshStep B Nu ir (st (d + r) (by omega)) (u ⟨d + r, hk1⟩) := by
        rw [hst_congr (by omega) hk1 (by omega : d + (r + 1) = (d + r) + 1), heq_st, hsc_ir]
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · by_cases hjr : j.1 = r
        · have hj_eq : j = ir := Fin.ext hjr
          subst hj_eq
          rw [hst_eq']
          exact ⟨by linarith only [hrnd_lb, hUC_lb, hhir_lt, hslk_le_γ],
                 by linarith only [hrnd_ub, hUC_ub, hhir_lt, hγ_pos]⟩
        · have hj_ne : j ≠ ir := fun h => hjr (congrArg Fin.val h)
          have hcoord : st (d + (r + 1)) (by omega) j = st (d + r) (by omega) j := by
            rw [hst_eq']; unfold refreshStep; rw [Function.update_of_ne hj_ne]
          rw [hcoord]
          exact hdone j (by omega)
      · have hj_ne : j ≠ ir := by
          intro h
          have hval : j.1 = r := congrArg Fin.val h
          omega
        have hcoord : st (d + (r + 1)) (by omega) j = st (d + r) (by omega) j := by
          rw [hst_eq']; unfold refreshStep; rw [Function.update_of_ne hj_ne]
        rw [hcoord]
        exact hrem j (by omega)
  -- Conclude at r = d: x* = st (d + d) ∈ B dominates y coordinatewise
  have hfinal := (hsweep2 d (le_refl d)).1
  let xstar := st (d + d) (by omega)
  have hxstar_B : xstar ∈ B := hst_B (d + d) (by omega)
  refine hB.2 xstar hxstar_B y (fun j => ?_)
  have hdom := (hfinal j j.2).1
  dsimp only [z] at hdom
  have hlj : 0 < lam j := hlam_pos j
  have hleR : (y j : ℝ) ≤ (xstar j : ℝ) := by
    change lam j * (y j : ℝ) ≤ lam j * (xstar j : ℝ) at hdom
    nlinarith only [hdom, hlj]
  exact_mod_cast hleR


end WilfDensityGap.Internal
