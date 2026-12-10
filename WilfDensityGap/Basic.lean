module

public import WilfDensityGap.ChallengeDefs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Nonneg.Floor
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators
open Classical

namespace WilfDensityGap.Internal

open WilfDensityGap (IsNumericalSemigroup IsMinimalGen)

/-!
# Section 1: Genuine Numerical Semigroups, Invariants, and Minimal Generators

A numerical semigroup is an additive submonoid `S : AddSubmonoid ℕ` whose complement in `ℕ`
is finite. We formalize its conductor `c(S)`, left element count `n(S) = |S ∩ [0, c(S))|`,
multiplicity `m(S)`, unique minimal generating set `minGens S`, and embedding dimension `e(S)`.
-/

theorem isNumericalSemigroup_iff_eventually_mem (S : AddSubmonoid ℕ) :
    IsNumericalSemigroup S ↔ ∃ K : ℕ, ∀ x : ℕ, K ≤ x → x ∈ S := by
  constructor
  · intro hS
    refine ⟨hS.toFinset.sup id + 1, ?_⟩
    intro x hx
    by_contra hxS
    have hmem : x ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨Set.mem_univ x, hxS⟩
    have hle : x ≤ hS.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  · rintro ⟨K, hK⟩
    refine (Set.finite_lt_nat K).subset ?_
    intro x hx
    have hxnot : x ∉ S := hx.2
    change x < K
    by_contra hge
    exact hxnot (hK x (Nat.le_of_not_lt hge))

/-- The conductor `c(S)`: the least `c : ℕ` such that every `x ≥ c` belongs to `S`. -/
noncomputable def conductor (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  Nat.find ((isNumericalSemigroup_iff_eventually_mem S).mp hS)

theorem mem_of_conductor_le (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {x : ℕ} (hx : conductor S hS ≤ x) : x ∈ S :=
  Nat.find_spec ((isNumericalSemigroup_iff_eventually_mem S).mp hS) x hx

theorem conductor_le_of_forall_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {K : ℕ} (hK : ∀ x : ℕ, K ≤ x → x ∈ S) : conductor S hS ≤ K :=
  Nat.find_min' ((isNumericalSemigroup_iff_eventually_mem S).mp hS) hK

theorem conductor_sub_one_not_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) : conductor S hS - 1 ∉ S := by
  intro hmem
  have hlt : conductor S hS - 1 < conductor S hS := Nat.sub_lt hc Nat.one_pos
  have hnot := Nat.find_min ((isNumericalSemigroup_iff_eventually_mem S).mp hS) hlt
  apply hnot
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hgt
  · exact hmem
  · exact mem_of_conductor_le S hS (by omega)

theorem conductor_eq_zero_iff (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    conductor S hS = 0 ↔ ∀ x : ℕ, x ∈ S := by
  constructor
  · intro hc x
    exact mem_of_conductor_le S hS (by omega)
  · intro hall
    have hle : conductor S hS ≤ 0 := conductor_le_of_forall_mem S hS (fun x _ => hall x)
    omega

/-- The finite set of left (sporadic) elements `S ∩ [0, c(S))`. -/
noncomputable def leftElements (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : Finset ℕ :=
  (Finset.range (conductor S hS)).filter (· ∈ S)

/-- `n(S) = |S ∩ [0, c(S))|`, the number of elements of `S` strictly below the conductor. -/
noncomputable def leftCount (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  (leftElements S hS).card

theorem leftCount_le_conductor (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    leftCount S hS ≤ conductor S hS := by
  unfold leftCount leftElements
  calc ((Finset.range (conductor S hS)).filter (· ∈ S)).card
      ≤ (Finset.range (conductor S hS)).card := Finset.card_filter_le _ _
    _ = conductor S hS := Finset.card_range _

theorem leftCount_pos_of_conductor_pos (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) : 0 < leftCount S hS := by
  refine Finset.card_pos.mpr ⟨0, ?_⟩
  simp [leftElements, hc, S.zero_mem]

theorem exists_pos_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    ∃ x : ℕ, 0 < x ∧ x ∈ S :=
  ⟨max 1 (conductor S hS), by positivity, mem_of_conductor_le S hS (le_max_right _ _)⟩

/-- The multiplicity `m(S)`: the least positive element of `S`. -/
noncomputable def multiplicity (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  Nat.find (exists_pos_mem S hS)

theorem multiplicity_pos (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    0 < multiplicity S hS :=
  (Nat.find_spec (exists_pos_mem S hS)).1

theorem multiplicity_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    multiplicity S hS ∈ S :=
  (Nat.find_spec (exists_pos_mem S hS)).2

theorem multiplicity_le_of_pos_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {x : ℕ} (hx0 : 0 < x) (hxS : x ∈ S) : multiplicity S hS ≤ x :=
  Nat.find_min' (exists_pos_mem S hS) ⟨hx0, hxS⟩

theorem multiplicity_eq_one_iff_conductor_eq_zero (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) :
    multiplicity S hS = 1 ↔ conductor S hS = 0 := by
  constructor
  · intro hm
    rw [conductor_eq_zero_iff]
    intro x
    have h1 : 1 ∈ S := hm ▸ multiplicity_mem S hS
    simpa using S.nsmul_mem h1 x
  · intro hc
    have h1 : 1 ∈ S := ((conductor_eq_zero_iff S hS).mp hc) 1
    have hle : multiplicity S hS ≤ 1 := multiplicity_le_of_pos_mem S hS Nat.one_pos h1
    have hpos : 0 < multiplicity S hS := multiplicity_pos S hS
    omega

theorem conductor_ge_multiplicity (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) : multiplicity S hS ≤ conductor S hS :=
  multiplicity_le_of_pos_mem S hS hc (mem_of_conductor_le S hS (le_refl _))

/-- Multiples of `m(S)` below `c(S)` always force `c(S) ≤ m(S) * n(S)`. -/
theorem conductor_le_multiplicity_mul_leftCount (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) :
    conductor S hS ≤ multiplicity S hS * leftCount S hS := by
  set c := conductor S hS
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · simp [hc0]
  · let q := (c - 1) / m
    let img := (Finset.range (q + 1)).image (fun k => k * m)
    have hsub : img ⊆ leftElements S hS := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hkle : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkm : k * m ≤ c - 1 := by
        calc k * m ≤ q * m := Nat.mul_le_mul_right m hkle
          _ = ((c - 1) / m) * m := rfl
          _ ≤ c - 1 := Nat.div_mul_le_self (c - 1) m
      have hlt : k * m < c := Nat.lt_of_le_of_lt hkm (Nat.sub_lt hcpos Nat.one_pos)
      have hmem : k * m ∈ S := by
        simpa [smul_eq_mul] using S.nsmul_mem (multiplicity_mem S hS) k
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hmem⟩
    have hinj : Set.InjOn (fun k : ℕ => k * m) (Finset.range (q + 1)) := by
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hm hab
    have hcard : q + 1 ≤ leftCount S hS := by
      calc q + 1 = (Finset.range (q + 1)).card := (Finset.card_range _).symm
        _ = img.card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (leftElements S hS).card := Finset.card_le_card hsub
        _ = leftCount S hS := rfl
    have hdiv : c - 1 < m * (q + 1) := by
      have h1 : m * q + (c - 1) % m = c - 1 := Nat.div_add_mod (c - 1) m
      have h2 : (c - 1) % m < m := Nat.mod_lt (c - 1) hm
      linarith
    have hcle : c ≤ m * (q + 1) := by omega
    exact le_trans hcle (Nat.mul_le_mul_left m hcard)

theorem isMinimalGen_lt_bound (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) {x : ℕ} (hx : IsMinimalGen S x) :
    x < conductor S hS + multiplicity S hS + 1 := by
  by_contra hge
  have hm_pos : 0 < multiplicity S hS := multiplicity_pos S hS
  have hm_mem : multiplicity S hS ∈ S := multiplicity_mem S hS
  have hdiff_ge : conductor S hS ≤ x - multiplicity S hS := by omega
  have hdiff_pos : 0 < x - multiplicity S hS := by omega
  have hdiff_mem : x - multiplicity S hS ∈ S := mem_of_conductor_le S hS hdiff_ge
  exact hx.2.2 (x - multiplicity S hS) (multiplicity S hS) hdiff_mem hm_mem hdiff_pos hm_pos
    (by omega)

/-- The unique finite minimal generating set of a numerical semigroup `S`. -/
noncomputable def minGens (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : Finset ℕ :=
  (Finset.range (conductor S hS + multiplicity S hS + 1)).filter (IsMinimalGen S)

theorem mem_minGens_iff (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) {x : ℕ} :
    x ∈ minGens S hS ↔ IsMinimalGen S x := by
  unfold minGens
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨isMinimalGen_lt_bound S hS h, h⟩⟩

/-- The minimal generators generate `S` as an `AddSubmonoid ℕ`. -/
theorem closure_minGens (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    AddSubmonoid.closure (minGens S hS : Set ℕ) = S := by
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    intro x hx
    have hx' : x ∈ minGens S hS := hx
    exact ((mem_minGens_iff S hS).mp hx').2.1
  · intro x hxS
    induction x using Nat.strong_induction_on with
    | h x ih =>
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · exact (AddSubmonoid.closure _).zero_mem
      · by_cases hmin : IsMinimalGen S x
        · exact AddSubmonoid.subset_closure ((mem_minGens_iff S hS).mpr hmin)
        · unfold IsMinimalGen at hmin
          push Not at hmin
          rcases hmin hxpos hxS with ⟨a, b, haS, hbS, hapos, hbpos, hsum⟩
          rw [hsum]
          exact (AddSubmonoid.closure _).add_mem (ih a (by omega) haS) (ih b (by omega) hbS)

/-- Uniqueness/minimality: every generating set `G` of `S` contains `minGens S hS`. -/
theorem minGens_subset_of_closure_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {G : Set ℕ} (hG : AddSubmonoid.closure G = S) :
    (minGens S hS : Set ℕ) ⊆ G := by
  intro x hx
  have hxmin : IsMinimalGen S x := (mem_minGens_iff S hS).mp hx
  have hx0pos : 0 < x := hxmin.1
  have hxcl : x ∈ AddSubmonoid.closure G := hG.symm ▸ hxmin.2.1
  have hprop : ∀ y ∈ AddSubmonoid.closure G, y = 0 ∨ y ∈ G ∨
      ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ 0 < a ∧ 0 < b ∧ y = a + b := by
    intro y hy
    refine AddSubmonoid.closure_induction
      (fun g hg => Or.inr (Or.inl hg))
      (Or.inl rfl)
      (fun u v hu hv ihu ihv => ?_) hy
    have huS : u ∈ S := hG ▸ hu
    have hvS : v ∈ S := hG ▸ hv
    rcases Nat.eq_zero_or_pos u with rfl | hupos
    · simpa using ihv
    · rcases Nat.eq_zero_or_pos v with rfl | hvpos
      · simpa using ihu
      · exact Or.inr (Or.inr ⟨u, v, huS, hvS, hupos, hvpos, rfl⟩)
  rcases hprop x hxcl with hx0 | hxG | ⟨a, b, haS, hbS, hapos, hbpos, hsum⟩
  · omega
  · exact hxG
  · exact False.elim (hxmin.2.2 a b haS hbS hapos hbpos hsum)

theorem multiplicity_mem_minGens (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    multiplicity S hS ∈ minGens S hS := by
  rw [mem_minGens_iff]
  refine ⟨multiplicity_pos S hS, multiplicity_mem S hS, ?_⟩
  intro a b haS hbS hapos hbpos hsum
  have ha := multiplicity_le_of_pos_mem S hS hapos haS
  have hb := multiplicity_le_of_pos_mem S hS hbpos hbS
  omega

/-- Embedding dimension `e(S) = |minGens S|`, the cardinality of the unique minimal
generating set of `S`. -/
noncomputable def embeddingDim (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  (minGens S hS).card

theorem one_le_embeddingDim (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    1 ≤ embeddingDim S hS :=
  Finset.card_pos.mpr ⟨multiplicity S hS, multiplicity_mem_minGens S hS⟩

/-- Distinct minimal generators of `S` live in distinct residue classes modulo `m(S)`. -/
theorem minGens_mod_multiplicity_injOn (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    Set.InjOn (fun g => g % multiplicity S hS) (minGens S hS : Set ℕ) := by
  have haux : ∀ {x y : ℕ}, x ∈ minGens S hS → y ∈ minGens S hS →
      x % multiplicity S hS = y % multiplicity S hS → x < y → False := by
    intro x y hx hy hmod hlt
    have hxmin : IsMinimalGen S x := (mem_minGens_iff S hS).mp hx
    have hymin : IsMinimalGen S y := (mem_minGens_iff S hS).mp hy
    set m := multiplicity S hS
    have hmpos : 0 < m := multiplicity_pos S hS
    have hmmem : m ∈ S := multiplicity_mem S hS
    have hqx : m * (x / m) + x % m = x := Nat.div_add_mod x m
    have hqy : m * (y / m) + y % m = y := Nat.div_add_mod y m
    have hqlt : x / m < y / m := by
      by_contra hge
      have h1 : m * (y / m) ≤ m * (x / m) := Nat.mul_le_mul_left m (Nat.le_of_not_lt hge)
      omega
    let k := y / m - x / m
    have hkpos : 0 < k := by omega
    have hy_eq : y = x + m * k := by
      have : m * k = m * (y / m) - m * (x / m) := Nat.mul_sub_left_distrib m (y / m) (x / m)
      have hle : m * (x / m) ≤ m * (y / m) := Nat.mul_le_mul_left m (Nat.le_of_lt hqlt)
      omega
    have hkm_pos : 0 < m * k := Nat.mul_pos hmpos hkpos
    have hkm_mem : m * k ∈ S := by
      simpa [smul_eq_mul, mul_comm] using S.nsmul_mem hmmem k
    exact hymin.2.2 x (m * k) hxmin.2.1 hkm_mem hxmin.1 hkm_pos hy_eq
  intro x hx y hy hmod
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact False.elim (haux hx hy hmod hlt)
  · rfl
  · exact False.elim (haux hy hx hmod.symm hgt)

theorem embeddingDim_le_multiplicity (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    embeddingDim S hS ≤ multiplicity S hS := by
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  have hsub : (minGens S hS).image (fun g => g % m) ⊆ Finset.range m := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨g, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt g hm)
  calc embeddingDim S hS
      = (minGens S hS).card := rfl
    _ = ((minGens S hS).image (fun g => g % m)).card :=
        (Finset.card_image_of_injOn (minGens_mod_multiplicity_injOn S hS)).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
    _ = m := Finset.card_range m

theorem embeddingDim_eq_one_iff_conductor_eq_zero (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) :
    embeddingDim S hS = 1 ↔ conductor S hS = 0 := by
  constructor
  · intro he
    have hm_mem : multiplicity S hS ∈ minGens S hS := multiplicity_mem_minGens S hS
    have hsing : minGens S hS = {multiplicity S hS} := by
      rcases Finset.card_eq_one.mp he with ⟨a, ha⟩
      rw [ha] at hm_mem ⊢
      simp only [Finset.mem_singleton] at hm_mem
      rw [hm_mem]
    have hcl : AddSubmonoid.closure ({multiplicity S hS} : Set ℕ) = S := by
      simpa [hsing] using closure_minGens S hS
    set m := multiplicity S hS
    by_contra hcne
    have hcpos : 0 < conductor S hS := Nat.pos_of_ne_zero hcne
    have hmgt1 : 1 < m := by
      have := multiplicity_pos S hS
      have hne1 : m ≠ 1 := fun h1 =>
        hcne ((multiplicity_eq_one_iff_conductor_eq_zero S hS).mp h1)
      omega
    have hmem : m * conductor S hS + 1 ∈ S :=
      mem_of_conductor_le S hS (by nlinarith)
    have hdiv_all : ∀ y ∈ AddSubmonoid.closure ({m} : Set ℕ), m ∣ y := by
      intro y hy
      refine AddSubmonoid.closure_induction
        (fun g hg => by simp only [Set.mem_singleton_iff] at hg; rw [hg])
        (Nat.dvd_zero m)
        (fun u v _ _ hu hv => Nat.dvd_add hu hv) hy
    have hdvd : m ∣ (m * conductor S hS + 1) := hdiv_all _ (hcl.symm ▸ hmem)
    have hdvd1 : m ∣ 1 := (Nat.dvd_add_right ⟨conductor S hS, rfl⟩).mp hdvd
    have hle1 : m ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd1
    omega
  · intro hc
    have hm1 : multiplicity S hS = 1 :=
      (multiplicity_eq_one_iff_conductor_eq_zero S hS).mpr hc
    have h1 := one_le_embeddingDim S hS
    have h2 := embeddingDim_le_multiplicity S hS
    omega

theorem wilf_of_multiplicity_eq_embeddingDim (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (hme : multiplicity S hS = embeddingDim S hS) :
    conductor S hS ≤ embeddingDim S hS * leftCount S hS := by
  rw [← hme]
  exact conductor_le_multiplicity_mul_leftCount S hS

/-- Standard interval semigroup `⟨m, m+1, ..., m+e-1⟩` witnessing embedding dimension `e`
and multiplicity `m` whenever `2 ≤ e ≤ m`. -/
def intervalSemigroup (m e : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (Finset.Ico m (m + e) : Set ℕ)

theorem intervalSemigroup_isNumerical (m e : ℕ) (he : 2 ≤ e) (hme : e ≤ m) :
    IsNumericalSemigroup (intervalSemigroup m e) := by
  rw [isNumericalSemigroup_iff_eventually_mem]
  refine ⟨m * m, fun x hx => ?_⟩
  have hmpos : 0 < m := by omega
  have hm_mem : m ∈ intervalSemigroup m e :=
    AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨le_refl m, by omega⟩))
  have hm1_mem : m + 1 ∈ intervalSemigroup m e :=
    AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  let r := x % m
  have hrlt : r < m := Nat.mod_lt x hmpos
  have hrle : r * (m + 1) ≤ x := by
    have : r ≤ m - 1 := by omega
    have h1 : r * (m + 1) ≤ (m - 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) this
    have h2 : (m - 1) * (m + 1) ≤ m * m := by
      rcases m with _ | m'
      · omega
      · simp only [Nat.add_sub_cancel]
        nlinarith
    omega
  have hdvd : m ∣ (x - r * (m + 1)) := by
    have hmod : x = m * (x / m) + r := (Nat.div_add_mod x m).symm
    have hq : r ≤ x / m := by
      by_contra hlt
      have h1 : x / m + 1 ≤ r := by omega
      have h2 : x < m * (x / m + 1) := by
        have : m * (x / m + 1) = m * (x / m) + m := by ring
        omega
      have h3 : m * (x / m + 1) ≤ m * r := Nat.mul_le_mul_left m h1
      have h4 : m * r ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
      have h5 : m * (m - 1) < m * m := by
        rcases m with _ | m'
        · omega
        · simp only [Nat.add_sub_cancel]; nlinarith
      omega
    refine ⟨x / m - r, ?_⟩
    have : m * (x / m - r) + r * (m + 1) = m * (x / m) + r := by
      rw [Nat.mul_sub_left_distrib]
      have hrm : m * r ≤ m * (x / m) := Nat.mul_le_mul_left m hq
      have : r * (m + 1) = m * r + r := by ring
      omega
    omega
  rcases hdvd with ⟨k, hk⟩
  have hx_eq : x = k * m + r * (m + 1) := by
    have : m * k = k * m := mul_comm m k
    omega
  rw [hx_eq]
  exact (intervalSemigroup m e).add_mem
    (by simpa [smul_eq_mul] using (intervalSemigroup m e).nsmul_mem hm_mem k)
    (by simpa [smul_eq_mul] using (intervalSemigroup m e).nsmul_mem hm1_mem r)

theorem intervalSemigroup_structure (m e : ℕ) (_he : 2 ≤ e) (_hme : e ≤ m) :
    ∀ x ∈ intervalSemigroup m e,
      x = 0 ∨ (m ≤ x ∧ (x < 2 * m → x ∈ Finset.Ico m (m + e))) := by
  intro x hx
  refine AddSubmonoid.closure_induction
    (fun g hg => ?_)
    (Or.inl rfl)
    (fun u v _ _ ihu ihv => ?_) hx
  · have hg' : g ∈ Finset.Ico m (m + e) := hg
    exact Or.inr ⟨(Finset.mem_Ico.mp hg').1, fun _ => hg'⟩
  · rcases ihu with rfl | ⟨hum, hu2⟩
    · simpa using ihv
    · rcases ihv with rfl | ⟨hvm, _⟩
      · rw [add_zero]; exact Or.inr ⟨hum, hu2⟩
      · exact Or.inr ⟨by omega, fun hlt => by omega⟩

theorem intervalSemigroup_multiplicity_and_embeddingDim (m e : ℕ) (he : 2 ≤ e) (hme : e ≤ m) :
    let hS := intervalSemigroup_isNumerical m e he hme
    multiplicity (intervalSemigroup m e) hS = m ∧
    embeddingDim (intervalSemigroup m e) hS = e := by
  intro hS
  have hmpos : 0 < m := by omega
  have hm_mem : m ∈ intervalSemigroup m e :=
    AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨le_refl m, by omega⟩))
  have hmult : multiplicity (intervalSemigroup m e) hS = m := by
    apply le_antisymm
    · exact multiplicity_le_of_pos_mem _ hS hmpos hm_mem
    · have hmp := multiplicity_pos _ hS
      have hmm := multiplicity_mem _ hS
      rcases intervalSemigroup_structure m e he hme _ hmm with h0 | ⟨hle, _⟩
      · omega
      · exact hle
  have hgens : minGens (intervalSemigroup m e) hS = Finset.Ico m (m + e) := by
    apply Finset.ext
    intro g
    rw [mem_minGens_iff]
    constructor
    · intro hgmin
      have hsub := minGens_subset_of_closure_eq (intervalSemigroup m e) hS
        (G := (Finset.Ico m (m + e) : Set ℕ)) rfl
      exact hsub ((mem_minGens_iff _ hS).mpr hgmin)
    · intro hgIco
      have hbounds := Finset.mem_Ico.mp hgIco
      refine ⟨by omega, AddSubmonoid.subset_closure hgIco, ?_⟩
      intro a b haS hbS hapos hbpos hsum
      rcases intervalSemigroup_structure m e he hme a haS with rfl | ⟨ham, _⟩
      · omega
      · rcases intervalSemigroup_structure m e he hme b hbS with rfl | ⟨hbm, _⟩
        · omega
        · omega
  exact ⟨hmult, by simp [embeddingDim, hgens]⟩


/-!
## Bridge equalities with the proof-free definitions in `WilfDensityGap`
-/

theorem conductor_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    WilfDensityGap.conductor S = conductor S hS := by
  unfold WilfDensityGap.conductor
  apply le_antisymm
  · exact Nat.sInf_le (fun x hx => mem_of_conductor_le S hS hx)
  · refine le_csInf ⟨conductor S hS, fun x hx => mem_of_conductor_le S hS hx⟩ ?_
    intro K hK
    exact conductor_le_of_forall_mem S hS hK

theorem leftCount_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    WilfDensityGap.leftCount S = leftCount S hS := by
  unfold WilfDensityGap.leftCount leftCount
  have hset : {x : ℕ | x < WilfDensityGap.conductor S ∧ x ∈ S} =
      ((leftElements S hS : Finset ℕ) : Set ℕ) := by
    ext x
    simp [leftElements, conductor_eq S hS]
  rw [hset, Set.ncard_coe_finset]

theorem multiplicity_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    WilfDensityGap.multiplicity S = multiplicity S hS := by
  unfold WilfDensityGap.multiplicity
  apply le_antisymm
  · exact Nat.sInf_le ⟨multiplicity_pos S hS, multiplicity_mem S hS⟩
  · refine le_csInf ⟨multiplicity S hS, multiplicity_pos S hS, multiplicity_mem S hS⟩ ?_
    intro x hx
    exact multiplicity_le_of_pos_mem S hS hx.1 hx.2

theorem embeddingDim_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    WilfDensityGap.embeddingDim S = embeddingDim S hS := by
  unfold WilfDensityGap.embeddingDim embeddingDim
  have hset : {x : ℕ | IsMinimalGen S x} = ((minGens S hS : Finset ℕ) : Set ℕ) := by
    ext x
    simp [mem_minGens_iff S hS]
  rw [hset, Set.ncard_coe_finset]

end WilfDensityGap.Internal
