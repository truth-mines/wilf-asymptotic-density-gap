module

public import WilfDensityGap.Basic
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
# Section 2: Apéry Representatives, Genus Formula, Dimension 2, and Fiber Involution
-/

theorem exists_mem_mod_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (r : ℕ) :
    ∃ x : ℕ, x ∈ S ∧ x % multiplicity S hS = r % multiplicity S hS := by
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  refine ⟨m * conductor S hS + r % m, ?_, ?_⟩
  · apply mem_of_conductor_le S hS
    have : 1 * conductor S hS ≤ m * conductor S hS :=
      Nat.mul_le_mul_right (conductor S hS) hm
    omega
  · rw [Nat.mul_add_mod, Nat.mod_mod]

/-- The Apéry representative `a_r` of `S` in residue class `r mod m(S)`:
the least element of `S` congruent to `r` modulo `m(S)`. -/
noncomputable def apery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (r : ℕ) : ℕ :=
  Nat.find (exists_mem_mod_eq S hS r)

theorem apery_mem (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (r : ℕ) :
    apery S hS r ∈ S :=
  (Nat.find_spec (exists_mem_mod_eq S hS r)).1

theorem apery_mod_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (r : ℕ) :
    apery S hS r % multiplicity S hS = r % multiplicity S hS :=
  (Nat.find_spec (exists_mem_mod_eq S hS r)).2

theorem apery_mod (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) {r : ℕ}
    (hr : r < multiplicity S hS) : apery S hS r % multiplicity S hS = r := by
  rw [apery_mod_eq, Nat.mod_eq_of_lt hr]

theorem apery_le_of_mem_mod (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) {r x : ℕ}
    (hx : x ∈ S) (hmod : x % multiplicity S hS = r % multiplicity S hS) :
    apery S hS r ≤ x :=
  Nat.find_min' (exists_mem_mod_eq S hS r) ⟨hx, hmod⟩

theorem apery_zero (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    apery S hS 0 = 0 := by
  have hle := apery_le_of_mem_mod S hS (r := 0) (x := 0) S.zero_mem rfl
  omega

theorem mem_iff_apery_le (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) (x : ℕ) :
    x ∈ S ↔ apery S hS (x % multiplicity S hS) ≤ x := by
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  constructor
  · intro hx
    exact apery_le_of_mem_mod S hS hx (Nat.mod_mod x m).symm
  · intro hle
    set a := apery S hS (x % m)
    have hamod : a % m = x % m := apery_mod S hS (Nat.mod_lt x hm)
    have hqa : m * (a / m) + a % m = a := Nat.div_add_mod a m
    have hqx : m * (x / m) + x % m = x := Nat.div_add_mod x m
    have hqle : a / m ≤ x / m := by
      by_contra hgt
      have : x / m + 1 ≤ a / m := by omega
      have h1 : m * (x / m + 1) ≤ m * (a / m) := Nat.mul_le_mul_left m this
      have h2 : m * (x / m + 1) = m * (x / m) + m := by ring
      omega
    let k := x / m - a / m
    have hx_eq : x = a + k * m := by
      have : m * k = m * (x / m) - m * (a / m) := Nat.mul_sub_left_distrib m (x / m) (a / m)
      have hmul_le : m * (a / m) ≤ m * (x / m) := Nat.mul_le_mul_left m hqle
      have hcomm : m * k = k * m := mul_comm m k
      omega
    rw [hx_eq]
    exact S.add_mem (apery_mem S hS (x % m))
      (by simpa [smul_eq_mul] using S.nsmul_mem (multiplicity_mem S hS) k)

/-- `β(S) = max_{0 ≤ r < m(S)} a_r`, the largest Apéry representative of `S`. -/
noncomputable def maxApery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) : ℕ :=
  (Finset.range (multiplicity S hS)).sup (apery S hS)

theorem apery_le_maxApery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) {r : ℕ}
    (hr : r < multiplicity S hS) : apery S hS r ≤ maxApery S hS :=
  Finset.le_sup (f := apery S hS) (Finset.mem_range.mpr hr)

theorem exists_apery_eq_maxApery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    ∃ r < multiplicity S hS, apery S hS r = maxApery S hS := by
  have hne : (Finset.range (multiplicity S hS)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (multiplicity_pos S hS)⟩
  have hsup : maxApery S hS = (Finset.range (multiplicity S hS)).sup' hne (apery S hS) := by
    unfold maxApery
    exact (Finset.sup'_eq_sup hne (apery S hS)).symm
  rcases Finset.exists_mem_eq_sup' hne (apery S hS) with ⟨r, hr, heq⟩
  exact ⟨r, Finset.mem_range.mp hr, by rw [hsup, heq]⟩

/-- When `c(S) > 0`, the largest Apéry representative satisfies `β = c + m - 1`. -/
theorem maxApery_eq (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) :
    maxApery S hS = conductor S hS + multiplicity S hS - 1 := by
  set c := conductor S hS
  set m := multiplicity S hS
  have hm : 0 < m := multiplicity_pos S hS
  apply le_antisymm
  · unfold maxApery
    apply Finset.sup_le
    intro r hr
    have hrlt : r < m := Finset.mem_range.mp hr
    by_contra hgt
    have hge : c + m ≤ apery S hS r := by omega
    have hsub_ge : c ≤ apery S hS r - m := by omega
    have hsub_mem : apery S hS r - m ∈ S := mem_of_conductor_le S hS hsub_ge
    have hsub_mod : (apery S hS r - m) % m = r % m := by
      have ha_eq : apery S hS r = (apery S hS r - m) + m := by omega
      have h1 : apery S hS r % m = ((apery S hS r - m) + m) % m := by rw [← ha_eq]
      rw [Nat.add_mod_right] at h1
      rw [← h1, apery_mod S hS hrlt, Nat.mod_eq_of_lt hrlt]
    have hmin := apery_le_of_mem_mod S hS hsub_mem hsub_mod
    omega
  · let r0 := (c - 1) % m
    have hr0 : r0 < m := Nat.mod_lt (c - 1) hm
    have hnot : c - 1 ∉ S := conductor_sub_one_not_mem S hS hc
    have hgt : c - 1 < apery S hS r0 := by
      by_contra hle
      exact hnot ((mem_iff_apery_le S hS (c - 1)).mpr (Nat.le_of_not_lt hle))
    have hamod : apery S hS r0 % m = r0 := apery_mod S hS hr0
    have hqa : m * (apery S hS r0 / m) + r0 = apery S hS r0 := by
      simpa [hamod] using Nat.div_add_mod (apery S hS r0) m
    have hqc : m * ((c - 1) / m) + r0 = c - 1 := Nat.div_add_mod (c - 1) m
    have hqgt : (c - 1) / m < apery S hS r0 / m := by
      by_contra hqle
      have : m * (apery S hS r0 / m) ≤ m * ((c - 1) / m) :=
        Nat.mul_le_mul_left m (Nat.le_of_not_lt hqle)
      omega
    have hge : c + m - 1 ≤ apery S hS r0 := by
      have : (c - 1) / m + 1 ≤ apery S hS r0 / m := hqgt
      have hmul : m * ((c - 1) / m + 1) ≤ m * (apery S hS r0 / m) :=
        Nat.mul_le_mul_left m this
      have hexp : m * ((c - 1) / m + 1) = m * ((c - 1) / m) + m := by ring
      omega
    exact le_trans hge (apery_le_maxApery S hS hr0)

/-- Exact Selmer–Apéry genus identity:
`2 * ∑_{r=0}^{m-1} a_r = 2 * m * (c - n) + m * (m - 1)`. -/
theorem two_mul_sum_apery (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S) :
    2 * ∑ r ∈ Finset.range (multiplicity S hS), apery S hS r =
      2 * multiplicity S hS * (conductor S hS - leftCount S hS) +
        multiplicity S hS * (multiplicity S hS - 1) := by
  set c := conductor S hS
  set m := multiplicity S hS
  set n := leftCount S hS
  have hm : 0 < m := multiplicity_pos S hS
  let gaps := (Finset.range c).filter (· ∉ S)
  have hgaps_card : gaps.card = c - n := by
    have hpart : ((Finset.range c).filter (· ∈ S)).card +
        ((Finset.range c).filter (· ∉ S)).card = (Finset.range c).card :=
      Finset.card_filter_add_card_filter_not (s := Finset.range c) (p := (· ∈ S))
    rw [Finset.card_range] at hpart
    have hn_eq : ((Finset.range c).filter (· ∈ S)).card = n := rfl
    have hg_eq : ((Finset.range c).filter (· ∉ S)).card = gaps.card := rfl
    omega
  let sig := (Finset.range m).sigma (fun r => Finset.range (apery S hS r / m))
  have hbij : sig.card = gaps.card := by
    refine Finset.card_bij (fun p _ => m * p.2 + p.1) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hr, hj⟩
      have hrlt : p.1 < m := Finset.mem_range.mp hr
      have hjlt : p.2 < apery S hS p.1 / m := Finset.mem_range.mp hj
      have hmod : (m * p.2 + p.1) % m = p.1 := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
      have hamod : apery S hS p.1 % m = p.1 := apery_mod S hS hrlt
      have haeq : m * (apery S hS p.1 / m) + p.1 = apery S hS p.1 := by
        simpa [hamod] using Nat.div_add_mod (apery S hS p.1) m
      have hlt_a : m * p.2 + p.1 < apery S hS p.1 := by
        have h1 : p.2 + 1 ≤ apery S hS p.1 / m := hjlt
        have h2 : m * (p.2 + 1) ≤ m * (apery S hS p.1 / m) := Nat.mul_le_mul_left m h1
        have h3 : m * (p.2 + 1) = m * p.2 + m := by ring
        omega
      have hnotS : m * p.2 + p.1 ∉ S := by
        intro hmem
        have := (mem_iff_apery_le S hS (m * p.2 + p.1)).mp hmem
        rw [hmod] at this
        omega
      have hlt_c : m * p.2 + p.1 < c := by
        by_contra hgec
        exact hnotS (mem_of_conductor_le S hS (Nat.le_of_not_lt hgec))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_c, hnotS⟩
    · intro p1 hp1 p2 hp2 heq
      rcases Finset.mem_sigma.mp hp1 with ⟨hr1, _⟩
      rcases Finset.mem_sigma.mp hp2 with ⟨hr2, _⟩
      have hr1lt : p1.1 < m := Finset.mem_range.mp hr1
      have hr2lt : p2.1 < m := Finset.mem_range.mp hr2
      have hfst : p1.1 = p2.1 := by
        have h1 : (m * p1.2 + p1.1) % m = p1.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr1lt]
        have h2 : (m * p2.2 + p2.1) % m = p2.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr2lt]
        rw [← h1, heq, h2]
      have hsnd : p1.2 = p2.2 := by
        rw [hfst] at heq
        have : m * p1.2 = m * p2.2 := Nat.add_right_cancel heq
        exact Nat.eq_of_mul_eq_mul_left hm this
      cases p1; cases p2
      simp only [Sigma.mk.inj_iff] at hfst hsnd ⊢
      exact ⟨hfst, hsnd.recOn (by rfl)⟩
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hxnot⟩
      let r := x % m
      let j := x / m
      have hrlt : r < m := Nat.mod_lt x hm
      have hxeq : m * j + r = x := Nat.div_add_mod x m
      have hxlt_a : x < apery S hS r := by
        by_contra hge
        exact hxnot ((mem_iff_apery_le S hS x).mpr (Nat.le_of_not_lt hge))
      have hamod : apery S hS r % m = r := apery_mod S hS hrlt
      have haeq : m * (apery S hS r / m) + r = apery S hS r := by
        simpa [hamod] using Nat.div_add_mod (apery S hS r) m
      have hjlt : j < apery S hS r / m := by
        by_contra hjge
        have : m * (apery S hS r / m) ≤ m * j :=
          Nat.mul_le_mul_left m (Nat.le_of_not_lt hjge)
        omega
      refine ⟨⟨r, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hrlt, Finset.mem_range.mpr hjlt⟩,
        hxeq⟩
  have hsig_card : sig.card = ∑ r ∈ Finset.range m, (apery S hS r / m) := by
    simp [sig, Finset.card_sigma, Finset.card_range]
  have hsum_q : ∑ r ∈ Finset.range m, (apery S hS r / m) = c - n := by
    rw [← hsig_card, hbij, hgaps_card]
  have hsum_a : ∑ r ∈ Finset.range m, apery S hS r =
      m * (c - n) + ∑ r ∈ Finset.range m, r := by
    calc ∑ r ∈ Finset.range m, apery S hS r
        = ∑ r ∈ Finset.range m, (m * (apery S hS r / m) + r) := by
            refine Finset.sum_congr rfl (fun r hr => ?_)
            have hrlt : r < m := Finset.mem_range.mp hr
            have hamod : apery S hS r % m = r := apery_mod S hS hrlt
            simpa [hamod] using (Nat.div_add_mod (apery S hS r) m).symm
      _ = (∑ r ∈ Finset.range m, m * (apery S hS r / m)) + ∑ r ∈ Finset.range m, r :=
            Finset.sum_add_distrib
      _ = m * (∑ r ∈ Finset.range m, (apery S hS r / m)) + ∑ r ∈ Finset.range m, r := by
            rw [← Finset.mul_sum]
      _ = m * (c - n) + ∑ r ∈ Finset.range m, r := by rw [hsum_q]
  have hrange : (∑ r ∈ Finset.range m, r) * 2 = m * (m - 1) :=
    Finset.sum_range_id_mul_two m
  calc 2 * ∑ r ∈ Finset.range m, apery S hS r
      = 2 * (m * (c - n)) + 2 * ∑ r ∈ Finset.range m, r := by
          rw [hsum_a, Nat.mul_add]
    _ = 2 * m * (c - n) + (∑ r ∈ Finset.range m, r) * 2 := by ring
    _ = 2 * m * (c - n) + m * (m - 1) := by rw [hrange]

/-- Sylvester's theorem for embedding dimension `e = 2`: `2 * n(S) = c(S)` identically. -/
theorem two_mul_leftCount_eq_conductor_of_embeddingDim_eq_two (S : AddSubmonoid ℕ)
    (hS : IsNumericalSemigroup S) (he : embeddingDim S hS = 2) :
    2 * leftCount S hS = conductor S hS := by
  set c := conductor S hS
  set m := multiplicity S hS
  set n := leftCount S hS
  have hcpos : 0 < c := by
    by_contra hc0
    have hc0' : c = 0 := by omega
    have he1 := (embeddingDim_eq_one_iff_conductor_eq_zero S hS).mpr hc0'
    omega
  have hmpos : 0 < m := multiplicity_pos S hS
  have hm_mem : m ∈ minGens S hS := multiplicity_mem_minGens S hS
  have herase_card : ((minGens S hS).erase m).card = 1 := by
    rw [Finset.card_erase_of_mem hm_mem]
    change embeddingDim S hS - 1 = 1
    omega
  rcases Finset.card_eq_one.mp herase_card with ⟨g, hg_eq⟩
  have hg_in_erase : g ∈ (minGens S hS).erase m := by rw [hg_eq]; simp
  have hg_ne_m : g ≠ m := (Finset.mem_erase.mp hg_in_erase).1
  have hg_in_min : g ∈ minGens S hS := (Finset.mem_erase.mp hg_in_erase).2
  have hg_min : IsMinimalGen S g := (mem_minGens_iff S hS).mp hg_in_min
  have hmltg : m < g := by
    have := multiplicity_le_of_pos_mem S hS hg_min.1 hg_min.2.1
    omega
  have hpair : minGens S hS = {m, g} := by
    ext x
    constructor
    · intro hx
      by_cases hxm : x = m
      · simp [hxm]
      · have : x ∈ (minGens S hS).erase m := Finset.mem_erase.mpr ⟨hxm, hx⟩
        rw [hg_eq] at this
        simp only [Finset.mem_singleton] at this
        simp [this]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hm_mem
      · exact hg_in_min
  have hcl : AddSubmonoid.closure ({m, g} : Set ℕ) = S := by
    simpa [hpair] using closure_minGens S hS
  have hrep : ∀ x ∈ S, ∃ u v : ℕ, x = u * m + v * g := by
    intro x hx
    have hx' : x ∈ AddSubmonoid.closure ({m, g} : Set ℕ) := hcl.symm ▸ hx
    refine AddSubmonoid.closure_induction
      (fun a ha => ?_)
      ⟨0, 0, by simp⟩
      (fun a b _ _ iha ihb => ?_) hx'
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · rcases iha with ⟨u1, v1, rfl⟩
      rcases ihb with ⟨u2, v2, rfl⟩
      exact ⟨u1 + u2, v1 + v2, by ring⟩
  have hcop : Nat.Coprime m g := by
    set p := Nat.gcd m g
    have hp_m : p ∣ m := Nat.gcd_dvd_left m g
    have hp_g : p ∣ g := Nat.gcd_dvd_right m g
    have hp_all : ∀ x ∈ S, p ∣ x := by
      intro x hx
      rcases hrep x hx with ⟨u, v, rfl⟩
      exact Nat.dvd_add (dvd_mul_of_dvd_right hp_m u) (dvd_mul_of_dvd_right hp_g v)
    have hpc : p ∣ c := hp_all c (mem_of_conductor_le S hS (le_refl c))
    have hpc1 : p ∣ (c + 1) := hp_all (c + 1) (mem_of_conductor_le S hS (by omega))
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hpc).mp hpc1
    exact Nat.dvd_one.mp hp1
  have hapery_kg : ∀ k < m, apery S hS ((k * g) % m) = k * g := by
    intro k hk
    have hkg_mem : k * g ∈ S := by
      simpa [smul_eq_mul] using S.nsmul_mem hg_min.2.1 k
    have hle : apery S hS ((k * g) % m) ≤ k * g :=
      apery_le_of_mem_mod S hS hkg_mem (Nat.mod_mod (k * g) m).symm
    set a := apery S hS ((k * g) % m)
    rcases hrep a (apery_mem S hS ((k * g) % m)) with ⟨u, v, ha_eq⟩
    by_cases hvk : k ≤ v
    · have : k * g ≤ v * g := Nat.mul_le_mul_right g hvk
      omega
    · have hvlt : v < k := by omega
      have hamod : a % m = (k * g) % m := apery_mod S hS (Nat.mod_lt (k * g) hmpos)
      have hdiv_diff : m ∣ (k * g - a) := by
        have h1 : m * (a / m) + a % m = a := Nat.div_add_mod a m
        have h2 : m * ((k * g) / m) + (k * g) % m = k * g := Nat.div_add_mod (k * g) m
        refine ⟨(k * g) / m - a / m, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        have hqle : a / m ≤ (k * g) / m := by
          by_contra hqgt
          have : (k * g) / m + 1 ≤ a / m := by omega
          have hmul : m * ((k * g) / m + 1) ≤ m * (a / m) := Nat.mul_le_mul_left m this
          have hexp : m * ((k * g) / m + 1) = m * ((k * g) / m) + m := by ring
          omega
        have : m * (a / m) ≤ m * ((k * g) / m) := Nat.mul_le_mul_left m hqle
        omega
      have hkv_eq : (k - v) * g = (k * g - a) + u * m := by
        rw [Nat.sub_mul]
        have hvg : v * g ≤ a := by omega
        omega
      have hdvd_kvg : m ∣ (k - v) * g := by
        rw [hkv_eq]
        exact Nat.dvd_add hdiv_diff ⟨u, mul_comm u m⟩
      have hdvd_kv : m ∣ (k - v) := hcop.dvd_of_dvd_mul_right hdvd_kvg
      have hkv_pos : 0 < k - v := by omega
      have hle_kv : m ≤ k - v := Nat.le_of_dvd hkv_pos hdvd_kv
      omega
  have hinj : Set.InjOn (fun k : ℕ => (k * g) % m) (Finset.range m) := by
    intro k1 hk1 k2 hk2 hmod
    dsimp only at hmod
    have hk1' : k1 < m := Finset.mem_range.mp hk1
    have hk2' : k2 < m := Finset.mem_range.mp hk2
    have heq_a : k1 * g = k2 * g := by
      rw [← hapery_kg k1 hk1', hmod, hapery_kg k2 hk2']
    exact Nat.eq_of_mul_eq_mul_right hg_min.1 heq_a
  have himg : (Finset.range m).image (fun k => (k * g) % m) = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt (k * g) hmpos)
    · rw [Finset.card_image_of_injOn hinj]
  have hmax : maxApery S hS = (m - 1) * g := by
    apply le_antisymm
    · unfold maxApery
      rw [← himg, Finset.sup_image]
      apply Finset.sup_le
      intro k hk
      have hklt : k < m := Finset.mem_range.mp hk
      change apery S hS ((k * g) % m) ≤ (m - 1) * g
      rw [hapery_kg k hklt]
      exact Nat.mul_le_mul_right g (by omega)
    · have hm1 : m - 1 < m := Nat.sub_lt hmpos Nat.one_pos
      have hle := apery_le_maxApery S hS (Nat.mod_lt ((m - 1) * g) hmpos)
      rw [hapery_kg (m - 1) hm1] at hle
      exact hle
  have hbeta : c + m - 1 = (m - 1) * g := by
    rw [← maxApery_eq S hS hcpos, hmax]
  have hsum : 2 * ∑ r ∈ Finset.range m, apery S hS r = g * (m * (m - 1)) := by
    rw [← himg, Finset.sum_image hinj]
    have hcongr : ∑ k ∈ Finset.range m, apery S hS ((k * g) % m) =
        ∑ k ∈ Finset.range m, g * k := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [hapery_kg k (Finset.mem_range.mp hk), mul_comm]
    rw [hcongr, ← Finset.mul_sum]
    have hrange : (∑ k ∈ Finset.range m, k) * 2 = m * (m - 1) :=
      Finset.sum_range_id_mul_two m
    calc 2 * (g * ∑ k ∈ Finset.range m, k)
        = g * ((∑ k ∈ Finset.range m, k) * 2) := by ring
      _ = g * (m * (m - 1)) := by rw [hrange]
  have hgenus := two_mul_sum_apery S hS
  have h_eq : 2 * m * (c - n) + m * (m - 1) = g * (m * (m - 1)) := by
    calc 2 * m * (c - n) + m * (m - 1)
        = 2 * ∑ r ∈ Finset.range m, apery S hS r := hgenus.symm
      _ = g * (m * (m - 1)) := hsum
  have h_div : 2 * (c - n) + (m - 1) = g * (m - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hmpos
    nlinarith
  have h_cn : n ≤ c := leftCount_le_conductor S hS
  have h_gm : g * (m - 1) = (m - 1) * g := mul_comm g (m - 1)
  omega

/-!
## Downsets in `ℕ^d`, Fiber-Reflection Involution, Lex-First Apéry Downset, and Eqs. (1)–(2)
-/

/-- A finite subset `B ⊆ ℕ^d` is a downset (order ideal) if it contains `0` and is closed
downward under coordinatewise inequality. -/
def IsDownset {d : ℕ} (B : Finset (Fin d → ℕ)) : Prop :=
  (0 : Fin d → ℕ) ∈ B ∧ ∀ x ∈ B, ∀ y : Fin d → ℕ, (∀ i, y i ≤ x i) → y ∈ B

/-- The `i`-th standard coordinate unit vector `e_i ∈ ℕ^d`. -/
def unitVec {d : ℕ} (i : Fin d) : Fin d → ℕ :=
  Function.update 0 i 1

@[simp]
theorem unitVec_self {d : ℕ} (i : Fin d) : unitVec i i = 1 := by
  simp [unitVec]

theorem unitVec_ne {d : ℕ} {i j : Fin d} (h : j ≠ i) : unitVec i j = 0 := by
  simp [unitVec, h]

/-- Integer linear weight `w(x) = ∑_i g_i x_i`. -/
def weightN {d : ℕ} (g : Fin d → ℕ) (x : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, g i * x i

/-- Real linear weight `w(x) = ∑_i g_i x_i`. -/
def weightR {d : ℕ} (g : Fin d → ℝ) (x : Fin d → ℕ) : ℝ :=
  ∑ i : Fin d, g i * (x i : ℝ)

theorem weightR_zero {d : ℕ} (g : Fin d → ℝ) : weightR g 0 = 0 := by
  simp [weightR]

theorem weightR_unitVec {d : ℕ} (g : Fin d → ℝ) (i : Fin d) :
    weightR g (unitVec i) = g i := by
  unfold weightR
  rw [Finset.sum_eq_single i]
  · simp [unitVec]
  · intro j _ hj; simp [unitVec_ne hj]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

theorem weightR_update {d : ℕ} (g : Fin d → ℝ) (x : Fin d → ℕ) (i : Fin d) (t : ℕ) :
    weightR g (Function.update x i t) = weightR g x - g i * (x i : ℝ) + g i * (t : ℝ) := by
  unfold weightR
  have h1 : ∑ j : Fin d, g j * ((Function.update x i t j : ℕ) : ℝ) =
      g i * (t : ℝ) + ∑ j ∈ Finset.univ.erase i, g j * (x j : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : ∑ j : Fin d, g j * (x j : ℝ) =
      g i * (x i : ℝ) + ∑ j ∈ Finset.univ.erase i, g j * (x j : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  linarith

/-- Length `L_i(x)` of the `i`-fiber `{0, ..., L_i(x)}` through `x` in `B`. -/
def fiberLen {d : ℕ} (B : Finset (Fin d → ℕ)) (i : Fin d) (x : Fin d → ℕ) : ℕ :=
  ((Finset.range (B.sup (fun z => z i) + 2)).filter (fun t => Function.update x i t ∈ B)).sup id

theorem fiberLen_update {d : ℕ} (B : Finset (Fin d → ℕ)) (i : Fin d)
    (x : Fin d → ℕ) (s : ℕ) :
    fiberLen B i (Function.update x i s) = fiberLen B i x := by
  unfold fiberLen
  simp only [Function.update_idem]

theorem update_mem_iff_le_fiberLen {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) (t : ℕ) :
    Function.update x i t ∈ B ↔ t ≤ fiberLen B i x := by
  let S := (Finset.range (B.sup (fun z => z i) + 2)).filter (fun s => Function.update x i s ∈ B)
  have h0B : Function.update x i 0 ∈ B := by
    refine hB.2 x hx _ (fun j => ?_)
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0B⟩
  have hne : S.Nonempty := ⟨0, h0S⟩
  have hmax_mem : S.sup id ∈ S := by
    rw [← Finset.sup'_eq_sup hne id]
    rcases Finset.exists_mem_eq_sup' hne id with ⟨s, hs, heq⟩
    rw [heq]
    exact hs
  have hL_mem : Function.update x i (fiberLen B i x) ∈ B :=
    (Finset.mem_filter.mp hmax_mem).2
  constructor
  · intro htB
    have ht_le : t ≤ B.sup (fun z => z i) := by
      have := Finset.le_sup (f := fun z : Fin d → ℕ => z i) htB
      simpa using this
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htB⟩
    exact Finset.le_sup (f := id) htS
  · intro htle
    refine hB.2 (Function.update x i (fiberLen B i x)) hL_mem _ (fun j => ?_)
    by_cases hji : j = i
    · subst hji; simpa using htle
    · simp [hji]

theorem coord_le_fiberLen {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) : x i ≤ fiberLen B i x := by
  rw [← update_mem_iff_le_fiberLen hB i hx (x i), Function.update_eq_self]
  exact hx

theorem update_fiberLen_mem {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) :
    Function.update x i (fiberLen B i x) ∈ B :=
  (update_mem_iff_le_fiberLen hB i hx (fiberLen B i x)).mpr (le_refl _)

/-- Fiber-reflection involution `σ_i(x) = update x i (L_i(x) - x_i)` on a downset `B`. -/
def fiberReflect {d : ℕ} (B : Finset (Fin d → ℕ)) (i : Fin d) (x : Fin d → ℕ) : Fin d → ℕ :=
  Function.update x i (fiberLen B i x - x i)

theorem fiberReflect_mem {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) : fiberReflect B i x ∈ B := by
  unfold fiberReflect
  rw [update_mem_iff_le_fiberLen hB i hx]
  omega

theorem fiberReflect_involutive {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (i : Fin d) {x : Fin d → ℕ} (hx : x ∈ B) :
    fiberReflect B i (fiberReflect B i x) = x := by
  have hle : x i ≤ fiberLen B i x := coord_le_fiberLen hB i hx
  unfold fiberReflect
  rw [fiberLen_update, Function.update_self, Function.update_idem]
  have hsub : fiberLen B i x - (fiberLen B i x - x i) = x i := by omega
  rw [hsub, Function.update_eq_self]

/-- Conditional symmetry along `i`-fibers: `2 * ∑_{x ∈ B} x_i = ∑_{x ∈ B} L_i(x)`. -/
theorem two_mul_sum_coord_eq_sum_fiberLen {d : ℕ} {B : Finset (Fin d → ℕ)}
    (hB : IsDownset B) (i : Fin d) :
    2 * ∑ x ∈ B, x i = ∑ x ∈ B, fiberLen B i x := by
  have hbij : ∑ x ∈ B, x i = ∑ x ∈ B, (fiberLen B i x - x i) := by
    refine Finset.sum_bij (fun x _ => fiberReflect B i x) ?_ ?_ ?_ ?_
    · intro x hx; exact fiberReflect_mem hB i hx
    · intro x1 hx1 x2 hx2 heq
      rw [← fiberReflect_involutive hB i hx1, heq, fiberReflect_involutive hB i hx2]
    · intro y hy
      exact ⟨fiberReflect B i y, fiberReflect_mem hB i hy, fiberReflect_involutive hB i hy⟩
    · intro x hx
      have hle := coord_le_fiberLen hB i hx
      unfold fiberReflect
      rw [fiberLen_update, Function.update_self]
      omega
  have hadd : (∑ x ∈ B, x i) + ∑ x ∈ B, (fiberLen B i x - x i) =
      ∑ x ∈ B, fiberLen B i x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hle := coord_le_fiberLen hB i hx
    omega
  omega

/-- Unnormalized endpoint slack `H(B, g, β) = ∑_i ∑_{x ∈ B} (β - w(update x i L_i(x)))`. -/
def unnormDefectR {d : ℕ} (B : Finset (Fin d → ℕ)) (g : Fin d → ℝ) (β : ℝ) : ℝ :=
  ∑ i : Fin d, ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x)))

/-- Equation (1) in unnormalized form (valid for all positive/arbitrary real weights):
`∑_{x ∈ B} (β - w(update x i L_i(x))) = |B|*β - ∑_{x ∈ B} w(x) - g_i * ∑_{x ∈ B} x_i`
and `H = d * |B| * β - (d + 1) * ∑_{x ∈ B} w(x)`. -/
theorem sum_fiber_slack_eq {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (g : Fin d → ℝ) (β : ℝ) (i : Fin d) :
    ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))) =
      (B.card : ℝ) * β - (∑ x ∈ B, weightR g x) - g i * (∑ x ∈ B, (x i : ℝ)) := by
  have hfib : (∑ x ∈ B, (fiberLen B i x : ℝ)) = 2 * ∑ x ∈ B, (x i : ℝ) := by
    exact_mod_cast (two_mul_sum_coord_eq_sum_fiberLen hB i).symm
  have hupd : ∑ x ∈ B, weightR g (Function.update x i (fiberLen B i x)) =
      (∑ x ∈ B, weightR g x) + g i * ∑ x ∈ B, (x i : ℝ) := by
    calc ∑ x ∈ B, weightR g (Function.update x i (fiberLen B i x))
        = ∑ x ∈ B, (weightR g x - g i * (x i : ℝ) + g i * (fiberLen B i x : ℝ)) := by
            refine Finset.sum_congr rfl (fun x _ => weightR_update g x i (fiberLen B i x))
      _ = (∑ x ∈ B, weightR g x) - g i * (∑ x ∈ B, (x i : ℝ)) +
            g i * (∑ x ∈ B, (fiberLen B i x : ℝ)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ x ∈ B, weightR g x) + g i * ∑ x ∈ B, (x i : ℝ) := by
            rw [hfib]; ring
  calc ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x)))
      = (∑ _x ∈ B, β) - ∑ x ∈ B, weightR g (Function.update x i (fiberLen B i x)) := by
          rw [Finset.sum_sub_distrib]
    _ = (B.card : ℝ) * β - ((∑ x ∈ B, weightR g x) + g i * ∑ x ∈ B, (x i : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hupd]
    _ = (B.card : ℝ) * β - (∑ x ∈ B, weightR g x) - g i * (∑ x ∈ B, (x i : ℝ)) := by ring

theorem unnormDefectR_eq {d : ℕ} {B : Finset (Fin d → ℕ)} (hB : IsDownset B)
    (g : Fin d → ℝ) (β : ℝ) :
    unnormDefectR B g β =
      (d : ℝ) * (B.card : ℝ) * β - ((d : ℝ) + 1) * ∑ x ∈ B, weightR g x := by
  unfold unnormDefectR
  have h1 : ∑ i : Fin d, ∑ x ∈ B, (β - weightR g (Function.update x i (fiberLen B i x))) =
      ∑ i : Fin d, ((B.card : ℝ) * β - (∑ x ∈ B, weightR g x) -
        g i * (∑ x ∈ B, (x i : ℝ))) :=
    Finset.sum_congr rfl (fun i _ => sum_fiber_slack_eq hB g β i)
  have h2 : ∑ i : Fin d, g i * (∑ x ∈ B, (x i : ℝ)) = ∑ x ∈ B, weightR g x := by
    calc ∑ i : Fin d, g i * (∑ x ∈ B, (x i : ℝ))
        = ∑ i : Fin d, ∑ x ∈ B, g i * (x i : ℝ) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
      _ = ∑ x ∈ B, ∑ i : Fin d, g i * (x i : ℝ) := Finset.sum_comm
      _ = ∑ x ∈ B, weightR g x := rfl
  rw [h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h2]
  ring

/-- Strict lexicographic order on `Fin d → ℕ`. -/
def lexLt {d : ℕ} (x y : Fin d → ℕ) : Prop :=
  ∃ i : Fin d, x i < y i ∧ ∀ j : Fin d, j < i → x j = y j

theorem lexLt_irrefl {d : ℕ} (x : Fin d → ℕ) : ¬ lexLt x x := by
  rintro ⟨i, hlt, _⟩
  exact Nat.lt_irrefl _ hlt

theorem lexLt_trans {d : ℕ} {x y z : Fin d → ℕ}
    (hxy : lexLt x y) (hyz : lexLt y z) : lexLt x z := by
  rcases hxy with ⟨i1, h1, heq1⟩
  rcases hyz with ⟨i2, h2, heq2⟩
  rcases lt_trichotomy i1 i2 with hlt | rfl | hgt
  · refine ⟨i1, ?_, fun j hj => (heq1 j hj).trans (heq2 j (lt_trans hj hlt))⟩
    rw [← heq2 i1 hlt]; exact h1
  · exact ⟨i1, lt_trans h1 h2, fun j hj => (heq1 j hj).trans (heq2 j hj)⟩
  · refine ⟨i2, ?_, fun j hj => (heq1 j (lt_trans hj hgt)).trans (heq2 j hj)⟩
    rw [heq1 i2 hgt]; exact h2

theorem lexLt_trichotomy {d : ℕ} (x y : Fin d → ℕ) :
    lexLt x y ∨ x = y ∨ lexLt y x := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · have hdiff_ex : ∃ i : Fin d, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    let D := Finset.univ.filter (fun i : Fin d => x i ≠ y i)
    have hDne : D.Nonempty := by
      rcases hdiff_ex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i0 := D.min' hDne
    have hi0_mem : i0 ∈ D := Finset.min'_mem D hDne
    have hi0_ne : x i0 ≠ y i0 := (Finset.mem_filter.mp hi0_mem).2
    have hprev : ∀ j : Fin d, j < i0 → x j = y j := by
      intro j hj
      by_contra hjne
      have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩
      exact not_le_of_gt hj (Finset.min'_le D j hjD)
    rcases lt_or_gt_of_ne hi0_ne with hlt | hgt
    · exact Or.inl ⟨i0, hlt, hprev⟩
    · exact Or.inr (Or.inr ⟨i0, hgt, fun j hj => (hprev j hj).symm⟩)

theorem lexLt_add_right_iff {d : ℕ} (x y u : Fin d → ℕ) :
    lexLt (x + u) (y + u) ↔ lexLt x y := by
  unfold lexLt
  simp only [Pi.add_apply, Nat.add_lt_add_iff_right, add_left_inj]

theorem exists_lexMin {d : ℕ} (T : Finset (Fin d → ℕ)) (hT : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, ¬ lexLt y x := by
  suffices h : ∀ n : ℕ, ∀ S : Finset (Fin d → ℕ), S.card = n → S.Nonempty →
      ∃ x ∈ S, ∀ y ∈ S, ¬ lexLt y x from h T.card T rfl hT
  intro n
  induction n with
  | zero =>
    intro S hcard hne
    rcases hne with ⟨x, hx⟩
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  | succ k ih =>
    intro S hcard hne
    rcases hne with ⟨a, ha⟩
    let s := S.erase a
    have hscard : s.card = k := by
      have h1 : s.card = S.card - 1 := Finset.card_erase_of_mem ha
      omega
    by_cases hs : s.Nonempty
    · rcases ih s hscard hs with ⟨m, hm, hmin⟩
      have hmS : m ∈ S := Finset.mem_of_mem_erase hm
      by_cases ham : lexLt a m
      · refine ⟨a, ha, fun y hy hya => ?_⟩
        by_cases hya_eq : y = a
        · subst hya_eq; exact lexLt_irrefl y hya
        · exact hmin y (Finset.mem_erase.mpr ⟨hya_eq, hy⟩) (lexLt_trans hya ham)
      · refine ⟨m, hmS, fun y hy hym => ?_⟩
        by_cases hya_eq : y = a
        · subst hya_eq; exact ham hym
        · exact hmin y (Finset.mem_erase.mpr ⟨hya_eq, hy⟩) hym
    · refine ⟨a, ha, fun y hy hya => ?_⟩
      by_cases hya_eq : y = a
      · subst hya_eq; exact lexLt_irrefl y hya
      · exact False.elim (hs ⟨y, Finset.mem_erase.mpr ⟨hya_eq, hy⟩⟩)

noncomputable def lexMin {d : ℕ} (T : Finset (Fin d → ℕ)) (hT : T.Nonempty) : Fin d → ℕ :=
  Classical.choose (exists_lexMin T hT)

theorem lexMin_mem {d : ℕ} (T : Finset (Fin d → ℕ)) (hT : T.Nonempty) :
    lexMin T hT ∈ T :=
  (Classical.choose_spec (exists_lexMin T hT)).1

theorem not_lexLt_lexMin {d : ℕ} (T : Finset (Fin d → ℕ)) (hT : T.Nonempty)
    {y : Fin d → ℕ} (hy : y ∈ T) : ¬ lexLt y (lexMin T hT) :=
  (Classical.choose_spec (exists_lexMin T hT)).2 y hy

theorem single_le_weightN {d : ℕ} (g x : Fin d → ℕ) (i : Fin d) :
    g i * x i ≤ weightN g x :=
  Finset.single_le_sum (f := fun j => g j * x j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Given non-multiplicity minimal generators `g : Fin d → ℕ` of `S` (with `e(S) = d + 1`),
every Apéry representative `a_r` has at least one factorization in `g` alone (using zero
copies of `m(S)`). -/
theorem exists_apery_factorization (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (r : ℕ) :
    ((Fintype.piFinset (fun _ : Fin d => Finset.range (apery S hS r + 1))).filter
      (fun x => weightN g x = apery S hS r)).Nonempty := by
  set m := multiplicity S hS
  have hmpos : 0 < m := multiplicity_pos S hS
  have hg_mem : ∀ i : Fin d, g i ∈ S := by
    intro i
    rw [← hg_closure]
    exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem m ⟨i, rfl⟩)
  have hrep : ∀ z ∈ S, ∃ (k : ℕ) (x : Fin d → ℕ), z = k * m + weightN g x := by
    intro z hz
    have hz' : z ∈ AddSubmonoid.closure (insert m (Set.range g)) := hg_closure.symm ▸ hz
    refine AddSubmonoid.closure_induction
      (fun a ha => ?_)
      ⟨0, 0, by simp [weightN]⟩
      (fun u v _ _ ihu ihv => ?_) hz'
    · rcases Set.mem_insert_iff.mp ha with rfl | ⟨i, rfl⟩
      · exact ⟨1, 0, by simp [weightN]⟩
      · refine ⟨0, unitVec i, ?_⟩
        unfold weightN
        rw [Finset.sum_eq_single i]
        · simp [unitVec]
        · intro j _ hj; simp [unitVec_ne hj]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · rcases ihu with ⟨k1, x1, rfl⟩
      rcases ihv with ⟨k2, x2, rfl⟩
      refine ⟨k1 + k2, x1 + x2, ?_⟩
      have hw : weightN g (x1 + x2) = weightN g x1 + weightN g x2 := by
        unfold weightN
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Nat.left_distrib]
      rw [hw]
      ring
  rcases hrep (apery S hS r) (apery_mem S hS r) with ⟨k, x, hax⟩
  have hwx_mem : weightN g x ∈ S := by
    unfold weightN
    refine S.sum_mem (fun i _ => ?_)
    simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (hg_mem i) (x i)
  have hwx_mod : weightN g x % m = r % m := by
    have h1 : (k * m + weightN g x) % m = weightN g x % m := by
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left]
    rw [← h1, ← hax, apery_mod_eq]
  have hle : apery S hS r ≤ weightN g x := apery_le_of_mem_mod S hS hwx_mem hwx_mod
  have hwx_eq : weightN g x = apery S hS r := by omega
  refine ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hwx_eq⟩⟩
  rw [Finset.mem_range]
  have hxi : g i * x i ≤ weightN g x := single_le_weightN g x i
  have h1le : 1 * x i ≤ g i * x i := Nat.mul_le_mul_right (x i) (hg_pos i)
  omega

/-- Zhai's lexicographically first exponent vector `x^(r) ∈ ℕ^d` representing `a_r`. -/
noncomputable def aperyLexVec (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (r : ℕ) : Fin d → ℕ :=
  lexMin
    ((Fintype.piFinset (fun _ : Fin d => Finset.range (apery S hS r + 1))).filter
      (fun x => weightN g x = apery S hS r))
    (exists_apery_factorization S hS g hg_closure hg_pos r)

/-- Zhai's Apéry factorization downset `B ⊆ ℕ^d` of cardinality `m(S)`. -/
noncomputable def aperyDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) : Finset (Fin d → ℕ) :=
  (Finset.range (multiplicity S hS)).image (aperyLexVec S hS g hg_closure hg_pos)

theorem weightN_aperyLexVec (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (r : ℕ) :
    weightN g (aperyLexVec S hS g hg_closure hg_pos r) = apery S hS r := by
  unfold aperyLexVec
  have hmem := lexMin_mem
    ((Fintype.piFinset (fun _ : Fin d => Finset.range (apery S hS r + 1))).filter
      (fun x => weightN g x = apery S hS r))
    (exists_apery_factorization S hS g hg_closure hg_pos r)
  exact (Finset.mem_filter.mp hmem).2

theorem not_lexLt_aperyLexVec (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) (r : ℕ) {y : Fin d → ℕ}
    (hy : weightN g y = apery S hS r) :
    ¬ lexLt y (aperyLexVec S hS g hg_closure hg_pos r) := by
  apply not_lexLt_lexMin
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hy⟩
  rw [Finset.mem_range]
  have hxi : g i * y i ≤ weightN g y := single_le_weightN g y i
  have h1le : 1 * y i ≤ g i * y i := Nat.mul_le_mul_right (y i) (hg_pos i)
  omega

theorem aperyLexVec_injOn (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    Set.InjOn (aperyLexVec S hS g hg_closure hg_pos) (Finset.range (multiplicity S hS)) := by
  intro r1 hr1 r2 hr2 heq
  have hr1' : r1 < multiplicity S hS := Finset.mem_range.mp hr1
  have hr2' : r2 < multiplicity S hS := Finset.mem_range.mp hr2
  have hw := congrArg (fun x => weightN g x % multiplicity S hS) heq
  change weightN g (aperyLexVec S hS g hg_closure hg_pos r1) % multiplicity S hS =
    weightN g (aperyLexVec S hS g hg_closure hg_pos r2) % multiplicity S hS at hw
  rw [weightN_aperyLexVec, weightN_aperyLexVec, apery_mod S hS hr1', apery_mod S hS hr2'] at hw
  exact hw

theorem card_aperyDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    (aperyDownset S hS g hg_closure hg_pos).card = multiplicity S hS := by
  unfold aperyDownset
  rw [Finset.card_image_of_injOn (aperyLexVec_injOn S hS g hg_closure hg_pos), Finset.card_range]

theorem aperyDownset_residue_injOn (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    Set.InjOn (fun x => weightN g x % multiplicity S hS)
      (aperyDownset S hS g hg_closure hg_pos : Set (Fin d → ℕ)) := by
  intro x1 hx1 x2 hx2 hmod
  rcases Finset.mem_image.mp hx1 with ⟨r1, hr1, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨r2, hr2, rfl⟩
  dsimp only at hmod
  rw [weightN_aperyLexVec, weightN_aperyLexVec,
    apery_mod S hS (Finset.mem_range.mp hr1),
    apery_mod S hS (Finset.mem_range.mp hr2)] at hmod
  rw [hmod]

theorem aperyDownset_isDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    IsDownset (aperyDownset S hS g hg_closure hg_pos) := by
  set m := multiplicity S hS
  have hmpos : 0 < m := multiplicity_pos S hS
  have hg_mem : ∀ i : Fin d, g i ∈ S := by
    intro i
    rw [← hg_closure]
    exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem m ⟨i, rfl⟩)
  have hw_mem : ∀ z : Fin d → ℕ, weightN g z ∈ S := by
    intro z
    unfold weightN
    refine S.sum_mem (fun i _ => ?_)
    simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (hg_mem i) (z i)
  have hw_add : ∀ a b : Fin d → ℕ, weightN g (a + b) = weightN g a + weightN g b := by
    intro a b
    unfold weightN
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Nat.left_distrib]
  constructor
  · have h0_eq : aperyLexVec S hS g hg_closure hg_pos 0 = 0 := by
      have hw0 : weightN g (aperyLexVec S hS g hg_closure hg_pos 0) = 0 := by
        rw [weightN_aperyLexVec, apery_zero]
      funext i
      have hxi : g i * aperyLexVec S hS g hg_closure hg_pos 0 i ≤ 0 :=
        (single_le_weightN g (aperyLexVec S hS g hg_closure hg_pos 0) i).trans (le_of_eq hw0)
      have := hg_pos i
      simp only [Pi.zero_apply]
      nlinarith
    rw [← h0_eq]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hmpos, rfl⟩
  · intro x hx y hy_le
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    have hrlt : r < m := Finset.mem_range.mp hr
    let u : Fin d → ℕ := fun i => aperyLexVec S hS g hg_closure hg_pos r i - y i
    have hyu : y + u = aperyLexVec S hS g hg_closure hg_pos r := by
      funext i
      have := hy_le i
      simp only [Pi.add_apply, u]
      omega
    let r' := weightN g y % m
    have hr'lt : r' < m := Nat.mod_lt _ hmpos
    have hwy_ge : apery S hS r' ≤ weightN g y :=
      apery_le_of_mem_mod S hS (hw_mem y) (Nat.mod_mod _ _).symm
    have hwy_eq : weightN g y = apery S hS r' := by
      by_contra hne
      have hwy_gt : apery S hS r' < weightN g y := by omega
      let cand := apery S hS r' + weightN g u
      have hcand_mem : cand ∈ S := S.add_mem (apery_mem S hS r') (hw_mem u)
      have hcand_lt : cand < apery S hS r := by
        have h1 : weightN g (y + u) = apery S hS r := by
          rw [hyu, weightN_aperyLexVec]
        rw [hw_add] at h1
        omega
      have hcand_mod : cand % m = r % m := by
        have h1 : (apery S hS r' + weightN g u) % m = (weightN g y + weightN g u) % m := by
          rw [Nat.add_mod, apery_mod S hS hr'lt, ← Nat.add_mod]
        rw [h1, ← hw_add, hyu, weightN_aperyLexVec, apery_mod S hS hrlt, Nat.mod_eq_of_lt hrlt]
      have hmin := apery_le_of_mem_mod S hS hcand_mem hcand_mod
      omega
    let z := aperyLexVec S hS g hg_closure hg_pos r'
    have hy_eq_z : y = z := by
      rcases lexLt_trichotomy y z with hyz | heq | hzy
      · exact False.elim (not_lexLt_aperyLexVec S hS g hg_closure hg_pos r' hwy_eq hyz)
      · exact heq
      · have hzu_lt : lexLt (z + u) (y + u) := (lexLt_add_right_iff z y u).mpr hzy
        rw [hyu] at hzu_lt
        have hw_zu : weightN g (z + u) = apery S hS r := by
          rw [hw_add, weightN_aperyLexVec, ← hwy_eq, ← hw_add, hyu, weightN_aperyLexVec]
        exact False.elim (not_lexLt_aperyLexVec S hS g hg_closure hg_pos r hw_zu hzu_lt)
    rw [hy_eq_z]
    exact Finset.mem_image.mpr ⟨r', Finset.mem_range.mpr hr'lt, rfl⟩

theorem unitVec_mem_aperyDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_min : ∀ i : Fin d, g i ∈ (minGens S hS).erase (multiplicity S hS))
    (hg_inj : Function.Injective g) (i : Fin d) :
    unitVec i ∈ aperyDownset S hS g hg_closure
      (fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1) := by
  set m := multiplicity S hS
  have hmpos : 0 < m := multiplicity_pos S hS
  have hg_pos : ∀ j : Fin d, 0 < g j :=
    fun j => ((mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min j))).1
  have hgi_ne_m : g i ≠ m := (Finset.mem_erase.mp (hg_min i)).1
  have hgi_min : IsMinimalGen S (g i) :=
    (mem_minGens_iff S hS).mp (Finset.mem_of_mem_erase (hg_min i))
  let r := g i % m
  have hrlt : r < m := Nat.mod_lt (g i) hmpos
  have hapery_gi : apery S hS r = g i := by
    have hle : apery S hS r ≤ g i :=
      apery_le_of_mem_mod S hS hgi_min.2.1 (Nat.mod_mod _ _).symm
    by_contra hne
    have hlt : apery S hS r < g i := by omega
    have hamod : apery S hS r % m = r := apery_mod S hS hrlt
    have hdiv : m ∣ (g i - apery S hS r) := by
      have h1 : m * (apery S hS r / m) + r = apery S hS r := by
        simpa [hamod] using Nat.div_add_mod (apery S hS r) m
      have h2 : m * (g i / m) + r = g i := Nat.div_add_mod (g i) m
      have hqle : apery S hS r / m ≤ g i / m := by
        by_contra hqgt
        have : m * (g i / m + 1) ≤ m * (apery S hS r / m) :=
          Nat.mul_le_mul_left m (by omega)
        have : m * (g i / m + 1) = m * (g i / m) + m := by ring
        omega
      refine ⟨g i / m - apery S hS r / m, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      have : m * (apery S hS r / m) ≤ m * (g i / m) := Nat.mul_le_mul_left m hqle
      omega
    rcases hdiv with ⟨k, hk⟩
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · omega
      · exact hkp
    rcases Nat.eq_zero_or_pos (apery S hS r) with ha0 | hapos
    · have hgieq : g i = m * k := by omega
      have hkgt1 : 1 < k := by
        by_cases h1k : k = 1
        · rw [h1k, mul_one] at hgieq; exact False.elim (hgi_ne_m hgieq)
        · omega
      have h1 : m * (k - 1) ∈ S := by
        simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (multiplicity_mem S hS) (k - 1)
      have h2 : 0 < m * (k - 1) := Nat.mul_pos hmpos (by omega)
      have hsum : g i = m * (k - 1) + m := by
        rw [hgieq, Nat.mul_sub_left_distrib, mul_one]
        have : m ≤ m * k := Nat.le_mul_of_pos_right m hkpos
        omega
      exact hgi_min.2.2 (m * (k - 1)) m h1 (multiplicity_mem S hS) h2 hmpos hsum
    · have hmk_mem : m * k ∈ S := by
        simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (multiplicity_mem S hS) k
      exact hgi_min.2.2 (apery S hS r) (m * k) (apery_mem S hS r) hmk_mem
        hapos (Nat.mul_pos hmpos hkpos) (by omega)
  let x := aperyLexVec S hS g hg_closure hg_pos r
  have hwx : weightN g x = g i := by
    rw [weightN_aperyLexVec, hapery_gi]
  have hx_eq : x = unitVec i := by
    rcases Nat.eq_zero_or_pos (x i) with hxi0 | hxipos
    · -- If x i = 0, total weight g i is a sum over j ≠ i
      have hdeg_pos : 0 < ∑ j : Fin d, x j := by
        by_contra hdeg0
        have hdeg0' : ∑ j : Fin d, x j = 0 := by omega
        have hall0 : ∀ j : Fin d, x j = 0 :=
          fun j => Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)).trans (le_of_eq hdeg0'))
        have hw0 : weightN g x = 0 := by
          unfold weightN; simp [hall0]
        have := hg_pos i
        omega
      by_cases hdeg1 : ∑ j : Fin d, x j = 1
      · -- Exactly one j has x j = 1
        have hexj : ∃ j : Fin d, 0 < x j := by
          by_contra hall
          push Not at hall
          have h0 : ∑ j : Fin d, x j = 0 :=
            Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
          omega
        rcases hexj with ⟨j, hjpos⟩
        have hxj1 : x j = 1 := by
          have := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        have hother0 : ∀ l : Fin d, l ≠ j → x l = 0 := by
          intro l hlj
          have hpair : x j + x l ≤ ∑ t : Fin d, x t := by
            have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
            have hmeml : l ∈ Finset.univ.erase j :=
              Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩
            have hle := Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) hmeml
            omega
          omega
        have hw_gj : weightN g x = g j := by
          unfold weightN
          rw [Finset.sum_eq_single j]
          · simp [hxj1]
          · intro l _ hlj; simp [hother0 l hlj]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        have hji : j = i := hg_inj (hw_gj.symm.trans hwx)
        subst hji
        omega
      · -- Total degree ≥ 2 splits x = y + z with positive weights in S!
        have hexj : ∃ j : Fin d, 0 < x j := by
          by_contra hall
          push Not at hall
          have h0 : ∑ j : Fin d, x j = 0 :=
            Finset.sum_eq_zero (fun j _ => Nat.eq_zero_of_le_zero (hall j))
          omega
        rcases hexj with ⟨j, hjpos⟩
        let y := unitVec j
        let z : Fin d → ℕ := fun l => x l - y l
        have hy_le : ∀ l, y l ≤ x l := by
          intro l
          by_cases hlj : l = j
          · subst hlj; simp only [y, unitVec_self]; omega
          · simp [y, unitVec_ne hlj]
        have hz_pos_deg : 0 < ∑ l : Fin d, z l := by
          have hsum_yz : (∑ l : Fin d, y l) + (∑ l : Fin d, z l) = ∑ l : Fin d, x l := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            have := hy_le l
            dsimp only [z]
            omega
          have hsum_y : ∑ l : Fin d, y l = 1 := by
            rw [Finset.sum_eq_single j]
            · simp [y]
            · intro l _ hlj; simp [y, unitVec_ne hlj]
            · intro hj; exact False.elim (hj (Finset.mem_univ j))
          omega
        have hex_z : ∃ l : Fin d, 0 < z l := by
          by_contra hall
          push Not at hall
          have h0 : ∑ l : Fin d, z l = 0 :=
            Finset.sum_eq_zero (fun l _ => Nat.eq_zero_of_le_zero (hall l))
          omega
        rcases hex_z with ⟨l0, hl0⟩
        have hwy_pos : 0 < weightN g y := by
          have hle := single_le_weightN g y j
          have : 0 < g j * y j := by simp [y, hg_pos j]
          omega
        have hwz_pos : 0 < weightN g z := by
          have hle := single_le_weightN g z l0
          have : 0 < g l0 * z l0 := Nat.mul_pos (hg_pos l0) hl0
          omega
        have hg_memS : ∀ l : Fin d, g l ∈ S := by
          intro l
          rw [← hg_closure]
          exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem m ⟨l, rfl⟩)
        have hwy_S : weightN g y ∈ S :=
          S.sum_mem (fun l _ => by simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (hg_memS l) (y l))
        have hwz_S : weightN g z ∈ S :=
          S.sum_mem (fun l _ => by simpa [smul_eq_mul, mul_comm] using S.nsmul_mem (hg_memS l) (z l))
        have hsum_w : g i = weightN g y + weightN g z := by
          rw [← hwx]
          unfold weightN
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          have := hy_le l
          dsimp only [z]
          rw [← Nat.left_distrib]
          congr 1
          omega
        exact False.elim (hgi_min.2.2 (weightN g y) (weightN g z) hwy_S hwz_S hwy_pos hwz_pos hsum_w)
    · -- x i ≥ 1 forces x i = 1 and x j = 0 for all j ≠ i
      have hsingle : g i * x i ≤ weightN g x := single_le_weightN g x i
      have hxi1 : x i = 1 := by
        have := hg_pos i
        nlinarith
      funext j
      by_cases hji : j = i
      · subst hji; simp [hxi1]
      · rw [unitVec_ne hji]
        have hpair : g i * x i + g j * x j ≤ weightN g x := by
          unfold weightN
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hjmem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have := Finset.single_le_sum (f := fun l => g l * x l) (fun _ _ => Nat.zero_le _) hjmem
          omega
        have := hg_pos j
        rw [hxi1, mul_one, hwx] at hpair
        nlinarith
  rw [← hx_eq]
  exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrlt, rfl⟩

theorem sum_weightR_aperyDownset (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    {d : ℕ} (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    ∑ x ∈ aperyDownset S hS g hg_closure hg_pos, weightR (fun i => (g i : ℝ)) x =
      ∑ r ∈ Finset.range (multiplicity S hS), (apery S hS r : ℝ) := by
  unfold aperyDownset
  rw [Finset.sum_image (aperyLexVec_injOn S hS g hg_closure hg_pos)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hw : weightR (fun i => (g i : ℝ)) (aperyLexVec S hS g hg_closure hg_pos r) =
      (weightN g (aperyLexVec S hS g hg_closure hg_pos r) : ℝ) := by
    unfold weightR weightN
    push_cast
    rfl
  rw [hw, weightN_aperyLexVec]

/-- Equation (2): Exact Wilf surplus and left-element identities connecting `n`, `c`, `m`, `e`,
`β = c + m - 1`, and the normalized fiber-endpoint deficit `η = H / (m * β)`. -/
theorem wilf_surplus_and_leftCount_identities (S : AddSubmonoid ℕ) (hS : IsNumericalSemigroup S)
    (hc : 0 < conductor S hS) {d : ℕ} (he : embeddingDim S hS = d + 1)
    (g : Fin d → ℕ)
    (hg_closure : AddSubmonoid.closure (insert (multiplicity S hS) (Set.range g)) = S)
    (hg_pos : ∀ i : Fin d, 0 < g i) :
    let m := multiplicity S hS
    let c := conductor S hS
    let n := leftCount S hS
    let e := embeddingDim S hS
    let β := maxApery S hS
    let B := aperyDownset S hS g hg_closure hg_pos
    let H := unnormDefectR B (fun i => (g i : ℝ)) (β : ℝ)
    let η := H / ((m : ℝ) * (β : ℝ))
    ((e : ℝ) * (n : ℝ) - (c : ℝ) = (β : ℝ) * η - ((e : ℝ) - 2) * ((m : ℝ) - 1) / 2) ∧
    ((n : ℝ) = (β : ℝ) * (1 + η) / (e : ℝ) - ((m : ℝ) - 1) / 2) := by
  intro m c n e β B H η
  have hmpos : 0 < m := multiplicity_pos S hS
  have hbeta_eq : β = c + m - 1 := maxApery_eq S hS hc
  have hbeta_pos : 0 < β := by omega
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbetaR : (β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heR_eq : (e : ℝ) = (d : ℝ) + 1 := by exact_mod_cast he
  have heR : (e : ℝ) ≠ 0 := by linarith
  have hBdown : IsDownset B := aperyDownset_isDownset S hS g hg_closure hg_pos
  have hBcard : B.card = m := card_aperyDownset S hS g hg_closure hg_pos
  have hH_eq : H = (d : ℝ) * (m : ℝ) * (β : ℝ) - ((d : ℝ) + 1) *
      ∑ r ∈ Finset.range m, (apery S hS r : ℝ) := by
    have h1 := unnormDefectR_eq hBdown (fun i => (g i : ℝ)) (β : ℝ)
    rw [hBcard, sum_weightR_aperyDownset] at h1
    exact h1
  have hcn : n ≤ c := leftCount_le_conductor S hS
  have hm1 : 1 ≤ m := hmpos
  have hbeta_cast : (β : ℝ) = (c : ℝ) + (m : ℝ) - 1 := by
    have : β + 1 = c + m := by omega
    have hcast : ((β + 1 : ℕ) : ℝ) = ((c + m : ℕ) : ℝ) := by rw [this]
    push_cast at hcast
    linarith
  have hgenus_nat := two_mul_sum_apery S hS
  have hgenus : 2 * (∑ r ∈ Finset.range m, (apery S hS r : ℝ)) =
      2 * (m : ℝ) * ((c : ℝ) - (n : ℝ)) + (m : ℝ) * ((m : ℝ) - 1) := by
    have hcast : ((2 * ∑ r ∈ Finset.range m, apery S hS r : ℕ) : ℝ) =
        ((2 * m * (c - n) + m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hgenus_nat
    push_cast [Nat.cast_sub hcn, Nat.cast_sub hm1] at hcast
    exact hcast
  have hbeta_eta : (β : ℝ) * η = H / (m : ℝ) := by
    dsimp only [η]
    field_simp
  have h2H : 2 * (H / (m : ℝ)) =
      2 * (d : ℝ) * (β : ℝ) - ((d : ℝ) + 1) * (2 * ((c : ℝ) - (n : ℝ)) + ((m : ℝ) - 1)) := by
    have hmul : 2 * H = (m : ℝ) *
        (2 * (d : ℝ) * (β : ℝ) - ((d : ℝ) + 1) * (2 * ((c : ℝ) - (n : ℝ)) + ((m : ℝ) - 1))) := by
      calc 2 * H
          = 2 * (d : ℝ) * (m : ℝ) * (β : ℝ) -
              ((d : ℝ) + 1) * (2 * ∑ r ∈ Finset.range m, (apery S hS r : ℝ)) := by
              rw [hH_eq]; ring
        _ = (m : ℝ) * (2 * (d : ℝ) * (β : ℝ) -
              ((d : ℝ) + 1) * (2 * ((c : ℝ) - (n : ℝ)) + ((m : ℝ) - 1))) := by
              rw [hgenus]; ring
    field_simp [hmR]
    linarith
  have hsurp : (e : ℝ) * (n : ℝ) - (c : ℝ) =
      (β : ℝ) * η - ((e : ℝ) - 2) * ((m : ℝ) - 1) / 2 := by
    rw [hbeta_eta]
    nlinarith [h2H, heR_eq, hbeta_cast]
  refine ⟨hsurp, ?_⟩
  have hen : (e : ℝ) * (n : ℝ) = (β : ℝ) * (1 + η) - (e : ℝ) * ((m : ℝ) - 1) / 2 := by
    nlinarith [hsurp, hbeta_cast]
  field_simp [heR] at hen ⊢
  nlinarith


end WilfDensityGap.Internal
