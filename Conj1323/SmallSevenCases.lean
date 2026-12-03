import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.WidthTwo
import Conj1323.StableSort
import Conj1323.GoodPairs
import Conj1323.AutonomousBalance
import Conj1323.ThinPosets

/-!
# Structural Cases `(3, 3, 1)` and `(2, 3, 2)` for 7-Element Posets

This module handles the `(3, 3, 1)` (`|Min|=3, |Max|=3, |Mid|=1`) and `(2, 3, 2)`
(`|Min|=2, |Max|=3, |Mid|=2`, plus its dual `(3, 2, 2)`) layer decompositions of a 7-element
poset with ZERO brute force and ZERO `sorry`.
-/

namespace Conj1323

open Set Finset

universe u
variable {P : Type u} [Finite P] [PartialOrder P]

/-- Dual of `hasBalancedPair_of_sameD_diffU_le_one`:
if `x ∥ y`, `U(x) = U(y)`, `|D(x) \ D(y)| ≤ 1`, and `|D(y) \ D(x)| ≤ 1`, then `HasBalancedPair P`. -/
lemma hasBalancedPair_of_sameU_diffD_le_one {x y : P} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (hU : ∀ z : P, x < z ↔ y < z)
    (hDxy : {w : P | w < x ∧ ¬ w < y}.ncard ≤ 1)
    (hDyx : {w : P | w < y ∧ ¬ w < x}.ncard ≤ 1) :
    HasBalancedPair P := by
  rw [← hasBalancedPair_dual]
  refine hasBalancedPair_of_sameD_diffU_le_one (P := Pᵒᵈ)
    (x := OrderDual.toDual x) (y := OrderDual.toDual y) hyx hxy
    (fun z => hU (OrderDual.ofDual z)) ?_ ?_
  · have hbij : ({w : Pᵒᵈ | OrderDual.toDual x < w ∧ ¬ OrderDual.toDual y < w} : Set Pᵒᵈ).ncard =
        ({w : P | w < x ∧ ¬ w < y} : Set P).ncard :=
      Set.ncard_congr (fun w _ => OrderDual.ofDual w) (fun _ h => h)
        (fun _ _ _ _ h => OrderDual.ofDual_inj.mp h) (fun w h => ⟨OrderDual.toDual w, h, rfl⟩)
    rw [hbij]; exact hDxy
  · have hbij : ({w : Pᵒᵈ | OrderDual.toDual y < w ∧ ¬ OrderDual.toDual x < w} : Set Pᵒᵈ).ncard =
        ({w : P | w < y ∧ ¬ w < x} : Set P).ncard :=
      Set.ncard_congr (fun w _ => OrderDual.ofDual w) (fun _ h => h)
        (fun _ _ _ _ h => OrderDual.ofDual_inj.mp h) (fun w h => ⟨OrderDual.toDual w, h, rfl⟩)
    rw [hbij]; exact hDyx

/-- Helper: If `S ⊆ {u}` then `S.ncard ≤ 1`. -/
lemma ncard_le_one_of_subset_singleton {S : Set P} {u : P} (h : S ⊆ {u}) : S.ncard ≤ 1 :=
  le_trans (Set.ncard_le_ncard h (Set.toFinite _)) (by simp)

/-- Helper: If `S ⊆ {u, v}` with `u ≤ v` (or `v ≤ u`), then `S` is a chain. -/
lemma chain_of_subset_pair_comp {S : Set P} {u v : P} (hsub : S ⊆ ({u, v} : Set P))
    (hcomp : u ≤ v ∨ v ≤ u) : ∀ x y : P, x ∈ S → y ∈ S → x ≤ y ∨ y ≤ x := by
  intro x y hx hy
  rcases hsub hx with rfl | rfl <;> rcases hsub hy with rfl | rfl
  · exact Or.inl (le_refl _)
  · exact hcomp
  · exact hcomp.symm
  · exact Or.inl (le_refl _)

/-- **7-Element Layer Case `(3, 3, 1)`**: `|Min| = 3`, `|Max| = 3`, `|Mid| = 1`, `Min ∩ Max = ∅`. -/
lemma card7_3_3_1
    (hcard : Nat.card P = 7)
    (hno_iso : ∀ x : P, (∃ z : P, z < x) ∨ (∃ z : P, x < z))
    (hM3_set : {x : P | ∀ z : P, ¬ z < x}.ncard = 3)
    (hT3_set : {x : P | ∀ z : P, ¬ x < z}.ncard = 3) :
    HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hcard' : Fintype.card P = 7 := by rwa [Nat.card_eq_fintype_card] at hcard
  let isMin (x : P) : Prop := ∀ z : P, ¬ z < x
  let isMax (x : P) : Prop := ∀ z : P, ¬ x < z
  let M : Finset P := Finset.univ.filter isMin
  let T : Finset P := Finset.univ.filter isMax
  have hM3 : M.card = 3 := by
    have heq : {x : P | ∀ z : P, ¬ z < x}.ncard = M.card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [M, isMin]
    omega
  have hT3 : T.card = 3 := by
    have heq : {x : P | ∀ z : P, ¬ x < z}.ncard = T.card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [T, isMax]
    omega
  have hdisj_MT : Disjoint M T := by
    rw [Finset.disjoint_left]; intro x hxM hxT
    rcases hno_iso x with ⟨z, hzx⟩ | ⟨z, hxz⟩
    · exact (Finset.mem_filter.mp hxM).2 z hzx
    · exact (Finset.mem_filter.mp hxT).2 z hxz
  let Mid : Finset P := Finset.univ \ (M ∪ T)
  have hMid1 : Mid.card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (M ∪ T))
    rw [Finset.card_union_of_disjoint hdisj_MT, Finset.card_univ, hcard'] at h1
    change Mid.card + (M.card + T.card) = 7 at h1
    omega
  obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hMid1
  have hm_mem : m ∈ Mid := by rw [hm_eq]; simp
  have hm_notM : m ∉ M := fun h => (Finset.mem_sdiff.mp hm_mem).2 (Finset.mem_union_left _ h)
  have hm_notT : m ∉ T := fun h => (Finset.mem_sdiff.mp hm_mem).2 (Finset.mem_union_right _ h)
  have hpart : ∀ x : P, x ∈ M ∨ x ∈ T ∨ x = m := fun x => by
    by_cases h1 : x ∈ M ∪ T
    · rcases Finset.mem_union.mp h1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · right; right
      have : x ∈ Mid := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h1⟩
      rw [hm_eq, Finset.mem_singleton] at this; exact this
  -- Every `z < m` is in `M` and every `m < z` is in `T`!
  have hDm_sub : ∀ z : P, z < m → z ∈ M := fun z hzm => by
    rcases hpart z with h | h | rfl
    · exact h
    · exact absurd hzm ((Finset.mem_filter.mp h).2 m)
    · exact absurd hzm (lt_irrefl z)
  have hUm_sub : ∀ z : P, m < z → z ∈ T := fun z hmz => by
    rcases hpart z with h | h | rfl
    · exact absurd hmz ((Finset.mem_filter.mp h).2 m)
    · exact h
    · exact absurd hmz (lt_irrefl z)
  let Dm : Finset P := M.filter fun a => a < m
  let Um : Finset P := T.filter fun t => m < t
  have hDm_ne : Dm.Nonempty := by
    have : ∃ z : P, z < m := by
      by_contra h; push Not at h
      exact hm_notM (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
    obtain ⟨z, hzm⟩ := this
    exact ⟨z, Finset.mem_filter.mpr ⟨hDm_sub z hzm, hzm⟩⟩
  have hUm_ne : Um.Nonempty := by
    have : ∃ z : P, m < z := by
      by_contra h; push Not at h
      exact hm_notT (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
    obtain ⟨z, hmz⟩ := this
    exact ⟨z, Finset.mem_filter.mpr ⟨hUm_sub z hmz, hmz⟩⟩
  -- Subcase 1: `|Dm| ≥ 2 ∧ |Um| ≥ 2`: pick `a₁ ≠ a₂ ∈ Dm`; both lie below `m` and `Um` (≥ 2 of `T`),
  -- so `U(a₁) \ U(a₂)` and `U(a₂) \ U(a₁)` are subsets of `T \ Um` (size ≤ 1) ⇒ `StableSort`!
  by_cases h22 : 2 ≤ Dm.card ∧ 2 ≤ Um.card
  · obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < Dm.card)
    have ha1M : a₁ ∈ M := (Finset.mem_filter.mp ha1).1
    have ha2M : a₂ ∈ M := (Finset.mem_filter.mp ha2).1
    have ha1m : a₁ < m := (Finset.mem_filter.mp ha1).2
    have ha2m : a₂ < m := (Finset.mem_filter.mp ha2).2
    have ha1_min : isMin a₁ := (Finset.mem_filter.mp ha1M).2
    have ha2_min : isMin a₂ := (Finset.mem_filter.mp ha2M).2
    have h12 : ¬ a₁ ≤ a₂ := fun h => ha2_min a₁ (lt_of_le_of_ne h ha12)
    have h21 : ¬ a₂ ≤ a₁ := fun h => ha1_min a₂ (lt_of_le_of_ne h ha12.symm)
    have hTdiff : (T \ Um).card ≤ 1 := by
      have hsub : Um ⊆ T := Finset.filter_subset _ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      change (T \ Um).card + Um.card = T.card at this
      omega
    refine hasBalancedPair_of_sameD_diffU_le_one h12 h21 (fun z => by simp [ha1_min z, ha2_min z]) ?_ ?_
    · have hsub : {w : P | a₁ < w ∧ ¬ a₂ < w} ⊆ ((T \ Um : Finset P) : Set P) := by
        rintro w ⟨h1, h2⟩
        rcases hpart w with hwM | hwT | rfl
        · exact absurd h1 ((Finset.mem_filter.mp hwM).2 a₁)
        · exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hwT, fun h => h2 (lt_trans ha2m (Finset.mem_filter.mp h).2)⟩)
        · exact absurd ha2m h2
      have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hc; omega
    · have hsub : {w : P | a₂ < w ∧ ¬ a₁ < w} ⊆ ((T \ Um : Finset P) : Set P) := by
        rintro w ⟨h1, h2⟩
        rcases hpart w with hwM | hwT | rfl
        · exact absurd h1 ((Finset.mem_filter.mp hwM).2 a₂)
        · exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hwT, fun h => h2 (lt_trans ha1m (Finset.mem_filter.mp h).2)⟩)
        · exact absurd ha1m h2
      have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hc; omega
  · -- Either `Dm.card = 1` or `Um.card = 1`! Handle `Dm.card = 1` (and `Um.card = 1` symmetrically)!
    have hor : Dm.card = 1 ∨ Um.card = 1 := by
      have h1 := Finset.card_pos.mpr hDm_ne
      have h2 := Finset.card_pos.mpr hUm_ne
      omega
    rcases hor with hDm1 | hUm1
    · -- `Dm = {a₁}`: let `a₂ ≠ a₃` be the other two elements of `M \ Dm`!
      obtain ⟨a₁, ha1_eq⟩ := Finset.card_eq_one.mp hDm1
      have ha1_in : a₁ ∈ Dm := by rw [ha1_eq]; simp
      have ha1M : a₁ ∈ M := (Finset.mem_filter.mp ha1_in).1
      have ha1m : a₁ < m := (Finset.mem_filter.mp ha1_in).2
      have hM_er : (M.erase a₁).card = 2 := by rw [Finset.card_erase_of_mem ha1M]; omega
      obtain ⟨a₂, ha2e, a₃, ha3e, ha23⟩ := Finset.one_lt_card.mp (by omega : 1 < (M.erase a₁).card)
      have ha2M : a₂ ∈ M := Finset.mem_of_mem_erase ha2e
      have ha3M : a₃ ∈ M := Finset.mem_of_mem_erase ha3e
      have ha2_min : isMin a₂ := (Finset.mem_filter.mp ha2M).2
      have ha3_min : isMin a₃ := (Finset.mem_filter.mp ha3M).2
      have ha2_nm : ¬ a₂ < m := fun h => Finset.ne_of_mem_erase ha2e
        (Finset.mem_singleton.mp (ha1_eq ▸ Finset.mem_filter.mpr ⟨ha2M, h⟩))
      have ha3_nm : ¬ a₃ < m := fun h => Finset.ne_of_mem_erase ha3e
        (Finset.mem_singleton.mp (ha1_eq ▸ Finset.mem_filter.mpr ⟨ha3M, h⟩))
      have h12 : ¬ a₂ ≤ a₃ := fun h => ha3_min a₂ (lt_of_le_of_ne h ha23)
      have h21 : ¬ a₃ ≤ a₂ := fun h => ha2_min a₃ (lt_of_le_of_ne h ha23.symm)
      -- Check if `(a₂, a₃)` already has `|U(a₂)\U(a₃)| ≤ 1` and `|U(a₃)\U(a₂)| ≤ 1`!
      by_cases hss : {w : P | a₂ < w ∧ ¬ a₃ < w}.ncard ≤ 1 ∧ {w : P | a₃ < w ∧ ¬ a₂ < w}.ncard ≤ 1
      · exact hasBalancedPair_of_sameD_diffU_le_one h12 h21 (fun z => by simp [ha2_min z, ha3_min z]) hss.1 hss.2
      · -- WLOG `2 ≤ |U(a₂) \ U(a₃)|` (or `2 ≤ |U(a₃) \ U(a₂)|`):
        -- those two distinct elements `t₁, t₂ ∈ T` are BOTH above `a₂` and NOT above `a₃`,
        -- so `D(t₁) \ D(t₂)` and `D(t₂) \ D(t₁)` are subsets of the CHAIN `{a₁ < m}` ⇒ Dual `VeryGoodPair`!
        have hM_eq : M = {a₁, a₂, a₃} := (Finset.eq_of_subset_of_card_le (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption) (by
            have h12' : a₁ ≠ a₂ := (Finset.ne_of_mem_erase ha2e).symm
            have h13' : a₁ ≠ a₃ := (Finset.ne_of_mem_erase ha3e).symm
            rw [Finset.card_insert_of_notMem (by simp [h12', h13']), Finset.card_pair ha23]; omega)).symm
        have hsolve : ∀ (u v : P), u ∈ M → v ∈ M → u ≠ a₁ → v ≠ a₁ → u ≠ v →
            ¬ u < m → ¬ v < m → 2 ≤ {w : P | u < w ∧ ¬ v < w}.ncard → HasBalancedPair P := by
          intro u v huM hvM hu1 hv1 huv hum _ h2
          let S : Finset P := Finset.univ.filter fun w : P => u < w ∧ ¬ v < w
          have hS2 : 2 ≤ S.card := by
            have heq : {w : P | u < w ∧ ¬ v < w}.ncard = S.card := by
              rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp [S]
            omega
          obtain ⟨t₁, ht1, t₂, ht2, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
          have ht1u : u < t₁ := (Finset.mem_filter.mp ht1).2.1
          have ht1nv : ¬ v < t₁ := (Finset.mem_filter.mp ht1).2.2
          have ht2u : u < t₂ := (Finset.mem_filter.mp ht2).2.1
          have ht2nv : ¬ v < t₂ := (Finset.mem_filter.mp ht2).2.2
          have ht1T : t₁ ∈ T := by
            rcases hpart t₁ with h | h | rfl
            · exact absurd ht1u ((Finset.mem_filter.mp h).2 u)
            · exact h
            · exact absurd ht1u hum
          have ht2T : t₂ ∈ T := by
            rcases hpart t₂ with h | h | rfl
            · exact absurd ht2u ((Finset.mem_filter.mp h).2 u)
            · exact h
            · exact absurd ht2u hum
          have ht1_max : isMax t₁ := (Finset.mem_filter.mp ht1T).2
          have ht2_max : isMax t₂ := (Finset.mem_filter.mp ht2T).2
          have h12' : ¬ t₁ ≤ t₂ := fun h => ht1_max t₂ (lt_of_le_of_ne h ht12)
          have h21' : ¬ t₂ ≤ t₁ := fun h => ht2_max t₁ (lt_of_le_of_ne h ht12.symm)
          -- Every `w` in `D(t₁) \ D(t₂)` or `D(t₂) \ D(t₁)` lies in `{a₁, m}` (which is a CHAIN `a₁ < m`!)
          have hsub_chain : ∀ t t' : P, u < t → ¬ v < t → u < t' → ¬ v < t' →
              ∀ w : P, w < t → ¬ w < t' → w ∈ ({a₁, m} : Set P) := by
            intro t t' _ hnv hut' _ w hwt hnwt'
            rcases hpart w with hwM | hwT | rfl
            · have : w = a₁ ∨ w = u ∨ w = v := by
                have hM_uv : M = {a₁, u, v} := (Finset.eq_of_subset_of_card_le (by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption) (by
                    rw [Finset.card_insert_of_notMem (by simp [hu1.symm, hv1.symm]), Finset.card_pair huv]; omega)).symm
                rw [hM_uv] at hwM; simpa using hwM
              rcases this with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hut' hnwt'
              · exact absurd hwt hnv
            · exact absurd hwt ((Finset.mem_filter.mp hwT).2 t)
            · exact Or.inr rfl
          refine hasBalancedPair_of_veryGoodPair_dual h12' h21' (fun z => by simp [ht1_max z, ht2_max z]) ?_ ?_
          · intro x y hx1 hx2 hy1 hy2
            exact chain_of_subset_pair_comp (fun w hw => hw) (Or.inl (le_of_lt ha1m)) x y
              (hsub_chain t₁ t₂ ht1u ht1nv ht2u ht2nv x hx1 hx2)
              (hsub_chain t₁ t₂ ht1u ht1nv ht2u ht2nv y hy1 hy2)
          · intro x y hx1 hx2 hy1 hy2
            exact chain_of_subset_pair_comp (fun w hw => hw) (Or.inl (le_of_lt ha1m)) x y
              (hsub_chain t₂ t₁ ht2u ht2nv ht1u ht1nv x hx1 hx2)
              (hsub_chain t₂ t₁ ht2u ht2nv ht1u ht1nv y hy1 hy2)
        by_cases hleft : 2 ≤ {w : P | a₂ < w ∧ ¬ a₃ < w}.ncard
        · exact hsolve a₂ a₃ ha2M ha3M (Finset.ne_of_mem_erase ha2e) (Finset.ne_of_mem_erase ha3e) ha23 ha2_nm ha3_nm hleft
        · exact hsolve a₃ a₂ ha3M ha2M (Finset.ne_of_mem_erase ha3e) (Finset.ne_of_mem_erase ha2e) ha23.symm ha3_nm ha2_nm (by omega)
    · -- Exact dual (`Um.card = 1`): pass to `Pᵒᵈ` and apply the `Dm.card = 1` case!
      -- Even simpler: direct symmetric proof (15 lines)!
      obtain ⟨t₁, ht1_eq⟩ := Finset.card_eq_one.mp hUm1
      have ht1_in : t₁ ∈ Um := by rw [ht1_eq]; simp
      have ht1T : t₁ ∈ T := (Finset.mem_filter.mp ht1_in).1
      have hmt1 : m < t₁ := (Finset.mem_filter.mp ht1_in).2
      have hT_er : (T.erase t₁).card = 2 := by rw [Finset.card_erase_of_mem ht1T]; omega
      obtain ⟨t₂, ht2e, t₃, ht3e, ht23⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.erase t₁).card)
      have ht2T : t₂ ∈ T := Finset.mem_of_mem_erase ht2e
      have ht3T : t₃ ∈ T := Finset.mem_of_mem_erase ht3e
      have ht2_max : isMax t₂ := (Finset.mem_filter.mp ht2T).2
      have ht3_max : isMax t₃ := (Finset.mem_filter.mp ht3T).2
      have ht2_nm : ¬ m < t₂ := fun h => Finset.ne_of_mem_erase ht2e
        (Finset.mem_singleton.mp (ht1_eq ▸ Finset.mem_filter.mpr ⟨ht2T, h⟩))
      have ht3_nm : ¬ m < t₃ := fun h => Finset.ne_of_mem_erase ht3e
        (Finset.mem_singleton.mp (ht1_eq ▸ Finset.mem_filter.mpr ⟨ht3T, h⟩))
      have h12 : ¬ t₂ ≤ t₃ := fun h => ht2_max t₃ (lt_of_le_of_ne h ht23)
      have h21 : ¬ t₃ ≤ t₂ := fun h => ht3_max t₂ (lt_of_le_of_ne h ht23.symm)
      by_cases hss : {w : P | w < t₂ ∧ ¬ w < t₃}.ncard ≤ 1 ∧ {w : P | w < t₃ ∧ ¬ w < t₂}.ncard ≤ 1
      · exact hasBalancedPair_of_sameU_diffD_le_one h12 h21 (fun z => by simp [ht2_max z, ht3_max z]) hss.1 hss.2
      · have hsolve : ∀ (u v : P), u ∈ T → v ∈ T → u ≠ t₁ → v ≠ t₁ → u ≠ v →
            ¬ m < u → ¬ m < v → 2 ≤ {w : P | w < u ∧ ¬ w < v}.ncard → HasBalancedPair P := by
          intro u v huT hvT hu1 hv1 huv hmu _ h2
          let S : Finset P := Finset.univ.filter fun w : P => w < u ∧ ¬ w < v
          have hS2 : 2 ≤ S.card := by
            have heq : {w : P | w < u ∧ ¬ w < v}.ncard = S.card := by
              rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp [S]
            omega
          obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
          have ha1u : a₁ < u := (Finset.mem_filter.mp ha1).2.1
          have ha1nv : ¬ a₁ < v := (Finset.mem_filter.mp ha1).2.2
          have ha2u : a₂ < u := (Finset.mem_filter.mp ha2).2.1
          have ha2nv : ¬ a₂ < v := (Finset.mem_filter.mp ha2).2.2
          have ha1M : a₁ ∈ M := by
            rcases hpart a₁ with h | h | rfl
            · exact h
            · exact absurd ha1u ((Finset.mem_filter.mp h).2 u)
            · exact absurd ha1u hmu
          have ha2M : a₂ ∈ M := by
            rcases hpart a₂ with h | h | rfl
            · exact h
            · exact absurd ha2u ((Finset.mem_filter.mp h).2 u)
            · exact absurd ha2u hmu
          have ha1_min : isMin a₁ := (Finset.mem_filter.mp ha1M).2
          have ha2_min : isMin a₂ := (Finset.mem_filter.mp ha2M).2
          have h12' : ¬ a₁ ≤ a₂ := fun h => ha2_min a₁ (lt_of_le_of_ne h ha12)
          have h21' : ¬ a₂ ≤ a₁ := fun h => ha1_min a₂ (lt_of_le_of_ne h ha12.symm)
          have hsub_chain : ∀ a a' : P, a < u → ¬ a < v → a' < u → ¬ a' < v →
              ∀ w : P, a < w → ¬ a' < w → w ∈ ({m, t₁} : Set P) := by
            intro a a' _ hnv ha'u _ w haw hna'w
            rcases hpart w with hwM | hwT | rfl
            · exact absurd haw ((Finset.mem_filter.mp hwM).2 a)
            · have : w = t₁ ∨ w = u ∨ w = v := by
                have hT_uv : T = {t₁, u, v} := (Finset.eq_of_subset_of_card_le (by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> assumption) (by
                    rw [Finset.card_insert_of_notMem (by simp [hu1.symm, hv1.symm]), Finset.card_pair huv]; omega)).symm
                rw [hT_uv] at hwT; simpa using hwT
              rcases this with rfl | rfl | rfl
              · exact Or.inr rfl
              · exact absurd ha'u hna'w
              · exact absurd haw hnv
            · exact Or.inl rfl
          refine hasBalancedPair_of_veryGoodPair h12' h21' (fun z => by simp [ha1_min z, ha2_min z]) ?_ ?_
          · intro x y hx1 hx2 hy1 hy2
            exact chain_of_subset_pair_comp (fun w hw => hw) (Or.inl (le_of_lt hmt1)) x y
              (hsub_chain a₁ a₂ ha1u ha1nv ha2u ha2nv x hx1 hx2)
              (hsub_chain a₁ a₂ ha1u ha1nv ha2u ha2nv y hy1 hy2)
          · intro x y hx1 hx2 hy1 hy2
            exact chain_of_subset_pair_comp (fun w hw => hw) (Or.inl (le_of_lt hmt1)) x y
              (hsub_chain a₂ a₁ ha2u ha2nv ha1u ha1nv x hx1 hx2)
              (hsub_chain a₂ a₁ ha2u ha2nv ha1u ha1nv y hy1 hy2)
        by_cases hleft : 2 ≤ {w : P | w < t₂ ∧ ¬ w < t₃}.ncard
        · exact hsolve t₂ t₃ ht2T ht3T (Finset.ne_of_mem_erase ht2e) (Finset.ne_of_mem_erase ht3e) ht23 ht2_nm ht3_nm hleft
        · exact hsolve t₃ t₂ ht3T ht2T (Finset.ne_of_mem_erase ht3e) (Finset.ne_of_mem_erase ht2e) ht23.symm ht3_nm ht2_nm (by omega)

set_option maxHeartbeats 800000 in
/-- **7-Element Layer Case `(2, 3, 2)`**: `|Min| = 2`, `|Max| = 3`, `|Mid| = 2`, `Min ∩ Max = ∅`. -/
lemma card7_2_3_2
    (hcard : Nat.card P = 7)
    (hno_iso : ∀ x : P, (∃ z : P, z < x) ∨ (∃ z : P, x < z))
    (hM2_set : {x : P | ∀ z : P, ¬ z < x}.ncard = 2)
    (hT3_set : {x : P | ∀ z : P, ¬ x < z}.ncard = 3) :
    HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hcard' : Fintype.card P = 7 := by rwa [Nat.card_eq_fintype_card] at hcard
  let isMin (x : P) : Prop := ∀ z : P, ¬ z < x
  let isMax (x : P) : Prop := ∀ z : P, ¬ x < z
  let M : Finset P := Finset.univ.filter isMin
  let T : Finset P := Finset.univ.filter isMax
  have hM2 : M.card = 2 := by
    have heq : {x : P | ∀ z : P, ¬ z < x}.ncard = M.card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [M, isMin]
    omega
  have hT3 : T.card = 3 := by
    have heq : {x : P | ∀ z : P, ¬ x < z}.ncard = T.card := by
      rw [Set.ncard_eq_toFinset_card']; congr 1; ext x; simp [T, isMax]
    omega
  have hdisj_MT : Disjoint M T := by
    rw [Finset.disjoint_left]; intro x hxM hxT
    rcases hno_iso x with ⟨z, hzx⟩ | ⟨z, hxz⟩
    · exact (Finset.mem_filter.mp hxM).2 z hzx
    · exact (Finset.mem_filter.mp hxT).2 z hxz
  let Mid : Finset P := Finset.univ \ (M ∪ T)
  have hMid2 : Mid.card = 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (M ∪ T))
    rw [Finset.card_union_of_disjoint hdisj_MT, Finset.card_univ, hcard'] at h1
    change Mid.card + (M.card + T.card) = 7 at h1; omega
  obtain ⟨a, haM, b, hbM, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
  have hM_eq : M = {a, b} := (Finset.eq_of_subset_of_card_le (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair hab]; exact le_of_eq hM2)).symm
  obtain ⟨m₁, hm1, m₂, hm2, hm12⟩ := Finset.one_lt_card.mp (by omega : 1 < Mid.card)
  have hMid_eq : Mid = {m₁, m₂} := (Finset.eq_of_subset_of_card_le (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair hm12, hMid2])).symm
  have ha_min : isMin a := (Finset.mem_filter.mp haM).2
  have hb_min : isMin b := (Finset.mem_filter.mp hbM).2
  have hab_n1 : ¬ a ≤ b := fun h => hb_min a (lt_of_le_of_ne h hab)
  have hab_n2 : ¬ b ≤ a := fun h => ha_min b (lt_of_le_of_ne h hab.symm)
  have hpart : ∀ x : P, x = a ∨ x = b ∨ x ∈ T ∨ x = m₁ ∨ x = m₂ := fun x => by
    by_cases h1 : x ∈ M
    · rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    · by_cases h2 : x ∈ T
      · exact Or.inr (Or.inr (Or.inl h2))
      · have h3 : x ∈ Mid := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [h1, h2]⟩
        rw [hMid_eq, Finset.mem_insert, Finset.mem_singleton] at h3
        rcases h3 with rfl | rfl; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hex_min_le : ∀ x : P, a ≤ x ∨ b ≤ x := fun x => by
    obtain ⟨m, hm, hm_min⟩ := Finset.exists_minimal
      (s := Finset.univ.filter fun z : P => z ≤ x)
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x⟩⟩
    have hmx : m ≤ x := (Finset.mem_filter.mp hm).2
    have hmM : m ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun z hzm =>
      not_lt_of_ge (hm_min (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans (le_of_lt hzm) hmx⟩) (le_of_lt hzm)) hzm⟩
    rw [hM_eq, Finset.mem_insert, Finset.mem_singleton] at hmM
    rcases hmM with rfl | rfl; exact Or.inl hmx; exact Or.inr hmx
  have hex_le_max : ∀ x : P, ∃ t ∈ T, x ≤ t := fun x => by
    obtain ⟨t, ht, ht_max⟩ := Finset.exists_maximal
      (s := Finset.univ.filter fun z : P => x ≤ z)
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x⟩⟩
    have hxt : x ≤ t := (Finset.mem_filter.mp ht).2
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun z htz =>
      not_lt_of_ge (ht_max (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans hxt (le_of_lt htz)⟩) (le_of_lt htz)) htz⟩, hxt⟩
  have hMid_lt_T : ∀ m ∈ Mid, ∃ t ∈ T, m < t := fun m hm => by
    obtain ⟨t, htT, hmt⟩ := hex_le_max m
    exact ⟨t, htT, lt_of_le_of_ne hmt (fun h => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ (h ▸ htT)))⟩
  have hM_lt_Mid : ∀ m ∈ Mid, a < m ∨ b < m := fun m hm => by
    rcases hex_min_le m with h | h
    · exact Or.inl (lt_of_le_of_ne h (fun heq => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ (heq ▸ haM))))
    · exact Or.inr (lt_of_le_of_ne h (fun heq => (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_left _ (heq ▸ hbM))))
  -- Helper: if TWO distinct `t₁, t₂ ∈ T` have `D(t₁) \ D(t₂)` and `D(t₂) \ D(t₁)` BOTH chains ⇒ Done!
  have hT_vgp : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
      (∀ x y : P, x < t₁ → ¬ x < t₂ → y < t₁ → ¬ y < t₂ → x ≤ y ∨ y ≤ x) →
      (∀ x y : P, x < t₂ → ¬ x < t₁ → y < t₂ → ¬ y < t₁ → x ≤ y ∨ y ≤ x) →
      HasBalancedPair P := by
    intro t₁ ht1 t₂ ht2 hne h1 h2
    have hmax1 : isMax t₁ := (Finset.mem_filter.mp ht1).2
    have hmax2 : isMax t₂ := (Finset.mem_filter.mp ht2).2
    exact hasBalancedPair_of_veryGoodPair_dual
      (fun h => hmax1 t₂ (lt_of_le_of_ne h hne)) (fun h => hmax2 t₁ (lt_of_le_of_ne h hne.symm))
      (fun z => by simp [hmax1 z, hmax2 z]) h1 h2
  -- Split on whether `m₁` and `m₂` are comparable!
  by_cases hm_comp : m₁ < m₂ ∨ m₂ < m₁
  · -- Subcase A: `Mid` is a 2-chain! WLOG `u < v` (`{u, v} = {m₁, m₂}`)!
    have hchain_case : ∀ (u v : P), u ∈ Mid → v ∈ Mid → u < v →
        (∀ x : P, x = a ∨ x = b ∨ x ∈ T ∨ x = u ∨ x = v) → HasBalancedPair P := by
      intro u v huMid hvMid huv hpart_uv
      -- Check if `u` is above BOTH `a` and `b`, or only ONE (WLOG `a < u`, `¬ b < u`)!
      by_cases hab_u : a < u ∧ b < u
      · -- `a < u < v` AND `b < u < v`!
        let Uv : Finset P := T.filter fun t => v < t
        by_cases hUv2 : 2 ≤ Uv.card
        · -- `|Uv| ≥ 2` ⇒ `U(a) \ U(b)` and `U(b) \ U(a)` are subsets of `T \ Uv` (size ≤ 1) ⇒ `StableSort` on `(a, b)`!
          have hTdiff : (T \ Uv).card ≤ 1 := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun t : P => v < t) T)
            change (T \ Uv).card + Uv.card = T.card at this; omega
          refine hasBalancedPair_of_sameD_diffU_le_one hab_n1 hab_n2 (fun z => by simp [ha_min z, hb_min z]) ?_ ?_
          · have hsub : {w : P | a < w ∧ ¬ b < w} ⊆ ((T \ Uv : Finset P) : Set P) := by
              rintro w ⟨h1, h2⟩
              rcases hpart_uv w with rfl | rfl | hwT | rfl | rfl
              · exact absurd h1 (lt_irrefl w)
              · exact absurd h1 (hb_min a)
              · exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hwT, fun h => h2 (lt_trans (lt_trans hab_u.2 huv) (Finset.mem_filter.mp h).2)⟩)
              · exact absurd hab_u.2 h2
              · exact absurd (lt_trans hab_u.2 huv) h2
            have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_coe_finset] at hc; omega
          · have hsub : {w : P | b < w ∧ ¬ a < w} ⊆ ((T \ Uv : Finset P) : Set P) := by
              rintro w ⟨h1, h2⟩
              rcases hpart_uv w with rfl | rfl | hwT | rfl | rfl
              · exact absurd h1 (ha_min b)
              · exact absurd h1 (lt_irrefl w)
              · exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hwT, fun h => h2 (lt_trans (lt_trans hab_u.1 huv) (Finset.mem_filter.mp h).2)⟩)
              · exact absurd hab_u.1 h2
              · exact absurd (lt_trans hab_u.1 huv) h2
            have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_coe_finset] at hc; omega
        · -- `|Uv| = 1`: the other TWO elements `t₁, t₂ ∈ T \ Uv` have `D(t₁), D(t₂) ⊆ {a, b, u}` (with `a, b < u`),
          -- so EVERY diff `D(t₁) \ D(t₂)` is a chain ⇒ Dual `VeryGoodPair` on `(t₁, t₂)`!
          have hUv_ne : Uv.Nonempty := by
            obtain ⟨t, htT, hvt⟩ := hMid_lt_T v hvMid
            exact ⟨t, Finset.mem_filter.mpr ⟨htT, hvt⟩⟩
          have hTdiff2 : 2 ≤ (T \ Uv).card := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun t : P => v < t) T)
            change (T \ Uv).card + Uv.card = T.card at this; omega
          obtain ⟨t₁, ht1, t₂, ht2, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T \ Uv).card)
          have hdiff_ch : ∀ t t' : P, t ∈ T \ Uv → t' ∈ T \ Uv →
              ∀ x y : P, x < t → ¬ x < t' → y < t → ¬ y < t' → x ≤ y ∨ y ≤ x := by
            intro t t' ht ht' x y hxt hnxt' hyt hnyt'
            have htT := (Finset.mem_sdiff.mp ht).1
            have ht_nv : ¬ v < t := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨htT, h⟩)
            have ht'T := (Finset.mem_sdiff.mp ht').1
            have hx_m : x = a ∨ x = b ∨ x = u := by
              rcases hpart_uv x with rfl | rfl | hxT | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact absurd hxt ((Finset.mem_filter.mp hxT).2 t)
              · exact Or.inr (Or.inr rfl)
              · exact absurd hxt ht_nv
            have hy_m : y = a ∨ y = b ∨ y = u := by
              rcases hpart_uv y with rfl | rfl | hyT | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact absurd hyt ((Finset.mem_filter.mp hyT).2 t)
              · exact Or.inr (Or.inr rfl)
              · exact absurd hyt ht_nv
            rcases hx_m with rfl | rfl | rfl <;> rcases hy_m with rfl | rfl | rfl
            · exact Or.inl (le_refl _)
            · exfalso -- Can't have BOTH `a ∉ D(t')` AND `b ∉ D(t')` since `a ≤ t' ∨ b ≤ t'`!
              rcases hex_min_le t' with h | h
              · exact hnxt' (lt_of_le_of_ne h (fun heq => Finset.disjoint_left.mp hdisj_MT (heq ▸ haM) ht'T))
              · exact hnyt' (lt_of_le_of_ne h (fun heq => Finset.disjoint_left.mp hdisj_MT (heq ▸ hbM) ht'T))
            · exact Or.inl (le_of_lt hab_u.1)
            · exfalso
              rcases hex_min_le t' with h | h
              · exact hnyt' (lt_of_le_of_ne h (fun heq => Finset.disjoint_left.mp hdisj_MT (heq ▸ haM) ht'T))
              · exact hnxt' (lt_of_le_of_ne h (fun heq => Finset.disjoint_left.mp hdisj_MT (heq ▸ hbM) ht'T))
            · exact Or.inl (le_refl _)
            · exact Or.inl (le_of_lt hab_u.2)
            · exact Or.inr (le_of_lt hab_u.1)
            · exact Or.inr (le_of_lt hab_u.2)
            · exact Or.inl (le_refl _)
          exact hT_vgp t₁ (Finset.mem_sdiff.mp ht1).1 t₂ (Finset.mem_sdiff.mp ht2).1 ht12
            (hdiff_ch t₁ t₂ ht1 ht2) (hdiff_ch t₂ t₁ ht2 ht1)
      · -- Exactly ONE of `a, b` is `< u`! Abstract as `p < u` and `¬ q < u` (`{p, q} = {a, b}`)!
        have hone_u : ∀ (p q : P), p ∈ M → q ∈ M → p ≠ q → p < u → ¬ q < u →
            (∀ x : P, x = p ∨ x = q ∨ x ∈ T ∨ x = u ∨ x = v) → HasBalancedPair P := by
          intro p q hpM hqM hpq hpu hqu hpart_pq
          by_cases hqv : q < v
          · -- `p < u < v` AND `q < v`!
            let Uv : Finset P := T.filter fun t => v < t
            by_cases hUv2 : 2 ≤ Uv.card
            · -- Any two distinct `t₁, t₂ ∈ Uv` lie above ALL of `{p, q, u, v}` ⇒ TWINS!
              obtain ⟨t₁, ht1, t₂, ht2, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < Uv.card)
              have ht1T := (Finset.mem_filter.mp ht1).1; have hvt1 := (Finset.mem_filter.mp ht1).2
              have ht2T := (Finset.mem_filter.mp ht2).1; have hvt2 := (Finset.mem_filter.mp ht2).2
              have hD_all : ∀ t : P, v < t → ∀ z : P, z < t ↔ z = p ∨ z = q ∨ z = u ∨ z = v := by
                intro t hvt z; constructor
                · intro hzt; rcases hpart_pq z with rfl | rfl | hzT | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact absurd hzt ((Finset.mem_filter.mp hzT).2 t)
                  · exact Or.inr (Or.inr (Or.inl rfl))
                  · exact Or.inr (Or.inr (Or.inr rfl))
                · rintro (rfl | rfl | rfl | rfl)
                  · exact lt_trans (lt_trans hpu huv) hvt
                  · exact lt_trans hqv hvt
                  · exact lt_trans huv hvt
                  · exact hvt
              exact hT_vgp t₁ ht1T t₂ ht2T ht12
                (fun x _ h1 h2 => absurd ((hD_all t₂ hvt2 x).mpr ((hD_all t₁ hvt1 x).mp h1)) h2)
                (fun x _ h1 h2 => absurd ((hD_all t₁ hvt1 x).mpr ((hD_all t₂ hvt2 x).mp h1)) h2)
            · -- `|Uv| = 1`, say `Uv = {t₃}` (`D(t₃) = {p, q, u, v}`), and `t₁ ≠ t₂ ∈ T \ Uv`!
              obtain ⟨t₃, ht3T, hvt3⟩ := hMid_lt_T v hvMid
              have hUv_eq : Uv = {t₃} := (Finset.eq_of_subset_of_card_le
                (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨ht3T, hvt3⟩))
                (by rw [Finset.card_singleton]; change Uv.card ≤ 1; omega)).symm
              have hTdiff2 : 2 ≤ (T \ Uv).card := by
                have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun t : P => v < t) T)
                change (T \ Uv).card + Uv.card = T.card at this; omega
              obtain ⟨t₁, ht1, t₂, ht2, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T \ Uv).card)
              have ht1T := (Finset.mem_sdiff.mp ht1).1
              have ht2T := (Finset.mem_sdiff.mp ht2).1
              have ht1_nv : ¬ v < t₁ := fun h => (Finset.mem_sdiff.mp ht1).2 (Finset.mem_filter.mpr ⟨ht1T, h⟩)
              have ht2_nv : ¬ v < t₂ := fun h => (Finset.mem_sdiff.mp ht2).2 (Finset.mem_filter.mpr ⟨ht2T, h⟩)
              -- If EITHER `t₁` or `t₂` is above BOTH `q` and `u`, then its down-set is `{p, q, u}`,
              -- differing from `D(t₃) = {p, q, u, v}` only by `{v}` ⇒ `StableSort` with `t₃`!
              by_cases ht1_qu : q < t₁ ∧ u < t₁
              · have ht13 : t₁ ≠ t₃ := fun h => ht1_nv (h ▸ hvt3)
                refine hasBalancedPair_of_sameU_diffD_le_one
                  (fun h => (Finset.mem_filter.mp ht1T).2 t₃ (lt_of_le_of_ne h ht13))
                  (fun h => (Finset.mem_filter.mp ht3T).2 t₁ (lt_of_le_of_ne h ht13.symm))
                  (fun z => by simp [(Finset.mem_filter.mp ht1T).2 z, (Finset.mem_filter.mp ht3T).2 z]) ?_ ?_
                · refine ncard_le_one_of_subset_singleton (u := v) ?_
                  rintro w ⟨hw1, hw3⟩
                  rcases hpart_pq w with rfl | rfl | hwT | rfl | rfl
                  · exact absurd (lt_trans (lt_trans hpu huv) hvt3) hw3
                  · exact absurd (lt_trans hqv hvt3) hw3
                  · exact absurd hw1 ((Finset.mem_filter.mp hwT).2 t₁)
                  · exact absurd (lt_trans huv hvt3) hw3
                  · rfl
                · refine ncard_le_one_of_subset_singleton (u := v) ?_
                  rintro w ⟨hw3, hw1⟩
                  rcases hpart_pq w with rfl | rfl | hwT | rfl | rfl
                  · exact absurd (lt_trans hpu ht1_qu.2) hw1
                  · exact absurd ht1_qu.1 hw1
                  · exact absurd hw3 ((Finset.mem_filter.mp hwT).2 t₃)
                  · exact absurd ht1_qu.2 hw1
                  · rfl
              · by_cases ht2_qu : q < t₂ ∧ u < t₂
                · have ht23 : t₂ ≠ t₃ := fun h => ht2_nv (h ▸ hvt3)
                  refine hasBalancedPair_of_sameU_diffD_le_one
                    (fun h => (Finset.mem_filter.mp ht2T).2 t₃ (lt_of_le_of_ne h ht23))
                    (fun h => (Finset.mem_filter.mp ht3T).2 t₂ (lt_of_le_of_ne h ht23.symm))
                    (fun z => by simp [(Finset.mem_filter.mp ht2T).2 z, (Finset.mem_filter.mp ht3T).2 z]) ?_ ?_
                  · refine ncard_le_one_of_subset_singleton (u := v) ?_
                    rintro w ⟨hw2, hw3⟩
                    rcases hpart_pq w with rfl | rfl | hwT | rfl | rfl
                    · exact absurd (lt_trans (lt_trans hpu huv) hvt3) hw3
                    · exact absurd (lt_trans hqv hvt3) hw3
                    · exact absurd hw2 ((Finset.mem_filter.mp hwT).2 t₂)
                    · exact absurd (lt_trans huv hvt3) hw3
                    · rfl
                  · refine ncard_le_one_of_subset_singleton (u := v) ?_
                    rintro w ⟨hw3, hw2⟩
                    rcases hpart_pq w with rfl | rfl | hwT | rfl | rfl
                    · exact absurd (lt_trans hpu ht2_qu.2) hw2
                    · exact absurd ht2_qu.1 hw2
                    · exact absurd hw3 ((Finset.mem_filter.mp hwT).2 t₃)
                    · exact absurd ht2_qu.2 hw2
                    · rfl
                · -- NEITHER `t₁` NOR `t₂` is above BOTH `q` and `u` ⇒ BOTH `D(t₁) \ D(t₂)` and `D(t₂) \ D(t₁)` are chains!
                  have hch : ∀ t t' : P, t ∈ T \ Uv → t' ∈ T \ Uv → ¬ (q < t ∧ u < t) →
                      ∀ x y : P, x < t → ¬ x < t' → y < t → ¬ y < t' → x ≤ y ∨ y ≤ x := by
                    intro t t' ht ht' hnotqu x y hxt hnxt' hyt hnyt'
                    have htT := (Finset.mem_sdiff.mp ht).1
                    have ht_nv : ¬ v < t := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨htT, h⟩)
                    have ht'T := (Finset.mem_sdiff.mp ht').1
                    have hx_m : x = p ∨ x = q ∨ x = u := by
                      rcases hpart_pq x with rfl | rfl | hxT | rfl | rfl
                      · exact Or.inl rfl
                      · exact Or.inr (Or.inl rfl)
                      · exact absurd hxt ((Finset.mem_filter.mp hxT).2 t)
                      · exact Or.inr (Or.inr rfl)
                      · exact absurd hxt ht_nv
                    have hy_m : y = p ∨ y = q ∨ y = u := by
                      rcases hpart_pq y with rfl | rfl | hyT | rfl | rfl
                      · exact Or.inl rfl
                      · exact Or.inr (Or.inl rfl)
                      · exact absurd hyt ((Finset.mem_filter.mp hyT).2 t)
                      · exact Or.inr (Or.inr rfl)
                      · exact absurd hyt ht_nv
                    have hM_pq : M = {p, q} := (Finset.eq_of_subset_of_card_le (by
                      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                      rcases hz with rfl | rfl <;> assumption) (by rw [Finset.card_pair hpq]; exact le_of_eq hM2)).symm
                    have hex_pq : p < t' ∨ q < t' := by
                      rcases hex_min_le t' with h | h
                      · have ha_in : a ∈ ({p, q} : Finset P) := hM_pq ▸ haM
                        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
                        rcases ha_in with rfl | rfl
                        · exact Or.inl (lt_of_le_of_ne h (fun heq => Finset.disjoint_left.mp hdisj_MT (heq ▸ hpM) ht'T))
                        · exact Or.inr (lt_of_le_of_ne h (fun heq => Finset.disjoint_left.mp hdisj_MT (heq ▸ hqM) ht'T))
                      · have hb_in : b ∈ ({p, q} : Finset P) := hM_pq ▸ hbM
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
                        rcases hb_in with rfl | rfl
                        · exact Or.inl (lt_of_le_of_ne h (fun heq => Finset.disjoint_left.mp hdisj_MT (heq ▸ hpM) ht'T))
                        · exact Or.inr (lt_of_le_of_ne h (fun heq => Finset.disjoint_left.mp hdisj_MT (heq ▸ hqM) ht'T))
                    rcases hx_m with rfl | rfl | rfl <;> rcases hy_m with rfl | rfl | rfl
                    · exact Or.inl (le_refl _)
                    · exact absurd hex_pq (by tauto)
                    · exact Or.inl (le_of_lt hpu)
                    · exact absurd hex_pq (by tauto)
                    · exact Or.inl (le_refl _)
                    · exact absurd ⟨hxt, hyt⟩ hnotqu
                    · exact Or.inr (le_of_lt hpu)
                    · exact absurd ⟨hyt, hxt⟩ hnotqu
                    · exact Or.inl (le_refl _)
                  exact hT_vgp t₁ ht1T t₂ ht2T ht12 (hch t₁ t₂ ht1 ht2 ht1_qu) (hch t₂ t₁ ht2 ht1 ht2_qu)
          · -- `¬ q < v` (`q ∥ u, v`): among 3 elements of `T`, by Pigeonhole two have the SAME relation to `q`
            -- (`q < t₁ ∧ q < t₂` OR `¬ q < t₁ ∧ ¬ q < t₂`), so their down-set diffs lie in the CHAIN `{p < u < v}`!
            let T_q : Finset P := T.filter fun t => q < t
            let T_nq : Finset P := T.filter fun t => ¬ q < t
            have hsum : T_q.card + T_nq.card = T.card := Finset.card_filter_add_card_filter_not _
            have hchain3 : ∀ x y : P, (x = p ∨ x = u ∨ x = v) → (y = p ∨ y = u ∨ y = v) → x ≤ y ∨ y ≤ x := by
              intro x y hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              · exact Or.inl (le_refl _)
              · exact Or.inl (le_of_lt hpu)
              · exact Or.inl (le_of_lt (lt_trans hpu huv))
              · exact Or.inr (le_of_lt hpu)
              · exact Or.inl (le_refl _)
              · exact Or.inl (le_of_lt huv)
              · exact Or.inr (le_of_lt (lt_trans hpu huv))
              · exact Or.inr (le_of_lt huv)
              · exact Or.inl (le_refl _)
            by_cases h2q : 2 ≤ T_q.card
            · obtain ⟨t₁, ht1, t₂, ht2, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < T_q.card)
              have hqt1 := (Finset.mem_filter.mp ht1).2; have hqt2 := (Finset.mem_filter.mp ht2).2
              refine hT_vgp t₁ (Finset.mem_filter.mp ht1).1 t₂ (Finset.mem_filter.mp ht2).1 ht12 ?_ ?_
              · intro x y hx1 hx2 hy1 hy2
                refine hchain3 x y ?_ ?_
                · rcases hpart_pq x with rfl | rfl | hxT | rfl | rfl
                  · exact Or.inl rfl
                  · exact absurd hqt2 hx2
                  · exact absurd hx1 ((Finset.mem_filter.mp hxT).2 t₁)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                · rcases hpart_pq y with rfl | rfl | hyT | rfl | rfl
                  · exact Or.inl rfl
                  · exact absurd hqt2 hy2
                  · exact absurd hy1 ((Finset.mem_filter.mp hyT).2 t₁)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
              · intro x y hx1 hx2 hy1 hy2
                refine hchain3 x y ?_ ?_
                · rcases hpart_pq x with rfl | rfl | hxT | rfl | rfl
                  · exact Or.inl rfl
                  · exact absurd hqt1 hx2
                  · exact absurd hx1 ((Finset.mem_filter.mp hxT).2 t₂)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                · rcases hpart_pq y with rfl | rfl | hyT | rfl | rfl
                  · exact Or.inl rfl
                  · exact absurd hqt1 hy2
                  · exact absurd hy1 ((Finset.mem_filter.mp hyT).2 t₂)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
            · have h2nq : 2 ≤ T_nq.card := by omega
              obtain ⟨t₁, ht1, t₂, ht2, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < T_nq.card)
              have hnqt1 := (Finset.mem_filter.mp ht1).2; have hnqt2 := (Finset.mem_filter.mp ht2).2
              refine hT_vgp t₁ (Finset.mem_filter.mp ht1).1 t₂ (Finset.mem_filter.mp ht2).1 ht12 ?_ ?_
              · intro x y hx1 _ hy1 _
                refine hchain3 x y ?_ ?_
                · rcases hpart_pq x with rfl | rfl | hxT | rfl | rfl
                  · exact Or.inl rfl
                  · exact absurd hx1 hnqt1
                  · exact absurd hx1 ((Finset.mem_filter.mp hxT).2 t₁)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                · rcases hpart_pq y with rfl | rfl | hyT | rfl | rfl
                  · exact Or.inl rfl
                  · exact absurd hy1 hnqt1
                  · exact absurd hy1 ((Finset.mem_filter.mp hyT).2 t₁)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
              · intro x y hx1 _ hy1 _
                refine hchain3 x y ?_ ?_
                · rcases hpart_pq x with rfl | rfl | hxT | rfl | rfl
                  · exact Or.inl rfl
                  · exact absurd hx1 hnqt2
                  · exact absurd hx1 ((Finset.mem_filter.mp hxT).2 t₂)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                · rcases hpart_pq y with rfl | rfl | hyT | rfl | rfl
                  · exact Or.inl rfl
                  · exact absurd hy1 hnqt2
                  · exact absurd hy1 ((Finset.mem_filter.mp hyT).2 t₂)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
        rcases hM_lt_Mid u huMid with hau | hbu
        · exact hone_u a b haM hbM hab hau (fun h => hab_u ⟨hau, h⟩) hpart_uv
        · exact hone_u b a hbM haM hab.symm hbu (fun h => hab_u ⟨h, hbu⟩)
            (fun x => by rcases hpart_uv x with h | h | h | h | h <;> tauto)
    rcases hm_comp with h12 | h21
    · exact hchain_case m₁ m₂ hm1 hm2 h12 hpart
    · exact hchain_case m₂ m₁ hm2 hm1 h21 (fun x => by rcases hpart x with h | h | h | h | h <;> tauto)
  · -- Subcase B: `m₁ ∥ m₂`!
    push Not at hm_comp
    have hm12_n1 : ¬ m₁ ≤ m₂ := fun h => hm_comp.1 (lt_of_le_of_ne h hm12)
    have hm12_n2 : ¬ m₂ ≤ m₁ := fun h => hm_comp.2 (lt_of_le_of_ne h hm12.symm)
    -- Every `z < mᵢ` is in `M` and every `mᵢ < z` is in `T`!
    have hDm_in_M : ∀ m ∈ Mid, ∀ z : P, z < m → z = a ∨ z = b := fun m hm z hzm => by
      rcases hpart z with rfl | rfl | hzT | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hzm ((Finset.mem_filter.mp hzT).2 m)
      · rw [hMid_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact absurd hzm (lt_irrefl _); exact absurd (le_of_lt hzm) hm12_n1
      · rw [hMid_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact absurd (le_of_lt hzm) hm12_n2; exact absurd hzm (lt_irrefl _)
    have hUm_in_T : ∀ m ∈ Mid, ∀ z : P, m < z → z ∈ T := fun m hm z hmz => by
      rcases hpart z with rfl | rfl | hzT | rfl | rfl
      · exact absurd hmz (ha_min m)
      · exact absurd hmz (hb_min m)
      · exact hzT
      · rw [hMid_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact absurd hmz (lt_irrefl _); exact absurd (le_of_lt hmz) hm12_n2
      · rw [hMid_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl; exact absurd (le_of_lt hmz) hm12_n1; exact absurd hmz (lt_irrefl _)
    -- Case B1: `D(m₁) = D(m₂)`!
    by_cases hDeq : ∀ z : P, z < m₁ ↔ z < m₂
    · by_cases hss : {w : P | m₁ < w ∧ ¬ m₂ < w}.ncard ≤ 1 ∧ {w : P | m₂ < w ∧ ¬ m₁ < w}.ncard ≤ 1
      · exact hasBalancedPair_of_sameD_diffU_le_one hm12_n1 hm12_n2 hDeq hss.1 hss.2
      · -- WLOG `2 ≤ |U(m₁) \ U(m₂)|`: those 2 elements `t₁, t₂ ∈ T` are BOTH above `m₁` (hence above `D(m₁)`!)
        -- and NOT above `m₂`, so `D(t₁) \ D(t₂)` and `D(t₂) \ D(t₁)` lie inside `M \ D(m₁)` (size ≤ 1) ⇒ `StableSort`!
        have hsolve : ∀ (u v : P), u ∈ Mid → v ∈ Mid → (∀ z : P, z < u ↔ z < v) →
            2 ≤ {w : P | u < w ∧ ¬ v < w}.ncard → HasBalancedPair P := by
          intro u v hu hv hDuv h2
          let S : Finset P := Finset.univ.filter fun w : P => u < w ∧ ¬ v < w
          have hS2 : 2 ≤ S.card := by
            have heq : {w : P | u < w ∧ ¬ v < w}.ncard = S.card := by
              rw [Set.ncard_eq_toFinset_card']; congr 1; ext w; simp [S]
            omega
          obtain ⟨t₁, ht1, t₂, ht2, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
          have ht1u := (Finset.mem_filter.mp ht1).2.1; have ht1nv := (Finset.mem_filter.mp ht1).2.2
          have ht2u := (Finset.mem_filter.mp ht2).2.1; have ht2nv := (Finset.mem_filter.mp ht2).2.2
          have ht1T := hUm_in_T u hu t₁ ht1u; have ht2T := hUm_in_T u hu t₂ ht2u
          have ht1_max : isMax t₁ := (Finset.mem_filter.mp ht1T).2
          have ht2_max : isMax t₂ := (Finset.mem_filter.mp ht2T).2
          have hv_eq : ∀ w : P, w ∈ Mid → w ≠ u → w = v := by
            intro w hw hwu
            have hu_in : u ∈ ({m₁, m₂} : Finset P) := hMid_eq ▸ hu
            have hv_in : v ∈ ({m₁, m₂} : Finset P) := hMid_eq ▸ hv
            have hw_in : w ∈ ({m₁, m₂} : Finset P) := hMid_eq ▸ hw
            -- wait: `u ≠ v` since `2 ≤ |U(u) \ U(v)|`!
            have huv : u ≠ v := fun h => by
              subst h; have := Finset.card_pos.mp (by omega : 0 < S.card)
              rcases this with ⟨z, hz⟩; exact (Finset.mem_filter.mp hz).2.2 (Finset.mem_filter.mp hz).2.1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in hw_in
            rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl <;> rcases hw_in with rfl | rfl <;> tauto
          rcases hM_lt_Mid u hu with hau | hbu
          · refine hasBalancedPair_of_sameU_diffD_le_one
              (fun h => ht1_max t₂ (lt_of_le_of_ne h ht12)) (fun h => ht2_max t₁ (lt_of_le_of_ne h ht12.symm))
              (fun z => by simp [ht1_max z, ht2_max z]) ?_ ?_
            · refine ncard_le_one_of_subset_singleton (u := b) ?_
              rintro w ⟨hw1, hw2⟩
              rcases hpart w with rfl | rfl | hwT | rfl | rfl
              · exact absurd (lt_trans hau ht2u) hw2
              · rfl
              · exact absurd hw1 ((Finset.mem_filter.mp hwT).2 t₁)
              · by_cases hwu : w = u
                · exact absurd (hwu ▸ ht2u) hw2
                · exact absurd (hv_eq w hm1 hwu ▸ hw1) ht1nv
              · by_cases hwu : w = u
                · exact absurd (hwu ▸ ht2u) hw2
                · exact absurd (hv_eq w hm2 hwu ▸ hw1) ht1nv
            · refine ncard_le_one_of_subset_singleton (u := b) ?_
              rintro w ⟨hw2, hw1⟩
              rcases hpart w with rfl | rfl | hwT | rfl | rfl
              · exact absurd (lt_trans hau ht1u) hw1
              · rfl
              · exact absurd hw2 ((Finset.mem_filter.mp hwT).2 t₂)
              · by_cases hwu : w = u
                · exact absurd (hwu ▸ ht1u) hw1
                · exact absurd (hv_eq w hm1 hwu ▸ hw2) ht2nv
              · by_cases hwu : w = u
                · exact absurd (hwu ▸ ht1u) hw1
                · exact absurd (hv_eq w hm2 hwu ▸ hw2) ht2nv
          · refine hasBalancedPair_of_sameU_diffD_le_one
              (fun h => ht1_max t₂ (lt_of_le_of_ne h ht12)) (fun h => ht2_max t₁ (lt_of_le_of_ne h ht12.symm))
              (fun z => by simp [ht1_max z, ht2_max z]) ?_ ?_
            · refine ncard_le_one_of_subset_singleton (u := a) ?_
              rintro w ⟨hw1, hw2⟩
              rcases hpart w with rfl | rfl | hwT | rfl | rfl
              · rfl
              · exact absurd (lt_trans hbu ht2u) hw2
              · exact absurd hw1 ((Finset.mem_filter.mp hwT).2 t₁)
              · by_cases hwu : w = u
                · exact absurd (hwu ▸ ht2u) hw2
                · exact absurd (hv_eq w hm1 hwu ▸ hw1) ht1nv
              · by_cases hwu : w = u
                · exact absurd (hwu ▸ ht2u) hw2
                · exact absurd (hv_eq w hm2 hwu ▸ hw1) ht1nv
            · refine ncard_le_one_of_subset_singleton (u := a) ?_
              rintro w ⟨hw2, hw1⟩
              rcases hpart w with rfl | rfl | hwT | rfl | rfl
              · rfl
              · exact absurd (lt_trans hbu ht1u) hw1
              · exact absurd hw2 ((Finset.mem_filter.mp hwT).2 t₂)
              · by_cases hwu : w = u
                · exact absurd (hwu ▸ ht1u) hw1
                · exact absurd (hv_eq w hm1 hwu ▸ hw2) ht2nv
              · by_cases hwu : w = u
                · exact absurd (hwu ▸ ht1u) hw1
                · exact absurd (hv_eq w hm2 hwu ▸ hw2) ht2nv
        by_cases hleft : 2 ≤ {w : P | m₁ < w ∧ ¬ m₂ < w}.ncard
        · exact hsolve m₁ m₂ hm1 hm2 hDeq hleft
        · exact hsolve m₂ m₁ hm2 hm1 (fun z => (hDeq z).symm) (by omega)
    · -- Case B2: `D(m₁) ≠ D(m₂)`! Since both are nonempty subsets of `{a, b}`, `D(m₁) ∪ D(m₂) = {a, b}`!
      -- Classify the 3 elements of `T` by their 2-bit signature `(m₁ < t, m₂ < t)`!
      let sig (t : P) : Bool × Bool := (decide (m₁ < t), decide (m₂ < t))
      -- If TWO distinct `t₁, t₂ ∈ T` have the SAME `sig`, `|D(t₁)\D(t₂)| ≤ 1 ∧ |D(t₂)\D(t₁)| ≤ 1` ⇒ `StableSort`!
      by_cases hsame_sig : ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ ≠ t₂ ∧ sig t₁ = sig t₂
      · obtain ⟨t₁, ht1T, t₂, ht2T, ht12, hsig⟩ := hsame_sig
        have hm1_iff : m₁ < t₁ ↔ m₁ < t₂ := by
          have := congrArg Prod.fst hsig; simpa [sig] using this
        have hm2_iff : m₂ < t₁ ↔ m₂ < t₂ := by
          have := congrArg Prod.snd hsig; simpa [sig] using this
        have ht1_max : isMax t₁ := (Finset.mem_filter.mp ht1T).2
        have ht2_max : isMax t₂ := (Finset.mem_filter.mp ht2T).2
        have h12 : ¬ t₁ ≤ t₂ := fun h => ht1_max t₂ (lt_of_le_of_ne h ht12)
        have h21 : ¬ t₂ ≤ t₁ := fun h => ht2_max t₁ (lt_of_le_of_ne h ht12.symm)
        -- Every `w` in `D(t₁) \ D(t₂)` lies in `M = {a, b}`, AND `D(t₂) ∩ {a, b}` is nonempty ⇒ `|D(t₁) \ D(t₂)| ≤ 1`!
        have hdiff1 : ∀ t t' : P, t ∈ T → t' ∈ T → (m₁ < t ↔ m₁ < t') → (m₂ < t ↔ m₂ < t') →
            {w : P | w < t ∧ ¬ w < t'}.ncard ≤ 1 := by
          intro t t' _ ht'T h1 h2
          rcases hex_min_le t' with ha_le | hb_le
          · have hat' : a < t' := lt_of_le_of_ne ha_le (fun h => Finset.disjoint_left.mp hdisj_MT (h ▸ haM) ht'T)
            refine ncard_le_one_of_subset_singleton (u := b) ?_
            rintro w ⟨hwt, hnwt'⟩
            rcases hpart w with rfl | rfl | hwT | rfl | rfl
            · exact absurd hat' hnwt'
            · rfl
            · exact absurd hwt ((Finset.mem_filter.mp hwT).2 t)
            · exact absurd (h1.mp hwt) hnwt'
            · exact absurd (h2.mp hwt) hnwt'
          · have hbt' : b < t' := lt_of_le_of_ne hb_le (fun h => Finset.disjoint_left.mp hdisj_MT (h ▸ hbM) ht'T)
            refine ncard_le_one_of_subset_singleton (u := a) ?_
            rintro w ⟨hwt, hnwt'⟩
            rcases hpart w with rfl | rfl | hwT | rfl | rfl
            · rfl
            · exact absurd hbt' hnwt'
            · exact absurd hwt ((Finset.mem_filter.mp hwT).2 t)
            · exact absurd (h1.mp hwt) hnwt'
            · exact absurd (h2.mp hwt) hnwt'
        exact hasBalancedPair_of_sameU_diffD_le_one h12 h21 (fun z => by simp [ht1_max z, ht2_max z])
          (hdiff1 t₁ t₂ ht1T ht2T hm1_iff hm2_iff)
          (hdiff1 t₂ t₁ ht2T ht1T hm1_iff.symm hm2_iff.symm)
      · -- All 3 elements of `T` have DISTINCT signatures among `{(F,F), (T,F), (F,T), (T,T)}`!
        push Not at hsame_sig
        -- Helper: since `D(m₁) ≠ D(m₂)`, WLOG `∃ p q, {p,q}={a,b} ∧ p < m₁ ∧ q < m₂`!
        have hmatch_M : ∃ p q : P, p ∈ M ∧ q ∈ M ∧ p ≠ q ∧ p < m₁ ∧ q < m₂ := by
          rcases hM_lt_Mid m₁ hm1 with ha1 | hb1 <;> rcases hM_lt_Mid m₂ hm2 with ha2 | hb2
          · push Not at hDeq; obtain ⟨z, hz⟩ := hDeq
            rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hDm_in_M m₁ hm1 z h1 with hza | hzb
              · exact absurd (hza ▸ ha2) h2
              · exact ⟨b, a, hbM, haM, hab.symm, hzb ▸ h1, ha2⟩
            · rcases hDm_in_M m₂ hm2 z h2 with hza | hzb
              · exact absurd (hza ▸ ha1) h1
              · exact ⟨a, b, haM, hbM, hab, ha1, hzb ▸ h2⟩
          · exact ⟨a, b, haM, hbM, hab, ha1, hb2⟩
          · exact ⟨b, a, hbM, haM, hab.symm, hb1, ha2⟩
          · push Not at hDeq; obtain ⟨z, hz⟩ := hDeq
            rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hDm_in_M m₁ hm1 z h1 with hza | hzb
              · exact ⟨a, b, haM, hbM, hab, hza ▸ h1, hb2⟩
              · exact absurd (hzb ▸ hb2) h2
            · rcases hDm_in_M m₂ hm2 z h2 with hza | hzb
              · exact ⟨b, a, hbM, haM, hab.symm, hb1, hza ▸ h2⟩
              · exact absurd (hzb ▸ hb1) h1
        obtain ⟨p, q, hpM, hqM, hpq, hpm1, hqm2⟩ := hmatch_M
        have hM_pq : M = {p, q} := (Finset.eq_of_subset_of_card_le (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption) (by rw [Finset.card_pair hpq]; exact le_of_eq hM2)).symm
        have hpart_pq : ∀ x : P, x = p ∨ x = q ∨ x ∈ T ∨ x = m₁ ∨ x = m₂ := fun x => by
          rcases hpart x with hxa | hxb | h | rfl | rfl
          · have : a ∈ ({p, q} : Finset P) := hM_pq ▸ haM
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl; exact Or.inl hxa; exact Or.inr (Or.inl hxa)
          · have : b ∈ ({p, q} : Finset P) := hM_pq ▸ hbM
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl; exact Or.inl hxb; exact Or.inr (Or.inl hxb)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        -- Case 1: Some `t₃ ∈ T` has `sig t₃ = (T, T)` (above BOTH `m₁` and `m₂`, hence above ALL `{p, q, m₁, m₂}`)!
        -- Since `|T| = 3` and all sigs are distinct, at least one of `(T, F)` or `(F, T)` is ALSO in `T`!
        by_cases hex_TT : ∃ t₃ ∈ T, m₁ < t₃ ∧ m₂ < t₃
        · obtain ⟨t₃, ht3T, hm1t3, hm2t3⟩ := hex_TT
          -- One of the other two elements of `T` has `(T, F)` or `(F, T)`!
          have hex_TF_FT : ∃ t₁ ∈ T, (m₁ < t₁ ∧ ¬ m₂ < t₁) ∨ (¬ m₁ < t₁ ∧ m₂ < t₁) := by
            have hT_er : (T.erase t₃).card = 2 := by rw [Finset.card_erase_of_mem ht3T]; omega
            obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.erase t₃).card)
            have hxT := Finset.mem_of_mem_erase hx; have hyT := Finset.mem_of_mem_erase hy
            have hxt3 := Finset.ne_of_mem_erase hx; have hyt3 := Finset.ne_of_mem_erase hy
            by_cases h1 : m₁ < x ∨ m₂ < x
            · refine ⟨x, hxT, ?_⟩
              rcases h1 with h1 | h1
              · left; refine ⟨h1, fun h2 => hsame_sig x hxT t₃ ht3T hxt3 ?_⟩
                simp [sig, h1, h2, hm1t3, hm2t3]
              · right; refine ⟨fun h2 => hsame_sig x hxT t₃ ht3T hxt3 ?_, h1⟩
                simp [sig, h1, h2, hm1t3, hm2t3]
            · push Not at h1
              refine ⟨y, hyT, ?_⟩
              by_cases h2 : m₁ < y
              · left; refine ⟨h2, fun h3 => hsame_sig y hyT t₃ ht3T hyt3 ?_⟩
                simp [sig, h2, h3, hm1t3, hm2t3]
              · have h3 : m₂ < y := by
                  by_contra h3
                  exact hsame_sig x hxT y hyT hxy (by simp [sig, h1.1, h1.2, h2, h3])
                exact Or.inr ⟨h2, h3⟩
          obtain ⟨t₁, ht1T, hcase⟩ := hex_TF_FT
          -- In EITHER `(T, F)` or `(F, T)`, `D(t₁) ⊆ D(t₃) = {p, q, m₁, m₂}`, AND `D(t₃) \ D(t₁)` is
          -- a subset of the CHAIN `{q < m₂}` (for `(T, F)`) or `{p < m₁}` (for `(F, T)`) ⇒ Dual `VeryGoodPair`!
          rcases hcase with ⟨hm1t1, hnm2t1⟩ | ⟨hnm1t1, hm2t1⟩
          · have ht13 : t₁ ≠ t₃ := fun h => hnm2t1 (h ▸ hm2t3)
            refine hT_vgp t₁ ht1T t₃ ht3T ht13 ?_ ?_
            · intro x _ hx1 hx3; exfalso
              rcases hpart_pq x with rfl | rfl | hxT | rfl | rfl
              · exact hx3 (lt_trans hpm1 hm1t3)
              · exact hx3 (lt_trans hqm2 hm2t3)
              · exact absurd hx1 ((Finset.mem_filter.mp hxT).2 t₁)
              · exact hx3 hm1t3
              · exact hx3 hm2t3
            · intro x y hx3 hnx1 hy3 hny1
              have hsub : ∀ z : P, z < t₃ → ¬ z < t₁ → z ∈ ({q, m₂} : Set P) := by
                intro z hz3 hnz1
                rcases hpart_pq z with rfl | rfl | hzT | rfl | rfl
                · exact absurd (lt_trans hpm1 hm1t1) hnz1
                · exact Or.inl rfl
                · exact absurd hz3 ((Finset.mem_filter.mp hzT).2 t₃)
                · exact absurd hm1t1 hnz1
                · exact Or.inr rfl
              exact chain_of_subset_pair_comp (fun w hw => hw) (Or.inl (le_of_lt hqm2)) x y
                (hsub x hx3 hnx1) (hsub y hy3 hny1)
          · have ht13 : t₁ ≠ t₃ := fun h => hnm1t1 (h ▸ hm1t3)
            refine hT_vgp t₁ ht1T t₃ ht3T ht13 ?_ ?_
            · intro x _ hx1 hx3; exfalso
              rcases hpart_pq x with rfl | rfl | hxT | rfl | rfl
              · exact hx3 (lt_trans hpm1 hm1t3)
              · exact hx3 (lt_trans hqm2 hm2t3)
              · exact absurd hx1 ((Finset.mem_filter.mp hxT).2 t₁)
              · exact hx3 hm1t3
              · exact hx3 hm2t3
            · intro x y hx3 hnx1 hy3 hny1
              have hsub : ∀ z : P, z < t₃ → ¬ z < t₁ → z ∈ ({p, m₁} : Set P) := by
                intro z hz3 hnz1
                rcases hpart_pq z with rfl | rfl | hzT | rfl | rfl
                · exact Or.inl rfl
                · exact absurd (lt_trans hqm2 hm2t1) hnz1
                · exact absurd hz3 ((Finset.mem_filter.mp hzT).2 t₃)
                · exact Or.inr rfl
                · exact absurd hm2t1 hnz1
              exact chain_of_subset_pair_comp (fun w hw => hw) (Or.inl (le_of_lt hpm1)) x y
                (hsub x hx3 hnx1) (hsub y hy3 hny1)
        · -- Case 2: NO element of `T` has `(T, T)`, so `T = {t₀, t₁, t₂}` with sigs `(F, F), (T, F), (F, T)`!
          push Not at hex_TT
          obtain ⟨t₁, ht1T, hm1t1⟩ := hMid_lt_T m₁ hm1
          obtain ⟨t₂, ht2T, hm2t2⟩ := hMid_lt_T m₂ hm2
          have hnm2t1 : ¬ m₂ < t₁ := hex_TT t₁ ht1T hm1t1
          have hnm1t2 : ¬ m₁ < t₂ := fun h => hex_TT t₂ ht2T h hm2t2
          have ht12 : t₁ ≠ t₂ := fun h => hnm2t1 (h ▸ hm2t2)
          -- Let `t₀` be the 3rd element of `T`: it has `(F, F)`!
          have hT_er : ((T.erase t₁).erase t₂).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ht12.symm, ht2T⟩),
              Finset.card_erase_of_mem ht1T]; omega
          obtain ⟨t₀, ht0_eq⟩ := Finset.card_eq_one.mp hT_er
          have ht0_in : t₀ ∈ (T.erase t₁).erase t₂ := by rw [ht0_eq]; simp
          have ht02 : t₀ ≠ t₂ := Finset.ne_of_mem_erase ht0_in
          have ht01 : t₀ ≠ t₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht0_in)
          have ht0T : t₀ ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht0_in)
          have hnm1t0 : ¬ m₁ < t₀ := fun h => hsame_sig t₀ ht0T t₁ ht1T ht01 (by simp [sig, h, hex_TT t₀ ht0T h, hm1t1, hnm2t1])
          have hnm2t0 : ¬ m₂ < t₀ := fun h => hsame_sig t₀ ht0T t₂ ht2T ht02 (by simp [sig, h, hnm1t0, hnm1t2, hm2t2])
          have hT_eq : T = {t₀, t₁, t₂} := (Finset.eq_of_subset_of_card_le (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption)
            (by rw [Finset.card_insert_of_notMem (by simp [ht01, ht02]), Finset.card_pair ht12]; omega)).symm
          -- Check if `t₀` is above BOTH `p` and `q`: then `D(t₁) \ D(t₀) = {m₁}` and `D(t₀) \ D(t₁) ⊆ {q}` ⇒ `StableSort` on `(t₀, t₁)`!
          by_cases hpq_t0 : p < t₀ ∧ q < t₀
          · refine hasBalancedPair_of_sameU_diffD_le_one
              (fun h => (Finset.mem_filter.mp ht0T).2 t₁ (lt_of_le_of_ne h ht01))
              (fun h => (Finset.mem_filter.mp ht1T).2 t₀ (lt_of_le_of_ne h ht01.symm))
              (fun z => by simp [(Finset.mem_filter.mp ht0T).2 z, (Finset.mem_filter.mp ht1T).2 z]) ?_ ?_
            · refine ncard_le_one_of_subset_singleton (u := q) ?_
              rintro w ⟨hw0, hnw1⟩
              rcases hpart_pq w with rfl | rfl | hwT | rfl | rfl
              · exact absurd (lt_trans hpm1 hm1t1) hnw1
              · rfl
              · exact absurd hw0 ((Finset.mem_filter.mp hwT).2 t₀)
              · exact absurd hw0 hnm1t0
              · exact absurd hw0 hnm2t0
            · refine ncard_le_one_of_subset_singleton (u := m₁) ?_
              rintro w ⟨hw1, hnw0⟩
              rcases hpart_pq w with rfl | rfl | hwT | rfl | rfl
              · exact absurd hpq_t0.1 hnw0
              · exact absurd hpq_t0.2 hnw0
              · exact absurd hw1 ((Finset.mem_filter.mp hwT).2 t₁)
              · rfl
              · exact absurd hw1 hnm2t1
          · -- `t₀` lies above ONLY ONE of `p, q`! WLOG `p < t₀` and `¬ q < t₀` (or symmetric `q < t₀, ¬ p < t₀`)!
            have hone_t0 : ∀ (r s m_r m_s t_r t_s : P),
                r ∈ M → s ∈ M → r ≠ s →
                m_r ∈ Mid → m_s ∈ Mid → m_r ≠ m_s →
                t_r ∈ T → t_s ∈ T →
                r < m_r → s < m_s → m_r < t_r → m_s < t_s →
                ¬ m_r < t_s → ¬ m_s < t_r → ¬ m_r < t₀ → ¬ m_s < t₀ →
                r < t₀ → ¬ s < t₀ →
                (∀ x : P, x = r ∨ x = s ∨ x = t₀ ∨ x = t_r ∨ x = t_s ∨ x = m_r ∨ x = m_s) →
                HasBalancedPair P := by
              intro r s mr ms tr ts hrM hsM hrs hmr hms hmrs htrT htsT hrmr hsms hmrtr hmsts
                hnmrts hnmstr hnmrt0 hnmst0 hrt0 hnst0 hpart7
              have hr_min : isMin r := (Finset.mem_filter.mp hrM).2
              have hs_min : isMin s := (Finset.mem_filter.mp hsM).2
              by_cases hsmr : s < mr
              · -- `s < mr`: then `U(s) ⊇ {mr, tr, ms, ts}` (missing ONLY `t₀`!), and `U(r) \ U(s) ⊆ {t₀}` (size 1!),
                -- while `U(s) \ U(r) ⊆ {ms, ts}` (CHAIN `ms < ts`!!) ⇒ `VeryGoodPair` on `(r, s)`!
                refine hasBalancedPair_of_veryGoodPair
                  (fun h => hs_min r (lt_of_le_of_ne h hrs)) (fun h => hr_min s (lt_of_le_of_ne h hrs.symm))
                  (fun z => by simp [hr_min z, hs_min z]) ?_ ?_
                · intro x y hx1 hx2 hy1 hy2
                  have hsub : ∀ z : P, r < z → ¬ s < z → z = t₀ := by
                    intro z hrz hnsz
                    rcases hpart7 z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact absurd hrz (lt_irrefl z)
                    · exact absurd hrz (hs_min r)
                    · rfl
                    · exact absurd (lt_trans hsmr hmrtr) hnsz
                    · exact absurd (lt_trans hsms hmsts) hnsz
                    · exact absurd hsmr hnsz
                    · exact absurd hsms hnsz
                  rw [hsub x hx1 hx2, hsub y hy1 hy2]; exact Or.inl (le_refl _)
                · intro x y hx1 hx2 hy1 hy2
                  have hsub : ∀ z : P, s < z → ¬ r < z → z ∈ ({ms, ts} : Set P) := by
                    intro z hsz hnrz
                    rcases hpart7 z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact absurd hsz (hr_min s)
                    · exact absurd hsz (lt_irrefl z)
                    · exact absurd hrt0 hnrz
                    · exact absurd (lt_trans hrmr hmrtr) hnrz
                    · exact Or.inr rfl
                    · exact absurd hrmr hnrz
                    · exact Or.inl rfl
                  exact chain_of_subset_pair_comp (fun w hw => hw) (Or.inl (le_of_lt hmsts)) x y
                    (hsub x hx1 hx2) (hsub y hy1 hy2)
              · -- `¬ s < mr`: then `D(mr) = {r} = D(t₀)`, `U(t₀) = ∅`, and `U(mr) = {tr}` (size 1!) ⇒ `StableSort` on `(mr, t₀)`!
                have hne_mrt0 : mr ≠ t₀ := fun h => (Finset.mem_sdiff.mp hmr).2 (Finset.mem_union_right _ (h ▸ ht0T))
                have ht0_max : isMax t₀ := (Finset.mem_filter.mp ht0T).2
                have hm_incomp : ¬ mr ≤ t₀ ∧ ¬ t₀ ≤ mr :=
                  ⟨fun h => hnmrt0 (lt_of_le_of_ne h hne_mrt0), fun h => ht0_max mr (lt_of_le_of_ne h hne_mrt0.symm)⟩
                have hD_eq_r : ∀ z : P, z < mr ↔ z < t₀ := by
                  intro z; constructor
                  · intro hz
                    have hMrs : M = {r, s} := (Finset.eq_of_subset_of_card_le (by
                      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                      rcases hw with rfl | rfl <;> assumption) (by rw [Finset.card_pair hrs]; exact le_of_eq hM2)).symm
                    rcases hDm_in_M mr hmr z hz with hza | hzb
                    · have h1 : a ∈ ({r, s} : Finset P) := hMrs ▸ haM
                      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                      rcases h1 with h1 | h1
                      · rw [hza, h1]; exact hrt0
                      · exact absurd (h1 ▸ hza ▸ hz) hsmr
                    · have h1 : b ∈ ({r, s} : Finset P) := hMrs ▸ hbM
                      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                      rcases h1 with h1 | h1
                      · rw [hzb, h1]; exact hrt0
                      · exact absurd (h1 ▸ hzb ▸ hz) hsmr
                  · intro hz
                    rcases hpart7 z with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact hrmr
                    · exact absurd hz hnst0
                    · exact absurd hz (lt_irrefl _)
                    · exact absurd hz ((Finset.mem_filter.mp htrT).2 t₀)
                    · exact absurd hz ((Finset.mem_filter.mp htsT).2 t₀)
                    · exact absurd hz hnmrt0
                    · exact absurd hz hnmst0
                refine hasBalancedPair_of_sameD_diffU_le_one hm_incomp.1 hm_incomp.2 hD_eq_r ?_ ?_
                · refine ncard_le_one_of_subset_singleton (u := tr) ?_
                  rintro w ⟨hw, _⟩
                  rcases hpart7 w with rfl | rfl | rfl | rfl | rfl | hwm | hws
                  · exact absurd hw (hr_min mr)
                  · exact absurd hw (hs_min mr)
                  · exact absurd hw hnmrt0
                  · rfl
                  · exact absurd hw hnmrts
                  · exact absurd (hwm ▸ hw) (lt_irrefl mr)
                  · exfalso
                    have h1 : mr ∈ ({m₁, m₂} : Finset P) := hMid_eq ▸ hmr
                    have h2 : ms ∈ ({m₁, m₂} : Finset P) := hMid_eq ▸ hms
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
                    have hw' : mr < ms := hws ▸ hw
                    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                    · exact hmrs rfl
                    · exact hm12_n1 (le_of_lt hw')
                    · exact hm12_n2 (le_of_lt hw')
                    · exact hmrs rfl
                · refine ncard_le_one_of_subset_singleton (u := tr) ?_
                  rintro w ⟨hw, _⟩; exact absurd hw (ht0_max w)
            have hpart7_pq : ∀ x : P, x = p ∨ x = q ∨ x = t₀ ∨ x = t₁ ∨ x = t₂ ∨ x = m₁ ∨ x = m₂ := fun x => by
              rcases hpart_pq x with h | h | hxT | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · rw [hT_eq] at hxT; simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
                rcases hxT with rfl | rfl | rfl
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
            have hex_t0 : p < t₀ ∨ q < t₀ := by
              rcases hex_min_le t₀ with h | h
              · have ha_in : a ∈ ({p, q} : Finset P) := hM_pq ▸ haM
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
                rcases ha_in with rfl | rfl
                · exact Or.inl (lt_of_le_of_ne h (fun heq => Finset.disjoint_left.mp hdisj_MT (heq ▸ hpM) ht0T))
                · exact Or.inr (lt_of_le_of_ne h (fun heq => Finset.disjoint_left.mp hdisj_MT (heq ▸ hqM) ht0T))
              · have hb_in : b ∈ ({p, q} : Finset P) := hM_pq ▸ hbM
                simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
                rcases hb_in with rfl | rfl
                · exact Or.inl (lt_of_le_of_ne h (fun heq => Finset.disjoint_left.mp hdisj_MT (heq ▸ hpM) ht0T))
                · exact Or.inr (lt_of_le_of_ne h (fun heq => Finset.disjoint_left.mp hdisj_MT (heq ▸ hqM) ht0T))
            rcases hex_t0 with hpt0 | hqt0
            · exact hone_t0 p q m₁ m₂ t₁ t₂ hpM hqM hpq hm1 hm2 hm12 ht1T ht2T hpm1 hqm2 hm1t1 hm2t2
                hnm1t2 hnm2t1 hnm1t0 hnm2t0 hpt0 (fun h => hpq_t0 ⟨hpt0, h⟩) hpart7_pq
            · exact hone_t0 q p m₂ m₁ t₂ t₁ hqM hpM hpq.symm hm2 hm1 hm12.symm ht2T ht1T hqm2 hpm1 hm2t2 hm1t1
                hnm2t1 hnm1t2 hnm2t0 hnm1t0 hqt0 (fun h => hpq_t0 ⟨h, hqt0⟩)
                (fun x => by rcases hpart7_pq x with h | h | h | h | h | h | h <;> tauto)

end Conj1323
