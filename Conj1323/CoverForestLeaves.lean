import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.GoodPairs
import Conj1323.CoverGraph
import Conj1323.CoverForest

/-!
# Branch-Leaf Classification & Spine-Segment Chain Lemmas for Acyclic Cover Graphs

This module builds the leaf classification and spine-segment machinery used in
`Conj1323.CoverForestMain` to complete Zaguia's 2019 Forest Cover Graph Theorem.
-/

namespace Conj1323

open Set Finset SimpleGraph

universe u
variable {P : Type u} [Finite P] [PartialOrder P]

/-- Dual of `exists_covBy_le_of_lt`: for `u < v` in a finite poset, `∃ w, u ≤ w ∧ w ⋖ v`. -/
lemma exists_le_covBy_of_lt {u v : P} (huv : u < v) :
    ∃ w : P, u ≤ w ∧ w ⋖ v := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let T : Finset P := Finset.univ.filter fun z : P => u ≤ z ∧ z < v
  obtain ⟨w, hwT, hwmax⟩ := Finset.exists_maximal (s := T)
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_refl u, huv⟩⟩
  rcases Finset.mem_filter.mp hwT with ⟨_, huw, hwv⟩
  refine ⟨w, huw, hwv, fun z hwz hzv => ?_⟩
  have hzT : z ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans huw (le_of_lt hwz), hzv⟩
  exact not_lt_of_ge (hwmax hzT (le_of_lt hwz)) hwz

/-- If `v` has at most one upper cover and every upper cover side is branch-free,
then `U(v)` is a chain with a maximal element `t ≥ v`. -/
lemma upSet_chain_of_unique_up_no_branch (htree : (coverGraph P).IsTree) (v : P)
    (huniq : ∀ u₁ u₂ : P, v ⋖ u₁ → v ⋖ u₂ → u₁ = u₂)
    (hnb : ∀ u : P, v ⋖ u → ∀ z : P, OnSide v u z → ¬ IsBranch z) :
    (∀ x y : P, v < x → v < y → x ≤ y ∨ y ≤ x) ∧
    (∃ t : P, v ≤ t ∧ (∀ z : P, ¬ t < z) ∧ (∀ z : P, v < z → z ≤ t) ∧
      (∀ z : P, z < t → z ≤ v ∨ v < z)) := by
  classical
  by_cases hex : ∃ u : P, v ⋖ u
  · obtain ⟨u, hvu⟩ := hex
    have hnb_u := hnb u hvu
    obtain ⟨hge, hUw, _, t₀, ht₀_on, ht₀_max, ht₀_D⟩ := chainComp_up_props htree hvu hnb_u
    have hgt_iff : ∀ x : P, v < x ↔ OnSide v u x := by
      intro x
      constructor
      · intro hvx
        obtain ⟨u', hvu', hu'x⟩ := exists_covBy_le_of_lt hvx
        have hu_eq : u' = u := huniq u' u hvu' hvu
        subst hu_eq
        rcases eq_or_lt_of_le hu'x with rfl | hlt
        · exact onSide_self (ne_of_lt hvu.lt)
        · exact ((hUw x).mp hlt).1
      · intro hx
        exact lt_of_lt_of_le hvu.lt (hge x hx)
    refine ⟨fun x y hx hy => onSide_chain_of_no_branch htree (Or.inl hvu) hnb_u
        ((hgt_iff x).mp hx) ((hgt_iff y).mp hy),
      t₀, le_of_lt ((hgt_iff t₀).mpr ht₀_on), ht₀_max, ?_, ?_⟩
    · intro z hvz
      have hz_on : OnSide v u z := (hgt_iff z).mp hvz
      by_cases hzt : z = t₀
      · exact hzt ▸ le_refl _
      · exact le_of_lt ((ht₀_D z).mpr (Or.inl ⟨hz_on, hzt⟩))
    · intro z hzt
      rcases (ht₀_D z).mp hzt with ⟨hz_on, _⟩ | hzv
      · exact Or.inr ((hgt_iff z).mpr hz_on)
      · exact Or.inl hzv
  · push Not at hex
    have hmax : ∀ z : P, ¬ v < z := fun z hvz => by
      obtain ⟨u, hvu, _⟩ := exists_covBy_le_of_lt hvz
      exact hex u hvu
    exact ⟨fun x _ hx => absurd hx (hmax x), v, le_refl v, hmax,
      fun z hz => absurd hz (hmax z), fun z hz => Or.inl (le_of_lt hz)⟩

/-- Dual: if `v` has at most one lower cover and every lower cover side is branch-free,
then `D(v)` is a chain with a minimal element `a ≤ v`. -/
lemma downSet_chain_of_unique_down_no_branch (htree : (coverGraph P).IsTree) (v : P)
    (huniq : ∀ y₁ y₂ : P, y₁ ⋖ v → y₂ ⋖ v → y₁ = y₂)
    (hnb : ∀ y : P, y ⋖ v → ∀ z : P, OnSide v y z → ¬ IsBranch z) :
    (∀ x y : P, x < v → y < v → x ≤ y ∨ y ≤ x) ∧
    (∃ a : P, a ≤ v ∧ (∀ z : P, ¬ z < a) ∧ (∀ z : P, z < v → a ≤ z) ∧
      (∀ z : P, a < z → v ≤ z ∨ z < v)) := by
  classical
  by_cases hex : ∃ y : P, y ⋖ v
  · obtain ⟨y, hyv⟩ := hex
    have hnb_y := hnb y hyv
    obtain ⟨hle, hDy, _, a₀, ha₀_on, ha₀_min, ha₀_U⟩ := chainComp_down_props htree hyv hnb_y
    have hlt_iff : ∀ x : P, x < v ↔ OnSide v y x := by
      intro x
      constructor
      · intro hxv
        obtain ⟨y', hxy', hy'v⟩ := exists_le_covBy_of_lt hxv
        have hy_eq : y' = y := huniq y' y hy'v hyv
        subst hy_eq
        rcases eq_or_lt_of_le hxy' with rfl | hlt
        · exact onSide_self (ne_of_gt hyv.lt)
        · exact ((hDy x).mp hlt).1
      · intro hx
        exact lt_of_le_of_lt (hle x hx) hyv.lt
    refine ⟨fun x z hx hz => onSide_chain_of_no_branch htree (Or.inr hyv) hnb_y
        ((hlt_iff x).mp hx) ((hlt_iff z).mp hz),
      a₀, le_of_lt ((hlt_iff a₀).mpr ha₀_on), ha₀_min, ?_, ?_⟩
    · intro z hzv
      have hz_on : OnSide v y z := (hlt_iff z).mp hzv
      by_cases hza : z = a₀
      · exact hza ▸ le_refl _
      · exact le_of_lt ((ha₀_U z).mpr (Or.inl ⟨hz_on, hza⟩))
    · intro z haz
      rcases (ha₀_U z).mp haz with ⟨hz_on, _⟩ | hvz
      · exact Or.inr ((hlt_iff z).mpr hz_on)
      · exact Or.inl hvz
  · push Not at hex
    have hmin : ∀ z : P, ¬ z < v := fun z hzv => by
      obtain ⟨y, _, hyv⟩ := exists_le_covBy_of_lt hzv
      exact hex y hyv
    exact ⟨fun x _ hx => absurd hx (hmin x), v, le_refl v, hmin,
      fun z hz => absurd hz (hmin z), fun z hz => Or.inl (le_of_lt hz)⟩

/-- No vertex has two same-direction branch-free cover neighbors. -/
def NoDoubleBranchFree (P : Type u) [PartialOrder P] : Prop :=
  ∀ v : P,
    (∀ y₁ y₂ : P, y₁ ⋖ v → y₂ ⋖ v →
      (∀ z : P, OnSide v y₁ z → ¬ IsBranch z) →
      (∀ z : P, OnSide v y₂ z → ¬ IsBranch z) → y₁ = y₂) ∧
    (∀ u₁ u₂ : P, v ⋖ u₁ → v ⋖ u₂ →
      (∀ z : P, OnSide v u₁ z → ¬ IsBranch z) →
      (∀ z : P, OnSide v u₂ z → ¬ IsBranch z) → u₁ = u₂)

/-- A down-facing branch-leaf: its unique branch side is a lower cover, it has a second
branch-free lower cover, and it has at most one (branch-free) upper cover. -/
def DownLeaf (v : P) : Prop :=
  ∃ y_ch y_br : P, y_ch ≠ y_br ∧ y_ch ⋖ v ∧ y_br ⋖ v ∧
    (∀ z : P, OnSide v y_ch z → ¬ IsBranch z) ∧
    (∃ z : P, OnSide v y_br z ∧ IsBranch z) ∧
    (∀ y : P, y ⋖ v → y = y_ch ∨ y = y_br) ∧
    (∀ u : P, v ⋖ u → ∀ z : P, OnSide v u z → ¬ IsBranch z) ∧
    (∀ u₁ u₂ : P, v ⋖ u₁ → v ⋖ u₂ → u₁ = u₂)

/-- An up-facing branch-leaf (exact dual of `DownLeaf`). -/
def UpLeaf (v : P) : Prop :=
  ∃ u_ch u_br : P, u_ch ≠ u_br ∧ v ⋖ u_ch ∧ v ⋖ u_br ∧
    (∀ z : P, OnSide v u_ch z → ¬ IsBranch z) ∧
    (∃ z : P, OnSide v u_br z ∧ IsBranch z) ∧
    (∀ u : P, v ⋖ u → u = u_ch ∨ u = u_br) ∧
    (∀ y : P, y ⋖ v → ∀ z : P, OnSide v y z → ¬ IsBranch z) ∧
    (∀ y₁ y₂ : P, y₁ ⋖ v → y₂ ⋖ v → y₁ = y₂)

/-- Under `NoDoubleBranchFree`, every branch-leaf is either a `DownLeaf` or an `UpLeaf`. -/
lemma branchLeaf_cases (hnd : NoDoubleBranchFree P) {v : P} (hl : IsBranchLeaf v) :
    DownLeaf v ∨ UpLeaf v := by
  classical
  rcases hl with ⟨hvB, w₀, hw₀_uniq⟩
  have hnot_all_free : ∃ w : P, (coverGraph P).Adj v w ∧ ∃ z : P, OnSide v w z ∧ IsBranch z := by
    by_contra hall
    push Not at hall
    rcases hvB with ⟨y₁, y₂, hne, hy1, hy2⟩ | ⟨u₁, u₂, hne, hu1, hu2⟩
    · exact hne ((hnd v).1 y₁ y₂ hy1 hy2 (hall y₁ (Or.inr hy1)) (hall y₂ (Or.inr hy2)))
    · exact hne ((hnd v).2 u₁ u₂ hu1 hu2 (hall u₁ (Or.inl hu1)) (hall u₂ (Or.inl hu2)))
  obtain ⟨w, hvw, hz_br⟩ := hnot_all_free
  have hw_eq : w = w₀ := hw₀_uniq w hvw hz_br
  subst hw_eq
  have hnb_other : ∀ x : P, (coverGraph P).Adj v x → x ≠ w → ∀ z : P, OnSide v x z → ¬ IsBranch z := by
    intro x hvx hne z hz_on hzB
    exact hne (hw₀_uniq x hvx ⟨z, hz_on, hzB⟩)
  rcases hvw with hvw_up | hwv_down
  · -- `v ⋖ w`: `UpLeaf v`!
    have hdown_nb : ∀ y : P, y ⋖ v → ∀ z : P, OnSide v y z → ¬ IsBranch z := fun y hyv =>
      hnb_other y (Or.inr hyv) (fun heq => lt_asymm hvw_up.lt (heq ▸ hyv.lt))
    have hdown_uniq : ∀ y₁ y₂ : P, y₁ ⋖ v → y₂ ⋖ v → y₁ = y₂ := fun y₁ y₂ h1 h2 =>
      (hnd v).1 y₁ y₂ h1 h2 (hdown_nb y₁ h1) (hdown_nb y₂ h2)
    have hup_two : ∃ u₁ u₂ : P, u₁ ≠ u₂ ∧ v ⋖ u₁ ∧ v ⋖ u₂ := by
      rcases hvB with ⟨y₁, y₂, hne, h1, h2⟩ | h
      · exact absurd (hdown_uniq y₁ y₂ h1 h2) hne
      · exact h
    obtain ⟨u₁, u₂, hne12, hu1, hu2⟩ := hup_two
    have hex_ch : ∃ u_ch : P, u_ch ≠ w ∧ v ⋖ u_ch := by
      by_cases h1 : u₁ = w
      · exact ⟨u₂, fun h2 => hne12 (h1.trans h2.symm), hu2⟩
      · exact ⟨u₁, h1, hu1⟩
    obtain ⟨u_ch, hne_ch, hvu_ch⟩ := hex_ch
    have hnb_ch := hnb_other u_ch (Or.inl hvu_ch) hne_ch
    refine Or.inr ⟨u_ch, w, hne_ch, hvu_ch, hvw_up, hnb_ch, hz_br, ?_, hdown_nb, hdown_uniq⟩
    intro u hvu
    by_cases huw : u = w
    · exact Or.inr huw
    · exact Or.inl ((hnd v).2 u u_ch hvu hvu_ch (hnb_other u (Or.inl hvu) huw) hnb_ch)
  · -- `w ⋖ v`: `DownLeaf v`!
    have hup_nb : ∀ u : P, v ⋖ u → ∀ z : P, OnSide v u z → ¬ IsBranch z := fun u hvu =>
      hnb_other u (Or.inl hvu) (fun heq => lt_asymm hwv_down.lt (heq ▸ hvu.lt))
    have hup_uniq : ∀ u₁ u₂ : P, v ⋖ u₁ → v ⋖ u₂ → u₁ = u₂ := fun u₁ u₂ h1 h2 =>
      (hnd v).2 u₁ u₂ h1 h2 (hup_nb u₁ h1) (hup_nb u₂ h2)
    have hdown_two : ∃ y₁ y₂ : P, y₁ ≠ y₂ ∧ y₁ ⋖ v ∧ y₂ ⋖ v := by
      rcases hvB with h | ⟨u₁, u₂, hne, h1, h2⟩
      · exact h
      · exact absurd (hup_uniq u₁ u₂ h1 h2) hne
    obtain ⟨y₁, y₂, hne12, hy1, hy2⟩ := hdown_two
    have hex_ch : ∃ y_ch : P, y_ch ≠ w ∧ y_ch ⋖ v := by
      by_cases h1 : y₁ = w
      · exact ⟨y₂, fun h2 => hne12 (h1.trans h2.symm), hy2⟩
      · exact ⟨y₁, h1, hy1⟩
    obtain ⟨y_ch, hne_ch, hy_ch_v⟩ := hex_ch
    have hnb_ch := hnb_other y_ch (Or.inr hy_ch_v) hne_ch
    refine Or.inl ⟨y_ch, w, hne_ch, hy_ch_v, hwv_down, hnb_ch, hz_br, ?_, hup_nb, hup_uniq⟩
    intro y hyv
    by_cases hyw : y = w
    · exact Or.inr hyw
    · exact Or.inl ((hnd v).1 y y_ch hyv hy_ch_v (hnb_other y (Or.inr hyv) hyw) hnb_ch)

/-- Branch-free sides attached to TWO DISTINCT branch vertices `v₁ ≠ v₂` are disjoint! -/
lemma onSide_branchFree_disjoint (htree : (coverGraph P).IsTree) {v₁ w₁ v₂ w₂ x : P}
    (hv1B : IsBranch v₁) (hv2B : IsBranch v₂) (hne : v₁ ≠ v₂)
    (hadj1 : (coverGraph P).Adj v₁ w₁) (hadj2 : (coverGraph P).Adj v₂ w₂)
    (hnb1 : ∀ z : P, OnSide v₁ w₁ z → ¬ IsBranch z)
    (hnb2 : ∀ z : P, OnSide v₂ w₂ z → ¬ IsBranch z)
    (hx1 : OnSide v₁ w₁ x) (hx2 : OnSide v₂ w₂ x) : False := by
  classical
  have hv1_on2 : OnSide w₂ v₂ v₁ := by
    rcases onSide_or_symm htree hadj2 v₁ with h | h
    · exact absurd hv1B (hnb2 v₁ h)
    · exact h
  have hcr := treePath_cross_edge htree hadj2 hx2 hv1_on2
  rcases hx1 with ⟨p1, hp1, hv1_not⟩
  have heq : treePath htree v₁ x = ⟨Walk.cons hadj1 p1, Walk.IsPath.cons hp1 hv1_not⟩ :=
    (treePath_eq htree _).symm
  have hv2_in : v₂ ∈ (Walk.cons hadj1 p1).support := by
    have hmem := hcr.2.1
    rw [heq] at hmem
    exact hmem
  rw [Walk.support_cons, List.mem_cons] at hv2_in
  rcases hv2_in with h1 | h2
  · exact hne h1.symm
  · have hv2_on1 : OnSide v₁ w₁ v₂ := by
      refine ⟨p1.takeUntil v₂ h2, hp1.takeUntil h2, ?_⟩
      intro hv1_in
      exact hv1_not (Walk.support_takeUntil_subset_support p1 h2 hv1_in)
    exact hnb1 v₂ hv2_on1 hv2B

/-- Every `DownLeaf v` produces a minimal element `a_v ∈ OnSide v y_ch` whose entire up-set is a chain! -/
lemma downLeaf_min_chain (htree : (coverGraph P).IsTree) {v : P} (hd : DownLeaf v) :
    ∃ y_ch a_v : P, y_ch ⋖ v ∧ (∀ z : P, OnSide v y_ch z → ¬ IsBranch z) ∧
      OnSide v y_ch a_v ∧ (∀ z : P, ¬ z < a_v) ∧
      (∀ x y : P, a_v < x → a_v < y → x ≤ y ∨ y ≤ x) := by
  rcases hd with ⟨y_ch, _, _, hy_ch, _, hnb_ch, _, _, hup_nb, hup_uniq⟩
  obtain ⟨hle, _, _, a₀, ha₀_on, ha₀_min, ha₀_U⟩ := chainComp_down_props htree hy_ch hnb_ch
  obtain ⟨hU_chain, _⟩ := upSet_chain_of_unique_up_no_branch htree v hup_uniq hup_nb
  refine ⟨y_ch, a₀, hy_ch, hnb_ch, ha₀_on, ha₀_min, ?_⟩
  intro x y hx hy
  rcases (ha₀_U x).mp hx with ⟨hx_on, _⟩ | hvx
  · rcases (ha₀_U y).mp hy with ⟨hy_on, _⟩ | hvy
    · exact onSide_chain_of_no_branch htree (Or.inr hy_ch) hnb_ch hx_on hy_on
    · exact Or.inl (le_trans (hle x hx_on) (le_trans (le_of_lt hy_ch.lt) hvy))
  · rcases (ha₀_U y).mp hy with ⟨hy_on, _⟩ | hvy
    · exact Or.inr (le_trans (hle y hy_on) (le_trans (le_of_lt hy_ch.lt) hvx))
    · rcases eq_or_lt_of_le hvx with rfl | h1
      · exact Or.inl hvy
      · rcases eq_or_lt_of_le hvy with rfl | h2
        · exact Or.inr (le_of_lt h1)
        · exact hU_chain x y h1 h2

/-- Every `UpLeaf v` produces a maximal element `t_v ∈ OnSide v u_ch` whose entire down-set is a chain! -/
lemma upLeaf_max_chain (htree : (coverGraph P).IsTree) {v : P} (hu : UpLeaf v) :
    ∃ u_ch t_v : P, v ⋖ u_ch ∧ (∀ z : P, OnSide v u_ch z → ¬ IsBranch z) ∧
      OnSide v u_ch t_v ∧ (∀ z : P, ¬ t_v < z) ∧
      (∀ x y : P, x < t_v → y < t_v → x ≤ y ∨ y ≤ x) := by
  rcases hu with ⟨u_ch, _, _, hu_ch, _, hnb_ch, _, _, hdown_nb, hdown_uniq⟩
  obtain ⟨hge, _, _, t₀, ht₀_on, ht₀_max, ht₀_D⟩ := chainComp_up_props htree hu_ch hnb_ch
  obtain ⟨hD_chain, _⟩ := downSet_chain_of_unique_down_no_branch htree v hdown_uniq hdown_nb
  refine ⟨u_ch, t₀, hu_ch, hnb_ch, ht₀_on, ht₀_max, ?_⟩
  intro x y hx hy
  rcases (ht₀_D x).mp hx with ⟨hx_on, _⟩ | hxv
  · rcases (ht₀_D y).mp hy with ⟨hy_on, _⟩ | hyv
    · exact onSide_chain_of_no_branch htree (Or.inl hu_ch) hnb_ch hx_on hy_on
    · exact Or.inr (le_trans hyv (le_trans (le_of_lt hu_ch.lt) (hge x hx_on)))
  · rcases (ht₀_D y).mp hy with ⟨hy_on, _⟩ | hyv
    · exact Or.inl (le_trans hxv (le_trans (le_of_lt hu_ch.lt) (hge y hy_on)))
    · rcases eq_or_lt_of_le hxv with rfl | h1
      · exact Or.inr hyv
      · rcases eq_or_lt_of_le hyv with rfl | h2
        · exact Or.inl (le_of_lt h1)
        · exact hD_chain x y h1 h2

/-- Two distinct `DownLeaf` vertices immediately yield a Very Good Pair ⇒ `HasBalancedPair P`! -/
lemma hasBalancedPair_of_two_downLeaf (htree : (coverGraph P).IsTree) {v₁ v₂ : P}
    (hne : v₁ ≠ v₂) (h1 : DownLeaf v₁) (h2 : DownLeaf v₂) : HasBalancedPair P := by
  have hv1B : IsBranch v₁ := by
    rcases h1 with ⟨y1, y2, h, hy1, hy2, _⟩; exact Or.inl ⟨y1, y2, h, hy1, hy2⟩
  have hv2B : IsBranch v₂ := by
    rcases h2 with ⟨y1, y2, h, hy1, hy2, _⟩; exact Or.inl ⟨y1, y2, h, hy1, hy2⟩
  obtain ⟨y1, a1, hy1, hnb1, ha1_on, ha1_min, ha1_U⟩ := downLeaf_min_chain htree h1
  obtain ⟨y2, a2, hy2, hnb2, ha2_on, ha2_min, ha2_U⟩ := downLeaf_min_chain htree h2
  have ha_ne : a1 ≠ a2 := fun heq =>
    onSide_branchFree_disjoint htree hv1B hv2B hne (Or.inr hy1) (Or.inr hy2) hnb1 hnb2 ha1_on (heq ▸ ha2_on)
  exact hasBalancedPair_of_two_min_chain_up ha_ne ha1_min ha2_min ha1_U ha2_U

/-- Two distinct `UpLeaf` vertices immediately yield a Dual Very Good Pair ⇒ `HasBalancedPair P`! -/
lemma hasBalancedPair_of_two_upLeaf (htree : (coverGraph P).IsTree) {v₁ v₂ : P}
    (hne : v₁ ≠ v₂) (h1 : UpLeaf v₁) (h2 : UpLeaf v₂) : HasBalancedPair P := by
  have hv1B : IsBranch v₁ := by
    rcases h1 with ⟨u1, u2, h, hu1, hu2, _⟩; exact Or.inr ⟨u1, u2, h, hu1, hu2⟩
  have hv2B : IsBranch v₂ := by
    rcases h2 with ⟨u1, u2, h, hu1, hu2, _⟩; exact Or.inr ⟨u1, u2, h, hu1, hu2⟩
  obtain ⟨u1, t1, hu1, hnb1, ht1_on, ht1_max, ht1_D⟩ := upLeaf_max_chain htree h1
  obtain ⟨u2, t2, hu2, hnb2, ht2_on, ht2_max, ht2_D⟩ := upLeaf_max_chain htree h2
  have ht_ne : t1 ≠ t2 := fun heq =>
    onSide_branchFree_disjoint htree hv1B hv2B hne (Or.inl hu1) (Or.inl hu2) hnb1 hnb2 ht1_on (heq ▸ ht2_on)
  exact hasBalancedPair_of_two_max_chain_down ht_ne ht1_max ht2_max ht1_D ht2_D

/-- On any walk `q : Walk s v` with `IsBranch v`, there exists a FIRST branch vertex `w ∈ q.support`. -/
lemma exists_first_branch_on_walk [DecidableEq P] : ∀ {s v : P} (q : (coverGraph P).Walk s v),
    IsBranch v → ∃ (w : P) (hw : w ∈ q.support), IsBranch w ∧
      ∀ z ∈ (q.takeUntil w hw).support, z ≠ w → ¬ IsBranch z
  | s, _, .nil, hv => ⟨s, List.mem_singleton_self s, hv, fun z hz hne => by
      simp [Walk.takeUntil] at hz; exact absurd hz hne⟩
  | s, v, .cons (v := t) hst q', hv => by
      by_cases hs : IsBranch s
      · refine ⟨s, Walk.start_mem_support _, hs, fun z hz hne => ?_⟩
        have heq : (Walk.cons hst q').takeUntil s (Walk.start_mem_support _) = Walk.nil := by
          change (if h : s = s then Walk.nil else _) = Walk.nil; simp
        rw [heq, Walk.support_nil, List.mem_singleton] at hz
        exact absurd hz hne
      · obtain ⟨w, hw, hwB, hno⟩ := exists_first_branch_on_walk q' hv
        have hw_mem : w ∈ (Walk.cons hst q').support := by
          rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hw
        have hsw : s ≠ w := fun h => hs (h ▸ hwB)
        refine ⟨w, hw_mem, hwB, fun z hz hzw => ?_⟩
        have htake : (Walk.cons hst q').takeUntil w hw_mem = Walk.cons hst (q'.takeUntil w hw) :=
          Walk.takeUntil_cons hw hsw hst
        rw [htake, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hs
        · exact hno z hz' hzw

/-- **Monotonicity of a branch-free interior segment**:
If `p : Walk u w` is a simple path whose interior vertices (`z ≠ u`, `z ≠ w`) are all non-branch,
then `IsUpWalk p ∨ IsUpWalk p.reverse`! -/
lemma segment_mono_of_no_interior_branch :
    ∀ {u w : P} (p : (coverGraph P).Walk u w), p.IsPath →
      (∀ z ∈ p.support, z ≠ u → z ≠ w → ¬ IsBranch z) →
      IsUpWalk p ∨ IsUpWalk p.reverse
  | _, _, .nil, _, _ => Or.inl trivial
  | u, w, .cons (v := s) hus q, hp, hno => by
      cases q with
      | nil =>
        rcases hus with h1 | h2
        · exact Or.inl ⟨h1, trivial⟩
        · exact Or.inr ⟨h2, trivial⟩
      | @cons _ t _ hst q' =>
        have hq_path : (Walk.cons hst q').IsPath := hp.of_cons
        have hsu : s ≠ u := hus.ne.symm
        have hsw : s ≠ w := by
          intro heq
          subst heq
          have hnd := hq_path.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.end_mem_support q')
        have hs_nb : ¬ IsBranch s := hno s (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)) hsu hsw
        have hut_ne : u ≠ t := by
          have hnd := hp.support_nodup
          rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
          intro heq
          exact hnd.1 (by rw [heq]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q'))
        have hq_no : ∀ z ∈ (Walk.cons hst q').support, z ≠ s → z ≠ w → ¬ IsBranch z := by
          intro z hz hzs hzw
          have hzu : z ≠ u := by
            intro heq; subst heq
            have hnd := hp.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 hz
          exact hno z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz) hzu hzw
        rcases segment_mono_of_no_interior_branch (Walk.cons hst q') hq_path hq_no with hq_up | hq_down
        · rcases hus with h1 | h2
          · exact Or.inl ⟨h1, hq_up⟩
          · exact absurd (Or.inr ⟨u, t, hut_ne, h2, hq_up.1⟩) hs_nb
        · have hts : t ⋖ s := by
            rw [Walk.reverse_cons] at hq_down
            exact ((isUpWalk_append_iff _ _).mp hq_down).2.1
          rcases hus with h1 | h2
          · exact absurd (Or.inl ⟨u, t, hut_ne, h1, hts⟩) hs_nb
          · right
            have hus_adj : (coverGraph P).Adj u s := Or.inr h2
            change IsUpWalk (Walk.cons hus_adj (Walk.cons hst q')).reverse
            rw [Walk.reverse_cons]
            exact IsUpWalk.append hq_down ⟨h2, trivial⟩

/-- **Unified Interior Interval Chain Lemma (DOWN segment `b ⋖ q ≤ s ⋖ a`)**:
Suppose `a ≠ b`, `s ⋖ a`, `b ⋖ q`, `s ∈ OnSide b q`, `q ∈ OnSide a s`, `q ≤ s`, and
`I := {z | OnSide a s z ∧ OnSide b q z}` contains NO branch vertices.
Then `I` is a chain with `b < q ≤ z ≤ s < a` for every `z ∈ I`, and:
- `z > s ↔ a ≤ z`
- `z < s ↔ (z ∈ I ∧ z ≠ s) ∨ z ≤ b`
- `z < q ↔ z ≤ b`
- `z > q ↔ (z ∈ I ∧ z ≠ q) ∨ a ≤ z`! -/
lemma spine_segment_down_props (htree : (coverGraph P).IsTree) {a b s q : P}
    (hsa : s ⋖ a) (hbq : b ⋖ q) (hs_on : OnSide b q s) (hq_on : OnSide a s q)
    (hnb : ∀ z : P, OnSide a s z → OnSide b q z → ¬ IsBranch z) :
    (∀ x y : P, OnSide a s x → OnSide b q x → OnSide a s y → OnSide b q y → x ≤ y ∨ y ≤ x) ∧
    (∀ z : P, OnSide a s z → OnSide b q z → q ≤ z ∧ z ≤ s) ∧
    (∀ z : P, s < z ↔ a ≤ z) ∧
    (∀ z : P, z < s ↔ (OnSide a s z ∧ OnSide b q z ∧ z ≠ s) ∨ z ≤ b) ∧
    (∀ z : P, z < q ↔ z ≤ b) ∧
    (∀ z : P, q < z ↔ (OnSide a s z ∧ OnSide b q z ∧ z ≠ q) ∨ a ≤ z) := by
  classical
  have hsa_adj : (coverGraph P).Adj a s := Or.inr hsa
  have hbq_adj : (coverGraph P).Adj b q := Or.inl hbq
  have hs_in_a : OnSide a s s := onSide_self (ne_of_gt hsa.lt)
  have hq_in_b : OnSide b q q := onSide_self (ne_of_lt hbq.lt)
  have hI_chain : ∀ x y : P, OnSide a s x → OnSide b q x → OnSide a s y → OnSide b q y →
      x ≤ y ∨ y ≤ x := by
    intro x y hx1 hx2 hy1 hy2
    have hpath_nb : ∀ z ∈ (treePath htree x y).1.support, ¬ IsBranch z := fun z hz =>
      hnb z (onSide_of_mem_treePath htree hsa_adj hx1 hy1 hz)
        (onSide_of_mem_treePath htree hbq_adj hx2 hy2 hz)
    rcases segment_mono_of_no_interior_branch (treePath htree x y).1 (treePath htree x y).2
        (fun z hz _ _ => hpath_nb z hz) with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr h2.le
  have hbounds : ∀ z : P, OnSide a s z → OnSide b q z → q ≤ z ∧ z ≤ s := by
    intro z hz1 hz2
    constructor
    · rcases hI_chain q z hq_on hq_in_b hz1 hz2 with h1 | h2
      · exact h1
      · rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact le_refl _
        · exfalso
          obtain ⟨u, hzu, huq⟩ := exists_le_covBy_of_lt hlt
          obtain ⟨p, hp⟩ := exists_upWalk_of_le hzu
          have huq_adj : (coverGraph P).Adj u q := Or.inl huq
          have hup : IsUpWalk (p.append (Walk.cons huq_adj Walk.nil)) :=
            (isUpWalk_append_iff _ _).mpr ⟨hp, ⟨huq, trivial⟩⟩
          have heq : treePath htree z q = ⟨p.append (Walk.cons huq_adj Walk.nil), hup.isPath⟩ :=
            (treePath_eq htree _).symm
          have hu_mem : u ∈ (treePath htree z q).1.support := by
            rw [heq]; change u ∈ (p.append (Walk.cons huq_adj Walk.nil)).support
            rw [Walk.support_append]; exact List.mem_append_left _ (Walk.end_mem_support p)
          have hu2 : OnSide b q u := onSide_of_mem_treePath htree hbq_adj hz2 hq_in_b hu_mem
          have hub : u ≠ b := fun h => not_onSide_base b q (h ▸ hu2)
          exact hnb q hq_on hq_in_b (Or.inl ⟨b, u, hub.symm, hbq, huq⟩)
    · rcases hI_chain z s hz1 hz2 hs_in_a hs_on with h1 | h2
      · exact h1
      · rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact le_refl _
        · exfalso
          obtain ⟨u, hsu, huz⟩ := exists_covBy_le_of_lt hlt
          obtain ⟨p, hp⟩ := exists_upWalk_of_le huz
          have hsu_adj : (coverGraph P).Adj s u := Or.inl hsu
          have heq : treePath htree s z = ⟨Walk.cons hsu_adj p, (show IsUpWalk (Walk.cons hsu_adj p) from ⟨hsu, hp⟩).isPath⟩ :=
            (treePath_eq htree _).symm
          have hu_mem : u ∈ (treePath htree s z).1.support := by
            rw [heq]; change u ∈ (Walk.cons hsu_adj p).support
            rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support p)
          have hu1 : OnSide a s u := onSide_of_mem_treePath htree hsa_adj hs_in_a hz1 hu_mem
          have hua : u ≠ a := fun h => not_onSide_base a s (h ▸ hu1)
          exact hnb s hs_in_a hs_on (Or.inr ⟨a, u, hua.symm, hsa, hsu⟩)
  have hqs : q ≤ s := (hbounds q hq_on hq_in_b).2
  have hUs : ∀ z : P, s < z ↔ a ≤ z := by
    intro z; constructor
    · intro hsz
      rcases onSide_or_symm htree hsa_adj z with hz1 | hz2
      · rcases onSide_or_symm htree hbq_adj z with hz3 | hz4
        · exact absurd (hbounds z hz1 hz3).2 (not_le_of_gt hsz)
        · exact absurd (le_of_lt hsz) (tree_cut_not_le htree.2 hbq hz4 hs_on)
      · exact ((tree_cut_lt_iff htree.2 hsa hs_in_a hz2).mp hsz).2
    · intro haz; exact lt_of_lt_of_le hsa.lt haz
  have hDs : ∀ z : P, z < s ↔ (OnSide a s z ∧ OnSide b q z ∧ z ≠ s) ∨ z ≤ b := by
    intro z; constructor
    · intro hzs
      rcases onSide_or_symm htree hsa_adj z with hz1 | hz2
      · rcases onSide_or_symm htree hbq_adj z with hz3 | hz4
        · exact Or.inl ⟨hz1, hz3, ne_of_lt hzs⟩
        · exact Or.inr ((tree_cut_lt_iff htree.2 hbq hz4 hs_on).mp hzs).1
      · exact absurd (le_of_lt hzs) (tree_cut_not_le htree.2 hsa hs_in_a hz2)
    · rintro (⟨hz1, hz2, hzne⟩ | hzb)
      · exact lt_of_le_of_ne (hbounds z hz1 hz2).2 hzne
      · exact lt_of_le_of_lt hzb (lt_of_lt_of_le hbq.lt hqs)
  have hDq : ∀ z : P, z < q ↔ z ≤ b := by
    intro z; constructor
    · intro hzq
      rcases onSide_or_symm htree hbq_adj z with hz3 | hz4
      · rcases onSide_or_symm htree hsa_adj z with hz1 | hz2
        · exact absurd (hbounds z hz1 hz3).1 (not_le_of_gt hzq)
        · exact absurd (le_of_lt hzq) (tree_cut_not_le htree.2 hsa hq_on hz2)
      · exact ((tree_cut_lt_iff htree.2 hbq hz4 hq_in_b).mp hzq).1
    · intro hzb; exact lt_of_le_of_lt hzb hbq.lt
  have hUq : ∀ z : P, q < z ↔ (OnSide a s z ∧ OnSide b q z ∧ z ≠ q) ∨ a ≤ z := by
    intro z; constructor
    · intro hqz
      rcases onSide_or_symm htree hsa_adj z with hz1 | hz2
      · rcases onSide_or_symm htree hbq_adj z with hz3 | hz4
        · exact Or.inl ⟨hz1, hz3, ne_of_gt hqz⟩
        · exact absurd (le_of_lt hqz) (tree_cut_not_le htree.2 hbq hz4 hq_in_b)
      · exact Or.inr ((tree_cut_lt_iff htree.2 hsa hq_on hz2).mp hqz).2
    · rintro (⟨hz1, hz2, hzne⟩ | haz)
      · exact lt_of_le_of_ne (hbounds z hz1 hz2).1 hzne.symm
      · exact lt_of_le_of_lt hqs (lt_of_lt_of_le hsa.lt haz)
  exact ⟨hI_chain, hbounds, hUs, hDs, hDq, hUq⟩

/-- **Unified Interior Interval Chain Lemma (UP segment `a ⋖ s ≤ q ⋖ b`)**:
Exact symmetric counterpart of `spine_segment_down_props`! -/
lemma spine_segment_up_props (htree : (coverGraph P).IsTree) {a b s q : P}
    (has : a ⋖ s) (hqb : q ⋖ b) (hs_on : OnSide b q s) (hq_on : OnSide a s q)
    (hnb : ∀ z : P, OnSide a s z → OnSide b q z → ¬ IsBranch z) :
    (∀ x y : P, OnSide a s x → OnSide b q x → OnSide a s y → OnSide b q y → x ≤ y ∨ y ≤ x) ∧
    (∀ z : P, OnSide a s z → OnSide b q z → s ≤ z ∧ z ≤ q) ∧
    (∀ z : P, z < s ↔ z ≤ a) ∧
    (∀ z : P, s < z ↔ (OnSide a s z ∧ OnSide b q z ∧ z ≠ s) ∨ b ≤ z) ∧
    (∀ z : P, q < z ↔ b ≤ z) ∧
    (∀ z : P, z < q ↔ (OnSide a s z ∧ OnSide b q z ∧ z ≠ q) ∨ z ≤ a) := by
  have h := spine_segment_down_props htree hqb has hq_on hs_on (fun z h1 h2 => hnb z h2 h1)
  refine ⟨fun x y hx1 hx2 hy1 hy2 => h.1 x y hx2 hx1 hy2 hy1,
    fun z hz1 hz2 => h.2.1 z hz2 hz1,
    h.2.2.2.2.1,
    fun z => by rw [h.2.2.2.2.2]; tauto,
    h.2.2.1,
    fun z => by rw [h.2.2.2.1]; tauto⟩

end Conj1323
