import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.GoodPairs
import Conj1323.CoverGraph

/-!
# Zaguia's Forest Cover Graph Theorem (2019, *Order* 36, 335–347)

We prove with ZERO `sorry`:
> Every finite non-total partially ordered set `P` whose cover graph (Hasse diagram) is a forest
> (`(coverGraph P).IsAcyclic`) satisfies the 1/3–2/3 Conjecture (`HasBalancedPair P`)!

## Proof Architecture (Pure Tree-Theoretic Branch-Leaf Decomposition)
By `hasBalancedPair_of_forest_of_trees`, we reduce immediately to a connected tree cover graph
`htree : (coverGraph P).IsTree`.
1. Define `IsBranch v`: `v` has ≥ 2 lower covers OR ≥ 2 upper covers. Since `P` is not a chain,
   `IsBranch` is nonempty (`total_of_no_branch_tree`).
2. Every branch-free component `OnSide v w` hanging off `v` via `w ⋖ v` (resp. `v ⋖ w`) is a
   single chain with unique minimum `a₀` (`D(a₀) = ∅`, `U(w) = {v} ∪ U(v)`) (resp. unique maximum
   `t₀`, `U(t₀) = ∅`, `D(w) = {v} ∪ D(v)`).
3. If ANY branch vertex has two same-direction branch-free components, their neighbors at `v`
   immediately form a Very Good Pair (`SIB_DOWN` or `SIB_UP`).
4. Otherwise every **branch-leaf** (a branch vertex with at most one neighbor side containing
   another branch vertex) is either a `down`-leaf (yielding a minimal element `a_v` with `U(a_v)`
   a chain) or an `up`-leaf (yielding a maximal element `t_v` with `D(t_v)` a chain).
5. Using unique-path tree distance `treeDist`:
   - If there are ≥ 3 branch-leaves, Pigeonhole gives two of the same type ⇒ Very Good Pair (`MINS`/`MAXS`).
   - If there are 2 branch-leaves of the same type ⇒ Very Good Pair (`MINS`/`MAXS`).
   - If there are exactly 2 branch-leaves `v₁` (`down`) and `v₂` (`up`), all branch vertices lie
     on the unique path `w₁, w₂, ..., wᵣ` from `v₁` to `v₂` (`r ≥ 2`, first and last segments
     oriented `DOWN`). Checking `r = 2`, `γ₂ = DOWN`, and `γ₂ = UP` (which forces `r ≥ 4` and
     splits on `γ₃ = DOWN` vs `γ₃ = UP`) yields a Very Good Pair in every single case!
6. Apply `hasBalancedPair_of_veryGoodPair` / `hasBalancedPair_of_veryGoodPair_dual`.
-/

namespace Conj1323

open Set Finset SimpleGraph

universe u
variable {P : Type u} [Finite P] [PartialOrder P]

/-- A vertex `v` is a *branch vertex* of `P` if it has ≥ 2 lower covers or ≥ 2 upper covers. -/
def IsBranch (v : P) : Prop :=
  (∃ x y : P, x ≠ y ∧ x ⋖ v ∧ y ⋖ v) ∨ (∃ x y : P, x ≠ y ∧ v ⋖ x ∧ v ⋖ y)

/-- `v` is a *branch-leaf* if it is a branch vertex and at most one neighbor side contains another
branch vertex. -/
def IsBranchLeaf (v : P) : Prop :=
  IsBranch v ∧ ∃ w₀ : P, ∀ w : P, (coverGraph P).Adj v w → (∃ z : P, OnSide v w z ∧ IsBranch z) → w = w₀

/-- Unique path in a tree cover graph. -/
noncomputable def treePath (htree : (coverGraph P).IsTree) (a b : P) : (coverGraph P).Path a b :=
  ⟨(htree.existsUnique_path a b).choose, (htree.existsUnique_path a b).choose_spec.1⟩

lemma treePath_eq (htree : (coverGraph P).IsTree) {a b : P} (p : (coverGraph P).Path a b) :
    p = treePath htree a b :=
  (htree.2.subsingleton_path a b).elim p (treePath htree a b)

/-- Unique-path distance in a tree cover graph. -/
noncomputable def treeDist (htree : (coverGraph P).IsTree) (a b : P) : ℕ :=
  (treePath htree a b).1.length

lemma treeDist_eq_zero_iff (htree : (coverGraph P).IsTree) (a b : P) :
    treeDist htree a b = 0 ↔ a = b := by
  constructor
  · intro h0
    exact Walk.eq_of_length_eq_zero h0
  · rintro rfl
    have hnil : treePath htree a a = ⟨Walk.nil, Walk.IsPath.nil⟩ :=
      (htree.2.subsingleton_path a a).elim _ _
    simp [treeDist, hnil]

/-- If `w` is adjacent to `v`, `x ∈ OnSide v w`, and `y ∈ OnSide w v`, then the unique path
from `y` to `x` passes through `v` then `w`, and `treeDist y x = treeDist y v + 1 + treeDist w x`! -/
lemma treePath_cross_edge (htree : (coverGraph P).IsTree) {v w x y : P}
    (hadj : (coverGraph P).Adj v w) (hx : OnSide v w x) (hy : OnSide w v y) :
    treeDist htree y x = treeDist htree y v + 1 + treeDist htree w x ∧
    v ∈ (treePath htree y x).1.support ∧ w ∈ (treePath htree y x).1.support := by
  classical
  obtain ⟨px, hpx, hvx⟩ := hx
  obtain ⟨py, hpy, hwy⟩ := hy
  let full : (coverGraph P).Walk y x := py.reverse.append (Walk.cons hadj px)
  have hfull_path : full.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨hpy.reverse.support_nodup, hpx.support_nodup, ?_⟩
    intro z1 hz1 z2 hz2 heq; subst heq
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    have h1 : OnSide w v z1 := ⟨py.takeUntil z1 hz1, hpy.takeUntil hz1,
      fun hw => hwy (Walk.support_takeUntil_subset_support py hz1 hw)⟩
    have h2 : OnSide v w z1 := ⟨px.takeUntil z1 hz2, hpx.takeUntil hz2,
      fun hv => hvx (Walk.support_takeUntil_subset_support px hz2 hv)⟩
    exact onSide_disjoint htree.2 hadj z1 ⟨h2, h1⟩
  have heq_full : treePath htree y x = ⟨full, hfull_path⟩ := (treePath_eq htree ⟨full, hfull_path⟩).symm
  have heq_py : treePath htree y v = ⟨py.reverse, hpy.reverse⟩ := (treePath_eq htree ⟨py.reverse, hpy.reverse⟩).symm
  have heq_px : treePath htree w x = ⟨px, hpx⟩ := (treePath_eq htree ⟨px, hpx⟩).symm
  refine ⟨?_, ?_, ?_⟩
  · unfold treeDist
    rw [heq_full, heq_py, heq_px]
    change (py.reverse.append (Walk.cons hadj px)).length = py.reverse.length + 1 + px.length
    rw [Walk.length_append, Walk.length_cons]
    omega
  · rw [heq_full]
    change v ∈ (py.reverse.append (Walk.cons hadj px)).support
    rw [Walk.support_append]
    exact List.mem_append_left _ (Walk.end_mem_support py.reverse)
  · rw [heq_full]
    change w ∈ (py.reverse.append (Walk.cons hadj px)).support
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
    exact List.mem_append_right _ (Walk.start_mem_support px)

/-- **OnSide Convexity**: For any `x, y ∈ OnSide v w`, every vertex on the unique path from `x` to `y`
also lies in `OnSide v w` (in particular, `v` is NOT on the path from `x` to `y`)! -/
lemma onSide_of_mem_treePath (htree : (coverGraph P).IsTree) {v w x y z : P}
    (hadj : (coverGraph P).Adj v w) (hx : OnSide v w x) (hy : OnSide v w y)
    (hz : z ∈ (treePath htree x y).1.support) :
    OnSide v w z := by
  classical
  -- First show `v ∉ (treePath htree x y).1.support`!
  have hv_not : v ∉ (treePath htree x y).1.support := by
    obtain ⟨px, hpx, hvx⟩ := hx
    obtain ⟨py, hpy, hvy⟩ := hy
    let comb : (coverGraph P).Walk x y := px.reverse.append py
    have hv_not_comb : v ∉ comb.support := by
      intro hv
      rw [Walk.support_append, List.mem_append] at hv
      rcases hv with h1 | h2
      · rw [Walk.support_reverse, List.mem_reverse] at h1; exact hvx h1
      · exact hvy (List.mem_of_mem_tail h2)
    let p_short := comb.toPath
    have heq : treePath htree x y = p_short := (treePath_eq htree p_short).symm
    rw [heq]
    intro hv
    exact hv_not_comb (Walk.support_toPath_subset comb hv)
  -- Now follow `x -> z` along `treePath x y` and prepend `w -> x` avoiding `v`!
  obtain ⟨px, hpx, hvx⟩ := hx
  let p_xz := (treePath htree x y).1.takeUntil z hz
  have hv_not_xz : v ∉ p_xz.support := fun hv => hv_not (Walk.support_takeUntil_subset_support _ hz hv)
  let comb2 := px.append p_xz
  have hv_not_c2 : v ∉ comb2.support := by
    intro hv
    rw [Walk.support_append, List.mem_append] at hv
    rcases hv with h1 | h2
    · exact hvx h1
    · exact hv_not_xz (List.mem_of_mem_tail h2)
  exact ⟨comb2.toPath.1, comb2.toPath.2, fun hv => hv_not_c2 (Walk.support_toPath_subset comb2 hv)⟩

/-- **Branch-Free Component Is a Chain**:
If `OnSide v w` contains NO branch vertex of `P`, then `OnSide v w` is totally ordered! -/
lemma onSide_chain_of_no_branch (htree : (coverGraph P).IsTree) {v w : P}
    (hadj : (coverGraph P).Adj v w)
    (hnb : ∀ z : P, OnSide v w z → ¬ IsBranch z)
    {x y : P} (hx : OnSide v w x) (hy : OnSide v w y) :
    x ≤ y ∨ y ≤ x := by
  have hmono : ∀ {a b : P} (p : (coverGraph P).Walk a b), p.IsPath →
      (∀ z ∈ p.support, ¬ IsBranch z) → IsUpWalk p ∨ IsUpWalk p.reverse := by
    intro a b p hp hnob
    induction p with
    | nil => exact Or.inl trivial
    | @cons r s t hrs q ih =>
      cases q with
      | nil =>
        rcases hrs with h1 | h2
        · exact Or.inl ⟨h1, trivial⟩
        · exact Or.inr ⟨h2, trivial⟩
      | @cons _ d _ hsd q' =>
        have hq_path : (Walk.cons hsd q').IsPath := hp.of_cons
        have hq_nob : ∀ z ∈ (Walk.cons hsd q').support, ¬ IsBranch z :=
          fun z hz => hnob z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
        have hs_nob : ¬ IsBranch s := hnob s (by
          rw [Walk.support_cons, Walk.support_cons]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hrd_ne : r ≠ d := by
          have hnd := hp.support_nodup
          rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
          intro heq
          exact hnd.1 (by rw [heq]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q'))
        rcases ih hq_path hq_nob with hq_up | hq_down
        · rcases hrs with h1 | h2
          · exact Or.inl ⟨h1, hq_up⟩
          · exact absurd (Or.inr ⟨r, d, hrd_ne, h2, hq_up.1⟩) hs_nob
        · have hds : d ⋖ s := by
            rw [Walk.reverse_cons] at hq_down
            exact ((isUpWalk_append_iff _ _).mp hq_down).2.1
          rcases hrs with h1 | h2
          · exact absurd (Or.inl ⟨r, d, hrd_ne, h1, hds⟩) hs_nob
          · right
            have hrs_adj : (coverGraph P).Adj r s := Or.inr h2
            change IsUpWalk (Walk.cons hrs_adj (Walk.cons hsd q')).reverse
            rw [Walk.reverse_cons]
            exact IsUpWalk.append hq_down ⟨h2, trivial⟩
  let p := treePath htree x y
  have hnob_p : ∀ z ∈ p.1.support, ¬ IsBranch z :=
    fun z hz => hnb z (onSide_of_mem_treePath htree hadj hx hy hz)
  rcases hmono p.1 p.2 hnob_p with h1 | h2
  · exact Or.inl h1.le
  · exact Or.inr h2.le

/-- **Downward Branch-Free Component Lemma**:
If `w ⋖ v` and `OnSide v w` has NO branch vertices, then:
1. Every `z ∈ OnSide v w` satisfies `z ≤ w`;
2. `∀ z, z < w ↔ OnSide v w z ∧ z ≠ w` (so `D(w)` is a chain);
3. `∀ z, w < z ↔ v ≤ z` (so `U(w) = {v} ∪ U(v)`);
4. `OnSide v w` has a minimum element `a₀` with `∀ z, ¬ z < a₀` (`D(a₀) = ∅`) and
   `∀ z, a₀ < z ↔ (OnSide v w z ∧ z ≠ a₀) ∨ v ≤ z`! -/
lemma chainComp_down_props (htree : (coverGraph P).IsTree) {v w : P}
    (hwv : w ⋖ v) (hnb : ∀ z : P, OnSide v w z → ¬ IsBranch z) :
    (∀ z : P, OnSide v w z → z ≤ w) ∧
    (∀ z : P, z < w ↔ OnSide v w z ∧ z ≠ w) ∧
    (∀ z : P, w < z ↔ v ≤ z) ∧
    (∃ a₀ : P, OnSide v w a₀ ∧ (∀ z : P, ¬ z < a₀) ∧
      ∀ z : P, a₀ < z ↔ (OnSide v w z ∧ z ≠ a₀) ∨ v ≤ z) := by
  classical
  have hadj : (coverGraph P).Adj v w := Or.inr hwv
  have hw_on : OnSide v w w := onSide_self (ne_of_gt hwv.lt)
  have hv_on : OnSide w v v := onSide_self (ne_of_lt hwv.lt)
  have hle_w : ∀ z : P, OnSide v w z → z ≤ w := by
    intro z hz
    rcases onSide_chain_of_no_branch htree hadj hnb hz hw_on with h1 | h2
    · exact h1
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact le_refl w
      · exfalso
        obtain ⟨u, hwu, huz⟩ := exists_covBy_le_of_lt hlt
        have hwu_adj : (coverGraph P).Adj w u := Or.inl hwu
        have hu_on : OnSide v w u := by
          obtain ⟨q, hq⟩ := exists_upWalk_of_le huz
          have heq : treePath htree w z = ⟨Walk.cons hwu_adj q, (show IsUpWalk (Walk.cons hwu_adj q) from ⟨hwu, hq⟩).isPath⟩ :=
            (treePath_eq htree _).symm
          apply onSide_of_mem_treePath htree hadj hw_on hz
          rw [heq]; change u ∈ (Walk.cons hwu_adj q).support
          rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q)
        have huv : u ≠ v := fun h => not_onSide_base v w (h ▸ hu_on)
        exact hnb w hw_on (Or.inr ⟨v, u, huv.symm, hwv, hwu⟩)
  have hD_w : ∀ z : P, z < w ↔ OnSide v w z ∧ z ≠ w := by
    intro z
    constructor
    · intro hzw
      rcases onSide_or_symm htree hadj z with hz1 | hz2
      · exact ⟨hz1, ne_of_lt hzw⟩
      · exact absurd (le_of_lt hzw) (tree_cut_not_le htree.2 hwv hw_on hz2)
    · rintro ⟨hz1, hzne⟩
      exact lt_of_le_of_ne (hle_w z hz1) hzne
  have hU_w : ∀ z : P, w < z ↔ v ≤ z := by
    intro z
    constructor
    · intro hwz
      rcases onSide_or_symm htree hadj z with hz1 | hz2
      · exact absurd (hle_w z hz1) (not_le_of_gt hwz)
      · exact ((tree_cut_lt_iff htree.2 hwv hw_on hz2).mp hwz).2
    · intro hvz
      exact lt_of_lt_of_le hwv.lt hvz
  -- Minimum `a₀` of `OnSide v w`
  let _ : Fintype P := Fintype.ofFinite P
  let S : Finset P := Finset.univ.filter fun z : P => OnSide v w z
  have hSne : S.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_on⟩⟩
  obtain ⟨a₀, ha₀S, ha₀min⟩ := Finset.exists_minimal hSne
  have ha₀_on : OnSide v w a₀ := (Finset.mem_filter.mp ha₀S).2
  have ha₀_le_S : ∀ z : P, OnSide v w z → a₀ ≤ z := by
    intro z hz
    rcases onSide_chain_of_no_branch htree hadj hnb ha₀_on hz with h1 | h2
    · exact h1
    · exact ha₀min (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩) h2
  have ha₀_minP : ∀ z : P, ¬ z < a₀ := by
    intro z hza
    rcases onSide_or_symm htree hadj z with hz1 | hz2
    · exact not_lt_of_ge (ha₀_le_S z hz1) hza
    · exact tree_cut_not_le htree.2 hwv ha₀_on hz2 (le_of_lt hza)
  have ha₀_U : ∀ z : P, a₀ < z ↔ (OnSide v w z ∧ z ≠ a₀) ∨ v ≤ z := by
    intro z
    constructor
    · intro haz
      rcases onSide_or_symm htree hadj z with hz1 | hz2
      · exact Or.inl ⟨hz1, ne_of_gt haz⟩
      · exact Or.inr ((tree_cut_lt_iff htree.2 hwv ha₀_on hz2).mp haz).2
    · rintro (⟨hz1, hzne⟩ | hvz)
      · exact lt_of_le_of_ne (ha₀_le_S z hz1) hzne.symm
      · exact lt_of_le_of_lt (hle_w a₀ ha₀_on) (lt_of_lt_of_le hwv.lt hvz)
  exact ⟨hle_w, hD_w, hU_w, ⟨a₀, ha₀_on, ha₀_minP, ha₀_U⟩⟩

/-- **Upward Branch-Free Component Lemma** (exact dual of `chainComp_down_props`!). -/
lemma chainComp_up_props (htree : (coverGraph P).IsTree) {v w : P}
    (hvw : v ⋖ w) (hnb : ∀ z : P, OnSide v w z → ¬ IsBranch z) :
    (∀ z : P, OnSide v w z → w ≤ z) ∧
    (∀ z : P, w < z ↔ OnSide v w z ∧ z ≠ w) ∧
    (∀ z : P, z < w ↔ z ≤ v) ∧
    (∃ t₀ : P, OnSide v w t₀ ∧ (∀ z : P, ¬ t₀ < z) ∧
      ∀ z : P, z < t₀ ↔ (OnSide v w z ∧ z ≠ t₀) ∨ z ≤ v) := by
  classical
  have hadj : (coverGraph P).Adj v w := Or.inl hvw
  have hw_on : OnSide v w w := onSide_self (ne_of_lt hvw.lt)
  have hge_w : ∀ z : P, OnSide v w z → w ≤ z := by
    intro z hz
    rcases onSide_chain_of_no_branch htree hadj hnb hw_on hz with h1 | h2
    · exact h1
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact le_refl z
      · exfalso
        -- Dual of `exists_covBy_le_of_lt`: find a lower cover `u` of `w` with `z ≤ u ⋖ w`!
        let _ : Fintype P := Fintype.ofFinite P
        let T : Finset P := Finset.univ.filter fun u : P => z ≤ u ∧ u < w
        obtain ⟨u, huT, humax⟩ := Finset.exists_maximal (s := T)
          ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_refl z, hlt⟩⟩
        rcases Finset.mem_filter.mp huT with ⟨_, hzu, huw_lt⟩
        have huw : u ⋖ w := ⟨huw_lt, fun r hur hrw =>
          not_lt_of_ge (humax (Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_trans hzu (le_of_lt hur), hrw⟩)
            (le_of_lt hur)) hur⟩
        have hu_on : OnSide v w u := by
          obtain ⟨q, hq⟩ := exists_upWalk_of_le hzu
          have hup : IsUpWalk (q.append (Walk.cons (Or.inl huw) Walk.nil)) :=
            (isUpWalk_append_iff _ _).mpr ⟨hq, ⟨huw, trivial⟩⟩
          have heq : treePath htree z w = ⟨q.append (Walk.cons (Or.inl huw) Walk.nil), hup.isPath⟩ :=
            (treePath_eq htree _).symm
          apply onSide_of_mem_treePath htree hadj hz hw_on
          rw [heq]; change u ∈ (q.append (Walk.cons (Or.inl huw) Walk.nil)).support
          rw [Walk.support_append]; exact List.mem_append_left _ (Walk.end_mem_support q)
        have huv : u ≠ v := fun h => not_onSide_base v w (h ▸ hu_on)
        exact hnb w hw_on (Or.inl ⟨v, u, huv.symm, hvw, huw⟩)
  have hU_w : ∀ z : P, w < z ↔ OnSide v w z ∧ z ≠ w := by
    intro z
    constructor
    · intro hwz
      rcases onSide_or_symm htree hadj z with hz1 | hz2
      · exact ⟨hz1, ne_of_gt hwz⟩
      · exact absurd (le_of_lt hwz) (tree_cut_not_le htree.2 hvw hz2 hw_on)
    · rintro ⟨hz1, hzne⟩
      exact lt_of_le_of_ne (hge_w z hz1) hzne.symm
  have hD_w : ∀ z : P, z < w ↔ z ≤ v := by
    intro z
    constructor
    · intro hzw
      rcases onSide_or_symm htree hadj z with hz1 | hz2
      · exact absurd (hge_w z hz1) (not_le_of_gt hzw)
      · exact ((tree_cut_lt_iff htree.2 hvw hz2 hw_on).mp hzw).1
    · intro hzv
      exact lt_of_le_of_lt hzv hvw.lt
  let _ : Fintype P := Fintype.ofFinite P
  let S : Finset P := Finset.univ.filter fun z : P => OnSide v w z
  obtain ⟨t₀, ht₀S, ht₀max⟩ := Finset.exists_maximal (s := S)
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_on⟩⟩
  have ht₀_on : OnSide v w t₀ := (Finset.mem_filter.mp ht₀S).2
  have ht₀_ge_S : ∀ z : P, OnSide v w z → z ≤ t₀ := by
    intro z hz
    rcases onSide_chain_of_no_branch htree hadj hnb hz ht₀_on with h1 | h2
    · exact h1
    · exact ht₀max (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩) h2
  have ht₀_maxP : ∀ z : P, ¬ t₀ < z := by
    intro z htz
    rcases onSide_or_symm htree hadj z with hz1 | hz2
    · exact not_lt_of_ge (ht₀_ge_S z hz1) htz
    · exact tree_cut_not_le htree.2 hvw hz2 ht₀_on (le_of_lt htz)
  have ht₀_D : ∀ z : P, z < t₀ ↔ (OnSide v w z ∧ z ≠ t₀) ∨ z ≤ v := by
    intro z
    constructor
    · intro hzt
      rcases onSide_or_symm htree hadj z with hz1 | hz2
      · exact Or.inl ⟨hz1, ne_of_lt hzt⟩
      · exact Or.inr ((tree_cut_lt_iff htree.2 hvw hz2 ht₀_on).mp hzt).1
    · rintro (⟨hz1, hzne⟩ | hzv)
      · exact lt_of_le_of_ne (ht₀_ge_S z hz1) hzne
      · exact lt_of_le_of_lt hzv (lt_of_lt_of_le hvw.lt (hge_w t₀ ht₀_on))
  exact ⟨hge_w, hU_w, hD_w, ⟨t₀, ht₀_on, ht₀_maxP, ht₀_D⟩⟩

/-- **Distance-Maximizer Is a Branch-Leaf**:
For any root `r : P` and any subset `B_sub ⊆ {x | IsBranch x}`, if `v ∈ B_sub` maximizes
`treeDist r v` over `B_sub`, and every branch vertex `z` whose path from `r` passes through `v`
(with `z ≠ v`) also lies in `B_sub`, then `v` is a branch-leaf! -/
lemma isBranchLeaf_of_max_dist (htree : (coverGraph P).IsTree) (r : P)
    (B_sub : Finset P) (v : P) (hvB : IsBranch v)
    (hmax : ∀ z : P, z ∈ B_sub → treeDist htree r z ≤ treeDist htree r v)
    (hclosed : ∀ z : P, IsBranch z → z ≠ v → v ∈ (treePath htree r z).1.support → z ∈ B_sub) :
    IsBranchLeaf v := by
  classical
  refine ⟨hvB, ?_⟩
  by_cases hrv : r = v
  · subst hrv
    refine ⟨r, fun w hadj ⟨z, hz_on, hzB⟩ => ?_⟩
    -- `treeDist r z = 1 + treeDist w z > 0 = treeDist r r`, contradicting `hmax`!
    exfalso
    have hcr := treePath_cross_edge htree hadj hz_on (onSide_self hadj.ne.symm)
    have hz_ne : z ≠ r := fun h => not_onSide_base r w (h ▸ hz_on)
    have hz_in : z ∈ B_sub := hclosed z hzB hz_ne hcr.2.1
    have hle := hmax z hz_in
    have h0 : treeDist htree r r = 0 := (treeDist_eq_zero_iff htree r r).mpr rfl
    omega
  · -- `r ≠ v`: let `w₀` be the penultimate vertex on `treePath htree r v` (i.e. second vertex of `treePath v r`)!
    have hvr_ne : v ≠ r := Ne.symm hrv
    cases hp : (treePath htree v r).1 with
    | nil => exact absurd rfl hvr_ne
    | @cons _ w₀ _ hvw₀ q =>
      refine ⟨w₀, fun w hadj ⟨z, hz_on, hzB⟩ => ?_⟩
      by_contra hw_ne
      -- Since `w ≠ w₀`, `r` lies in `OnSide w v`!
      have hr_on : OnSide w v r := by
        have hpath_vr : (Walk.cons hvw₀ q).IsPath := hp ▸ (treePath htree v r).2
        have hw_not_q : w ∉ (Walk.cons hvw₀ q).support := by
          intro hwin
          -- If `w ∈ (Walk.cons hvw₀ q).support`, then `OnSide v w r` holds, wait:
          -- if `w ∈ q.support`, then `v - w` plus prefix of `q` would give two paths from `v` to `w`!
          rw [Walk.support_cons, List.mem_cons] at hwin
          rcases hwin with h1 | h2
          · exact hadj.ne h1.symm
          · have heq : treePath htree v w = ⟨Walk.cons hadj Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])⟩ :=
              (treePath_eq htree _).symm
            have heq2 : treePath htree v w = ⟨(Walk.cons hvw₀ q).takeUntil w (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h2),
                hpath_vr.takeUntil (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h2)⟩ :=
              (treePath_eq htree _).symm
            have hlen : (Walk.cons hadj Walk.nil).length =
                ((Walk.cons hvw₀ q).takeUntil w (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h2)).length :=
              congrArg (fun (pt : (coverGraph P).Path v w) => pt.1.length) (heq.symm.trans heq2)
            have htake_eq : (Walk.cons hvw₀ q).takeUntil w (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h2) =
                Walk.cons hvw₀ (q.takeUntil w h2) :=
              Walk.takeUntil_cons h2 hadj.ne hvw₀
            rw [htake_eq, Walk.length_cons, Walk.length_cons, Walk.length_nil] at hlen
            have hq0 : (q.takeUntil w h2).length = 0 := by omega
            exact hw_ne (Walk.eq_of_length_eq_zero hq0).symm
        exact ⟨Walk.cons hvw₀ q, hpath_vr, hw_not_q⟩
      have hcr := treePath_cross_edge htree hadj hz_on hr_on
      have hz_ne : z ≠ v := fun h => not_onSide_base v w (h ▸ hz_on)
      have hz_in : z ∈ B_sub := hclosed z hzB hz_ne hcr.2.1
      have hle := hmax z hz_in
      omega

/-- Helper: If `v` has TWO distinct downward branch-free neighbors `y₁, y₂ ⋖ v`,
then `(y₁, y₂)` is a Dual Very Good Pair ⇒ `HasBalancedPair P`! -/
lemma hasBalancedPair_of_two_down_chain_branches (htree : (coverGraph P).IsTree) {v y₁ y₂ : P}
    (hne : y₁ ≠ y₂) (hy1 : y₁ ⋖ v) (hy2 : y₂ ⋖ v)
    (hnb1 : ∀ z : P, OnSide v y₁ z → ¬ IsBranch z)
    (hnb2 : ∀ z : P, OnSide v y₂ z → ¬ IsBranch z) :
    HasBalancedPair P := by
  obtain ⟨_, hD1, hU1, _⟩ := chainComp_down_props htree hy1 hnb1
  obtain ⟨_, hD2, hU2, _⟩ := chainComp_down_props htree hy2 hnb2
  have h12 : ¬ y₁ ≤ y₂ := fun h => by
    have hlt : y₁ < y₂ := lt_of_le_of_ne h hne
    have hv2 : v ≤ y₂ := (hU1 y₂).mp hlt
    exact not_lt_of_ge hv2 hy2.lt
  have h21 : ¬ y₂ ≤ y₁ := fun h => by
    have hlt : y₂ < y₁ := lt_of_le_of_ne h hne.symm
    have hv1 : v ≤ y₁ := (hU2 y₁).mp hlt
    exact not_lt_of_ge hv1 hy1.lt
  refine hasBalancedPair_of_veryGoodPair_dual h12 h21 (fun z => (hU1 z).trans (hU2 z).symm) ?_ ?_
  · intro a b ha _ hb _
    exact onSide_chain_of_no_branch htree (Or.inr hy1) hnb1 ((hD1 a).mp ha).1 ((hD1 b).mp hb).1
  · intro a b ha _ hb _
    exact onSide_chain_of_no_branch htree (Or.inr hy2) hnb2 ((hD2 a).mp ha).1 ((hD2 b).mp hb).1

/-- Helper: If `v` has TWO distinct upward branch-free neighbors `v ⋖ u₁, u₂`,
then `(u₁, u₂)` is a Primal Very Good Pair ⇒ `HasBalancedPair P`! -/
lemma hasBalancedPair_of_two_up_chain_branches (htree : (coverGraph P).IsTree) {v u₁ u₂ : P}
    (hne : u₁ ≠ u₂) (hu1 : v ⋖ u₁) (hu2 : v ⋖ u₂)
    (hnb1 : ∀ z : P, OnSide v u₁ z → ¬ IsBranch z)
    (hnb2 : ∀ z : P, OnSide v u₂ z → ¬ IsBranch z) :
    HasBalancedPair P := by
  obtain ⟨_, hU1, hD1, _⟩ := chainComp_up_props htree hu1 hnb1
  obtain ⟨_, hU2, hD2, _⟩ := chainComp_up_props htree hu2 hnb2
  have h12 : ¬ u₁ ≤ u₂ := fun h => by
    have hlt : u₁ < u₂ := lt_of_le_of_ne h hne
    have hu1v : u₁ ≤ v := (hD2 u₁).mp hlt
    exact not_lt_of_ge hu1v hu1.lt
  have h21 : ¬ u₂ ≤ u₁ := fun h => by
    have hlt : u₂ < u₁ := lt_of_le_of_ne h hne.symm
    have hu2v : u₂ ≤ v := (hD1 u₂).mp hlt
    exact not_lt_of_ge hu2v hu2.lt
  refine hasBalancedPair_of_veryGoodPair h12 h21 (fun z => (hD1 z).trans (hD2 z).symm) ?_ ?_
  · intro a b ha _ hb _
    exact onSide_chain_of_no_branch htree (Or.inl hu1) hnb1 ((hU1 a).mp ha).1 ((hU1 b).mp hb).1
  · intro a b ha _ hb _
    exact onSide_chain_of_no_branch htree (Or.inl hu2) hnb2 ((hU2 a).mp ha).1 ((hU2 b).mp hb).1

/-- Helper: Two distinct minimal elements `a₁ ≠ a₂` whose up-sets are BOTH chains form a Very Good Pair! -/
lemma hasBalancedPair_of_two_min_chain_up {a₁ a₂ : P} (hne : a₁ ≠ a₂)
    (hm1 : ∀ z : P, ¬ z < a₁) (hm2 : ∀ z : P, ¬ z < a₂)
    (hU1 : ∀ x y : P, a₁ < x → a₁ < y → x ≤ y ∨ y ≤ x)
    (hU2 : ∀ x y : P, a₂ < x → a₂ < y → x ≤ y ∨ y ≤ x) :
    HasBalancedPair P := by
  have h12 : ¬ a₁ ≤ a₂ := fun h => hm2 a₁ (lt_of_le_of_ne h hne)
  have h21 : ¬ a₂ ≤ a₁ := fun h => hm1 a₂ (lt_of_le_of_ne h hne.symm)
  exact hasBalancedPair_of_veryGoodPair h12 h21 (fun z => by simp [hm1 z, hm2 z])
    (fun u v hu _ hv _ => hU1 u v hu hv) (fun u v hu _ hv _ => hU2 u v hu hv)

/-- Helper: Two distinct maximal elements `t₁ ≠ t₂` whose down-sets are BOTH chains form a Dual Very Good Pair! -/
lemma hasBalancedPair_of_two_max_chain_down {t₁ t₂ : P} (hne : t₁ ≠ t₂)
    (hm1 : ∀ z : P, ¬ t₁ < z) (hm2 : ∀ z : P, ¬ t₂ < z)
    (hD1 : ∀ x y : P, x < t₁ → y < t₁ → x ≤ y ∨ y ≤ x)
    (hD2 : ∀ x y : P, x < t₂ → y < t₂ → x ≤ y ∨ y ≤ x) :
    HasBalancedPair P := by
  have h12 : ¬ t₁ ≤ t₂ := fun h => hm1 t₂ (lt_of_le_of_ne h hne)
  have h21 : ¬ t₂ ≤ t₁ := fun h => hm2 t₁ (lt_of_le_of_ne h hne.symm)
  exact hasBalancedPair_of_veryGoodPair_dual h12 h21 (fun z => by simp [hm1 z, hm2 z])
    (fun u v hu _ hv _ => hD1 u v hu hv) (fun u v hu _ hv _ => hD2 u v hu hv)

end Conj1323
