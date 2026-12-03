import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.GoodPairs
import Conj1323.CoverGraph
import Conj1323.CoverForest
import Conj1323.CoverForestLeaves

/-!
# Zaguia's 2019 Forest Cover Graph Theorem — Complete Zero-`sorry` Proof

We complete our pure tree-theoretic proof of **Zaguia (2019)** (*The 1/3–2/3 Conjecture for
Ordered Sets Whose Cover Graph Is a Forest*, Order 36):

* `hasBalancedPair_of_coverGraph_tree`:
  Every finite non-total poset whose cover graph is a tree has a Very Good Pair and therefore
  satisfies `HasBalancedPair P`.
* `hasBalancedPair_of_coverGraph_forest`:
  Every finite non-total poset whose cover graph is acyclic (a forest) satisfies `HasBalancedPair P`.
* `upstream_of_coverGraph_forest`:
  Direct theorem in the exact upstream `Conjecture_1_3_to_2_3` signature!
-/

namespace Conj1323

open Set Finset SimpleGraph

universe u
variable {P : Type u} [Finite P] [PartialOrder P]

/-- In a tree, if a simple path `Walk.cons h_uv0 q` starts with `u - v0` and `x` is a neighbor
of `u` with `x ≠ v0`, then `x` does not appear anywhere on the path (so every vertex on the path
lies in `OnSide x u`). -/
private lemma not_mem_cons_of_first_ne (htree : (coverGraph P).IsTree) {u v₀ r x : P}
    {huv₀ : (coverGraph P).Adj u v₀} {q : (coverGraph P).Walk v₀ r}
    (hpath : (Walk.cons huv₀ q).IsPath) (hux : (coverGraph P).Adj u x) (hne : x ≠ v₀) :
    x ∉ (Walk.cons huv₀ q).support := by
  classical
  intro hmem
  rw [Walk.support_cons, List.mem_cons] at hmem
  rcases hmem with h1 | h2
  · exact hux.ne h1.symm
  · have heq1 : treePath htree u x = ⟨Walk.cons hux Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hux.ne])⟩ :=
      (treePath_eq htree _).symm
    have heq2 : treePath htree u x = ⟨(Walk.cons huv₀ q).takeUntil x (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h2),
        hpath.takeUntil (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h2)⟩ :=
      (treePath_eq htree _).symm
    have hlen : (Walk.cons hux Walk.nil).length =
        ((Walk.cons huv₀ q).takeUntil x (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h2)).length :=
      congrArg (fun (pt : (coverGraph P).Path u x) => pt.1.length) (heq1.symm.trans heq2)
    have htake : (Walk.cons huv₀ q).takeUntil x (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ h2) =
        Walk.cons huv₀ (q.takeUntil x h2) := Walk.takeUntil_cons h2 hux.ne huv₀
    rw [htake, Walk.length_cons, Walk.length_cons, Walk.length_nil] at hlen
    have hq0 : (q.takeUntil x h2).length = 0 := by omega
    exact hne (Walk.eq_of_length_eq_zero hq0).symm

/-- Every vertex on a simple path `Walk.cons huv₀ q` avoiding `x` lies in `OnSide x u`. -/
private lemma onSide_of_mem_cons_first_ne (htree : (coverGraph P).IsTree) {u v₀ r x z : P}
    {huv₀ : (coverGraph P).Adj u v₀} {q : (coverGraph P).Walk v₀ r}
    (hpath : (Walk.cons huv₀ q).IsPath) (hux : (coverGraph P).Adj u x) (hne : x ≠ v₀)
    (hz : z ∈ (Walk.cons huv₀ q).support) : OnSide x u z := by
  classical
  have hx_not := not_mem_cons_of_first_ne htree hpath hux hne
  exact ⟨(Walk.cons huv₀ q).takeUntil z hz, hpath.takeUntil hz,
    fun h => hx_not (Walk.support_takeUntil_subset_support _ hz h)⟩

/-- Shared Case (1a / 2B-i):
If `y₁ ≠ y₂`, `y₁ ⋖ v₁`, `y₂ ⋖ v₁`, `OnSide v₁ y₁` is branch-free, `w₂ ⋖ u₁` with `y₂, u₁`
bounding a branch-free DOWN interval `I(v₁, w₂)`, and `D(w₂)` is a chain, then `(y₁, y₂)` is
a Dual Very Good Pair ⇒ `HasBalancedPair P`! -/
private lemma hasBalancedPair_of_sib_down_spine (htree : (coverGraph P).IsTree)
    {v₁ w₂ y₁ y₂ u₁ : P} (hne : y₁ ≠ y₂) (hy1 : y₁ ⋖ v₁) (hy2 : y₂ ⋖ v₁) (hwu : w₂ ⋖ u₁)
    (hnb1 : ∀ z : P, OnSide v₁ y₁ z → ¬ IsBranch z)
    (hy2_on : OnSide w₂ u₁ y₂) (hu1_on : OnSide v₁ y₂ u₁)
    (hnb_I : ∀ z : P, OnSide v₁ y₂ z → OnSide w₂ u₁ z → ¬ IsBranch z)
    (hDw2 : ∀ x y : P, x < w₂ → y < w₂ → x ≤ y ∨ y ≤ x) :
    HasBalancedPair P := by
  obtain ⟨_, hDy1, hUy1, _⟩ := chainComp_down_props htree hy1 hnb1
  obtain ⟨hI_ch, hI_bd, hUy2, hDy2, _, _⟩ := spine_segment_down_props htree hy2 hwu hy2_on hu1_on hnb_I
  have h12 : ¬ y₁ ≤ y₂ := fun h => not_lt_of_ge ((hUy1 y₂).mp (lt_of_le_of_ne h hne)) hy2.lt
  have h21 : ¬ y₂ ≤ y₁ := fun h => not_lt_of_ge ((hUy2 y₁).mp (lt_of_le_of_ne h hne.symm)) hy1.lt
  refine hasBalancedPair_of_veryGoodPair_dual h12 h21 (fun z => (hUy1 z).trans (hUy2 z).symm) ?_ ?_
  · intro a b ha _ hb _
    exact onSide_chain_of_no_branch htree (Or.inr hy1) hnb1 ((hDy1 a).mp ha).1 ((hDy1 b).mp hb).1
  · intro a b ha _ hb _
    rcases (hDy2 a).mp ha with ⟨ha1, ha2, _⟩ | haw
    · rcases (hDy2 b).mp hb with ⟨hb1, hb2, _⟩ | hbw
      · exact hI_ch a b ha1 ha2 hb1 hb2
      · exact Or.inr (le_trans hbw (le_trans (le_of_lt hwu.lt) (hI_bd a ha1 ha2).1))
    · rcases (hDy2 b).mp hb with ⟨hb1, hb2, _⟩ | hbw
      · exact Or.inl (le_trans haw (le_trans (le_of_lt hwu.lt) (hI_bd b hb1 hb2).1))
      · rcases eq_or_lt_of_le haw with rfl | h1
        · exact Or.inr hbw
        · rcases eq_or_lt_of_le hbw with rfl | h2
          · exact Or.inl (le_of_lt h1)
          · exact hDw2 a b h1 h2

/-- Shared Case (2A-i adj / 2B-ii):
If `DownLeaf v₁` has `y_br = w₂` (`w₂ ⋖ v₁`) and `w₂` has a branch-free upper cover `w₂ ⋖ u`
with `u ≠ v₁`, then `(t₁, t_u)` is a Dual Very Good Pair ⇒ `HasBalancedPair P`! -/
private lemma hasBalancedPair_of_w2_up_chain (htree : (coverGraph P).IsTree)
    {v₁ w₂ y₁ u : P} (hy1_ne : y₁ ≠ w₂) (hy1 : y₁ ⋖ v₁) (hwv : w₂ ⋖ v₁)
    (hnb1 : ∀ z : P, OnSide v₁ y₁ z → ¬ IsBranch z)
    (hdown_only : ∀ y : P, y ⋖ v₁ → y = y₁ ∨ y = w₂)
    (hup_nb : ∀ x : P, v₁ ⋖ x → ∀ z : P, OnSide v₁ x z → ¬ IsBranch z)
    (hup_uniq : ∀ x₁ x₂ : P, v₁ ⋖ x₁ → v₁ ⋖ x₂ → x₁ = x₂)
    (hu_ne : u ≠ v₁) (hwu : w₂ ⋖ u) (hnbu : ∀ z : P, OnSide w₂ u z → ¬ IsBranch z) :
    HasBalancedPair P := by
  obtain ⟨hle1, _, _, _⟩ := chainComp_down_props htree hy1 hnb1
  obtain ⟨hU1_ch, t₁, hv1_t1, ht1_max, _, ht1_D⟩ := upSet_chain_of_unique_up_no_branch htree v₁ hup_uniq hup_nb
  obtain ⟨_, _, _, t_u, htu_on, htu_max, htu_D⟩ := chainComp_up_props htree hwu hnbu
  have ht1_on_v1 : OnSide w₂ v₁ t₁ := by
    obtain ⟨p, hp⟩ := exists_upWalk_of_le hv1_t1
    refine ⟨p, hp.isPath, fun hw_in => ?_⟩
    -- every vertex on `p` is `≥ v₁`, so cannot be `w₂ < v₁`!
    have hge : ∀ {a b : P} (r : (coverGraph P).Walk a b), IsUpWalk r → ∀ z ∈ r.support, a ≤ z := by
      intro a b r hr z hz
      induction r with
      | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ le_refl _
      | cons _ r' ih =>
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact le_refl _
        · exact le_trans (le_of_lt hr.1.lt) (ih hr.2 hz')
    exact not_lt_of_ge (hge p hp w₂ hw_in) hwv.lt
  have ht_ne : t₁ ≠ t_u := by
    intro heq; subst heq
    have h1 : OnSide u w₂ t₁ := by
      rcases ht1_on_v1 with ⟨p, hp, hw_not⟩
      have hadj : (coverGraph P).Adj w₂ v₁ := Or.inl hwv
      have hpath : (Walk.cons hadj p).IsPath := Walk.IsPath.cons hp hw_not
      exact onSide_of_mem_cons_first_ne htree hpath (Or.inl hwu) hu_ne (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.end_mem_support p))
    exact onSide_disjoint htree.2 (Or.inl hwu) t₁ ⟨htu_on, h1⟩
  have h12' : ¬ t₁ ≤ t_u := fun h => ht1_max t_u (lt_of_le_of_ne h ht_ne)
  have h21' : ¬ t_u ≤ t₁ := fun h => htu_max t₁ (lt_of_le_of_ne h ht_ne.symm)
  refine hasBalancedPair_of_veryGoodPair_dual h12' h21' (fun z => by simp [ht1_max z, htu_max z]) ?_ ?_
  · -- `D(t₁) \ D(t_u)` is a chain (`⊆ OnSide v₁ y₁ ∪ {v₁} ∪ U(v₁)`)!
    have hmem : ∀ z : P, z < t₁ → ¬ z < t_u → OnSide v₁ y₁ z ∨ v₁ ≤ z := by
      intro z hzt1 hntu
      rcases ht1_D z hzt1 with hzv1 | hv1z
      · rcases eq_or_lt_of_le hzv1 with rfl | hlt
        · exact Or.inr (le_refl z)
        · obtain ⟨y, hzy, hyv1⟩ := exists_le_covBy_of_lt hlt
          rcases hdown_only y hyv1 with rfl | rfl
          · exact Or.inl (by
              rcases eq_or_lt_of_le hzy with rfl | hlt'
              · exact onSide_self (ne_of_gt hy1.lt)
              · exact ((chainComp_down_props htree hy1 hnb1).2.1 z).mp hlt' |>.1)
          · exact absurd ((htu_D z).mpr (Or.inr hzy)) hntu
      · exact Or.inr (le_of_lt hv1z)
    intro a b ha1 ha2 hb1 hb2
    rcases hmem a ha1 ha2 with ha_on | hva
    · rcases hmem b hb1 hb2 with hb_on | hvb
      · exact onSide_chain_of_no_branch htree (Or.inr hy1) hnb1 ha_on hb_on
      · exact Or.inl (le_trans (hle1 a ha_on) (le_trans (le_of_lt hy1.lt) hvb))
    · rcases hmem b hb1 hb2 with hb_on | hvb
      · exact Or.inr (le_trans (hle1 b hb_on) (le_trans (le_of_lt hy1.lt) hva))
      · rcases eq_or_lt_of_le hva with rfl | h1
        · exact Or.inl hvb
        · rcases eq_or_lt_of_le hvb with rfl | h2
          · exact Or.inr (le_of_lt h1)
          · exact hU1_ch a b h1 h2
  · -- `D(t_u) \ D(t₁)` is a chain (`⊆ OnSide w₂ u`)!
    have hmem : ∀ z : P, z < t_u → ¬ z < t₁ → OnSide w₂ u z := by
      intro z hztu hnt1
      rcases (htu_D z).mp hztu with ⟨hz_on, _⟩ | hzw
      · exact hz_on
      · exact absurd (lt_of_le_of_lt hzw (lt_of_lt_of_le hwv.lt hv1_t1)) hnt1
    intro a b ha1 ha2 hb1 hb2
    exact onSide_chain_of_no_branch htree (Or.inl hwu) hnbu (hmem a ha1 ha2) (hmem b hb1 hb2)

/-- Extract the next branch vertex `w` along `treePath a v₂` together with its first edge `a - s`,
last edge `q - w`, direction monotonicity, and branch-free interior/side properties! -/
private lemma spine_next_branch (htree : (coverGraph P).IsTree) {v₁ v₂ a : P}
    (hall_on : ∀ z : P, IsBranch z → z ∈ (treePath htree v₁ v₂).1.support)
    (ha_on : a ∈ (treePath htree v₁ v₂).1.support) (hv2B : IsBranch v₂) (ha_ne : a ≠ v₂) :
    ∃ (s q w : P) (has : (coverGraph P).Adj a s) (hqw : (coverGraph P).Adj q w),
      IsBranch w ∧
      w ∈ (treePath htree v₁ v₂).1.support ∧
      (s ∈ (treePath htree a v₂).1.support) ∧
      (∀ z ∈ (treePath htree w v₂).1.support, z ∈ (treePath htree a v₂).1.support) ∧
      (s ⋖ a → w ⋖ q ∧ w ≤ s) ∧
      (a ⋖ s → q ⋖ w ∧ s ≤ w) ∧
      (s = w → q = a) ∧
      (s ≠ w → OnSide w q s ∧ OnSide a s q ∧
        ∀ z : P, OnSide a s z → OnSide w q z → ¬ IsBranch z) ∧
      (OnSide w q a) ∧
      (a ≠ v₁ → ∀ x : P, (coverGraph P).Adj a x → x ≠ s →
        ∀ p1 : (coverGraph P).Walk a v₁, p1.IsPath → True) ∧
      (w ≠ v₂ → ∃ (s' : P) (hws' : (coverGraph P).Adj w s'),
        s' ≠ q ∧ s' ∈ (treePath htree w v₂).1.support ∧
        (∀ x : P, (coverGraph P).Adj w x → x ≠ q → x ≠ s' →
          ∀ z : P, OnSide w x z → ¬ IsBranch z)) := by
  classical
  -- Decompose `treePath v₁ v₂` at `a`: `π = takeUntil a ++ dropUntil a`!
  have hpi_eq_av2 : (treePath htree a v₂).1 = (treePath htree v₁ v₂).1.dropUntil a ha_on := by
    have hpath_drop := (treePath htree v₁ v₂).2.dropUntil ha_on
    exact congrArg Subtype.val (treePath_eq htree ⟨_, hpath_drop⟩).symm
  have hpi_eq_v1a : (treePath htree v₁ a).1 = (treePath htree v₁ v₂).1.takeUntil a ha_on := by
    have hpath_take := (treePath htree v₁ v₂).2.takeUntil ha_on
    exact congrArg Subtype.val (treePath_eq htree ⟨_, hpath_take⟩).symm
  have hpi_split : ∀ z ∈ (treePath htree v₁ v₂).1.support,
      z ∈ (treePath htree v₁ a).1.support ∨ z ∈ (treePath htree a v₂).1.support := by
    intro z hz
    have hcat := Walk.take_spec (treePath htree v₁ v₂).1 ha_on
    rw [← hcat, Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact Or.inl (hpi_eq_v1a.symm ▸ h1)
    · exact Or.inr (hpi_eq_av2.symm ▸ List.mem_of_mem_tail h2)
  cases hp : (treePath htree a v₂).1 with
  | nil => exact absurd rfl ha_ne
  | @cons _ s _ has tail =>
    have hpath_av2 : (Walk.cons has tail).IsPath := hp ▸ (treePath htree a v₂).2
    obtain ⟨w, hw_mem, hwB, hno_tail⟩ := exists_first_branch_on_walk tail hv2B
    have hw_av2 : w ∈ (Walk.cons has tail).support := by
      rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hw_mem
    have hw_pi : w ∈ (treePath htree v₁ v₂).1.support := by
      have h1 : w ∈ ((treePath htree v₁ v₂).1.dropUntil a ha_on).support := by
        rw [← hpi_eq_av2, hp]; exact hw_av2
      exact Walk.support_dropUntil_subset_support _ ha_on h1
    have haw_ne : a ≠ w := by
      intro heq; subst heq
      have hnd := hpath_av2.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 hw_mem
    let seg : (coverGraph P).Walk a w := Walk.cons has (tail.takeUntil w hw_mem)
    have hseg_path : seg.IsPath := by
      have htake : (Walk.cons has tail).takeUntil w hw_av2 = seg := Walk.takeUntil_cons hw_mem haw_ne has
      rw [← htake]; exact hpath_av2.takeUntil hw_av2
    have hseg_eq : (treePath htree a w).1 = seg := congrArg Subtype.val (treePath_eq htree ⟨seg, hseg_path⟩).symm
    have hseg_int_nb : ∀ z ∈ seg.support, z ≠ a → z ≠ w → ¬ IsBranch z := by
      intro z hz hza hzw
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact absurd rfl hza
      · exact hno_tail z hz' hzw
    -- Extract the last vertex `q` before `w` from `seg.reverse`!
    cases hr : seg.reverse with
    | nil => exact absurd rfl haw_ne.symm
    | @cons _ q _ hwg rev_tail =>
      have hqw : (coverGraph P).Adj q w := hwg.symm
      have hrev_path : (Walk.cons hwg rev_tail).IsPath := hr ▸ hseg_path.reverse
      have hmono := segment_mono_of_no_interior_branch seg hseg_path hseg_int_nb
      have hdown_dir : s ⋖ a → w ⋖ q ∧ w ≤ s := by
        intro hsa
        rcases hmono with hup | hdn
        · exact absurd hup.1.lt (lt_asymm hsa.lt)
        · rw [hr] at hdn
          have hwq : w ⋖ q := hdn.1
          have hws : w ≤ s := by
            -- `tail.takeUntil w hw_mem` has reverse that is an `IsUpWalk` from `w` to `s`!
            have hrev : seg.reverse = (tail.takeUntil w hw_mem).reverse.append (Walk.cons has.symm Walk.nil) :=
              Walk.reverse_cons has _
            rw [← hr, hrev] at hdn
            exact ((isUpWalk_append_iff _ _).mp hdn).1.le
          exact ⟨hwq, hws⟩
      have hup_dir : a ⋖ s → q ⋖ w ∧ s ≤ w := by
        intro has'
        rcases hmono with hup | hdn
        · have hsw : s ≤ w := hup.2.le
          have hqw' : q ⋖ w := by
            -- reverse of `Walk.cons hwg rev_tail` is `seg`, so its last step is `q ⋖ w`!
            have hseg_rev : seg = rev_tail.reverse.append (Walk.cons hqw Walk.nil) := by
              have h1 := congrArg Walk.reverse hr
              rw [Walk.reverse_reverse, Walk.reverse_cons] at h1
              exact h1
            rw [hseg_rev] at hup
            exact ((isUpWalk_append_iff _ _).mp hup).2.1
          exact ⟨hqw', hsw⟩
        · have hrev : seg.reverse = (tail.takeUntil w hw_mem).reverse.append (Walk.cons has.symm Walk.nil) :=
            Walk.reverse_cons has _
          rw [hrev] at hdn
          exact absurd ((isUpWalk_append_iff _ _).mp hdn).2.1.lt (lt_asymm has'.lt)
      have hsw_eq : s = w → q = a := by
        intro hsw
        subst hsw
        have hlen1 : (tail.takeUntil s hw_mem).length = 0 := by
          have heq : treePath htree s s = ⟨tail.takeUntil s hw_mem, hpath_av2.of_cons.takeUntil hw_mem⟩ :=
            (treePath_eq htree _).symm
          have h0 := (treeDist_eq_zero_iff htree s s).mpr rfl
          unfold treeDist at h0; rw [heq] at h0
          exact h0
        have hseg_len : seg.length = 1 := by simp [seg, hlen1]
        have hr_len : (Walk.cons hwg rev_tail).length = 1 := by rw [← hr, Walk.length_reverse, hseg_len]
        rw [Walk.length_cons] at hr_len
        have hrt0 : rev_tail.length = 0 := by omega
        exact Walk.eq_of_length_eq_zero hrt0
      have ha_on_wq : OnSide w q a := by
        refine ⟨rev_tail, hrev_path.of_cons, ?_⟩
        have hnd := hrev_path.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hwv2_eq : (treePath htree w v₂).1 = (Walk.cons has tail).dropUntil w hw_av2 :=
        congrArg Subtype.val (treePath_eq htree ⟨_, hpath_av2.dropUntil hw_av2⟩).symm
      have hwv2_sub : ∀ z ∈ (treePath htree w v₂).1.support, z ∈ (Walk.cons has tail).support := by
        intro z hz
        rw [hwv2_eq] at hz
        exact Walk.support_dropUntil_subset_support _ hw_av2 hz
      -- Key fact: `treePath v₁ a` lies in `OnSide s a` (`s ∉ (treePath v₁ a).support`)!
      have hv1a_on_sa : ∀ z ∈ (treePath htree v₁ a).1.support, OnSide s a z := by
        intro z hz
        have hnd := (treePath htree v₁ v₂).2.support_nodup
        have hcat := Walk.take_spec (treePath htree v₁ v₂).1 ha_on
        rw [← hcat, Walk.support_append, List.nodup_append] at hnd
        have hs_in_drop_tail : s ∈ ((treePath htree v₁ v₂).1.dropUntil a ha_on).support.tail := by
          rw [← hpi_eq_av2, hp, Walk.support_cons, List.tail_cons]
          exact Walk.start_mem_support tail
        have hs_not_v1a : s ∉ (treePath htree v₁ a).1.support := by
          rw [hpi_eq_v1a]
          intro hsin
          exact hnd.2.2 s hsin s hs_in_drop_tail rfl
        have hrev_v1a := (treePath htree v₁ a).2.reverse
        have hz_rev : z ∈ (treePath htree v₁ a).1.reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]; exact hz
        refine ⟨(treePath htree v₁ a).1.reverse.takeUntil z hz_rev, hrev_v1a.takeUntil hz_rev, ?_⟩
        intro hsin
        have hs1 := Walk.support_takeUntil_subset_support _ hz_rev hsin
        rw [Walk.support_reverse, List.mem_reverse] at hs1
        exact hs_not_v1a hs1
      -- Key fact: `treePath w v₂` lies in `OnSide q w` (`q ∉ (treePath w v₂).support`)!
      have hwv2_on_qw : ∀ z ∈ (treePath htree w v₂).1.support, OnSide q w z := by
        intro z hz
        have hnd := hpath_av2.support_nodup
        have hcat := Walk.take_spec (Walk.cons has tail) hw_av2
        rw [← hcat, Walk.support_append, List.nodup_append] at hnd
        have htake_eq : (Walk.cons has tail).takeUntil w hw_av2 = seg := Walk.takeUntil_cons hw_mem haw_ne has
        have hq_in_seg : q ∈ seg.support := by
          have h1 : q ∈ seg.reverse.support := by
            rw [hr, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
          rwa [Walk.support_reverse, List.mem_reverse] at h1
        have hq_not_wv2 : q ∉ (treePath htree w v₂).1.support := by
          intro hqin
          rw [hwv2_eq] at hqin
          cases hds : ((Walk.cons has tail).dropUntil w hw_av2).support with
          | nil => simp [hds] at hqin
          | cons hd tl =>
            have hhd : hd = w := by
              have := Walk.head_support ((Walk.cons has tail).dropUntil w hw_av2)
              simpa [hds] using this
            rw [hds, List.mem_cons] at hqin
            rcases hqin with rfl | htl
            · exact hqw.ne hhd
            · rw [htake_eq] at hnd
              have hq_tail : q ∈ ((Walk.cons has tail).dropUntil w hw_av2).support.tail := by
                rw [hds]; exact htl
              exact hnd.2.2 q hq_in_seg q hq_tail rfl
        refine ⟨(treePath htree w v₂).1.takeUntil z hz, (treePath htree w v₂).2.takeUntil hz, ?_⟩
        intro hqin
        exact hq_not_wv2 (Walk.support_takeUntil_subset_support _ hz hqin)
      refine ⟨s, q, w, has, hqw, hwB, hw_pi,
        by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _),
        hwv2_sub, hdown_dir, hup_dir, hsw_eq, ?_, ha_on_wq, fun _ _ _ _ _ _ => trivial, ?_⟩
      · intro hsw_ne
        have hs_on_wq : OnSide w q s := by
          have hs_in_rev : s ∈ rev_tail.support := by
            have h1 : s ∈ seg.reverse.support := by
              rw [Walk.support_reverse, List.mem_reverse, Walk.support_cons]
              exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
            rw [hr, Walk.support_cons, List.mem_cons] at h1
            exact h1.resolve_left hsw_ne
          refine ⟨rev_tail.takeUntil s hs_in_rev, hrev_path.of_cons.takeUntil hs_in_rev, ?_⟩
          intro hwin
          have hnd := hrev_path.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.support_takeUntil_subset_support _ hs_in_rev hwin)
        have hq_on_as : OnSide a s q := by
          have hq_in_tail : q ∈ (tail.takeUntil w hw_mem).support := by
            have h1 : q ∈ seg.support := by
              have h2 : q ∈ seg.reverse.support := by
                rw [hr, Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
              rwa [Walk.support_reverse, List.mem_reverse] at h2
            rw [Walk.support_cons, List.mem_cons] at h1
            rcases h1 with hqa | hqt
            · exfalso
              have hlen1 : rev_tail.length = 0 := by
                rcases hqa with rfl
                have heq_p : treePath htree q q = ⟨rev_tail, hrev_path.of_cons⟩ :=
                  (treePath_eq htree _).symm
                have h0 := (treeDist_eq_zero_iff htree q q).mpr rfl
                unfold treeDist at h0; rw [heq_p] at h0
                exact h0
              have hseg_len : seg.length = 1 := by
                have h1 : seg.reverse.length = (Walk.cons hwg rev_tail).length := congrArg Walk.length hr
                rw [Walk.length_reverse] at h1
                have h2 : (Walk.cons hwg rev_tail).length = rev_tail.length + 1 := Walk.length_cons hwg rev_tail
                omega
              have ht0 : (tail.takeUntil w hw_mem).length = 0 := by
                have h2 : seg.length = (tail.takeUntil w hw_mem).length + 1 := rfl
                omega
              exact hsw_ne (Walk.eq_of_length_eq_zero ht0)
            · exact hqt
          refine ⟨(tail.takeUntil w hw_mem).takeUntil q hq_in_tail, hseg_path.of_cons.takeUntil hq_in_tail, ?_⟩
          intro hain
          have hnd := hseg_path.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (Walk.support_takeUntil_subset_support _ hq_in_tail hain)
        refine ⟨hs_on_wq, hq_on_as, fun z hz1 hz2 hzB => ?_⟩
        have hz_pi : z ∈ (treePath htree v₁ v₂).1.support := hall_on z hzB
        rcases hpi_split z hz_pi with hz_v1a | hz_av2
        · exact onSide_disjoint htree.2 has z ⟨hz1, hv1a_on_sa z hz_v1a⟩
        · have hcat := Walk.take_spec (Walk.cons has tail) hw_av2
          rw [hp, ← hcat, Walk.support_append, List.mem_append] at hz_av2
          rcases hz_av2 with hz_seg | hz_drop
          · have htake_eq : (Walk.cons has tail).takeUntil w hw_av2 = seg := Walk.takeUntil_cons hw_mem haw_ne has
            rw [htake_eq] at hz_seg
            have hza : z ≠ a := fun h => not_onSide_base a s (h ▸ hz1)
            have hzw : z ≠ w := fun h => not_onSide_base w q (h ▸ hz2)
            exact hseg_int_nb z hz_seg hza hzw hzB
          · have hz_wv2 : z ∈ (treePath htree w v₂).1.support := by
              rw [hwv2_eq]; exact List.mem_of_mem_tail hz_drop
            exact onSide_disjoint htree.2 hqw.symm z ⟨hz2, hwv2_on_qw z hz_wv2⟩
      · intro hwv2_ne
        cases hpw : (treePath htree w v₂).1 with
        | nil => exact absurd rfl hwv2_ne
        | @cons _ s' _ hws' tail' =>
          have hpw_path : (Walk.cons hws' tail').IsPath := hpw ▸ (treePath htree w v₂).2
          have hs'_in : s' ∈ (Walk.cons hws' tail').support := by
            rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
          have hs'_ne_q : s' ≠ q := by
            intro heq; subst heq
            have h1 := hwv2_on_qw s' (hpw.symm ▸ hs'_in)
            exact not_onSide_base s' w h1
          refine ⟨s', hws', hs'_ne_q, hs'_in, fun x hwx hxq hxs' z hz_on hzB => ?_⟩
          -- `z ∈ π.support = (treePath v₁ a).support ∪ seg.support ∪ (treePath w v₂).support`!
          have hz_pi : z ∈ (treePath htree v₁ v₂).1.support := hall_on z hzB
          -- Check `z ∈ (treePath w v₂)` vs `z ∈ (treePath v₁ w)`!
          have hpi_w_split : z ∈ (treePath htree v₁ w).1.support ∨ z ∈ (treePath htree w v₂).1.support := by
            have hcat := Walk.take_spec (treePath htree v₁ v₂).1 hw_pi
            rw [← hcat, Walk.support_append, List.mem_append] at hz_pi
            rcases hz_pi with h1 | h2
            · have htake : (treePath htree v₁ w).1 = (treePath htree v₁ v₂).1.takeUntil w hw_pi :=
                congrArg Subtype.val (treePath_eq htree ⟨_, (treePath htree v₁ v₂).2.takeUntil hw_pi⟩).symm
              exact Or.inl (htake.symm ▸ h1)
            · have hdrop : (treePath htree w v₂).1 = (treePath htree v₁ v₂).1.dropUntil w hw_pi :=
                congrArg Subtype.val (treePath_eq htree ⟨_, (treePath htree v₁ v₂).2.dropUntil hw_pi⟩).symm
              exact Or.inr (hdrop.symm ▸ List.mem_of_mem_tail h2)
          rcases hpi_w_split with hz_v1w | hz_wv2
          · -- `treePath w v₁` starts with `w - q`!
            -- Wait: prove `z ∈ OnSide x w` via `treePath w v₁`!
            have hwv1_eq : (treePath htree w v₁).1 = (Walk.cons hwg rev_tail).append (treePath htree v₁ a).1.reverse := by
              -- Actually `treePath w v₁` is `seg.reverse ++ (treePath v₁ a).reverse`, which is a path!
              have hcat_path : ((Walk.cons hwg rev_tail).append (treePath htree v₁ a).1.reverse).IsPath := by
                rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
                refine ⟨hrev_path.support_nodup, (treePath htree v₁ a).2.reverse.support_nodup.tail, ?_⟩
                intro y1 hy1 y2 hy2 heq
                subst heq
                have hy1_seg : y1 ∈ seg.support := by
                  rw [← hr, Walk.support_reverse, List.mem_reverse] at hy1; exact hy1
                have hy2_v1a : y1 ∈ (treePath htree v₁ a).1.support := by
                  have h1 := List.mem_of_mem_tail hy2
                  rwa [Walk.support_reverse, List.mem_reverse] at h1
                have hy1_ne_a : y1 ≠ a := by
                  intro hya; rcases hya with rfl
                  have hnd := (treePath htree v₁ y1).2.reverse.support_nodup
                  cases hst : (treePath htree v₁ y1).1.reverse.support with
                  | nil => simp [hst] at hy2
                  | cons hd tl =>
                    have hhd : hd = y1 := by
                      have := Walk.head_support (treePath htree v₁ y1).1.reverse
                      simpa [hst] using this
                    rw [hst, List.nodup_cons] at hnd
                    rw [hst, List.tail_cons] at hy2
                    exact hnd.1 (hhd ▸ hy2)
                have hnd_pi := (treePath htree v₁ v₂).2.support_nodup
                have hcat_pi := Walk.take_spec (treePath htree v₁ v₂).1 ha_on
                rw [← hcat_pi, Walk.support_append, List.nodup_append] at hnd_pi
                have hy1_in_take : y1 ∈ ((treePath htree v₁ v₂).1.takeUntil a ha_on).support :=
                  hpi_eq_v1a ▸ hy2_v1a
                have hy1_in_drop_tail : y1 ∈ ((treePath htree v₁ v₂).1.dropUntil a ha_on).support.tail := by
                  rw [← hpi_eq_av2, hp, Walk.support_cons, List.tail_cons]
                  rw [Walk.support_cons, List.mem_cons] at hy1_seg
                  rcases hy1_seg with hya | hyt
                  · exact absurd hya hy1_ne_a
                  · exact Walk.support_takeUntil_subset_support tail hw_mem hyt
                exact hnd_pi.2.2 y1 hy1_in_take y1 hy1_in_drop_tail rfl
              exact congrArg Subtype.val (treePath_eq htree ⟨_, hcat_path⟩).symm
            have hcons_eq : (Walk.cons hwg rev_tail).append (treePath htree v₁ a).1.reverse =
                Walk.cons hwg (rev_tail.append (treePath htree v₁ a).1.reverse) := rfl
            have hz_wv1 : z ∈ (Walk.cons hwg (rev_tail.append (treePath htree v₁ a).1.reverse)).support := by
              have hrev_eq : (treePath htree w v₁).1 = (treePath htree v₁ w).1.reverse :=
                congrArg Subtype.val (treePath_eq htree ⟨_, (treePath htree v₁ w).2.reverse⟩).symm
              have h1 : z ∈ (treePath htree w v₁).1.support := by
                rw [hrev_eq, Walk.support_reverse, List.mem_reverse]; exact hz_v1w
              rwa [hwv1_eq, hcons_eq] at h1
            have hpath_wv1 : (Walk.cons hwg (rev_tail.append (treePath htree v₁ a).1.reverse)).IsPath := by
              rw [← hcons_eq, ← hwv1_eq]; exact (treePath htree w v₁).2
            exact onSide_disjoint htree.2 hwx z
              ⟨hz_on, onSide_of_mem_cons_first_ne htree hpath_wv1 hwx hxq hz_wv1⟩
          · rw [hpw] at hz_wv2
            exact onSide_disjoint htree.2 hwx z
              ⟨hz_on, onSide_of_mem_cons_first_ne htree hpw_path hwx hxs' hz_wv2⟩

/-- **Single-Path Spine Theorem**:
If `v₁ ≠ v₂`, `DownLeaf v₁`, `UpLeaf v₂`, `NoDoubleBranchFree P`, and EVERY branch vertex of `P`
lies on `π = treePath htree v₁ v₂`, then `HasBalancedPair P`! -/
lemma hasBalancedPair_of_spine (htree : (coverGraph P).IsTree) (hnd : NoDoubleBranchFree P)
    {v₁ v₂ : P} (hv12 : v₁ ≠ v₂) (hd1 : DownLeaf v₁) (hu2 : UpLeaf v₂)
    (hall_on : ∀ z : P, IsBranch z → z ∈ (treePath htree v₁ v₂).1.support) :
    HasBalancedPair P := by
  classical
  -- Unpack `DownLeaf v₁` and `UpLeaf v₂`
  rcases hd1 with ⟨y₁, y_br₁, hy1_ne, hy1, hy_br1, hnb1, hz_br1, hdown1_only, hup1_nb, hup1_uniq⟩
  rcases hu2 with ⟨u_ch₂, u_br₂, hu2_ne, hu_ch2, hu_br2, hnb_u2, hz_br2, hup2_only, hdown2_nb, hdown2_uniq⟩
  have hv1B : IsBranch v₁ := Or.inl ⟨y₁, y_br₁, hy1_ne, hy1, hy_br1⟩
  have hv2B : IsBranch v₂ := Or.inr ⟨u_ch₂, u_br₂, hu2_ne, hu_ch2, hu_br2⟩
  -- Unpack minimal `a₁` of `OnSide v₁ y₁` (with `U(a₁)` a chain!) and maximal `t₁` of `U(v₁)`
  obtain ⟨hle1, _, _, a₁, ha1_on, ha1_min, ha1_U⟩ := chainComp_down_props htree hy1 hnb1
  obtain ⟨hU1_ch, _⟩ := upSet_chain_of_unique_up_no_branch htree v₁ hup1_uniq hup1_nb
  -- Unpack maximal `t₂` of `OnSide v₂ u_ch₂` (with `D(t₂)` a chain!) and minimal `a₂_v2` of `D(v₂)`
  obtain ⟨hD2_ch, a₂_v2, ha2v2_le, ha2v2_min, _, ha2v2_U⟩ :=
    downSet_chain_of_unique_down_no_branch htree v₂ hdown2_uniq hdown2_nb
  obtain ⟨hge_u2, _, _, t₂, ht2_on, ht2_max, ht2_D⟩ := chainComp_up_props htree hu_ch2 hnb_u2
  -- First step from `v₁` along `π = treePath v₁ v₂`
  obtain ⟨y₂, u₁, w₂, hv1y2, hu1w2, hw2B, hw2_pi, hy2_in_pi, _, hdown1_dir, _, hy2w2_eq, hy2w2_ne,
      hv1_on_w2u1, _, hw2_next⟩ :=
    spine_next_branch htree hall_on (Walk.start_mem_support _) hv2B hv12
  -- `y₂` MUST equal `y_br₁` (so `y₂ ⋖ v₁`!) because `w₂` is a branch vertex on `OnSide v₁ y₂`!
  have hy2_eq_ybr1 : y₂ = y_br₁ := by
    by_contra hne_br
    -- Every neighbor of `v₁` other than `y_br₁` is branch-free!
    have hnb_y2 : ∀ z : P, OnSide v₁ y₂ z → ¬ IsBranch z := by
      rcases hv1y2 with hup | hdn
      · exact hup1_nb y₂ hup
      · rcases hdown1_only y₂ hdn with rfl | rfl
        · exact hnb1
        · exact absurd rfl hne_br
    -- Yet `v₂ ∈ OnSide v₁ y₂` (since `y₂` is the second vertex of `treePath v₁ v₂`)!
    cases hp : (treePath htree v₁ v₂).1 with
    | nil => exact absurd rfl hv12
    | @cons _ s0 _ hs0 q0 =>
      have hs0_eq : s0 = y₂ := by
        by_contra hne_s0
        exact not_mem_cons_of_first_ne htree (hp ▸ (treePath htree v₁ v₂).2) hv1y2 (Ne.symm hne_s0) (hp ▸ hy2_in_pi)
      subst hs0_eq
      have hv2_on : OnSide v₁ s0 v₂ := by
        have hpath0 : (Walk.cons hs0 q0).IsPath := hp ▸ (treePath htree v₁ v₂).2
        refine ⟨q0, hpath0.of_cons, ?_⟩
        have hnd := hpath0.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      exact hnb_y2 v₂ hv2_on hv2B
  rcases hy2_eq_ybr1.symm with rfl
  -- So `y_br₁ ⋖ v₁`, hence `w₂ ⋖ u₁` and `w₂ ≤ y_br₁`!
  obtain ⟨hw2u1, hw2_le_ybr1⟩ := hdown1_dir hy_br1
  -- Helper: `U(a₁)` is a chain
  have ha1_U_ch : ∀ x y : P, a₁ < x → a₁ < y → x ≤ y ∨ y ≤ x := by
    intro x y hx hy
    rcases (ha1_U x).mp hx with ⟨hx_on, _⟩ | hvx
    · rcases (ha1_U y).mp hy with ⟨hy_on, _⟩ | hvy
      · exact onSide_chain_of_no_branch htree (Or.inr hy1) hnb1 hx_on hy_on
      · exact Or.inl (le_trans (hle1 x hx_on) (le_trans (le_of_lt hy1.lt) hvy))
    · rcases (ha1_U y).mp hy with ⟨hy_on, _⟩ | hvy
      · exact Or.inr (le_trans (hle1 y hy_on) (le_trans (le_of_lt hy1.lt) hvx))
      · rcases eq_or_lt_of_le hvx with rfl | h1
        · exact Or.inl hvy
        · rcases eq_or_lt_of_le hvy with rfl | h2
          · exact Or.inr (le_of_lt h1)
          · exact hU1_ch x y h1 h2
  -- Helper: `D(t₂)` is a chain
  have ht2_D_ch : ∀ x y : P, x < t₂ → y < t₂ → x ≤ y ∨ y ≤ x := by
    intro x y hx hy
    rcases (ht2_D x).mp hx with ⟨hx_on, _⟩ | hxv
    · rcases (ht2_D y).mp hy with ⟨hy_on, _⟩ | hyv
      · exact onSide_chain_of_no_branch htree (Or.inl hu_ch2) hnb_u2 hx_on hy_on
      · exact Or.inr (le_trans hyv (le_trans (le_of_lt hu_ch2.lt) (hge_u2 x hx_on)))
    · rcases (ht2_D y).mp hy with ⟨hy_on, _⟩ | hyv
      · exact Or.inl (le_trans hxv (le_trans (le_of_lt hu_ch2.lt) (hge_u2 y hy_on)))
      · rcases eq_or_lt_of_le hxv with rfl | h1
        · exact Or.inr hyv
        · rcases eq_or_lt_of_le hyv with rfl | h2
          · exact Or.inl (le_of_lt h1)
          · exact hD2_ch x y h1 h2
  -- NOW SPLIT: CASE 1 (`w₂ = v₂`) vs CASE 2 (`w₂ ≠ v₂`)!
  by_cases hw2v2 : w₂ = v₂
  · rcases hw2v2 with rfl
    -- CASE 1: `w₂ = v₂`!
    by_cases hyw : y_br₁ = w₂
    · -- Subcase 1b: `y_br₁ = w₂` (`w₂ ⋖ v₁`) ⇒ `(a₁, a₂_v2)` is a Primal Very Good Pair!
      rcases hyw with rfl
      have ha1_ne_a2 : a₁ ≠ a₂_v2 := by
        intro heq; subst heq
        have ha2_on : OnSide v₁ y_br₁ a₁ := by
          obtain ⟨p, hp⟩ := exists_upWalk_of_le ha2v2_le
          refine ⟨p.reverse, hp.isPath.reverse, fun hv1_in => ?_⟩
          rw [Walk.support_reverse, List.mem_reverse] at hv1_in
          have hle_y : ∀ {c d : P} (r : (coverGraph P).Walk c d), IsUpWalk r → ∀ z ∈ r.support, z ≤ d := by
            intro c d r hr z hz
            induction r with
            | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ le_refl _
            | cons _ r' ih =>
              simp only [Walk.support_cons, List.mem_cons] at hz
              rcases hz with rfl | hz'
              · exact hr.le
              · exact ih hr.2 hz'
          exact not_lt_of_ge (hle_y p hp v₁ hv1_in) hy_br1.lt
        have ha1_in_v1 : OnSide y_br₁ v₁ a₁ := by
          rcases ha1_on with ⟨p, hp, hv1_not⟩
          have hadj1 : (coverGraph P).Adj v₁ y₁ := Or.inr hy1
          exact onSide_of_mem_cons_first_ne htree (huv₀ := hadj1) (Walk.IsPath.cons hp hv1_not) (Or.inr hy_br1) hy1_ne.symm
            (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.end_mem_support p))
        exact onSide_disjoint htree.2 (Or.inr hy_br1) a₁ ⟨ha2_on, ha1_in_v1⟩
      have h12 : ¬ a₁ ≤ a₂_v2 := fun h => ha2v2_min a₁ (lt_of_le_of_ne h ha1_ne_a2)
      have h21 : ¬ a₂_v2 ≤ a₁ := fun h => ha1_min a₂_v2 (lt_of_le_of_ne h ha1_ne_a2.symm)
      have hu_br2_eq : u_br₂ = v₁ := by
        rcases hup2_only v₁ hy_br1 with hch | hbr
        · exact absurd hv1B (hnb_u2 v₁ (hch ▸ onSide_self (ne_of_lt hy_br1.lt)))
        · exact hbr.symm
      refine hasBalancedPair_of_veryGoodPair h12 h21 (fun z => by simp [ha1_min z, ha2v2_min z])
        (fun x y hx _ hy _ => ha1_U_ch x y hx hy) ?_
      -- `U(a₂_v2) \ U(a₁)` is a chain (`⊆ D(w₂) ∪ {w₂} ∪ OnSide w₂ u_ch₂`)!
      have hmem : ∀ z : P, a₂_v2 < z → ¬ a₁ < z → z ≤ y_br₁ ∨ OnSide y_br₁ u_ch₂ z := by
        intro z hz1 hnz1
        rcases ha2v2_U z hz1 with hle | hlt
        · rcases eq_or_lt_of_le hle with rfl | hgt
          · exact Or.inl (le_refl _)
          · obtain ⟨u, hyu, huz⟩ := exists_covBy_le_of_lt hgt
            rcases hup2_only u hyu with rfl | rfl
            · exact Or.inr (by
                rcases eq_or_lt_of_le huz with rfl | hlt'
                · exact onSide_self (ne_of_lt hu_ch2.lt)
                · exact ((chainComp_up_props htree hu_ch2 hnb_u2).2.1 z).mp hlt' |>.1)
            · rw [hu_br2_eq] at huz
              exact absurd ((ha1_U z).mpr (Or.inr huz)) hnz1
        · exact Or.inl (le_of_lt hlt)
      intro x y hx1 hx2 hy1' hy2'
      rcases hmem x hx1 hx2 with hx_le | hx_on
      · rcases hmem y hy1' hy2' with hy_le | hy_on
        · rcases eq_or_lt_of_le hx_le with rfl | h1
          · exact Or.inr hy_le
          · rcases eq_or_lt_of_le hy_le with rfl | h2
            · exact Or.inl (le_of_lt h1)
            · exact hD2_ch x y h1 h2
        · exact Or.inl (le_trans hx_le (le_trans (le_of_lt hu_ch2.lt) (hge_u2 y hy_on)))
      · rcases hmem y hy1' hy2' with hy_le | hy_on
        · exact Or.inr (le_trans hy_le (le_trans (le_of_lt hu_ch2.lt) (hge_u2 x hx_on)))
        · exact onSide_chain_of_no_branch htree (Or.inl hu_ch2) hnb_u2 hx_on hy_on
    · -- Subcase 1a: `y_br₁ ≠ w₂` ⇒ `(y₁, y_br₁)` is a Dual Very Good Pair!
      obtain ⟨hy_on, hu_on, hnb_I⟩ := hy2w2_ne hyw
      exact hasBalancedPair_of_sib_down_spine htree hy1_ne hy1 hy_br1 hw2u1 hnb1 hy_on hu_on hnb_I hD2_ch
  · -- CASE 2: `w₂ ≠ v₂`!
    obtain ⟨s₂, hw2s2, hs2_ne_u1, hs2_in_w2v2, hw2_side_nb⟩ := hw2_next hw2v2
    rcases hw2s2 with hw2s2_up | hs2w2_dn
    · -- SUBCASE 2B: `w₂ ⋖ s₂` (going UP toward `v₂`!)
      -- Both `u₁` and `s₂` are upper covers of `w₂`, so EVERY lower cover of `w₂` is branch-free ⇒ `D(w₂)` is a chain!
      have hw2_dn_nb : ∀ y : P, y ⋖ w₂ → ∀ z : P, OnSide w₂ y z → ¬ IsBranch z := fun y hyw2 =>
        hw2_side_nb y (Or.inr hyw2) (fun h => lt_asymm hw2u1.lt (h ▸ hyw2.lt)) (fun h => lt_asymm hw2s2_up.lt (h ▸ hyw2.lt))
      have hw2_dn_uniq : ∀ y₁' y₂' : P, y₁' ⋖ w₂ → y₂' ⋖ w₂ → y₁' = y₂' := fun y₁' y₂' h1 h2 =>
        (hnd w₂).1 y₁' y₂' h1 h2 (hw2_dn_nb y₁' h1) (hw2_dn_nb y₂' h2)
      obtain ⟨hDw2_ch, a₂, ha2_le, ha2_min, _, ha2_U⟩ :=
        downSet_chain_of_unique_down_no_branch htree w₂ hw2_dn_uniq hw2_dn_nb
      by_cases hyw : y_br₁ = w₂
      · -- `y_br₁ = w₂` (`w₂ ⋖ v₁`), so `u₁ = v₁`!
        have hu1_eq_v1 : u₁ = v₁ := hy2w2_eq hyw
        rcases hyw.symm with rfl; rcases hu1_eq_v1.symm with rfl
        -- Check if `w₂` has a third upper cover `u ≠ v₁, s₂`!
        by_cases hex_u : ∃ u : P, w₂ ⋖ u ∧ u ≠ v₁ ∧ u ≠ s₂
        · obtain ⟨u, hwu, huv1, hus2⟩ := hex_u
          exact hasBalancedPair_of_w2_up_chain htree hy1_ne hy1 hy_br1 hnb1 hdown1_only hup1_nb hup1_uniq
            huv1 hwu (hw2_side_nb u (Or.inl hwu) huv1 hus2)
        · -- Subcase 2B-iii: `w₂`'s ONLY upper covers are `v₁` and `s₂`!
          push Not at hex_u
          have hw2_up_only : ∀ u : P, w₂ ⋖ u → u = v₁ ∨ u = s₂ := by
            intro u hwu; by_cases h1 : u = v₁; exact Or.inl h1; exact Or.inr (hex_u u hwu h1)
          -- Step along `treePath w₂ v₂` to the NEXT branch vertex `w₃`!
          obtain ⟨s₂', q₂, w₃, hw2s2', hq2w3, hw3B, hw3_pi, hs2'_in, _, _, hup2_dir, hs2w3_eq, hs2w3_ne,
              hw2_on_q2, _, hw3_next⟩ :=
            spine_next_branch htree hall_on hw2_pi hv2B hw2v2
          -- Note `s₂' = s₂`!
          have hs2'_eq : s₂' = s₂ := by
            cases hpw2 : (treePath htree w₂ v₂).1 with
            | nil => exact absurd rfl hw2v2
            | @cons _ t0 _ ht0 qt0 =>
              have ht0_path : (Walk.cons ht0 qt0).IsPath := hpw2 ▸ (treePath htree w₂ v₂).2
              have h1 : t0 = s₂' := by
                by_contra hne; exact not_mem_cons_of_first_ne htree ht0_path hw2s2' (Ne.symm hne) (hpw2 ▸ hs2'_in)
              have h2 : t0 = s₂ := by
                by_contra hne; exact not_mem_cons_of_first_ne htree ht0_path (Or.inl hw2s2_up) (Ne.symm hne) (hpw2 ▸ hs2_in_w2v2)
              exact h1.symm.trans h2
          rcases hs2'_eq.symm with rfl
          obtain ⟨hq2w3_up, hs2_le_w3⟩ := hup2_dir hw2s2_up
          -- `w₃ ≠ v₂` because `v₂` is an `UpLeaf` (so `v₂`'s unique branch-side goes UP, while `q₂ ⋖ w₃` goes DOWN from `w₃`!)
          have hw3v2 : w₃ ≠ v₂ := by
            intro heq; rcases heq with rfl
            exact hdown2_nb q₂ hq2w3_up w₂ hw2_on_q2 hw2B
          obtain ⟨s₃, hw3s3, hs3_ne_q2, _, hw3_side_nb⟩ := hw3_next hw3v2
          rcases hw3s3 with hw3s3_up | hs3w3_dn
          · -- Sub-subcase 2B-iii-b: `w₃ ⋖ s₃` (going UP toward `v₂`!)
            by_cases hex_z : ∃ z : P, z ⋖ w₃ ∧ z ≠ q₂
            · obtain ⟨z, hzw3, hzq2⟩ := hex_z
              have hnb_z : ∀ x : P, OnSide w₃ z x → ¬ IsBranch x :=
                hw3_side_nb z (Or.inr hzw3) hzq2 (fun h => lt_asymm hw3s3_up.lt (h ▸ hzw3.lt))
              by_cases hqw2 : s₂ = w₃
              · -- `w₂ ⋖ w₃` (`q₂ = w₂`) ⇒ `(a₂, a_z)` is a Primal Very Good Pair!
                have hq2_eq_w2 : q₂ = w₂ := hs2w3_eq hqw2
                rcases hqw2.symm with rfl; rcases hq2_eq_w2.symm with rfl
                obtain ⟨_, _, _, a_z, haz_on, haz_min, haz_U⟩ := chainComp_down_props htree hzw3 hnb_z
                have ha2_ne_az : a₂ ≠ a_z := by
                  intro heq; subst heq
                  have ha2_on : OnSide w₃ w₂ a₂ := by
                    rcases onSide_or_symm htree (Or.inr hq2w3_up) a₂ with h1 | h2
                    · exact h1
                    · exact absurd ha2_le (tree_cut_not_le htree.2 hq2w3_up (onSide_self (ne_of_gt hq2w3_up.lt)) h2)
                  have haz_in_w3 : OnSide w₂ w₃ a₂ := by
                    rcases haz_on with ⟨p, hp, hw3_not⟩
                    have hadjz : (coverGraph P).Adj w₃ z := Or.inr hzw3
                    exact onSide_of_mem_cons_first_ne htree (huv₀ := hadjz) (Walk.IsPath.cons hp hw3_not) (Or.inr hq2w3_up) hzq2.symm
                      (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.end_mem_support p))
                  exact onSide_disjoint htree.2 (Or.inr hq2w3_up) a₂ ⟨ha2_on, haz_in_w3⟩
                have h12 : ¬ a₂ ≤ a_z := fun h => haz_min a₂ (lt_of_le_of_ne h ha2_ne_az)
                have h21 : ¬ a_z ≤ a₂ := fun h => ha2_min a_z (lt_of_le_of_ne h ha2_ne_az.symm)
                refine hasBalancedPair_of_veryGoodPair h12 h21 (fun x => by simp [ha2_min x, haz_min x]) ?_ ?_
                · -- `U(a₂) \ U(a_z) ⊆ D(w₂) ∪ {w₂} ∪ {v₁} ∪ U(v₁)` (a single chain!)
                  have hmem : ∀ x : P, a₂ < x → ¬ a_z < x → x ≤ w₂ ∨ v₁ ≤ x := by
                    intro x hx1 hnxz
                    rcases ha2_U x hx1 with hle | hlt
                    · rcases eq_or_lt_of_le hle with rfl | hgt
                      · exact Or.inl (le_refl _)
                      · obtain ⟨u, hw2u, hux⟩ := exists_covBy_le_of_lt hgt
                        rcases hw2_up_only u hw2u with rfl | rfl
                        · exact Or.inr hux
                        · exact absurd ((haz_U x).mpr (Or.inr hux)) hnxz
                    · exact Or.inl (le_of_lt hlt)
                  intro x y hx1 hx2 hy1' hy2'
                  rcases hmem x hx1 hx2 with hx_le | hx_v1
                  · rcases hmem y hy1' hy2' with hy_le | hy_v1
                    · rcases eq_or_lt_of_le hx_le with rfl | h1
                      · exact Or.inr hy_le
                      · rcases eq_or_lt_of_le hy_le with rfl | h2
                        · exact Or.inl (le_of_lt h1)
                        · exact hDw2_ch x y h1 h2
                    · exact Or.inl (le_trans hx_le (le_trans (le_of_lt hy_br1.lt) hy_v1))
                  · rcases hmem y hy1' hy2' with hy_le | hy_v1
                    · exact Or.inr (le_trans hy_le (le_trans (le_of_lt hy_br1.lt) hx_v1))
                    · rcases eq_or_lt_of_le hx_v1 with rfl | h1
                      · exact Or.inl hy_v1
                      · rcases eq_or_lt_of_le hy_v1 with rfl | h2
                        · exact Or.inr (le_of_lt h1)
                        · exact hU1_ch x y h1 h2
                · -- `U(a_z) \ U(a₂) ⊆ OnSide w₃ z` (a single chain!)
                  have hmem : ∀ x : P, a_z < x → ¬ a₂ < x → OnSide w₃ z x := by
                    intro x hx1 hnx2
                    rcases (haz_U x).mp hx1 with ⟨hx_on, _⟩ | hw3x
                    · exact hx_on
                    · exact absurd (lt_of_le_of_lt ha2_le (lt_of_lt_of_le hq2w3_up.lt hw3x)) hnx2
                  intro x y hx1 hx2 hy1' hy2'
                  exact onSide_chain_of_no_branch htree (Or.inr hzw3) hnb_z (hmem x hx1 hx2) (hmem y hy1' hy2')
              · -- `s₂ ≠ w₃` (`q₂ ≠ w₂`) ⇒ `(z, q₂)` is a Dual Very Good Pair!
                obtain ⟨hs2_on, hq2_on, hnb_I2⟩ := hs2w3_ne hqw2
                obtain ⟨hI2_ch, hI2_bd, _, _, hUq2, hDq2⟩ := spine_segment_up_props htree hw2s2_up hq2w3_up hs2_on hq2_on hnb_I2
                obtain ⟨_, hDz, hUz, _⟩ := chainComp_down_props htree hzw3 hnb_z
                have h12 : ¬ z ≤ q₂ := fun h => not_lt_of_ge ((hUz q₂).mp (lt_of_le_of_ne h hzq2)) hq2w3_up.lt
                have h21 : ¬ q₂ ≤ z := fun h => not_lt_of_ge ((hUq2 z).mp (lt_of_le_of_ne h hzq2.symm)) hzw3.lt
                refine hasBalancedPair_of_veryGoodPair_dual h12 h21 (fun x => (hUz x).trans (hUq2 x).symm) ?_ ?_
                · intro x y hx _ hy _
                  exact onSide_chain_of_no_branch htree (Or.inr hzw3) hnb_z ((hDz x).mp hx).1 ((hDz y).mp hy).1
                · intro x y hx _ hy _
                  rcases (hDq2 x).mp hx with ⟨hx1, hx2, _⟩ | hxw
                  · rcases (hDq2 y).mp hy with ⟨hy1', hy2', _⟩ | hyw
                    · exact hI2_ch x y hx1 hx2 hy1' hy2'
                    · exact Or.inr (le_trans hyw (le_trans (le_of_lt hw2s2_up.lt) (hI2_bd x hx1 hx2).1))
                  · rcases (hDq2 y).mp hy with ⟨hy1', hy2', _⟩ | hyw
                    · exact Or.inl (le_trans hxw (le_trans (le_of_lt hw2s2_up.lt) (hI2_bd y hy1' hy2').1))
                    · rcases eq_or_lt_of_le hxw with rfl | h1
                      · exact Or.inr hyw
                      · rcases eq_or_lt_of_le hyw with rfl | h2
                        · exact Or.inl (le_of_lt h1)
                        · exact hDw2_ch x y h1 h2
            · -- `w₃` has UNIQUE lower cover `q₂` ⇒ `w₃` has an upward branch-free cover `w₃ ⋖ u` ⇒ `(t_u, t₂)` is Dual Very Good!
              push Not at hex_z
              have hup3_two : ∃ u₁' u₂' : P, u₁' ≠ u₂' ∧ w₃ ⋖ u₁' ∧ w₃ ⋖ u₂' := by
                rcases hw3B with ⟨z₁, z₂, hne, h1, h2⟩ | h
                · exact absurd ((hex_z z₁ h1).trans (hex_z z₂ h2).symm) hne
                · exact h
              obtain ⟨u₁', u₂', hne12, hu1', hu2'⟩ := hup3_two
              have hex_u : ∃ u : P, w₃ ⋖ u ∧ u ≠ s₃ := by
                by_cases h1 : u₁' = s₃
                · exact ⟨u₂', hu2', fun h2 => hne12 (h1.trans h2.symm)⟩
                · exact ⟨u₁', hu1', h1⟩
              obtain ⟨u, hw3u, hus3⟩ := hex_u
              have hnb_u : ∀ x : P, OnSide w₃ u x → ¬ IsBranch x :=
                hw3_side_nb u (Or.inl hw3u) (fun h => lt_asymm hq2w3_up.lt (h ▸ hw3u.lt)) hus3
              obtain ⟨hge_u, _, _, t_u, htu_on, htu_max, htu_D⟩ := chainComp_up_props htree hw3u hnb_u
              have htu_ne_t2 : t_u ≠ t₂ := fun heq =>
                onSide_branchFree_disjoint htree hw3B hv2B hw3v2 (Or.inl hw3u) (Or.inl hu_ch2) hnb_u hnb_u2 htu_on (heq ▸ ht2_on)
              -- Show `D(t_u)` is a chain!
              have hDw3_ch : ∀ x y : P, x ≤ w₃ → y ≤ w₃ → x ≤ y ∨ y ≤ x := by
                by_cases hqw2 : s₂ = w₃
                · have hq2_eq : q₂ = w₂ := hs2w3_eq hqw2
                  intro x y hx hy
                  rcases eq_or_lt_of_le hx with rfl | h1
                  · exact Or.inr hy
                  · rcases eq_or_lt_of_le hy with rfl | h2
                    · exact Or.inl (le_of_lt h1)
                    · obtain ⟨z1, hxz1, hz1w3⟩ := exists_le_covBy_of_lt h1
                      obtain ⟨z2, hyz2, hz2w3⟩ := exists_le_covBy_of_lt h2
                      have hx_w2 : x ≤ w₂ := by rw [hex_z z1 hz1w3, hq2_eq] at hxz1; exact hxz1
                      have hy_w2 : y ≤ w₂ := by rw [hex_z z2 hz2w3, hq2_eq] at hyz2; exact hyz2
                      rcases eq_or_lt_of_le hx_w2 with rfl | h1'
                      · exact Or.inr hy_w2
                      · rcases eq_or_lt_of_le hy_w2 with rfl | h2'
                        · exact Or.inl (le_of_lt h1')
                        · exact hDw2_ch x y h1' h2'
                · obtain ⟨hs2_on, hq2_on, hnb_I2⟩ := hs2w3_ne hqw2
                  obtain ⟨hI2_ch, hI2_bd, _, _, _, hDq2⟩ := spine_segment_up_props htree hw2s2_up hq2w3_up hs2_on hq2_on hnb_I2
                  intro x y hx hy
                  rcases eq_or_lt_of_le hx with rfl | h1
                  · exact Or.inr hy
                  · rcases eq_or_lt_of_le hy with rfl | h2
                    · exact Or.inl (le_of_lt h1)
                    · obtain ⟨z1, hxz1, hz1w3⟩ := exists_le_covBy_of_lt h1
                      obtain ⟨z2, hyz2, hz2w3⟩ := exists_le_covBy_of_lt h2
                      rw [hex_z z1 hz1w3] at hxz1; rw [hex_z z2 hz2w3] at hyz2
                      have hxq : (OnSide w₂ s₂ x ∧ OnSide w₃ q₂ x) ∨ x ≤ w₂ := by
                        rcases eq_or_lt_of_le hxz1 with rfl | hlt
                        · exact Or.inl ⟨hq2_on, onSide_self (ne_of_gt hq2w3_up.lt)⟩
                        · rcases (hDq2 x).mp hlt with ⟨h1, h2, _⟩ | hw; exact Or.inl ⟨h1, h2⟩; exact Or.inr hw
                      have hyq : (OnSide w₂ s₂ y ∧ OnSide w₃ q₂ y) ∨ y ≤ w₂ := by
                        rcases eq_or_lt_of_le hyz2 with rfl | hlt
                        · exact Or.inl ⟨hq2_on, onSide_self (ne_of_gt hq2w3_up.lt)⟩
                        · rcases (hDq2 y).mp hlt with ⟨h1, h2, _⟩ | hw; exact Or.inl ⟨h1, h2⟩; exact Or.inr hw
                      rcases hxq with ⟨hx1, hx2⟩ | hxw
                      · rcases hyq with ⟨hy1', hy2'⟩ | hyw
                        · exact hI2_ch x y hx1 hx2 hy1' hy2'
                        · exact Or.inr (le_trans hyw (le_trans (le_of_lt hw2s2_up.lt) (hI2_bd x hx1 hx2).1))
                      · rcases hyq with ⟨hy1', hy2'⟩ | hyw
                        · exact Or.inl (le_trans hxw (le_trans (le_of_lt hw2s2_up.lt) (hI2_bd y hy1' hy2').1))
                        · rcases eq_or_lt_of_le hxw with rfl | h1'
                          · exact Or.inr hyw
                          · rcases eq_or_lt_of_le hyw with rfl | h2'
                            · exact Or.inl (le_of_lt h1')
                            · exact hDw2_ch x y h1' h2'
              have htu_D_ch : ∀ x y : P, x < t_u → y < t_u → x ≤ y ∨ y ≤ x := by
                intro x y hx hy
                rcases (htu_D x).mp hx with ⟨hx_on, _⟩ | hxw
                · rcases (htu_D y).mp hy with ⟨hy_on, _⟩ | hyw
                  · exact onSide_chain_of_no_branch htree (Or.inl hw3u) hnb_u hx_on hy_on
                  · exact Or.inr (le_trans hyw (le_trans (le_of_lt hw3u.lt) (hge_u x hx_on)))
                · rcases (htu_D y).mp hy with ⟨hy_on, _⟩ | hyw
                  · exact Or.inl (le_trans hxw (le_trans (le_of_lt hw3u.lt) (hge_u y hy_on)))
                  · exact hDw3_ch x y hxw hyw
              exact hasBalancedPair_of_two_max_chain_down htu_ne_t2 htu_max ht2_max htu_D_ch ht2_D_ch
          · -- Sub-subcase 2B-iii-a: `s₃ ⋖ w₃` (going DOWN toward `v₂`!) ⇒ `U(w₃)` is a chain ⇒ `(a₁, a₂)` is Primal Very Good!
            have hw3_up_nb : ∀ u : P, w₃ ⋖ u → ∀ z : P, OnSide w₃ u z → ¬ IsBranch z := fun u hw3u =>
              hw3_side_nb u (Or.inl hw3u) (fun h => lt_asymm hq2w3_up.lt (h ▸ hw3u.lt)) (fun h => lt_asymm hs3w3_dn.lt (h ▸ hw3u.lt))
            have hw3_up_uniq : ∀ u₁' u₂' : P, w₃ ⋖ u₁' → w₃ ⋖ u₂' → u₁' = u₂' := fun u₁' u₂' h1 h2 =>
              (hnd w₃).2 u₁' u₂' h1 h2 (hw3_up_nb u₁' h1) (hw3_up_nb u₂' h2)
            obtain ⟨hUw3_ch, _⟩ := upSet_chain_of_unique_up_no_branch htree w₃ hw3_up_uniq hw3_up_nb
            have ha1_ne_a2 : a₁ ≠ a₂ := by
              intro heq; subst heq
              have ha2_on : OnSide v₁ w₂ a₁ := by
                rcases onSide_or_symm htree (Or.inr hy_br1) a₁ with h1 | h2
                · exact h1
                · exact absurd ha2_le (tree_cut_not_le htree.2 hy_br1 (onSide_self (ne_of_gt hy_br1.lt)) h2)
              have ha1_in_v1 : OnSide w₂ v₁ a₁ := by
                rcases ha1_on with ⟨p, hp, hv1_not⟩
                have hadj1 : (coverGraph P).Adj v₁ y₁ := Or.inr hy1
                exact onSide_of_mem_cons_first_ne htree (huv₀ := hadj1) (Walk.IsPath.cons hp hv1_not) (Or.inr hy_br1) hy1_ne.symm
                  (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.end_mem_support p))
              exact onSide_disjoint htree.2 (Or.inr hy_br1) a₁ ⟨ha2_on, ha1_in_v1⟩
            have h12 : ¬ a₁ ≤ a₂ := fun h => ha2_min a₁ (lt_of_le_of_ne h ha1_ne_a2)
            have h21 : ¬ a₂ ≤ a₁ := fun h => ha1_min a₂ (lt_of_le_of_ne h ha1_ne_a2.symm)
            refine hasBalancedPair_of_veryGoodPair h12 h21 (fun z => by simp [ha1_min z, ha2_min z])
              (fun x y hx _ hy _ => ha1_U_ch x y hx hy) ?_
            -- `U(a₂) \ U(a₁)` is a chain (`⊆ D(w₂) ∪ {w₂} ∪ {x | s₂ ≤ x}`)!
            have hUs2_ch : ∀ x y : P, s₂ ≤ x → s₂ ≤ y → x ≤ y ∨ y ≤ x := by
              by_cases hqw2 : s₂ = w₃
              · rcases hqw2.symm with rfl
                intro x y hx hy
                rcases eq_or_lt_of_le hx with rfl | h1
                · exact Or.inl hy
                · rcases eq_or_lt_of_le hy with rfl | h2
                  · exact Or.inr (le_of_lt h1)
                  · exact hUw3_ch x y h1 h2
              · obtain ⟨hs2_on, hq2_on, hnb_I2⟩ := hs2w3_ne hqw2
                obtain ⟨hI2_ch, hI2_bd, _, hUs2, _, _⟩ := spine_segment_up_props htree hw2s2_up hq2w3_up hs2_on hq2_on hnb_I2
                intro x y hx hy
                have hxs : (OnSide w₂ s₂ x ∧ OnSide w₃ q₂ x) ∨ w₃ ≤ x := by
                  rcases eq_or_lt_of_le hx with rfl | hlt
                  · exact Or.inl ⟨onSide_self (ne_of_lt hw2s2_up.lt), hs2_on⟩
                  · rcases (hUs2 x).mp hlt with ⟨h1, h2, _⟩ | hw; exact Or.inl ⟨h1, h2⟩; exact Or.inr hw
                have hys : (OnSide w₂ s₂ y ∧ OnSide w₃ q₂ y) ∨ w₃ ≤ y := by
                  rcases eq_or_lt_of_le hy with rfl | hlt
                  · exact Or.inl ⟨onSide_self (ne_of_lt hw2s2_up.lt), hs2_on⟩
                  · rcases (hUs2 y).mp hlt with ⟨h1, h2, _⟩ | hw; exact Or.inl ⟨h1, h2⟩; exact Or.inr hw
                rcases hxs with ⟨hx1, hx2⟩ | hxw
                · rcases hys with ⟨hy1', hy2'⟩ | hyw
                  · exact hI2_ch x y hx1 hx2 hy1' hy2'
                  · exact Or.inl (le_trans (hI2_bd x hx1 hx2).2 (le_trans (le_of_lt hq2w3_up.lt) hyw))
                · rcases hys with ⟨hy1', hy2'⟩ | hyw
                  · exact Or.inr (le_trans (hI2_bd y hy1' hy2').2 (le_trans (le_of_lt hq2w3_up.lt) hxw))
                  · rcases eq_or_lt_of_le hxw with rfl | h1
                    · exact Or.inl hyw
                    · rcases eq_or_lt_of_le hyw with rfl | h2
                      · exact Or.inr (le_of_lt h1)
                      · exact hUw3_ch x y h1 h2
            have hmem : ∀ x : P, a₂ < x → ¬ a₁ < x → x ≤ w₂ ∨ s₂ ≤ x := by
              intro x hx1 hnx1
              rcases ha2_U x hx1 with hle | hlt
              · rcases eq_or_lt_of_le hle with rfl | hgt
                · exact Or.inl (le_refl _)
                · obtain ⟨u, hw2u, hux⟩ := exists_covBy_le_of_lt hgt
                  rcases hw2_up_only u hw2u with rfl | rfl
                  · exact absurd ((ha1_U x).mpr (Or.inr hux)) hnx1
                  · exact Or.inr hux
              · exact Or.inl (le_of_lt hlt)
            intro x y hx1 hx2 hy1' hy2'
            rcases hmem x hx1 hx2 with hx_le | hx_s2
            · rcases hmem y hy1' hy2' with hy_le | hy_s2
              · rcases eq_or_lt_of_le hx_le with rfl | h1
                · exact Or.inr hy_le
                · rcases eq_or_lt_of_le hy_le with rfl | h2
                  · exact Or.inl (le_of_lt h1)
                  · exact hDw2_ch x y h1 h2
              · exact Or.inl (le_trans hx_le (le_trans (le_of_lt hw2s2_up.lt) hy_s2))
            · rcases hmem y hy1' hy2' with hy_le | hy_s2
              · exact Or.inr (le_trans hy_le (le_trans (le_of_lt hw2s2_up.lt) hx_s2))
              · exact hUs2_ch x y hx_s2 hy_s2
      · -- Subcase 2B-i: `y_br₁ ≠ w₂` ⇒ `(y₁, y_br₁)` is a Dual Very Good Pair!
        obtain ⟨hy_on, hu_on, hnb_I⟩ := hy2w2_ne hyw
        exact hasBalancedPair_of_sib_down_spine htree hy1_ne hy1 hy_br1 hw2u1 hnb1 hy_on hu_on hnb_I hDw2_ch
    · -- SUBCASE 2A: `s₂ ⋖ w₂` (going DOWN toward `v₂`!)
      by_cases hex_u : ∃ u : P, w₂ ⋖ u ∧ u ≠ u₁
      · -- Subcase 2A-i: `w₂` has an upward chain neighbor `w₂ ⋖ u` (`u ≠ u₁`)!
        obtain ⟨u, hwu, huu1⟩ := hex_u
        have hnb_u : ∀ z : P, OnSide w₂ u z → ¬ IsBranch z :=
          hw2_side_nb u (Or.inl hwu) huu1 (fun h => lt_asymm hs2w2_dn.lt (h ▸ hwu.lt))
        by_cases hyw : y_br₁ = w₂
        · have hu1_eq_v1 : u₁ = v₁ := hy2w2_eq hyw
          rcases hyw.symm with rfl; rcases hu1_eq_v1.symm with rfl
          exact hasBalancedPair_of_w2_up_chain htree hy1_ne hy1 hy_br1 hnb1 hdown1_only hup1_nb hup1_uniq
            huu1 hwu hnb_u
        · -- `u₁ ≠ v₁` (`y_br₁ ≠ w₂`) ⇒ `(u₁, u)` is a Primal Very Good Pair!
          obtain ⟨hy_on, hu_on, hnb_I⟩ := hy2w2_ne hyw
          obtain ⟨hI_ch, hI_bd, _, _, hDu1, hUu1⟩ := spine_segment_down_props htree hy_br1 hw2u1 hy_on hu_on hnb_I
          obtain ⟨_, hUu, hDu, _⟩ := chainComp_up_props htree hwu hnb_u
          have h12 : ¬ u₁ ≤ u := fun h => not_lt_of_ge ((hDu u₁).mp (lt_of_le_of_ne h huu1.symm)) hw2u1.lt
          have h21 : ¬ u ≤ u₁ := fun h => not_lt_of_ge ((hDu1 u).mp (lt_of_le_of_ne h huu1)) hwu.lt
          refine hasBalancedPair_of_veryGoodPair h12 h21 (fun z => (hDu1 z).trans (hDu z).symm) ?_ ?_
          · intro x y hx _ hy _
            rcases (hUu1 x).mp hx with ⟨hx1, hx2, _⟩ | hxv
            · rcases (hUu1 y).mp hy with ⟨hy1', hy2', _⟩ | hyv
              · exact hI_ch x y hx1 hx2 hy1' hy2'
              · exact Or.inl (le_trans (hI_bd x hx1 hx2).2 (le_trans (le_of_lt hy_br1.lt) hyv))
            · rcases (hUu1 y).mp hy with ⟨hy1', hy2', _⟩ | hyv
              · exact Or.inr (le_trans (hI_bd y hy1' hy2').2 (le_trans (le_of_lt hy_br1.lt) hxv))
              · rcases eq_or_lt_of_le hxv with rfl | h1
                · exact Or.inl hyv
                · rcases eq_or_lt_of_le hyv with rfl | h2
                  · exact Or.inr (le_of_lt h1)
                  · exact hU1_ch x y h1 h2
          · intro x y hx _ hy _
            exact onSide_chain_of_no_branch htree (Or.inl hwu) hnb_u ((hUu x).mp hx).1 ((hUu y).mp hy).1
      · -- Subcase 2A-ii: `w₂` has UNIQUE upper cover `u₁` ⇒ `w₂` has a downward chain neighbor `z ⋖ w₂` (`z ≠ s₂`) ⇒ `(a₁, a_z)` is Primal Very Good!
        push Not at hex_u
        have hdn_two : ∃ z₁ z₂ : P, z₁ ≠ z₂ ∧ z₁ ⋖ w₂ ∧ z₂ ⋖ w₂ := by
          rcases hw2B with h | ⟨u₁', u₂', hne, h1, h2⟩
          · exact h
          · exact absurd ((hex_u u₁' h1).trans (hex_u u₂' h2).symm) hne
        obtain ⟨z₁, z₂, hne12, hz1, hz2⟩ := hdn_two
        have hex_z : ∃ z : P, z ⋖ w₂ ∧ z ≠ s₂ := by
          by_cases h1 : z₁ = s₂
          · exact ⟨z₂, hz2, fun h2 => hne12 (h1.trans h2.symm)⟩
          · exact ⟨z₁, hz1, h1⟩
        obtain ⟨z, hzw2, hzs2⟩ := hex_z
        have hnb_z : ∀ x : P, OnSide w₂ z x → ¬ IsBranch x :=
          hw2_side_nb z (Or.inr hzw2) (fun h => lt_asymm hw2u1.lt (h ▸ hzw2.lt)) hzs2
        obtain ⟨hle_z, _, _, a_z, haz_on, haz_min, haz_U⟩ := chainComp_down_props htree hzw2 hnb_z
        have ha1_ne_az : a₁ ≠ a_z := fun heq =>
          onSide_branchFree_disjoint htree hv1B hw2B (ne_of_gt (lt_of_le_of_lt hw2_le_ybr1 hy_br1.lt))
            (Or.inr hy1) (Or.inr hzw2) hnb1 hnb_z ha1_on (heq ▸ haz_on)
        have hUw2_ch : ∀ x y : P, w₂ ≤ x → w₂ ≤ y → x ≤ y ∨ y ≤ x := by
          by_cases hyw : y_br₁ = w₂
          · have hu1_eq_v1 : u₁ = v₁ := hy2w2_eq hyw
            intro x y hx hy
            rcases eq_or_lt_of_le hx with rfl | h1
            · exact Or.inl hy
            · rcases eq_or_lt_of_le hy with rfl | h2
              · exact Or.inr (le_of_lt h1)
              · obtain ⟨u', hw2u', hu'x⟩ := exists_covBy_le_of_lt h1
                obtain ⟨u'', hw2u'', hu''y⟩ := exists_covBy_le_of_lt h2
                rw [hex_u u' hw2u', hu1_eq_v1] at hu'x
                rw [hex_u u'' hw2u'', hu1_eq_v1] at hu''y
                rcases eq_or_lt_of_le hu'x with rfl | h1'
                · exact Or.inl hu''y
                · rcases eq_or_lt_of_le hu''y with rfl | h2'
                  · exact Or.inr (le_of_lt h1')
                  · exact hU1_ch x y h1' h2'
          · obtain ⟨hy_on, hu_on, hnb_I⟩ := hy2w2_ne hyw
            obtain ⟨hI_ch, hI_bd, _, _, _, hUu1⟩ := spine_segment_down_props htree hy_br1 hw2u1 hy_on hu_on hnb_I
            intro x y hx hy
            rcases eq_or_lt_of_le hx with rfl | h1
            · exact Or.inl hy
            · rcases eq_or_lt_of_le hy with rfl | h2
              · exact Or.inr (le_of_lt h1)
              · obtain ⟨u', hw2u', hu'x⟩ := exists_covBy_le_of_lt h1
                obtain ⟨u'', hw2u'', hu''y⟩ := exists_covBy_le_of_lt h2
                rw [hex_u u' hw2u'] at hu'x; rw [hex_u u'' hw2u''] at hu''y
                have hxu : (OnSide v₁ y_br₁ x ∧ OnSide w₂ u₁ x) ∨ v₁ ≤ x := by
                  rcases eq_or_lt_of_le hu'x with rfl | hlt
                  · exact Or.inl ⟨hu_on, onSide_self (ne_of_lt hw2u1.lt)⟩
                  · rcases (hUu1 x).mp hlt with ⟨h1, h2, _⟩ | hv; exact Or.inl ⟨h1, h2⟩; exact Or.inr hv
                have hyu : (OnSide v₁ y_br₁ y ∧ OnSide w₂ u₁ y) ∨ v₁ ≤ y := by
                  rcases eq_or_lt_of_le hu''y with rfl | hlt
                  · exact Or.inl ⟨hu_on, onSide_self (ne_of_lt hw2u1.lt)⟩
                  · rcases (hUu1 y).mp hlt with ⟨h1, h2, _⟩ | hv; exact Or.inl ⟨h1, h2⟩; exact Or.inr hv
                rcases hxu with ⟨hx1, hx2⟩ | hxv
                · rcases hyu with ⟨hy1', hy2'⟩ | hyv
                  · exact hI_ch x y hx1 hx2 hy1' hy2'
                  · exact Or.inl (le_trans (hI_bd x hx1 hx2).2 (le_trans (le_of_lt hy_br1.lt) hyv))
                · rcases hyu with ⟨hy1', hy2'⟩ | hyv
                  · exact Or.inr (le_trans (hI_bd y hy1' hy2').2 (le_trans (le_of_lt hy_br1.lt) hxv))
                  · rcases eq_or_lt_of_le hxv with rfl | h1'
                    · exact Or.inl hyv
                    · rcases eq_or_lt_of_le hyv with rfl | h2'
                      · exact Or.inr (le_of_lt h1')
                      · exact hU1_ch x y h1' h2'
        have haz_U_ch : ∀ x y : P, a_z < x → a_z < y → x ≤ y ∨ y ≤ x := by
          intro x y hx hy
          rcases (haz_U x).mp hx with ⟨hx_on, _⟩ | hwx
          · rcases (haz_U y).mp hy with ⟨hy_on, _⟩ | hwy
            · exact onSide_chain_of_no_branch htree (Or.inr hzw2) hnb_z hx_on hy_on
            · exact Or.inl (le_trans (hle_z x hx_on) (le_trans (le_of_lt hzw2.lt) hwy))
          · rcases (haz_U y).mp hy with ⟨hy_on, _⟩ | hwy
            · exact Or.inr (le_trans (hle_z y hy_on) (le_trans (le_of_lt hzw2.lt) hwx))
            · exact hUw2_ch x y hwx hwy
        exact hasBalancedPair_of_two_min_chain_up ha1_ne_az ha1_min haz_min ha1_U_ch haz_U_ch

/-- **Zaguia's 2019 Tree Cover Graph Theorem**:
Every finite non-total poset whose cover graph is a tree satisfies `HasBalancedPair P`! -/
theorem hasBalancedPair_of_coverGraph_tree (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (htree : (coverGraph P).IsTree) : HasBalancedPair P := by
  classical
  -- Step 1: If ANY vertex has two same-direction branch-free neighbors, done immediately!
  by_cases hnd : NoDoubleBranchFree P
  · -- Step 2: `B = {v | IsBranch v}` is nonempty (otherwise `P` is a chain!)
    let _ : Fintype P := Fintype.ofFinite P
    let B : Finset P := Finset.univ.filter fun v : P => IsBranch v
    have hB_ne : B.Nonempty := by
      by_contra hB_emp
      rw [Finset.not_nonempty_iff_eq_empty] at hB_emp
      have hnb : ∀ v : P, ¬ IsBranch v := fun v hv => by
        have : v ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hB_emp] at this; exact Finset.notMem_empty v this
      apply hnt
      refine total_of_no_branch_tree htree
        (fun v x y hx hy => by by_contra hne; exact hnb v (Or.inl ⟨x, y, hne, hx, hy⟩))
        (fun v x y hx hy => by by_contra hne; exact hnb v (Or.inr ⟨x, y, hne, hx, hy⟩))
    -- Step 3: Find a diameter pair `v₁, v₂ ∈ B` of branch-leaves!
    obtain ⟨r₀, hr₀⟩ := hB_ne
    obtain ⟨v₁, hv₁B, hv₁_max⟩ := Finset.exists_max_image B (treeDist htree r₀) ⟨r₀, hr₀⟩
    have hv₁_br : IsBranch v₁ := (Finset.mem_filter.mp hv₁B).2
    have hv₁_leaf : IsBranchLeaf v₁ :=
      isBranchLeaf_of_max_dist htree r₀ B v₁ hv₁_br hv₁_max
        (fun z hzB _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzB⟩)
    obtain ⟨v₂, hv₂B, hv₂_max⟩ := Finset.exists_max_image B (treeDist htree v₁) ⟨v₁, hv₁B⟩
    have hv₂_br : IsBranch v₂ := (Finset.mem_filter.mp hv₂B).2
    have hv₂_leaf : IsBranchLeaf v₂ :=
      isBranchLeaf_of_max_dist htree v₁ B v₂ hv₂_br hv₂_max
        (fun z hzB _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzB⟩)
    have hv12 : v₁ ≠ v₂ := by
      -- Since `v₁` is a `DownLeaf` or `UpLeaf`, there exists ANOTHER branch vertex `z ≠ v₁`!
      have hex_other : ∃ z : P, z ∈ B ∧ z ≠ v₁ := by
        rcases branchLeaf_cases hnd hv₁_leaf with
            ⟨_, y_br, _, _, _, _, ⟨z, hz_on, hzB⟩, _⟩ |
            ⟨_, u_br, _, _, _, _, ⟨z, hz_on, hzB⟩, _⟩
        · exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzB⟩, fun h => not_onSide_base v₁ y_br (h ▸ hz_on)⟩
        · exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzB⟩, fun h => not_onSide_base v₁ u_br (h ▸ hz_on)⟩
      obtain ⟨z, hzB, hzv1⟩ := hex_other
      intro heq; subst heq
      have hle := hv₂_max z hzB
      have h0 : treeDist htree v₁ v₁ = 0 := (treeDist_eq_zero_iff htree v₁ v₁).mpr rfl
      have hpos : treeDist htree v₁ z ≠ 0 := fun h => hzv1 ((treeDist_eq_zero_iff htree v₁ z).mp h).symm
      omega
    -- Step 4: Check if there is a branch vertex `b ∉ (treePath v₁ v₂).support`!
    by_cases hoff : ∃ b : P, b ∈ B ∧ b ∉ (treePath htree v₁ v₂).1.support
    · let B_off : Finset P := B.filter fun b : P => b ∉ (treePath htree v₁ v₂).1.support
      obtain ⟨b₀, hb₀B, hb₀_off⟩ := hoff
      obtain ⟨v₃, hv₃_in, hv₃_max⟩ := Finset.exists_max_image B_off (treeDist htree v₁)
        ⟨b₀, Finset.mem_filter.mpr ⟨hb₀B, hb₀_off⟩⟩
      have hv₃_br : IsBranch v₃ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₃_in).1).2
      have hv₃_off : v₃ ∉ (treePath htree v₁ v₂).1.support := (Finset.mem_filter.mp hv₃_in).2
      have hv₃_leaf : IsBranchLeaf v₃ := by
        refine isBranchLeaf_of_max_dist htree v₁ B_off v₃ hv₃_br hv₃_max ?_
        intro z hzB hzv3 hv3_on_v1z
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzB⟩, ?_⟩
        intro hz_on_v1v2
        -- If `z ∈ (treePath v₁ v₂).support`, then `treePath v₁ z` is a prefix of `treePath v₁ v₂`, so `v₃ ∈ (treePath v₁ v₂).support`!
        have heq : treePath htree v₁ z = ⟨(treePath htree v₁ v₂).1.takeUntil z hz_on_v1v2,
            (treePath htree v₁ v₂).2.takeUntil hz_on_v1v2⟩ := (treePath_eq htree _).symm
        rw [heq] at hv3_on_v1z
        exact hv₃_off (Walk.support_takeUntil_subset_support _ hz_on_v1v2 hv3_on_v1z)
      have hv13 : v₁ ≠ v₃ := fun h => hv₃_off (h ▸ Walk.start_mem_support _)
      have hv23 : v₂ ≠ v₃ := fun h => hv₃_off (h ▸ Walk.end_mem_support _)
      -- Pigeonhole among 3 distinct branch-leaves `v₁, v₂, v₃`!
      rcases branchLeaf_cases hnd hv₁_leaf with hd1 | hu1 <;>
      rcases branchLeaf_cases hnd hv₂_leaf with hd2 | hu2 <;>
      rcases branchLeaf_cases hnd hv₃_leaf with hd3 | hu3
      · exact hasBalancedPair_of_two_downLeaf htree hv12 hd1 hd2
      · exact hasBalancedPair_of_two_downLeaf htree hv12 hd1 hd2
      · exact hasBalancedPair_of_two_downLeaf htree hv13 hd1 hd3
      · exact hasBalancedPair_of_two_upLeaf htree hv23 hu2 hu3
      · exact hasBalancedPair_of_two_downLeaf htree hv23 hd2 hd3
      · exact hasBalancedPair_of_two_upLeaf htree hv13 hu1 hu3
      · exact hasBalancedPair_of_two_upLeaf htree hv12 hu1 hu2
      · exact hasBalancedPair_of_two_upLeaf htree hv12 hu1 hu2
    · -- Step 5: ALL branch vertices lie on `treePath v₁ v₂`!
      push Not at hoff
      have hall_on : ∀ z : P, IsBranch z → z ∈ (treePath htree v₁ v₂).1.support := fun z hzB =>
        hoff z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzB⟩)
      rcases branchLeaf_cases hnd hv₁_leaf with hd1 | hu1 <;>
      rcases branchLeaf_cases hnd hv₂_leaf with hd2 | hu2
      · exact hasBalancedPair_of_two_downLeaf htree hv12 hd1 hd2
      · exact hasBalancedPair_of_spine htree hnd hv12 hd1 hu2 hall_on
      · -- Swap `v₁ ↔ v₂` (`DownLeaf v₂`, `UpLeaf v₁`)!
        have hall_rev : ∀ z : P, IsBranch z → z ∈ (treePath htree v₂ v₁).1.support := by
          intro z hzB
          have hrev : (treePath htree v₂ v₁).1 = (treePath htree v₁ v₂).1.reverse :=
            congrArg Subtype.val (treePath_eq htree ⟨_, (treePath htree v₁ v₂).2.reverse⟩).symm
          rw [hrev, Walk.support_reverse, List.mem_reverse]
          exact hall_on z hzB
        exact hasBalancedPair_of_spine htree hnd hv12.symm hd2 hu1 hall_rev
      · exact hasBalancedPair_of_two_upLeaf htree hv12 hu1 hu2
  · unfold NoDoubleBranchFree at hnd
    push Not at hnd
    obtain ⟨v, hv⟩ := hnd
    by_cases h1 : ∀ y₁ y₂ : P, y₁ ⋖ v → y₂ ⋖ v →
        (∀ z : P, OnSide v y₁ z → ¬ IsBranch z) →
        (∀ z : P, OnSide v y₂ z → ¬ IsBranch z) → y₁ = y₂
    · have h2 := hv h1
      obtain ⟨u₁, u₂, hu1, hu2, hnb1, hnb2, hne⟩ := h2
      exact hasBalancedPair_of_two_up_chain_branches htree hne hu1 hu2 hnb1 hnb2
    · push Not at h1
      obtain ⟨y₁, y₂, hy1, hy2, hnb1, hnb2, hne⟩ := h1
      exact hasBalancedPair_of_two_down_chain_branches htree hne hy1 hy2 hnb1 hnb2

/-- **Zaguia's 2019 Forest Cover Graph Theorem**:
Every finite non-total poset whose cover graph is acyclic (a forest) has a balanced pair! -/
theorem hasBalancedPair_of_coverGraph_forest (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hacyc : (coverGraph P).IsAcyclic) : HasBalancedPair P :=
  hasBalancedPair_of_forest_of_trees hnt hacyc
    (fun _ _ _ hQ_nt hQ_tree => hasBalancedPair_of_coverGraph_tree hQ_nt hQ_tree)

/-- **Upstream-Format Zaguia (2019) Forest Cover Graph Theorem**:
Direct proof of the upstream `Conjecture_1_3_to_2_3` statement whenever `(coverGraph P).IsAcyclic`. -/
theorem upstream_of_coverGraph_forest
    (Q : Type) [Finite Q] [PartialOrder Q]
    (not_total : ¬ Std.Total (α := Q) (· ≤ ·))
    (hacyc : (coverGraph Q).IsAcyclic)
    (total_ext : Set <| OrderHom Q ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card Q)) :
    ∃ x y : Q,
      (({σ ∈ total_ext | σ x < σ y}.ncard : ℚ) / (total_ext.ncard : ℚ)) ∈
        Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) :=
  (hasBalancedPair_iff_upstream Q total_ext total_ext_def).mp
    (hasBalancedPair_of_coverGraph_forest not_total hacyc)

end Conj1323
