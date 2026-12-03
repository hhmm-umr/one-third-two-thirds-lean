import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.GoodPairs

/-!
# Cover Graph (Hasse Diagram) Infrastructure for Acyclic Posets

For a finite partial order `P`, its undirected cover graph `coverGraph P : SimpleGraph P` has
edge `{x, y}` iff `x ⋖ y ∨ y ⋖ x`.

We prove (all with ZERO `sorry`):
1. `exists_upWalk_of_le`: in any finite partial order `P`, `u ≤ v` implies there exists an
   upward cover walk `IsUpWalk p` from `u` to `v`, which is automatically a simple path (`p.IsPath`).
2. `le_iff_isUpWalk`: when `(coverGraph P).IsAcyclic`, for ANY simple path `p` from `u` to `v`,
   `u ≤ v ↔ IsUpWalk p`.
3. `tree_cut_not_le` & `tree_cut_lt_iff`: for any cover edge `a ⋖ b` in an acyclic cover graph,
   if `x ∈ OnSide b a` and `y ∈ OnSide a b`: `¬ y ≤ x` and `x < y ↔ x ≤ a ∧ b ≤ y`!
4. `total_of_no_branch_tree`: if `(coverGraph P).IsTree` and every vertex has at most 1 upper
   cover and at most 1 lower cover, then `P` is a chain (`Std.Total (· ≤ ·)`).
5. `hasBalancedPair_of_forest_of_trees`: reduces the 1/3–2/3 conjecture for all acyclic (forest)
   cover graphs to connected tree cover graphs!
-/

namespace Conj1323

open Set Finset SimpleGraph

universe u
variable {P : Type u} [PartialOrder P]

/-- The undirected cover graph (Hasse diagram) of a partial order `P`. -/
def coverGraph (P : Type*) [PartialOrder P] : SimpleGraph P where
  Adj x y := x ⋖ y ∨ y ⋖ x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => h.elim (fun h1 => lt_irrefl x h1.lt) (fun h1 => lt_irrefl x h1.lt)⟩

/-- A walk in `coverGraph P` is an *upward cover walk* if every step is `x ⋖ y`. -/
def IsUpWalk : ∀ {u v : P}, (coverGraph P).Walk u v → Prop
  | _, _, .nil => True
  | u, _, .cons (v := w) _ p => u ⋖ w ∧ IsUpWalk p

lemma IsUpWalk.le {u v : P} {p : (coverGraph P).Walk u v} (hp : IsUpWalk p) : u ≤ v := by
  induction p with
  | nil => exact le_refl _
  | cons _ q ih => exact le_trans (le_of_lt hp.1.lt) (ih hp.2)

lemma IsUpWalk.lt_of_ne {u v : P} {p : (coverGraph P).Walk u v} (hp : IsUpWalk p) (hne : u ≠ v) :
    u < v := lt_of_le_of_ne hp.le hne

lemma IsUpWalk.not_mem_tail {u w v : P} {h : (coverGraph P).Adj u w}
    {q : (coverGraph P).Walk w v} (hq : IsUpWalk (Walk.cons h q)) :
    u ∉ q.support := by
  intro hmem
  have hge : ∀ {a b : P} (r : (coverGraph P).Walk a b), IsUpWalk r → ∀ z ∈ r.support, a ≤ z := by
    intro a b r hr z hz
    induction r with
    | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ le_refl _
    | cons _ r' ih =>
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact le_refl _
      · exact le_trans (le_of_lt hr.1.lt) (ih hr.2 hz')
  exact not_lt_of_ge (hge q hq.2 u hmem) hq.1.lt

lemma IsUpWalk.isPath {u v : P} {p : (coverGraph P).Walk u v} (hp : IsUpWalk p) : p.IsPath := by
  rw [Walk.isPath_def]
  induction p with
  | nil => simp
  | cons h q ih =>
    rw [Walk.support_cons, List.nodup_cons]
    exact ⟨hp.not_mem_tail, ih hp.2⟩

lemma IsUpWalk.append {u v w : P} {p : (coverGraph P).Walk u v} {q : (coverGraph P).Walk v w}
    (hp : IsUpWalk p) (hq : IsUpWalk q) : IsUpWalk (p.append q) := by
  induction p with
  | nil => exact hq
  | cons _ r ih => exact ⟨hp.1, ih hp.2 hq⟩

lemma isUpWalk_append_iff {u v w : P} (p : (coverGraph P).Walk u v) (q : (coverGraph P).Walk v w) :
    IsUpWalk (p.append q) ↔ IsUpWalk p ∧ IsUpWalk q := by
  induction p with
  | nil => simp [IsUpWalk]
  | cons _ r ih =>
    constructor
    · intro h; exact ⟨⟨h.1, ((ih q).mp h.2).1⟩, ((ih q).mp h.2).2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, (ih q).mpr ⟨h2, h3⟩⟩

/-- In a finite partial order, every `u < v` has an upper cover `w` with `u ⋖ w ≤ v`. -/
lemma exists_covBy_le_of_lt [Finite P] {u v : P} (huv : u < v) :
    ∃ w : P, u ⋖ w ∧ w ≤ v := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let S : Finset P := Finset.univ.filter fun z : P => u < z ∧ z ≤ v
  have hSne : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv, le_refl v⟩⟩
  obtain ⟨w, hwS, hwmin⟩ := Finset.exists_minimal hSne
  rcases Finset.mem_filter.mp hwS with ⟨_, huw, hwv⟩
  refine ⟨w, ⟨huw, fun z huz hzw => ?_⟩, hwv⟩
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, huz, le_trans (le_of_lt hzw) hwv⟩
  exact not_lt_of_ge (hwmin hzS (le_of_lt hzw)) hzw

/-- In a finite partial order, `u ≤ v` iff there exists an upward cover walk from `u` to `v`. -/
lemma exists_upWalk_of_le [Finite P] {u v : P} (huv : u ≤ v) :
    ∃ p : (coverGraph P).Walk u v, IsUpWalk p := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  suffices h : ∀ k : ℕ, ∀ u v : P, u ≤ v → (Finset.univ.filter fun z : P => u < z ∧ z ≤ v).card = k →
      ∃ p : (coverGraph P).Walk u v, IsUpWalk p from h _ u v huv rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v huv hk
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact ⟨Walk.nil, trivial⟩
    · obtain ⟨w, huw, hwv⟩ := exists_covBy_le_of_lt hlt
      have hcard_lt : (Finset.univ.filter fun z : P => w < z ∧ z ≤ v).card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => ?_, fun heq => ?_⟩
        · rcases Finset.mem_filter.mp hz with ⟨_, hwz, hzv⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, lt_trans huw.lt hwz, hzv⟩
        · have hw_in : w ∈ Finset.univ.filter fun z : P => u < z ∧ z ≤ v :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw.lt, hwv⟩
          rw [← heq] at hw_in
          exact lt_irrefl w (Finset.mem_filter.mp hw_in).2.1
      obtain ⟨q, hq⟩ := ih _ hcard_lt w v hwv rfl
      exact ⟨Walk.cons (Or.inl huw) q, ⟨huw, hq⟩⟩

/-- **Fundamental Acyclic Cover Graph Equivalence**:
When `(coverGraph P).IsAcyclic`, for ANY simple path `p` from `u` to `v`, `u ≤ v ↔ IsUpWalk p`! -/
lemma le_iff_isUpWalk [Finite P] (hacyc : (coverGraph P).IsAcyclic) {u v : P}
    (p : (coverGraph P).Path u v) :
    u ≤ v ↔ IsUpWalk p.1 := by
  constructor
  · intro huv
    obtain ⟨q, hq⟩ := exists_upWalk_of_le huv
    have heq : p = ⟨q, hq.isPath⟩ := (hacyc.subsingleton_path u v).elim p ⟨q, hq.isPath⟩
    rw [heq]; exact hq
  · exact fun hp => hp.le

/-- `OnSide v w x`: `x` is reachable from `w` in `coverGraph P` by a simple path avoiding `v`. -/
def OnSide (v w x : P) : Prop :=
  ∃ p : (coverGraph P).Walk w x, p.IsPath ∧ v ∉ p.support

lemma onSide_self {v w : P} (hne : v ≠ w) : OnSide v w w :=
  ⟨Walk.nil, Walk.IsPath.nil, by simp [hne]⟩

lemma not_onSide_base (v w : P) : ¬ OnSide v w v := by
  rintro ⟨p, _, hv⟩
  exact hv (Walk.end_mem_support p)

/-- If `v` and `w` are adjacent in an acyclic cover graph, `OnSide v w` and `OnSide w v` are disjoint! -/
lemma onSide_disjoint (hacyc : (coverGraph P).IsAcyclic) {v w : P}
    (hadj : (coverGraph P).Adj v w) (x : P) :
    ¬ (OnSide v w x ∧ OnSide w v x) := by
  rintro ⟨⟨p1, hp1, hv1⟩, ⟨p2, hp2, hw2⟩⟩
  have hpath1 : (Walk.cons hadj p1).IsPath := Walk.IsPath.cons hp1 hv1
  have heq : (⟨Walk.cons hadj p1, hpath1⟩ : (coverGraph P).Path v x) = ⟨p2, hp2⟩ :=
    (hacyc.subsingleton_path v x).elim _ _
  have hsupp := congrArg (fun (q : (coverGraph P).Path v x) => w ∈ q.1.support) heq
  have hw_in1 : w ∈ (Walk.cons hadj p1).support := by
    rw [Walk.support_cons]; exact List.mem_cons_of_mem _ (Walk.start_mem_support p1)
  exact hw2 (hsupp.mp hw_in1)

/-- In a tree cover graph, every `x : P` lies in either `OnSide v w` or `OnSide w v`! -/
lemma onSide_or_symm (htree : (coverGraph P).IsTree) {v w : P}
    (hadj : (coverGraph P).Adj v w) (x : P) :
    OnSide v w x ∨ OnSide w v x := by
  classical
  obtain ⟨p, hp⟩ := (htree.1 v x).exists_isPath
  by_cases hw : w ∈ p.support
  · let r := p.dropUntil w hw
    have hr_path : r.IsPath := hp.dropUntil hw
    have hv_not : v ∉ r.support := by
      intro hv_in
      have hnd := hp.support_nodup
      have hcat : p = (p.takeUntil w hw).append r := (Walk.take_spec p hw).symm
      rw [hcat, Walk.support_append, List.nodup_append] at hnd
      have hv_in_take : v ∈ (p.takeUntil w hw).support := Walk.start_mem_support _
      have hv_ne_w : v ≠ w := hadj.ne
      have hv_in_tail : v ∈ r.support.tail := by
        cases hrs : r.support with
        | nil => simp [hrs] at hv_in
        | cons hd tl =>
          have hhd : hd = w := by
            have hstart : r.support.head (Walk.support_ne_nil r) = w := Walk.head_support r
            simpa [hrs] using hstart
          rw [hrs, List.mem_cons] at hv_in
          rcases hv_in with rfl | htl
          · exact absurd hhd hv_ne_w
          · exact htl
      exact hnd.2.2 v hv_in_take v hv_in_tail rfl
    exact Or.inl ⟨r, hr_path, hv_not⟩
  · exact Or.inr ⟨p, hp, hw⟩

/-- **Tree Cut Order Theorem (Part 1)**:
For `a ⋖ b` in an acyclic cover graph, `x ∈ OnSide b a` and `y ∈ OnSide a b` imply `¬ y ≤ x`. -/
lemma tree_cut_not_le [Finite P] (hacyc : (coverGraph P).IsAcyclic)
    {a b x y : P} (hab : a ⋖ b) (hx : OnSide b a x) (hy : OnSide a b y) :
    ¬ y ≤ x := by
  classical
  intro hyx
  obtain ⟨px, hpx, hbx⟩ := hx
  obtain ⟨py, hpy, hay⟩ := hy
  have hba_adj : (coverGraph P).Adj b a := Or.inr hab
  let fullWalk : (coverGraph P).Walk y x :=
    py.reverse.append (Walk.cons hba_adj px)
  have hfull_path : fullWalk.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    refine ⟨hpy.reverse.support_nodup, hpx.support_nodup, ?_⟩
    intro z1 hz1 z2 hz2 heq
    subst heq
    rw [Walk.support_reverse, List.mem_reverse] at hz1
    have hz_a : OnSide b a z1 := ⟨px.takeUntil z1 hz2, hpx.takeUntil hz2,
      fun hb => hbx (Walk.support_takeUntil_subset px hz2 hb)⟩
    have hz_b : OnSide a b z1 := ⟨py.takeUntil z1 hz1, hpy.takeUntil hz1,
      fun ha => hay (Walk.support_takeUntil_subset py hz1 ha)⟩
    exact onSide_disjoint hacyc (Or.inl hab) z1 ⟨hz_b, hz_a⟩
  have hup : IsUpWalk fullWalk := (le_iff_isUpWalk hacyc ⟨fullWalk, hfull_path⟩).mp hyx
  have hba : b ⋖ a := ((isUpWalk_append_iff _ _).mp hup).2.1
  exact lt_asymm hab.lt hba.lt

/-- **Tree Cut Order Theorem (Part 2)**:
For `a ⋖ b` in an acyclic cover graph, `x ∈ OnSide b a` and `y ∈ OnSide a b` satisfy
`x < y ↔ x ≤ a ∧ b ≤ y`! -/
lemma tree_cut_lt_iff [Finite P] (hacyc : (coverGraph P).IsAcyclic)
    {a b x y : P} (hab : a ⋖ b) (hx : OnSide b a x) (hy : OnSide a b y) :
    x < y ↔ x ≤ a ∧ b ≤ y := by
  classical
  constructor
  · intro hxy
    obtain ⟨px, hpx, hbx⟩ := hx
    obtain ⟨py, hpy, hay⟩ := hy
    have hab_adj : (coverGraph P).Adj a b := Or.inl hab
    let fullWalk : (coverGraph P).Walk x y :=
      px.reverse.append (Walk.cons hab_adj py)
    have hfull_path : fullWalk.IsPath := by
      rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
      refine ⟨hpx.reverse.support_nodup, hpy.support_nodup, ?_⟩
      intro z1 hz1 z2 hz2 heq
      subst heq
      rw [Walk.support_reverse, List.mem_reverse] at hz1
      have hz_a : OnSide b a z1 := ⟨px.takeUntil z1 hz1, hpx.takeUntil hz1,
        fun hb => hbx (Walk.support_takeUntil_subset px hz1 hb)⟩
      have hz_b : OnSide a b z1 := ⟨py.takeUntil z1 hz2, hpy.takeUntil hz2,
        fun ha => hay (Walk.support_takeUntil_subset py hz2 ha)⟩
      exact onSide_disjoint hacyc (Or.inl hab) z1 ⟨hz_b, hz_a⟩
    have hup : IsUpWalk fullWalk := (le_iff_isUpWalk hacyc ⟨fullWalk, hfull_path⟩).mp (le_of_lt hxy)
    obtain ⟨h1, h2⟩ := (isUpWalk_append_iff _ _).mp hup
    exact ⟨h1.le, h2.2.le⟩
  · rintro ⟨hxa, hby⟩
    exact lt_of_le_of_lt hxa (lt_of_lt_of_le hab.lt hby)

/-- **No-Branch Tree Is a Chain**:
If `(coverGraph P).IsTree` and every vertex has at most one lower cover and at most one upper cover,
then `P` is totally ordered! -/
lemma total_of_no_branch_tree [Finite P] (htree : (coverGraph P).IsTree)
    (hdown : ∀ v x y : P, x ⋖ v → y ⋖ v → x = y)
    (hup : ∀ v x y : P, v ⋖ x → v ⋖ y → x = y) :
    Std.Total (α := P) (· ≤ ·) := by
  have hmono_path : ∀ {a b : P} (p : (coverGraph P).Walk a b), p.IsPath →
      IsUpWalk p ∨ IsUpWalk p.reverse := by
    intro a b p hp
    induction p with
    | nil => exact Or.inl trivial
    | @cons x y z hxy q ih =>
      cases q with
      | nil =>
        rcases hxy with h1 | h2
        · exact Or.inl ⟨h1, trivial⟩
        · exact Or.inr ⟨h2, trivial⟩
      | @cons _ d _ hyd q' =>
        have hq_path : (Walk.cons hyd q').IsPath := hp.of_cons
        have hxd_ne : x ≠ d := by
          have hnd := hp.support_nodup
          rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
          intro heq
          exact hnd.1 (by rw [heq]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q'))
        rcases ih hq_path with hq_up | hq_down
        · rcases hxy with h1 | h2
          · exact Or.inl ⟨h1, hq_up⟩
          · exact absurd (hup y x d h2 hq_up.1) hxd_ne
        · have hdy : d ⋖ y := by
            rw [Walk.reverse_cons] at hq_down
            exact ((isUpWalk_append_iff _ _).mp hq_down).2.1
          rcases hxy with h1 | h2
          · exact absurd (hdown y x d h1 hdy) hxd_ne
          · right
            have hxy_adj : (coverGraph P).Adj x y := Or.inr h2
            change IsUpWalk (Walk.cons hxy_adj (Walk.cons hyd q')).reverse
            rw [Walk.reverse_cons]
            exact IsUpWalk.append hq_down ⟨h2, trivial⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p, hp⟩ := (htree.1 a b).exists_isPath
  rcases hmono_path p hp with h1 | h2
  · exact Or.inl h1.le
  · exact Or.inr h2.le

/-- **Forest-to-Tree Reduction**:
If every finite non-total poset with a TREE cover graph satisfies `HasBalancedPair`,
then EVERY finite non-total poset with an ACYCLIC (FOREST) cover graph satisfies `HasBalancedPair`! -/
theorem hasBalancedPair_of_forest_of_trees [Finite P]
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hacyc : (coverGraph P).IsAcyclic)
    (htree_case : ∀ (Q : Type u) [Finite Q] [PartialOrder Q],
      ¬ Std.Total (α := Q) (· ≤ ·) → (coverGraph Q).IsTree → HasBalancedPair Q) :
    HasBalancedPair P := by
  classical
  have hcomp_incomp : ∀ x y : P, ¬ (coverGraph P).Reachable x y → ¬ x ≤ y ∧ ¬ y ≤ x := by
    intro x y hnr
    constructor
    · intro hxy; obtain ⟨p, _⟩ := exists_upWalk_of_le hxy; exact hnr ⟨p⟩
    · intro hyx; obtain ⟨p, _⟩ := exists_upWalk_of_le hyx; exact hnr ⟨p.reverse⟩
  by_cases hex : ∃ x0 : P, ¬ Std.Total (α := ({y : P | (coverGraph P).Reachable x0 y} : Set P)) (· ≤ ·)
  · obtain ⟨x0, hC_nt⟩ := hex
    let C : Set P := {y : P | (coverGraph P).Reachable x0 y}
    have hC_mod : IsModule C := by
      intro z hz a ha b hb
      have h1 := hcomp_incomp a z (fun haz => hz (ha.trans haz))
      have h2 := hcomp_incomp b z (fun hbz => hz (hb.trans hbz))
      have hza : ¬ z < a := fun h => h1.2 (le_of_lt h)
      have hzb : ¬ z < b := fun h => h2.2 (le_of_lt h)
      have haz : ¬ a < z := fun h => h1.1 (le_of_lt h)
      have hbz : ¬ b < z := fun h => h2.1 (le_of_lt h)
      exact ⟨by simp [hza, hzb], by simp [haz, hbz]⟩
    have hC_cov : ∀ a b : C, (coverGraph C).Adj a b ↔ (coverGraph P).Adj a.1 b.1 := by
      intro a b
      have hcov_iff : ∀ u v : C, u ⋖ v ↔ u.1 ⋖ v.1 := by
        intro u v
        constructor
        · rintro ⟨huv, hno⟩
          refine ⟨huv, fun z huz hzv => ?_⟩
          obtain ⟨p, _⟩ := exists_upWalk_of_le (le_of_lt huz)
          have hzC : z ∈ C := u.2.trans ⟨p⟩
          exact @hno ⟨z, hzC⟩ huz hzv
        · rintro ⟨huv, hno⟩
          exact ⟨huv, fun z huz hzv => @hno z.1 huz hzv⟩
      exact or_congr (hcov_iff a b) (hcov_iff b a)
    have hC_tree : (coverGraph C).IsTree := by
      let emb : coverGraph C →g coverGraph P := ⟨Subtype.val, fun h => (hC_cov _ _).mp h⟩
      have : Nonempty C := ⟨⟨x0, Reachable.refl x0⟩⟩
      have hconn : (coverGraph C).Connected := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨p⟩ := a.2.symm.trans b.2
        have hlift : ∀ {u v : P} (q : (coverGraph P).Walk u v) (hu : u ∈ C) (hv : v ∈ C),
            (coverGraph C).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
          intro u v q
          induction q with
          | nil => intro hu hv; exact Reachable.refl _
          | @cons u w v huw q' ih =>
            intro hu hv
            have hw : w ∈ C := hu.trans (Adj.reachable huw)
            have hadjC : (coverGraph C).Adj ⟨u, hu⟩ ⟨w, hw⟩ := (hC_cov ⟨u, hu⟩ ⟨w, hw⟩).mpr huw
            exact (Adj.reachable hadjC).trans (ih hw hv)
        exact hlift p a.2 b.2
      have hC_acyc : (coverGraph C).IsAcyclic := by
        intro v c hc
        have hcP : (c.map emb).IsCycle := hc.map Subtype.val_injective
        exact hacyc (c.map emb) hcP
      exact ⟨hconn, hC_acyc⟩
    exact hasBalancedPair_of_module hC_mod (htree_case C hC_nt hC_tree)
  · push Not at hex
    have h2comp : ∃ x y : P, ¬ (coverGraph P).Reachable x y := by
      by_contra hall
      push Not at hall
      apply hnt
      refine ⟨fun x y => ?_⟩
      exact (hex x).total ⟨x, Reachable.refl x⟩ ⟨y, hall x y⟩
    obtain ⟨x, y, hxy_nr⟩ := h2comp
    let _ : Fintype P := Fintype.ofFinite P
    let Cx : Finset P := Finset.univ.filter fun z : P => (coverGraph P).Reachable x z
    let Cy : Finset P := Finset.univ.filter fun z : P => (coverGraph P).Reachable y z
    obtain ⟨a, haCx, hamin⟩ := Finset.exists_minimal (s := Cx) ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl x⟩⟩
    obtain ⟨b, hbCy, hbmin⟩ := Finset.exists_minimal (s := Cy) ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl y⟩⟩
    have ha_reach : (coverGraph P).Reachable x a := (Finset.mem_filter.mp haCx).2
    have hb_reach : (coverGraph P).Reachable y b := (Finset.mem_filter.mp hbCy).2
    have hab_nr : ¬ (coverGraph P).Reachable a b := fun h => hxy_nr (ha_reach.trans (h.trans hb_reach.symm))
    have hab_inc := hcomp_incomp a b hab_nr
    have ha_min : ∀ z : P, ¬ z < a := by
      intro z hza
      obtain ⟨p, _⟩ := exists_upWalk_of_le (le_of_lt hza)
      have hzCx : z ∈ Cx := Finset.mem_filter.mpr ⟨Finset.mem_univ z, ha_reach.trans ⟨p.reverse⟩⟩
      exact not_lt_of_ge (hamin hzCx (le_of_lt hza)) hza
    have hb_min : ∀ z : P, ¬ z < b := by
      intro z hzb
      obtain ⟨p, _⟩ := exists_upWalk_of_le (le_of_lt hzb)
      have hzCy : z ∈ Cy := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hb_reach.trans ⟨p.reverse⟩⟩
      exact not_lt_of_ge (hbmin hzCy (le_of_lt hzb)) hzb
    refine hasBalancedPair_of_veryGoodPair hab_inc.1 hab_inc.2
      (fun z => by simp [ha_min z, hb_min z]) ?_ ?_
    · intro u v hau _ hav _
      obtain ⟨pu, _⟩ := exists_upWalk_of_le (le_of_lt hau)
      obtain ⟨pv, _⟩ := exists_upWalk_of_le (le_of_lt hav)
      exact (hex x).total ⟨u, ha_reach.trans ⟨pu⟩⟩ ⟨v, ha_reach.trans ⟨pv⟩⟩
    · intro u v hbu _ hbv _
      obtain ⟨pu, _⟩ := exists_upWalk_of_le (le_of_lt hbu)
      obtain ⟨pv, _⟩ := exists_upWalk_of_le (le_of_lt hbv)
      exact (hex y).total ⟨u, hb_reach.trans ⟨pu⟩⟩ ⟨v, hb_reach.trans ⟨pv⟩⟩

end Conj1323
