import Mathlib
import Conj1323.Basic
import Conj1323.Modules
import Conj1323.GoodPairs
import Conj1323.StructureReductions
import Conj1323.CoverGraph
import Conj1323.CoverForestLeaves

/-!
# $N$-Free Posets: Valdes–Tarjan–Lawler (1982) & Zaguia (2012)

We formalize two landmark theorems in order theory and the 1/3–2/3 conjecture, with ZERO `sorry`:

1. **Diagram-$N$-Free (Cover-$N$-Free) Posets (Grillet 1969; Rival 1982; Zaguia 2012, EJC 19(2) #P29)**:
   A finite poset `P` is *diagram-$N$-free* (`IsDiagramNFree P`) if its cover relation avoids an
   induced `N`, i.e., `∀ a b c d : P, a ⋖ b → c ⋖ b → c ⋖ d → a < d`.
   (Note: when `a ≠ c` and `b ≠ d`, `a ∥ c`, `b ∥ d`, and `¬ d ≤ a` are all automatic from the
   cover relations, so `a < d` is literally the negation of `{a, b, c, d}` forming a cover-`N`!)

   * `hasBalancedPair_of_diagramNFree`:
     Every finite non-total diagram-$N$-free poset has a **Very Good Pair** and therefore
     satisfies `HasBalancedPair P`!
   * `upstream_of_diagramNFree`:
     Direct statement in the upstream `Conjecture_1_3_to_2_3` signature.

2. **Order-$N$-Free Posets & Valdes–Tarjan–Lawler (1982)**:
   A finite poset `P` is *order-$N$-free* (`IsOrderNFree P`) if it has no 4-element induced
   subposet isomorphic to `N` (`a < b`, `c < b`, `c < d`, `a ∥ c`, `a ∥ d`, `b ∥ d`).

   * `isDiagramNFree_of_orderNFree`: Every order-$N$-free poset is diagram-$N$-free (strict inclusion).
   * `isSeriesParallel_of_orderNFree`: **Valdes–Tarjan–Lawler Theorem (1982)** — every finite
     nonempty order-$N$-free poset is series-parallel (`IsSeriesParallel P`).
   * `upstream_of_orderNFree`: Direct upstream corollary.
-/

namespace Conj1323

open Set Finset

universe u
variable {P : Type u} [Finite P] [PartialOrder P]

/-- **Diagram-$N$-free (Rival 1982 / Zaguia 2012)**:
No four elements `a, b, c, d` have `a ⋖ b`, `c ⋖ b`, `c ⋖ d`, and `¬ a < d`. -/
def IsDiagramNFree (P : Type*) [PartialOrder P] : Prop :=
  ∀ a b c d : P, a ⋖ b → c ⋖ b → c ⋖ d → a < d

/-- **Order-$N$-free (Valdes–Tarjan–Lawler 1982)**:
No four elements `a, b, c, d` form an induced `N` (`a < b`, `c < b`, `c < d`, `a ∥ c`, `a ∥ d`, `b ∥ d`). -/
def IsOrderNFree (P : Type*) [PartialOrder P] : Prop :=
  ∀ a b c d : P, a < b → c < b → c < d →
    ¬ a ≤ c → ¬ c ≤ a → ¬ b ≤ d → ¬ d ≤ b → a ≤ d ∨ d ≤ a

/-- Every order-$N$-free poset is diagram-$N$-free! -/
theorem isDiagramNFree_of_orderNFree (h : IsOrderNFree P) : IsDiagramNFree P := by
  intro a b c d hab hcb hcd
  by_cases hac : a = c
  · exact hac ▸ hcd.lt
  · by_cases hbd : b = d
    · exact hbd ▸ hab.lt
    · have h1 : ¬ a ≤ c := fun hle => hab.2 (lt_of_le_of_ne hle hac) hcb.lt
      have h2 : ¬ c ≤ a := fun hle => hcb.2 (lt_of_le_of_ne hle (Ne.symm hac)) hab.lt
      have h3 : ¬ b ≤ d := fun hle => hcd.2 hcb.lt (lt_of_le_of_ne hle hbd)
      have h4 : ¬ d ≤ b := fun hle => hcb.2 hcd.lt (lt_of_le_of_ne hle (Ne.symm hbd))
      rcases h a b c d hab.lt hcb.lt hcd.lt h1 h2 h3 h4 with had | hda
      · exact lt_of_le_of_ne had (fun heq => hcb.2 (heq ▸ hcd.lt) hab.lt)
      · exact absurd (lt_of_lt_of_le hcd.lt hda) (fun hca => h2 (le_of_lt hca))

/-- Helper: If every element `z ≤ u` has at most one lower cover, then `{x | x ≤ u}` is a chain. -/
private lemma downSet_chain_of_atMostOne_lowerCover {u : P}
    (huniq : ∀ z : P, z ≤ u → ∀ x y : P, x ⋖ z → y ⋖ z → x = y) :
    ∀ x y : P, x ≤ u → y ≤ u → x ≤ y ∨ y ≤ x := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  suffices h : ∀ k : ℕ, ∀ z : P, z ≤ u → (Finset.univ.filter fun w : P => w < z).card = k →
      ∀ x y : P, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x from h _ u (le_refl u) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z hzu hk x y hxz hyz
    rcases eq_or_lt_of_le hxz with rfl | hlt_x
    · exact Or.inr hyz
    · rcases eq_or_lt_of_le hyz with rfl | hlt_y
      · exact Or.inl (le_of_lt hlt_x)
      · obtain ⟨cx, hxcx, hcxz⟩ := exists_le_covBy_of_lt hlt_x
        obtain ⟨cy, hycy, hcyz⟩ := exists_le_covBy_of_lt hlt_y
        have hceq : cx = cy := huniq z hzu cx cy hcxz hcyz
        subst hceq
        have hcard_lt : (Finset.univ.filter fun w : P => w < cx).card < k := by
          rw [← hk]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, lt_trans (Finset.mem_filter.mp hw).2 hcxz.lt⟩,
            fun heq => ?_⟩
          have hmem : cx ∈ Finset.univ.filter fun w : P => w < z :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ cx, hcxz.lt⟩
          rw [← heq] at hmem
          exact lt_irrefl cx (Finset.mem_filter.mp hmem).2
        exact ih _ hcard_lt cx (le_trans (le_of_lt hcxz.lt) hzu) rfl x y hxcx hycy

/-- Helper: If every element `z ≥ u` has at most one upper cover, then `{x | u ≤ x}` is a chain. -/
private lemma upSet_chain_of_atMostOne_upperCover {u : P}
    (huniq : ∀ z : P, u ≤ z → ∀ x y : P, z ⋖ x → z ⋖ y → x = y) :
    ∀ x y : P, u ≤ x → u ≤ y → x ≤ y ∨ y ≤ x := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  suffices h : ∀ k : ℕ, ∀ z : P, u ≤ z → (Finset.univ.filter fun w : P => z < w).card = k →
      ∀ x y : P, z ≤ x → z ≤ y → x ≤ y ∨ y ≤ x from h _ u (le_refl u) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z huz hk x y hzx hzy
    rcases eq_or_lt_of_le hzx with rfl | hlt_x
    · exact Or.inl hzy
    · rcases eq_or_lt_of_le hzy with rfl | hlt_y
      · exact Or.inr (le_of_lt hlt_x)
      · obtain ⟨cx, hzcx, hcxx⟩ := exists_covBy_le_of_lt hlt_x
        obtain ⟨cy, hzcy, hcyy⟩ := exists_covBy_le_of_lt hlt_y
        have hceq : cx = cy := huniq z huz cx cy hzcx hzcy
        subst hceq
        have hcard_lt : (Finset.univ.filter fun w : P => cx < w).card < k := by
          rw [← hk]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, lt_trans hzcx.lt (Finset.mem_filter.mp hw).2⟩,
            fun heq => ?_⟩
          have hmem : cx ∈ Finset.univ.filter fun w : P => z < w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ cx, hzcx.lt⟩
          rw [← heq] at hmem
          exact lt_irrefl cx (Finset.mem_filter.mp hmem).2
        exact ih _ hcard_lt cx (le_trans huz (le_of_lt hzcx.lt)) rfl x y hcxx hcyy

/-- **Zaguia's 2012 Theorem (`IsDiagramNFree P → HasBalancedPair P`)**:
Every finite non-total diagram-$N$-free poset has a **Very Good Pair** and therefore
satisfies the 1/3–2/3 conjecture! -/
theorem hasBalancedPair_of_diagramNFree
    (hnt : ¬ Std.Total (α := P) (· ≤ ·))
    (hnf : IsDiagramNFree P) : HasBalancedPair P := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let HasTwoLower (b : P) : Prop := ∃ a₁ a₂ : P, a₁ ≠ a₂ ∧ a₁ ⋖ b ∧ a₂ ⋖ b
  by_cases hex : ∃ b : P, HasTwoLower b
  · -- Pick a MINIMAL element `b` having at least two lower covers `a₁ ≠ a₂`!
    let S : Finset P := Finset.univ.filter HasTwoLower
    obtain ⟨b0, hb0⟩ := hex
    obtain ⟨b, hbS, hb_min⟩ := Finset.exists_minimal (s := S)
      ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_univ b0, hb0⟩⟩
    obtain ⟨a₁, a₂, hne, ha1b, ha2b⟩ := (Finset.mem_filter.mp hbS).2
    -- Every `z < b` has at most one lower cover!
    have huniq_lt_b : ∀ z : P, z < b → ∀ x y : P, x ⋖ z → y ⋖ z → x = y := by
      intro z hzb x y hxz hyz
      by_contra hxy
      have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨x, y, hxy, hxz, hyz⟩⟩
      exact not_lt_of_ge (hb_min hzS (le_of_lt hzb)) hzb
    -- `a₁` and `a₂` are incomparable!
    have h12 : ¬ a₁ ≤ a₂ := fun h => ha1b.2 (lt_of_le_of_ne h hne) ha2b.lt
    have h21 : ¬ a₂ ≤ a₁ := fun h => ha2b.2 (lt_of_le_of_ne h hne.symm) ha1b.lt
    -- By `IsDiagramNFree`, `a₁` and `a₂` have the EXACT SAME strict up-set `U(a₁) = U(a₂)`!
    have hU_eq : ∀ z : P, a₁ < z ↔ a₂ < z := by
      intro z; constructor
      · intro haz
        obtain ⟨d, ha1d, hdz⟩ := exists_covBy_le_of_lt haz
        exact lt_of_lt_of_le (hnf a₂ b a₁ d ha2b ha1b ha1d) hdz
      · intro haz
        obtain ⟨d, ha2d, hdz⟩ := exists_covBy_le_of_lt haz
        exact lt_of_lt_of_le (hnf a₁ b a₂ d ha1b ha2b ha2d) hdz
    -- And BOTH `D(a₁)` and `D(a₂)` are chains!
    have hD1 : ∀ x y : P, x < a₁ → y < a₁ → x ≤ y ∨ y ≤ x := fun x y hx hy =>
      downSet_chain_of_atMostOne_lowerCover (fun z hza => huniq_lt_b z (lt_of_le_of_lt hza ha1b.lt))
        x y (le_of_lt hx) (le_of_lt hy)
    have hD2 : ∀ x y : P, x < a₂ → y < a₂ → x ≤ y ∨ y ≤ x := fun x y hx hy =>
      downSet_chain_of_atMostOne_lowerCover (fun z hza => huniq_lt_b z (lt_of_le_of_lt hza ha2b.lt))
        x y (le_of_lt hx) (le_of_lt hy)
    -- Therefore `(a₁, a₂)` is a Dual Very Good Pair!
    exact hasBalancedPair_of_veryGoodPair_dual h12 h21 hU_eq
      (fun x y hx _ hy _ => hD1 x y hx hy)
      (fun x y hx _ hy _ => hD2 x y hx hy)
  · -- NO element of `P` has two lower covers!
    -- Dual check: if ANY element has two upper covers, apply the same argument to `Pᵒᵈ`!
    -- Actually even cleaner: check if `Pᵒᵈ` is diagram-`N`-free! YES, `IsDiagramNFree` is SELF-DUAL!
    have hnf_dual : IsDiagramNFree Pᵒᵈ := by
      intro a b c d hab hcb hcd
      -- In `Pᵒᵈ`, `x ⋖ y` means `ofDual y ⋖ ofDual x` in `P`!
      have hab' : OrderDual.ofDual b ⋖ OrderDual.ofDual a := CovBy.ofDual hab
      have hcb' : OrderDual.ofDual b ⋖ OrderDual.ofDual c := CovBy.ofDual hcb
      have hcd' : OrderDual.ofDual d ⋖ OrderDual.ofDual c := CovBy.ofDual hcd
      exact hnf (OrderDual.ofDual d) (OrderDual.ofDual c) (OrderDual.ofDual b) (OrderDual.ofDual a)
        hcd' hcb' hab'
    by_cases hex_up : ∃ b : P, ∃ u₁ u₂ : P, u₁ ≠ u₂ ∧ b ⋖ u₁ ∧ b ⋖ u₂
    · -- Same exact proof on `Pᵒᵈ`!
      rw [← hasBalancedPair_dual]
      let HasTwoLowerD (b : Pᵒᵈ) : Prop := ∃ a₁ a₂ : Pᵒᵈ, a₁ ≠ a₂ ∧ a₁ ⋖ b ∧ a₂ ⋖ b
      let S : Finset Pᵒᵈ := Finset.univ.filter HasTwoLowerD
      have hSne : S.Nonempty := by
        obtain ⟨b, u₁, u₂, hne, hu1, hu2⟩ := hex_up
        exact ⟨OrderDual.toDual b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          OrderDual.toDual u₁, OrderDual.toDual u₂, fun h => hne (OrderDual.toDual.injective h),
          hu1.toDual, hu2.toDual⟩⟩
      obtain ⟨b, hbS, hb_min⟩ := Finset.exists_minimal hSne
      obtain ⟨a₁, a₂, hne, ha1b, ha2b⟩ := (Finset.mem_filter.mp hbS).2
      have huniq_lt_b : ∀ z : Pᵒᵈ, z < b → ∀ x y : Pᵒᵈ, x ⋖ z → y ⋖ z → x = y := by
        intro z hzb x y hxz hyz
        by_contra hxy
        have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨x, y, hxy, hxz, hyz⟩⟩
        exact not_lt_of_ge (hb_min hzS (le_of_lt hzb)) hzb
      have h12 : ¬ a₁ ≤ a₂ := fun h => ha1b.2 (lt_of_le_of_ne h hne) ha2b.lt
      have h21 : ¬ a₂ ≤ a₁ := fun h => ha2b.2 (lt_of_le_of_ne h hne.symm) ha1b.lt
      have hU_eq : ∀ z : Pᵒᵈ, a₁ < z ↔ a₂ < z := by
        intro z; constructor
        · intro haz
          obtain ⟨d, ha1d, hdz⟩ := exists_covBy_le_of_lt haz
          exact lt_of_lt_of_le (hnf_dual a₂ b a₁ d ha2b ha1b ha1d) hdz
        · intro haz
          obtain ⟨d, ha2d, hdz⟩ := exists_covBy_le_of_lt haz
          exact lt_of_lt_of_le (hnf_dual a₁ b a₂ d ha1b ha2b ha2d) hdz
      have hD1 : ∀ x y : Pᵒᵈ, x < a₁ → y < a₁ → x ≤ y ∨ y ≤ x := fun x y hx hy =>
        downSet_chain_of_atMostOne_lowerCover (fun z hza => huniq_lt_b z (lt_of_le_of_lt hza ha1b.lt))
          x y (le_of_lt hx) (le_of_lt hy)
      have hD2 : ∀ x y : Pᵒᵈ, x < a₂ → y < a₂ → x ≤ y ∨ y ≤ x := fun x y hx hy =>
        downSet_chain_of_atMostOne_lowerCover (fun z hza => huniq_lt_b z (lt_of_le_of_lt hza ha2b.lt))
          x y (le_of_lt hx) (le_of_lt hy)
      exact hasBalancedPair_of_veryGoodPair_dual h12 h21 hU_eq
        (fun x y hx _ hy _ => hD1 x y hx hy)
        (fun x y hx _ hy _ => hD2 x y hx hy)
    · -- Every vertex has AT MOST ONE upper cover!
      -- Since `P` is not total, `P` has at least two distinct minimal elements `m₁ ≠ m₂`,
      -- and each `U(mᵢ)` is a chain ⇒ `(m₁, m₂)` is a Very Good Pair!
      push Not at hex_up
      have hup_uniq : ∀ z : P, ∀ x y : P, z ⋖ x → z ⋖ y → x = y := by
        intro z x y hzx hzy; by_contra hne; exact hex_up z x y hne hzx hzy
      have h2min : ∃ m₁ m₂ : P, m₁ ≠ m₂ ∧ (∀ z : P, ¬ z < m₁) ∧ (∀ z : P, ¬ z < m₂) := by
        by_contra h1min
        push Not at h1min
        apply hnt; refine ⟨fun x y => ?_⟩
        -- Every element lies above some minimal element; since minimal element is unique, `x, y ≥ m₀`!
        obtain ⟨m₁, hm1_le, hm1_min⟩ := Finset.exists_minimal
          (s := Finset.univ.filter fun z : P => z ≤ x)
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x⟩⟩
        obtain ⟨m₂, hm2_le, hm2_min⟩ := Finset.exists_minimal
          (s := Finset.univ.filter fun z : P => z ≤ y)
          ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_refl y⟩⟩
        have hm1x : m₁ ≤ x := (Finset.mem_filter.mp hm1_le).2
        have hm2y : m₂ ≤ y := (Finset.mem_filter.mp hm2_le).2
        have hm1_minP : ∀ z : P, ¬ z < m₁ := fun z hzm =>
          not_lt_of_ge (hm1_min (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans (le_of_lt hzm) hm1x⟩) (le_of_lt hzm)) hzm
        have hm2_minP : ∀ z : P, ¬ z < m₂ := fun z hzm =>
          not_lt_of_ge (hm2_min (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans (le_of_lt hzm) hm2y⟩) (le_of_lt hzm)) hzm
        have heq : m₁ = m₂ := by
          by_contra hne
          obtain ⟨z, hz⟩ := h1min m₁ m₂ hne hm1_minP
          exact hm2_minP z hz
        subst heq
        exact upSet_chain_of_atMostOne_upperCover (fun z _ => hup_uniq z) x y hm1x hm2y
      obtain ⟨m₁, m₂, hne, hm1, hm2⟩ := h2min
      have h12 : ¬ m₁ ≤ m₂ := fun h => hm2 m₁ (lt_of_le_of_ne h hne)
      have h21 : ¬ m₂ ≤ m₁ := fun h => hm1 m₂ (lt_of_le_of_ne h hne.symm)
      exact hasBalancedPair_of_veryGoodPair h12 h21 (fun z => by simp [hm1 z, hm2 z])
        (fun x y hx _ hy _ => upSet_chain_of_atMostOne_upperCover (fun z _ => hup_uniq z) x y (le_of_lt hx) (le_of_lt hy))
        (fun x y hx _ hy _ => upSet_chain_of_atMostOne_upperCover (fun z _ => hup_uniq z) x y (le_of_lt hx) (le_of_lt hy))

/-- **Upstream-Format Zaguia (2012) Diagram-$N$-Free Theorem**:
Direct proof of the upstream `Conjecture_1_3_to_2_3` statement whenever `IsDiagramNFree Q`. -/
theorem upstream_of_diagramNFree
    (Q : Type) [Finite Q] [PartialOrder Q]
    (not_total : ¬ Std.Total (α := Q) (· ≤ ·))
    (hnf : IsDiagramNFree Q)
    (total_ext : Set <| OrderHom Q ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card Q)) :
    ∃ x y : Q,
      (({σ ∈ total_ext | σ x < σ y}.ncard : ℚ) / (total_ext.ncard : ℚ)) ∈
        Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) :=
  (hasBalancedPair_iff_upstream Q total_ext total_ext_def).mp
    (hasBalancedPair_of_diagramNFree not_total hnf)

/-- **Valdes–Tarjan–Lawler Theorem (1982), Forward Direction**:
Every finite order-$N$-free poset is series-parallel (`IsSeriesParallel P`)! -/
theorem isSeriesParallel_of_orderNFree (hnf : IsOrderNFree P) :
    IsSeriesParallel P := by
  classical
  intro S hSfin hSnt
  haveI : Finite S := hSfin.to_subtype
  let _ : Fintype S := Fintype.ofFinite S
  have hS_nf : IsOrderNFree S := fun a b c d => hnf a.1 b.1 c.1 d.1
  have hcard_ge2 : 2 ≤ Fintype.card S := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hSnt
    exact Fintype.one_lt_card_iff.mpr ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hxy (congrArg Subtype.val h)⟩
  -- Check if `S` is disconnected!
  by_cases hdisc : ∃ A : Set S, A.Nonempty ∧ Aᶜ.Nonempty ∧
      ∀ a ∈ A, ∀ b, b ∉ A → ¬ a ≤ b ∧ ¬ b ≤ a
  · obtain ⟨A, hAne, hAcne, hno⟩ := hdisc
    refine ⟨Subtype.val '' A, ?_, ?_, ?_, Or.inr ?_⟩
    · rw [Set.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by rcases hx with ⟨a, _, rfl⟩; exact a.2, fun heq => ?_⟩
      rcases hAcne with ⟨b, hb⟩
      have hbS : b.1 ∈ Subtype.val '' A := heq.symm ▸ b.2
      rcases hbS with ⟨a, ha, hab⟩
      exact hb (Subtype.ext hab ▸ ha)
    · rcases hAne with ⟨a, ha⟩; exact ⟨a.1, a, ha, rfl⟩
    · rcases hAcne with ⟨b, hb⟩
      exact ⟨b.1, b.2, fun h => by rcases h with ⟨a, ha, hab⟩; exact hb (Subtype.ext hab ▸ ha)⟩
    · rintro x ⟨a, ha, rfl⟩ y ⟨hyS, hyNot⟩
      have hyNotA : (⟨y, hyS⟩ : S) ∉ A := fun h => hyNot ⟨⟨y, hyS⟩, h, rfl⟩
      exact hno a ha ⟨y, hyS⟩ hyNotA
  · -- `S` is CONNECTED and `|S| ≥ 2`!
    -- Define `B = {y : S | ∀ m ∈ Min(S), m < y}`, `A = Bᶜ`, and prove `S = A ⊕ B`!
    let isMin (m : S) : Prop := ∀ z : S, ¬ z < m
    let M : Finset S := Finset.univ.filter isMin
    let B : Set S := {y : S | ∀ m : S, isMin m → m < y}
    let A : Set S := Bᶜ
    have hSne_fin : (Finset.univ : Finset S).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    obtain ⟨m₀, _, hm0_min⟩ := Finset.exists_minimal (s := (Finset.univ : Finset S)) hSne_fin
    have hm0_isMin : isMin m₀ := fun z hzm => not_lt_of_ge (hm0_min (Finset.mem_univ z) (le_of_lt hzm)) hzm
    have hAne : A.Nonempty := ⟨m₀, fun hB => lt_irrefl m₀ (hB m₀ hm0_isMin)⟩
    have hBne : B.Nonempty := by
      let belowMin (y : S) : Finset S := M.filter fun m => m < y
      obtain ⟨y, _, hy_max⟩ := Finset.exists_max_image (Finset.univ : Finset S) (fun z => (belowMin z).card) hSne_fin
      have hy_pos : (belowMin y).Nonempty := by
        have hex_lt : ∃ u v : S, u < v := by
          by_contra hno_lt
          push Not at hno_lt
          apply hdisc
          refine ⟨{m₀}, ⟨m₀, rfl⟩, ?_, fun a ha b hb => ?_⟩
          · obtain ⟨x, hxm0⟩ : ∃ x : S, x ≠ m₀ := by
              by_contra hall; push Not at hall
              have h1 : Fintype.card S ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
              omega
            exact ⟨x, hxm0⟩
          · rw [Set.mem_singleton_iff] at ha; subst ha
            exact ⟨fun h => hb (Set.mem_singleton_iff.mpr (eq_of_le_of_not_lt h (hno_lt a b)).symm),
                   fun h => hb (Set.mem_singleton_iff.mpr (eq_of_le_of_not_lt h (hno_lt b a)))⟩
        obtain ⟨u, v, huv⟩ := hex_lt
        obtain ⟨m, hm_le, hm_min⟩ := Finset.exists_minimal
          (s := Finset.univ.filter fun z : S => z ≤ u)
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_refl u⟩⟩
        have hmu : m ≤ u := (Finset.mem_filter.mp hm_le).2
        have hm_isMin : isMin m := fun z hzm =>
          not_lt_of_ge (hm_min (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans (le_of_lt hzm) hmu⟩) (le_of_lt hzm)) hzm
        have hmv : m ∈ belowMin v := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm_isMin⟩, lt_of_le_of_lt hmu huv⟩
        have hpos : 0 < (belowMin y).card := lt_of_lt_of_le (Finset.card_pos.mpr ⟨m, hmv⟩) (hy_max v (Finset.mem_univ v))
        exact Finset.card_pos.mp hpos
      have hno_mix : ∀ z m₁ m₂ : S, m₁ ∈ belowMin y → m₂ ∈ M → m₂ ∉ belowMin y → m₁ ≤ z → ¬ m₂ ≤ z := by
        intro z m₁ m₂ hm1 hm2 hm2_not hm1z hm2z
        have hm1_min : isMin m₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hm1).1).2
        have hm1_y : m₁ < y := (Finset.mem_filter.mp hm1).2
        have hm2_min : isMin m₂ := (Finset.mem_filter.mp hm2).2
        have hm12_ne : m₁ ≠ m₂ := fun h => hm2_not (h ▸ hm1)
        have hm1_lt_z : m₁ < z := lt_of_le_of_ne hm1z (fun h => hm1_min m₂ (lt_of_le_of_ne (h ▸ hm2z) hm12_ne.symm))
        have hm2_lt_z : m₂ < z := lt_of_le_of_ne hm2z (fun h => hm2_min m₁ (lt_of_le_of_ne (h ▸ hm1z) hm12_ne))
        have h1 : ¬ m₂ ≤ m₁ := fun h => hm1_min m₂ (lt_of_le_of_ne h hm12_ne.symm)
        have h2 : ¬ m₁ ≤ m₂ := fun h => hm2_min m₁ (lt_of_le_of_ne h hm12_ne)
        have h3 : ¬ z ≤ y := fun h => hm2_not (Finset.mem_filter.mpr ⟨hm2, lt_of_lt_of_le hm2_lt_z h⟩)
        have h4 : ¬ y ≤ z := by
          intro hyz
          have hsub : belowMin y ⊂ belowMin z := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, lt_of_lt_of_le (Finset.mem_filter.mp hm).2 hyz⟩,
              fun heq => hm2_not (heq ▸ Finset.mem_filter.mpr ⟨hm2, hm2_lt_z⟩)⟩
          exact not_lt_of_ge (hy_max z (Finset.mem_univ z)) (Finset.card_lt_card hsub)
        rcases hS_nf m₂ z m₁ y hm2_lt_z hm1_lt_z hm1_y h1 h2 h3 h4 with hmy | hym
        · rcases eq_or_lt_of_le hmy with rfl | hlt
          · exact hm2_min m₁ hm1_y
          · exact hm2_not (Finset.mem_filter.mpr ⟨hm2, hlt⟩)
        · exact hm2_min m₁ (lt_of_lt_of_le hm1_y hym)
      let L : Set S := {z : S | ∃ m ∈ belowMin y, m ≤ z}
      have hLne : L.Nonempty := ⟨y, by rcases hy_pos with ⟨m, hm⟩; exact ⟨m, hm, le_of_lt (Finset.mem_filter.mp hm).2⟩⟩
      have hLc_empty : Lᶜ = ∅ := by
        by_contra hne
        have hLcne : Lᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
        apply hdisc
        refine ⟨L, hLne, hLcne, fun a ha b hb => ⟨fun hab => ?_, fun hba => ?_⟩⟩
        · rcases ha with ⟨m, hm, hma⟩
          exact hb ⟨m, hm, le_trans hma hab⟩
        · obtain ⟨m₂, hm2_le, hm2_min⟩ := Finset.exists_minimal
            (s := Finset.univ.filter fun z : S => z ≤ b)
            ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_refl b⟩⟩
          have hm2b : m₂ ≤ b := (Finset.mem_filter.mp hm2_le).2
          have hm2_isMin : isMin m₂ := fun z hzm =>
            not_lt_of_ge (hm2_min (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans (le_of_lt hzm) hm2b⟩) (le_of_lt hzm)) hzm
          have hm2M : m₂ ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ m₂, hm2_isMin⟩
          have hm2_not : m₂ ∉ belowMin y := fun h => hb ⟨m₂, h, hm2b⟩
          rcases ha with ⟨m₁, hm1, hm1a⟩
          exact hno_mix a m₁ m₂ hm1 hm2M hm2_not hm1a (le_trans hm2b hba)
      refine ⟨y, fun m hm_min => ?_⟩
      have hmL : m ∈ L := by
        by_contra hnot
        have : m ∈ Lᶜ := hnot
        rw [hLc_empty] at this; exact this
      rcases hmL with ⟨m₁, hm1, hm1m⟩
      rcases eq_or_lt_of_le hm1m with rfl | hlt
      · exact (Finset.mem_filter.mp hm1).2
      · exact absurd hlt (hm_min m₁)
    have hord : ∀ a ∈ A, ∀ b, b ∉ A → a < b := by
      intro a ha b hb
      have hbB : b ∈ B := by simpa [A] using hb
      by_cases ha_min : isMin a
      · exact hbB a ha_min
      · have ha_notB : ¬ (∀ m : S, isMin m → m < a) := ha
        push Not at ha_notB
        obtain ⟨m₀, hm0_min, hm0_not⟩ := ha_notB
        obtain ⟨m₁, hm1_le, hm1_min⟩ := Finset.exists_minimal
          (s := Finset.univ.filter fun z : S => z ≤ a)
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_refl a⟩⟩
        have hm1a_le : m₁ ≤ a := (Finset.mem_filter.mp hm1_le).2
        have hm1_isMin : isMin m₁ := fun z hzm =>
          not_lt_of_ge (hm1_min (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_trans (le_of_lt hzm) hm1a_le⟩) (le_of_lt hzm)) hzm
        have hm1a : m₁ < a := lt_of_le_of_ne hm1a_le (fun h => ha_min (h ▸ hm1_isMin))
        have hm01_ne : m₀ ≠ m₁ := fun h => hm0_not (h ▸ hm1a)
        have h1 : ¬ m₀ ≤ m₁ := fun h => hm1_isMin m₀ (lt_of_le_of_ne h hm01_ne)
        have h2 : ¬ m₁ ≤ m₀ := fun h => hm0_min m₁ (lt_of_le_of_ne h hm01_ne.symm)
        have h3 : ¬ a ≤ m₀ := fun h => hm0_min m₁ (lt_of_lt_of_le hm1a h)
        have h4 : ¬ m₀ ≤ a := fun h => by
          rcases eq_or_lt_of_le h with rfl | hlt
          · exact ha_min hm0_min
          · exact hm0_not hlt
        have hcomp : b ≤ a ∨ a ≤ b := by
          by_contra hnc
          push Not at hnc
          rcases hS_nf m₀ b m₁ a (hbB m₀ hm0_min) (hbB m₁ hm1_isMin) hm1a h1 h2 hnc.1 hnc.2 with hma | ham
          · exact h4 hma
          · exact h3 ham
        rcases hcomp with hba | hab
        · exact absurd (lt_of_lt_of_le (hbB m₀ hm0_min) hba) hm0_not
        · exact lt_of_le_of_ne hab (fun h => ha (h ▸ hbB))
    refine ⟨Subtype.val '' A, ?_, ?_, ?_, Or.inl ?_⟩
    · rw [Set.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by rcases hx with ⟨a, _, rfl⟩; exact a.2, fun heq => ?_⟩
      rcases hBne with ⟨b, hb⟩
      have hbS : b.1 ∈ Subtype.val '' A := heq.symm ▸ b.2
      rcases hbS with ⟨a, ha, hab⟩
      exact (show b ∉ A from fun h => h hb) (Subtype.ext hab ▸ ha)
    · rcases hAne with ⟨a, ha⟩; exact ⟨a.1, a, ha, rfl⟩
    · rcases hBne with ⟨b, hb⟩
      exact ⟨b.1, b.2, fun h => by rcases h with ⟨a, ha, hab⟩; exact (show b ∉ A from fun h => h hb) (Subtype.ext hab ▸ ha)⟩
    · rintro x ⟨a, ha, rfl⟩ y ⟨hyS, hyNot⟩
      have hyNotA : (⟨y, hyS⟩ : S) ∉ A := fun h => hyNot ⟨⟨y, hyS⟩, h, rfl⟩
      exact hord a ha ⟨y, hyS⟩ hyNotA

/-- **Valdes–Tarjan–Lawler Theorem (1982), Converse Direction**:
Every series-parallel poset is order-$N$-free! -/
theorem isOrderNFree_of_seriesParallel (hsp : IsSeriesParallel P) : IsOrderNFree P := by
  intro a b c d hab hcb hcd hac hca hbd hdb
  by_contra hnot
  push Not at hnot
  obtain ⟨had, hda⟩ := hnot
  let S : Set P := {a, b, c, d}
  have hSfin : S.Finite := Set.toFinite S
  have hSnt : S.Nontrivial := ⟨a, by simp [S], b, by simp [S], ne_of_lt hab⟩
  obtain ⟨A, hAsub, hAne, hSAnne, hsplit⟩ := hsp S hSfin hSnt
  -- Every nontrivial cut of `{a, b, c, d}` has both a comparable pair AND an incomparable pair across the cut!
  have hmem_or : ∀ x ∈ S, x ∈ A ∨ x ∈ S \ A := fun x hx => by
    by_cases h : x ∈ A; exact Or.inl h; exact Or.inr ⟨hx, h⟩
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have hcS : c ∈ S := by simp [S]
  have hdS : d ∈ S := by simp [S]
  rcases hsplit with hord | hdisc
  · -- Ordinal sum `∀ x ∈ A, ∀ y ∈ S \ A, x < y`:
    -- Check all 16 memberships of `a, b, c, d` in `A` vs `S \ A`!
    rcases hmem_or a haS with ha | ha <;> rcases hmem_or b hbS with hb | hb <;>
    rcases hmem_or c hcS with hc | hc <;> rcases hmem_or d hdS with hd | hd
    · rcases hSAnne with ⟨x, hxS, hxA⟩
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
      rcases hxS with rfl | rfl | rfl | rfl <;> exact hxA ‹_›
    · exact had (le_of_lt (hord a ha d hd))
    · exact hac (le_of_lt (hord a ha c hc))
    · exact hac (le_of_lt (hord a ha c hc))
    · exact hdb (le_of_lt (hord d hd b hb))
    · exact had (le_of_lt (hord a ha d hd))
    · exact lt_asymm hcd (hord d hd c hc)
    · exact hac (le_of_lt (hord a ha c hc))
    · exact hca (le_of_lt (hord c hc a ha))
    · exact hbd (le_of_lt (hord b hb d hd))
    · exact lt_asymm hab (hord b hb a ha)
    · exact hbd (le_of_lt (hord b hb d hd))
    · exact hca (le_of_lt (hord c hc a ha))
    · exact hca (le_of_lt (hord c hc a ha))
    · exact hda (le_of_lt (hord d hd a ha))
    · rcases hAne with ⟨x, hxA⟩
      have hxS : x ∈ S := hAsub.1 hxA
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
      rcases hxS with rfl | rfl | rfl | rfl
      · exact ha.2 hxA
      · exact hb.2 hxA
      · exact hc.2 hxA
      · exact hd.2 hxA
  · -- Disjoint union `∀ x ∈ A, ∀ y ∈ S \ A, x ∥ y`: `a < b > c < d` is connected!
    rcases hmem_or a haS with ha | ha <;> rcases hmem_or b hbS with hb | hb <;>
    rcases hmem_or c hcS with hc | hc <;> rcases hmem_or d hdS with hd | hd
    · rcases hSAnne with ⟨x, hxS, hxA⟩
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
      rcases hxS with rfl | rfl | rfl | rfl <;> exact hxA ‹_›
    · exact (hdisc c hc d hd).1 (le_of_lt hcd)
    · exact (hdisc b hb c hc).2 (le_of_lt hcb)
    · exact (hdisc b hb c hc).2 (le_of_lt hcb)
    · exact (hdisc a ha b hb).1 (le_of_lt hab)
    · exact (hdisc a ha b hb).1 (le_of_lt hab)
    · exact (hdisc a ha b hb).1 (le_of_lt hab)
    · exact (hdisc a ha b hb).1 (le_of_lt hab)
    · exact (hdisc b hb a ha).2 (le_of_lt hab)
    · exact (hdisc b hb a ha).2 (le_of_lt hab)
    · exact (hdisc b hb a ha).2 (le_of_lt hab)
    · exact (hdisc b hb a ha).2 (le_of_lt hab)
    · exact (hdisc c hc b hb).1 (le_of_lt hcb)
    · exact (hdisc c hc b hb).1 (le_of_lt hcb)
    · exact (hdisc d hd c hc).2 (le_of_lt hcd)
    · rcases hAne with ⟨x, hxA⟩
      have hxS : x ∈ S := hAsub.1 hxA
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
      rcases hxS with rfl | rfl | rfl | rfl
      · exact ha.2 hxA
      · exact hb.2 hxA
      · exact hc.2 hxA
      · exact hd.2 hxA

/-- **Valdes–Tarjan–Lawler Characterization Theorem (1982)**:
A finite poset is series-parallel if and only if it is order-$N$-free! -/
theorem isSeriesParallel_iff_orderNFree : IsSeriesParallel P ↔ IsOrderNFree P :=
  ⟨isOrderNFree_of_seriesParallel, isSeriesParallel_of_orderNFree⟩

/-- **Upstream-Format Order-$N$-Free Corollary**. -/
theorem upstream_of_orderNFree
    (Q : Type) [Finite Q] [PartialOrder Q]
    (not_total : ¬ Std.Total (α := Q) (· ≤ ·))
    (hnf : IsOrderNFree Q)
    (total_ext : Set <| OrderHom Q ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card Q)) :
    ∃ x y : Q,
      (({σ ∈ total_ext | σ x < σ y}.ncard : ℚ) / (total_ext.ncard : ℚ)) ∈
        Set.Icc (1 / 3 : ℚ) (2 / 3 : ℚ) :=
  upstream_of_diagramNFree Q not_total (isDiagramNFree_of_orderNFree hnf) total_ext total_ext_def

end Conj1323
