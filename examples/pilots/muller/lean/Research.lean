import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card

/-!
# Müller's edge-reconstruction theorem

A finite simple graph `G` on `n ≥ 4` vertices with `m` edges and `2 ^ m ≥ n ^ n`
is edge-reconstructible.

Main statements: `Research.muller_edge_reconstruction` (and the universe-polymorphic
variant `Research.muller_edge_reconstruction'`).
-/

open Finset
open scoped Classical

namespace Research

universe u v w

variable {V : Type u} {U : Type v} {W : Type w}

/-- `G` and `H` are *edge-hypomorphic*: they have the same number of vertices and there is a
bijection `φ : E(G) → E(H)` with `G - e ≅ H - φ(e)` for every edge `e` of `G`. -/
def EdgeHypomorphic (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nat.card V = Nat.card W ∧
    ∃ φ : G.edgeSet ≃ H.edgeSet, ∀ e : G.edgeSet,
      Nonempty (G.deleteEdges {e.1} ≃g H.deleteEdges {(φ e).1})

/-- `G` is *edge-reconstructible*: every graph edge-hypomorphic to `G` is isomorphic to `G`. -/
def EdgeReconstructible (G : SimpleGraph V) : Prop :=
  ∀ (W : Type u) (H : SimpleGraph W), EdgeHypomorphic G H → Nonempty (G ≃g H)

/-- Number of bijections `σ : V ≃ U` sending every element of `B` to an edge of `X`. -/
noncomputable def cnt [Fintype V] [Fintype U] (B : Finset (Sym2 V)) (X : SimpleGraph U) : ℕ :=
  (univ.filter fun σ : V ≃ U => ∀ e ∈ B, Sym2.map σ e ∈ X.edgeSet).card

/-- The set of elements of `E` that `σ` sends to edges of `X`. -/
noncomputable def S [Fintype V] [Fintype U] (E : Finset (Sym2 V)) (X : SimpleGraph U)
    (σ : V ≃ U) : Finset (Sym2 V) :=
  E.filter fun e => Sym2.map σ e ∈ X.edgeSet

lemma cnt_iso [Fintype V] [Fintype U] [Fintype W] (B : Finset (Sym2 V))
    {X : SimpleGraph U} {Y : SimpleGraph W} (ι : X ≃g Y) : cnt B X = cnt B Y := by
  unfold cnt
  refine Finset.card_equiv (Equiv.equivCongr (Equiv.refl V) ι.toEquiv) ?_
  intro σ
  simp only [mem_filter, mem_univ, true_and]
  refine forall₂_congr fun e _ => ?_
  have : Sym2.map (⇑((Equiv.equivCongr (Equiv.refl V) ι.toEquiv) σ)) e
      = Sym2.map ι (Sym2.map σ e) := by
    rw [Sym2.map_map]; rfl
  rw [this, ι.map_mem_edgeSet_iff]

/-- Kelly's lemma (counting form). -/
lemma kelly [Fintype V] [Fintype U] (B : Finset (Sym2 V)) (X : SimpleGraph U) :
    cnt B X * (Fintype.card X.edgeSet - B.card)
      = ∑ f : X.edgeSet, cnt B (X.deleteEdges {f.1}) := by
  set EX : Finset (Sym2 U) := univ.filter (· ∈ X.edgeSet) with hEX
  have hmem : ∀ x, x ∈ EX ↔ x ∈ X.edgeSet := fun x => by simp [hEX]
  have hcard : Fintype.card X.edgeSet = EX.card := Fintype.card_of_subtype EX hmem
  have claim : ∀ σ : V ≃ U,
      (EX.filter fun f => ∀ e ∈ B, Sym2.map σ e ∈ (X.deleteEdges {f}).edgeSet).card
        = if (∀ e ∈ B, Sym2.map σ e ∈ X.edgeSet) then EX.card - B.card else 0 := by
    intro σ
    by_cases hP : ∀ e ∈ B, Sym2.map σ e ∈ X.edgeSet
    · rw [if_pos hP]
      have h1 : (EX.filter fun f => ∀ e ∈ B, Sym2.map σ e ∈ (X.deleteEdges {f}).edgeSet)
          = EX \ B.image (Sym2.map σ) := by
        ext f
        simp only [mem_filter, mem_sdiff, mem_image, SimpleGraph.edgeSet_deleteEdges,
          Set.mem_diff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hf, h⟩
          exact ⟨hf, fun ⟨e, he, hef⟩ => (h e he).2 hef⟩
        · rintro ⟨hf, h⟩
          exact ⟨hf, fun e he => ⟨hP e he, fun hef => h ⟨e, he, hef⟩⟩⟩
      have hsub : B.image (Sym2.map σ) ⊆ EX := by
        intro f hf
        obtain ⟨e, he, rfl⟩ := mem_image.1 hf
        exact (hmem _).2 (hP e he)
      rw [h1, card_sdiff_of_subset hsub,
        card_image_of_injective _ (Sym2.map.injective σ.injective)]
    · rw [if_neg hP]
      rw [card_eq_zero, filter_eq_empty_iff]
      intro f _ h
      apply hP
      intro e he
      have := h e he
      rw [SimpleGraph.edgeSet_deleteEdges] at this
      exact this.1
  calc cnt B X * (Fintype.card X.edgeSet - B.card)
      = ∑ _σ ∈ univ.filter (fun σ : V ≃ U => ∀ e ∈ B, Sym2.map σ e ∈ X.edgeSet),
          (EX.card - B.card) := by
        rw [sum_const, smul_eq_mul, hcard]; rfl
    _ = ∑ σ : V ≃ U, if (∀ e ∈ B, Sym2.map σ e ∈ X.edgeSet) then EX.card - B.card else 0 :=
        sum_filter _ _
    _ = ∑ σ : V ≃ U,
          (EX.filter fun f => ∀ e ∈ B, Sym2.map σ e ∈ (X.deleteEdges {f}).edgeSet).card :=
        sum_congr rfl fun σ _ => (claim σ).symm
    _ = ∑ σ : V ≃ U, ∑ f ∈ EX,
          if (∀ e ∈ B, Sym2.map σ e ∈ (X.deleteEdges {f}).edgeSet) then 1 else 0 := by
        simp only [card_filter]
    _ = ∑ f ∈ EX, ∑ σ : V ≃ U,
          if (∀ e ∈ B, Sym2.map σ e ∈ (X.deleteEdges {f}).edgeSet) then 1 else 0 := sum_comm
    _ = ∑ f ∈ EX, cnt B (X.deleteEdges {f}) :=
        sum_congr rfl fun f _ => by
          rw [cnt, card_filter]
          refine sum_congr rfl fun σ _ => ?_
          congr
    _ = ∑ f : X.edgeSet, cnt B (X.deleteEdges {f.1}) :=
        Finset.sum_subtype EX hmem fun f => cnt B (X.deleteEdges {f})

/-- Inclusion–exclusion: the number of `σ` whose "hit set" is exactly `A`. -/
lemma mobius [Fintype V] [Fintype U] (E A : Finset (Sym2 V)) (hA : A ⊆ E) (X : SimpleGraph U) :
    ∑ T ∈ (E \ A).powerset, (-1 : ℤ) ^ T.card * (cnt (A ∪ T) X : ℤ)
      = ((univ.filter fun σ : V ≃ U => S E X σ = A).card : ℤ) := by
  have key : ∀ σ : V ≃ U,
      ∑ T ∈ (E \ A).powerset,
        (-1 : ℤ) ^ T.card * (if ∀ e ∈ A ∪ T, Sym2.map σ e ∈ X.edgeSet then 1 else 0)
      = if S E X σ = A then 1 else 0 := by
    intro σ
    by_cases hA' : ∀ e ∈ A, Sym2.map σ e ∈ X.edgeSet
    · have hAS : A ⊆ S E X σ := fun e he => mem_filter.2 ⟨hA he, hA' e he⟩
      have h1 : ∀ T ∈ (E \ A).powerset,
          (-1 : ℤ) ^ T.card * (if ∀ e ∈ A ∪ T, Sym2.map σ e ∈ X.edgeSet then 1 else 0)
            = if T ⊆ S E X σ \ A then (-1 : ℤ) ^ T.card else 0 := by
        intro T hT
        rw [mem_powerset] at hT
        have hiff : (∀ e ∈ A ∪ T, Sym2.map σ e ∈ X.edgeSet) ↔ T ⊆ S E X σ \ A := by
          constructor
          · intro h e he
            have h' := hT he
            rw [mem_sdiff] at h' ⊢
            exact ⟨mem_filter.2 ⟨h'.1, h e (mem_union_right _ he)⟩, h'.2⟩
          · intro h e he
            rcases mem_union.1 he with he | he
            · exact hA' e he
            · exact (mem_filter.1 (mem_sdiff.1 (h he)).1).2
        by_cases hT' : T ⊆ S E X σ \ A
        · rw [if_pos hT', if_pos (hiff.2 hT'), mul_one]
        · rw [if_neg hT', if_neg (fun h => hT' (hiff.1 h)), mul_zero]
      rw [sum_congr rfl h1, ← sum_filter]
      have h2 : (E \ A).powerset.filter (fun T => T ⊆ S E X σ \ A)
          = (S E X σ \ A).powerset := by
        ext T
        simp only [mem_filter, mem_powerset]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨h.trans (sdiff_subset_sdiff (filter_subset _ _) (le_refl A)), h⟩
      rw [h2, sum_powerset_neg_one_pow_card]
      have h3 : S E X σ \ A = ∅ ↔ S E X σ = A := by
        rw [sdiff_eq_empty_iff_subset]
        exact ⟨fun h => Subset.antisymm h hAS, fun h => h.le⟩
      by_cases h4 : S E X σ = A
      · rw [if_pos h4, if_pos (h3.2 h4)]
      · rw [if_neg h4, if_neg (fun h => h4 (h3.1 h))]
    · have hne : S E X σ ≠ A := by
        intro h
        apply hA'
        intro e he
        rw [← h] at he
        exact (mem_filter.1 he).2
      rw [if_neg hne]
      apply sum_eq_zero
      intro T _
      rw [if_neg, mul_zero]
      intro h
      exact hA' fun e he => h e (mem_union_left _ he)
  unfold cnt
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => key σ

/-- A bijection sending all edges of `G` to edges of `H`, where `G` and `H` have the same
number of edges, is an isomorphism. -/
lemma iso_of_map_edges [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hcard : Fintype.card H.edgeSet = Fintype.card G.edgeSet) (σ : V ≃ W)
    (hσ : ∀ e ∈ G.edgeSet, Sym2.map σ e ∈ H.edgeSet) : Nonempty (G ≃g H) := by
  set E : Finset (Sym2 V) := univ.filter (· ∈ G.edgeSet) with hE
  set EH : Finset (Sym2 W) := univ.filter (· ∈ H.edgeSet) with hEH
  have hmemE : ∀ x, x ∈ E ↔ x ∈ G.edgeSet := fun x => by simp [hE]
  have hmemEH : ∀ x, x ∈ EH ↔ x ∈ H.edgeSet := fun x => by simp [hEH]
  have hinj : Function.Injective (Sym2.map σ) := Sym2.map.injective σ.injective
  have himg : E.image (Sym2.map σ) = EH := by
    apply eq_of_subset_of_card_le
    · intro f hf
      obtain ⟨e, he, rfl⟩ := mem_image.1 hf
      exact (hmemEH _).2 (hσ e ((hmemE e).1 he))
    · rw [card_image_of_injective _ hinj, ← Fintype.card_of_subtype E hmemE,
        ← Fintype.card_of_subtype EH hmemEH, hcard]
  refine ⟨{ toEquiv := σ, map_rel_iff' := ?_ }⟩
  intro a b
  constructor
  · intro h
    have h' : s(σ a, σ b) ∈ EH := (hmemEH _).2 ((SimpleGraph.mem_edgeSet H).2 h)
    rw [← himg] at h'
    obtain ⟨e, he, hee⟩ := mem_image.1 h'
    have : e = s(a, b) := hinj (by rw [hee, Sym2.map_mk])
    rw [this] at he
    exact (SimpleGraph.mem_edgeSet G).1 ((hmemE _).1 he)
  · intro h
    have := hσ s(a, b) ((SimpleGraph.mem_edgeSet G).2 h)
    rw [Sym2.map_mk] at this
    exact (SimpleGraph.mem_edgeSet H).1 this

/-- Müller's counting bound: non-isomorphic edge-hypomorphic graphs have `2 ^ m ≤ 2 * n!`. -/
lemma core [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (φ : G.edgeSet ≃ H.edgeSet)
    (hφ : ∀ e : G.edgeSet, Nonempty (G.deleteEdges {e.1} ≃g H.deleteEdges {(φ e).1}))
    (hno : ¬ Nonempty (G ≃g H)) :
    2 ^ Fintype.card G.edgeSet ≤ 2 * (Fintype.card V).factorial := by
  set E : Finset (Sym2 V) := univ.filter (· ∈ G.edgeSet) with hE
  have hmemE : ∀ x, x ∈ E ↔ x ∈ G.edgeSet := fun x => by simp [hE]
  have hEcard : Fintype.card G.edgeSet = E.card := Fintype.card_of_subtype E hmemE
  have hcard : Fintype.card H.edgeSet = Fintype.card G.edgeSet := Fintype.card_congr φ.symm
  -- Kelly: counts agree below the top level
  have kelly_eq : ∀ B : Finset (Sym2 V), B.card < E.card →
      cnt (U := V) B G = cnt (U := W) B H := by
    intro B hB
    have h1 := kelly (U := V) B G
    have h2 := kelly (U := W) B H
    have hsum : ∑ f : G.edgeSet, cnt (U := V) B (G.deleteEdges {f.1})
        = ∑ f : H.edgeSet, cnt (U := W) B (H.deleteEdges {f.1}) :=
      Fintype.sum_equiv φ _ _ fun e => cnt_iso B (hφ e).some
    rw [hcard] at h2
    rw [← hsum, ← h1] at h2
    have hpos : 0 < Fintype.card G.edgeSet - B.card := by
      rw [hEcard]; exact Nat.sub_pos_of_lt hB
    exact (Nat.eq_of_mul_eq_mul_right hpos h2).symm
  -- top level
  have hG : 0 < cnt (U := V) E G := by
    unfold cnt
    rw [card_pos]
    refine ⟨Equiv.refl V, mem_filter.2 ⟨mem_univ _, fun e he => ?_⟩⟩
    have : Sym2.map (⇑(Equiv.refl V)) e = e := by
      rw [Equiv.coe_refl, Sym2.map_id]; rfl
    rw [this]
    exact (hmemE e).1 he
  have hH : cnt (U := W) E H = 0 := by
    unfold cnt
    rw [card_eq_zero, filter_eq_empty_iff]
    intro σ _ hσ
    exact hno (iso_of_map_edges G H hcard σ fun e he => hσ e ((hmemE e).2 he))
  -- every subset of `E` is a hit set for `G` or for `H`
  have hcover : E.powerset ⊆
      (univ.image fun σ : V ≃ V => S E G σ) ∪ (univ.image fun σ : V ≃ W => S E H σ) := by
    intro A hA
    rw [mem_powerset] at hA
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have e1 : (univ.filter fun σ : V ≃ V => S E G σ = A) = ∅ := by
      rw [filter_eq_empty_iff]
      intro σ _ h
      exact hc1 (mem_image.2 ⟨σ, mem_univ _, h⟩)
    have e2 : (univ.filter fun σ : V ≃ W => S E H σ = A) = ∅ := by
      rw [filter_eq_empty_iff]
      intro σ _ h
      exact hc2 (mem_image.2 ⟨σ, mem_univ _, h⟩)
    have mG := mobius (U := V) E A hA G
    have mH := mobius (U := W) E A hA H
    rw [e1, card_empty, Nat.cast_zero] at mG
    rw [e2, card_empty, Nat.cast_zero] at mH
    have hdiff : ∑ T ∈ (E \ A).powerset,
        (-1 : ℤ) ^ T.card * ((cnt (U := V) (A ∪ T) G : ℤ) - (cnt (U := W) (A ∪ T) H : ℤ))
          = 0 := by
      simp only [mul_sub, sum_sub_distrib, mG, mH, sub_zero]
    rw [sum_eq_single (E \ A)] at hdiff
    · rw [union_sdiff_of_subset hA, hH, Nat.cast_zero, sub_zero] at hdiff
      rcases mul_eq_zero.1 hdiff with h | h
      · exact absurd h (pow_ne_zero _ (by norm_num))
      · exact absurd (Nat.cast_eq_zero.1 h) hG.ne'
    · intro T hT hne
      rw [mem_powerset] at hT
      have hlt : (A ∪ T).card < E.card := by
        apply card_lt_card
        refine ⟨union_subset hA (hT.trans sdiff_subset), fun hsub => hne ?_⟩
        apply Subset.antisymm hT
        intro e he
        rw [mem_sdiff] at he
        rcases mem_union.1 (hsub he.1) with h | h
        · exact absurd h he.2
        · exact h
      rw [kelly_eq _ hlt, sub_self, mul_zero]
    · intro h
      exact absurd (mem_powerset.2 (Subset.refl _)) h
  have hWle : Fintype.card (V ≃ W) ≤ (Fintype.card V).factorial := by
    by_cases hne : Nonempty (V ≃ W)
    · exact (Fintype.card_equiv hne.some).le
    · rw [not_nonempty_iff] at hne
      rw [Fintype.card_eq_zero]
      exact Nat.zero_le _
  have hVeq : Fintype.card (V ≃ V) = (Fintype.card V).factorial :=
    Fintype.card_equiv (Equiv.refl V)
  calc 2 ^ Fintype.card G.edgeSet = E.powerset.card := by rw [card_powerset, hEcard]
    _ ≤ ((univ.image fun σ : V ≃ V => S E G σ) ∪
          (univ.image fun σ : V ≃ W => S E H σ)).card := card_le_card hcover
    _ ≤ (univ.image fun σ : V ≃ V => S E G σ).card +
          (univ.image fun σ : V ≃ W => S E H σ).card := card_union_le _ _
    _ ≤ Fintype.card (V ≃ V) + Fintype.card (V ≃ W) :=
        Nat.add_le_add card_image_le card_image_le
    _ ≤ 2 * (Fintype.card V).factorial := by rw [hVeq]; omega

lemma two_mul_factorial_lt_pow (n : ℕ) (hn : 3 ≤ n) : 2 * n.factorial < n ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    calc 2 * (k + 1).factorial = (k + 1) * (2 * k.factorial) := by
          rw [Nat.factorial_succ]; ring
      _ < (k + 1) * k ^ k := Nat.mul_lt_mul_of_pos_left ih (Nat.succ_pos k)
      _ ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ h1
      _ = (k + 1) ^ (k + 1) := by ring

/-- **Müller's edge-reconstruction theorem** (universe-polymorphic form): if `G` has `n ≥ 4`
vertices and `m` edges with `n ^ n ≤ 2 ^ m`, then any graph `H` edge-hypomorphic to `G` is
isomorphic to `G`. -/
theorem muller_edge_reconstruction' {V : Type u} {W : Type w} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hn : 4 ≤ Fintype.card V)
    (hm : Fintype.card V ^ Fintype.card V ≤ 2 ^ G.edgeSet.ncard)
    (hGH : EdgeHypomorphic G H) : Nonempty (G ≃g H) := by
  obtain ⟨-, φ, hφ⟩ := hGH
  by_contra hno
  have hncard : G.edgeSet.ncard = Fintype.card G.edgeSet := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hncard] at hm
  have hlt := two_mul_factorial_lt_pow (Fintype.card V) (by omega)
  -- there is at least one edge
  have hne : Nonempty G.edgeSet := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    rw [Fintype.card_eq_zero_iff.2 hemp, pow_zero] at hm
    have : Fintype.card V ≤ Fintype.card V ^ Fintype.card V :=
      Nat.le_self_pow (by omega) _
    omega
  obtain ⟨e⟩ := hne
  have : Fintype W := Fintype.ofEquiv V (hφ e).some.toEquiv
  have := core G H φ hφ hno
  omega

/-- **Müller's edge-reconstruction theorem**: a graph on `n ≥ 4` vertices with `m` edges and
`2 ^ m ≥ n ^ n` is edge-reconstructible. -/
theorem muller_edge_reconstruction {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hn : 4 ≤ Fintype.card V)
    (hm : Fintype.card V ^ Fintype.card V ≤ 2 ^ G.edgeSet.ncard) :
    EdgeReconstructible G :=
  fun _ H hGH => muller_edge_reconstruction' G H hn hm hGH

end Research

#print axioms Research.muller_edge_reconstruction
#print axioms Research.muller_edge_reconstruction'
