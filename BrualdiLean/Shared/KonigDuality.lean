/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import Mathlib.Combinatorics.Hall.Basic

/-!
# König duality for finite bipartite relations

This file gives a relation-level form of König's theorem for two finite
vertex sets.  A matching is represented by a finite domain together with an
injective mate function.  A cover is a pair of finite sets, one on each side.

The hard direction is proved from the deficiency form of Hall's theorem.  If
no cover of size at most `k` exists, augment the right side by
`A.card - (k + 1)` dummy vertices.  Every subset of the left side satisfies
Hall's condition, so there is a matching saturating the left side in the
augmented graph.  At most the number of dummy vertices can be matched to
dummies, leaving a genuine matching of size at least `k + 1`.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

namespace Brualdi.KonigDuality

universe u v

variable {L : Type u} {R : Type v} [DecidableEq L] [DecidableEq R]

/-- The right neighborhood in `B` of a finite set of left vertices. -/
def neighborFinset (rel : L → R → Prop) [DecidableRel rel]
    (S : Finset L) (B : Finset R) : Finset R :=
  B.filter fun r ↦ ∃ l ∈ S, rel l r

/-- A matching of the relation restricted to `A × B`.

The matched left vertices are `I`; `mate` gives their distinct partners.
Values of `mate` outside `I` are irrelevant. -/
def IsMatchingOn (rel : L → R → Prop) (A : Finset L) (B : Finset R)
    (I : Finset {l // l ∈ A}) (mate : {l // l ∈ A} → R) : Prop :=
  Set.InjOn mate I ∧ ∀ l ∈ I, mate l ∈ B ∧ rel l.1 (mate l)

/-- Every matching in the relation restricted to `A × B` has size at most `k`. -/
def MatchingBound (rel : L → R → Prop) (A : Finset L) (B : Finset R)
    (k : ℕ) : Prop :=
  ∀ I mate, IsMatchingOn rel A B I mate → I.card ≤ k

/-- A vertex cover of the relation restricted to `A × B`. -/
def IsVertexCoverOn (rel : L → R → Prop) (A : Finset L) (B : Finset R)
    (CL : Finset L) (CR : Finset R) : Prop :=
  CL ⊆ A ∧ CR ⊆ B ∧
    ∀ l ∈ A, ∀ r ∈ B, rel l r → l ∈ CL ∨ r ∈ CR

theorem neighborFinset_subset (rel : L → R → Prop) [DecidableRel rel]
    (S : Finset L) (B : Finset R) :
    neighborFinset rel S B ⊆ B := by
  intro r hr
  exact (Finset.mem_filter.mp hr).1

/-- The complement of `S` on the left, together with the neighborhood of
`S` on the right, is a vertex cover. -/
theorem complement_union_neighbor_isVertexCover
    (rel : L → R → Prop) [DecidableRel rel]
    (A S : Finset L) (B : Finset R) :
    IsVertexCoverOn rel A B (A \ S) (neighborFinset rel S B) := by
  refine ⟨Finset.sdiff_subset, neighborFinset_subset rel S B, ?_⟩
  intro l hlA r hrB hlr
  by_cases hlS : l ∈ S
  · exact Or.inr (Finset.mem_filter.mpr ⟨hrB, l, hlS, hlr⟩)
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨hlA, hlS⟩)

/-! ## Weak duality -/

/-- Every matching has size at most every vertex cover. -/
theorem matchingBound_of_isVertexCoverOn
    (rel : L → R → Prop) (A : Finset L) (B : Finset R)
    (CL : Finset L) (CR : Finset R)
    (hcover : IsVertexCoverOn rel A B CL CR) :
    MatchingBound rel A B (CL.card + CR.card) := by
  classical
  intro I mate hmatching
  let IL : Finset {l // l ∈ A} := I.filter fun l ↦ l.1 ∈ CL
  let IR : Finset {l // l ∈ A} := I.filter fun l ↦ l.1 ∉ CL
  have hIL : IL.card ≤ CL.card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro l hl
      exact (Finset.mem_filter.mp hl).2
    · exact Subtype.val_injective.injOn
  have hIR : IR.card ≤ CR.card := by
    apply Finset.card_le_card_of_injOn mate
    · intro l hl
      have hlI : l ∈ I := (Finset.mem_filter.mp hl).1
      have hlCL : l.1 ∉ CL := (Finset.mem_filter.mp hl).2
      have hm := hmatching.2 l hlI
      exact (hcover.2.2 l.1 l.2 (mate l) hm.1 hm.2).resolve_left hlCL
    · exact hmatching.1.mono (by
        intro l hl
        exact (Finset.mem_filter.mp hl).1)
  have hpartition : IL.card + IR.card = I.card := by
    simpa [IL, IR] using
      (Finset.card_filter_add_card_filter_not
        (s := I) (fun l ↦ l.1 ∈ CL))
  omega

/-! ## The hard direction -/

/-- König's theorem, in the direction used by the realization-graph
argument: a uniform upper bound on matching size supplies a vertex cover of
the same size.

The proof uses Hall with dummy right vertices, i.e. the deficiency proof of
König duality. -/
theorem exists_isVertexCoverOn_card_le_of_matchingBound
    (rel : L → R → Prop) [DecidableRel rel]
    (A : Finset L) (B : Finset R) (k : ℕ)
    (hmatch : MatchingBound rel A B k) :
    ∃ CL CR, IsVertexCoverOn rel A B CL CR ∧ CL.card + CR.card ≤ k := by
  classical
  by_cases hkA : A.card ≤ k
  · refine ⟨A, ∅, ⟨Finset.Subset.rfl, ?_, ?_⟩, ?_⟩
    · intro r hr
      simp at hr
    · intro l hlA r _ _
      exact Or.inl hlA
    · simpa using hkA
  have hklt : k < A.card := Nat.lt_of_not_ge hkA
  let d := A.card - (k + 1)
  have hAcard : A.card = d + (k + 1) := by
    dsimp [d]
    omega
  by_contra hcover
  have hlarge : ∀ S : Finset L, S ⊆ A →
      k < (A \ S).card + (neighborFinset rel S B).card := by
    intro S hS
    apply Nat.lt_of_not_ge
    intro hle
    exact hcover ⟨A \ S, neighborFinset rel S B,
      complement_union_neighbor_isVertexCover rel A S B, hle⟩
  let dummy : Finset (R ⊕ Fin d) :=
    Finset.univ.map Function.Embedding.inr
  let realNeighbors (l : {x // x ∈ A}) : Finset (R ⊕ Fin d) :=
    (B.filter fun r ↦ rel l.1 r).map Function.Embedding.inl
  let augmentedNeighbors (l : {x // x ∈ A}) : Finset (R ⊕ Fin d) :=
    realNeighbors l ∪ dummy
  have hHall : ∀ X : Finset {x // x ∈ A},
      X.card ≤ (X.biUnion augmentedNeighbors).card := by
    intro X
    by_cases hX : X = ∅
    · simp [hX]
    let S : Finset L := X.image Subtype.val
    let N : Finset R := neighborFinset rel S B
    have hSsub : S ⊆ A := by
      intro l hlS
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hlS
      exact x.2
    have hScard : S.card = X.card := by
      exact Finset.card_image_of_injective X Subtype.val_injective
    have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
    have hbi : X.biUnion augmentedNeighbors =
        N.map Function.Embedding.inl ∪ dummy := by
      ext z
      rcases z with r | j
      · simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro ⟨x, hxX, hxAug⟩
          change Sum.inl r ∈ realNeighbors x ∪ dummy at hxAug
          rw [Finset.mem_union] at hxAug
          rcases hxAug with hxReal | hxDummy
          · left
            have hrFilter : r ∈ B.filter fun q ↦ rel x.1 q := by
              simpa [realNeighbors] using hxReal
            have hxS : x.1 ∈ S := Finset.mem_image.mpr ⟨x, hxX, rfl⟩
            refine ⟨r, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hrFilter).1,
              x.1, hxS, (Finset.mem_filter.mp hrFilter).2⟩
          · exfalso
            simpa [dummy] using hxDummy
        · rintro (⟨q, hqN, hqr⟩ | hrDummy)
          · have hq : q = r := by simpa using hqr
            subst q
            obtain ⟨hrB, l, hlS, hlr⟩ := Finset.mem_filter.mp hqN
            obtain ⟨x, hxX, hxl⟩ := Finset.mem_image.mp hlS
            subst l
            refine ⟨x, hxX, ?_⟩
            change Sum.inl r ∈ realNeighbors x ∪ dummy
            apply Finset.mem_union_left
            exact Finset.mem_map.mpr ⟨r, Finset.mem_filter.mpr ⟨hrB, hlr⟩, rfl⟩
          · exfalso
            simpa [dummy] using hrDummy
      · simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_map]
        constructor
        · rintro ⟨x, hxX, hxAug⟩
          change Sum.inr j ∈ realNeighbors x ∪ dummy at hxAug
          rw [Finset.mem_union] at hxAug
          rcases hxAug with hxReal | hxDummy
          · exfalso
            simpa [realNeighbors] using hxReal
          · right
            simpa [dummy] using hxDummy
        · rintro (hjReal | hjDummy)
          · exfalso
            simpa using hjReal
          · obtain ⟨x, hxX⟩ := hXne
            refine ⟨x, hxX, ?_⟩
            change Sum.inr j ∈ realNeighbors x ∪ dummy
            apply Finset.mem_union_right
            simpa [dummy] using hjDummy
    have hbiCard : (X.biUnion augmentedNeighbors).card = N.card + d := by
      rw [hbi, Finset.card_union_of_disjoint]
      · simp [dummy]
      · refine Finset.disjoint_left.mpr ?_
        intro z hzReal hzDummy
        rcases z with r | j
        · simpa [dummy] using hzDummy
        · simpa using hzReal
    have hSlarge := hlarge S hSsub
    have hSdiff : (A \ S).card = A.card - S.card :=
      Finset.card_sdiff_of_subset hSsub
    change k < (A \ S).card + N.card at hSlarge
    rw [hSdiff, hScard] at hSlarge
    have hXleA : X.card ≤ A.card := by
      rw [← hScard]
      exact Finset.card_le_card hSsub
    have hdecomp : A.card - X.card + X.card = A.card :=
      Nat.sub_add_cancel hXleA
    rw [hbiCard]
    omega
  obtain ⟨f, hfInjective, hfMem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective augmentedNeighbors).mp hHall
  let realDomain : Finset {x // x ∈ A} :=
    Finset.univ.filter fun l ↦ ∃ r : R, f l = Sum.inl r
  let dummyDomain : Finset {x // x ∈ A} :=
    Finset.univ.filter fun l ↦ ∃ j : Fin d, f l = Sum.inr j
  have hpartition : realDomain ∪ dummyDomain = Finset.univ := by
    ext l
    rcases hfl : f l with r | j
    · simp [realDomain, dummyDomain, hfl]
    · simp [realDomain, dummyDomain, hfl]
  have hdisjoint : Disjoint realDomain dummyDomain := by
    refine Finset.disjoint_left.mpr ?_
    intro l hlReal hlDummy
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hlReal).2
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hlDummy).2
    rw [hr] at hj
    exact Sum.inl_ne_inr hj
  have hDummyCard : dummyDomain.card ≤ d := by
    let dummyMate : {l // l ∈ dummyDomain} → Fin d := fun l ↦
      Classical.choose (Finset.mem_filter.mp l.2).2
    have hDummySpec : ∀ l : {l // l ∈ dummyDomain},
        f l.1 = Sum.inr (dummyMate l) := by
      intro l
      exact Classical.choose_spec (Finset.mem_filter.mp l.2).2
    have hDummyInj : Function.Injective dummyMate := by
      intro l l' hEq
      apply Subtype.ext
      apply hfInjective
      rw [hDummySpec l, hDummySpec l', hEq]
    simpa using Fintype.card_le_of_injective dummyMate hDummyInj
  have hcardPartition : realDomain.card + dummyDomain.card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisjoint, hpartition,
      Finset.card_univ, Fintype.card_coe]
  have hRealCard : k + 1 ≤ realDomain.card := by
    omega
  let realMate : {l // l ∈ realDomain} → R := fun l ↦
    Classical.choose (Finset.mem_filter.mp l.2).2
  have hRealSpec : ∀ l : {l // l ∈ realDomain},
      f l.1 = Sum.inl (realMate l) := by
    intro l
    exact Classical.choose_spec (Finset.mem_filter.mp l.2).2
  have hRealMateInj : Function.Injective realMate := by
    intro l l' hEq
    apply Subtype.ext
    apply hfInjective
    rw [hRealSpec l, hRealSpec l', hEq]
  have hRealMateMem : ∀ l : {l // l ∈ realDomain},
      realMate l ∈ B ∧ rel l.1.1 (realMate l) := by
    intro l
    have hfl := hfMem l.1
    rw [hRealSpec l] at hfl
    simpa [augmentedNeighbors, realNeighbors, dummy] using hfl
  have hRnonempty : Nonempty R := by
    have hRealNonempty : realDomain.Nonempty := by
      apply Finset.card_pos.mp
      omega
    obtain ⟨l, hl⟩ := hRealNonempty
    exact ⟨realMate ⟨l, hl⟩⟩
  let mate : {l // l ∈ A} → R := fun l ↦
    if hl : l ∈ realDomain then realMate ⟨l, hl⟩ else Classical.choice hRnonempty
  have hMateEq : ∀ l (hl : l ∈ realDomain), mate l = realMate ⟨l, hl⟩ := by
    intro l hl
    simp [mate, hl]
  have hIMatching : IsMatchingOn rel A B realDomain mate := by
    refine ⟨?_, ?_⟩
    · intro l hl l' hl' hEq
      have hEq' : realMate ⟨l, hl⟩ = realMate ⟨l', hl'⟩ := by
        simpa [hMateEq l hl, hMateEq l' hl'] using hEq
      exact congrArg Subtype.val (hRealMateInj hEq')
    · intro l hl
      simpa [hMateEq l hl] using hRealMateMem ⟨l, hl⟩
  have := hmatch realDomain mate hIMatching
  omega

/-- Bounded form of König duality: the matching number is at most `k` if and
only if there is a vertex cover of size at most `k`. -/
theorem matchingBound_iff_exists_isVertexCoverOn_card_le
    (rel : L → R → Prop) [DecidableRel rel]
    (A : Finset L) (B : Finset R) (k : ℕ) :
    MatchingBound rel A B k ↔
      ∃ CL CR, IsVertexCoverOn rel A B CL CR ∧ CL.card + CR.card ≤ k := by
  constructor
  · exact exists_isVertexCoverOn_card_le_of_matchingBound rel A B k
  · rintro ⟨CL, CR, hcover, hcard⟩
    intro I mate hmatching
    exact (matchingBound_of_isVertexCoverOn rel A B CL CR hcover I mate hmatching).trans hcard

#print axioms matchingBound_of_isVertexCoverOn
#print axioms exists_isVertexCoverOn_card_le_of_matchingBound
#print axioms matchingBound_iff_exists_isVertexCoverOn_card_le

end Brualdi.KonigDuality
