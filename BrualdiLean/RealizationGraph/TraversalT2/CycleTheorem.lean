/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.Boundary
import BrualdiLean.RealizationGraph.TraversalT2.PlanarObstructionTransport
import BrualdiLean.RealizationGraph.TraversalT2.PlanarRowEndpoints
import Mathlib.Tactic

/-! # Traversal T2: the cycle theorem from the endpoint theorem

This is the deliberately short derivation of Theorem 1.1 from Theorem 1.2.
It is different from the constructive perimeter-cycle and splice proof in
Section 3 of the paper.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- A spanning path whose distinct ends are joined by a closing edge.

`SpanningPathOrder` says that `order` is a simple listing of exactly the
computed vertex set.  The extra adjacency closes that listing, and the
length guard excludes a doubled edge, so this is precisely a Hamilton cycle.
-/
def HasHamiltonCycle (layer : BoundedCompositionLayer) : Prop :=
  ∃ start finish : Vertex,
    ∃ order : List Vertex,
      layer.Adjacent start finish ∧
      layer.SpanningPathOrder start finish order ∧
      3 ≤ order.length

/-- A positive proper layer in at least three displayed coordinates has at
least three vertices.  We reserve one unit in three positive coordinates,
fill the residual box, and add the reserved unit back in three different
ways.  At complementary rank the same construction is transported through
global complement. -/
theorem vertices_length_at_least_three
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension) :
    3 ≤ layer.vertices.length := by
  have exists_bounded_word :
      ∀ (capacities : List Nat) (rank : Nat),
        rank ≤ capacities.sum →
        ∃ word : List Nat,
          List.Forall₂ (· ≤ ·) word capacities ∧ word.sum = rank := by
    intro capacities
    induction capacities with
    | nil =>
        intro rank hrank
        have hrankZero : rank = 0 := by
          simpa using hrank
        subst rank
        exact ⟨[], by simp⟩
    | cons capacity capacities ih =>
        intro rank hrank
        let head := min capacity rank
        have hheadCapacity : head ≤ capacity := min_le_left _ _
        have hheadRank : head ≤ rank := min_le_right _ _
        have hremaining : rank - head ≤ capacities.sum := by
          simp only [List.sum_cons] at hrank
          by_cases hsmall : rank ≤ capacity
          · simp [head, min_eq_right hsmall]
          · have hcapacityRank : capacity ≤ rank := by omega
            simp [head, min_eq_left hcapacityRank]
            omega
        rcases ih (rank - head) hremaining with
          ⟨tail, htailBounded, htailSum⟩
        refine ⟨head :: tail, List.Forall₂.cons hheadCapacity htailBounded, ?_⟩
        simp only [List.sum_cons, htailSum]
        omega
  have hthreeDistinctOfRoom :
      ∀ target : BoundedCompositionLayer,
        target.PositiveCapacities →
        3 ≤ target.dimension →
        0 < target.rank →
        target.rank + 2 ≤ target.totalCapacity →
        ∃ firstWord secondWord thirdWord : Vertex,
          target.IsVertex firstWord ∧
          target.IsVertex secondWord ∧
          target.IsVertex thirdWord ∧
          firstWord ≠ secondWord ∧
          firstWord ≠ thirdWord ∧
          secondWord ≠ thirdWord := by
    intro target htargetPositive htargetDimension htargetRank hroom
    obtain ⟨a, b, c, tail, hcapacities⟩ :
        ∃ a b c tail, target.capacities = a :: b :: c :: tail := by
      cases hfirst : target.capacities with
      | nil =>
          simp [dimension, hfirst] at htargetDimension
      | cons a rest =>
          cases hsecond : rest with
          | nil =>
              simp [dimension, hfirst, hsecond] at htargetDimension
          | cons b rest' =>
              cases hthird : rest' with
              | nil =>
                  simp [dimension, hfirst, hsecond, hthird] at htargetDimension
              | cons c tail =>
                  exact ⟨a, b, c, tail, rfl⟩
    have ha : 0 < a := by
      simpa [dimension, capacity, hcapacities] using
        htargetPositive ⟨0, by simp [dimension, hcapacities]⟩
    have hb : 0 < b := by
      simpa [dimension, capacity, hcapacities] using
        htargetPositive ⟨1, by simp [dimension, hcapacities]⟩
    have hc : 0 < c := by
      simpa [dimension, capacity, hcapacities] using
        htargetPositive ⟨2, by simp [dimension, hcapacities]⟩
    let reducedCapacities := (a - 1) :: (b - 1) :: (c - 1) :: tail
    have hreducedRank :
        target.rank - 1 ≤ reducedCapacities.sum := by
      simp only [reducedCapacities, List.sum_cons]
      simp only [totalCapacity, hcapacities, List.sum_cons] at hroom
      omega
    rcases exists_bounded_word reducedCapacities (target.rank - 1)
      hreducedRank with ⟨base, hbaseBounded, hbaseSum⟩
    change List.Forall₂ (· ≤ ·) base
      ((a - 1) :: (b - 1) :: (c - 1) :: tail) at hbaseBounded
    cases base with
    | nil => cases hbaseBounded
    | cons x rest =>
        cases rest with
        | nil =>
            cases hbaseBounded with
            | cons _ htailBounded => cases htailBounded
        | cons y rest' =>
            cases rest' with
            | nil =>
                cases hbaseBounded with
                | cons _ hbaseBounded =>
                    cases hbaseBounded with
                    | cons _ htailBounded => cases htailBounded
            | cons z wordTail =>
                have hx := (List.forall₂_cons.mp hbaseBounded).1
                have hbaseBounded := (List.forall₂_cons.mp hbaseBounded).2
                have hy := (List.forall₂_cons.mp hbaseBounded).1
                have hbaseBounded := (List.forall₂_cons.mp hbaseBounded).2
                have hz := (List.forall₂_cons.mp hbaseBounded).1
                have htailBounded := (List.forall₂_cons.mp hbaseBounded).2
                let firstWord := (x + 1) :: y :: z :: wordTail
                let secondWord := x :: (y + 1) :: z :: wordTail
                let thirdWord := x :: y :: (z + 1) :: wordTail
                have hfirstWord : target.IsVertex firstWord := by
                  rw [target.isVertex_iff_forall₂]
                  refine ⟨?_, ?_⟩
                  · rw [hcapacities]
                    exact List.Forall₂.cons (by omega)
                      (List.Forall₂.cons (by omega)
                        (List.Forall₂.cons (by omega) htailBounded))
                  · simp only [firstWord, List.sum_cons] at hbaseSum ⊢
                    omega
                have hsecondWord : target.IsVertex secondWord := by
                  rw [target.isVertex_iff_forall₂]
                  refine ⟨?_, ?_⟩
                  · rw [hcapacities]
                    exact List.Forall₂.cons (by omega)
                      (List.Forall₂.cons (by omega)
                        (List.Forall₂.cons (by omega) htailBounded))
                  · simp only [secondWord, List.sum_cons] at hbaseSum ⊢
                    omega
                have hthirdWord : target.IsVertex thirdWord := by
                  rw [target.isVertex_iff_forall₂]
                  refine ⟨?_, ?_⟩
                  · rw [hcapacities]
                    exact List.Forall₂.cons (by omega)
                      (List.Forall₂.cons (by omega)
                        (List.Forall₂.cons (by omega) htailBounded))
                  · simp only [thirdWord, List.sum_cons] at hbaseSum ⊢
                    omega
                have hfirstSecond : firstWord ≠ secondWord := by
                  simp [firstWord, secondWord]
                have hfirstThird : firstWord ≠ thirdWord := by
                  simp [firstWord, thirdWord]
                have hsecondThird : secondWord ≠ thirdWord := by
                  simp [secondWord, thirdWord]
                exact ⟨firstWord, secondWord, thirdWord,
                  hfirstWord, hsecondWord, hthirdWord,
                  hfirstSecond, hfirstThird, hsecondThird⟩
  have hthreeDistinct :
      ∃ firstWord secondWord thirdWord : Vertex,
        layer.IsVertex firstWord ∧
        layer.IsVertex secondWord ∧
        layer.IsVertex thirdWord ∧
        firstWord ≠ secondWord ∧
        firstWord ≠ thirdWord ∧
        secondWord ≠ thirdWord := by
    by_cases hroom : layer.rank + 2 ≤ layer.totalCapacity
    · exact hthreeDistinctOfRoom layer hpositive hdimension hproper.1 hroom
    · obtain ⟨a, b, c, tail, hcapacities⟩ :
          ∃ a b c tail, layer.capacities = a :: b :: c :: tail := by
        cases hfirst : layer.capacities with
        | nil =>
            simp [dimension, hfirst] at hdimension
        | cons a rest =>
            cases hsecond : rest with
            | nil =>
                simp [dimension, hfirst, hsecond] at hdimension
            | cons b rest' =>
                cases hthird : rest' with
                | nil =>
                    simp [dimension, hfirst, hsecond, hthird] at hdimension
                | cons c tail =>
                    exact ⟨a, b, c, tail, rfl⟩
      have ha : 0 < a := by
        simpa [dimension, capacity, hcapacities] using
          hpositive ⟨0, by simp [dimension, hcapacities]⟩
      have hb : 0 < b := by
        simpa [dimension, capacity, hcapacities] using
          hpositive ⟨1, by simp [dimension, hcapacities]⟩
      have hc : 0 < c := by
        simpa [dimension, capacity, hcapacities] using
          hpositive ⟨2, by simp [dimension, hcapacities]⟩
      have hrankTop :
          layer.rank + 1 = a + (b + (c + tail.sum)) := by
        have hproperUpper := hproper.2
        simp only [totalCapacity, hcapacities, List.sum_cons] at hroom hproperUpper
        omega
      have htailBounded : List.Forall₂ (· ≤ ·) tail tail :=
        List.forall₂_refl tail
      let firstWord := (a - 1) :: b :: c :: tail
      let secondWord := a :: (b - 1) :: c :: tail
      let thirdWord := a :: b :: (c - 1) :: tail
      have hfirstWord : layer.IsVertex firstWord := by
        rw [layer.isVertex_iff_forall₂]
        refine ⟨?_, ?_⟩
        · rw [hcapacities]
          exact List.Forall₂.cons (Nat.sub_le _ _)
            (List.Forall₂.cons (Nat.le_refl _)
              (List.Forall₂.cons (Nat.le_refl _) htailBounded))
        · simp only [firstWord, List.sum_cons]
          omega
      have hsecondWord : layer.IsVertex secondWord := by
        rw [layer.isVertex_iff_forall₂]
        refine ⟨?_, ?_⟩
        · rw [hcapacities]
          exact List.Forall₂.cons (Nat.le_refl _)
            (List.Forall₂.cons (Nat.sub_le _ _)
              (List.Forall₂.cons (Nat.le_refl _) htailBounded))
        · simp only [secondWord, List.sum_cons]
          omega
      have hthirdWord : layer.IsVertex thirdWord := by
        rw [layer.isVertex_iff_forall₂]
        refine ⟨?_, ?_⟩
        · rw [hcapacities]
          exact List.Forall₂.cons (Nat.le_refl _)
            (List.Forall₂.cons (Nat.le_refl _)
              (List.Forall₂.cons (Nat.sub_le _ _) htailBounded))
        · simp only [thirdWord, List.sum_cons]
          omega
      have hfirstSecond : firstWord ≠ secondWord := by
        intro hequal
        have hhead := congrArg List.head? hequal
        simp only [firstWord, secondWord, List.head?_cons,
          Option.some.injEq] at hhead
        omega
      have hfirstThird : firstWord ≠ thirdWord := by
        intro hequal
        have hhead := congrArg List.head? hequal
        simp only [firstWord, thirdWord, List.head?_cons,
          Option.some.injEq] at hhead
        omega
      have hsecondThird : secondWord ≠ thirdWord := by
        intro hequal
        have hcoordinate :=
          congrArg (fun word => word.getD 1 0) hequal
        simp only [secondWord, thirdWord, List.getD_cons_succ,
          List.getD_cons_zero] at hcoordinate
        omega
      exact ⟨firstWord, secondWord, thirdWord, hfirstWord, hsecondWord,
        hthirdWord, hfirstSecond, hfirstThird, hsecondThird⟩
  rcases hthreeDistinct with
    ⟨firstWord, secondWord, thirdWord, hfirstWord, hsecondWord,
      hthirdWord, hfirstSecond, hfirstThird, hsecondThird⟩
  have hsubset :
      ({firstWord, secondWord, thirdWord} : Finset Vertex) ⊆
        layer.vertices.toFinset := by
    intro word hword
    simp only [Finset.mem_insert, Finset.mem_singleton] at hword
    rcases hword with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr hfirstWord
    · exact List.mem_toFinset.mpr hsecondWord
    · exact List.mem_toFinset.mpr hthirdWord
  have hcard := Finset.card_le_card hsubset
  have hthreeCard :
      ({firstWord, secondWord, thirdWord} : Finset Vertex).card = 3 := by
    simp [hfirstSecond, hfirstThird, hsecondThird]
  rw [hthreeCard, List.toFinset_card_of_nodup layer.vertices_nodup] at hcard
  exact hcard

/-- Close a prescribed-endpoint spanning path with an edge.  In dimension
three the edge hypothesis rules out `BadStar`; in higher dimension the
dimension conjunct in the endpoint characterization is already false. -/
theorem hasHamiltonCycle_of_unified
    (huni : UnifiedCharacterizationStatement)
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension)
    (hedge : ∃ start finish : Vertex,
      layer.Adjacent start finish ∧
      start ≠ finish ∧
      (layer.dimension = 3 → ¬ layer.BadStar start finish)) :
    layer.HasHamiltonCycle := by
  rcases hedge with
    ⟨start, finish, hadjacent, hne, hnotBadAtThree⟩
  have hpath : layer.HasSpanningPath start finish := by
    by_contra hnotPath
    have hblocked :=
      (huni layer start finish hpositive hproper hdimension
        hadjacent.1 hadjacent.2.1 hne).mp hnotPath
    exact hnotBadAtThree hblocked.1 hblocked.2
  rcases hpath with ⟨order, horder⟩
  have horderNodup : order.Nodup := horder.2.2.2.2.1
  have hspans :
      ∀ vertex : Vertex, vertex ∈ order ↔ vertex ∈ layer.vertices :=
    horder.2.2.2.2.2.2
  refine ⟨start, finish, order, hadjacent, horder, ?_⟩
  have horderPerm : order.Perm layer.vertices :=
    (List.perm_ext_iff_of_nodup horderNodup layer.vertices_nodup).2 hspans
  rw [horderPerm.length_eq]
  exact layer.vertices_length_at_least_three hpositive hproper hdimension

/-- In a positive proper three-coordinate layer there is an adjacent pair
which is not blocked.  The paper's non-path hypothesis is retained in the
statement, although the boundary-face construction proves the stronger fact
without using it.

The constructed edge lies in a zero coordinate face, after at most a
coordinate permutation or global complement.  Such a pair is not a
`Corridor`; and `SmallFactorStar` is impossible because it explicitly
requires nonadjacency.
-/
theorem exists_adjacent_not_badStar_planar
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    ∃ start finish : Vertex,
      layer.Adjacent start finish ∧
      start ≠ finish ∧
      ¬ layer.BadStar start finish := by
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, c, hcapacities⟩
  have ha : 0 < a := by
    simpa [dimension, capacity, hcapacities] using
      hpositive ⟨0, by simp [dimension, hcapacities]⟩
  have hb : 0 < b := by
    simpa [dimension, capacity, hcapacities] using
      hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc : 0 < c := by
    simpa [dimension, capacity, hcapacities] using
      hpositive ⟨2, by simp [dimension, hcapacities]⟩
  have hrankPositive : 0 < layer.rank := hproper.1
  have hrankUpper : layer.rank < a + b + c := by
    simpa [totalCapacity, hcapacities, Nat.add_assoc] using hproper.2
  have hzeroFace :
      ∀ target : BoundedCompositionLayer,
        ∀ firstCapacity secondCapacity thirdCapacity : Nat,
          target.capacities =
              [firstCapacity, secondCapacity, thirdCapacity] →
          0 < secondCapacity →
          0 < thirdCapacity →
          0 < target.rank →
          target.rank < secondCapacity + thirdCapacity →
          ∃ start finish : Vertex,
            target.Adjacent start finish ∧
            start ≠ finish ∧
            ¬ target.BadStar start finish := by
    intro target firstCapacity secondCapacity thirdCapacity
      htargetCapacities hsecondPositive hthirdPositive
      htargetRankPositive htargetRankUpper
    have htargetDimension : target.dimension = 3 := by
      simp [dimension, htargetCapacities]
    let column := min secondCapacity target.rank
    let residual := target.rank - column
    let start : Vertex := [0, column, residual]
    let finish : Vertex := [0, column - 1, residual + 1]
    have hcolumnPositive : 0 < column := by
      simp [column, hsecondPositive, htargetRankPositive]
    have hcolumnLe : column ≤ secondCapacity := by
      exact min_le_left _ _
    have hcolumnRank : column ≤ target.rank := by
      exact min_le_right _ _
    have hresidualLt : residual < thirdCapacity := by
      by_cases hsmall : target.rank ≤ secondCapacity
      · simp [column, residual, min_eq_right hsmall, hthirdPositive]
      · have hcapacityLe : secondCapacity ≤ target.rank := by omega
        simp [column, residual, min_eq_left hcapacityLe]
        omega
    have hstart : target.IsVertex start :=
      (isVertex_iff_of_three_capacities target start firstCapacity
        secondCapacity thirdCapacity htargetCapacities).2
        ⟨0, Nat.zero_le _, column, hcolumnLe, residual,
          Nat.le_of_lt hresidualLt, rfl, by
            simp [residual]
            omega⟩
    have hfinish : target.IsVertex finish :=
      (isVertex_iff_of_three_capacities target finish firstCapacity
        secondCapacity thirdCapacity htargetCapacities).2
        ⟨0, Nat.zero_le _, column - 1, by omega, residual + 1,
          by omega, rfl, by
            simp [residual]
            omega⟩
    have htransfer : target.UnitTransfer start finish := by
      simp only [UnitTransfer, unitTransferB, List.any_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨2, by simp [htargetDimension], 1,
        by simp [htargetDimension], ⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
      · simp [start, finish, coordinate]
      · simp [start, finish, coordinate]
        omega
      · intro current hcurrent
        simp only [List.mem_range] at hcurrent
        rw [htargetDimension] at hcurrent
        interval_cases current <;> simp [start, finish, coordinate]
    have hadjacent : target.Adjacent start finish :=
      ⟨hstart, hfinish, Or.inl htransfer⟩
    have hne : start ≠ finish := by
      intro hequal
      have hcoordinate :=
        congrArg (fun word => target.coordinate word 1) hequal
      simp [start, finish, coordinate] at hcoordinate
      omega
    have hnotCorridor : ¬ target.Corridor start finish :=
      not_corridor_of_distinct_zero_coordinate target start finish
        htargetDimension hstart hfinish
        (by simp [start, coordinate]) (by simp [finish, coordinate]) hne
    have hnotSmall : ¬ target.SmallFactorStar start finish := by
      rintro ⟨_, _, _, _, hnotAdjacent, _⟩
      exact hnotAdjacent hadjacent
    exact ⟨start, finish, hadjacent, hne, by
      simpa only [BadStar, not_or] using ⟨hnotCorridor, hnotSmall⟩⟩
  have hpullPermutation :
      ∀ view : OrderedPlanarView,
        (∃ start finish : Vertex,
          (layer.permute view).Adjacent start finish ∧
          start ≠ finish ∧
          ¬ (layer.permute view).BadStar start finish) →
        ∃ start finish : Vertex,
          layer.Adjacent start finish ∧
          start ≠ finish ∧
          ¬ layer.BadStar start finish := by
    intro view hpresented
    rcases hpresented with
      ⟨start, finish, hadjacent, hne, hnotBad⟩
    let startBack := view.restoreWord start
    let finishBack := view.restoreWord finish
    have hstartBack : layer.IsVertex startBack :=
      isVertex_restoreWord layer view start hdimension hadjacent.1
    have hfinishBack : layer.IsVertex finishBack :=
      isVertex_restoreWord layer view finish hdimension hadjacent.2.1
    have hstartLength : start.length = 3 := by
      simpa using (layer.permute view).isVertex_length start hadjacent.1
    have hfinishLength : finish.length = 3 := by
      simpa using (layer.permute view).isVertex_length finish hadjacent.2.1
    have hstartInverse : view.permuteWord startBack = start := by
      exact view.permuteWord_restoreWord start hstartLength
    have hfinishInverse : view.permuteWord finishBack = finish := by
      exact view.permuteWord_restoreWord finish hfinishLength
    have hadjacentBack : layer.Adjacent startBack finishBack := by
      apply (adjacent_permuteWord_iff layer view startBack finishBack
        hdimension (by simp [startBack]) (by simp [finishBack])).1
      rw [hstartInverse, hfinishInverse]
      exact hadjacent
    have hneBack : startBack ≠ finishBack := by
      intro hequal
      apply hne
      have := congrArg view.permuteWord hequal
      simpa [hstartInverse, hfinishInverse] using this
    have hnotBadBack : ¬ layer.BadStar startBack finishBack := by
      intro hbad
      have hbadPresented :=
        (badStar_permuteWord_iff layer view startBack finishBack
          hdimension hstartBack hfinishBack).2 hbad
      rw [hstartInverse, hfinishInverse] at hbadPresented
      exact hnotBad hbadPresented
    exact ⟨startBack, finishBack, hadjacentBack, hneBack, hnotBadBack⟩
  have hpullComplement :
      (∃ start finish : Vertex,
        layer.globalComplement.Adjacent start finish ∧
        start ≠ finish ∧
        ¬ layer.globalComplement.BadStar start finish) →
      ∃ start finish : Vertex,
        layer.Adjacent start finish ∧
        start ≠ finish ∧
        ¬ layer.BadStar start finish := by
    intro hcomplement
    rcases hcomplement with
      ⟨start, finish, hadjacent, hne, hnotBad⟩
    let startBack := layer.globalComplement.complementWord start
    let finishBack := layer.globalComplement.complementWord finish
    have hrankLe : layer.rank ≤ layer.totalCapacity :=
      Nat.le_of_lt hproper.2
    have hstartBack : layer.IsVertex startBack := by
      have hvertex := isVertex_complementWord layer.globalComplement start
        (by simpa using hdimension) hadjacent.1
      simpa [startBack, globalComplement_globalComplement layer hrankLe]
        using hvertex
    have hfinishBack : layer.IsVertex finishBack := by
      have hvertex := isVertex_complementWord layer.globalComplement finish
        (by simpa using hdimension) hadjacent.2.1
      simpa [finishBack, globalComplement_globalComplement layer hrankLe]
        using hvertex
    have hadjacentBack : layer.Adjacent startBack finishBack := by
      have hedge := adjacent_complementWord layer.globalComplement start finish
        (by simpa using hdimension) hadjacent
      simpa [startBack, finishBack,
        globalComplement_globalComplement layer hrankLe] using hedge
    have hneBack : startBack ≠ finishBack := by
      intro hequal
      apply hne
      have hstartInverse :=
        complementWord_complementWord layer.globalComplement start
          (by simpa using hdimension) hadjacent.1
      have hfinishInverse :=
        complementWord_complementWord layer.globalComplement finish
          (by simpa using hdimension) hadjacent.2.1
      rw [globalComplement_globalComplement layer hrankLe] at hstartInverse hfinishInverse
      exact hstartInverse.symm.trans
        ((congrArg layer.complementWord hequal).trans hfinishInverse)
    have hnotBadBack : ¬ layer.BadStar startBack finishBack := by
      intro hbad
      have hbadDouble :
          layer.globalComplement.globalComplement.BadStar
            startBack finishBack := by
        simpa [globalComplement_globalComplement layer hrankLe] using hbad
      have hbadComplement :=
        (badStar_complementWord_iff layer.globalComplement start finish
          (by simpa using hdimension) hadjacent.1 hadjacent.2.1).1
          (by simpa [startBack, finishBack] using hbadDouble)
      exact hnotBad hbadComplement
    exact ⟨startBack, finishBack, hadjacentBack, hneBack, hnotBadBack⟩
  by_cases hzero : layer.rank < b + c
  · exact hzeroFace layer a b c hcapacities hb hc hrankPositive hzero
  · by_cases hone : layer.rank < a + c
    · apply hpullPermutation .view102
      apply hzeroFace (layer.permute .view102) b a c
      · simp [BoundedCompositionLayer.permute,
          OrderedPlanarView.permuteWord, hcapacities,
          OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate]
      · exact ha
      · exact hc
      · simpa using hrankPositive
      · simpa using hone
    · by_cases htwo : layer.rank < a + b
      · apply hpullPermutation .view201
        apply hzeroFace (layer.permute .view201) c a b
        · simp [BoundedCompositionLayer.permute,
            OrderedPlanarView.permuteWord, hcapacities,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate,
            OrderedPlanarView.residualCoordinate]
        · exact ha
        · exact hb
        · simpa using hrankPositive
        · simpa using htwo
      · apply hpullComplement
        apply hzeroFace layer.globalComplement a b c
        · simpa using hcapacities
        · exact hb
        · exact hc
        · exact (layer.globalComplement_properRank hproper).1
        · simp only [globalComplement_rank]
          simp [totalCapacity, hcapacities]
          omega

/-- The same statement with the paper's (unused) non-path hypothesis
retained; see `exists_adjacent_not_badStar_planar`. -/
theorem exists_adjacent_not_badStar
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (_hnotpath : ¬ layer.IsNontrivialPathLayer) :
    ∃ start finish : Vertex,
      layer.Adjacent start finish ∧
      start ≠ finish ∧
      ¬ layer.BadStar start finish :=
  exists_adjacent_not_badStar_planar layer hpositive hproper hdimension

/-- The cycle theorem, intentionally derived from the endpoint
characterization rather than from the constructive Section 3 cycle proof. -/
theorem cycleTheorem
    (huni : UnifiedCharacterizationStatement)
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : 3 ≤ layer.dimension)
    (hnotpath : ¬ layer.IsNontrivialPathLayer) :
    layer.HasHamiltonCycle := by
  apply hasHamiltonCycle_of_unified huni layer hpositive hproper hdimension
  by_cases hthree : layer.dimension = 3
  · rcases exists_adjacent_not_badStar layer hpositive hproper hthree
      hnotpath with ⟨start, finish, hadjacent, hne, hnotBad⟩
    exact ⟨start, finish, hadjacent, hne, fun _ => hnotBad⟩
  · have hfour : 4 ≤ layer.dimension := by omega
    have hverticesThree :=
      layer.vertices_length_at_least_three hpositive hproper hdimension
    obtain ⟨first, second, third, tail, hvertices⟩ :
        ∃ first second third tail,
          layer.vertices = first :: second :: third :: tail := by
      cases hlist : layer.vertices with
      | nil =>
          simp [hlist] at hverticesThree
      | cons first rest =>
          cases hrest : rest with
          | nil =>
              simp [hlist, hrest] at hverticesThree
          | cons second rest' =>
              cases hrest' : rest' with
              | nil =>
                  simp [hlist, hrest, hrest'] at hverticesThree
              | cons third tail =>
                  exact ⟨first, second, third, tail, rfl⟩
    have hfirst : layer.IsVertex first := by
      change first ∈ layer.vertices
      rw [hvertices]
      simp
    have hsecond : layer.IsVertex second := by
      change second ∈ layer.vertices
      rw [hvertices]
      simp
    have hfirstSecond : first ≠ second := by
      have hnodup := layer.vertices_nodup
      rw [hvertices] at hnodup
      intro hequal
      exact (List.nodup_cons.mp hnodup).1 (by simp [hequal])
    have hpath : layer.HasSpanningPath first second := by
      by_contra hnotPath
      have hblocked :=
        (huni layer first second hpositive hproper hdimension
          hfirst hsecond hfirstSecond).mp hnotPath
      omega
    rcases hpath with ⟨order, horder⟩
    rcases horder with
      ⟨_, _, _, _, horderNodup, hconsecutive, hspans⟩
    have horderPerm : order.Perm layer.vertices :=
      (List.perm_ext_iff_of_nodup horderNodup layer.vertices_nodup).2 hspans
    have horderThree : 3 ≤ order.length := by
      rw [horderPerm.length_eq]
      exact hverticesThree
    cases horderList : order with
    | nil =>
        simp [horderList] at horderThree
    | cons edgeStart rest =>
        cases hrest : rest with
        | nil =>
            simp [horderList, hrest] at horderThree
        | cons edgeFinish edgeTail =>
            have hedge : layer.Adjacent edgeStart edgeFinish := by
              have hchain := hconsecutive
              rw [horderList, hrest] at hchain
              exact hchain.1
            have hedgeNe : edgeStart ≠ edgeFinish := by
              intro hequal
              have hnodup := horderNodup
              rw [horderList, hrest] at hnodup
              exact (List.nodup_cons.mp hnodup).1 (by simp [hequal])
            exact ⟨edgeStart, edgeFinish, hedge, hedgeNe,
              fun hequal => (hthree hequal).elim⟩

/-- A concrete three-coordinate non-vacuity witness. -/
theorem triangleLayer_hasHamiltonCycle :
    ({ capacities := [1, 1, 1], rank := 1 } :
      BoundedCompositionLayer).HasHamiltonCycle := by
  refine ⟨[0, 0, 1], [1, 0, 0],
    [[0, 0, 1], [0, 1, 0], [1, 0, 0]], ?_, ?_, by decide⟩
  · simp only [Adjacent, IsVertex, UnitTransfer]
    decide
  · rw [SpanningPathOrder]
    refine ⟨?_, ?_, by decide, by decide, by decide, ?_, ?_⟩
    · simp only [IsVertex]
      decide
    · simp only [IsVertex]
      decide
    · simp only [ListConsecutive, and_true]
      constructor <;>
        (simp only [Adjacent, IsVertex, UnitTransfer]; decide)
    · intro vertex
      have hvertices :
          ({ capacities := [1, 1, 1], rank := 1 } :
            BoundedCompositionLayer).vertices =
            [[0, 0, 1], [0, 1, 0], [1, 0, 0]] := by
        decide
      rw [hvertices]

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
