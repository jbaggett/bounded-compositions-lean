/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PancyclicSplit

/-! # Pancyclicity: three bins

Two distinct words with a common empty bin are never a blocked pair, so by
Theorem 1.3 they are joined by a spanning path (Lemma 7.7, extreme rows, for
the bottom row at height zero).  The split at an empty bin then gives the
three-bin theorem by induction on the total capacity; the lower half is a
row, hence a path.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-! ## The extreme-row lemma at height zero -/

theorem not_corridor_of_distinct_zero (layer : BoundedCompositionLayer)
    (i : Nat) (hi : i < 3) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hleftZero : layer.coordinate left i = 0)
    (hrightZero : layer.coordinate right i = 0)
    (hne : left ≠ right) :
    ¬ layer.Corridor left right := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer left a b c hcapacities).1
      hleft with ⟨x, hx, y, hy, z, hz, rfl, hleftSum⟩
  rcases (isVertex_iff_of_three_capacities layer right a b c hcapacities).1
      hright with ⟨x', hx', y', hy', z', hz', rfl, hrightSum⟩
  rintro ⟨_, _, _, _, view, _, hsameRow, hinternal, _⟩
  interval_cases i <;>
    simp only [coordinate, List.getD_cons_zero,
      List.getD_cons_succ] at hleftZero hrightZero <;>
    subst hleftZero hrightZero <;>
    cases view <;>
    simp [coordinate, rowLower, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hsameRow hinternal
  all_goals first
    | omega
    | (apply hne; simp; omega)

theorem literal_rows_not_both_zero :
    ∀ literal ∈ badStarLiteralRows,
      ¬ (literal.first.row = 0 ∧ literal.second.row = 0) := by
  decide

theorem literal_columns_not_both_zero :
    ∀ literal ∈ badStarLiteralRows,
      ¬ (literal.first.column = 0 ∧ literal.second.column = 0) := by
  decide

theorem literal_not_both_row_ends :
    ∀ literal ∈ badStarLiteralRows,
      ¬ (literal.profile[literal.first.row]? =
            some (literal.first.column + 1) ∧
          literal.profile[literal.second.row]? =
            some (literal.second.column + 1)) := by
  decide

theorem not_matches_of_rowCoordinate_zero (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (left right : Vertex)
    (literal : BadStarLiteralRow) (hliteral : literal ∈ badStarLiteralRows)
    (hleftZero : layer.coordinate left view.rowCoordinate = 0)
    (hrightZero : layer.coordinate right view.rowCoordinate = 0) :
    ¬ layer.MatchesBadStarLiteralRow left right view literal := by
  rintro ⟨_, hpositions⟩
  have hleftRow : (layer.rowPosition view left).row = 0 := by
    simp [rowPosition, hleftZero]
  have hrightRow : (layer.rowPosition view right).row = 0 := by
    simp [rowPosition, hrightZero]
  apply literal_rows_not_both_zero literal hliteral
  rcases hpositions with ⟨hfirst, hsecond⟩ | ⟨hsecond, hfirst⟩
  · exact ⟨by rw [← hfirst]; exact hleftRow, by rw [← hsecond]; exact hrightRow⟩
  · exact ⟨by rw [← hfirst]; exact hrightRow, by rw [← hsecond]; exact hleftRow⟩

theorem not_matches_of_columnCoordinate_zero (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (left right : Vertex)
    (literal : BadStarLiteralRow) (hliteral : literal ∈ badStarLiteralRows)
    (hleftZero : layer.coordinate left view.columnCoordinate = 0)
    (hrightZero : layer.coordinate right view.columnCoordinate = 0) :
    ¬ layer.MatchesBadStarLiteralRow left right view literal := by
  rintro ⟨_, hpositions⟩
  have hleftColumn : (layer.rowPosition view left).column = 0 := by
    simp [rowPosition, hleftZero]
  have hrightColumn : (layer.rowPosition view right).column = 0 := by
    simp [rowPosition, hrightZero]
  apply literal_columns_not_both_zero literal hliteral
  rcases hpositions with ⟨hfirst, hsecond⟩ | ⟨hsecond, hfirst⟩
  · exact ⟨by rw [← hfirst]; exact hleftColumn,
      by rw [← hsecond]; exact hrightColumn⟩
  · exact ⟨by rw [← hfirst]; exact hrightColumn,
      by rw [← hsecond]; exact hleftColumn⟩

/-- A word whose residual coordinate is empty sits at the right end of its
row: the row profile at its row is its column plus one. -/
theorem rowProfile_at_of_residualCoordinate_zero
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 3)
    (view : OrderedPlanarView) (word : Vertex) (hword : layer.IsVertex word)
    (hzero : layer.coordinate word view.residualCoordinate = 0) :
    (layer.rowProfile view)[(layer.rowPosition view word).row]? =
      some ((layer.rowPosition view word).column + 1) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer word a b c hcapacities).1
      hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  have hrowLower : layer.rowLower view ≤
      layer.coordinate [x, y, z] view.rowCoordinate := by
    cases view <;>
      simp [coordinate, rowLower, capacity, hcapacities,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate] at hzero ⊢ <;> omega
  have hrowUpper : layer.coordinate [x, y, z] view.rowCoordinate ≤
      layer.rowUpper view := by
    cases view <;>
      simp [coordinate, rowUpper, capacity, hcapacities,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.residualCoordinate] at hzero ⊢ <;> omega
  have hrowLength :
      layer.rowLength view (layer.coordinate [x, y, z] view.rowCoordinate) =
        (layer.rowPosition view [x, y, z]).column + 1 := by
    rw [rowLength_eq' layer view _ hrowLower hrowUpper]
    cases view <;>
      simp [coordinate, rowPosition, columnLower, capacity, hcapacities,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate] at hzero ⊢ <;> omega
  have hrow : (layer.rowPosition view [x, y, z]).row =
      layer.coordinate [x, y, z] view.rowCoordinate - layer.rowLower view := rfl
  have hlt : (layer.rowPosition view [x, y, z]).row <
      (layer.rowProfile view).length := by
    rw [rowProfile_length', hrow]
    omega
  rw [List.getElem?_eq_getElem hlt, rowProfile_getElem' layer view _ hlt,
    hrow, Nat.add_sub_cancel' hrowLower, hrowLength]

theorem not_matches_of_residualCoordinate_zero
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 3)
    (view : OrderedPlanarView) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (literal : BadStarLiteralRow) (hliteral : literal ∈ badStarLiteralRows)
    (hleftZero : layer.coordinate left view.residualCoordinate = 0)
    (hrightZero : layer.coordinate right view.residualCoordinate = 0) :
    ¬ layer.MatchesBadStarLiteralRow left right view literal := by
  rintro ⟨hprofile, hpositions⟩
  have hleftEnd := rowProfile_at_of_residualCoordinate_zero layer hdimension
    view left hleft hleftZero
  have hrightEnd := rowProfile_at_of_residualCoordinate_zero layer hdimension
    view right hright hrightZero
  rw [hprofile] at hleftEnd hrightEnd
  apply literal_not_both_row_ends literal hliteral
  rcases hpositions with ⟨hfirst, hsecond⟩ | ⟨hsecond, hfirst⟩
  · rw [hfirst] at hleftEnd
    rw [hsecond] at hrightEnd
    exact ⟨hleftEnd, hrightEnd⟩
  · rw [hfirst] at hrightEnd
    rw [hsecond] at hleftEnd
    exact ⟨hrightEnd, hleftEnd⟩

theorem not_smallFactorStar_of_distinct_zero (layer : BoundedCompositionLayer)
    (i : Nat) (hi : i < 3) (left right : Vertex)
    (hleftZero : layer.coordinate left i = 0)
    (hrightZero : layer.coordinate right i = 0) :
    ¬ layer.SmallFactorStar left right := by
  rintro ⟨hdimension, hleft, hright, _, _, view, _, literal, hliteral, hmatch⟩
  have hcases : i = view.rowCoordinate ∨ i = view.columnCoordinate ∨
      i = view.residualCoordinate := by
    cases view <;>
      simp only [OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate] <;> omega
  rcases hcases with hrow | hcolumn | hresidual
  · subst hrow
    exact not_matches_of_rowCoordinate_zero layer view left right literal
      hliteral hleftZero hrightZero hmatch
  · subst hcolumn
    exact not_matches_of_columnCoordinate_zero layer view left right literal
      hliteral hleftZero hrightZero hmatch
  · subst hresidual
    exact not_matches_of_residualCoordinate_zero layer hdimension view left
      right hleft hright literal hliteral hleftZero hrightZero hmatch

/-- **The extreme-row lemma at height zero.**  In a positive proper
three-bin layer, two distinct words with a common empty bin are the ends of
a spanning path. -/
theorem hasSpanningPath_of_distinct_zero (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (i : Nat) (hi : i < 3)
    (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right)
    (hleftZero : layer.coordinate left i = 0)
    (hrightZero : layer.coordinate right i = 0) :
    layer.HasSpanningPath left right := by
  by_contra hnot
  rcases (PeelRoute.theorem_6_8 layer left right hpositive hproper
    hdimension hleft hright hne).mp hnot with hcorridor | hsmall
  · exact not_corridor_of_distinct_zero layer i hi left right hdimension
      hleft hright hleftZero hrightZero hne hcorridor
  · exact not_smallFactorStar_of_distinct_zero layer i hi left right
      hleftZero hrightZero hsmall

/-! ## The lower half is a row -/

/-- The half `x_i = 0` of a three-bin layer is empty, a single word, or a
path, so it has paths on every admissible number of vertices. -/
theorem lowerLayer_hasAllPathLengths_planar (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = 3) (c : LayerCut layer)
    (hcut : c.cut = 0) : c.lowerLayer.HasAllPathLengths := by
  by_cases hempty : c.lowerLayer.vertices = []
  · intro count hone hcount
    rw [hempty] at hcount
    simp at hcount
    omega
  · obtain ⟨witness, hwitness⟩ := List.exists_mem_of_ne_nil _ hempty
    rcases displayed_planar_degeneracy_classification c.lowerLayer witness
      hwitness (c.lowerLayer_dimension.trans hdimension) with
      hsingleton | hpath | ⟨_, _, heffective⟩
    · exact hasAllPathLengths_of_isSingleton _ hsingleton
    · rcases hpath with ⟨order, _, hnodup, hspans, hconsecutive, _⟩
      refine hasAllPathLengths_of_order _ order hnodup
        (fun v hv => (hspans v).mp hv) ?_ hconsecutive
      exact ((List.perm_ext_iff_of_nodup hnodup
        c.lowerLayer.vertices_nodup).2 hspans).length_eq.ge
    · exfalso
      have hlowerDimension := c.lowerLayer_dimension
      have hall := List.length_filter_eq_length_iff.mp
        (show (c.lowerLayer.capacities.filter
            fun capacity => decide (0 < capacity)).length =
          c.lowerLayer.capacities.length by
          change c.lowerLayer.effectiveDimension = c.lowerLayer.dimension
          omega)
      have hindex : c.coordinate < c.lowerLayer.capacities.length := by
        change c.coordinate < c.lowerLayer.dimension
        rw [hlowerDimension]
        exact c.coordinate_lt_dimension
      have hmember := hall _ (List.getElem_mem hindex)
      have hzero := c.lowerLayer_capacity_self
      rw [BoundedCompositionLayer.capacity,
        List.getD_eq_getElem (l := c.lowerLayer.capacities) (d := 0) hindex,
        hcut] at hzero
      rw [hzero] at hmember
      simp at hmember

/-! ## The one layer with no bin of capacity two and rank two -/

theorem pancyclic_ones_two :
    ({ capacities := [1, 1, 1], rank := 2 } :
      BoundedCompositionLayer).Pancyclic := by
  intro k hthree hk
  have hlength :
      ({ capacities := [1, 1, 1], rank := 2 } :
        BoundedCompositionLayer).vertices.length = 3 := by
    decide
  rw [hlength] at hk
  have hk' : k = 3 := by omega
  subst hk'
  refine ⟨[[0, 1, 1], [1, 0, 1], [1, 1, 0]], [0, 1, 1], [1, 1, 0], rfl,
    by decide, ?_, ?_, rfl, rfl, ?_⟩
  · simp only [IsVertex]
    decide
  · simp only [ListConsecutive, and_true]
    constructor <;>
      (simp only [Adjacent, IsVertex, UnitTransfer]; decide)
  · simp only [Adjacent, IsVertex, UnitTransfer]
    decide

/-! ## Three bins -/

/-- **Stage 2.**  Every positive proper three-bin layer is pancyclic. -/
theorem pancyclic_planar :
    ∀ layer : BoundedCompositionLayer,
      layer.PositiveCapacities → layer.ProperRank → layer.dimension = 3 →
      layer.Pancyclic := by
  have hmain : ∀ total : Nat, ∀ layer : BoundedCompositionLayer,
      layer.totalCapacity = total →
      layer.PositiveCapacities → layer.ProperRank → layer.dimension = 3 →
      layer.Pancyclic := by
    intro total
    induction total using Nat.strong_induction_on with
    | _ total ih =>
        intro layer htotal hpositive hproper hdimension
        by_cases hbig : ∃ i, i < 3 ∧ 2 ≤ layer.capacity i
        · obtain ⟨i, hi, hcapacity⟩ := hbig
          have hiDimension : i < layer.dimension := by omega
          have hcapacityTotal : layer.capacity i ≤ layer.totalCapacity :=
            getD_le_sum layer.capacities i
          obtain ⟨c, hcoordinate, hcut⟩ :
              ∃ c : LayerCut layer, c.coordinate = i ∧ c.cut = 0 :=
            ⟨⟨i, hiDimension, 0, by omega⟩, rfl, rfl⟩
          apply pancyclic_of_split layer hpositive (by omega) hproper.1 c hcut
          · intro htwo
            have hupperRank : c.upperLayer.rank = layer.rank - 1 := by
              change layer.rank - c.cut - 1 = layer.rank - 1
              omega
            have hupperTotal := c.upperLayer_totalCapacity
            rw [hcoordinate, hcut] at hupperTotal
            have hupperProper : c.upperLayer.ProperRank := by
              refine ⟨by omega, ?_⟩
              have := hproper.2
              omega
            have hupperDimension :=
              c.upperLayer_dimension.trans hdimension
            have hupperPositive :=
              upperLayer_positiveCapacities_of_cut_not_boundary layer c
                hpositive (by rw [hcoordinate, hcut]; omega)
            refine ⟨ih _ (by rw [← htotal]; exact c.upperLayer_totalCapacity_lt)
              _ rfl hupperPositive hupperProper hupperDimension, ?_⟩
            intro p q hp hq hpq hpZero hqZero
            exact hasSpanningPath_of_distinct_zero c.upperLayer hupperPositive
              hupperProper hupperDimension i hi q p hq hp (Ne.symm hpq)
              (by rw [← hcoordinate]; exact hqZero)
              (by rw [← hcoordinate]; exact hpZero)
          · exact lowerLayer_hasAllPathLengths_planar layer hdimension c hcut
        · by_cases hone : layer.rank = 1
          · obtain ⟨c, hcut⟩ : ∃ c : LayerCut layer, c.cut = 0 :=
              ⟨⟨0, by omega, 0, hpositive ⟨0, by omega⟩⟩, rfl⟩
            apply pancyclic_of_split layer hpositive (by omega) hproper.1 c hcut
            · intro htwo
              omega
            · exact lowerLayer_hasAllPathLengths_planar layer hdimension c hcut
          · rcases List.length_eq_three.mp hdimension with
              ⟨a, b, c, hcapacities⟩
            have ha := hpositive ⟨0, by omega⟩
            have hb := hpositive ⟨1, by omega⟩
            have hc := hpositive ⟨2, by omega⟩
            have ha' : ¬ 2 ≤ layer.capacity 0 :=
              fun h => hbig ⟨0, by omega, h⟩
            have hb' : ¬ 2 ≤ layer.capacity 1 :=
              fun h => hbig ⟨1, by omega, h⟩
            have hc' : ¬ 2 ≤ layer.capacity 2 :=
              fun h => hbig ⟨2, by omega, h⟩
            have hrankPositive := hproper.1
            have hrankTotal := hproper.2
            simp only [capacity, totalCapacity, hcapacities,
              List.getD_cons_zero, List.getD_cons_succ, List.sum_cons,
              List.sum_nil] at ha hb hc ha' hb' hc' hrankTotal
            have haOne : a = 1 := by omega
            have hbOne : b = 1 := by omega
            have hcOne : c = 1 := by omega
            have hrankTwo : layer.rank = 2 := by omega
            have hlayer : layer = { capacities := [1, 1, 1], rank := 2 } := by
              cases layer
              simp_all
            rw [hlayer]
            exact pancyclic_ones_two
  intro layer hpositive hproper hdimension
  exact hmain layer.totalCapacity layer rfl hpositive hproper hdimension

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
