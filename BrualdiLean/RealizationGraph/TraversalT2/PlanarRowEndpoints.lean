/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarCrossingEdges
import BrualdiLean.RealizationGraph.TraversalT2.PlanarProperCut
import Mathlib.Tactic

/-! # Traversal T2: canonical row endpoints and rail edges

This module supplies the symbolic coordinate-zero row API used by the E11
corner witness.  Other separating coordinates are obtained by the landed
selected-cut permutation transport.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- The endpoint of a canonical row with its second coordinate minimal. -/
def rowLowerEndpoint (layer : BoundedCompositionLayer) (row : Nat) : Vertex :=
  [row, layer.columnLower .view012 row,
    layer.rank - row - layer.columnLower .view012 row]

/-- The endpoint of a canonical row with its second coordinate maximal. -/
def rowUpperEndpoint (layer : BoundedCompositionLayer) (row : Nat) : Vertex :=
  [row, layer.columnUpper .view012 row,
    layer.rank - row - layer.columnUpper .view012 row]

@[simp] theorem coordinate_rowLowerEndpoint_zero
    (layer : BoundedCompositionLayer) (row : Nat) :
    layer.coordinate (layer.rowLowerEndpoint row) 0 = row := by
  simp [rowLowerEndpoint, coordinate]

@[simp] theorem coordinate_rowLowerEndpoint_one
    (layer : BoundedCompositionLayer) (row : Nat) :
    layer.coordinate (layer.rowLowerEndpoint row) 1 =
      layer.columnLower .view012 row := by
  simp [rowLowerEndpoint, coordinate]

@[simp] theorem coordinate_rowUpperEndpoint_zero
    (layer : BoundedCompositionLayer) (row : Nat) :
    layer.coordinate (layer.rowUpperEndpoint row) 0 = row := by
  simp [rowUpperEndpoint, coordinate]

@[simp] theorem coordinate_rowUpperEndpoint_one
    (layer : BoundedCompositionLayer) (row : Nat) :
    layer.coordinate (layer.rowUpperEndpoint row) 1 =
      layer.columnUpper .view012 row := by
  simp [rowUpperEndpoint, coordinate]

/-- At a coordinate-zero cut, a crossing edge stays in the same second
coordinate column or drops by one.  This is the concrete shared-parent rail
relation used by both the wide and thin branches. -/
theorem crossing_column_alternatives_zero
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lower upper : Vertex) (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hedge : cut.CrossingEdge lower upper) :
    layer.coordinate upper 1 = layer.coordinate lower 1 ∨
      layer.coordinate upper 1 + 1 = layer.coordinate lower 1 := by
  have hlowerZero : layer.coordinate lower 0 = cut.cut := by
    simpa [hcoordinate] using hedge.2.1
  have hupperZero : layer.coordinate upper 0 = cut.cut + 1 := by
    simpa [hcoordinate] using hedge.2.2
  have hdelta := adjacent_planar_delta layer .view012 lower upper
    hdimension hedge.1
  rcases hdelta with hsame | hup | hdown
  · simp only [OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate] at hsame
    omega
  · simpa only [OrderedPlanarView.columnCoordinate] using hup.2
  · simp only [OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate] at hdown
    omega

/-- Both explicit endpoints of every attainable canonical row are vertices. -/
theorem rowLowerEndpoint_isVertex
    (layer : BoundedCompositionLayer) (row : Nat)
    (hdimension : layer.dimension = 3)
    (hrowLower : layer.rowLower .view012 ≤ row)
    (hrowUpper : row ≤ layer.rowUpper .view012) :
    layer.IsVertex (layer.rowLowerEndpoint row) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  apply (isVertex_iff_of_three_capacities layer
    (layer.rowLowerEndpoint row) a b c hcapacities).2
  simp [rowLowerEndpoint, rowLower, rowUpper, columnLower, capacity,
    hcapacities, OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate] at hrowLower hrowUpper ⊢
  omega

theorem rowUpperEndpoint_isVertex
    (layer : BoundedCompositionLayer) (row : Nat)
    (hdimension : layer.dimension = 3)
    (hrowLower : layer.rowLower .view012 ≤ row)
    (hrowUpper : row ≤ layer.rowUpper .view012) :
    layer.IsVertex (layer.rowUpperEndpoint row) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  apply (isVertex_iff_of_three_capacities layer
    (layer.rowUpperEndpoint row) a b c hcapacities).2
  simp [rowUpperEndpoint, rowLower, rowUpper, columnUpper, capacity,
    hcapacities, OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate] at hrowLower hrowUpper ⊢
  omega

/-- A row vertex at the minimal column is the explicit lower endpoint. -/
theorem eq_rowLowerEndpoint_of_coordinates
    (layer : BoundedCompositionLayer) (word : Vertex) (row : Nat)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word)
    (hrow : layer.coordinate word 0 = row)
    (hcolumn : layer.coordinate word 1 = layer.columnLower .view012 row) :
    word = layer.rowLowerEndpoint row := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer word a b c hcapacities).1
      hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  simp [coordinate] at hrow hcolumn
  simp [rowLowerEndpoint, hrow, hcolumn]
  omega

/-- A row vertex at the maximal column is the explicit upper endpoint. -/
theorem eq_rowUpperEndpoint_of_coordinates
    (layer : BoundedCompositionLayer) (word : Vertex) (row : Nat)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word)
    (hrow : layer.coordinate word 0 = row)
    (hcolumn : layer.coordinate word 1 = layer.columnUpper .view012 row) :
    word = layer.rowUpperEndpoint row := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer word a b c hcapacities).1
      hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  simp [coordinate] at hrow hcolumn
  simp [rowUpperEndpoint, hrow, hcolumn]
  omega

/-- An internal canonical row of length two is exactly the Corridor formed by
its two explicit endpoints.  This is the contradiction constructor used when
both E11 cut candidates fail. -/
theorem corridor_rowEndpoints_of_internal_length_two
    (layer : BoundedCompositionLayer) (row : Nat)
    (hdimension : layer.dimension = 3)
    (hrowLower : layer.rowLower .view012 < row)
    (hrowUpper : row < layer.rowUpper .view012)
    (hlength : layer.rowLength .view012 row = 2) :
    layer.Corridor (layer.rowLowerEndpoint row)
      (layer.rowUpperEndpoint row) := by
  have hlowerVertex := rowLowerEndpoint_isVertex layer row hdimension
    (by omega) (by omega)
  have hupperVertex := rowUpperEndpoint_isVertex layer row hdimension
    (by omega) (by omega)
  have hcolumnWidth : layer.columnUpper .view012 row =
      layer.columnLower .view012 row + 1 := by
    simp [rowLength, show layer.rowLower .view012 ≤ row by omega,
      show row ≤ layer.rowUpper .view012 by omega] at hlength
    omega
  have hendpointsNe : layer.rowLowerEndpoint row ≠
      layer.rowUpperEndpoint row := by
    intro heq
    have hcoordinateEq := congrArg (fun word => layer.coordinate word 1) heq
    simp at hcoordinateEq
    omega
  refine ⟨hdimension, hlowerVertex, hupperVertex, hendpointsNe,
    ⟨.view012, by decide, rfl, hrowLower, hrowUpper,
      hlength, ?_⟩⟩
  intro vertex
  constructor
  · intro hmember
    have hdata := (mem_rowVertices_iff layer .view012 row vertex).1 hmember
    have hbounds := isVertex_planar_bounds layer .view012 vertex hdimension
      hdata.1
    have hvertexRow : layer.coordinate vertex 0 = row := by
      simpa only [OrderedPlanarView.rowCoordinate] using hdata.2
    have hcolumnBounds := hbounds.2.2
    simp only [OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.rowCoordinate, hvertexRow] at hcolumnBounds
    have hcolumnCases :
        layer.coordinate vertex 1 = layer.columnLower .view012 row ∨
        layer.coordinate vertex 1 = layer.columnUpper .view012 row := by
      omega
    rcases hcolumnCases with hcolumn | hcolumn
    · left
      exact eq_rowLowerEndpoint_of_coordinates layer vertex row hdimension
        hdata.1 hvertexRow hcolumn
    · right
      exact eq_rowUpperEndpoint_of_coordinates layer vertex row hdimension
        hdata.1 hvertexRow hcolumn
  · rintro (rfl | rfl)
    · exact (mem_rowVertices_iff layer .view012 row
        (layer.rowLowerEndpoint row)).2 ⟨hlowerVertex, rfl⟩
    · exact (mem_rowVertices_iff layer .view012 row
        (layer.rowUpperEndpoint row)).2 ⟨hupperVertex, rfl⟩

/-- Two distinct vertices in coordinate-zero's zero row cannot be a
Corridor.  Any other common row would force all three coordinates to agree. -/
theorem not_corridor_of_distinct_zero_coordinate
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hleftZero : layer.coordinate left 0 = 0)
    (hrightZero : layer.coordinate right 0 = 0)
    (hne : left ≠ right) :
    ¬ layer.Corridor left right := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer left a b c hcapacities).1
      hleft with ⟨x, hx, y, hy, z, hz, rfl, hleftSum⟩
  rcases (isVertex_iff_of_three_capacities layer right a b c hcapacities).1
      hright with ⟨x', hx', y', hy', z', hz', rfl, hrightSum⟩
  simp [coordinate] at hleftZero hrightZero
  subst x
  subst x'
  rintro ⟨_, _, _, _, view, _, hsameRow, hinternal, _⟩
  cases view <;>
    simp [coordinate, rowLower, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hsameRow hinternal
  all_goals first
    | omega
    | apply hne; simp; omega

/-- The endpoint opposite a row terminal already known to be one endpoint. -/
def oppositeRowEndpoint (layer : BoundedCompositionLayer)
    (row : Nat) (terminal : Vertex) : Vertex :=
  if layer.coordinate terminal 1 = layer.columnLower .view012 row then
    layer.rowUpperEndpoint row
  else
    layer.rowLowerEndpoint row

theorem oppositeRowEndpoint_eq_upper_of_lower
    (layer : BoundedCompositionLayer) (row : Nat) (terminal : Vertex)
    (hlower : layer.coordinate terminal 1 = layer.columnLower .view012 row) :
    layer.oppositeRowEndpoint row terminal = layer.rowUpperEndpoint row := by
  simp [oppositeRowEndpoint, hlower]

theorem oppositeRowEndpoint_eq_lower_of_upper
    (layer : BoundedCompositionLayer) (row : Nat) (terminal : Vertex)
    (hupper : layer.coordinate terminal 1 = layer.columnUpper .view012 row)
    (hne : layer.columnLower .view012 row ≠ layer.columnUpper .view012 row) :
    layer.oppositeRowEndpoint row terminal = layer.rowLowerEndpoint row := by
  have hnot : ¬ layer.coordinate terminal 1 =
      layer.columnLower .view012 row := by
    intro hlower
    apply hne
    rw [← hlower, hupper]
  simp [oppositeRowEndpoint, hnot]

/-- In a displayed layer whose first capacity is zero and whose remaining
capacities are positive, the two explicit row endpoints are a valid
degenerate-aware pair.  The proof uses only the singleton and path-extreme
branches. -/
theorem degenerateAwarePair_rowEndpoints_of_zero_first_capacity
    (layer : BoundedCompositionLayer) (b c : Nat)
    (hcapacities : layer.capacities = [0, b, c])
    (hb : 0 < b) (hc : 0 < c)
    (hleft : layer.IsVertex (layer.rowLowerEndpoint 0))
    (hright : layer.IsVertex (layer.rowUpperEndpoint 0)) :
    layer.DegenerateAwarePair
      (layer.rowLowerEndpoint 0) (layer.rowUpperEndpoint 0) := by
  have hdimension : layer.dimension = 3 := by simp [dimension, hcapacities]
  by_cases hproper : layer.ProperRank
  · have heffectiveDimension : layer.effectiveDimension = 2 := by
      simp [effectiveDimension, effectiveLayer, dimension, hcapacities,
        hb, hc]
    have hpath := isNontrivialPathLayer_of_effectiveDimension_eq_two layer
      hdimension heffectiveDimension hproper
    have hextremes : layer.ArePathExtremes
        (layer.rowLowerEndpoint 0) (layer.rowUpperEndpoint 0) := by
      rw [arePathExtremes_iff_effectiveWords_of_effectiveDimension_eq_two
        layer (layer.rowLowerEndpoint 0) (layer.rowUpperEndpoint 0)
        hdimension heffectiveDimension hleft hright]
      have heffectiveCapacities : layer.effectiveLayer.capacities = [b, c] := by
        simp [effectiveLayer, hcapacities, hb, hc]
      have heffectiveProper : layer.effectiveLayer.ProperRank :=
        (effectiveLayer_properRank_iff layer).2 hproper
      rw [arePathExtremes_iff_twoCoordinate_endpoints layer.effectiveLayer
        (layer.effectiveWord (layer.rowLowerEndpoint 0))
        (layer.effectiveWord (layer.rowUpperEndpoint 0)) b c
        heffectiveCapacities hb hc heffectiveProper]
      left
      constructor <;>
        simp [effectiveWord, eraseZeroCoordinates, rowLowerEndpoint,
          rowUpperEndpoint, columnLower, columnUpper, capacity, hcapacities,
          twoCoordinateLowerWord, twoCoordinateUpperWord,
          Nat.ne_of_gt hb, Nat.ne_of_gt hc,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate]
    exact da_of_collapsed_half layer _ _ hleft hright
      (Or.inr ⟨hpath, hextremes⟩)
  · have hleftData := hleft
    rw [isVertex_iff_forall₂] at hleftData
    have hrankLe : layer.rank ≤ layer.totalCapacity := by
      have hsum := forall₂_sum_le hleftData.1
      simpa [totalCapacity, hleftData.2] using hsum
    rw [ProperRank] at hproper
    have hrankExtreme : layer.rank = 0 ∨ layer.rank = layer.totalCapacity := by
      omega
    have hsingleton : layer.IsSingleton := by
      rcases hrankExtreme with hzero | htotal
      · exact layer.isSingleton_of_rank_eq_zero hzero
      · exact layer.isSingleton_of_rank_eq_totalCapacity htotal
    exact da_of_collapsed_half layer _ _ hleft hright (Or.inl hsingleton)

theorem degenerateAwarePair_rowEndpoints_reverse_of_zero_first_capacity
    (layer : BoundedCompositionLayer) (b c : Nat)
    (hcapacities : layer.capacities = [0, b, c])
    (hb : 0 < b) (hc : 0 < c)
    (hleft : layer.IsVertex (layer.rowLowerEndpoint 0))
    (hright : layer.IsVertex (layer.rowUpperEndpoint 0)) :
    layer.DegenerateAwarePair
      (layer.rowUpperEndpoint 0) (layer.rowLowerEndpoint 0) := by
  have hforward := degenerateAwarePair_rowEndpoints_of_zero_first_capacity
    layer b c hcapacities hb hc hleft hright
  rcases hforward with ⟨_, _, hsingleton | hpath | hproper | hlarge⟩
  · exact ⟨hright, hleft, Or.inl ⟨hsingleton.1, hsingleton.2.symm⟩⟩
  · exact ⟨hright, hleft, Or.inr (Or.inl ⟨hpath.1,
      ⟨hright, hleft, hpath.2.2.2.1.symm, hpath.2.2.2.2.2,
        hpath.2.2.2.2.1⟩⟩)⟩
  · exact False.elim (by
      have : layer.effectiveDimension = 2 := by
        simp [effectiveDimension, effectiveLayer, dimension, hcapacities,
          hb, hc]
      omega)
  · exact False.elim (by
      have : layer.effectiveDimension = 2 := by
        simp [effectiveDimension, effectiveLayer, dimension, hcapacities,
          hb, hc]
      omega)

/-- At an extremal lower coordinate-zero cut, the two concrete endpoints of
the interface row form a DA pair in the lower half. -/
theorem lowerLayer_degenerateAwarePair_rowEndpoints_of_cut_eq_t0
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (witness : Vertex) (hdimension : layer.dimension = 3)
    (hpositive : layer.PositiveCapacities)
    (hcoordinate : current.coordinate = 0)
    (hcut : current.cut = layer.t0 0)
    (hwitness : layer.IsVertex witness)
    (hwitnessRow : layer.coordinate witness 0 = current.cut) :
    current.lowerLayer.DegenerateAwarePair
      (layer.rowLowerEndpoint current.cut)
      (layer.rowUpperEndpoint current.cut) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have hb : 0 < b := by
    simpa [dimension, capacity, hcapacities] using
      hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc : 0 < c := by
    simpa [dimension, capacity, hcapacities] using
      hpositive ⟨2, by simp [dimension, hcapacities]⟩
  have hbounds := isVertex_planar_bounds layer .view012 witness hdimension hwitness
  have hrowLower : layer.rowLower .view012 ≤ current.cut := by
    simpa [OrderedPlanarView.rowCoordinate, hwitnessRow] using hbounds.1
  have hrowUpper : current.cut ≤ layer.rowUpper .view012 := by
    simpa [OrderedPlanarView.rowCoordinate, hwitnessRow] using hbounds.2.1
  have hlowerParent := rowLowerEndpoint_isVertex layer current.cut hdimension
    hrowLower hrowUpper
  have hupperParent := rowUpperEndpoint_isVertex layer current.cut hdimension
    hrowLower hrowUpper
  have hlowerHalf : current.lowerLayer.IsVertex
      (layer.rowLowerEndpoint current.cut) :=
    current.lowerLayer_isVertex_of_onLowerSide _ ⟨hlowerParent, by
      simp [hcoordinate, rowLowerEndpoint, coordinate]⟩
  have hupperHalf : current.lowerLayer.IsVertex
      (layer.rowUpperEndpoint current.cut) :=
    current.lowerLayer_isVertex_of_onLowerSide _ ⟨hupperParent, by
      simp [hcoordinate, rowUpperEndpoint, coordinate]⟩
  by_cases hcutZero : current.cut = 0
  · have hlowerCapacities : current.lowerLayer.capacities = [0, b, c] := by
      simp [LayerCut.lowerLayer, hcoordinate, hcutZero, hcapacities, replaceAt]
    have hlowerEndpoint : current.lowerLayer.rowLowerEndpoint 0 =
        layer.rowLowerEndpoint current.cut := by
      simp [rowLowerEndpoint, columnLower, LayerCut.lowerLayer, hcoordinate,
        hcutZero, hcapacities, capacity, replaceAt,
        OrderedPlanarView.residualCoordinate]
    have hupperEndpoint : current.lowerLayer.rowUpperEndpoint 0 =
        layer.rowUpperEndpoint current.cut := by
      simp [rowUpperEndpoint, columnUpper, LayerCut.lowerLayer, hcoordinate,
        hcutZero, hcapacities, capacity, replaceAt,
        OrderedPlanarView.columnCoordinate]
    rw [← hlowerEndpoint] at hlowerHalf
    rw [← hupperEndpoint] at hupperHalf
    rw [← hlowerEndpoint, ← hupperEndpoint]
    exact degenerateAwarePair_rowEndpoints_of_zero_first_capacity
      current.lowerLayer b c hlowerCapacities hb hc hlowerHalf hupperHalf
  · have hcutPositive : 0 < current.cut := Nat.pos_of_ne_zero hcutZero
    have hrank : layer.rank = current.cut + b + c := by
      simp [t0, totalCapacity, capacity, hcapacities] at hcut
      omega
    have hlowerTotal : current.lowerLayer.totalCapacity = current.cut + b + c := by
      simp [LayerCut.lowerLayer, totalCapacity, hcoordinate, hcapacities,
        replaceAt]
      omega
    have hsingleton : current.lowerLayer.IsSingleton :=
      current.lowerLayer.isSingleton_of_rank_eq_totalCapacity (by
        change layer.rank = current.lowerLayer.totalCapacity
        rw [hlowerTotal, hrank])
    exact da_of_collapsed_half current.lowerLayer _ _ hlowerHalf hupperHalf
      (Or.inl hsingleton)

theorem lowerLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_eq_t0
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (witness : Vertex) (hdimension : layer.dimension = 3)
    (hpositive : layer.PositiveCapacities)
    (hcoordinate : current.coordinate = 0)
    (hcut : current.cut = layer.t0 0)
    (hwitness : layer.IsVertex witness)
    (hwitnessRow : layer.coordinate witness 0 = current.cut) :
    current.lowerLayer.DegenerateAwarePair
      (layer.rowUpperEndpoint current.cut)
      (layer.rowLowerEndpoint current.cut) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have hb : 0 < b := by
    simpa [dimension, capacity, hcapacities] using
      hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc : 0 < c := by
    simpa [dimension, capacity, hcapacities] using
      hpositive ⟨2, by simp [dimension, hcapacities]⟩
  have hbounds := isVertex_planar_bounds layer .view012 witness hdimension hwitness
  have hrowLower : layer.rowLower .view012 ≤ current.cut := by
    simpa [OrderedPlanarView.rowCoordinate, hwitnessRow] using hbounds.1
  have hrowUpper : current.cut ≤ layer.rowUpper .view012 := by
    simpa [OrderedPlanarView.rowCoordinate, hwitnessRow] using hbounds.2.1
  have hlowerParent := rowLowerEndpoint_isVertex layer current.cut hdimension
    hrowLower hrowUpper
  have hupperParent := rowUpperEndpoint_isVertex layer current.cut hdimension
    hrowLower hrowUpper
  have hlowerHalf : current.lowerLayer.IsVertex
      (layer.rowLowerEndpoint current.cut) :=
    current.lowerLayer_isVertex_of_onLowerSide _ ⟨hlowerParent, by
      simp [hcoordinate, rowLowerEndpoint, coordinate]⟩
  have hupperHalf : current.lowerLayer.IsVertex
      (layer.rowUpperEndpoint current.cut) :=
    current.lowerLayer_isVertex_of_onLowerSide _ ⟨hupperParent, by
      simp [hcoordinate, rowUpperEndpoint, coordinate]⟩
  by_cases hcutZero : current.cut = 0
  · have hlowerCapacities : current.lowerLayer.capacities = [0, b, c] := by
      simp [LayerCut.lowerLayer, hcoordinate, hcutZero, hcapacities, replaceAt]
    have hlowerEndpoint : current.lowerLayer.rowLowerEndpoint 0 =
        layer.rowLowerEndpoint current.cut := by
      simp [rowLowerEndpoint, columnLower, LayerCut.lowerLayer, hcoordinate,
        hcutZero, hcapacities, capacity, replaceAt,
        OrderedPlanarView.residualCoordinate]
    have hupperEndpoint : current.lowerLayer.rowUpperEndpoint 0 =
        layer.rowUpperEndpoint current.cut := by
      simp [rowUpperEndpoint, columnUpper, LayerCut.lowerLayer, hcoordinate,
        hcutZero, hcapacities, capacity, replaceAt,
        OrderedPlanarView.columnCoordinate]
    rw [← hlowerEndpoint] at hlowerHalf
    rw [← hupperEndpoint] at hupperHalf
    rw [← hlowerEndpoint, ← hupperEndpoint]
    exact degenerateAwarePair_rowEndpoints_reverse_of_zero_first_capacity
      current.lowerLayer b c hlowerCapacities hb hc hlowerHalf hupperHalf
  · have hcutPositive : 0 < current.cut := Nat.pos_of_ne_zero hcutZero
    have hrank : layer.rank = current.cut + b + c := by
      simp [t0, totalCapacity, capacity, hcapacities] at hcut
      omega
    have hsingleton : current.lowerLayer.IsSingleton :=
      current.lowerLayer.isSingleton_of_rank_eq_totalCapacity (by
        change layer.rank = current.lowerLayer.totalCapacity
        simp [LayerCut.lowerLayer, totalCapacity, hcoordinate, hcapacities,
          replaceAt, hrank]
        omega)
    exact da_of_collapsed_half current.lowerLayer _ _ hupperHalf hlowerHalf
      (Or.inl hsingleton)

/-- At an extremal upper coordinate-zero cut, the translated concrete row
endpoints form a DA pair in the upper half. -/
theorem upperLayer_degenerateAwarePair_rowEndpoints_of_cut_succ_eq_t1
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (witness : Vertex) (hdimension : layer.dimension = 3)
    (hpositive : layer.PositiveCapacities)
    (hcoordinate : current.coordinate = 0)
    (hcut : current.cut + 1 = layer.t1 0)
    (hwitness : layer.IsVertex witness)
    (hwitnessRow : layer.coordinate witness 0 = current.cut + 1) :
    current.upperLayer.DegenerateAwarePair
      (current.translateUpper (layer.rowLowerEndpoint (current.cut + 1)))
      (current.translateUpper (layer.rowUpperEndpoint (current.cut + 1))) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have hb : 0 < b := by
    simpa [dimension, capacity, hcapacities] using
      hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc : 0 < c := by
    simpa [dimension, capacity, hcapacities] using
      hpositive ⟨2, by simp [dimension, hcapacities]⟩
  have hbounds := isVertex_planar_bounds layer .view012 witness hdimension hwitness
  have hrowLower : layer.rowLower .view012 ≤ current.cut + 1 := by
    simpa [OrderedPlanarView.rowCoordinate, hwitnessRow] using hbounds.1
  have hrowUpper : current.cut + 1 ≤ layer.rowUpper .view012 := by
    simpa [OrderedPlanarView.rowCoordinate, hwitnessRow] using hbounds.2.1
  have hlowerParent := rowLowerEndpoint_isVertex layer (current.cut + 1)
    hdimension hrowLower hrowUpper
  have hupperParent := rowUpperEndpoint_isVertex layer (current.cut + 1)
    hdimension hrowLower hrowUpper
  have hlowerHalf : current.upperLayer.IsVertex
      (current.translateUpper (layer.rowLowerEndpoint (current.cut + 1))) :=
    current.upperLayer_isVertex_translateUpper _ ⟨hlowerParent, by
      simp [hcoordinate, rowLowerEndpoint, coordinate]⟩
  have hupperHalf : current.upperLayer.IsVertex
      (current.translateUpper (layer.rowUpperEndpoint (current.cut + 1))) :=
    current.upperLayer_isVertex_translateUpper _ ⟨hupperParent, by
      simp [hcoordinate, rowUpperEndpoint, coordinate]⟩
  by_cases hfirstZero : layer.capacity 0 - current.cut - 1 = 0
  · have hfirstZeroA : a - current.cut - 1 = 0 := by
      simpa [capacity, hcapacities] using hfirstZero
    have hupperCapacities : current.upperLayer.capacities = [0, b, c] := by
      simp [LayerCut.upperLayer, hcoordinate, hcapacities, capacity,
        hfirstZeroA, replaceAt]
    have hlowerEndpoint : current.upperLayer.rowLowerEndpoint 0 =
        current.translateUpper (layer.rowLowerEndpoint (current.cut + 1)) := by
      simp [rowLowerEndpoint, columnLower, LayerCut.upperLayer,
        LayerCut.translateUpper, hcoordinate, hcapacities, capacity,
        hfirstZeroA, replaceAt,
        coordinate, OrderedPlanarView.residualCoordinate]
      omega
    have hupperEndpoint : current.upperLayer.rowUpperEndpoint 0 =
        current.translateUpper (layer.rowUpperEndpoint (current.cut + 1)) := by
      simp [rowUpperEndpoint, columnUpper, LayerCut.upperLayer,
        LayerCut.translateUpper, hcoordinate, hcapacities, capacity,
        hfirstZeroA, replaceAt,
        coordinate, OrderedPlanarView.columnCoordinate]
      omega
    rw [← hlowerEndpoint] at hlowerHalf
    rw [← hupperEndpoint] at hupperHalf
    rw [← hlowerEndpoint, ← hupperEndpoint]
    exact degenerateAwarePair_rowEndpoints_of_zero_first_capacity
      current.upperLayer b c hupperCapacities hb hc hlowerHalf hupperHalf
  · have hcutMin : current.cut + 1 = min a layer.rank := by
      simpa [t1, capacity, hcapacities] using hcut
    have hrank : layer.rank = current.cut + 1 := by
      by_cases haRank : a ≤ layer.rank
      · rw [min_eq_left haRank] at hcutMin
        exfalso
        apply hfirstZero
        simpa [capacity, hcapacities] using
          (show a - current.cut - 1 = 0 by omega)
      · have hrankA : layer.rank ≤ a := by omega
        rw [min_eq_right hrankA] at hcutMin
        exact hcutMin.symm
    have hsingleton : current.upperLayer.IsSingleton :=
      current.upperLayer.isSingleton_of_rank_eq_zero (by
        simp [LayerCut.upperLayer, hrank])
    exact da_of_collapsed_half current.upperLayer _ _ hlowerHalf hupperHalf
      (Or.inl hsingleton)

theorem upperLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_succ_eq_t1
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (witness : Vertex) (hdimension : layer.dimension = 3)
    (hpositive : layer.PositiveCapacities)
    (hcoordinate : current.coordinate = 0)
    (hcut : current.cut + 1 = layer.t1 0)
    (hwitness : layer.IsVertex witness)
    (hwitnessRow : layer.coordinate witness 0 = current.cut + 1) :
    current.upperLayer.DegenerateAwarePair
      (current.translateUpper (layer.rowUpperEndpoint (current.cut + 1)))
      (current.translateUpper (layer.rowLowerEndpoint (current.cut + 1))) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have hb : 0 < b := by
    simpa [dimension, capacity, hcapacities] using
      hpositive ⟨1, by simp [dimension, hcapacities]⟩
  have hc : 0 < c := by
    simpa [dimension, capacity, hcapacities] using
      hpositive ⟨2, by simp [dimension, hcapacities]⟩
  have hbounds := isVertex_planar_bounds layer .view012 witness hdimension hwitness
  have hrowLower : layer.rowLower .view012 ≤ current.cut + 1 := by
    simpa [OrderedPlanarView.rowCoordinate, hwitnessRow] using hbounds.1
  have hrowUpper : current.cut + 1 ≤ layer.rowUpper .view012 := by
    simpa [OrderedPlanarView.rowCoordinate, hwitnessRow] using hbounds.2.1
  have hlowerParent := rowLowerEndpoint_isVertex layer (current.cut + 1)
    hdimension hrowLower hrowUpper
  have hupperParent := rowUpperEndpoint_isVertex layer (current.cut + 1)
    hdimension hrowLower hrowUpper
  have hlowerHalf : current.upperLayer.IsVertex
      (current.translateUpper (layer.rowLowerEndpoint (current.cut + 1))) :=
    current.upperLayer_isVertex_translateUpper _ ⟨hlowerParent, by
      simp [hcoordinate, rowLowerEndpoint, coordinate]⟩
  have hupperHalf : current.upperLayer.IsVertex
      (current.translateUpper (layer.rowUpperEndpoint (current.cut + 1))) :=
    current.upperLayer_isVertex_translateUpper _ ⟨hupperParent, by
      simp [hcoordinate, rowUpperEndpoint, coordinate]⟩
  by_cases hfirstZero : layer.capacity 0 - current.cut - 1 = 0
  · have hfirstZeroA : a - current.cut - 1 = 0 := by
      simpa [capacity, hcapacities] using hfirstZero
    have hupperCapacities : current.upperLayer.capacities = [0, b, c] := by
      simp [LayerCut.upperLayer, hcoordinate, hcapacities, capacity,
        hfirstZeroA, replaceAt]
    have hlowerEndpoint : current.upperLayer.rowLowerEndpoint 0 =
        current.translateUpper (layer.rowLowerEndpoint (current.cut + 1)) := by
      simp [rowLowerEndpoint, columnLower, LayerCut.upperLayer,
        LayerCut.translateUpper, hcoordinate, hcapacities, capacity,
        hfirstZeroA, replaceAt,
        coordinate, OrderedPlanarView.residualCoordinate]
      omega
    have hupperEndpoint : current.upperLayer.rowUpperEndpoint 0 =
        current.translateUpper (layer.rowUpperEndpoint (current.cut + 1)) := by
      simp [rowUpperEndpoint, columnUpper, LayerCut.upperLayer,
        LayerCut.translateUpper, hcoordinate, hcapacities, capacity,
        hfirstZeroA, replaceAt,
        coordinate, OrderedPlanarView.columnCoordinate]
      omega
    rw [← hlowerEndpoint] at hlowerHalf
    rw [← hupperEndpoint] at hupperHalf
    rw [← hlowerEndpoint, ← hupperEndpoint]
    exact degenerateAwarePair_rowEndpoints_reverse_of_zero_first_capacity
      current.upperLayer b c hupperCapacities hb hc hlowerHalf hupperHalf
  · have hcutMin : current.cut + 1 = min a layer.rank := by
      simpa [t1, capacity, hcapacities] using hcut
    have hrank : layer.rank = current.cut + 1 := by
      by_cases haRank : a ≤ layer.rank
      · rw [min_eq_left haRank] at hcutMin
        exfalso
        apply hfirstZero
        simpa [capacity, hcapacities] using
          (show a - current.cut - 1 = 0 by omega)
      · have hrankA : layer.rank ≤ a := by omega
        rw [min_eq_right hrankA] at hcutMin
        exact hcutMin.symm
    have hsingleton : current.upperLayer.IsSingleton :=
      current.upperLayer.isSingleton_of_rank_eq_zero (by
        simp [LayerCut.upperLayer, hrank])
    exact da_of_collapsed_half current.upperLayer _ _ hupperHalf hlowerHalf
      (Or.inl hsingleton)

/-- The noncollapsed lower side of an extremal unit-gap cut is a genuine
positive proper three-dimensional half. -/
theorem lowerLayer_positive_proper_effective_of_t0_lt_cut
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (ht0 : layer.t0 current.coordinate < current.cut) :
    current.lowerLayer.PositiveCapacities ∧
      current.lowerLayer.ProperRank ∧
      current.lowerLayer.effectiveDimension = 3 := by
  have hhalfPositive := lowerLayer_positiveCapacities layer current hpositive ht0
  have hhalfProper := lowerLayer_properRank layer current hproper ht0
  have hhalfDimension := current.lowerLayer_dimension.trans hdimension
  exact ⟨hhalfPositive, hhalfProper,
    effectiveDimension_eq_three_of_positive_dimension_three
      current.lowerLayer hhalfPositive hhalfDimension⟩

/-- The noncollapsed upper side of an extremal unit-gap cut is a genuine
positive proper three-dimensional half. -/
theorem upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (ht1 : current.cut + 1 < layer.t1 current.coordinate) :
    current.upperLayer.PositiveCapacities ∧
      current.upperLayer.ProperRank ∧
      current.upperLayer.effectiveDimension = 3 := by
  have hhalfPositive := upperLayer_positiveCapacities layer current hpositive ht1
  have hhalfProper := upperLayer_properRank layer current hproper ht1
  have hhalfDimension := current.upperLayer_dimension.trans hdimension
  exact ⟨hhalfPositive, hhalfProper,
    effectiveDimension_eq_three_of_positive_dimension_three
      current.upperLayer hhalfPositive hhalfDimension⟩

/-- First forward rail neighbor: gain coordinate zero and lose coordinate one. -/
theorem crossingEdge_zero_gain_loss_one
    (layer : BoundedCompositionLayer) (cut column residual : Nat)
    (current : LayerCut layer) (hdimension : layer.dimension = 3)
    (hcurrentCoordinate : current.coordinate = 0)
    (hcurrentCut : current.cut = cut)
    (hlower : layer.IsVertex [cut, column, residual])
    (hupper : layer.IsVertex [cut + 1, column - 1, residual])
    (hcolumn : 0 < column) :
    current.CrossingEdge [cut, column, residual]
      [cut + 1, column - 1, residual] := by
  refine ⟨⟨hlower, hupper, Or.inl
    (unitTransfer_gain_zero_loss_one layer cut column residual hdimension
      hcolumn)⟩, ?_, ?_⟩
  · simp [hcurrentCoordinate, hcurrentCut, coordinate]
  · simp [hcurrentCoordinate, hcurrentCut, coordinate]

/-- Second forward rail neighbor: gain coordinate zero and lose coordinate two. -/
theorem crossingEdge_zero_gain_loss_two
    (layer : BoundedCompositionLayer) (cut column residual : Nat)
    (current : LayerCut layer) (hdimension : layer.dimension = 3)
    (hcurrentCoordinate : current.coordinate = 0)
    (hcurrentCut : current.cut = cut)
    (hlower : layer.IsVertex [cut, column, residual])
    (hupper : layer.IsVertex [cut + 1, column, residual - 1])
    (hresidual : 0 < residual) :
    current.CrossingEdge [cut, column, residual]
      [cut + 1, column, residual - 1] := by
  refine ⟨⟨hlower, hupper, Or.inl
    (unitTransfer_gain_zero_loss_two layer cut column residual hdimension
      hresidual)⟩, ?_, ?_⟩
  · simp [hcurrentCoordinate, hcurrentCut, coordinate]
  · simp [hcurrentCoordinate, hcurrentCut, coordinate]

/-- Reverse form of the first rail edge, specified from its upper endpoint. -/
theorem crossingEdge_zero_reverse_loss_one
    (layer : BoundedCompositionLayer) (cut column residual : Nat)
    (current : LayerCut layer) (hdimension : layer.dimension = 3)
    (hcurrentCoordinate : current.coordinate = 0)
    (hcurrentCut : current.cut = cut)
    (hlower : layer.IsVertex [cut, column + 1, residual])
    (hupper : layer.IsVertex [cut + 1, column, residual]) :
    current.CrossingEdge [cut, column + 1, residual]
      [cut + 1, column, residual] := by
  simpa only [Nat.add_sub_cancel] using
    (crossingEdge_zero_gain_loss_one layer cut (column + 1) residual current
      hdimension hcurrentCoordinate hcurrentCut hlower hupper (by omega))

/-- Reverse form of the second rail edge, specified from its upper endpoint. -/
theorem crossingEdge_zero_reverse_loss_two
    (layer : BoundedCompositionLayer) (cut column residual : Nat)
    (current : LayerCut layer) (hdimension : layer.dimension = 3)
    (hcurrentCoordinate : current.coordinate = 0)
    (hcurrentCut : current.cut = cut)
    (hlower : layer.IsVertex [cut, column, residual + 1])
    (hupper : layer.IsVertex [cut + 1, column, residual]) :
    current.CrossingEdge [cut, column, residual + 1]
      [cut + 1, column, residual] := by
  simpa only [Nat.add_sub_cancel] using
    (crossingEdge_zero_gain_loss_two layer cut column (residual + 1) current
      hdimension hcurrentCoordinate hcurrentCut hlower hupper (by omega))

/-- Every vertex in the upper interface row has a reverse rail neighbor when
the lower interface row is nonempty.  The proof chooses coordinate one when
it has spare capacity and coordinate two otherwise. -/
theorem exists_crossingEdge_to_upperInterface_of_lower_row_nonempty
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (upperInterface lowerRowWitness : Vertex)
    (hdimension : layer.dimension = 3)
    (hcoordinate : current.coordinate = 0)
    (hupper : layer.IsVertex upperInterface)
    (hupperRow : layer.coordinate upperInterface 0 = current.cut + 1)
    (hlowerWitness : layer.IsVertex lowerRowWitness)
    (hlowerRow : layer.coordinate lowerRowWitness 0 = current.cut) :
    ∃ lowerInterface : Vertex,
      current.CrossingEdge lowerInterface upperInterface := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities layer upperInterface a b c
      hcapacities).1 hupper with ⟨x, hx, y, hy, z, hz, rfl, hupperSum⟩
  simp only [coordinate, List.getD_cons_zero] at hupperRow
  subst x
  rcases (isVertex_iff_of_three_capacities layer lowerRowWitness a b c
      hcapacities).1 hlowerWitness with
    ⟨x', hx', y', hy', z', hz', rfl, hlowerSum⟩
  simp only [coordinate, List.getD_cons_zero] at hlowerRow
  by_cases hySpare : y < b
  · have hlower : layer.IsVertex [current.cut, y + 1, z] :=
      (isVertex_iff_of_three_capacities layer [current.cut, y + 1, z]
        a b c hcapacities).2
        ⟨current.cut, by omega, y + 1, by omega, z, hz, rfl, by omega⟩
    refine ⟨[current.cut, y + 1, z], ?_⟩
    exact crossingEdge_zero_reverse_loss_one layer current.cut y z current
      hdimension hcoordinate rfl hlower (by simpa using hupper)
  · have hzSpare : z < c := by omega
    have hlower : layer.IsVertex [current.cut, y, z + 1] :=
      (isVertex_iff_of_three_capacities layer [current.cut, y, z + 1]
        a b c hcapacities).2
        ⟨current.cut, by omega, y, hy, z + 1, by omega, rfl, by omega⟩
    refine ⟨[current.cut, y, z + 1], ?_⟩
    exact crossingEdge_zero_reverse_loss_two layer current.cut y z current
      hdimension hcoordinate rfl hlower (by simpa using hupper)

/-- The lower-column endpoint of a nonterminal interface row always has the
explicit residual-loss rail edge to the next row. -/
theorem exists_crossingEdge_from_rowLowerEndpoint
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (hdimension : layer.dimension = 3)
    (hpositive : layer.PositiveCapacities)
    (hcoordinate : current.coordinate = 0)
    (hcutRank : current.cut < layer.rank)
    (hlower : layer.IsVertex (layer.rowLowerEndpoint current.cut)) :
    ∃ upperInterface : Vertex,
      current.CrossingEdge (layer.rowLowerEndpoint current.cut) upperInterface := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have hc : 0 < c := by
    simpa [dimension, capacity, hcapacities] using
      hpositive ⟨2, by simp [dimension, hcapacities]⟩
  let column := layer.rank - current.cut - c
  let residual := layer.rank - current.cut - column
  have hlowerForm : layer.rowLowerEndpoint current.cut =
      [current.cut, column, residual] := by
    simp [rowLowerEndpoint, columnLower, capacity, hcapacities, column,
      residual, OrderedPlanarView.residualCoordinate]
  have hlowerKnown : layer.IsVertex [current.cut, column, residual] := by
    simpa [hlowerForm] using hlower
  have hcutA : current.cut < a := by
    simpa [hcoordinate, capacity, hcapacities] using current.cut_lt_capacity
  have hcolumnB := coordinate_le_capacity_of_isVertex_of_dimension_three
    layer [current.cut, column, residual] 1 hdimension (by omega) hlowerKnown
  have hresidualC := coordinate_le_capacity_of_isVertex_of_dimension_three
    layer [current.cut, column, residual] 2 hdimension (by omega) hlowerKnown
  have hcolumnB' : column ≤ b := by
    simpa [coordinate, capacity, hcapacities] using hcolumnB
  have hresidualC' : residual ≤ c := by
    simpa [coordinate, capacity, hcapacities] using hresidualC
  have hsum : current.cut + column + residual = layer.rank := by
    rw [isVertex_iff_forall₂] at hlowerKnown
    simpa [Nat.add_assoc] using hlowerKnown.2
  have hresidualPositive : 0 < residual := by
    simp [column, residual]
    omega
  have hupper : layer.IsVertex
      [current.cut + 1, column, residual - 1] :=
    (isVertex_iff_of_three_capacities layer
      [current.cut + 1, column, residual - 1] a b c hcapacities).2
      ⟨current.cut + 1, by omega, column, hcolumnB',
        residual - 1, by omega, rfl, by omega⟩
  refine ⟨[current.cut + 1, column, residual - 1], ?_⟩
  rw [hlowerForm]
  exact crossingEdge_zero_gain_loss_two layer current.cut column residual
    current hdimension hcoordinate rfl hlowerKnown
    hupper hresidualPositive

/-- The upper-column endpoint of a nonterminal interface row has one of the
two explicit forward rail edges to the next row. -/
theorem exists_crossingEdge_from_rowUpperEndpoint
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (hdimension : layer.dimension = 3)
    (hcoordinate : current.coordinate = 0)
    (hcutRank : current.cut < layer.rank)
    (hlower : layer.IsVertex (layer.rowUpperEndpoint current.cut)) :
    ∃ upperInterface : Vertex,
      current.CrossingEdge (layer.rowUpperEndpoint current.cut) upperInterface := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  let column := min b (layer.rank - current.cut)
  let residual := layer.rank - current.cut - column
  have hlowerForm : layer.rowUpperEndpoint current.cut =
      [current.cut, column, residual] := by
    simp [rowUpperEndpoint, columnUpper, capacity, hcapacities, column,
      residual, OrderedPlanarView.columnCoordinate]
  have hlowerKnown : layer.IsVertex [current.cut, column, residual] := by
    simpa [hlowerForm] using hlower
  have hcutA : current.cut < a := by
    simpa [hcoordinate, capacity, hcapacities] using current.cut_lt_capacity
  have hcolumnB := coordinate_le_capacity_of_isVertex_of_dimension_three
    layer [current.cut, column, residual] 1 hdimension (by omega) hlowerKnown
  have hresidualC := coordinate_le_capacity_of_isVertex_of_dimension_three
    layer [current.cut, column, residual] 2 hdimension (by omega) hlowerKnown
  have hcolumnB' : column ≤ b := by
    simpa [coordinate, capacity, hcapacities] using hcolumnB
  have hresidualC' : residual ≤ c := by
    simpa [coordinate, capacity, hcapacities] using hresidualC
  have hsum : current.cut + column + residual = layer.rank := by
    rw [isVertex_iff_forall₂] at hlowerKnown
    simpa [Nat.add_assoc] using hlowerKnown.2
  by_cases hcolumnPositive : 0 < column
  · have hupper : layer.IsVertex
        [current.cut + 1, column - 1, residual] :=
      (isVertex_iff_of_three_capacities layer
        [current.cut + 1, column - 1, residual] a b c hcapacities).2
        ⟨current.cut + 1, by omega, column - 1, by omega,
          residual, hresidualC', rfl, by omega⟩
    refine ⟨[current.cut + 1, column - 1, residual], ?_⟩
    rw [hlowerForm]
    exact crossingEdge_zero_gain_loss_one layer current.cut column residual
      current hdimension hcoordinate rfl hlowerKnown
      hupper hcolumnPositive
  · have hcolumnZero : column = 0 := by omega
    have hresidualPositive : 0 < residual := by omega
    have hupper : layer.IsVertex
        [current.cut + 1, column, residual - 1] :=
      (isVertex_iff_of_three_capacities layer
        [current.cut + 1, column, residual - 1] a b c hcapacities).2
        ⟨current.cut + 1, by omega, column, hcolumnB',
          residual - 1, by omega, rfl, by omega⟩
    refine ⟨[current.cut + 1, column, residual - 1], ?_⟩
    rw [hlowerForm]
    exact crossingEdge_zero_gain_loss_two layer current.cut column residual
      current hdimension hcoordinate rfl hlowerKnown
      hupper hresidualPositive

/-- A lower-extremal cut supplies the complete collapsed-side part of an E11
candidate: the opposite row endpoint, a crossing rail edge from it, and the
lower-half DA obligation. -/
theorem exists_lower_extremal_row_candidate
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (terminal : Vertex) (hdimension : layer.dimension = 3)
    (hpositive : layer.PositiveCapacities)
    (hcoordinate : current.coordinate = 0)
    (hcut : current.cut = layer.t0 0)
    (hcutRank : current.cut < layer.rank)
    (hterminal : layer.IsVertex terminal)
    (hterminalRow : layer.coordinate terminal 0 = current.cut)
    (hterminalEndpoint :
      terminal = layer.rowLowerEndpoint current.cut ∨
      terminal = layer.rowUpperEndpoint current.cut) :
    ∃ lowerInterface upperInterface : Vertex,
      current.CrossingEdge lowerInterface upperInterface ∧
      current.lowerLayer.DegenerateAwarePair terminal lowerInterface := by
  have hbounds := isVertex_planar_bounds layer .view012 terminal hdimension
    hterminal
  have hrowLower : layer.rowLower .view012 ≤ current.cut := by
    simpa [OrderedPlanarView.rowCoordinate, hterminalRow] using hbounds.1
  have hrowUpper : current.cut ≤ layer.rowUpper .view012 := by
    simpa [OrderedPlanarView.rowCoordinate, hterminalRow] using hbounds.2.1
  have hlowerVertex := rowLowerEndpoint_isVertex layer current.cut hdimension
    hrowLower hrowUpper
  have hupperVertex := rowUpperEndpoint_isVertex layer current.cut hdimension
    hrowLower hrowUpper
  rcases hterminalEndpoint with hterminalLower | hterminalUpper
  · rcases exists_crossingEdge_from_rowUpperEndpoint layer current hdimension
      hcoordinate hcutRank hupperVertex with ⟨upperInterface, hedge⟩
    refine ⟨layer.rowUpperEndpoint current.cut, upperInterface, hedge, ?_⟩
    simpa [hterminalLower] using
      lowerLayer_degenerateAwarePair_rowEndpoints_of_cut_eq_t0 layer current
        terminal hdimension hpositive hcoordinate hcut hterminal hterminalRow
  · rcases exists_crossingEdge_from_rowLowerEndpoint layer current hdimension
      hpositive hcoordinate hcutRank hlowerVertex with ⟨upperInterface, hedge⟩
    refine ⟨layer.rowLowerEndpoint current.cut, upperInterface, hedge, ?_⟩
    simpa [hterminalUpper] using
      lowerLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_eq_t0
        layer current terminal hdimension hpositive hcoordinate hcut hterminal
        hterminalRow

/-- An upper-extremal cut supplies the complete collapsed-side part of an E11
candidate, including the interface-first translated upper DA obligation. -/
theorem exists_upper_extremal_row_candidate
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (terminal lowerRowWitness : Vertex)
    (hdimension : layer.dimension = 3)
    (hpositive : layer.PositiveCapacities)
    (hcoordinate : current.coordinate = 0)
    (hcut : current.cut + 1 = layer.t1 0)
    (hterminal : layer.IsVertex terminal)
    (hterminalRow : layer.coordinate terminal 0 = current.cut + 1)
    (hlowerWitness : layer.IsVertex lowerRowWitness)
    (hlowerRow : layer.coordinate lowerRowWitness 0 = current.cut)
    (hterminalEndpoint :
      terminal = layer.rowLowerEndpoint (current.cut + 1) ∨
      terminal = layer.rowUpperEndpoint (current.cut + 1)) :
    ∃ lowerInterface upperInterface : Vertex,
      current.CrossingEdge lowerInterface upperInterface ∧
      current.upperLayer.DegenerateAwarePair
        (current.translateUpper upperInterface)
        (current.translateUpper terminal) := by
  have hbounds := isVertex_planar_bounds layer .view012 terminal hdimension
    hterminal
  have hrowLower : layer.rowLower .view012 ≤ current.cut + 1 := by
    simpa [OrderedPlanarView.rowCoordinate, hterminalRow] using hbounds.1
  have hrowUpper : current.cut + 1 ≤ layer.rowUpper .view012 := by
    simpa [OrderedPlanarView.rowCoordinate, hterminalRow] using hbounds.2.1
  have hlowerVertex := rowLowerEndpoint_isVertex layer (current.cut + 1)
    hdimension hrowLower hrowUpper
  have hupperVertex := rowUpperEndpoint_isVertex layer (current.cut + 1)
    hdimension hrowLower hrowUpper
  rcases hterminalEndpoint with hterminalLower | hterminalUpper
  · rcases exists_crossingEdge_to_upperInterface_of_lower_row_nonempty layer
      current (layer.rowUpperEndpoint (current.cut + 1)) lowerRowWitness
      hdimension hcoordinate hupperVertex (by simp) hlowerWitness hlowerRow with
      ⟨lowerInterface, hedge⟩
    refine ⟨lowerInterface, layer.rowUpperEndpoint (current.cut + 1), hedge, ?_⟩
    simpa [hterminalLower] using
      upperLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_succ_eq_t1
        layer current terminal hdimension hpositive hcoordinate hcut hterminal
        hterminalRow
  · rcases exists_crossingEdge_to_upperInterface_of_lower_row_nonempty layer
      current (layer.rowLowerEndpoint (current.cut + 1)) lowerRowWitness
      hdimension hcoordinate hlowerVertex (by simp) hlowerWitness hlowerRow with
      ⟨lowerInterface, hedge⟩
    refine ⟨lowerInterface, layer.rowLowerEndpoint (current.cut + 1), hedge, ?_⟩
    simpa [hterminalUpper] using
      upperLayer_degenerateAwarePair_rowEndpoints_of_cut_succ_eq_t1 layer
        current terminal hdimension hpositive hcoordinate hcut hterminal
        hterminalRow

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
