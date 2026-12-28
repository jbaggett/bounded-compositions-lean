/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSmallFactorCrossWitness
import BrualdiLean.RealizationGraph.TraversalT2.PlanarThinNormalForm
import Mathlib.Tactic

/-! # Traversal T2: concrete thin-rail bridge

This module connects the abstract covered-rail theorem to the actual equality,
Corridor, and SmallFactor* rejection predicates.  The cover implication is
fully symbolic, and the common-presentation reflection layer proves that both
concrete rejection sets are `TwoWindow`s at a proper interior cut.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- The exact `E/C/S` rejection predicate for one half and one interface
vertex. -/
def ECSRejected (half : BoundedCompositionLayer)
    (terminal interface : Vertex) : Prop :=
  terminal = interface ∨
    half.Corridor terminal interface ∨
    half.SmallFactorStar terminal interface

/-- Actual lower-half rejection indices for a chosen indexing of the lower
interface row. -/
noncomputable def lowerECSWindow
    {L : Nat} {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal : Vertex) (lowerInterface : Fin L → Vertex) :
    Finset (Fin L) := by
  classical
  exact Finset.univ.filter fun index =>
    cut.lowerLayer.ECSRejected lowerTerminal (lowerInterface index)

/-- Actual upper-half rejection indices.  The interface-first orientation is
the one used by the upper recursive endpoint obligation. -/
noncomputable def upperECSWindow
    {U : Nat} {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (upperTerminal : Vertex) (upperInterface : Fin U → Vertex) :
    Finset (Fin U) := by
  classical
  exact Finset.univ.filter fun index =>
    cut.upperLayer.ECSRejected
      (cut.translateUpper (upperInterface index))
      (cut.translateUpper upperTerminal)

@[simp] theorem mem_lowerECSWindow_iff
    {L : Nat} {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal : Vertex) (lowerInterface : Fin L → Vertex)
    (index : Fin L) :
    index ∈ lowerECSWindow cut lowerTerminal lowerInterface ↔
      cut.lowerLayer.ECSRejected lowerTerminal (lowerInterface index) := by
  classical
  simp [lowerECSWindow]

@[simp] theorem mem_upperECSWindow_iff
    {U : Nat} {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (upperTerminal : Vertex) (upperInterface : Fin U → Vertex)
    (index : Fin U) :
    index ∈ upperECSWindow cut upperTerminal upperInterface ↔
      cut.upperLayer.ECSRejected
        (cut.translateUpper (upperInterface index))
        (cut.translateUpper upperTerminal) := by
  classical
  simp [upperECSWindow]

/-! ## The two concrete window classifications -/

/-- Rejections on any monotonically indexed extreme interface of the lower
half form a `TwoWindow`. -/
theorem lowerECSWindow_twoWindow
    {L : Nat} {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal : Vertex) (lowerInterface : Fin L → Vertex)
    (base : Nat)
    (hpositive : cut.lowerLayer.PositiveCapacities)
    (hproper : cut.lowerLayer.ProperRank)
    (hdimension : cut.lowerLayer.dimension = 3)
    (hterminal : cut.lowerLayer.IsVertex lowerTerminal)
    (hinterface : ∀ index, cut.lowerLayer.IsVertex (lowerInterface index))
    (hextreme :
      (∀ index, cut.lowerLayer.coordinate (lowerInterface index) 0 =
          cut.lowerLayer.coordinateMinimum 0) ∨
        (∀ index, cut.lowerLayer.coordinate (lowerInterface index) 0 =
          cut.lowerLayer.coordinateMaximum 0))
    (hindex : ∀ index, cut.lowerLayer.coordinate (lowerInterface index) 1 =
      base + index.val) :
    TwoWindow (lowerECSWindow cut lowerTerminal lowerInterface) := by
  apply twoWindow_of_pairwise_close
  intro first hfirst second hsecond
  rw [mem_lowerECSWindow_iff] at hfirst hsecond
  have hfirstRejected : lowerTerminal = lowerInterface first ∨
      cut.lowerLayer.BadStar lowerTerminal (lowerInterface first) := by
    simpa [ECSRejected, BadStar, or_assoc] using hfirst
  have hsecondRejected : lowerTerminal = lowerInterface second ∨
      cut.lowerLayer.BadStar lowerTerminal (lowerInterface second) := by
    simpa [ECSRejected, BadStar, or_assoc] using hsecond
  have hpairs :
      (cut.lowerLayer.coordinate (lowerInterface first) 0 =
          cut.lowerLayer.coordinateMinimum 0 ∧
        cut.lowerLayer.coordinate (lowerInterface second) 0 =
          cut.lowerLayer.coordinateMinimum 0) ∨
      (cut.lowerLayer.coordinate (lowerInterface first) 0 =
          cut.lowerLayer.coordinateMaximum 0 ∧
        cut.lowerLayer.coordinate (lowerInterface second) 0 =
          cut.lowerLayer.coordinateMaximum 0) := by
    rcases hextreme with hminimum | hmaximum
    · exact Or.inl ⟨hminimum first, hminimum second⟩
    · exact Or.inr ⟨hmaximum first, hmaximum second⟩
  have hclose := close_extreme_ecs_rejections cut.lowerLayer lowerTerminal
    (lowerInterface first) (lowerInterface second) hpositive hproper hdimension
    hterminal (hinterface first) (hinterface second) hpairs
    hfirstRejected hsecondRejected
  rw [hindex first, hindex second] at hclose
  omega

/-- The interface-first convention on the upper half gives the same
`TwoWindow`, using symmetry of the three rejection relations. -/
theorem upperECSWindow_twoWindow
    {U : Nat} {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (upperTerminal : Vertex) (upperInterface : Fin U → Vertex)
    (base : Nat)
    (hpositive : cut.upperLayer.PositiveCapacities)
    (hproper : cut.upperLayer.ProperRank)
    (hdimension : cut.upperLayer.dimension = 3)
    (hterminal : cut.upperLayer.IsVertex (cut.translateUpper upperTerminal))
    (hinterface : ∀ index,
      cut.upperLayer.IsVertex (cut.translateUpper (upperInterface index)))
    (hextreme :
      (∀ index, cut.upperLayer.coordinate
          (cut.translateUpper (upperInterface index)) 0 =
            cut.upperLayer.coordinateMinimum 0) ∨
        (∀ index, cut.upperLayer.coordinate
          (cut.translateUpper (upperInterface index)) 0 =
            cut.upperLayer.coordinateMaximum 0))
    (hindex : ∀ index, cut.upperLayer.coordinate
      (cut.translateUpper (upperInterface index)) 1 = base + index.val) :
    TwoWindow (upperECSWindow cut upperTerminal upperInterface) := by
  apply twoWindow_of_pairwise_close
  intro first hfirst second hsecond
  rw [mem_upperECSWindow_iff] at hfirst hsecond
  have reverseRejected (index : Fin U)
      (hrejected : cut.upperLayer.ECSRejected
        (cut.translateUpper (upperInterface index))
        (cut.translateUpper upperTerminal)) :
      cut.translateUpper upperTerminal = cut.translateUpper (upperInterface index) ∨
        cut.upperLayer.BadStar (cut.translateUpper upperTerminal)
          (cut.translateUpper (upperInterface index)) := by
    rcases hrejected with hequal | hcorridor | hsmall
    · exact Or.inl hequal.symm
    · exact Or.inr (badStar_symm cut.upperLayer _ _ (Or.inl hcorridor))
    · exact Or.inr (badStar_symm cut.upperLayer _ _ (Or.inr hsmall))
  have hfirstRejected := reverseRejected first hfirst
  have hsecondRejected := reverseRejected second hsecond
  have hpairs :
      (cut.upperLayer.coordinate (cut.translateUpper (upperInterface first)) 0 =
          cut.upperLayer.coordinateMinimum 0 ∧
        cut.upperLayer.coordinate (cut.translateUpper (upperInterface second)) 0 =
          cut.upperLayer.coordinateMinimum 0) ∨
      (cut.upperLayer.coordinate (cut.translateUpper (upperInterface first)) 0 =
          cut.upperLayer.coordinateMaximum 0 ∧
        cut.upperLayer.coordinate (cut.translateUpper (upperInterface second)) 0 =
          cut.upperLayer.coordinateMaximum 0) := by
    rcases hextreme with hminimum | hmaximum
    · exact Or.inl ⟨hminimum first, hminimum second⟩
    · exact Or.inr ⟨hmaximum first, hmaximum second⟩
  have hclose := close_extreme_ecs_rejections cut.upperLayer
    (cut.translateUpper upperTerminal)
    (cut.translateUpper (upperInterface first))
    (cut.translateUpper (upperInterface second)) hpositive hproper hdimension
    hterminal (hinterface first) (hinterface second) hpairs
    hfirstRejected hsecondRejected
  rw [hindex first, hindex second] at hclose
  omega

/-! ## Canonical interface indexers and the concrete rail -/

/-- The canonical vertex at a local index in a coordinate-zero row. -/
def canonicalRowVertex (layer : BoundedCompositionLayer) (row : Nat)
    (index : Fin (layer.rowLength .view012 row)) : Vertex :=
  [row, layer.columnLower .view012 row + index.val,
    layer.rank - row - (layer.columnLower .view012 row + index.val)]

@[simp] theorem coordinate_canonicalRowVertex_zero
    (layer : BoundedCompositionLayer) (row : Nat)
    (index : Fin (layer.rowLength .view012 row)) :
    layer.coordinate (layer.canonicalRowVertex row index) 0 = row := by
  simp [canonicalRowVertex, coordinate]

@[simp] theorem coordinate_canonicalRowVertex_one
    (layer : BoundedCompositionLayer) (row : Nat)
    (index : Fin (layer.rowLength .view012 row)) :
    layer.coordinate (layer.canonicalRowVertex row index) 1 =
      layer.columnLower .view012 row + index.val := by
  simp [canonicalRowVertex, coordinate]

/-- Every canonical local row index names a genuine layer vertex. -/
theorem canonicalRowVertex_isVertex
    (layer : BoundedCompositionLayer) (row : Nat)
    (index : Fin (layer.rowLength .view012 row))
    (hdimension : layer.dimension = 3)
    (hrowLower : layer.rowLower .view012 ≤ row)
    (hrowUpper : row ≤ layer.rowUpper .view012) :
    layer.IsVertex (layer.canonicalRowVertex row index) := by
  let position : RowPosition :=
    ⟨row - layer.rowLower .view012, index.val⟩
  have hposition : position ∈ profileVertices (layer.rowProfile .view012) := by
    rw [mem_profileVertices_iff]
    have hrowIndex : position.row < (layer.rowProfile .view012).length := by
      simp [position, rowProfile, rowValues]
      omega
    refine ⟨hrowIndex, ?_⟩
    rw [rowProfile_getD_offset layer .view012 position.row hrowIndex]
    have hrowRestore : layer.rowLower .view012 + position.row = row := by
      simp [position]
      omega
    rw [hrowRestore]
    exact index.isLt
  obtain ⟨word, hword, hwordPosition⟩ :=
    exists_vertex_at_rowPosition layer .view012 position hdimension hposition
  have hwordEq : word = layer.canonicalRowVertex row index := by
    have hwordBounds := isVertex_planar_bounds layer .view012 word
      hdimension hword
    rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
    rcases (isVertex_iff_of_three_capacities layer word a b c hcapacities).1
        hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
    simp [position, rowPosition, canonicalRowVertex, coordinate, columnLower,
      rowLower, capacity, hcapacities, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]
      at hwordPosition hwordBounds hrowLower hrowUpper ⊢
    omega
  rwa [← hwordEq]

/-- Every normalized rail adjacency between consecutive canonical rows is
one of the two explicit crossing edges. -/
theorem crossingEdge_canonicalRowVertex_of_railAdj
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (ell : Fin 2)
    (hlowerRowLower : layer.rowLower .view012 ≤ current.cut)
    (hupperRowUpper : current.cut + 1 ≤ layer.rowUpper .view012)
    (hdimension : layer.dimension = 3)
    (hcoordinate : current.coordinate = 0)
    (hbase : layer.columnLower .view012 current.cut =
      layer.columnLower .view012 (current.cut + 1) + ell.val)
    (lower : Fin (layer.rowLength .view012 current.cut))
    (upper : Fin (layer.rowLength .view012 (current.cut + 1)))
    (hadjacent : RailAdj ell lower upper) :
    current.CrossingEdge (layer.canonicalRowVertex current.cut lower)
      (layer.canonicalRowVertex (current.cut + 1) upper) := by
  have hcutUpper : current.cut ≤ layer.rowUpper .view012 := by omega
  have hnextLower : layer.rowLower .view012 ≤ current.cut + 1 := by omega
  have hlower := canonicalRowVertex_isVertex layer current.cut lower hdimension
    hlowerRowLower hcutUpper
  have hupper := canonicalRowVertex_isVertex layer (current.cut + 1) upper
    hdimension hnextLower hupperRowUpper
  rcases hadjacent with hsame | hprevious
  · let column := layer.columnLower .view012 current.cut + lower.val
    let residual := layer.rank - current.cut - column
    have hupperForm : layer.canonicalRowVertex (current.cut + 1) upper =
        [current.cut + 1, column, residual - 1] := by
      simp [canonicalRowVertex, column, residual]
      omega
    have hlowerForm : layer.canonicalRowVertex current.cut lower =
        [current.cut, column, residual] := by
      simp [canonicalRowVertex, column, residual]
    have hupperSum :
        (layer.canonicalRowVertex (current.cut + 1) upper).sum = layer.rank := by
      exact of_decide_eq_true (List.mem_filter.mp hupper).2
    have hresidual : 0 < residual := by
      simp [canonicalRowVertex] at hupperSum
      omega
    rw [hlowerForm, hupperForm]
    exact crossingEdge_zero_gain_loss_two layer current.cut column residual
      current hdimension hcoordinate rfl (by simpa [hlowerForm] using hlower)
      (by simpa [hupperForm] using hupper) hresidual
  · let column := layer.columnLower .view012 current.cut + lower.val
    let residual := layer.rank - current.cut - column
    have hupperForm : layer.canonicalRowVertex (current.cut + 1) upper =
        [current.cut + 1, column - 1, residual] := by
      simp [canonicalRowVertex, column, residual]
      omega
    have hlowerForm : layer.canonicalRowVertex current.cut lower =
        [current.cut, column, residual] := by
      simp [canonicalRowVertex, column, residual]
    have hcolumn : 0 < column := by
      dsimp [column]
      omega
    rw [hlowerForm, hupperForm]
    exact crossingEdge_zero_gain_loss_one layer current.cut column residual
      current hdimension hcoordinate rfl (by simpa [hlowerForm] using hlower)
      (by simpa [hupperForm] using hupper) hcolumn

/-- The two endpoint steps supply the rail shift bits, the exact side-length
equation, and the reverse `RailAdj → CrossingEdge` bridge. -/
theorem exists_canonicalRailBits
    (layer : BoundedCompositionLayer) (current : LayerCut layer)
    (hlowerRowLower : layer.rowLower .view012 ≤ current.cut)
    (hupperRowUpper : current.cut + 1 ≤ layer.rowUpper .view012)
    (hdimension : layer.dimension = 3)
    (hcoordinate : current.coordinate = 0) :
    ∃ ell rho : Fin 2,
      layer.rowLength .view012 (current.cut + 1) + rho.val =
        layer.rowLength .view012 current.cut + ell.val ∧
      ∀ lower upper, RailAdj ell lower upper →
        current.CrossingEdge (layer.canonicalRowVertex current.cut lower)
          (layer.canonicalRowVertex (current.cut + 1) upper) := by
  have hcutUpper : current.cut ≤ layer.rowUpper .view012 := by omega
  have hnextLower : layer.rowLower .view012 ≤ current.cut + 1 := by omega
  have hcurrentColumns := columnLower_le_columnUpper_of_row_bounds layer
    .view012 current.cut hdimension hlowerRowLower hcutUpper
  have hnextColumns := columnLower_le_columnUpper_of_row_bounds layer
    .view012 (current.cut + 1) hdimension hnextLower hupperRowUpper
  rcases columnLower_step layer .view012 current.cut with hlower | hlower <;>
    rcases columnUpper_step layer .view012 current.cut with hupper | hupper
  · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ?_, ?_⟩
    · simp only [rowLength]
      rw [if_pos ⟨hnextLower, hupperRowUpper⟩,
        if_pos ⟨hlowerRowLower, hcutUpper⟩]
      omega
    · intro lower upper hadjacent
      exact crossingEdge_canonicalRowVertex_of_railAdj layer current
        ⟨0, by omega⟩ hlowerRowLower hupperRowUpper hdimension hcoordinate
        (by simpa using hlower.symm) lower upper hadjacent
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_⟩
    · simp only [rowLength]
      rw [if_pos ⟨hnextLower, hupperRowUpper⟩,
        if_pos ⟨hlowerRowLower, hcutUpper⟩]
      omega
    · intro lower upper hadjacent
      exact crossingEdge_canonicalRowVertex_of_railAdj layer current
        ⟨0, by omega⟩ hlowerRowLower hupperRowUpper hdimension hcoordinate
        (by simpa using hlower.symm) lower upper hadjacent
  · refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ?_, ?_⟩
    · simp only [rowLength]
      rw [if_pos ⟨hnextLower, hupperRowUpper⟩,
        if_pos ⟨hlowerRowLower, hcutUpper⟩]
      omega
    · intro lower upper hadjacent
      exact crossingEdge_canonicalRowVertex_of_railAdj layer current
        ⟨1, by omega⟩ hlowerRowLower hupperRowUpper hdimension hcoordinate
        (by simpa using hlower.symm) lower upper hadjacent
  · refine ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ?_, ?_⟩
    · simp only [rowLength]
      rw [if_pos ⟨hnextLower, hupperRowUpper⟩,
        if_pos ⟨hlowerRowLower, hcutUpper⟩]
      omega
    · intro lower upper hadjacent
      exact crossingEdge_canonicalRowVertex_of_railAdj layer current
        ⟨1, by omega⟩ hlowerRowLower hupperRowUpper hdimension hcoordinate
        (by simpa using hlower.symm) lower upper hadjacent

/-- The shared crossing-column lemma, expressed in normalized local indices.
The left-endpoint equation is exactly the definition of the rail bit `ell`. -/
theorem railAdj_of_crossingEdge_zero
    {L U : Nat} (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (ell : Fin 2) (lowerBase upperBase : Nat)
    (lower : Fin L) (upper : Fin U)
    (lowerInterface upperInterface : Vertex)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hbase : lowerBase = upperBase + ell.val)
    (hlowerColumn :
      layer.coordinate lowerInterface 1 = lowerBase + lower.val)
    (hupperColumn :
      layer.coordinate upperInterface 1 = upperBase + upper.val)
    (hedge : cut.CrossingEdge lowerInterface upperInterface) :
    RailAdj ell lower upper := by
  have hcolumns := crossing_column_alternatives_zero layer cut
    lowerInterface upperInterface hdimension hcoordinate hedge
  simp only [RailAdj]
  rcases hcolumns with hsame | hdrop
  · left
    omega
  · right
    omega

/-- If every normalized rail pair is an actual crossing edge and every such
edge fails one of the two recursive endpoint obligations, the concrete E/C/S
windows form an `IsVertexCoverOn`. -/
theorem ecsWindows_isVertexCoverOn
    {L U : Nat} {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (ell : Fin 2) (lowerTerminal upperTerminal : Vertex)
    (lowerInterface : Fin L → Vertex) (upperInterface : Fin U → Vertex)
    (hrailEdge : ∀ lower upper, RailAdj ell lower upper →
      cut.CrossingEdge (lowerInterface lower) (upperInterface upper))
    (hfailed : ∀ lower upper,
      cut.CrossingEdge lower upper →
        cut.lowerLayer.ECSRejected lowerTerminal lower ∨
          cut.upperLayer.ECSRejected
            (cut.translateUpper upper) (cut.translateUpper upperTerminal)) :
    Brualdi.KonigDuality.IsVertexCoverOn
      (RailAdj ell) Finset.univ Finset.univ
      (lowerECSWindow cut lowerTerminal lowerInterface)
      (upperECSWindow cut upperTerminal upperInterface) := by
  classical
  refine ⟨Finset.subset_univ _, Finset.subset_univ _, ?_⟩
  intro lower _ upper _ hadjacent
  have hfailure := hfailed (lowerInterface lower) (upperInterface upper)
    (hrailEdge lower upper hadjacent)
  simpa using hfailure

/-- The concrete bridge to the abstract length bound.  The `TwoWindow`
hypotheses are stated on the actual E/C/S filters, while the vertex-cover
hypothesis is derived above from actual crossing-edge failure. -/
theorem ecsRail_le_four_of_twoWindows
    {L U : Nat} {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (ell rho : Fin 2) (lowerTerminal upperTerminal : Vertex)
    (lowerInterface : Fin L → Vertex) (upperInterface : Fin U → Vertex)
    (hlen : U + rho.val = L + ell.val)
    (hlowerWindow : TwoWindow
      (lowerECSWindow cut lowerTerminal lowerInterface))
    (hupperWindow : TwoWindow
      (upperECSWindow cut upperTerminal upperInterface))
    (hrailEdge : ∀ lower upper, RailAdj ell lower upper →
      cut.CrossingEdge (lowerInterface lower) (upperInterface upper))
    (hfailed : ∀ lower upper,
      cut.CrossingEdge lower upper →
        cut.lowerLayer.ECSRejected lowerTerminal lower ∨
          cut.upperLayer.ECSRejected
            (cut.translateUpper upper) (cut.translateUpper upperTerminal)) :
    L ≤ 4 ∧ U ≤ 4 := by
  apply railCover_twoWindows_le_four L U ell rho hlen
    (lowerECSWindow cut lowerTerminal lowerInterface)
    (upperECSWindow cut upperTerminal upperInterface)
    hlowerWindow hupperWindow
  exact ecsWindows_isVertexCoverOn cut ell lowerTerminal upperTerminal
    lowerInterface upperInterface hrailEdge hfailed

/-- Canonical lower-row specialization of `lowerECSWindow_twoWindow`. -/
theorem lowerECSWindow_canonical_twoWindow
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal : Vertex)
    (hlowerRowLower : layer.rowLower .view012 ≤ cut.cut)
    (hupperRowUpper : cut.cut + 1 ≤ layer.rowUpper .view012)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hpositive : cut.lowerLayer.PositiveCapacities)
    (hproper : cut.lowerLayer.ProperRank)
    (hterminal : cut.lowerLayer.IsVertex lowerTerminal) :
    TwoWindow
      (lowerECSWindow cut lowerTerminal
        (layer.canonicalRowVertex cut.cut)) := by
  have hparentVertex (index : Fin (layer.rowLength .view012 cut.cut)) :
      layer.IsVertex (layer.canonicalRowVertex cut.cut index) :=
    canonicalRowVertex_isVertex layer cut.cut index hdimension
      hlowerRowLower (by omega)
  have hinterface (index : Fin (layer.rowLength .view012 cut.cut)) :
      cut.lowerLayer.IsVertex (layer.canonicalRowVertex cut.cut index) := by
    apply LayerCut.lowerLayer_isVertex_of_onLowerSide cut
    exact ⟨hparentVertex index, by rw [hcoordinate]; simp⟩
  have hlowerDimension : cut.lowerLayer.dimension = 3 :=
    (LayerCut.lowerLayer_dimension cut).trans hdimension
  apply lowerECSWindow_twoWindow cut lowerTerminal
    (layer.canonicalRowVertex cut.cut)
    (layer.columnLower .view012 cut.cut) hpositive hproper
    hlowerDimension hterminal hinterface
  · right
    intro index
    have hbound := coordinate_le_coordinateMaximum_of_isVertex
      cut.lowerLayer 0 (layer.canonicalRowVertex cut.cut index)
      hlowerDimension (by omega) (hinterface index)
    have hmaximumLe : cut.lowerLayer.coordinateMaximum 0 ≤
        cut.lowerLayer.capacity 0 := Nat.min_le_left _ _
    have hcapacity : cut.lowerLayer.capacity 0 = cut.cut := by
      rw [← hcoordinate]
      exact LayerCut.lowerLayer_capacity_self cut
    have hword : cut.lowerLayer.coordinate
        (layer.canonicalRowVertex cut.cut index) 0 = cut.cut := by
      change layer.coordinate (layer.canonicalRowVertex cut.cut index) 0 = cut.cut
      simp
    omega
  · intro index
    change layer.coordinate (layer.canonicalRowVertex cut.cut index) 1 =
      layer.columnLower .view012 cut.cut + index.val
    simp

/-- Canonical translated upper-row specialization of
`upperECSWindow_twoWindow`. -/
theorem upperECSWindow_canonical_twoWindow
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (upperTerminal : Vertex)
    (hlowerRowLower : layer.rowLower .view012 ≤ cut.cut)
    (hupperRowUpper : cut.cut + 1 ≤ layer.rowUpper .view012)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hpositive : cut.upperLayer.PositiveCapacities)
    (hproper : cut.upperLayer.ProperRank)
    (hterminal : cut.upperLayer.IsVertex (cut.translateUpper upperTerminal)) :
    TwoWindow
      (upperECSWindow cut upperTerminal
        (layer.canonicalRowVertex (cut.cut + 1))) := by
  have hparentVertex
      (index : Fin (layer.rowLength .view012 (cut.cut + 1))) :
      layer.IsVertex (layer.canonicalRowVertex (cut.cut + 1) index) :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) index hdimension
      (by omega) hupperRowUpper
  have hinterface
      (index : Fin (layer.rowLength .view012 (cut.cut + 1))) :
      cut.upperLayer.IsVertex
        (cut.translateUpper (layer.canonicalRowVertex (cut.cut + 1) index)) := by
    apply LayerCut.upperLayer_isVertex_translateUpper cut
    exact ⟨hparentVertex index, by rw [hcoordinate]; simp⟩
  have hupperDimension : cut.upperLayer.dimension = 3 :=
    (LayerCut.upperLayer_dimension cut).trans hdimension
  apply upperECSWindow_twoWindow cut upperTerminal
    (layer.canonicalRowVertex (cut.cut + 1))
    (layer.columnLower .view012 (cut.cut + 1)) hpositive hproper
    hupperDimension hterminal hinterface
  · left
    intro index
    have hminimum := coordinateMinimum_le_coordinate_of_isVertex
      cut.upperLayer 0
      (cut.translateUpper (layer.canonicalRowVertex (cut.cut + 1) index))
      hupperDimension (by omega) (hinterface index)
    have hlength := layer.isVertex_length
      (layer.canonicalRowVertex (cut.cut + 1) index) (hparentVertex index)
    have hself := cut.translateUpper_coordinate_self
      (layer.canonicalRowVertex (cut.cut + 1) index) hlength
    have hzero : cut.upperLayer.coordinate
        (cut.translateUpper (layer.canonicalRowVertex (cut.cut + 1) index)) 0 =
          0 := by
      change layer.coordinate
        (cut.translateUpper (layer.canonicalRowVertex (cut.cut + 1) index)) 0 = 0
      rw [← hcoordinate]
      rw [hself, hcoordinate]
      simp
    omega
  · intro index
    have htranslated := cut.translateUpper_coordinate_of_ne
      (layer.canonicalRowVertex (cut.cut + 1) index) 1 (by omega)
    change layer.coordinate
      (cut.translateUpper (layer.canonicalRowVertex (cut.cut + 1) index)) 1 =
        layer.columnLower .view012 (cut.cut + 1) + index.val
    simpa using htranslated

/-- Canonical-row specialization of the concrete bridge.  The row-step
theorems discharge both shift bits, the side-length equation, and the
`RailAdj → CrossingEdge` premise; only the two analytic `TwoWindow`
classifications remain explicit. -/
theorem ecsCanonicalRail_le_four_of_twoWindows
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hlowerRowLower : layer.rowLower .view012 ≤ cut.cut)
    (hupperRowUpper : cut.cut + 1 ≤ layer.rowUpper .view012)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hlowerWindow : TwoWindow
      (lowerECSWindow cut lowerTerminal
        (layer.canonicalRowVertex cut.cut)))
    (hupperWindow : TwoWindow
      (upperECSWindow cut upperTerminal
        (layer.canonicalRowVertex (cut.cut + 1))))
    (hfailed : ∀ lower upper,
      cut.CrossingEdge lower upper →
        cut.lowerLayer.ECSRejected lowerTerminal lower ∨
          cut.upperLayer.ECSRejected
            (cut.translateUpper upper) (cut.translateUpper upperTerminal)) :
    layer.rowLength .view012 cut.cut ≤ 4 ∧
      layer.rowLength .view012 (cut.cut + 1) ≤ 4 := by
  obtain ⟨ell, rho, hlength, hrailEdge⟩ :=
    exists_canonicalRailBits layer cut hlowerRowLower hupperRowUpper
      hdimension hcoordinate
  exact ecsRail_le_four_of_twoWindows cut ell rho lowerTerminal upperTerminal
    (layer.canonicalRowVertex cut.cut)
    (layer.canonicalRowVertex (cut.cut + 1))
    hlength hlowerWindow hupperWindow hrailEdge hfailed

/-- Unconditional canonical-rail specialization: proper interior cuts make
both concrete E/C/S rejection filters `TwoWindow`s automatically. -/
theorem ecsCanonicalRail_le_four
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hlowerRowLower : layer.rowLower .view012 ≤ cut.cut)
    (hupperRowUpper : cut.cut + 1 ≤ layer.rowUpper .view012)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (ht0 : layer.t0 cut.coordinate < cut.cut)
    (ht1 : cut.cut + 1 < layer.t1 cut.coordinate)
    (hlowerTerminal : cut.OnLowerSide lowerTerminal)
    (hupperTerminal : cut.OnUpperSide upperTerminal)
    (hfailed : ∀ lower upper,
      cut.CrossingEdge lower upper →
        cut.lowerLayer.ECSRejected lowerTerminal lower ∨
          cut.upperLayer.ECSRejected
            (cut.translateUpper upper) (cut.translateUpper upperTerminal)) :
    layer.rowLength .view012 cut.cut ≤ 4 ∧
      layer.rowLength .view012 (cut.cut + 1) ≤ 4 := by
  have hlowerHalf := lowerLayer_positive_proper_effective_of_t0_lt_cut
    layer cut hpositive hproper hdimension ht0
  have hupperHalf := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer cut hpositive hproper hdimension ht1
  have hlowerTerminalHalf : cut.lowerLayer.IsVertex lowerTerminal :=
    LayerCut.lowerLayer_isVertex_of_onLowerSide cut lowerTerminal hlowerTerminal
  have hupperTerminalHalf : cut.upperLayer.IsVertex
      (cut.translateUpper upperTerminal) :=
    LayerCut.upperLayer_isVertex_translateUpper cut upperTerminal hupperTerminal
  apply ecsCanonicalRail_le_four_of_twoWindows layer cut lowerTerminal
    upperTerminal hlowerRowLower hupperRowUpper hdimension hcoordinate
  · exact lowerECSWindow_canonical_twoWindow layer cut lowerTerminal
      hlowerRowLower hupperRowUpper hdimension hcoordinate hlowerHalf.1
      hlowerHalf.2.1 hlowerTerminalHalf
  · exact upperECSWindow_canonical_twoWindow layer cut upperTerminal
      hlowerRowLower hupperRowUpper hdimension hcoordinate hupperHalf.1
      hupperHalf.2.1 hupperTerminalHalf
  · exact hfailed

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
