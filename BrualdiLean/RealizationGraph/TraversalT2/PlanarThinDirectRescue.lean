/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarThinDirectClassifier

/-! # Traversal T2: direct intrinsic thin-rail rescue

This module is the review boundary for the direct proof of the thin proper-rail
selector.  It contains the already-tractable arithmetic, finite, diagonal, and
assembly rungs.  The all-order saturation statement is deliberately stated but
not asserted or proved here.

The public surface is phrased only in terms of layers, cuts, crossing edges,
the concrete rejection predicates, `BadStar`, and the intrinsic rail outcomes.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-! ## Intrinsic shared-parent regimes

These four proofs replay the intrinsic arithmetic in a module which does not
depend on the retired thin classification stack.
-/

/-- Neither endpoint of the coordinate-zero interface interval decreases. -/
theorem directRailRegime_zero_zero
    (layer : BoundedCompositionLayer) (row : Nat)
    (hrowLower : layer.rowLower .view012 ≤ row)
    (hrowUpper : row + 1 ≤ layer.rowUpper .view012)
    (hlower : layer.columnLower .view012 row =
      layer.columnLower .view012 (row + 1))
    (hupper : layer.columnUpper .view012 row =
      layer.columnUpper .view012 (row + 1)) :
    layer.rowLength .view012 (row + 1) =
        layer.rowLength .view012 row ∧
      layer.capacity 1 = layer.rowLength .view012 row - 1 ∧
      layer.capacity 1 < layer.rank - row ∧
      layer.rank - row ≤ layer.capacity 2 := by
  have hcurrent : layer.rowLower .view012 ≤ row ∧
      row ≤ layer.rowUpper .view012 := ⟨hrowLower, by omega⟩
  have hnext : layer.rowLower .view012 ≤ row + 1 ∧
      row + 1 ≤ layer.rowUpper .view012 := ⟨by omega, hrowUpper⟩
  have hrank : row + 1 ≤ layer.rank :=
    hrowUpper.trans (Nat.min_le_right _ _)
  simp [rowLength, hcurrent, hnext, columnLower, columnUpper,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate, Nat.min_def] at hlower hupper ⊢
  split_ifs at hupper ⊢ <;> omega

/-- Both endpoints of the coordinate-zero interface interval decrease. -/
theorem directRailRegime_one_one
    (layer : BoundedCompositionLayer) (row : Nat)
    (hrowLower : layer.rowLower .view012 ≤ row)
    (hrowUpper : row + 1 ≤ layer.rowUpper .view012)
    (hlower : layer.columnLower .view012 (row + 1) + 1 =
      layer.columnLower .view012 row)
    (hupper : layer.columnUpper .view012 (row + 1) + 1 =
      layer.columnUpper .view012 row) :
    layer.rowLength .view012 (row + 1) =
        layer.rowLength .view012 row ∧
      layer.capacity 2 = layer.rowLength .view012 row - 1 ∧
      layer.capacity 2 < layer.rank - row ∧
      layer.rank - row ≤ layer.capacity 1 := by
  have hcurrent : layer.rowLower .view012 ≤ row ∧
      row ≤ layer.rowUpper .view012 := ⟨hrowLower, by omega⟩
  have hnext : layer.rowLower .view012 ≤ row + 1 ∧
      row + 1 ≤ layer.rowUpper .view012 := ⟨by omega, hrowUpper⟩
  have hrank : row + 1 ≤ layer.rank :=
    hrowUpper.trans (Nat.min_le_right _ _)
  simp [rowLength, hcurrent, hnext, columnLower, columnUpper,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate, Nat.min_def] at hlower hupper ⊢
  split_ifs at hupper ⊢ <;> omega

/-- Only the lower endpoint of the coordinate-zero interval decreases. -/
theorem directRailRegime_one_zero
    (layer : BoundedCompositionLayer) (row : Nat)
    (hrowLower : layer.rowLower .view012 ≤ row)
    (hrowUpper : row + 1 ≤ layer.rowUpper .view012)
    (hlower : layer.columnLower .view012 (row + 1) + 1 =
      layer.columnLower .view012 row)
    (hupper : layer.columnUpper .view012 row =
      layer.columnUpper .view012 (row + 1)) :
    layer.rowLength .view012 (row + 1) =
        layer.rowLength .view012 row + 1 ∧
      layer.rowLength .view012 row ≤ layer.capacity 1 ∧
      layer.rowLength .view012 row ≤ layer.capacity 2 ∧
      layer.rank - row = layer.capacity 1 + layer.capacity 2 -
        layer.rowLength .view012 row + 1 := by
  have hcurrent : layer.rowLower .view012 ≤ row ∧
      row ≤ layer.rowUpper .view012 := ⟨hrowLower, by omega⟩
  have hnext : layer.rowLower .view012 ≤ row + 1 ∧
      row + 1 ≤ layer.rowUpper .view012 := ⟨by omega, hrowUpper⟩
  have hrank : row + 1 ≤ layer.rank :=
    hrowUpper.trans (Nat.min_le_right _ _)
  let residualRank := layer.rank - row
  have hresidualNext : layer.rank - (row + 1) = residualRank - 1 := by
    simp only [residualRank]
    omega
  have hresidualBound :
      residualRank ≤ layer.capacity 1 + layer.capacity 2 := by
    simp only [rowLower, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] at hrowLower
    simp only [residualRank]
    omega
  have htwoLt : layer.capacity 2 < residualRank := by
    simp only [columnLower, OrderedPlanarView.residualCoordinate,
      hresidualNext] at hlower
    simp only [residualRank] at hlower
    omega
  have honeLt : layer.capacity 1 < residualRank := by
    simp only [columnUpper, OrderedPlanarView.columnCoordinate,
      hresidualNext] at hupper
    simp only [residualRank] at hupper
    simp [Nat.min_def] at hupper
    split_ifs at hupper <;> omega
  simp [rowLength, hcurrent, hnext, columnLower, columnUpper,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate, residualRank, hresidualNext,
    Nat.min_eq_left (Nat.le_of_lt honeLt)]
  omega

/-- Only the upper endpoint of the coordinate-zero interval decreases. -/
theorem directRailRegime_zero_one
    (layer : BoundedCompositionLayer) (row : Nat)
    (hrowLower : layer.rowLower .view012 ≤ row)
    (hrowUpper : row + 1 ≤ layer.rowUpper .view012)
    (hlower : layer.columnLower .view012 row =
      layer.columnLower .view012 (row + 1))
    (hupper : layer.columnUpper .view012 (row + 1) + 1 =
      layer.columnUpper .view012 row) :
    layer.rowLength .view012 row =
        layer.rowLength .view012 (row + 1) + 1 ∧
      layer.rank - row = layer.rowLength .view012 row - 1 ∧
      layer.rank - row ≤ layer.capacity 1 ∧
      layer.rank - row ≤ layer.capacity 2 := by
  have hcurrent : layer.rowLower .view012 ≤ row ∧
      row ≤ layer.rowUpper .view012 := ⟨hrowLower, by omega⟩
  have hnext : layer.rowLower .view012 ≤ row + 1 ∧
      row + 1 ≤ layer.rowUpper .view012 := ⟨by omega, hrowUpper⟩
  have hrank : row + 1 ≤ layer.rank :=
    hrowUpper.trans (Nat.min_le_right _ _)
  simp [rowLength, hcurrent, hnext, columnLower, columnUpper,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate, Nat.min_def] at hlower hupper ⊢
  split_ifs at hupper ⊢ <;> omega

/-- On two consecutive nonempty coordinate-zero rows, each endpoint of the
interface interval either stays fixed or decreases by exactly one.  This is
the all-order max/min input to the four direct rail regimes. -/
theorem directInterfaceEndpointStep
    (layer : BoundedCompositionLayer) (row : Nat)
    (_hrowLower : layer.rowLower .view012 ≤ row)
    (hrowUpper : row + 1 ≤ layer.rowUpper .view012) :
    (layer.columnLower .view012 row =
          layer.columnLower .view012 (row + 1) ∨
        layer.columnLower .view012 (row + 1) + 1 =
          layer.columnLower .view012 row) ∧
      (layer.columnUpper .view012 row =
          layer.columnUpper .view012 (row + 1) ∨
        layer.columnUpper .view012 (row + 1) + 1 =
          layer.columnUpper .view012 row) := by
  have hrank : row + 1 ≤ layer.rank :=
    hrowUpper.trans (Nat.min_le_right _ _)
  constructor
  · simp only [columnLower, OrderedPlanarView.residualCoordinate]
    omega
  · simp only [columnUpper, OrderedPlanarView.columnCoordinate]
    omega

/-- Applying the four regime lemmas requires only the two endpoint-step
dichotomies.  The conclusion is the literal four-way arithmetic disjunction. -/
theorem directRailRegime_cases
    (layer : BoundedCompositionLayer) (row : Nat)
    (hrowLower : layer.rowLower .view012 ≤ row)
    (hrowUpper : row + 1 ≤ layer.rowUpper .view012)
    (hlower :
      layer.columnLower .view012 row =
          layer.columnLower .view012 (row + 1) ∨
        layer.columnLower .view012 (row + 1) + 1 =
          layer.columnLower .view012 row)
    (hupper :
      layer.columnUpper .view012 row =
          layer.columnUpper .view012 (row + 1) ∨
        layer.columnUpper .view012 (row + 1) + 1 =
          layer.columnUpper .view012 row) :
    (layer.rowLength .view012 (row + 1) =
          layer.rowLength .view012 row ∧
        layer.capacity 1 = layer.rowLength .view012 row - 1 ∧
        layer.capacity 1 < layer.rank - row ∧
        layer.rank - row ≤ layer.capacity 2) ∨
    (layer.rowLength .view012 (row + 1) =
          layer.rowLength .view012 row ∧
        layer.capacity 2 = layer.rowLength .view012 row - 1 ∧
        layer.capacity 2 < layer.rank - row ∧
        layer.rank - row ≤ layer.capacity 1) ∨
    (layer.rowLength .view012 (row + 1) =
          layer.rowLength .view012 row + 1 ∧
        layer.rowLength .view012 row ≤ layer.capacity 1 ∧
        layer.rowLength .view012 row ≤ layer.capacity 2 ∧
        layer.rank - row = layer.capacity 1 + layer.capacity 2 -
          layer.rowLength .view012 row + 1) ∨
    (layer.rowLength .view012 row =
          layer.rowLength .view012 (row + 1) + 1 ∧
        layer.rank - row = layer.rowLength .view012 row - 1 ∧
        layer.rank - row ≤ layer.capacity 1 ∧
        layer.rank - row ≤ layer.capacity 2) := by
  rcases hlower with hlower | hlower <;>
    rcases hupper with hupper | hupper
  · exact Or.inl (directRailRegime_zero_zero layer row hrowLower hrowUpper
      hlower hupper)
  · exact Or.inr (Or.inr (Or.inr
      (directRailRegime_zero_one layer row hrowLower hrowUpper
        hlower hupper)))
  · exact Or.inr (Or.inr (Or.inl
      (directRailRegime_one_zero layer row hrowLower hrowUpper
        hlower hupper)))
  · exact Or.inr (Or.inl
      (directRailRegime_one_one layer row hrowLower hrowUpper hlower hupper))

/-! ## O1 at the intrinsic failure boundary -/

/-- O1 with `FailedProperRailAt` and `IsSeparatingProperRailCut` as its
inputs.  No finite encoding is involved. -/
theorem directFailedProperRail_lengths_two_to_four
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hcut : IsSeparatingProperRailCut cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal) :
    2 ≤ layer.rowLength .view012 cut.cut ∧
      layer.rowLength .view012 cut.cut ≤ 4 ∧
      2 ≤ layer.rowLength .view012 (cut.cut + 1) ∧
      layer.rowLength .view012 (cut.cut + 1) ≤ 4 :=
  failedCanonicalProperRail_lengths_two_to_four layer cut lowerTerminal
    upperTerminal hpositive hproper hdimension hcoordinate hcut.1 hcut.2.1
    hcut.2.2 hfailed

/-! ## Displayed parent and residual lower-bound saturation -/

/-- A coordinate-zero separating proper cut has the exact normalized parent
presentation used in the saturation argument.  This is only an arithmetic
display theorem: no parameter is bounded here. -/
theorem directDisplayedParentParameters
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hcut : IsSeparatingProperRailCut cut lowerTerminal upperTerminal) :
    ∃ c delta b d residualRank : Nat,
      layer =
        ({ capacities := [c + 1 + delta, b, d],
            rank := c + residualRank } :
          BoundedCompositionLayer) ∧
      cut.cut = c ∧
      1 ≤ c ∧ 1 ≤ delta ∧ 1 ≤ b ∧ 1 ≤ d ∧
      2 ≤ residualRank ∧ residualRank < b + d := by
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, d, hcapacities⟩
  have ha : 0 < a := by
    have := hpositive ⟨0, by simpa [dimension, hcapacities]⟩
    simpa [capacity, hcapacities] using this
  have hb : 0 < b := by
    have := hpositive ⟨1, by simpa [dimension, hcapacities]⟩
    simpa [capacity, hcapacities] using this
  have hd : 0 < d := by
    have := hpositive ⟨2, by simpa [dimension, hcapacities]⟩
    simpa [capacity, hcapacities] using this
  have hcutCapacity := cut.cut_lt_capacity
  rw [hcoordinate] at hcutCapacity
  simp [capacity, hcapacities] at hcutCapacity
  have hcutRank : cut.cut < layer.rank :=
    cut.cut_lt_rank_of_separates lowerTerminal upperTerminal hcut.1
  have hremaining : 2 ≤ layer.rank - cut.cut := by
    have ht1 := hcut.2.2
    rw [hcoordinate] at ht1
    simp [t1, capacity, hcapacities] at ht1
    omega
  have hbelow : layer.rank - cut.cut < b + d := by
    have ht0 := hcut.2.1
    rw [hcoordinate] at ht0
    simp [t0, totalCapacity, capacity, hcapacities] at ht0
    omega
  refine ⟨cut.cut, a - cut.cut - 1, b, d, layer.rank - cut.cut,
    ?_, rfl, ?_, ?_, by omega, by omega, hremaining, hbelow⟩
  · cases layer
    simp_all [BoundedCompositionLayer.mk.injEq]
    omega
  · have ht0 := hcut.2.1
    rw [hcoordinate] at ht0
    simp [t0, totalCapacity, capacity, hcapacities] at ht0
    omega
  · have ht1 := hcut.2.2
    rw [hcoordinate] at ht1
    simp [t1, capacity, hcapacities] at ht1
    omega

/-- Set a free residual parameter to the maximum of its collected lower
bounds and the positivity bound one. -/
def directSaturateBounds : List Nat → Nat
  | [] => 1
  | bound :: bounds => max bound (directSaturateBounds bounds)

theorem one_le_directSaturateBounds (bounds : List Nat) :
    1 ≤ directSaturateBounds bounds := by
  induction bounds with
  | nil => simp [directSaturateBounds]
  | cons bound bounds ih =>
      simp only [directSaturateBounds]
      omega

theorem mem_le_directSaturateBounds {bound : Nat} {bounds : List Nat}
    (hbound : bound ∈ bounds) :
    bound ≤ directSaturateBounds bounds := by
  induction bounds with
  | nil => simp at hbound
  | cons first rest ih =>
      simp only [List.mem_cons] at hbound
      simp only [directSaturateBounds]
      rcases hbound with rfl | hbound
      · exact Nat.le_max_left _ _
      · exact (ih hbound).trans (Nat.le_max_right _ _)

theorem directSaturateBounds_le_five (bounds : List Nat)
    (hsmall : ∀ bound ∈ bounds, bound ≤ 5) :
    directSaturateBounds bounds ≤ 5 := by
  induction bounds with
  | nil => simp [directSaturateBounds]
  | cons first rest ih =>
      simp only [directSaturateBounds]
      have hfirst := hsmall first (by simp)
      have hrest : ∀ bound ∈ rest, bound ≤ 5 := by
        intro bound hbound
        exact hsmall bound (by simp [hbound])
      exact max_le hfirst (ih hrest)

/-- Equality letters contribute only coordinate equalities, so they add no
unbounded residual datum. -/
theorem directEqualitySourceCoordinates
    (half : BoundedCompositionLayer) (terminal interface : Vertex)
    (hequality : terminal = interface) :
    ∀ coordinate : Nat,
      half.coordinate terminal coordinate =
        half.coordinate interface coordinate := by
  subst interface
  intro coordinate
  rfl

/-- One concrete proper cut simultaneously witnesses the displayed-parent
formula and the nonempty domain on which residual saturation is used. -/
theorem directDisplayedParentParameters_concrete :
    let layer : BoundedCompositionLayer :=
      { capacities := [3, 1, 2], rank := 3 }
    let cut : LayerCut layer :=
      { coordinate := 0
        coordinate_lt_dimension := by
          change 0 < 3
          omega
        cut := 1
        cut_lt_capacity := by
          change 1 < 3
          omega }
    ∃ c delta b d residualRank : Nat,
      layer =
        ({ capacities := [c + 1 + delta, b, d],
            rank := c + residualRank } :
          BoundedCompositionLayer) ∧
      cut.cut = c ∧
      1 ≤ c ∧ 1 ≤ delta ∧ 1 ≤ b ∧ 1 ≤ d ∧
      2 ≤ residualRank ∧ residualRank < b + d := by
  dsimp
  exact ⟨1, 1, 1, 2, 2, rfl, rfl, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

/-- The max-of-lower-bounds construction is nonvacuous at the sharp bound
five. -/
theorem directSaturateBounds_concrete :
    directSaturateBounds [2, 5, 3] = 5 := by
  rfl

/-- A literal equality source witnesses the equality residual rung. -/
theorem directEqualitySourceCoordinates_concrete :
    ∀ coordinate : Nat,
      ({ capacities := [2, 2, 2], rank := 3 } :
        BoundedCompositionLayer).coordinate [1, 1, 1] coordinate =
      ({ capacities := [2, 2, 2], rank := 3 } :
        BoundedCompositionLayer).coordinate [1, 1, 1] coordinate :=
  directEqualitySourceCoordinates _ _ _ rfl

/-! ## All-order rejection semantics used by word membership -/

/-- The Corridor letter contributes exactly the one-row split-coordinate
offset at an extreme proper-half interface. -/
theorem directCorridorInterfaceOffset
    (half : BoundedCompositionLayer) (terminal interface : Vertex)
    (splitCoordinate : Nat)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hsplitCoordinate : splitCoordinate < 3)
    (hinterfaceExtreme :
      half.coordinate interface splitCoordinate =
          half.coordinateMinimum splitCoordinate ∨
        half.coordinate interface splitCoordinate =
          half.coordinateMaximum splitCoordinate)
    (hcorridor : half.Corridor terminal interface) :
    (half.coordinate terminal splitCoordinate -
        half.coordinate interface splitCoordinate) +
      (half.coordinate interface splitCoordinate -
        half.coordinate terminal splitCoordinate) = 1 :=
  proper_half_reject_locality half terminal interface splitCoordinate
    hpositive hproper hdimension hsplitCoordinate hinterfaceExtreme hcorridor

/-- At a coordinate-zero maximum interface, an actual Corridor witness has
one of the two complete inward source slices.  The endpoint equalities say
that the split-coordinate interval of that slice is exactly the two points
from the terminal to the interface; the strict row inequalities retain the
one-row-beyond witnesses from the Corridor definition. -/
theorem directCorridorSourceAlternatives
    (half : BoundedCompositionLayer) (terminal interface : Vertex)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hinterfaceMaximum :
      half.coordinate interface 0 = half.coordinateMaximum 0)
    (hcorridor : half.Corridor terminal interface) :
    half.coordinate terminal 0 + 1 = half.coordinate interface 0 ∧
      ((half.coordinate terminal 1 = half.coordinate interface 1 ∧
          half.coordinate terminal 2 =
            half.coordinate interface 2 + 1 ∧
          ∃ view : OrderedPlanarView,
            (view = .view102 ∨ view = .view120) ∧
            half.rowLower view <
              half.coordinate interface view.rowCoordinate ∧
            half.coordinate interface view.rowCoordinate <
              half.rowUpper view ∧
            half.rowLength view
                (half.coordinate interface view.rowCoordinate) = 2 ∧
            ∀ vertex : Vertex,
              vertex ∈ half.rowVertices view
                  (half.coordinate interface view.rowCoordinate) ↔
                vertex = terminal ∨ vertex = interface) ∨
        (half.coordinate terminal 2 = half.coordinate interface 2 ∧
          half.coordinate terminal 1 =
            half.coordinate interface 1 + 1 ∧
          ∃ view : OrderedPlanarView,
            (view = .view201 ∨ view = .view210) ∧
            half.rowLower view <
              half.coordinate interface view.rowCoordinate ∧
            half.coordinate interface view.rowCoordinate <
              half.rowUpper view ∧
            half.rowLength view
                (half.coordinate interface view.rowCoordinate) = 2 ∧
            ∀ vertex : Vertex,
              vertex ∈ half.rowVertices view
                  (half.coordinate interface view.rowCoordinate) ↔
                vertex = terminal ∨ vertex = interface)) := by
  have hoffset := directCorridorInterfaceOffset half terminal interface 0
    hpositive hproper hdimension (by omega) (Or.inr hinterfaceMaximum)
    hcorridor
  have hterminalVertex := hcorridor.2.1
  have hterminalMaximum := coordinate_le_coordinateMaximum_of_isVertex
    half 0 terminal hdimension (by omega) hterminalVertex
  have hsplitStep :
      half.coordinate terminal 0 + 1 = half.coordinate interface 0 := by
    rw [← hinterfaceMaximum] at hterminalMaximum
    omega
  rcases hcorridor with
    ⟨_, hterminal, hinterface, hne, view, hview, hshared,
      hrowLower, hrowUpper, hrowLength, hcomplete⟩
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, d, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities half terminal a b d
      hcapacities).1 hterminal with
    ⟨x, hx, y, hy, z, hz, rfl, hterminalSum⟩
  rcases (isVertex_iff_of_three_capacities half interface a b d
      hcapacities).1 hinterface with
    ⟨u, hu, v, hv, w, hw, rfl, hinterfaceSum⟩
  constructor
  · exact hsplitStep
  · cases view
    · have hsame : x = u := by
        simpa [coordinate, OrderedPlanarView.rowCoordinate] using hshared
      have hstep : x + 1 = u := by
        simpa [coordinate] using hsplitStep
      omega
    · have hsame : x = u := by
        simpa [coordinate, OrderedPlanarView.rowCoordinate] using hshared
      have hstep : x + 1 = u := by
        simpa [coordinate] using hsplitStep
      omega
    · left
      have hsame : y = v := by
        simpa [coordinate, OrderedPlanarView.rowCoordinate] using hshared
      have hstep : x + 1 = u := by
        simpa [coordinate] using hsplitStep
      have hresidual : z = w + 1 := by omega
      subst v
      refine ⟨by simp [coordinate],
        by simpa [coordinate] using hresidual,
        .view102, Or.inl rfl, ?_, ?_, ?_, ?_⟩
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLower
      · simpa [OrderedPlanarView.rowCoordinate] using hrowUpper
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLength
      · simpa [OrderedPlanarView.rowCoordinate] using hcomplete
    · left
      have hsame : y = v := by
        simpa [coordinate, OrderedPlanarView.rowCoordinate] using hshared
      have hstep : x + 1 = u := by
        simpa [coordinate] using hsplitStep
      have hresidual : z = w + 1 := by omega
      subst v
      refine ⟨by simp [coordinate],
        by simpa [coordinate] using hresidual,
        .view120, Or.inr rfl, ?_, ?_, ?_, ?_⟩
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLower
      · simpa [OrderedPlanarView.rowCoordinate] using hrowUpper
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLength
      · simpa [OrderedPlanarView.rowCoordinate] using hcomplete
    · right
      have hsame : z = w := by
        simpa [coordinate, OrderedPlanarView.rowCoordinate] using hshared
      have hstep : x + 1 = u := by
        simpa [coordinate] using hsplitStep
      have hcolumn : y = v + 1 := by omega
      subst w
      refine ⟨by simp [coordinate],
        by simpa [coordinate] using hcolumn,
        .view201, Or.inl rfl, ?_, ?_, ?_, ?_⟩
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLower
      · simpa [OrderedPlanarView.rowCoordinate] using hrowUpper
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLength
      · simpa [OrderedPlanarView.rowCoordinate] using hcomplete
    · right
      have hsame : z = w := by
        simpa [coordinate, OrderedPlanarView.rowCoordinate] using hshared
      have hstep : x + 1 = u := by
        simpa [coordinate] using hsplitStep
      have hcolumn : y = v + 1 := by omega
      subst w
      refine ⟨by simp [coordinate],
        by simpa [coordinate] using hcolumn,
        .view210, Or.inr rfl, ?_, ?_, ?_, ?_⟩
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLower
      · simpa [OrderedPlanarView.rowCoordinate] using hrowUpper
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLength
      · simpa [OrderedPlanarView.rowCoordinate] using hcomplete

/-- Minimum-interface companion of `directCorridorSourceAlternatives`.  It
retains the same complete fixed slice and strict internality witnesses, with
the inward split-coordinate step oriented away from the minimum interface. -/
theorem directCorridorSourceAlternatives_minimum
    (half : BoundedCompositionLayer) (terminal interface : Vertex)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hinterfaceMinimum :
      half.coordinate interface 0 = half.coordinateMinimum 0)
    (hcorridor : half.Corridor terminal interface) :
    half.coordinate interface 0 + 1 = half.coordinate terminal 0 ∧
      ((half.coordinate terminal 1 = half.coordinate interface 1 ∧
          half.coordinate interface 2 =
            half.coordinate terminal 2 + 1 ∧
          ∃ view : OrderedPlanarView,
            (view = .view102 ∨ view = .view120) ∧
            half.rowLower view <
              half.coordinate interface view.rowCoordinate ∧
            half.coordinate interface view.rowCoordinate <
              half.rowUpper view ∧
            half.rowLength view
                (half.coordinate interface view.rowCoordinate) = 2 ∧
            ∀ vertex : Vertex,
              vertex ∈ half.rowVertices view
                  (half.coordinate interface view.rowCoordinate) ↔
                vertex = terminal ∨ vertex = interface) ∨
        (half.coordinate terminal 2 = half.coordinate interface 2 ∧
          half.coordinate interface 1 =
            half.coordinate terminal 1 + 1 ∧
          ∃ view : OrderedPlanarView,
            (view = .view201 ∨ view = .view210) ∧
            half.rowLower view <
              half.coordinate interface view.rowCoordinate ∧
            half.coordinate interface view.rowCoordinate <
              half.rowUpper view ∧
            half.rowLength view
                (half.coordinate interface view.rowCoordinate) = 2 ∧
            ∀ vertex : Vertex,
              vertex ∈ half.rowVertices view
                  (half.coordinate interface view.rowCoordinate) ↔
                vertex = terminal ∨ vertex = interface)) := by
  have hoffset := directCorridorInterfaceOffset half terminal interface 0
    hpositive hproper hdimension (by omega) (Or.inl hinterfaceMinimum)
    hcorridor
  have hterminalVertex := hcorridor.2.1
  have hterminalMinimum := coordinateMinimum_le_coordinate_of_isVertex
    half 0 terminal hdimension (by omega) hterminalVertex
  have hsplitStep :
      half.coordinate interface 0 + 1 = half.coordinate terminal 0 := by
    rw [← hinterfaceMinimum] at hterminalMinimum
    omega
  rcases hcorridor with
    ⟨_, hterminal, hinterface, hne, view, hview, hshared,
      hrowLower, hrowUpper, hrowLength, hcomplete⟩
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, d, hcapacities⟩
  rcases (isVertex_iff_of_three_capacities half terminal a b d
      hcapacities).1 hterminal with
    ⟨x, hx, y, hy, z, hz, rfl, hterminalSum⟩
  rcases (isVertex_iff_of_three_capacities half interface a b d
      hcapacities).1 hinterface with
    ⟨u, hu, v, hv, w, hw, rfl, hinterfaceSum⟩
  constructor
  · exact hsplitStep
  · cases view
    · have hsame : x = u := by
        simpa [coordinate, OrderedPlanarView.rowCoordinate] using hshared
      have hstep : u + 1 = x := by
        simpa [coordinate] using hsplitStep
      omega
    · have hsame : x = u := by
        simpa [coordinate, OrderedPlanarView.rowCoordinate] using hshared
      have hstep : u + 1 = x := by
        simpa [coordinate] using hsplitStep
      omega
    · left
      have hsame : y = v := by
        simpa [coordinate, OrderedPlanarView.rowCoordinate] using hshared
      have hstep : u + 1 = x := by
        simpa [coordinate] using hsplitStep
      have hresidual : w = z + 1 := by omega
      subst v
      refine ⟨by simp [coordinate],
        by simpa [coordinate] using hresidual,
        .view102, Or.inl rfl, ?_, ?_, ?_, ?_⟩
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLower
      · simpa [OrderedPlanarView.rowCoordinate] using hrowUpper
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLength
      · simpa [OrderedPlanarView.rowCoordinate] using hcomplete
    · left
      have hsame : y = v := by
        simpa [coordinate, OrderedPlanarView.rowCoordinate] using hshared
      have hstep : u + 1 = x := by
        simpa [coordinate] using hsplitStep
      have hresidual : w = z + 1 := by omega
      subst v
      refine ⟨by simp [coordinate],
        by simpa [coordinate] using hresidual,
        .view120, Or.inr rfl, ?_, ?_, ?_, ?_⟩
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLower
      · simpa [OrderedPlanarView.rowCoordinate] using hrowUpper
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLength
      · simpa [OrderedPlanarView.rowCoordinate] using hcomplete
    · right
      have hsame : z = w := by
        simpa [coordinate, OrderedPlanarView.rowCoordinate] using hshared
      have hstep : u + 1 = x := by
        simpa [coordinate] using hsplitStep
      have hcolumn : v = y + 1 := by omega
      subst w
      refine ⟨by simp [coordinate],
        by simpa [coordinate] using hcolumn,
        .view201, Or.inl rfl, ?_, ?_, ?_, ?_⟩
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLower
      · simpa [OrderedPlanarView.rowCoordinate] using hrowUpper
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLength
      · simpa [OrderedPlanarView.rowCoordinate] using hcomplete
    · right
      have hsame : z = w := by
        simpa [coordinate, OrderedPlanarView.rowCoordinate] using hshared
      have hstep : u + 1 = x := by
        simpa [coordinate] using hsplitStep
      have hcolumn : v = y + 1 := by omega
      subst w
      refine ⟨by simp [coordinate],
        by simpa [coordinate] using hcolumn,
        .view210, Or.inr rfl, ?_, ?_, ?_, ?_⟩
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLower
      · simpa [OrderedPlanarView.rowCoordinate] using hrowUpper
      · simpa [OrderedPlanarView.rowCoordinate] using hrowLength
      · simpa [OrderedPlanarView.rowCoordinate] using hcomplete

/-- An actual SmallFactor* letter determines one of the existing 64 active
half presentations.  This bounds only the normalized rejecting half forced
by the letter; it imposes no bound on the parent parameters. -/
theorem directSmallFactorStar_activePresentation
    (half : BoundedCompositionLayer) (terminal interface : Vertex)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hterminal : half.IsVertex terminal)
    (hinterface : half.IsVertex interface)
    (hsmall : half.SmallFactorStar terminal interface) :
    ∃ presentation : SmallActivePresentation,
      presentation ∈ eligibleSmallActivePresentations ∧
      half.normalizePlanar = presentation.layer := by
  obtain ⟨presentation, hpresentation, _⟩ :=
    exists_unique_smallActivePresentation_of_smallFactorStar half terminal
      interface hpositive hproper hdimension hterminal hinterface hsmall
  have hsmallNormalized : half.normalizePlanar.SmallFactorStar
      (half.normalizePlanarWord terminal)
      (half.normalizePlanarWord interface) :=
    (smallFactorStar_normalizePlanarWord_iff half terminal interface hpositive
      hproper hdimension hterminal hinterface).2 hsmall
  have horder : half.normalizePlanar.vertices.length ≤ 10 :=
    vertices_length_le_ten_of_smallFactorStar half.normalizePlanar _ _
      hsmallNormalized
  have hnormalizedPositive : half.normalizePlanar.PositiveCapacities :=
    normalizePlanar_positiveCapacities half hpositive hproper hdimension
  have hnormalizedProper : half.normalizePlanar.ProperRank :=
    normalizePlanar_properRank half hpositive hproper hdimension
  have hnormalizedActive : half.normalizePlanar.IsActivelyTrimmed :=
    normalizePlanar_isActivelyTrimmed half hpositive hproper hdimension
  have hpresentationPositive : presentation.layer.PositiveCapacities := by
    rw [← hpresentation]
    exact hnormalizedPositive
  have hpresentationProper : presentation.layer.ProperRank := by
    rw [← hpresentation]
    exact hnormalizedProper
  have hpresentationActive : presentation.layer.IsActivelyTrimmed := by
    rw [← hpresentation]
    exact hnormalizedActive
  have hpresentationOrder : presentation.layer.vertices.length ≤ 10 := by
    rw [← hpresentation]
    exact horder
  exact ⟨presentation,
    presentation.mem_eligibleSmallActivePresentations
      hpresentationPositive hpresentationProper hpresentationActive
      hpresentationOrder,
    hpresentation⟩

/-! The whole-word reflection below needs the three first-applicable
incidences separately.  SmallFactor* already has a committed normalization
theorem; these local lemmas record the corresponding Corridor transport. -/

private theorem directCorridor_clipCoordinateWord_iff
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (left right : Vertex) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3) (hleft : layer.IsVertex left)
    (hright : layer.IsVertex right) :
    (layer.clipCoordinate coordinate).Corridor
        (layer.clipCoordinateWord coordinate left)
        (layer.clipCoordinateWord coordinate right) ↔
      layer.Corridor left right := by
  let complement := layer.globalComplement
  let leftComplement := layer.complementWord left
  let rightComplement := layer.complementWord right
  let trimmed := complement.trimCoordinate coordinate
  let leftTrimmed := complement.trimCoordinateWord coordinate leftComplement
  let rightTrimmed := complement.trimCoordinateWord coordinate rightComplement
  have hlc : complement.IsVertex leftComplement :=
    isVertex_complementWord layer left hdimension hleft
  have hrc : complement.IsVertex rightComplement :=
    isVertex_complementWord layer right hdimension hright
  have hpc : complement.PositiveCapacities :=
    globalComplement_positiveCapacities layer hpositive
  have hprc : complement.ProperRank :=
    globalComplement_properRank layer hproper
  have hdc : complement.dimension = 3 := by simpa [complement]
  have hlt : trimmed.IsVertex leftTrimmed :=
    isVertex_trimCoordinateWord complement coordinate leftComplement hdc
      hcoordinate hlc
  have hrt : trimmed.IsVertex rightTrimmed :=
    isVertex_trimCoordinateWord complement coordinate rightComplement hdc
      hcoordinate hrc
  have hdt : trimmed.dimension = 3 := by
    simpa [trimmed, trimCoordinate_dimension] using hdc
  simp only [clipCoordinate, clipCoordinateWord]
  change trimmed.globalComplement.Corridor
      (trimmed.complementWord leftTrimmed)
      (trimmed.complementWord rightTrimmed) ↔ layer.Corridor left right
  rw [corridor_complementWord_iff trimmed leftTrimmed rightTrimmed hdt hlt hrt]
  rw [corridor_trimCoordinateWord_iff complement coordinate leftComplement
      rightComplement hpc hprc hdc hcoordinate hlc hrc]
  exact corridor_complementWord_iff layer left right hdimension hleft hright

private theorem directCorridor_trimPlanarWord_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.trimPlanar.Corridor (layer.trimPlanarWord left)
        (layer.trimPlanarWord right) ↔
      layer.Corridor left right := by
  let layer0 := layer.trimCoordinate 0
  let left0 := layer.trimCoordinateWord 0 left
  let right0 := layer.trimCoordinateWord 0 right
  let layer1 := layer0.trimCoordinate 1
  let left1 := layer0.trimCoordinateWord 1 left0
  let right1 := layer0.trimCoordinateWord 1 right0
  have hp0 := trimCoordinate_positiveCapacities layer 0 hpositive hproper
    hdimension (by omega)
  have hr0 := trimCoordinate_properRank layer 0 hpositive hproper
    hdimension (by omega)
  have hd0 : layer0.dimension = 3 := by
    simpa [layer0, trimCoordinate_dimension] using hdimension
  have hl0 := isVertex_trimCoordinateWord layer 0 left hdimension
    (by omega) hleft
  have hh0 := isVertex_trimCoordinateWord layer 0 right hdimension
    (by omega) hright
  have hp1 := trimCoordinate_positiveCapacities layer0 1 hp0 hr0 hd0
    (by omega)
  have hr1 := trimCoordinate_properRank layer0 1 hp0 hr0 hd0 (by omega)
  have hd1 : layer1.dimension = 3 := by
    simpa [layer1, trimCoordinate_dimension] using hd0
  have hl1 := isVertex_trimCoordinateWord layer0 1 left0 hd0 (by omega) hl0
  have hh1 := isVertex_trimCoordinateWord layer0 1 right0 hd0 (by omega) hh0
  change (layer1.trimCoordinate 2).Corridor
      (layer1.trimCoordinateWord 2 left1)
      (layer1.trimCoordinateWord 2 right1) ↔ layer.Corridor left right
  rw [corridor_trimCoordinateWord_iff layer1 2 left1 right1 hp1 hr1 hd1
      (by omega) hl1 hh1]
  rw [corridor_trimCoordinateWord_iff layer0 1 left0 right0 hp0 hr0 hd0
      (by omega) hl0 hh0]
  exact corridor_trimCoordinateWord_iff layer 0 left right hpositive hproper
    hdimension (by omega) hleft hright

private theorem directCorridor_clipPlanarWord_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.clipPlanar.Corridor (layer.clipPlanarWord left)
        (layer.clipPlanarWord right) ↔
      layer.Corridor left right := by
  let layer0 := layer.clipCoordinate 0
  let left0 := layer.clipCoordinateWord 0 left
  let right0 := layer.clipCoordinateWord 0 right
  let layer1 := layer0.clipCoordinate 1
  let left1 := layer0.clipCoordinateWord 1 left0
  let right1 := layer0.clipCoordinateWord 1 right0
  have hp0 := clipCoordinate_positiveCapacities layer 0 hpositive hproper
    hdimension (by omega)
  have hr0 := clipCoordinate_properRank layer 0 hpositive hproper
    hdimension (by omega)
  have hd0 : layer0.dimension = 3 := by simpa [layer0] using hdimension
  have hl0 := isVertex_clipCoordinateWord layer 0 left hdimension
    (by omega) hleft
  have hh0 := isVertex_clipCoordinateWord layer 0 right hdimension
    (by omega) hright
  have hp1 := clipCoordinate_positiveCapacities layer0 1 hp0 hr0 hd0
    (by omega)
  have hr1 := clipCoordinate_properRank layer0 1 hp0 hr0 hd0 (by omega)
  have hd1 : layer1.dimension = 3 := by simpa [layer1] using hd0
  have hl1 := isVertex_clipCoordinateWord layer0 1 left0 hd0 (by omega) hl0
  have hh1 := isVertex_clipCoordinateWord layer0 1 right0 hd0 (by omega) hh0
  simp only [clipPlanar, clipPlanarWord]
  change (layer1.clipCoordinate 2).Corridor
      (layer1.clipCoordinateWord 2 left1)
      (layer1.clipCoordinateWord 2 right1) ↔ layer.Corridor left right
  rw [directCorridor_clipCoordinateWord_iff layer1 2 left1 right1 hp1 hr1
      hd1 (by omega) hl1 hh1]
  rw [directCorridor_clipCoordinateWord_iff layer0 1 left0 right0 hp0 hr0
      hd0 (by omega) hl0 hh0]
  exact directCorridor_clipCoordinateWord_iff layer 0 left right hpositive
    hproper hdimension (by omega) hleft hright

private theorem directCorridor_normalizePlanarWord_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.normalizePlanar.Corridor (layer.normalizePlanarWord left)
        (layer.normalizePlanarWord right) ↔
      layer.Corridor left right := by
  have htrimPositive : layer.trimPlanar.PositiveCapacities := by
    exact trimPlanar_positiveCapacities layer hpositive hproper hdimension
  have htrimProper : layer.trimPlanar.ProperRank := by
    exact trimPlanar_properRank layer hpositive hproper hdimension
  have htrimDimension : layer.trimPlanar.dimension = 3 := by
    simpa [trimPlanar, trimCoordinate_dimension] using hdimension
  have hleftTrim : layer.trimPlanar.IsVertex (layer.trimPlanarWord left) := by
    exact isVertex_trimPlanarWord layer left hdimension hleft
  have hrightTrim : layer.trimPlanar.IsVertex (layer.trimPlanarWord right) := by
    exact isVertex_trimPlanarWord layer right hdimension hright
  simp only [normalizePlanar, normalizePlanarWord]
  change layer.trimPlanar.clipPlanar.Corridor
      (layer.trimPlanar.clipPlanarWord (layer.trimPlanarWord left))
      (layer.trimPlanar.clipPlanarWord (layer.trimPlanarWord right)) ↔
    layer.Corridor left right
  rw [directCorridor_clipPlanarWord_iff layer.trimPlanar
      (layer.trimPlanarWord left) (layer.trimPlanarWord right)
      htrimPositive htrimProper htrimDimension hleftTrim hrightTrim]
  exact directCorridor_trimPlanarWord_iff layer left right hpositive hproper
    hdimension hleft hright

/-- Independently occurring lower and upper SmallFactor* letters are
reflected through their actual halves of one shared parent.  Besides the two
active presentations, the conclusion retains the normalized marked words and
the exact common nonsplit capacities/rank equations.  Thus the two finite
presentations cannot be chosen as unrelated abstract layers. -/
theorem directSmallFactorStar_sharedParentPresentations
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal lowerInterface upperInterface upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hcut :
      IsSeparatingProperRailCut cut lowerTerminal upperTerminal)
    (hlowerSmall :
      cut.lowerLayer.SmallFactorStar lowerTerminal lowerInterface)
    (hupperSmall :
      cut.upperLayer.SmallFactorStar
        (cut.translateUpper upperInterface)
        (cut.translateUpper upperTerminal)) :
    ∃ lowerPresentation upperPresentation : SmallActivePresentation,
      lowerPresentation ∈ eligibleSmallActivePresentations ∧
      upperPresentation ∈ eligibleSmallActivePresentations ∧
      cut.lowerLayer.normalizePlanar = lowerPresentation.layer ∧
      cut.upperLayer.normalizePlanar = upperPresentation.layer ∧
      lowerPresentation.layer.SmallFactorStar
        (cut.lowerLayer.normalizePlanarWord lowerTerminal)
        (cut.lowerLayer.normalizePlanarWord lowerInterface) ∧
      upperPresentation.layer.SmallFactorStar
        (cut.upperLayer.normalizePlanarWord
          (cut.translateUpper upperInterface))
        (cut.upperLayer.normalizePlanarWord
          (cut.translateUpper upperTerminal)) ∧
      cut.lowerLayer.capacity 1 = layer.capacity 1 ∧
      cut.upperLayer.capacity 1 = layer.capacity 1 ∧
      cut.lowerLayer.capacity 2 = layer.capacity 2 ∧
      cut.upperLayer.capacity 2 = layer.capacity 2 ∧
      cut.lowerLayer.rank = layer.rank ∧
      cut.upperLayer.rank = layer.rank - cut.cut - 1 := by
  have hlowerHalf := lowerLayer_positive_proper_effective_of_t0_lt_cut
    layer cut hpositive hproper hdimension hcut.2.1
  have hupperHalf := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer cut hpositive hproper hdimension hcut.2.2
  have hlowerDimension : cut.lowerLayer.dimension = 3 :=
    (LayerCut.lowerLayer_dimension cut).trans hdimension
  have hupperDimension : cut.upperLayer.dimension = 3 :=
    (LayerCut.upperLayer_dimension cut).trans hdimension
  obtain ⟨lowerPresentation, hlowerMem, hlowerPresentation⟩ :=
    directSmallFactorStar_activePresentation cut.lowerLayer lowerTerminal
      lowerInterface hlowerHalf.1 hlowerHalf.2.1 hlowerDimension
      hlowerSmall.2.1 hlowerSmall.2.2.1 hlowerSmall
  obtain ⟨upperPresentation, hupperMem, hupperPresentation⟩ :=
    directSmallFactorStar_activePresentation cut.upperLayer
      (cut.translateUpper upperInterface) (cut.translateUpper upperTerminal)
      hupperHalf.1 hupperHalf.2.1 hupperDimension
      hupperSmall.2.1 hupperSmall.2.2.1 hupperSmall
  have hlowerNormalized :
      lowerPresentation.layer.SmallFactorStar
        (cut.lowerLayer.normalizePlanarWord lowerTerminal)
        (cut.lowerLayer.normalizePlanarWord lowerInterface) := by
    rw [← hlowerPresentation]
    exact (smallFactorStar_normalizePlanarWord_iff cut.lowerLayer
      lowerTerminal lowerInterface hlowerHalf.1 hlowerHalf.2.1
      hlowerDimension hlowerSmall.2.1 hlowerSmall.2.2.1).2 hlowerSmall
  have hupperNormalized :
      upperPresentation.layer.SmallFactorStar
        (cut.upperLayer.normalizePlanarWord
          (cut.translateUpper upperInterface))
        (cut.upperLayer.normalizePlanarWord
          (cut.translateUpper upperTerminal)) := by
    rw [← hupperPresentation]
    exact (smallFactorStar_normalizePlanarWord_iff cut.upperLayer
      (cut.translateUpper upperInterface) (cut.translateUpper upperTerminal)
      hupperHalf.1 hupperHalf.2.1 hupperDimension hupperSmall.2.1
      hupperSmall.2.2.1).2 hupperSmall
  have honeNe : 1 ≠ cut.coordinate := by omega
  have htwoNe : 2 ≠ cut.coordinate := by omega
  refine ⟨lowerPresentation, upperPresentation, hlowerMem, hupperMem,
    hlowerPresentation, hupperPresentation, hlowerNormalized,
    hupperNormalized, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · exact LayerCut.lowerLayer_capacity_of_ne cut 1 honeNe
  · exact LayerCut.upperLayer_capacity_of_ne cut 1 honeNe
  · exact LayerCut.lowerLayer_capacity_of_ne cut 2 htwoNe
  · exact LayerCut.upperLayer_capacity_of_ne cut 2 htwoNe

/-- Every all-order SmallFactor source maps to one of the twelve signed
displacements checked on the bounded active-presentation carrier. -/
theorem directSmallFactorStar_displacement
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hsmall : layer.SmallFactorStar left right) :
    directSmallFactorDisplacementAllowed layer left right = true := by
  obtain ⟨presentation, hpresentationMem, hpresentation⟩ :=
    directSmallFactorStar_activePresentation layer left right hpositive
      hproper hdimension hleft hright hsmall
  let normalizedLeft := layer.normalizePlanarWord left
  let normalizedRight := layer.normalizePlanarWord right
  have hleftNormalized :
      presentation.layer.IsVertex normalizedLeft := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord layer left hdimension hleft
  have hrightNormalized :
      presentation.layer.IsVertex normalizedRight := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord layer right hdimension hright
  have hsmallNormalized :
      presentation.layer.SmallFactorStar normalizedLeft normalizedRight := by
    rw [← hpresentation]
    exact (smallFactorStar_normalizePlanarWord_iff layer left right hpositive
      hproper hdimension hleft hright).2 hsmall
  have hpresentationChecked :=
    (List.all_eq_true.mp directSmallFactorDisplacement_checked)
      presentation hpresentationMem
  have hleftChecked :=
    (List.all_eq_true.mp hpresentationChecked) normalizedLeft hleftNormalized
  have hentry :=
    (List.all_eq_true.mp hleftChecked) normalizedRight hrightNormalized
  have hsmallB :
      smallFactorStarB presentation.layer normalizedLeft normalizedRight =
        true :=
    (smallFactorStarB_eq_true_iff presentation.layer normalizedLeft
      normalizedRight).2 hsmallNormalized
  rw [hsmallB] at hentry
  simp only [Bool.not_true, Bool.false_or] at hentry
  have hdifference (coordinate : Nat) (hcoordinate : coordinate < 3) :
      (presentation.layer.coordinate normalizedLeft coordinate : Int) -
          (presentation.layer.coordinate normalizedRight coordinate : Int) =
        (layer.coordinate left coordinate : Int) -
          (layer.coordinate right coordinate : Int) := by
    have hleftCoordinate := coordinate_normalizePlanarWord layer left
      coordinate hdimension hcoordinate hleft
    have hrightCoordinate := coordinate_normalizePlanarWord layer right
      coordinate hdimension hcoordinate hright
    rw [hpresentation] at hleftCoordinate hrightCoordinate
    have hleftMinimum := coordinateMinimum_le_coordinate_of_isVertex layer
      coordinate left hdimension hcoordinate hleft
    have hrightMinimum := coordinateMinimum_le_coordinate_of_isVertex layer
      coordinate right hdimension hcoordinate hright
    rw [hleftCoordinate, hrightCoordinate]
    omega
  simp only [directSmallFactorDisplacementAllowed] at hentry ⊢
  rw [hdifference 0 (by omega), hdifference 1 (by omega),
    hdifference 2 (by omega)] at hentry
  exact hentry

/-- Concrete witnesses for the three all-order semantic inputs above. -/
theorem directInterfaceEndpointStep_concrete :
    let layer : BoundedCompositionLayer :=
      { capacities := [3, 2, 3], rank := 4 }
    (layer.columnLower .view012 1 =
          layer.columnLower .view012 2 ∨
        layer.columnLower .view012 2 + 1 =
          layer.columnLower .view012 1) ∧
      (layer.columnUpper .view012 1 =
          layer.columnUpper .view012 2 ∨
        layer.columnUpper .view012 2 + 1 =
          layer.columnUpper .view012 1) := by
  dsimp
  apply directInterfaceEndpointStep
  · norm_num [rowLower, capacity,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]
  · norm_num [rowUpper, capacity,
      OrderedPlanarView.rowCoordinate]

theorem directCorridorInterfaceOffset_concrete :
    let half : BoundedCompositionLayer :=
      { capacities := [2, 2, 2], rank := 2 }
    (half.coordinate [1, 1, 0] 1 - half.coordinate [1, 0, 1] 1) +
      (half.coordinate [1, 0, 1] 1 - half.coordinate [1, 1, 0] 1) = 1 := by
  let half : BoundedCompositionLayer :=
    { capacities := [2, 2, 2], rank := 2 }
  change
    (half.coordinate [1, 1, 0] 1 - half.coordinate [1, 0, 1] 1) +
      (half.coordinate [1, 0, 1] 1 - half.coordinate [1, 1, 0] 1) = 1
  have hcorridor : half.Corridor [1, 1, 0] [1, 0, 1] := by
    have hrow := corridor_rowEndpoints_of_internal_length_two
      half 1 (by decide) (by decide) (by decide) (by decide)
    simpa [half, rowLowerEndpoint, rowUpperEndpoint, columnLower, columnUpper,
      capacity, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] using
      (corridor_symm half (half.rowLowerEndpoint 1)
        (half.rowUpperEndpoint 1) hrow)
  apply directCorridorInterfaceOffset half [1, 1, 0] [1, 0, 1] 1
  · intro coordinate
    fin_cases coordinate <;> norm_num [half, dimension, capacity]
  · norm_num [half, ProperRank, totalCapacity]
  · norm_num [half, dimension]
  · omega
  · left
    norm_num [half, coordinate, coordinateMinimum, totalCapacity, capacity]
  · exact hcorridor

theorem directCorridorSourceAlternatives_concrete :
    let half : BoundedCompositionLayer :=
      { capacities := [2, 2, 1], rank := 3 }
    let terminal : Vertex := [1, 1, 1]
    let interface : Vertex := [2, 1, 0]
    half.coordinate terminal 0 + 1 = half.coordinate interface 0 ∧
      ((half.coordinate terminal 1 = half.coordinate interface 1 ∧
          half.coordinate terminal 2 =
            half.coordinate interface 2 + 1 ∧
          ∃ view : OrderedPlanarView,
            (view = .view102 ∨ view = .view120) ∧
            half.rowLower view <
              half.coordinate interface view.rowCoordinate ∧
            half.coordinate interface view.rowCoordinate <
              half.rowUpper view ∧
            half.rowLength view
                (half.coordinate interface view.rowCoordinate) = 2 ∧
            ∀ vertex : Vertex,
              vertex ∈ half.rowVertices view
                  (half.coordinate interface view.rowCoordinate) ↔
                vertex = terminal ∨ vertex = interface) ∨
        (half.coordinate terminal 2 = half.coordinate interface 2 ∧
          half.coordinate terminal 1 =
            half.coordinate interface 1 + 1 ∧
          ∃ view : OrderedPlanarView,
            (view = .view201 ∨ view = .view210) ∧
            half.rowLower view <
              half.coordinate interface view.rowCoordinate ∧
            half.coordinate interface view.rowCoordinate <
              half.rowUpper view ∧
            half.rowLength view
                (half.coordinate interface view.rowCoordinate) = 2 ∧
            ∀ vertex : Vertex,
              vertex ∈ half.rowVertices view
                  (half.coordinate interface view.rowCoordinate) ↔
                vertex = terminal ∨ vertex = interface)) := by
  let half : BoundedCompositionLayer :=
    { capacities := [2, 2, 1], rank := 3 }
  let terminal : Vertex := [1, 1, 1]
  let interface : Vertex := [2, 1, 0]
  have hcorridor : half.Corridor terminal interface := by
    have hterminal : half.IsVertex terminal := by
      norm_num [half, terminal, IsVertex, vertices, boundedWords]
    have hinterface : half.IsVertex interface := by
      norm_num [half, interface, IsVertex, vertices, boundedWords]
    have hdisplayed := corridor_rowEndpoints_of_internal_length_two
      (half.permute .view102) 1
      (by norm_num [half, BoundedCompositionLayer.permute, dimension])
      (by
        norm_num [half, BoundedCompositionLayer.permute, rowLower, capacity,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate])
      (by
        norm_num [half, BoundedCompositionLayer.permute, rowUpper, capacity,
          OrderedPlanarView.rowCoordinate])
      (by
        norm_num [half, BoundedCompositionLayer.permute, rowLength, rowLower,
          rowUpper, columnLower, columnUpper, capacity,
          OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate])
    have hdisplayed' : (half.permute .view102).Corridor
        (OrderedPlanarView.permuteWord .view102 terminal)
        (OrderedPlanarView.permuteWord .view102 interface) := by
      simpa [half, terminal, interface, BoundedCompositionLayer.permute,
        OrderedPlanarView.permuteWord, rowLowerEndpoint, rowUpperEndpoint,
        columnLower, columnUpper, capacity,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate] using hdisplayed
    exact (corridor_permuteWord_iff half .view102 terminal interface
      (by norm_num [half, dimension]) hterminal hinterface).1 hdisplayed'
  apply directCorridorSourceAlternatives half terminal interface
  · intro coordinate
    fin_cases coordinate <;> norm_num [half, dimension, capacity]
  · norm_num [half, ProperRank, totalCapacity]
  · norm_num [half, dimension]
  · norm_num [half, interface, coordinate, coordinateMaximum, totalCapacity,
      capacity]
  · exact hcorridor

theorem directCorridorSourceAlternatives_minimum_concrete :
    let half : BoundedCompositionLayer :=
      { capacities := [2, 2, 1], rank := 2 }
    let terminal : Vertex := [1, 1, 0]
    let interface : Vertex := [0, 1, 1]
    half.coordinate interface 0 + 1 = half.coordinate terminal 0 ∧
      ((half.coordinate terminal 1 = half.coordinate interface 1 ∧
          half.coordinate interface 2 =
            half.coordinate terminal 2 + 1 ∧
          ∃ view : OrderedPlanarView,
            (view = .view102 ∨ view = .view120) ∧
            half.rowLower view <
              half.coordinate interface view.rowCoordinate ∧
            half.coordinate interface view.rowCoordinate <
              half.rowUpper view ∧
            half.rowLength view
                (half.coordinate interface view.rowCoordinate) = 2 ∧
            ∀ vertex : Vertex,
              vertex ∈ half.rowVertices view
                  (half.coordinate interface view.rowCoordinate) ↔
                vertex = terminal ∨ vertex = interface) ∨
        (half.coordinate terminal 2 = half.coordinate interface 2 ∧
          half.coordinate interface 1 =
            half.coordinate terminal 1 + 1 ∧
          ∃ view : OrderedPlanarView,
            (view = .view201 ∨ view = .view210) ∧
            half.rowLower view <
              half.coordinate interface view.rowCoordinate ∧
            half.coordinate interface view.rowCoordinate <
              half.rowUpper view ∧
            half.rowLength view
                (half.coordinate interface view.rowCoordinate) = 2 ∧
            ∀ vertex : Vertex,
              vertex ∈ half.rowVertices view
                  (half.coordinate interface view.rowCoordinate) ↔
                vertex = terminal ∨ vertex = interface)) := by
  let half : BoundedCompositionLayer :=
    { capacities := [2, 2, 1], rank := 2 }
  let terminal : Vertex := [1, 1, 0]
  let interface : Vertex := [0, 1, 1]
  have hcorridor : half.Corridor terminal interface := by
    have hterminal : half.IsVertex terminal := by
      norm_num [half, terminal, IsVertex, vertices, boundedWords]
    have hinterface : half.IsVertex interface := by
      norm_num [half, interface, IsVertex, vertices, boundedWords]
    have hdisplayed := corridor_rowEndpoints_of_internal_length_two
      (half.permute .view102) 1
      (by norm_num [half, BoundedCompositionLayer.permute, dimension])
      (by
        norm_num [half, BoundedCompositionLayer.permute, rowLower, capacity,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate])
      (by
        norm_num [half, BoundedCompositionLayer.permute, rowUpper, capacity,
          OrderedPlanarView.rowCoordinate])
      (by
        norm_num [half, BoundedCompositionLayer.permute, rowLength, rowLower,
          rowUpper, columnLower, columnUpper, capacity,
          OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate])
    have hdisplayed' : (half.permute .view102).Corridor
        (OrderedPlanarView.permuteWord .view102 terminal)
        (OrderedPlanarView.permuteWord .view102 interface) := by
      have hreversed := corridor_symm (half.permute .view102)
        ((half.permute .view102).rowLowerEndpoint 1)
        ((half.permute .view102).rowUpperEndpoint 1) hdisplayed
      simpa [half, terminal, interface, BoundedCompositionLayer.permute,
        OrderedPlanarView.permuteWord, rowLowerEndpoint, rowUpperEndpoint,
        columnLower, columnUpper, capacity,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate] using hreversed
    exact (corridor_permuteWord_iff half .view102 terminal interface
      (by norm_num [half, dimension]) hterminal hinterface).1 hdisplayed'
  apply directCorridorSourceAlternatives_minimum half terminal interface
  · intro coordinate
    fin_cases coordinate <;> norm_num [half, dimension, capacity]
  · norm_num [half, ProperRank, totalCapacity]
  · norm_num [half, dimension]
  · norm_num [half, interface, coordinate, coordinateMinimum, totalCapacity,
      capacity]
  · exact hcorridor

theorem directSmallFactorStar_activePresentation_concrete :
    let half : BoundedCompositionLayer :=
      { capacities := [2, 2, 2], rank := 2 }
    ∃ presentation : SmallActivePresentation,
      presentation ∈ eligibleSmallActivePresentations ∧
      half.normalizePlanar = presentation.layer := by
  dsimp
  apply directSmallFactorStar_activePresentation _ [0, 1, 1] [2, 0, 0]
  · intro coordinate
    fin_cases coordinate <;> norm_num [dimension, capacity]
  · norm_num [ProperRank, totalCapacity]
  · norm_num [dimension]
  · norm_num [IsVertex, vertices, boundedWords]
  · norm_num [IsVertex, vertices, boundedWords]
  · exact e211_triangle_rank_two_smallFactorStar

theorem directSmallFactorStar_sharedParentPresentations_concrete :
    let layer : BoundedCompositionLayer :=
      { capacities := [5, 2, 3], rank := 5 }
    let cut : LayerCut layer :=
      { coordinate := 0
        coordinate_lt_dimension := by
          change 0 < 3
          omega
        cut := 2
        cut_lt_capacity := by
          change 2 < 5
          omega }
    ∃ lowerPresentation upperPresentation : SmallActivePresentation,
      lowerPresentation ∈ eligibleSmallActivePresentations ∧
      upperPresentation ∈ eligibleSmallActivePresentations ∧
      cut.lowerLayer.normalizePlanar = lowerPresentation.layer ∧
      cut.upperLayer.normalizePlanar = upperPresentation.layer ∧
      lowerPresentation.layer.SmallFactorStar
        (cut.lowerLayer.normalizePlanarWord [1, 1, 3])
        (cut.lowerLayer.normalizePlanarWord [2, 2, 1]) ∧
      upperPresentation.layer.SmallFactorStar
        (cut.upperLayer.normalizePlanarWord
          (cut.translateUpper [3, 0, 2]))
        (cut.upperLayer.normalizePlanarWord
          (cut.translateUpper [4, 1, 0])) ∧
      cut.lowerLayer.capacity 1 = layer.capacity 1 ∧
      cut.upperLayer.capacity 1 = layer.capacity 1 ∧
      cut.lowerLayer.capacity 2 = layer.capacity 2 ∧
      cut.upperLayer.capacity 2 = layer.capacity 2 ∧
      cut.lowerLayer.rank = layer.rank ∧
      cut.upperLayer.rank = layer.rank - cut.cut - 1 := by
  let layer : BoundedCompositionLayer :=
    { capacities := [5, 2, 3], rank := 5 }
  let cut : LayerCut layer :=
    { coordinate := 0
      coordinate_lt_dimension := by
        change 0 < 3
        omega
      cut := 2
      cut_lt_capacity := by
        change 2 < 5
        omega }
  have hlowerSmall :
      cut.lowerLayer.SmallFactorStar [1, 1, 3] [2, 2, 1] := by
    refine ⟨?_, ?_, ?_, by norm_num, ?_, .view012, ?_,
      { template := .triangle6, orientation := .reversed,
        profile := [1, 2, 3], first := ⟨1, 0⟩, second := ⟨2, 2⟩ },
      ?_, ?_, ?_⟩
    · norm_num [cut, layer, LayerCut.lowerLayer, replaceAt, dimension]
    · norm_num [cut, layer, LayerCut.lowerLayer, replaceAt, IsVertex,
        vertices, boundedWords]
    · norm_num [cut, layer, LayerCut.lowerLayer, replaceAt, IsVertex,
        vertices, boundedWords]
    · intro hadjacent
      have hbounds := adjacent_coordinate_bounds cut.lowerLayer
        [1, 1, 3] [2, 2, 1] hadjacent 2 (by
          norm_num [cut, layer, LayerCut.lowerLayer, replaceAt, dimension])
      norm_num [cut, layer, LayerCut.lowerLayer, replaceAt, coordinate] at hbounds
    · simp [orderedPlanarViews]
    · simp [badStarLiteralRows]
    · norm_num [cut, layer, LayerCut.lowerLayer, replaceAt, rowProfile,
        rowValues, rowLower, rowUpper, rowLength, columnLower, columnUpper,
        capacity, List.range_succ, OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate]
    · left
      constructor <;>
        norm_num [cut, layer, LayerCut.lowerLayer, replaceAt, rowPosition,
          rowLower, columnLower, capacity, coordinate,
          OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate]
  have hupperSmall : cut.upperLayer.SmallFactorStar
      (cut.translateUpper [3, 0, 2]) (cut.translateUpper [4, 1, 0]) := by
    refine ⟨?_, ?_, ?_, by norm_num [cut, layer, LayerCut.translateUpper,
      replaceAt, coordinate], ?_, .view012, ?_,
      { template := .triangle6, orientation := .original,
        profile := [3, 2, 1], first := ⟨0, 0⟩, second := ⟨1, 1⟩ },
      ?_, ?_, ?_⟩
    · norm_num [cut, layer, LayerCut.upperLayer, replaceAt, dimension]
    · norm_num [cut, layer, LayerCut.upperLayer, LayerCut.translateUpper,
        replaceAt, IsVertex, vertices, boundedWords, coordinate, capacity]
    · norm_num [cut, layer, LayerCut.upperLayer, LayerCut.translateUpper,
        replaceAt, IsVertex, vertices, boundedWords, coordinate, capacity]
    · intro hadjacent
      have hbounds := adjacent_coordinate_bounds cut.upperLayer
        (cut.translateUpper [3, 0, 2]) (cut.translateUpper [4, 1, 0])
        hadjacent 2 (by
          norm_num [cut, layer, LayerCut.upperLayer, replaceAt, dimension])
      norm_num [cut, layer, LayerCut.upperLayer, LayerCut.translateUpper,
        replaceAt, coordinate] at hbounds
    · simp [orderedPlanarViews]
    · simp [badStarLiteralRows]
    · norm_num [cut, layer, LayerCut.upperLayer, replaceAt, rowProfile,
        rowValues, rowLower, rowUpper, rowLength, columnLower, columnUpper,
        capacity, List.range_succ, OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate]
    · left
      constructor <;>
        norm_num [cut, layer, LayerCut.upperLayer, LayerCut.translateUpper,
          replaceAt, rowPosition, rowLower, columnLower, capacity, coordinate,
          OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate]
  apply directSmallFactorStar_sharedParentPresentations layer cut
    [1, 1, 3] [2, 2, 1] [3, 0, 2] [4, 1, 0]
  · intro coordinate
    fin_cases coordinate <;> norm_num [layer, dimension, capacity]
  · norm_num [layer, ProperRank, totalCapacity]
  · norm_num [layer, dimension]
  · rfl
  · norm_num [cut, layer, IsSeparatingProperRailCut, LayerCut.Separates,
      LayerCut.OnLowerSide, LayerCut.OnUpperSide, IsVertex, vertices,
      boundedWords, coordinate, t0, t1, capacity, totalCapacity]
  · exact hlowerSmall
  · exact hupperSmall

/-! ## Exact O2 review boundary -/

/-- The carrier of actual crossing edges, without choosing or numbering one. -/
def RailCrossingEdge {layer : BoundedCompositionLayer}
    (cut : LayerCut layer) : Type :=
  { edge : Vertex × Vertex // cut.CrossingEdge edge.1 edge.2 }

/-- The three concrete half-rejection predicates agree for two endpoint
pairs. -/
def SameHalfRejectionPredicates
    (firstLayer secondLayer : BoundedCompositionLayer)
    (firstTerminal firstInterface secondTerminal secondInterface : Vertex) :
    Prop :=
  (firstTerminal = firstInterface ↔ secondTerminal = secondInterface) ∧
  (firstLayer.Corridor firstTerminal firstInterface ↔
    secondLayer.Corridor secondTerminal secondInterface) ∧
  (firstLayer.SmallFactorStar firstTerminal firstInterface ↔
    secondLayer.SmallFactorStar secondTerminal secondInterface)

/-- Agreement of the three concrete disjuncts implies agreement of
`ECSRejected`. -/
theorem ecsRejected_iff_of_sameHalfRejectionPredicates
    (firstLayer secondLayer : BoundedCompositionLayer)
    (firstTerminal firstInterface secondTerminal secondInterface : Vertex)
    (hagrees : SameHalfRejectionPredicates firstLayer secondLayer
      firstTerminal firstInterface secondTerminal secondInterface) :
    firstLayer.ECSRejected firstTerminal firstInterface ↔
      secondLayer.ECSRejected secondTerminal secondInterface := by
  rcases hagrees with ⟨hequality, hcorridor, hsmall⟩
  simp only [ECSRejected]
  tauto

/-- Equality of the two interface lengths and of the two endpoint shifts. -/
def SameThinRailShape
    {firstLayer secondLayer : BoundedCompositionLayer}
    (firstCut : LayerCut firstLayer) (secondCut : LayerCut secondLayer) : Prop :=
  firstLayer.rowLength .view012 firstCut.cut =
      secondLayer.rowLength .view012 secondCut.cut ∧
  firstLayer.rowLength .view012 (firstCut.cut + 1) =
      secondLayer.rowLength .view012 (secondCut.cut + 1) ∧
  (firstLayer.columnLower .view012 firstCut.cut =
      firstLayer.columnLower .view012 (firstCut.cut + 1) ↔
    secondLayer.columnLower .view012 secondCut.cut =
      secondLayer.columnLower .view012 (secondCut.cut + 1)) ∧
  (firstLayer.columnUpper .view012 firstCut.cut =
      firstLayer.columnUpper .view012 (firstCut.cut + 1) ↔
    secondLayer.columnUpper .view012 secondCut.cut =
      secondLayer.columnUpper .view012 (secondCut.cut + 1))

/-- There is a good immediate successor of this oriented cut. -/
def HasGoodImmediateSuccessor
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex) : Prop :=
  ∃ rescued : LayerCut layer,
    IsImmediateSuccessorCut cut rescued ∧
    IsSeparatingProperRailCut rescued lowerTerminal upperTerminal ∧
    HasGoodRailEdgeAt rescued lowerTerminal upperTerminal

/-- Data and the six semantic preservation obligations for the value-five
saturation.  The construction is parameterized by the normalized parent
coordinates `c,D,b,d,R`; only `c,D,b,d` are bounded by five. -/
structure ThinRailSaturationWitness
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex) where
  representative : BoundedCompositionLayer
  representativeLowerTerminal : Vertex
  representativeUpperTerminal : Vertex
  representativeCut : LayerCut representative
  c : Nat
  delta : Nat
  b : Nat
  d : Nat
  residualRank : Nat
  representative_eq :
    representative =
      ({ capacities := [c + 1 + delta, b, d],
          rank := c + residualRank } :
        BoundedCompositionLayer)
  representative_cut_coordinate : representativeCut.coordinate = 0
  representative_cut_value : representativeCut.cut = c
  c_bounds : 1 ≤ c ∧ c ≤ 5
  delta_bounds : 1 ≤ delta ∧ delta ≤ 5
  b_bounds : 1 ≤ b ∧ b ≤ 5
  d_bounds : 1 ≤ d ∧ d ≤ 5
  residualRank_bounds : 2 ≤ residualRank ∧ residualRank < b + d
  representative_positive : representative.PositiveCapacities
  representative_proper : representative.ProperRank
  representative_dimension : representative.dimension = 3
  rail_shape : SameThinRailShape cut representativeCut
  failure :
    (FailedProperRailAt cut lowerTerminal upperTerminal ↔
      FailedProperRailAt representativeCut representativeLowerTerminal
        representativeUpperTerminal)
  badStar :
    (layer.BadStar lowerTerminal upperTerminal ↔
      representative.BadStar representativeLowerTerminal
        representativeUpperTerminal)
  lower_extremal :
    (IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal ↔
      IsLowerExtremalSeparatingProperRailCut representativeCut
        representativeLowerTerminal representativeUpperTerminal)
  sole :
    (IsSoleSeparatingProperRailCut cut lowerTerminal upperTerminal ↔
      IsSoleSeparatingProperRailCut representativeCut
        representativeLowerTerminal representativeUpperTerminal)
  adjacent_good :
    (HasGoodImmediateSuccessor cut lowerTerminal upperTerminal ↔
      HasGoodImmediateSuccessor representativeCut
        representativeLowerTerminal representativeUpperTerminal)
  diagonal :
    (ThinProperRailNormalizedDiagonalNormalForm
        layer lowerTerminal upperTerminal ↔
      ThinProperRailNormalizedDiagonalNormalForm representative
        representativeLowerTerminal representativeUpperTerminal)

/-- The high-risk O2 theorem.  This is a definition of the exact proposition
for lead review, not an assertion that the proposition has been proved. -/
def DirectThinRailSaturationStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ lowerTerminal upperTerminal : Vertex,
    ∀ cut : LayerCut layer,
      layer.PositiveCapacities →
      layer.ProperRank →
      layer.dimension = 3 →
      cut.coordinate = 0 →
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal →
      FailedProperRailAt cut lowerTerminal upperTerminal →
      Nonempty (ThinRailSaturationWitness cut lowerTerminal upperTerminal)

/-- Formula (1.1): on a displayed proper cut, lower extremality is exactly
terminal equality at the interface, the first positive cut, or unit residual
slack `b + d - R`. -/
theorem directLowerExtremal_iff
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta)
    (hresidual : 2 ≤ residualRank ∧ residualRank < b + d)
    (hcut : IsSeparatingProperRailCut
      (directValueFiveRepresentativeCut c delta b d residualRank)
      lowerTerminal upperTerminal) :
    IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal ↔
      (directValueFiveRepresentative c delta b d residualRank).coordinate
          lowerTerminal 0 = c ∨
        c = 1 ∨ b + d - residualRank = 1 := by
  let layer := directValueFiveRepresentative c delta b d residualRank
  let cut := directValueFiveRepresentativeCut c delta b d residualRank
  have hcoordinate : cut.coordinate = 0 := rfl
  have hcutValue : cut.cut = c := rfl
  constructor
  · intro hextremal
    by_contra hatoms
    simp only [not_or] at hatoms
    have hlowerSide : layer.coordinate lowerTerminal 0 ≤ c := by
      change (directValueFiveRepresentative c delta b d residualRank).coordinate
        lowerTerminal 0 ≤ c
      have := hcut.1.1.2
      change (directValueFiveRepresentative c delta b d residualRank).coordinate
        lowerTerminal 0 ≤ c at this
      exact this
    have hlowerStrict : layer.coordinate lowerTerminal 0 < c := by
      dsimp only [layer] at hlowerSide ⊢
      omega
    have hcTwo : 2 ≤ c := by omega
    have hgapTwo : 2 ≤ b + d - residualRank := by
      omega
    have hotherCapacity :
        c - 1 < layer.capacity 0 := by
      simp [layer, directValueFiveRepresentative, capacity]
      omega
    let other : LayerCut layer :=
      { coordinate := 0
        coordinate_lt_dimension := by
          simp [layer, directValueFiveRepresentative, dimension]
        cut := c - 1
        cut_lt_capacity := hotherCapacity }
    have hother : IsSeparatingProperRailCut other
        lowerTerminal upperTerminal := by
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨⟨hcut.1.1.1, ?_⟩, ⟨hcut.1.2.1, ?_⟩⟩
        · change layer.coordinate lowerTerminal 0 ≤ c - 1
          omega
        · change c - 1 < layer.coordinate upperTerminal 0
          have := hcut.1.2.2
          change c <
            (directValueFiveRepresentative c delta b d residualRank).coordinate
              upperTerminal 0 at this
          change c - 1 <
            (directValueFiveRepresentative c delta b d residualRank).coordinate
              upperTerminal 0
          omega
      · have ht0 := hcut.2.1
        change (directValueFiveRepresentative c delta b d residualRank).t0 0 <
          c at ht0
        change (directValueFiveRepresentative c delta b d residualRank).t0 0 <
          c - 1
        simp [directValueFiveRepresentative, t0, totalCapacity,
          capacity] at ht0 ⊢
        omega
      · have ht1 := hcut.2.2
        change c + 1 < layer.t1 0 at ht1
        change c - 1 + 1 < layer.t1 0
        omega
    have hminimum := hextremal.2 other rfl hother
    change c ≤ c - 1 at hminimum
    omega
  · intro hatoms
    refine ⟨hcut, ?_⟩
    intro other hotherCoordinate hother
    have hotherCoordinateZero : other.coordinate = 0 := by
      simpa [directValueFiveRepresentativeCut] using hotherCoordinate
    rcases hatoms with hequality | hcOne | hgapOne
    · have hlowerSide := hother.1.1.2
      change (directValueFiveRepresentative c delta b d residualRank).coordinate
        lowerTerminal other.coordinate ≤ other.cut at hlowerSide
      rw [hotherCoordinateZero, hequality] at hlowerSide
      simpa [directValueFiveRepresentativeCut] using hlowerSide
    · have ht0 := hother.2.1
      change (directValueFiveRepresentative c delta b d residualRank).t0
        other.coordinate < other.cut at ht0
      rw [hotherCoordinateZero] at ht0
      simpa [directValueFiveRepresentativeCut, hcOne] using
        (show 1 ≤ other.cut by
          have ht0Nonnegative : 0 ≤
              (directValueFiveRepresentative c delta b d residualRank).t0 0 :=
            Nat.zero_le _
          omega)
    · have ht0 := hother.2.1
      change (directValueFiveRepresentative c delta b d residualRank).t0
        other.coordinate < other.cut at ht0
      rw [hotherCoordinateZero] at ht0
      have ht0Value :
          (directValueFiveRepresentative c delta b d residualRank).t0 0 =
            c - 1 := by
        simp [directValueFiveRepresentative, t0, totalCapacity, capacity]
        omega
      rw [ht0Value] at ht0
      simpa [directValueFiveRepresentativeCut] using
        (show c ≤ other.cut by omega)

/-- Formulas (1.2)--(1.3): at a lower-extremal displayed cut, sole status is
equivalent to an upper terminal on the interface, `delta = 1`, or `R = 2`. -/
theorem directSole_iff
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta)
    (hresidual : 2 ≤ residualRank ∧ residualRank < b + d)
    (hextremal : IsLowerExtremalSeparatingProperRailCut
      (directValueFiveRepresentativeCut c delta b d residualRank)
      lowerTerminal upperTerminal) :
    IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal ↔
      (directValueFiveRepresentative c delta b d residualRank).coordinate
          upperTerminal 0 = c + 1 ∨
        delta = 1 ∨ residualRank = 2 := by
  let layer := directValueFiveRepresentative c delta b d residualRank
  let cut := directValueFiveRepresentativeCut c delta b d residualRank
  constructor
  · intro hsole
    by_contra hatoms
    simp only [not_or] at hatoms
    have hdeltaTwo : 2 ≤ delta := by omega
    have hresidualThree : 3 ≤ residualRank := by omega
    have hupperSide : c < layer.coordinate upperTerminal 0 := by
      have := hextremal.1.1.2.2
      change c <
        (directValueFiveRepresentative c delta b d residualRank).coordinate
          upperTerminal 0 at this
      exact this
    have hupperStrict : c + 1 < layer.coordinate upperTerminal 0 := by
      dsimp only [layer] at hupperSide ⊢
      omega
    have hotherCapacity : c + 1 < layer.capacity 0 := by
      simp [layer, directValueFiveRepresentative, capacity]
      omega
    let other : LayerCut layer :=
      { coordinate := 0
        coordinate_lt_dimension := by
          simp [layer, directValueFiveRepresentative, dimension]
        cut := c + 1
        cut_lt_capacity := hotherCapacity }
    have hother : IsSeparatingProperRailCut other
        lowerTerminal upperTerminal := by
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨⟨hextremal.1.1.1.1, ?_⟩,
          ⟨hextremal.1.1.2.1, ?_⟩⟩
        · change layer.coordinate lowerTerminal 0 ≤ c + 1
          have := hextremal.1.1.1.2
          change
            (directValueFiveRepresentative c delta b d residualRank).coordinate
              lowerTerminal 0 ≤ c at this
          change
            (directValueFiveRepresentative c delta b d residualRank).coordinate
              lowerTerminal 0 ≤ c + 1
          omega
        · change c + 1 < layer.coordinate upperTerminal 0
          exact hupperStrict
      · have ht0 := hextremal.1.2.1
        change (directValueFiveRepresentative c delta b d residualRank).t0 0 <
          c at ht0
        change (directValueFiveRepresentative c delta b d residualRank).t0 0 <
          c + 1
        omega
      · simp [other, layer, directValueFiveRepresentative, t1, capacity]
        omega
    have hequal := hsole other rfl hother
    change c + 1 = c at hequal
    omega
  · intro hatoms other hotherCoordinate hother
    have hlower := hextremal.2 other hotherCoordinate hother
    have hotherCoordinateZero : other.coordinate = 0 := by
      simpa [directValueFiveRepresentativeCut] using hotherCoordinate
    have hupper : other.cut ≤ c := by
      rcases hatoms with hequality | hdeltaOne | hresidualTwo
      · have hside := hother.1.2.2
        change other.cut <
          (directValueFiveRepresentative c delta b d residualRank).coordinate
            upperTerminal other.coordinate at hside
        rw [hotherCoordinateZero, hequality] at hside
        omega
      · have ht1 := hother.2.2
        change other.cut + 1 <
          (directValueFiveRepresentative c delta b d residualRank).t1
            other.coordinate at ht1
        rw [hotherCoordinateZero] at ht1
        simp [directValueFiveRepresentative, t1, capacity, hdeltaOne] at ht1
        omega
      · have ht1 := hother.2.2
        change other.cut + 1 <
          (directValueFiveRepresentative c delta b d residualRank).t1
            other.coordinate at ht1
        rw [hotherCoordinateZero] at ht1
        simp [directValueFiveRepresentative, t1, capacity, hresidualTwo] at ht1
        omega
    change other.cut = c
    have : c ≤ other.cut := by
      simpa [directValueFiveRepresentativeCut] using hlower
    omega

/-! ## Position-first source resolution -/

/-- The sharp lower-position bound from Section 1.1 of the position-first
route.  This is an all-order statement: the displayed parent parameters are
not bounded.  In the unit residual-gap branch, vertex membership supplies the
lower inequality through the exact value `t₀ = c - 1`. -/
theorem directLowerTerminal_splitPosition
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta)
    (hresidual : 2 ≤ residualRank ∧ residualRank < b + d)
    (hcut : IsSeparatingProperRailCut
      (directValueFiveRepresentativeCut c delta b d residualRank)
      lowerTerminal upperTerminal)
    (hextremal : IsLowerExtremalSeparatingProperRailCut
      (directValueFiveRepresentativeCut c delta b d residualRank)
      lowerTerminal upperTerminal) :
    c - 1 ≤
        (directValueFiveRepresentative c delta b d residualRank).coordinate
          lowerTerminal 0 ∧
      (directValueFiveRepresentative c delta b d residualRank).coordinate
          lowerTerminal 0 ≤ c := by
  have hupper := hcut.1.1.2
  change
    (directValueFiveRepresentative c delta b d residualRank).coordinate
      lowerTerminal 0 ≤ c at hupper
  have hatoms :=
    (directLowerExtremal_iff c delta b d residualRank lowerTerminal
      upperTerminal hc hdelta hresidual hcut).1 hextremal
  constructor
  · rcases hatoms with hequal | hcOne | hgapOne
    · omega
    · omega
    · have hlowerVertex := hcut.1.1.1
      have hminimum :=
        coordinateMinimum_le_coordinate_of_isVertex
          (directValueFiveRepresentative c delta b d residualRank) 0
          lowerTerminal (by
            simp [directValueFiveRepresentative, dimension]) (by omega)
          hlowerVertex
      have hminimumValue :
          (directValueFiveRepresentative c delta b d residualRank
            ).coordinateMinimum 0 =
            c - 1 := by
        simp [directValueFiveRepresentative, coordinateMinimum,
          totalCapacity, capacity]
        omega
      rw [hminimumValue] at hminimum
      exact hminimum
  · exact hupper

/-- One minimum-trimming step preserves the row length through the image of
any vertex.  The proof reuses the committed row-profile and row-position
invariance theorems instead of expanding min/max formulas. -/
private theorem direct_rowLength_trimCoordinateWord
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (view : OrderedPlanarView) (word : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3)
    (hword : layer.IsVertex word) :
    (layer.trimCoordinate coordinate).rowLength view
        ((layer.trimCoordinate coordinate).coordinate
          (layer.trimCoordinateWord coordinate word) view.rowCoordinate) =
      layer.rowLength view (layer.coordinate word view.rowCoordinate) := by
  have htrimmedVertex :=
    isVertex_trimCoordinateWord layer coordinate word hdimension
      hcoordinate hword
  have htrimmedDimension :
      (layer.trimCoordinate coordinate).dimension = 3 := by
    simpa [trimCoordinate_dimension] using hdimension
  calc
    (layer.trimCoordinate coordinate).rowLength view
        ((layer.trimCoordinate coordinate).coordinate
          (layer.trimCoordinateWord coordinate word) view.rowCoordinate) =
      ((layer.trimCoordinate coordinate).rowProfile view).getD
        ((layer.trimCoordinate coordinate).rowPosition view
          (layer.trimCoordinateWord coordinate word)).row 0 :=
      (rowProfile_getD_rowPosition (layer.trimCoordinate coordinate) view
        (layer.trimCoordinateWord coordinate word) htrimmedDimension
        htrimmedVertex).symm
    _ = (layer.rowProfile view).getD
        (layer.rowPosition view word).row 0 := by
      rw [rowProfile_trimCoordinate layer coordinate view hpositive hproper
        hdimension hcoordinate]
      rw [rowPosition_trimCoordinateWord layer coordinate view word
        hpositive hproper hdimension hcoordinate hword]
    _ = layer.rowLength view
        (layer.coordinate word view.rowCoordinate) :=
      rowProfile_getD_rowPosition layer view word hdimension hword

/-- Upper clipping fixes the row length through every actual
three-coordinate vertex. -/
private theorem direct_rowLength_clipPlanarWord_view012
    (layer : BoundedCompositionLayer) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    layer.clipPlanar.rowLength .view012
        (layer.clipPlanar.coordinate (layer.clipPlanarWord word) 0) =
      layer.rowLength .view012 (layer.coordinate word 0) := by
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, d, hcapacities⟩
  change capacities = [a, b, d] at hcapacities
  subst capacities
  rcases (isVertex_iff_of_three_capacities
      ({ capacities := [a, b, d], rank := rank } :
        BoundedCompositionLayer) word a b d rfl).1 hword with
    ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  change x + y + z = rank at hsum
  have htotal : rank ≤ a + b + d := by omega
  rw [clipPlanar_three a b d rank htotal,
    clipPlanarWord_three a b d rank x y z hx hy hz hsum]
  simp [rowLength, columnLower, columnUpper, rowLower, rowUpper,
    totalCapacity, capacity, BoundedCompositionLayer.coordinate,
    OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate, min_def]
  split_ifs <;> omega

/-- Successive minimum trimming preserves the displayed row length. -/
private theorem direct_rowLength_trimPlanarWord_view012
    (layer : BoundedCompositionLayer) (word : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    layer.trimPlanar.rowLength .view012
        (layer.trimPlanar.coordinate (layer.trimPlanarWord word) 0) =
      layer.rowLength .view012 (layer.coordinate word 0) := by
  let layer0 := layer.trimCoordinate 0
  let word0 := layer.trimCoordinateWord 0 word
  let layer1 := layer0.trimCoordinate 1
  let word1 := layer0.trimCoordinateWord 1 word0
  have hpositive0 := trimCoordinate_positiveCapacities layer 0 hpositive
    hproper hdimension (by omega)
  have hproper0 := trimCoordinate_properRank layer 0 hpositive hproper
    hdimension (by omega)
  have hdimension0 : layer0.dimension = 3 := by
    simpa [layer0, trimCoordinate_dimension] using hdimension
  have hword0 : layer0.IsVertex word0 :=
    isVertex_trimCoordinateWord layer 0 word hdimension (by omega) hword
  have hpositive1 := trimCoordinate_positiveCapacities layer0 1 hpositive0
    hproper0 hdimension0 (by omega)
  have hproper1 := trimCoordinate_properRank layer0 1 hpositive0 hproper0
    hdimension0 (by omega)
  have hdimension1 : layer1.dimension = 3 := by
    simpa [layer1, trimCoordinate_dimension] using hdimension0
  have hword1 : layer1.IsVertex word1 :=
    isVertex_trimCoordinateWord layer0 1 word0 hdimension0 (by omega) hword0
  change (layer1.trimCoordinate 2).rowLength .view012
      ((layer1.trimCoordinate 2).coordinate
        (layer1.trimCoordinateWord 2 word1) 0) =
    layer.rowLength .view012 (layer.coordinate word 0)
  calc
    (layer1.trimCoordinate 2).rowLength .view012
        ((layer1.trimCoordinate 2).coordinate
          (layer1.trimCoordinateWord 2 word1) 0) =
      layer1.rowLength .view012 (layer1.coordinate word1 0) :=
      direct_rowLength_trimCoordinateWord layer1 2 .view012 word1
        hpositive1 hproper1 hdimension1 (by omega) hword1
    _ = layer0.rowLength .view012 (layer0.coordinate word0 0) :=
      direct_rowLength_trimCoordinateWord layer0 1 .view012 word0
        hpositive0 hproper0 hdimension0 (by omega) hword0
    _ = layer.rowLength .view012 (layer.coordinate word 0) :=
      direct_rowLength_trimCoordinateWord layer 0 .view012 word
        hpositive hproper hdimension (by omega) hword

/-- Active normalization preserves the displayed row length through the
normalized image of a vertex. -/
private theorem direct_rowLength_normalizePlanarWord_view012
    (layer : BoundedCompositionLayer) (word : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    layer.normalizePlanar.rowLength .view012
        (layer.normalizePlanar.coordinate
          (layer.normalizePlanarWord word) 0) =
      layer.rowLength .view012 (layer.coordinate word 0) := by
  rw [normalizePlanar, normalizePlanarWord]
  rw [direct_rowLength_clipPlanarWord_view012 layer.trimPlanar
    (layer.trimPlanarWord word)
    (by simpa [trimPlanar, trimCoordinate_dimension] using hdimension)
    (isVertex_trimPlanarWord layer word hdimension hword)]
  exact direct_rowLength_trimPlanarWord_view012 layer word hpositive hproper
    hdimension hword

/-- Active normalization preserves the exact displayed row position of an
actual vertex.  This lets a bounded whole-word record retain the intrinsic
interface index without retaining any raw parent capacity. -/
private theorem direct_rowPosition_normalizePlanarWord_view012
    (layer : BoundedCompositionLayer) (word : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    layer.normalizePlanar.rowPosition .view012
        (layer.normalizePlanarWord word) =
      layer.rowPosition .view012 word := by
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, d, hcapacities⟩
  change capacities = [a, b, d] at hcapacities
  subst capacities
  rw [isVertex_iff_of_three_capacities
    ({ capacities := [a, b, d], rank := rank } :
      BoundedCompositionLayer) word a b d rfl] at hword
  rcases hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  have htotal : rank ≤ a + b + d := by
    simp [ProperRank, totalCapacity] at hproper
    omega
  rw [normalizePlanar_three_reflection a b d rank htotal,
    normalizePlanarWord_three a b d rank x y z hx hy hz hsum]
  simp [rowPosition, rowLower, columnLower, capacity,
    BoundedCompositionLayer.coordinate,
    OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate, Nat.min_def]
  split_ifs <;> omega

/-- The normalized rank is the raw rank after subtracting the three
attainable coordinate minima. -/
private theorem direct_rank_normalizePlanar
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 3)
    (hproper : layer.ProperRank) :
    layer.normalizePlanar.rank =
      layer.rank - layer.coordinateMinimum 0 -
        layer.coordinateMinimum 1 - layer.coordinateMinimum 2 := by
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, d, hcapacities⟩
  change capacities = [a, b, d] at hcapacities
  subst capacities
  rw [normalizePlanar_three_reflection]
  · simp [coordinateMinimum, totalCapacity, capacity]
    omega
  · simp [ProperRank, totalCapacity] at hproper
    omega

/-- In three displayed coordinates, the third attainable minimum has the
expected two-capacity complement formula. -/
private theorem direct_coordinateMinimum_two
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 3) :
    layer.coordinateMinimum 2 =
      layer.rank - (layer.capacity 0 + layer.capacity 1) := by
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, d, hcapacities⟩
  change capacities = [a, b, d] at hcapacities
  subst capacities
  simp [coordinateMinimum, totalCapacity, capacity]
  omega

/-- An all-order SmallFactor source cannot meet a coordinate-zero minimum or
maximum interface row of length two.  The only finite step is the preceding
active-presentation check; the arbitrary half is transported by active
normalization. -/
theorem directNoExtremeLengthTwoSmallFactor
    (half : BoundedCompositionLayer) (terminal interface : Vertex)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hterminal : half.IsVertex terminal) (hinterface : half.IsVertex interface)
    (hextreme :
      half.coordinate interface 0 = half.coordinateMinimum 0 ∨
        half.coordinate interface 0 = half.coordinateMaximum 0)
    (hlength :
      half.rowLength .view012 (half.coordinate interface 0) = 2)
    (hsmall : half.SmallFactorStar terminal interface) :
    False := by
  let normalized := half.normalizePlanar
  let normalizedWord := half.normalizePlanarWord
  obtain ⟨presentation, hpresentationMem, hpresentation⟩ :=
    directSmallFactorStar_activePresentation half terminal interface
      hpositive hproper hdimension hterminal hinterface hsmall
  have hterminalNormalized :
      presentation.layer.IsVertex (normalizedWord terminal) := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord half terminal hdimension hterminal
  have hinterfaceNormalized :
      presentation.layer.IsVertex (normalizedWord interface) := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord half interface hdimension hinterface
  have hsmallNormalized :
      presentation.layer.SmallFactorStar
        (normalizedWord terminal) (normalizedWord interface) := by
    rw [← hpresentation]
    exact (smallFactorStar_normalizePlanarWord_iff half terminal interface
      hpositive hproper hdimension hterminal hinterface).2 hsmall
  have hcoordinate :=
    coordinate_normalizePlanarWord half interface 0 hdimension (by omega)
      hinterface
  have hcapacity :=
    capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum half 0
      hdimension (by omega) hproper
  have hextremeNormalized :
      presentation.layer.coordinate (normalizedWord interface) 0 = 0 ∨
        presentation.layer.coordinate (normalizedWord interface) 0 =
          presentation.layer.capacity 0 := by
    rw [← hpresentation]
    rcases hextreme with hminimumEq | hmaximumEq
    · left
      dsimp [normalized, normalizedWord] at hcoordinate ⊢
      omega
    · right
      dsimp [normalized, normalizedWord] at hcoordinate hcapacity ⊢
      omega
  have hlengthNormalized :
      presentation.layer.rowLength .view012
          (presentation.layer.coordinate (normalizedWord interface) 0) = 2 := by
    rw [← hpresentation]
    rw [direct_rowLength_normalizePlanarWord_view012 half interface
      hpositive hproper hdimension hinterface]
    exact hlength
  have hpresentationChecked :=
    (List.all_eq_true.mp directSmallFactorExtremeLengthTwo_checked)
      presentation hpresentationMem
  have hterminalChecked :=
    (List.all_eq_true.mp hpresentationChecked)
      (normalizedWord terminal) hterminalNormalized
  have hentry :=
    (List.all_eq_true.mp hterminalChecked)
      (normalizedWord interface) hinterfaceNormalized
  have hsmallB :
      smallFactorStarB presentation.layer (normalizedWord terminal)
          (normalizedWord interface) = true :=
    (smallFactorStarB_eq_true_iff _ _ _).2 hsmallNormalized
  have hextremeB :
      (decide (presentation.layer.coordinate (normalizedWord interface) 0 = 0) ||
          decide (presentation.layer.coordinate (normalizedWord interface) 0 =
            presentation.layer.capacity 0)) = true := by
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using hextremeNormalized
  rw [hsmallB, hextremeB] at hentry
  simp [hlengthNormalized] at hentry

/-- A SmallFactor pair cannot remain on one coordinate-zero extreme row of
length three.  The whole-presentation certificate is used only after the
arbitrary half has been normalized. -/
theorem directNoSameExtremeLengthThreeSmallFactor
    (half : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hleft : half.IsVertex left) (hright : half.IsVertex right)
    (hsame : half.coordinate left 0 = half.coordinate right 0)
    (hextreme :
      half.coordinate right 0 = half.coordinateMinimum 0 ∨
        half.coordinate right 0 = half.coordinateMaximum 0)
    (hlength : half.rowLength .view012 (half.coordinate right 0) = 3)
    (hsmall : half.SmallFactorStar left right) :
    False := by
  let normalizedWord := half.normalizePlanarWord
  obtain ⟨presentation, hpresentationMem, hpresentation⟩ :=
    directSmallFactorStar_activePresentation half left right hpositive hproper
      hdimension hleft hright hsmall
  have hleftNormalized :
      presentation.layer.IsVertex (normalizedWord left) := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord half left hdimension hleft
  have hrightNormalized :
      presentation.layer.IsVertex (normalizedWord right) := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord half right hdimension hright
  have hsmallNormalized :
      presentation.layer.SmallFactorStar
        (normalizedWord left) (normalizedWord right) := by
    rw [← hpresentation]
    exact (smallFactorStar_normalizePlanarWord_iff half left right hpositive
      hproper hdimension hleft hright).2 hsmall
  have hleftCoordinate := coordinate_normalizePlanarWord half left 0
    hdimension (by omega) hleft
  have hrightCoordinate := coordinate_normalizePlanarWord half right 0
    hdimension (by omega) hright
  have hcapacity :=
    capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum half 0
      hdimension (by omega) hproper
  have hsameNormalized :
      presentation.layer.coordinate (normalizedWord left) 0 =
        presentation.layer.coordinate (normalizedWord right) 0 := by
    rw [← hpresentation]
    dsimp only [normalizedWord] at hleftCoordinate hrightCoordinate ⊢
    omega
  have hextremeNormalized :
      presentation.layer.coordinate (normalizedWord right) 0 = 0 ∨
        presentation.layer.coordinate (normalizedWord right) 0 =
          presentation.layer.capacity 0 := by
    rw [← hpresentation]
    rcases hextreme with hminimum | hmaximum
    · left
      dsimp only [normalizedWord] at hrightCoordinate ⊢
      omega
    · right
      dsimp only [normalizedWord] at hrightCoordinate ⊢
      omega
  have hlengthNormalized :
      presentation.layer.rowLength .view012
          (presentation.layer.coordinate (normalizedWord right) 0) = 3 := by
    rw [← hpresentation]
    rw [direct_rowLength_normalizePlanarWord_view012 half right hpositive
      hproper hdimension hright]
    exact hlength
  have hpresentationChecked :=
    (List.all_eq_true.mp directSmallFactorLengthThreeBoundary_checked)
      presentation hpresentationMem
  have hleftChecked :=
    (List.all_eq_true.mp hpresentationChecked)
      (normalizedWord left) hleftNormalized
  have hentry :=
    (List.all_eq_true.mp hleftChecked)
      (normalizedWord right) hrightNormalized
  have hsmallB :
      smallFactorStarB presentation.layer (normalizedWord left)
          (normalizedWord right) = true :=
    (smallFactorStarB_eq_true_iff _ _ _).2 hsmallNormalized
  have hcondition :
      (decide (presentation.layer.coordinate (normalizedWord left) 0 =
            presentation.layer.coordinate (normalizedWord right) 0) &&
        (decide (presentation.layer.coordinate (normalizedWord right) 0 = 0) ||
          decide (presentation.layer.coordinate (normalizedWord right) 0 =
            presentation.layer.capacity 0)) &&
        decide (presentation.layer.rowLength .view012
          (presentation.layer.coordinate (normalizedWord right) 0) = 3)) =
        true := by
    simp [hsameNormalized, hextremeNormalized, hlengthNormalized]
  rw [hsmallB, hcondition] at hentry
  simp at hentry

/-- Capacity one rules out the nominal minimum-to-depth-one SmallFactor
letter on a length-three interface.  This is the precise bounded exclusion
used to eliminate the uncovered `delta = 1` regime-00 word. -/
theorem directNoMinimumLengthThreeSmallFactor_capacityOne
    (half : BoundedCompositionLayer) (interface terminal : Vertex)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hinterface : half.IsVertex interface) (hterminal : half.IsVertex terminal)
    (hcapacity : half.capacity 0 = 1)
    (hminimum :
      half.coordinate interface 0 = half.coordinateMinimum 0)
    (hstep :
      half.coordinate interface 0 + 1 = half.coordinate terminal 0)
    (hlength :
      half.rowLength .view012 (half.coordinate interface 0) = 3)
    (hsmall : half.SmallFactorStar interface terminal) :
    False := by
  let normalizedWord := half.normalizePlanarWord
  obtain ⟨presentation, hpresentationMem, hpresentation⟩ :=
    directSmallFactorStar_activePresentation half interface terminal hpositive
      hproper hdimension hinterface hterminal hsmall
  have hinterfaceBound := coordinate_le_coordinateMaximum_of_isVertex
    half 0 interface hdimension (by omega) hinterface
  have hterminalBound := coordinate_le_coordinateMaximum_of_isVertex
    half 0 terminal hdimension (by omega) hterminal
  have hmaximumBound : half.coordinateMaximum 0 ≤ half.capacity 0 :=
    Nat.min_le_left _ _
  have hminimumZero : half.coordinateMinimum 0 = 0 := by omega
  have hmaximumOne : half.coordinateMaximum 0 = 1 := by omega
  have hinterfaceNormalized :
      presentation.layer.IsVertex (normalizedWord interface) := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord half interface hdimension hinterface
  have hterminalNormalized :
      presentation.layer.IsVertex (normalizedWord terminal) := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord half terminal hdimension hterminal
  have hsmallNormalized :
      presentation.layer.SmallFactorStar
        (normalizedWord interface) (normalizedWord terminal) := by
    rw [← hpresentation]
    exact (smallFactorStar_normalizePlanarWord_iff half interface terminal
      hpositive hproper hdimension hinterface hterminal).2 hsmall
  have hinterfaceCoordinate := coordinate_normalizePlanarWord half interface 0
    hdimension (by omega) hinterface
  have hterminalCoordinate := coordinate_normalizePlanarWord half terminal 0
    hdimension (by omega) hterminal
  have hnormalizedCapacity :=
    capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum half 0
      hdimension (by omega) hproper
  have hcapacityNormalized : presentation.layer.capacity 0 = 1 := by
    rw [← hpresentation]
    omega
  have hinterfaceZero :
      presentation.layer.coordinate (normalizedWord interface) 0 = 0 := by
    rw [← hpresentation]
    dsimp only [normalizedWord] at hinterfaceCoordinate ⊢
    omega
  have hterminalOne :
      presentation.layer.coordinate (normalizedWord terminal) 0 = 1 := by
    rw [← hpresentation]
    dsimp only [normalizedWord] at hterminalCoordinate ⊢
    omega
  have hlengthNormalized :
      presentation.layer.rowLength .view012 0 = 3 := by
    have hlengthAt :
        presentation.layer.rowLength .view012
            (presentation.layer.coordinate (normalizedWord interface) 0) = 3 := by
      rw [← hpresentation]
      rw [direct_rowLength_normalizePlanarWord_view012 half interface hpositive
        hproper hdimension hinterface]
      exact hlength
    rwa [hinterfaceZero] at hlengthAt
  have hpresentationChecked :=
    (List.all_eq_true.mp directSmallFactorLengthThreeBoundary_checked)
      presentation hpresentationMem
  have hinterfaceChecked :=
    (List.all_eq_true.mp hpresentationChecked)
      (normalizedWord interface) hinterfaceNormalized
  have hentry :=
    (List.all_eq_true.mp hinterfaceChecked)
      (normalizedWord terminal) hterminalNormalized
  have hsmallB :
      smallFactorStarB presentation.layer (normalizedWord interface)
          (normalizedWord terminal) = true :=
    (smallFactorStarB_eq_true_iff _ _ _).2 hsmallNormalized
  have hcondition :
      (decide (presentation.layer.capacity 0 = 1) &&
        decide (presentation.layer.coordinate (normalizedWord interface) 0 = 0) &&
        decide (presentation.layer.coordinate (normalizedWord terminal) 0 = 1) &&
        decide (presentation.layer.rowLength .view012 0 = 3)) = true := by
    simp [hcapacityNormalized, hinterfaceZero, hterminalOne,
      hlengthNormalized]
  rw [hsmallB, hcondition] at hentry
  simp at hentry

/-- An already bounded parent gives the identity saturation witness.  This
shows that the review object itself is constructively inhabited. -/
theorem thinRailSaturationWitness_self
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (c delta b d residualRank : Nat)
    (hlayer :
      layer =
        ({ capacities := [c + 1 + delta, b, d],
            rank := c + residualRank } :
          BoundedCompositionLayer))
    (hcoordinate : cut.coordinate = 0) (hcut : cut.cut = c)
    (hc : 1 ≤ c ∧ c ≤ 5) (hdelta : 1 ≤ delta ∧ delta ≤ 5)
    (hb : 1 ≤ b ∧ b ≤ 5) (hd : 1 ≤ d ∧ d ≤ 5)
    (hresidualRank : 2 ≤ residualRank ∧ residualRank < b + d)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3) :
    Nonempty (ThinRailSaturationWitness cut lowerTerminal upperTerminal) := by
  refine ⟨{
    representative := layer
    representativeLowerTerminal := lowerTerminal
    representativeUpperTerminal := upperTerminal
    representativeCut := cut
    c := c
    delta := delta
    b := b
    d := d
    residualRank := residualRank
    representative_eq := hlayer
    representative_cut_coordinate := hcoordinate
    representative_cut_value := hcut
    c_bounds := hc
    delta_bounds := hdelta
    b_bounds := hb
    d_bounds := hd
    residualRank_bounds := hresidualRank
    representative_positive := hpositive
    representative_proper := hproper
    representative_dimension := hdimension
    rail_shape := by simp [SameThinRailShape]
    failure := Iff.rfl
    badStar := Iff.rfl
    lower_extremal := Iff.rfl
    sole := Iff.rfl
    adjacent_good := Iff.rfl
    diagonal := Iff.rfl
  }⟩

/-- Failure of the whole current rail is the direct semantic transport
recorded by the saturation construction. -/
theorem ThinRailSaturationWitness.failedProperRailAt_iff
    {layer : BoundedCompositionLayer} {cut : LayerCut layer}
    {lowerTerminal upperTerminal : Vertex}
    (witness : ThinRailSaturationWitness cut lowerTerminal upperTerminal) :
    FailedProperRailAt cut lowerTerminal upperTerminal ↔
      FailedProperRailAt witness.representativeCut
        witness.representativeLowerTerminal
        witness.representativeUpperTerminal :=
  witness.failure

/-- A literal value-five parent instantiates the identity saturation
construction. -/
theorem thinRailSaturationWitness_concrete :
    let layer : BoundedCompositionLayer :=
      { capacities := [3, 1, 2], rank := 3 }
    let cut : LayerCut layer :=
      { coordinate := 0
        coordinate_lt_dimension := by
          change 0 < 3
          omega
        cut := 1
        cut_lt_capacity := by
          change 1 < 3
          omega }
    Nonempty (ThinRailSaturationWitness cut [1, 1, 1] [2, 0, 1]) := by
  dsimp
  apply thinRailSaturationWitness_self _ _ _ 1 1 1 2 2
  · rfl
  · rfl
  · rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro coordinate
    fin_cases coordinate <;>
      norm_num [BoundedCompositionLayer.dimension,
        BoundedCompositionLayer.capacity]
  · norm_num [ProperRank, totalCapacity]
  · norm_num [BoundedCompositionLayer.dimension]

/-! ## Private Appendix-A finite check -/

/-- The canonical first-applicable interpretation of the concrete rejection
disjunction.  It is private: public theorem boundaries continue to mention
only equality, `Corridor`, `SmallFactorStar`, and `ECSRejected`. -/
noncomputable def appendixAReasonAt
    (half : BoundedCompositionLayer) (first second : Vertex) :
    AppendixAReason := by
  classical
  exact if first = second then .equality
    else if half.Corridor first second then .corridor
    else if half.SmallFactorStar first second then .smallFactor
    else .clear

theorem appendixAReasonAt_eq_equality_iff
    (half : BoundedCompositionLayer) (first second : Vertex) :
    appendixAReasonAt half first second = .equality ↔ first = second := by
  classical
  simp only [appendixAReasonAt]
  split_ifs <;> simp_all

theorem appendixAReasonAt_eq_corridor_iff
    (half : BoundedCompositionLayer) (first second : Vertex) :
    appendixAReasonAt half first second = .corridor ↔
      first ≠ second ∧ half.Corridor first second := by
  classical
  simp only [appendixAReasonAt]
  split_ifs <;> simp_all

theorem appendixAReasonAt_eq_smallFactor_iff
    (half : BoundedCompositionLayer) (first second : Vertex) :
    appendixAReasonAt half first second = .smallFactor ↔
      first ≠ second ∧ ¬ half.Corridor first second ∧
        half.SmallFactorStar first second := by
  classical
  simp only [appendixAReasonAt]
  split_ifs <;> simp_all

private theorem appendixAReasonAt_eq_clear_iff
    (half : BoundedCompositionLayer) (first second : Vertex) :
    appendixAReasonAt half first second = .clear ↔
      first ≠ second ∧ ¬ half.Corridor first second ∧
        ¬ half.SmallFactorStar first second := by
  classical
  simp only [appendixAReasonAt]
  split_ifs <;> simp_all

/-- The private decoder loses no semantic information: being a non-dot
letter is exactly the original rejection disjunction. -/
theorem appendixAReasonAt_ne_clear_iff
    (half : BoundedCompositionLayer) (first second : Vertex) :
    appendixAReasonAt half first second ≠ .clear ↔
      half.ECSRejected first second := by
  classical
  simp only [appendixAReasonAt, ECSRejected]
  split_ifs <;> simp_all

/-- The exact lower and translated-upper reason words in canonical
lower-index/upper-index rail order. -/
private noncomputable def directLowerReasonWord
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal : Vertex) (ell : Fin 2) : List AppendixAReason := by
  classical
  exact
    (List.finRange (layer.rowLength .view012 cut.cut)).flatMap fun lower =>
      ((List.finRange (layer.rowLength .view012 (cut.cut + 1))).filter fun upper =>
        decide (RailAdj ell lower upper)).map fun _ =>
          appendixAReasonAt cut.lowerLayer lowerTerminal
            (layer.canonicalRowVertex cut.cut lower)

private noncomputable def directUpperReasonWord
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (upperTerminal : Vertex) (ell : Fin 2) : List AppendixAReason := by
  classical
  exact
    (List.finRange (layer.rowLength .view012 cut.cut)).flatMap fun lower =>
      ((List.finRange (layer.rowLength .view012 (cut.cut + 1))).filter fun upper =>
        decide (RailAdj ell lower upper)).map fun upper =>
          appendixAReasonAt cut.upperLayer
            (cut.translateUpper
              (layer.canonicalRowVertex (cut.cut + 1) upper))
            (cut.translateUpper upperTerminal)

/-- Failure covers every entry of the two canonical reason words. -/
theorem directReasonWords_cover
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (ell : Fin 2)
    (hrailEdge : ∀ lower upper, RailAdj ell lower upper →
      cut.CrossingEdge (layer.canonicalRowVertex cut.cut lower)
        (layer.canonicalRowVertex (cut.cut + 1) upper))
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal) :
    ∀ lower upper, RailAdj ell lower upper →
      appendixAReasonAt cut.lowerLayer lowerTerminal
          (layer.canonicalRowVertex cut.cut lower) ≠ .clear ∨
        appendixAReasonAt cut.upperLayer
          (cut.translateUpper
            (layer.canonicalRowVertex (cut.cut + 1) upper))
          (cut.translateUpper upperTerminal) ≠ .clear := by
  intro lower upper hadjacent
  have hcrossing := hrailEdge lower upper hadjacent
  rcases hfailed _ _ hcrossing with hlower | hupper
  · exact Or.inl ((appendixAReasonAt_ne_clear_iff _ _ _).2 hlower)
  · exact Or.inr ((appendixAReasonAt_ne_clear_iff _ _ _).2 hupper)

/-- Separating endpoint orientation places both displayed interface rows
inside the actual parent row range. -/
theorem directDisplayedRailRowBounds
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hseparates : cut.Separates lowerTerminal upperTerminal) :
    layer.rowLower .view012 ≤ cut.cut ∧
      cut.cut + 1 ≤ layer.rowUpper .view012 := by
  have hlowerBounds := isVertex_planar_bounds layer .view012 lowerTerminal
    hdimension hseparates.1.1
  have hupperBounds := isVertex_planar_bounds layer .view012 upperTerminal
    hdimension hseparates.2.1
  constructor
  · have hside := hseparates.1.2
    rw [hcoordinate] at hside
    have hbound : layer.rowLower .view012 ≤
        layer.coordinate lowerTerminal 0 := by
      simpa only [OrderedPlanarView.rowCoordinate] using hlowerBounds.1
    exact hbound.trans hside
  · have hside := hseparates.2.2
    rw [hcoordinate] at hside
    have hbound : layer.coordinate upperTerminal 0 ≤
        layer.rowUpper .view012 := by
      simpa only [OrderedPlanarView.rowCoordinate] using hupperBounds.2.1
    exact (by omega : cut.cut + 1 ≤
      layer.coordinate upperTerminal 0).trans hbound

/-- Semantic matching of one disclosed row against the arbitrary parent.
This private predicate contains no bounded representative and no parameter
bound: it compares the actual canonical reason words directly. -/
private def AppendixARow.Matches
    (row : AppendixARow) (layer : BoundedCompositionLayer)
    (cut : LayerCut layer) (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) : Prop :=
  row.lowerLength = layer.rowLength .view012 cut.cut ∧
  row.upperLength = layer.rowLength .view012 (cut.cut + 1) ∧
  row.lowerShift = decide (ell.val = 1) ∧
  row.upperShift = decide (rho.val = 1) ∧
  decodeAppendixAWord row.lowerText =
    directLowerReasonWord layer cut lowerTerminal ell ∧
  decodeAppendixAWord row.upperText =
    directUpperReasonWord layer cut upperTerminal ell

private def appendixARowWellFormed (row : AppendixARow) : Bool :=
  let lower := decodeAppendixAWord row.lowerText
  let upper := decodeAppendixAWord row.upperText
  lower.length == row.lowerLength + row.upperLength - 1 &&
  upper.length == row.lowerLength + row.upperLength - 1 &&
  appendixAWordCovered lower upper

set_option maxRecDepth 10000 in
/-- A small kernel check of the disclosed table: 28 distinct covered rows,
the first ten blocked rows, and outcome counts `10+6+6+4+2`. -/
private theorem appendixARows_checked :
    appendixARows.length = 28 ∧
    appendixARows.Nodup ∧
    (∀ row ∈ appendixARows, appendixARowWellFormed row = true) ∧
    (∀ row ∈ appendixARows.take 10, row.outcome = .blocked) ∧
    (∀ row ∈ appendixARows.drop 10, row.outcome ≠ .blocked) ∧
    (appendixARows.filter fun row => row.outcome = .blocked).length = 10 ∧
    (appendixARows.filter fun row => row.outcome = .next).length = 6 ∧
    (appendixARows.filter fun row => row.outcome = .previous).length = 6 ∧
    (appendixARows.filter fun row => row.outcome = .both).length = 4 ∧
    (appendixARows.filter fun row => row.outcome = .diagonal).length = 2 ∧
    ((appendixARows.filter fun row => row.outcome = .diagonal).map
      fun row => (row.lowerText, row.upperText)) =
        [("CCC..", "..CCC"), ("..CCC", "CCC..")] := by
  decide

/-- Public numerical footprint of the private finite certificate. -/
theorem appendixAFiniteOutcomeCheck : 10 + 6 + 6 + 4 + 2 = 28 := by
  have h := appendixARows_checked
  omega

/-- Propositional reflection of the representative-table conjunct of the
single finite certificate. -/
private theorem directSaturationCells_checked
    (cell : DirectSaturationCell) : cell.IsChecked := by
  have hall := List.all_eq_true.mp valueFiveConcreteOutcome_checked.2
  exact
    hall cell (by cases cell <;> simp [directSaturationCells])

/-- Restore the complete two-vertex-slice clause omitted from the fast
Corridor core. -/
theorem valueFiveCorridorCoreB_eq_true_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    valueFiveCorridorCoreB layer left right = true ↔
      layer.Corridor left right := by
  constructor
  · intro hcore
    simp only [valueFiveCorridorCoreB, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true] at hcore
    rcases hcore with
      ⟨hne, view, hview, ⟨⟨⟨hrow, hrowLower⟩, hrowUpper⟩, hlength⟩⟩
    refine ⟨hdimension, hleft, hright, hne, view, hview, hrow,
      hrowLower, hrowUpper, hlength, ?_⟩
    intro vertex
    constructor
    · intro hvertexMem
      have hvertexData :=
        (mem_rowVertices_iff layer view
          (layer.coordinate left view.rowCoordinate) vertex).1 hvertexMem
      have hvertex := hvertexData.1
      have hvertexRow := hvertexData.2
      have hleftBounds :=
        isVertex_planar_bounds layer view left hdimension hleft
      have hrightBounds :=
        isVertex_planar_bounds layer view right hdimension hright
      have hvertexBounds :=
        isVertex_planar_bounds layer view vertex hdimension hvertex
      have hwidth :
          layer.columnUpper view
              (layer.coordinate left view.rowCoordinate) =
            layer.columnLower view
                (layer.coordinate left view.rowCoordinate) + 1 := by
        rw [rowLength, if_pos ⟨by omega, by omega⟩] at hlength
        omega
      have hleftColumn := hleftBounds.2.2
      have hrightColumn := hrightBounds.2.2
      have hvertexColumn := hvertexBounds.2.2
      rw [← hrow] at hrightColumn
      rw [hvertexRow] at hvertexColumn
      have hleftCases :
          layer.coordinate left view.columnCoordinate =
              layer.columnLower view
                (layer.coordinate left view.rowCoordinate) ∨
            layer.coordinate left view.columnCoordinate =
              layer.columnUpper view
                (layer.coordinate left view.rowCoordinate) := by
        omega
      have hrightCases :
          layer.coordinate right view.columnCoordinate =
              layer.columnLower view
                (layer.coordinate left view.rowCoordinate) ∨
            layer.coordinate right view.columnCoordinate =
              layer.columnUpper view
                (layer.coordinate left view.rowCoordinate) := by
        omega
      have hvertexCases :
          layer.coordinate vertex view.columnCoordinate =
              layer.columnLower view
                (layer.coordinate left view.rowCoordinate) ∨
            layer.coordinate vertex view.columnCoordinate =
              layer.columnUpper view
                (layer.coordinate left view.rowCoordinate) := by
        omega
      have heq_of_coordinates
          (first second : Vertex)
          (hfirst : layer.IsVertex first) (hsecond : layer.IsVertex second)
          (hfirstRow : layer.coordinate first view.rowCoordinate =
            layer.coordinate second view.rowCoordinate)
          (hfirstColumn : layer.coordinate first view.columnCoordinate =
            layer.coordinate second view.columnCoordinate) :
          first = second := by
        apply rowPosition_injective_on_vertices layer view first second
          hdimension hfirst hsecond
        simp [rowPosition, hfirstRow, hfirstColumn]
      rcases hleftCases with hleftLower | hleftUpper <;>
        rcases hrightCases with hrightLower | hrightUpper
      · exact False.elim (hne
          (heq_of_coordinates left right hleft hright hrow
            (hleftLower.trans hrightLower.symm)))
      · rcases hvertexCases with hvertexLower | hvertexUpper
        · exact Or.inl
            (heq_of_coordinates vertex left hvertex hleft hvertexRow
              (hvertexLower.trans hleftLower.symm))
        · exact Or.inr
            (heq_of_coordinates vertex right hvertex hright
              (hvertexRow.trans hrow)
              (hvertexUpper.trans hrightUpper.symm))
      · rcases hvertexCases with hvertexLower | hvertexUpper
        · exact Or.inr
            (heq_of_coordinates vertex right hvertex hright
              (hvertexRow.trans hrow)
              (hvertexLower.trans hrightLower.symm))
        · exact Or.inl
            (heq_of_coordinates vertex left hvertex hleft hvertexRow
              (hvertexUpper.trans hleftUpper.symm))
      · exact False.elim (hne
          (heq_of_coordinates left right hleft hright hrow
            (hleftUpper.trans hrightUpper.symm)))
    · intro heq
      rcases heq with heq | heq
      · subst vertex
        exact (mem_rowVertices_iff layer view
          (layer.coordinate left view.rowCoordinate) left).2
          ⟨hleft, rfl⟩
      · subst vertex
        exact (mem_rowVertices_iff layer view
          (layer.coordinate left view.rowCoordinate) right).2
          ⟨hright, hrow.symm⟩
  · rintro ⟨_, _, _, hne, view, hview, hrow, hrowLower, hrowUpper,
      hlength, _⟩
    simp only [valueFiveCorridorCoreB, Bool.and_eq_true,
      decide_eq_true_eq, List.any_eq_true]
    exact ⟨hne, view, hview,
      ⟨⟨⟨hrow, hrowLower⟩, hrowUpper⟩, hlength⟩⟩

private theorem valueFiveSmallFactorCoreB_eq_true_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    valueFiveSmallFactorCoreB layer (valueFiveProfiles layer)
        left right = true ↔
      layer.SmallFactorStar left right := by
  rw [← smallFactorStarB_eq_true_iff]
  have hleftMem : left ∈ layer.vertices := hleft
  have hrightMem : right ∈ layer.vertices := hright
  have hadjacent :
      valueFiveAdjacentB layer left right =
        layer.adjacentB left right := by
    simp [valueFiveAdjacentB, adjacentB, hleftMem, hrightMem]
  simp [valueFiveSmallFactorCoreB, valueFiveProfiles, hadjacent,
    smallFactorStarB, matchesBadStarLiteralRowB, hdimension, hleftMem,
    hrightMem]

private theorem valueFiveAdjacentB_eq_true_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    valueFiveAdjacentB layer left right = true ↔
      layer.Adjacent left right := by
  simp [valueFiveAdjacentB, Adjacent, UnitTransfer, hleft, hright]

private theorem valueFiveReasonAt_eq_appendixAReasonAt
    (layer : BoundedCompositionLayer) (first second : Vertex)
    (hdimension : layer.dimension = 3)
    (hfirst : layer.IsVertex first) (hsecond : layer.IsVertex second) :
    valueFiveReasonAt layer (valueFiveProfiles layer) first second =
      appendixAReasonAt layer first second := by
  classical
  by_cases hequality : first = second
  · simp [valueFiveReasonAt, appendixAReasonAt, hequality]
  · by_cases hcorridor :
        valueFiveCorridorCoreB layer first second = true
    · have hcorridor' :=
        (valueFiveCorridorCoreB_eq_true_iff layer first second hdimension
          hfirst hsecond).1 hcorridor
      simp [valueFiveReasonAt, appendixAReasonAt, hequality, hcorridor,
        hcorridor']
    · have hcorridor' : ¬ layer.Corridor first second := by
        intro hfalse
        exact hcorridor
          ((valueFiveCorridorCoreB_eq_true_iff layer first second
            hdimension hfirst hsecond).2 hfalse)
      by_cases hsmall :
          valueFiveSmallFactorCoreB layer (valueFiveProfiles layer)
            first second = true
      · have hsmall' :=
          (valueFiveSmallFactorCoreB_eq_true_iff layer first second
            hdimension hfirst hsecond).1 hsmall
        simp [valueFiveReasonAt, appendixAReasonAt, hequality, hcorridor,
          hcorridor', hsmall, hsmall']
      · have hsmall' : ¬ layer.SmallFactorStar first second := by
          intro hfalse
          exact hsmall
            ((valueFiveSmallFactorCoreB_eq_true_iff layer first second
              hdimension hfirst hsecond).2 hfalse)
        simp [valueFiveReasonAt, appendixAReasonAt, hequality, hcorridor,
          hcorridor', hsmall, hsmall']

/-- Normalization is injective on the actual vertex carrier.  This is the
equality component needed to transport a first-applicable E/C/S word. -/
private theorem directNormalizePlanarWord_eq_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.normalizePlanarWord left = layer.normalizePlanarWord right ↔
      left = right := by
  constructor
  · intro hequal
    have hleftLength : left.length = 3 :=
      (layer.isVertex_length left hleft).trans hdimension
    have hrightLength : right.length = 3 :=
      (layer.isVertex_length right hright).trans hdimension
    have hcoordinate (coordinate : Nat) (hcoordinate : coordinate < 3) :
        layer.coordinate left coordinate =
          layer.coordinate right coordinate := by
      have hleftCoordinate := coordinate_normalizePlanarWord layer left
        coordinate hdimension hcoordinate hleft
      have hrightCoordinate := coordinate_normalizePlanarWord layer right
        coordinate hdimension hcoordinate hright
      have hequalCoordinate := congrArg
        (fun word => layer.normalizePlanar.coordinate word coordinate) hequal
      have hleftMinimum := coordinateMinimum_le_coordinate_of_isVertex
        layer coordinate left hdimension hcoordinate hleft
      have hrightMinimum := coordinateMinimum_le_coordinate_of_isVertex
        layer coordinate right hdimension hcoordinate hright
      rw [hleftCoordinate, hrightCoordinate] at hequalCoordinate
      omega
    rcases List.length_eq_three.mp hleftLength with ⟨x, y, z, rfl⟩
    rcases List.length_eq_three.mp hrightLength with ⟨u, v, w, rfl⟩
    have hx := hcoordinate 0 (by omega)
    have hy := hcoordinate 1 (by omega)
    have hz := hcoordinate 2 (by omega)
    simp [BoundedCompositionLayer.coordinate] at hx hy hz
    simp [hx, hy, hz]
  · exact fun hequal => congrArg layer.normalizePlanarWord hequal

/-- One actual SmallFactor incidence selects a single bounded active
presentation in which every E/C/S incidence of the half is reflected
simultaneously.  In particular, callers may form a whole rail word without
choosing unrelated presentations for its letters. -/
theorem directSmallFactorStar_wholeWordPresentation
    (half : BoundedCompositionLayer) (anchorLeft anchorRight : Vertex)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hanchorLeft : half.IsVertex anchorLeft)
    (hanchorRight : half.IsVertex anchorRight)
    (hsmall : half.SmallFactorStar anchorLeft anchorRight) :
    ∃ presentation : SmallActivePresentation,
      presentation ∈ eligibleSmallActivePresentations ∧
      half.normalizePlanar = presentation.layer ∧
      ∀ left right : Vertex,
        half.IsVertex left →
        half.IsVertex right →
        appendixAReasonAt half left right =
          valueFiveReasonAt presentation.layer
            (valueFiveProfiles presentation.layer)
            (half.normalizePlanarWord left)
            (half.normalizePlanarWord right) := by
  classical
  obtain ⟨presentation, hpresentationMem, hpresentation⟩ :=
    directSmallFactorStar_activePresentation half anchorLeft anchorRight
      hpositive hproper hdimension hanchorLeft hanchorRight hsmall
  refine ⟨presentation, hpresentationMem, hpresentation, ?_⟩
  intro left right hleft hright
  have hleftNormalized :
      presentation.layer.IsVertex (half.normalizePlanarWord left) := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord half left hdimension hleft
  have hrightNormalized :
      presentation.layer.IsVertex (half.normalizePlanarWord right) := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord half right hdimension hright
  rw [valueFiveReasonAt_eq_appendixAReasonAt presentation.layer
      (half.normalizePlanarWord left) (half.normalizePlanarWord right)
      (by rw [← hpresentation]
          exact (normalizePlanar_isActivelyTrimmed half hpositive hproper
            hdimension).1)
      hleftNormalized hrightNormalized]
  rw [← hpresentation]
  have hequality :
      (left = right) ↔
        (half.normalizePlanarWord left =
          half.normalizePlanarWord right) :=
    (directNormalizePlanarWord_eq_iff half left right hdimension hleft
      hright).symm
  have hcorridor :=
    directCorridor_normalizePlanarWord_iff half left right hpositive hproper
      hdimension hleft hright
  have hsmallNormalized :=
    smallFactorStar_normalizePlanarWord_iff half left right hpositive hproper
      hdimension hleft hright
  simp only [appendixAReasonAt]
  split_ifs <;> simp_all

/-- Pull the checked regime-00 three-by-three word back from one active
SmallFactor presentation.  The caller supplies the five-edge coverage
Boolean and the intrinsic row positions; this theorem supplies the exact
lower index and normalized `S/C/.` upper source word. -/
theorem directZeroZeroLengthThreeWord_reflected
    (half : BoundedCompositionLayer)
    (terminal q0 q1 q2 : Vertex) (lowerIndex : Fin 3)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hterminal : half.IsVertex terminal)
    (hq0 : half.IsVertex q0) (hq1 : half.IsVertex q1)
    (hq2 : half.IsVertex q2)
    (hminimumZero : half.coordinateMinimum 0 = 0)
    (hlength : half.rowLength .view012 0 = 3)
    (hq0Zero : half.coordinate q0 0 = 0)
    (hq1Zero : half.coordinate q1 0 = 0)
    (hq2Zero : half.coordinate q2 0 = 0)
    (hq0Column : (half.rowPosition .view012 q0).column = 0)
    (hq1Column : (half.rowPosition .view012 q1).column = 1)
    (hq2Column : (half.rowPosition .view012 q2).column = 2)
    (hsmallReason :
      .smallFactor ∈
        [appendixAReasonAt half q0 terminal,
          appendixAReasonAt half q1 terminal,
          appendixAReasonAt half q2 terminal])
    (hcovered :
      directZeroZeroLengthThreeCovered
        [appendixAReasonAt half q0 terminal,
          appendixAReasonAt half q1 terminal,
          appendixAReasonAt half q2 terminal]
        lowerIndex.val = true) :
    lowerIndex.val = 2 ∧
      half.normalizePlanar =
        ({ capacities := [2, 2, 2], rank := 2 } :
          BoundedCompositionLayer) ∧
      half.normalizePlanarWord terminal = [1, 1, 0] ∧
      [appendixAReasonAt half q0 terminal,
          appendixAReasonAt half q1 terminal,
          appendixAReasonAt half q2 terminal] =
        [.smallFactor, .corridor, .clear] := by
  classical
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hsmallReason
  obtain hreason | hreason | hreason := hsmallReason
  all_goals
    have hsmall :=
      (appendixAReasonAt_eq_smallFactor_iff _ _ _).1 hreason.symm |>.2.2
    obtain ⟨presentation, hpresentationMem, hpresentation, hword⟩ :=
      directSmallFactorStar_wholeWordPresentation half _ terminal hpositive
        hproper hdimension (by assumption) hterminal hsmall
    let normalizedTerminal := half.normalizePlanarWord terminal
    let normalizedQ0 := half.normalizePlanarWord q0
    let normalizedQ1 := half.normalizePlanarWord q1
    let normalizedQ2 := half.normalizePlanarWord q2
    have hterminalNormalized :
        presentation.layer.IsVertex normalizedTerminal := by
      rw [← hpresentation]
      exact isVertex_normalizePlanarWord half terminal hdimension hterminal
    have hq0Normalized :
        presentation.layer.IsVertex normalizedQ0 := by
      rw [← hpresentation]
      exact isVertex_normalizePlanarWord half q0 hdimension hq0
    have hq1Normalized :
        presentation.layer.IsVertex normalizedQ1 := by
      rw [← hpresentation]
      exact isVertex_normalizePlanarWord half q1 hdimension hq1
    have hq2Normalized :
        presentation.layer.IsVertex normalizedQ2 := by
      rw [← hpresentation]
      exact isVertex_normalizePlanarWord half q2 hdimension hq2
    have hreasonQ0 :=
      hword q0 terminal hq0 hterminal
    have hreasonQ1 :=
      hword q1 terminal hq1 hterminal
    have hreasonQ2 :=
      hword q2 terminal hq2 hterminal
    have hnormalizedLength :
        presentation.layer.rowLength .view012 0 = 3 := by
      rw [← hpresentation]
      have hrowLength :=
        direct_rowLength_normalizePlanarWord_view012 half q0 hpositive
          hproper hdimension hq0
      have hcoordinate := coordinate_normalizePlanarWord half q0 0
        hdimension (by omega) hq0
      rw [hq0Zero, hminimumZero] at hcoordinate
      rw [hcoordinate, hq0Zero] at hrowLength
      exact hrowLength.trans hlength
    have hnormalizedQ0Zero :
        presentation.layer.coordinate normalizedQ0 0 = 0 := by
      rw [← hpresentation]
      have hcoordinate := coordinate_normalizePlanarWord half q0 0
        hdimension (by omega) hq0
      simpa [normalizedQ0, hq0Zero, hminimumZero] using hcoordinate
    have hnormalizedQ1Zero :
        presentation.layer.coordinate normalizedQ1 0 = 0 := by
      rw [← hpresentation]
      have hcoordinate := coordinate_normalizePlanarWord half q1 0
        hdimension (by omega) hq1
      simpa [normalizedQ1, hq1Zero, hminimumZero] using hcoordinate
    have hnormalizedQ2Zero :
        presentation.layer.coordinate normalizedQ2 0 = 0 := by
      rw [← hpresentation]
      have hcoordinate := coordinate_normalizePlanarWord half q2 0
        hdimension (by omega) hq2
      simpa [normalizedQ2, hq2Zero, hminimumZero] using hcoordinate
    have hnormalizedQ0Column :
        (presentation.layer.rowPosition .view012 normalizedQ0).column = 0 := by
      rw [← hpresentation]
      simpa [normalizedQ0,
        direct_rowPosition_normalizePlanarWord_view012 half q0 hpositive
          hproper hdimension hq0] using hq0Column
    have hnormalizedQ1Column :
        (presentation.layer.rowPosition .view012 normalizedQ1).column = 1 := by
      rw [← hpresentation]
      simpa [normalizedQ1,
        direct_rowPosition_normalizePlanarWord_view012 half q1 hpositive
          hproper hdimension hq1] using hq1Column
    have hnormalizedQ2Column :
        (presentation.layer.rowPosition .view012 normalizedQ2).column = 2 := by
      rw [← hpresentation]
      simpa [normalizedQ2,
        direct_rowPosition_normalizePlanarWord_view012 half q2 hpositive
          hproper hdimension hq2] using hq2Column
    have hlowerIndexMem : lowerIndex.val ∈ [0, 1, 2] := by
      simp only [List.mem_cons, List.mem_singleton]
      omega
    have hpresentationChecked :=
      (List.all_eq_true.mp directZeroZeroLengthThreeWord_checked)
        presentation hpresentationMem
    dsimp only [directZeroZeroLengthThreeWordCheck] at hpresentationChecked
    have hterminalChecked :=
      (List.all_eq_true.mp hpresentationChecked)
        normalizedTerminal hterminalNormalized
    have hq0Checked :=
      (List.all_eq_true.mp hterminalChecked) normalizedQ0 hq0Normalized
    have hq1Checked :=
      (List.all_eq_true.mp hq0Checked) normalizedQ1 hq1Normalized
    have hq2Checked :=
      (List.all_eq_true.mp hq1Checked) normalizedQ2 hq2Normalized
    have hentry :=
      (List.all_eq_true.mp hq2Checked) lowerIndex.val hlowerIndexMem
    have hsmallNormalized :
        .smallFactor ∈
          [valueFiveReasonAt presentation.layer
              (valueFiveProfiles presentation.layer)
              normalizedQ0 normalizedTerminal,
            valueFiveReasonAt presentation.layer
              (valueFiveProfiles presentation.layer)
              normalizedQ1 normalizedTerminal,
            valueFiveReasonAt presentation.layer
              (valueFiveProfiles presentation.layer)
              normalizedQ2 normalizedTerminal] := by
      simpa [hreasonQ0, hreasonQ1, hreasonQ2] using
        (show .smallFactor ∈
          [appendixAReasonAt half q0 terminal,
            appendixAReasonAt half q1 terminal,
            appendixAReasonAt half q2 terminal] from
          (by simp [hreason]))
    have hcoveredNormalized :
        directZeroZeroLengthThreeCovered
          [valueFiveReasonAt presentation.layer
              (valueFiveProfiles presentation.layer)
              normalizedQ0 normalizedTerminal,
            valueFiveReasonAt presentation.layer
              (valueFiveProfiles presentation.layer)
              normalizedQ1 normalizedTerminal,
            valueFiveReasonAt presentation.layer
              (valueFiveProfiles presentation.layer)
              normalizedQ2 normalizedTerminal]
          lowerIndex.val = true := by
      simpa [hreasonQ0, hreasonQ1, hreasonQ2] using hcovered
    simp only [Bool.not_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hentry
    rcases hentry with hfalse | hresult
    · simp [hnormalizedLength, hnormalizedQ0Zero, hnormalizedQ1Zero,
        hnormalizedQ2Zero, hnormalizedQ0Column, hnormalizedQ1Column,
        hnormalizedQ2Column, hsmallNormalized, hcoveredNormalized] at hfalse
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hresult
      have hlowerIndex := hresult.1.1.1
      have hpresentationLayer := hresult.1.1.2
      have hterminalWord := hresult.1.2
      have hreasons := hresult.2
      refine ⟨hlowerIndex, hpresentation.trans hpresentationLayer,
        hterminalWord, ?_⟩
      simpa [hreasonQ0, hreasonQ1, hreasonQ2] using hreasons

/-- Reflection of the bounded active-presentation check.  If one of two
distinct maximum-interface rejections is a SmallFactor rejection, the two
vertices cannot exhaust a length-two extreme row.  The only computation here
is `directNoCompleteExtremeTwoRejections_checked`, whose carrier consists of
eligible active presentations and their vertices. -/
private theorem directNoCompleteExtremeTwoRejections_of_smallFactor
    (half : BoundedCompositionLayer) (terminal first second : Vertex)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hterminal : half.IsVertex terminal) (hfirst : half.IsVertex first)
    (hsecond : half.IsVertex second)
    (hterminalPosition :
      half.coordinate terminal 0 + 1 = half.coordinate first 0 ∨
        half.coordinate terminal 0 = half.coordinate first 0)
    (hfirstMaximum :
      half.coordinate first 0 = half.coordinateMaximum 0)
    (hsecondMaximum :
      half.coordinate second 0 = half.coordinateMaximum 0)
    (hfirstNeSecond : first ≠ second)
    (hnormalizedLength :
      half.normalizePlanar.rowLength .view012
        (half.normalizePlanar.coordinate
          (half.normalizePlanarWord first) 0) = 2)
    (hfirstRejected : half.ECSRejected terminal first)
    (hsecondRejected : half.ECSRejected terminal second)
    (hsmall : half.SmallFactorStar terminal first ∨
      half.SmallFactorStar terminal second) :
    False := by
  let normalized := half.normalizePlanar
  let normalizedWord := half.normalizePlanarWord
  have hterminalNormalized :
      normalized.IsVertex (normalizedWord terminal) :=
    isVertex_normalizePlanarWord half terminal hdimension hterminal
  have hfirstNormalized : normalized.IsVertex (normalizedWord first) :=
    isVertex_normalizePlanarWord half first hdimension hfirst
  have hsecondNormalized : normalized.IsVertex (normalizedWord second) :=
    isVertex_normalizePlanarWord half second hdimension hsecond
  have hnormalizedDimension : normalized.dimension = 3 :=
    (normalizePlanar_isActivelyTrimmed half hpositive hproper
      hdimension).1
  have hfirstRejectedNormalized :
      normalized.ECSRejected (normalizedWord terminal) (normalizedWord first) := by
    rcases hfirstRejected with hequal | hcorridor | hsmallFirst
    · exact Or.inl (congrArg normalizedWord hequal)
    · exact Or.inr ((badStar_normalizePlanarWord_iff half terminal first
        hpositive hproper hdimension hterminal hfirst).2 (Or.inl hcorridor))
    · exact Or.inr ((badStar_normalizePlanarWord_iff half terminal first
        hpositive hproper hdimension hterminal hfirst).2 (Or.inr hsmallFirst))
  have hsecondRejectedNormalized :
      normalized.ECSRejected (normalizedWord terminal) (normalizedWord second) := by
    rcases hsecondRejected with hequal | hcorridor | hsmallSecond
    · exact Or.inl (congrArg normalizedWord hequal)
    · exact Or.inr ((badStar_normalizePlanarWord_iff half terminal second
        hpositive hproper hdimension hterminal hsecond).2 (Or.inl hcorridor))
    · exact Or.inr ((badStar_normalizePlanarWord_iff half terminal second
        hpositive hproper hdimension hterminal hsecond).2 (Or.inr hsmallSecond))
  have hfirstCoordinate := coordinate_normalizePlanarWord half first 0
    hdimension (by omega) hfirst
  have hsecondCoordinate := coordinate_normalizePlanarWord half second 0
    hdimension (by omega) hsecond
  have hcapacity :=
    capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum half 0
      hdimension (by omega) hproper
  have hfirstAtCapacity :
      normalized.coordinate (normalizedWord first) 0 =
        normalized.capacity 0 := by
    dsimp [normalized, normalizedWord] at hfirstCoordinate hcapacity ⊢
    omega
  have hsecondAtCapacity :
      normalized.coordinate (normalizedWord second) 0 =
        normalized.capacity 0 := by
    dsimp [normalized, normalizedWord] at hsecondCoordinate hcapacity ⊢
    omega
  have hterminalCoordinate := coordinate_normalizePlanarWord half terminal 0
    hdimension (by omega) hterminal
  have hterminalMinimum :=
    coordinateMinimum_le_coordinate_of_isVertex half 0 terminal
      hdimension (by omega) hterminal
  have hterminalPositionNormalized :
      normalized.coordinate (normalizedWord terminal) 0 + 1 =
          normalized.coordinate (normalizedWord first) 0 ∨
        normalized.coordinate (normalizedWord terminal) 0 =
          normalized.coordinate (normalizedWord first) 0 := by
    dsimp [normalized, normalizedWord] at hterminalCoordinate hfirstCoordinate ⊢
    rcases hterminalPosition with hstep | hsame
    · left
      omega
    · right
      omega
  obtain ⟨presentation, hpresentationMem, hpresentation⟩ :=
    match hsmall with
    | Or.inl hsmallFirst =>
        directSmallFactorStar_activePresentation half terminal first
          hpositive hproper hdimension hterminal hfirst hsmallFirst
    | Or.inr hsmallSecond =>
        directSmallFactorStar_activePresentation half terminal second
          hpositive hproper hdimension hterminal hsecond hsmallSecond
  have hpresentationDimension : presentation.layer.dimension = 3 := by
    rw [← hpresentation]
    exact hnormalizedDimension
  have hterminalPresentation :
      presentation.layer.IsVertex (normalizedWord terminal) := by
    rwa [← hpresentation]
  have hfirstPresentation :
      presentation.layer.IsVertex (normalizedWord first) := by
    rwa [← hpresentation]
  have hsecondPresentation :
      presentation.layer.IsVertex (normalizedWord second) := by
    rwa [← hpresentation]
  have hfirstReason :
      valueFiveReasonAt presentation.layer
          (valueFiveProfiles presentation.layer)
          (normalizedWord terminal) (normalizedWord first) ≠ .clear := by
    rw [valueFiveReasonAt_eq_appendixAReasonAt presentation.layer
      (normalizedWord terminal) (normalizedWord first)
      hpresentationDimension hterminalPresentation hfirstPresentation]
    apply (appendixAReasonAt_ne_clear_iff _ _ _).2
    rwa [← hpresentation]
  have hsecondReason :
      valueFiveReasonAt presentation.layer
          (valueFiveProfiles presentation.layer)
          (normalizedWord terminal) (normalizedWord second) ≠ .clear := by
    rw [valueFiveReasonAt_eq_appendixAReasonAt presentation.layer
      (normalizedWord terminal) (normalizedWord second)
      hpresentationDimension hterminalPresentation hsecondPresentation]
    apply (appendixAReasonAt_ne_clear_iff _ _ _).2
    rwa [← hpresentation]
  have hsmallPresentation :
      presentation.layer.SmallFactorStar
          (normalizedWord terminal) (normalizedWord first) ∨
        presentation.layer.SmallFactorStar
          (normalizedWord terminal) (normalizedWord second) := by
    rcases hsmall with hsmallFirst | hsmallSecond
    · left
      rw [← hpresentation]
      exact (smallFactorStar_normalizePlanarWord_iff half terminal first
        hpositive hproper hdimension hterminal hfirst).2 hsmallFirst
    · right
      rw [← hpresentation]
      exact (smallFactorStar_normalizePlanarWord_iff half terminal second
        hpositive hproper hdimension hterminal hsecond).2 hsmallSecond
  have hpresentationChecked :=
    (List.all_eq_true.mp directNoCompleteExtremeTwoRejections_checked)
      presentation hpresentationMem
  have hterminalChecked :=
    (List.all_eq_true.mp hpresentationChecked)
      (normalizedWord terminal) hterminalPresentation
  have hfirstChecked :=
    (List.all_eq_true.mp hterminalChecked)
      (normalizedWord first) hfirstPresentation
  have hentry :=
    (List.all_eq_true.mp hfirstChecked)
      (normalizedWord second) hsecondPresentation
  have hfirstAtCapacity' :
      presentation.layer.coordinate (normalizedWord first) 0 =
        presentation.layer.capacity 0 := by
    rwa [← hpresentation]
  have hsecondAtCapacity' :
      presentation.layer.coordinate (normalizedWord second) 0 =
        presentation.layer.capacity 0 := by
    rwa [← hpresentation]
  have hterminalPositionPresentation :
      presentation.layer.coordinate (normalizedWord terminal) 0 + 1 =
          presentation.layer.coordinate (normalizedWord first) 0 ∨
        presentation.layer.coordinate (normalizedWord terminal) 0 =
          presentation.layer.coordinate (normalizedWord first) 0 := by
    rwa [← hpresentation]
  have hnormalizedLength' :
      presentation.layer.rowLength .view012
        (presentation.layer.coordinate (normalizedWord first) 0) = 2 := by
    rwa [← hpresentation]
  have hneNormalized :
      normalizedWord first ≠ normalizedWord second := by
    intro hequal
    apply hfirstNeSecond
    have honeFirst := coordinate_normalizePlanarWord half first 1
      hdimension (by omega) hfirst
    have honeSecond := coordinate_normalizePlanarWord half second 1
      hdimension (by omega) hsecond
    have honeNormalized := congrArg
      (fun word => normalized.coordinate word 1) hequal
    have hzero :
        half.coordinate first 0 = half.coordinate second 0 := by
      rw [hfirstMaximum, hsecondMaximum]
    have hone :
        half.coordinate first 1 = half.coordinate second 1 := by
      have hfirstMinimum :=
        coordinateMinimum_le_coordinate_of_isVertex half 1 first
          hdimension (by omega) hfirst
      have hsecondMinimum :=
        coordinateMinimum_le_coordinate_of_isVertex half 1 second
          hdimension (by omega) hsecond
      dsimp [normalizedWord, normalized] at honeNormalized honeFirst honeSecond
      omega
    apply rowPosition_injective_on_vertices half .view012 first second
      hdimension hfirst hsecond
    simp [rowPosition, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, hzero, hone]
  have hnormalizedLengthAtCapacity :
      presentation.layer.rowLength .view012 (presentation.layer.capacity 0) = 2 := by
    rw [← hfirstAtCapacity']
    exact hnormalizedLength'
  have hterminalPositionAtCapacity :
      presentation.layer.coordinate (normalizedWord terminal) 0 + 1 =
          presentation.layer.capacity 0 ∨
        presentation.layer.coordinate (normalizedWord terminal) 0 =
          presentation.layer.capacity 0 := by
    rcases hterminalPositionPresentation with hstep | hsame
    · left
      rwa [← hfirstAtCapacity']
    · right
      rwa [← hfirstAtCapacity']
  have hcondition :
      (decide (normalizedWord first ≠ normalizedWord second) &&
        (decide (presentation.layer.coordinate (normalizedWord terminal) 0 + 1 =
            presentation.layer.coordinate (normalizedWord first) 0) ||
          decide (presentation.layer.coordinate (normalizedWord terminal) 0 =
            presentation.layer.coordinate (normalizedWord first) 0)) &&
        decide (presentation.layer.coordinate (normalizedWord first) 0 =
          presentation.layer.capacity 0) &&
        decide (presentation.layer.coordinate (normalizedWord second) 0 =
          presentation.layer.capacity 0) &&
        decide (presentation.layer.rowLength .view012
          (presentation.layer.coordinate (normalizedWord first) 0) = 2) &&
        decide (valueFiveReasonAt presentation.layer
          (valueFiveProfiles presentation.layer)
          (normalizedWord terminal) (normalizedWord first) ≠ .clear) &&
        decide (valueFiveReasonAt presentation.layer
          (valueFiveProfiles presentation.layer)
          (normalizedWord terminal) (normalizedWord second) ≠ .clear) &&
        (smallFactorStarB presentation.layer
            (normalizedWord terminal) (normalizedWord first) ||
          smallFactorStarB presentation.layer
            (normalizedWord terminal) (normalizedWord second))) = true := by
    simp [Bool.and_eq_true, decide_eq_true_eq, hneNormalized,
      hterminalPositionAtCapacity, hfirstAtCapacity', hsecondAtCapacity',
      hnormalizedLengthAtCapacity, hfirstReason, hsecondReason,
      smallFactorStarB_eq_true_iff, hsmallPresentation]
  rw [hcondition] at hentry
  simp at hentry

/-- Two distinct vertices cannot both be Corridor rejections from the same
terminal while exhausting a coordinate-zero maximum row of length two.
The mixed alternatives are excluded by the strict internality retained in
`directCorridorSourceAlternatives`. -/
private theorem directNoCompleteExtremeTwoCorridors
    (half : BoundedCompositionLayer) (terminal first second : Vertex)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hterminal : half.IsVertex terminal) (hfirst : half.IsVertex first)
    (hsecond : half.IsVertex second)
    (hfirstMaximum :
      half.coordinate first 0 = half.coordinateMaximum 0)
    (hsecondMaximum :
      half.coordinate second 0 = half.coordinateMaximum 0)
    (hresidualDepth : half.capacity 0 + 2 ≤ half.rank)
    (hfirstNeSecond : first ≠ second)
    (hrowLength :
      half.rowLength .view012 (half.coordinate first 0) = 2)
    (hfirstCorridor : half.Corridor terminal first)
    (hsecondCorridor : half.Corridor terminal second) :
    False := by
  obtain ⟨_, hfirstSource⟩ :=
    directCorridorSourceAlternatives half terminal first hpositive hproper
      hdimension hfirstMaximum hfirstCorridor
  obtain ⟨_, hsecondSource⟩ :=
    directCorridorSourceAlternatives half terminal second hpositive hproper
      hdimension hsecondMaximum hsecondCorridor
  have hcapacityLeRank : half.capacity 0 ≤ half.rank := by omega
  have hmaximumCapacity :
      half.coordinateMaximum 0 = half.capacity 0 := by
    simp [coordinateMaximum, hcapacityLeRank]
  rw [hmaximumCapacity] at hfirstMaximum hsecondMaximum
  rcases hfirstSource with hfirstSource | hfirstSource
  · rcases hfirstSource with
      ⟨hfirstOne, hfirstTwo, firstView, hfirstView, hfirstLower,
        hfirstUpper, hfirstLength, _⟩
    rcases hsecondSource with hsecondSource | hsecondSource
    · apply hfirstNeSecond
      apply rowPosition_injective_on_vertices half .view012 first second
        hdimension hfirst hsecond
      simp [rowPosition, OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate, hfirstMaximum, hsecondMaximum,
        hfirstOne, hsecondSource.1] <;> omega
    · rcases hsecondSource with
        ⟨hsecondTwo, hsecondOne, secondView, hsecondView, hsecondLower,
          hsecondUpper, hsecondLength, _⟩
      rcases List.length_eq_three.mp hdimension with
        ⟨a, b, d, hcapacities⟩
      rcases (isVertex_iff_of_three_capacities half terminal a b d
          hcapacities).1 hterminal with
        ⟨x, hx, y, hy, z, hz, rfl, hterminalSum⟩
      rcases (isVertex_iff_of_three_capacities half first a b d
          hcapacities).1 hfirst with
        ⟨u, hu, v, hv, w, hw, rfl, hfirstSum⟩
      rcases (isVertex_iff_of_three_capacities half second a b d
          hcapacities).1 hsecond with
        ⟨p, hp, q, hq, r, hr, rfl, hsecondSum⟩
      rcases hfirstView with rfl | rfl <;>
        rcases hsecondView with rfl | rfl
      all_goals
        simp [coordinate, coordinateMaximum, rowLength, rowLower, rowUpper, columnLower,
          columnUpper, capacity, OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate, hcapacities] at *
        split at * <;> omega
  · rcases hfirstSource with
      ⟨hfirstTwo, hfirstOne, firstView, hfirstView, hfirstLower,
        hfirstUpper, hfirstLength, _⟩
    rcases hsecondSource with hsecondSource | hsecondSource
    · rcases hsecondSource with
        ⟨hsecondOne, hsecondTwo, secondView, hsecondView, hsecondLower,
          hsecondUpper, hsecondLength, _⟩
      rcases List.length_eq_three.mp hdimension with
        ⟨a, b, d, hcapacities⟩
      rcases (isVertex_iff_of_three_capacities half terminal a b d
          hcapacities).1 hterminal with
        ⟨x, hx, y, hy, z, hz, rfl, hterminalSum⟩
      rcases (isVertex_iff_of_three_capacities half first a b d
          hcapacities).1 hfirst with
        ⟨u, hu, v, hv, w, hw, rfl, hfirstSum⟩
      rcases (isVertex_iff_of_three_capacities half second a b d
          hcapacities).1 hsecond with
        ⟨p, hp, q, hq, r, hr, rfl, hsecondSum⟩
      rcases hfirstView with rfl | rfl <;>
        rcases hsecondView with rfl | rfl
      all_goals
        simp [coordinate, coordinateMaximum, rowLength, rowLower, rowUpper, columnLower,
          columnUpper, capacity, OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate, hcapacities] at *
        split at * <;> omega
    · apply hfirstNeSecond
      apply rowPosition_injective_on_vertices half .view021 first second
        hdimension hfirst hsecond
      simp [rowPosition, OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate, hfirstMaximum, hsecondMaximum,
        hfirstTwo, hsecondSource.1] <;> omega

/-- A maximum coordinate-zero row of length two cannot be completely
rejected from one terminal at residual depth at least two.  Equality and
Corridor cases are symbolic; the SmallFactor cases use only the bounded
extreme-length-two exclusion. -/
private theorem directNoCompleteMaximumLengthTwoRejections
    (half : BoundedCompositionLayer) (terminal first second : Vertex)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hterminal : half.IsVertex terminal) (hfirst : half.IsVertex first)
    (hsecond : half.IsVertex second)
    (hfirstMaximum :
      half.coordinate first 0 = half.coordinateMaximum 0)
    (hsecondMaximum :
      half.coordinate second 0 = half.coordinateMaximum 0)
    (hresidualDepth : half.capacity 0 + 2 ≤ half.rank)
    (hfirstNeSecond : first ≠ second)
    (hrowLength :
      half.rowLength .view012 (half.coordinate first 0) = 2)
    (hfirstRejected : half.ECSRejected terminal first)
    (hsecondRejected : half.ECSRejected terminal second) :
    False := by
  have hsecondLength :
      half.rowLength .view012 (half.coordinate second 0) = 2 := by
    rw [hsecondMaximum, ← hfirstMaximum]
    exact hrowLength
  rcases hfirstRejected with hfirstEqual | hfirstCorridor | hfirstSmall
  · rcases hsecondRejected with hsecondEqual | hsecondCorridor | hsecondSmall
    · exact hfirstNeSecond (hfirstEqual.symm.trans hsecondEqual)
    · have hstep :=
        (directCorridorSourceAlternatives half terminal second hpositive
          hproper hdimension hsecondMaximum hsecondCorridor).1
      subst first
      omega
    · exact directNoExtremeLengthTwoSmallFactor half terminal second
        hpositive hproper hdimension hterminal hsecond
        (Or.inr hsecondMaximum) hsecondLength hsecondSmall
  · rcases hsecondRejected with hsecondEqual | hsecondCorridor | hsecondSmall
    · have hstep :=
        (directCorridorSourceAlternatives half terminal first hpositive
          hproper hdimension hfirstMaximum hfirstCorridor).1
      subst second
      omega
    · exact directNoCompleteExtremeTwoCorridors half terminal first second
        hpositive hproper hdimension hterminal hfirst hsecond hfirstMaximum
        hsecondMaximum hresidualDepth hfirstNeSecond hrowLength
        hfirstCorridor hsecondCorridor
    · exact directNoExtremeLengthTwoSmallFactor half terminal second
        hpositive hproper hdimension hterminal hsecond
        (Or.inr hsecondMaximum) hsecondLength hsecondSmall
  · exact directNoExtremeLengthTwoSmallFactor half terminal first
      hpositive hproper hdimension hterminal hfirst
      (Or.inr hfirstMaximum) hrowLength hfirstSmall

/-- Every lower vertex of a nondegenerate balanced shifted rail has an upper
neighbor.  This is the small arithmetic coverage fact used to turn an empty
upper rejection window into a complete lower rejection window. -/
private theorem directRailAdj_exists_upper
    {L U : Nat} (ell rho : Fin 2)
    (hL : 2 ≤ L) (hU : 2 ≤ U)
    (hlength : U + rho.val = L + ell.val)
    (lower : Fin L) :
    ∃ upper : Fin U, RailAdj ell lower upper := by
  by_cases hwithin : lower.val + ell.val < U
  · exact ⟨⟨lower.val + ell.val, hwithin⟩, Or.inl rfl⟩
  · have hpositive : 0 < lower.val + ell.val := by omega
    refine ⟨⟨lower.val + ell.val - 1, by omega⟩, Or.inr ?_⟩
    change lower.val + ell.val - 1 + 1 = lower.val + ell.val
    exact Nat.sub_add_cancel hpositive

/-- Transport the sharp split-position bound from the displayed parameter
presentation back to the arbitrary cut supplied by source resolution. -/
private theorem directLowerTerminal_splitPosition_of_display
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (hlayer :
      layer = directValueFiveRepresentative c delta b d residualRank)
    (hcoordinate : cut.coordinate = 0)
    (hcutValue : cut.cut = c)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta)
    (hresidual : 2 ≤ residualRank ∧ residualRank < b + d)
    (hcut : IsSeparatingProperRailCut cut lowerTerminal upperTerminal)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal) :
    c - 1 ≤ layer.coordinate lowerTerminal 0 ∧
      layer.coordinate lowerTerminal 0 ≤ c := by
  subst layer
  have hcutEq :
      cut = directValueFiveRepresentativeCut c delta b d residualRank := by
    cases cut
    simp_all [directValueFiveRepresentativeCut]
  subst cut
  exact directLowerTerminal_splitPosition c delta b d residualRank
    lowerTerminal upperTerminal hc hdelta hresidual hcut hextremal

/-- Coverage cannot be carried entirely by the lower rejection window at a
lower-extremal direct cut.  The proof is all-order: only the SmallFactor
subcase is reflected to the bounded active-presentation certificate. -/
theorem directUpperSideHit
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal) :
    ∃ upper : Fin (layer.rowLength .view012 (cut.cut + 1)),
      cut.upperLayer.ECSRejected
        (cut.translateUpper
          (layer.canonicalRowVertex (cut.cut + 1) upper))
        (cut.translateUpper upperTerminal) := by
  classical
  have hcut := hextremal.1
  have hrowBounds := directDisplayedRailRowBounds layer cut lowerTerminal
    upperTerminal hdimension hcoordinate hcut.1
  have hlengths := directFailedProperRail_lengths_two_to_four layer cut
    lowerTerminal upperTerminal hpositive hproper hdimension hcoordinate
    hcut hfailed
  obtain ⟨ell, rho, hrailLength, hrailEdge⟩ :=
    exists_canonicalRailBits layer cut hrowBounds.1 hrowBounds.2
      hdimension hcoordinate
  by_contra hnoUpper
  rw [not_exists] at hnoUpper
  have hallLower
      (lower : Fin (layer.rowLength .view012 cut.cut)) :
      cut.lowerLayer.ECSRejected lowerTerminal
        (layer.canonicalRowVertex cut.cut lower) := by
    obtain ⟨upper, hadjacent⟩ :=
      directRailAdj_exists_upper ell rho hlengths.1 hlengths.2.2.1
        hrailLength lower
    rcases hfailed _ _ (hrailEdge lower upper hadjacent) with hlower | hupper
    · exact hlower
    · exact False.elim (hnoUpper upper hupper)
  have hlowerHalf := lowerLayer_positive_proper_effective_of_t0_lt_cut
    layer cut hpositive hproper hdimension hcut.2.1
  have hlowerTerminalHalf : cut.lowerLayer.IsVertex lowerTerminal :=
    LayerCut.lowerLayer_isVertex_of_onLowerSide cut lowerTerminal hcut.1.1
  have hlowerWindow := lowerECSWindow_canonical_twoWindow layer cut
    lowerTerminal hrowBounds.1 hrowBounds.2 hdimension hcoordinate
    hlowerHalf.1 hlowerHalf.2.1 hlowerTerminalHalf
  have hlowerWindowEq :
      lowerECSWindow cut lowerTerminal
          (layer.canonicalRowVertex cut.cut) = Finset.univ := by
    ext lower
    simp [hallLower lower]
  have hlowerLengthLeTwo :
      layer.rowLength .view012 cut.cut ≤ 2 := by
    have hcard := hlowerWindow.1
    rw [hlowerWindowEq] at hcard
    simpa using hcard
  have hlowerLength :
      layer.rowLength .view012 cut.cut = 2 := by
    omega
  let firstIndex : Fin (layer.rowLength .view012 cut.cut) :=
    ⟨0, by omega⟩
  let secondIndex : Fin (layer.rowLength .view012 cut.cut) :=
    ⟨1, by omega⟩
  let first := layer.canonicalRowVertex cut.cut firstIndex
  let second := layer.canonicalRowVertex cut.cut secondIndex
  have hfirstParent : layer.IsVertex first :=
    canonicalRowVertex_isVertex layer cut.cut firstIndex hdimension
      hrowBounds.1 (by omega)
  have hsecondParent : layer.IsVertex second :=
    canonicalRowVertex_isVertex layer cut.cut secondIndex hdimension
      hrowBounds.1 (by omega)
  have hfirst : cut.lowerLayer.IsVertex first :=
    LayerCut.lowerLayer_isVertex_of_onLowerSide cut first
      ⟨hfirstParent, by rw [hcoordinate]; simp [first]⟩
  have hsecond : cut.lowerLayer.IsVertex second :=
    LayerCut.lowerLayer_isVertex_of_onLowerSide cut second
      ⟨hsecondParent, by rw [hcoordinate]; simp [second]⟩
  have hfirstNeSecond : first ≠ second := by
    intro hequal
    have hone := congrArg (fun word => layer.coordinate word 1) hequal
    simp [first, second, firstIndex, secondIndex] at hone
  have hfirstRejected :
      cut.lowerLayer.ECSRejected lowerTerminal first :=
    hallLower firstIndex
  have hsecondRejected :
      cut.lowerLayer.ECSRejected lowerTerminal second :=
    hallLower secondIndex
  have hfirstCoordinate :
      cut.lowerLayer.coordinate first 0 = cut.cut := by
    change layer.coordinate first 0 = cut.cut
    simp [first]
  have hsecondCoordinate :
      cut.lowerLayer.coordinate second 0 = cut.cut := by
    change layer.coordinate second 0 = cut.cut
    simp [second]
  have hlowerDimension : cut.lowerLayer.dimension = 3 :=
    (LayerCut.lowerLayer_dimension cut).trans hdimension
  have hfirstMaximum :
      cut.lowerLayer.coordinate first 0 =
        cut.lowerLayer.coordinateMaximum 0 := by
    have hbound := coordinate_le_coordinateMaximum_of_isVertex
      cut.lowerLayer 0 first hlowerDimension (by omega) hfirst
    have hmaximumLe :
        cut.lowerLayer.coordinateMaximum 0 ≤ cut.lowerLayer.capacity 0 :=
      Nat.min_le_left _ _
    have hcapacity : cut.lowerLayer.capacity 0 = cut.cut := by
      rw [← hcoordinate]
      exact LayerCut.lowerLayer_capacity_self cut
    omega
  have hsecondMaximum :
      cut.lowerLayer.coordinate second 0 =
        cut.lowerLayer.coordinateMaximum 0 := by
    rw [hsecondCoordinate, ← hfirstCoordinate]
    exact hfirstMaximum
  obtain ⟨c, delta, b, d, residualRank, hlayer, hcutValue, hc, hdelta,
      hb, hd, hresidualLower, hresidualUpper⟩ :=
    directDisplayedParentParameters layer cut lowerTerminal upperTerminal
      hpositive hdimension hcoordinate hcut
  have hterminalBounds :=
    directLowerTerminal_splitPosition_of_display layer cut c delta b d
      residualRank lowerTerminal upperTerminal hlayer hcoordinate hcutValue
      hc hdelta ⟨hresidualLower, hresidualUpper⟩ hcut hextremal
  have hterminalPosition :
      cut.lowerLayer.coordinate lowerTerminal 0 + 1 =
          cut.lowerLayer.coordinate first 0 ∨
        cut.lowerLayer.coordinate lowerTerminal 0 =
          cut.lowerLayer.coordinate first 0 := by
    change layer.coordinate lowerTerminal 0 + 1 =
          layer.coordinate first 0 ∨
        layer.coordinate lowerTerminal 0 = layer.coordinate first 0
    rw [show layer.coordinate first 0 = cut.cut by simp [first]]
    rw [hcutValue]
    omega
  have hresidualDepth :
      cut.lowerLayer.capacity 0 + 2 ≤ cut.lowerLayer.rank := by
    rw [← hcoordinate, LayerCut.lowerLayer_capacity_self]
    simp [LayerCut.lowerLayer, hlayer, directValueFiveRepresentative,
      hcutValue]
    omega
  have hhalfRowLength :
      cut.lowerLayer.rowLength .view012
          (cut.lowerLayer.coordinate first 0) = 2 := by
    rw [hfirstCoordinate]
    have hcutRank : cut.cut < layer.rank :=
      cut.cut_lt_rank_of_separates lowerTerminal upperTerminal hcut.1
    have hlowerBoundsHalf :
        cut.lowerLayer.rowLower .view012 ≤ cut.cut ∧
          cut.cut ≤ cut.lowerLayer.rowUpper .view012 := by
      constructor
      · simpa [LayerCut.lowerLayer, rowLower, capacity, hcoordinate, hlayer,
          directValueFiveRepresentative, hcutValue, replaceAt,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate] using hrowBounds.1
      · simp [LayerCut.lowerLayer, rowUpper, capacity, hcoordinate, hlayer,
          directValueFiveRepresentative, hcutValue, replaceAt, Nat.min_def,
          OrderedPlanarView.rowCoordinate]
    have hparentBounds :
        layer.rowLower .view012 ≤ cut.cut ∧
          cut.cut ≤ layer.rowUpper .view012 :=
      ⟨hrowBounds.1, by omega⟩
    have hcolumnLower :
        cut.lowerLayer.columnLower .view012 cut.cut =
          layer.columnLower .view012 cut.cut := by
      simp [LayerCut.lowerLayer, columnLower, capacity, hcoordinate, hlayer,
        directValueFiveRepresentative, hcutValue, replaceAt,
        OrderedPlanarView.residualCoordinate]
    have hcolumnUpper :
        cut.lowerLayer.columnUpper .view012 cut.cut =
          layer.columnUpper .view012 cut.cut := by
      simp [LayerCut.lowerLayer, columnUpper, capacity, hcoordinate, hlayer,
        directValueFiveRepresentative, hcutValue, replaceAt,
        OrderedPlanarView.columnCoordinate]
    rw [rowLength, if_pos hlowerBoundsHalf, hcolumnLower, hcolumnUpper]
    simpa [rowLength, hparentBounds] using hlowerLength
  have hnormalizedLength :
      cut.lowerLayer.normalizePlanar.rowLength .view012
        (cut.lowerLayer.normalizePlanar.coordinate
          (cut.lowerLayer.normalizePlanarWord first) 0) = 2 := by
    rw [direct_rowLength_normalizePlanarWord_view012 cut.lowerLayer first
      hlowerHalf.1 hlowerHalf.2.1 hlowerDimension hfirst]
    exact hhalfRowLength
  by_cases hsmall :
      cut.lowerLayer.SmallFactorStar lowerTerminal first ∨
        cut.lowerLayer.SmallFactorStar lowerTerminal second
  · exact directNoCompleteExtremeTwoRejections_of_smallFactor
      cut.lowerLayer lowerTerminal first second hlowerHalf.1 hlowerHalf.2.1
      hlowerDimension hlowerTerminalHalf hfirst hsecond hterminalPosition
      hfirstMaximum hsecondMaximum hfirstNeSecond hnormalizedLength
      hfirstRejected hsecondRejected hsmall
  · have hfirstCorridor :
        cut.lowerLayer.Corridor lowerTerminal first := by
      rcases hfirstRejected with hequal | hcorridor | hsmallFirst
      · rcases hsecondRejected with hequalSecond | hcorridorSecond | hsmallSecond
        · exact False.elim (hfirstNeSecond (hequal.symm.trans hequalSecond))
        · have hstep :=
            (directCorridorSourceAlternatives cut.lowerLayer lowerTerminal
              second hlowerHalf.1 hlowerHalf.2.1 hlowerDimension
              hsecondMaximum hcorridorSecond).1
          have hsame :
              cut.lowerLayer.coordinate lowerTerminal 0 =
                cut.lowerLayer.coordinate second 0 := by
            rw [hequal, hfirstCoordinate, hsecondCoordinate]
          omega
        · exact False.elim (hsmall (Or.inr hsmallSecond))
      · exact hcorridor
      · exact False.elim (hsmall (Or.inl hsmallFirst))
    have hsecondCorridor :
        cut.lowerLayer.Corridor lowerTerminal second := by
      rcases hsecondRejected with hequal | hcorridor | hsmallSecond
      · have hstep :=
          (directCorridorSourceAlternatives cut.lowerLayer lowerTerminal
            first hlowerHalf.1 hlowerHalf.2.1 hlowerDimension
            hfirstMaximum hfirstCorridor).1
        have hsame :
            cut.lowerLayer.coordinate lowerTerminal 0 =
              cut.lowerLayer.coordinate first 0 := by
          rw [hequal, hsecondCoordinate, hfirstCoordinate]
        omega
      · exact hcorridor
      · exact False.elim (hsmall (Or.inr hsmallSecond))
    exact directNoCompleteExtremeTwoCorridors cut.lowerLayer lowerTerminal
      first second hlowerHalf.1 hlowerHalf.2.1 hlowerDimension
      hlowerTerminalHalf hfirst hsecond hfirstMaximum hsecondMaximum
      hresidualDepth hfirstNeSecond hhalfRowLength hfirstCorridor
      hsecondCorridor

/-- The coarse upper-position bound from Section 1.2 of the position-first
route.  The split depth `beta` is measured in the translated upper half and
the column `j` is deliberately signed.  Only the SmallFactor branch uses a
bounded object: its actively normalized half has order at most ten. -/
theorem directUpperTerminal_coarsePosition
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal) :
    let beta :=
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0
    let j : Int :=
      (layer.coordinate upperTerminal 1 : Int) -
        (layer.columnLower .view012 (cut.cut + 1) : Int)
    beta ≤ 9 ∧
      -(beta : Int) ≤ j ∧
      j ≤ (layer.rowLength .view012 (cut.cut + 1) : Int) - 1 := by
  classical
  dsimp only
  have hcut := hextremal.1
  have hrowBounds := directDisplayedRailRowBounds layer cut lowerTerminal
    upperTerminal hdimension hcoordinate hcut.1
  have hupperHalf := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer cut hpositive hproper hdimension hcut.2.2
  have hupperDimension : cut.upperLayer.dimension = 3 :=
    (LayerCut.upperLayer_dimension cut).trans hdimension
  have hupperTerminalHalf : cut.upperLayer.IsVertex
      (cut.translateUpper upperTerminal) :=
    cut.upperLayer_isVertex_translateUpper upperTerminal hcut.1.2
  obtain ⟨upper, hupperRejected⟩ :=
    directUpperSideHit layer cut lowerTerminal upperTerminal hpositive hproper
      hdimension hcoordinate hextremal hfailed
  let upperInterface := layer.canonicalRowVertex (cut.cut + 1) upper
  have hupperInterfaceParent : layer.IsVertex upperInterface :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) upper hdimension
      (by omega) hrowBounds.2
  have hupperInterfaceSide : cut.OnUpperSide upperInterface := by
    refine ⟨hupperInterfaceParent, ?_⟩
    rw [hcoordinate]
    simp [upperInterface]
  have hupperInterfaceHalf : cut.upperLayer.IsVertex
      (cut.translateUpper upperInterface) :=
    cut.upperLayer_isVertex_translateUpper upperInterface hupperInterfaceSide
  have hupperInterfaceLength :
      upperInterface.length = layer.dimension :=
    layer.isVertex_length upperInterface hupperInterfaceParent
  have hupperInterfaceZero :
      cut.upperLayer.coordinate (cut.translateUpper upperInterface) 0 = 0 := by
    change layer.coordinate (cut.translateUpper upperInterface) 0 = 0
    have hself :=
      cut.translateUpper_coordinate_self upperInterface hupperInterfaceLength
    rw [hcoordinate] at hself
    simpa [upperInterface] using hself
  have hupperMinimum : cut.upperLayer.coordinateMinimum 0 = 0 := by
    have hminimum := coordinateMinimum_le_coordinate_of_isVertex
      cut.upperLayer 0 (cut.translateUpper upperInterface)
      hupperDimension (by omega) hupperInterfaceHalf
    omega
  have hbeta :
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0 ≤ 9 := by
    rcases hupperRejected with hequal | hcorridor | hsmall
    · rw [← hequal, hupperInterfaceZero]
      omega
    · have hstep :=
        (directCorridorSourceAlternatives_minimum cut.upperLayer
          (cut.translateUpper upperTerminal)
          (cut.translateUpper upperInterface)
          hupperHalf.1 hupperHalf.2.1 hupperDimension
          (hupperInterfaceZero.trans hupperMinimum.symm)
          (corridor_symm cut.upperLayer _ _ hcorridor)).1
      rw [hupperInterfaceZero] at hstep
      omega
    · have hsmallReversed :
          cut.upperLayer.SmallFactorStar
            (cut.translateUpper upperTerminal)
            (cut.translateUpper upperInterface) :=
        smallFactorStar_symm cut.upperLayer _ _ hsmall
      have hsmallNormalized :
          cut.upperLayer.normalizePlanar.SmallFactorStar
            (cut.upperLayer.normalizePlanarWord
              (cut.translateUpper upperTerminal))
            (cut.upperLayer.normalizePlanarWord
              (cut.translateUpper upperInterface)) :=
        (smallFactorStar_normalizePlanarWord_iff cut.upperLayer
          (cut.translateUpper upperTerminal)
          (cut.translateUpper upperInterface) hupperHalf.1 hupperHalf.2.1
          hupperDimension hupperTerminalHalf hupperInterfaceHalf).2
          hsmallReversed
      have horder :
          cut.upperLayer.normalizePlanar.vertices.length ≤ 10 :=
        vertices_length_le_ten_of_smallFactorStar
          cut.upperLayer.normalizePlanar _ _ hsmallNormalized
      have hactive := normalizePlanar_isActivelyTrimmed cut.upperLayer
        hupperHalf.1 hupperHalf.2.1 hupperDimension
      have hcapacityOrder :
          cut.upperLayer.normalizePlanar.capacity 0 <
            cut.upperLayer.normalizePlanar.vertices.length :=
        capacity_lt_vertices_length_of_active_row
          cut.upperLayer.normalizePlanar .view012 hactive.1 hactive.2.1
          hactive.2.2.1
      have hnormalizedTerminal :=
        isVertex_normalizePlanarWord cut.upperLayer
          (cut.translateUpper upperTerminal) hupperDimension
          hupperTerminalHalf
      have hcoordinateCapacity :=
        coordinate_le_capacity_of_isVertex_of_dimension_three
          cut.upperLayer.normalizePlanar
          (cut.upperLayer.normalizePlanarWord
            (cut.translateUpper upperTerminal))
          0 hactive.1 (by omega) hnormalizedTerminal
      have hcoordinateNormalized :=
        coordinate_normalizePlanarWord cut.upperLayer
          (cut.translateUpper upperTerminal) 0 hupperDimension (by omega)
          hupperTerminalHalf
      rw [hupperMinimum] at hcoordinateNormalized
      omega
  have hupperTerminalLength :
      upperTerminal.length = layer.dimension :=
    layer.isVertex_length upperTerminal hcut.1.2.1
  have htranslate :=
    cut.translateUpper_coordinate_self upperTerminal hupperTerminalLength
  rw [hcoordinate] at htranslate
  have htranslateBeta :
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0 =
        layer.coordinate upperTerminal 0 - cut.cut - 1 := by
    change layer.coordinate (cut.translateUpper upperTerminal) 0 =
      layer.coordinate upperTerminal 0 - cut.cut - 1
    exact htranslate
  have hupperSide : cut.cut < layer.coordinate upperTerminal 0 := by
    rw [← hcoordinate]
    exact hcut.1.2.2
  have hterminalBounds :=
    isVertex_planar_bounds layer .view012 upperTerminal hdimension
      hcut.1.2.1
  have hleftNat :
      layer.columnLower .view012 (cut.cut + 1) ≤
        layer.coordinate upperTerminal 1 +
          cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0 := by
    have hcolumnLower := hterminalBounds.2.2.1
    simp only [OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate] at hcolumnLower
    simp only [columnLower, OrderedPlanarView.residualCoordinate] at hcolumnLower
    simp only [columnLower, OrderedPlanarView.residualCoordinate]
    omega
  have hrightNat :
      layer.coordinate upperTerminal 1 ≤
        layer.columnUpper .view012 (cut.cut + 1) := by
    have hcolumnUpper := hterminalBounds.2.2.2
    simp only [OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate] at hcolumnUpper
    simp only [columnUpper, OrderedPlanarView.columnCoordinate] at hcolumnUpper
    simp only [columnUpper, OrderedPlanarView.columnCoordinate]
    omega
  have hrowLength :
      layer.rowLength .view012 (cut.cut + 1) =
        layer.columnUpper .view012 (cut.cut + 1) -
          layer.columnLower .view012 (cut.cut + 1) + 1 := by
    rw [rowLength, if_pos ⟨by omega, hrowBounds.2⟩]
  constructor
  · exact hbeta
  constructor <;> omega

/-! ## Lemma P: direct orientations -/

/-- The short unshifted orientation is exactly cell `00a`: the lower
terminal is the right interface endpoint and the upper terminal is the left
interface endpoint. -/
theorem directPositionCase_zeroZeroA
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal)
    (hlowerStep :
      layer.columnLower .view012 cut.cut =
        layer.columnLower .view012 (cut.cut + 1))
    (hupperStep :
      layer.columnUpper .view012 cut.cut =
        layer.columnUpper .view012 (cut.cut + 1))
    (hlength : layer.rowLength .view012 cut.cut = 2) :
    ∃ lowerIndex : Fin (layer.rowLength .view012 cut.cut),
      ∃ upperIndex : Fin (layer.rowLength .view012 (cut.cut + 1)),
        lowerIndex.val = 1 ∧ upperIndex.val = 0 ∧
        lowerTerminal = layer.canonicalRowVertex cut.cut lowerIndex ∧
        upperTerminal =
          layer.canonicalRowVertex (cut.cut + 1) upperIndex := by
  classical
  have hcut := hextremal.1
  have hrowBounds := directDisplayedRailRowBounds layer cut lowerTerminal
    upperTerminal hdimension hcoordinate hcut.1
  have hregime := directRailRegime_zero_zero layer cut.cut hrowBounds.1
    hrowBounds.2 hlowerStep hupperStep
  have hupperLength :
      layer.rowLength .view012 (cut.cut + 1) = 2 := by omega
  let lower0 : Fin (layer.rowLength .view012 cut.cut) := ⟨0, by omega⟩
  let lower1 : Fin (layer.rowLength .view012 cut.cut) := ⟨1, by omega⟩
  let upper0 : Fin (layer.rowLength .view012 (cut.cut + 1)) :=
    ⟨0, by omega⟩
  let upper1 : Fin (layer.rowLength .view012 (cut.cut + 1)) :=
    ⟨1, by omega⟩
  let p0 := layer.canonicalRowVertex cut.cut lower0
  let p1 := layer.canonicalRowVertex cut.cut lower1
  let q0 := layer.canonicalRowVertex (cut.cut + 1) upper0
  let q1 := layer.canonicalRowVertex (cut.cut + 1) upper1
  have hp0Parent : layer.IsVertex p0 :=
    canonicalRowVertex_isVertex layer cut.cut lower0 hdimension
      hrowBounds.1 (by omega)
  have hp1Parent : layer.IsVertex p1 :=
    canonicalRowVertex_isVertex layer cut.cut lower1 hdimension
      hrowBounds.1 (by omega)
  have hq0Parent : layer.IsVertex q0 :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) upper0 hdimension
      (by omega) hrowBounds.2
  have hq1Parent : layer.IsVertex q1 :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) upper1 hdimension
      (by omega) hrowBounds.2
  have hp0Half : cut.lowerLayer.IsVertex p0 :=
    cut.lowerLayer_isVertex_of_onLowerSide p0
      ⟨hp0Parent, by rw [hcoordinate]; simp [p0]⟩
  have hp1Half : cut.lowerLayer.IsVertex p1 :=
    cut.lowerLayer_isVertex_of_onLowerSide p1
      ⟨hp1Parent, by rw [hcoordinate]; simp [p1]⟩
  have hq0Half : cut.upperLayer.IsVertex (cut.translateUpper q0) :=
    cut.upperLayer_isVertex_translateUpper q0
      ⟨hq0Parent, by rw [hcoordinate]; simp [q0]⟩
  have hq1Half : cut.upperLayer.IsVertex (cut.translateUpper q1) :=
    cut.upperLayer_isVertex_translateUpper q1
      ⟨hq1Parent, by rw [hcoordinate]; simp [q1]⟩
  have hlowerHalf := lowerLayer_positive_proper_effective_of_t0_lt_cut
    layer cut hpositive hproper hdimension hcut.2.1
  have hupperHalf := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer cut hpositive hproper hdimension hcut.2.2
  have hlowerDimension : cut.lowerLayer.dimension = 3 :=
    cut.lowerLayer_dimension.trans hdimension
  have hupperDimension : cut.upperLayer.dimension = 3 :=
    cut.upperLayer_dimension.trans hdimension
  have hlowerTerminalHalf : cut.lowerLayer.IsVertex lowerTerminal :=
    cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hcut.1.1
  have hupperTerminalHalf :
      cut.upperLayer.IsVertex (cut.translateUpper upperTerminal) :=
    cut.upperLayer_isVertex_translateUpper upperTerminal hcut.1.2
  have hp0Coordinate : cut.lowerLayer.coordinate p0 0 = cut.cut := by
    change layer.coordinate p0 0 = cut.cut
    simp [p0]
  have hp0Maximum :
      cut.lowerLayer.coordinate p0 0 =
        cut.lowerLayer.coordinateMaximum 0 := by
    have hbound := coordinate_le_coordinateMaximum_of_isVertex
      cut.lowerLayer 0 p0 hlowerDimension (by omega) hp0Half
    have hmaximumLe :
        cut.lowerLayer.coordinateMaximum 0 ≤ cut.lowerLayer.capacity 0 :=
      Nat.min_le_left _ _
    have hcapacity : cut.lowerLayer.capacity 0 = cut.cut := by
      rw [← hcoordinate]
      exact cut.lowerLayer_capacity_self
    omega
  have hp1Maximum :
      cut.lowerLayer.coordinate p1 0 =
        cut.lowerLayer.coordinateMaximum 0 := by
    rw [show cut.lowerLayer.coordinate p1 0 =
      cut.lowerLayer.coordinate p0 0 by
        change layer.coordinate p1 0 = layer.coordinate p0 0
        simp [p0, p1]]
    exact hp0Maximum
  have hp0NeP1 : p0 ≠ p1 := by
    intro hequal
    have := congrArg (fun word => layer.coordinate word 1) hequal
    simp [p0, p1, lower0, lower1] at this
  have hlowerRowLength :
      cut.lowerLayer.rowLength .view012
          (cut.lowerLayer.coordinate p0 0) = 2 := by
    rw [hp0Coordinate]
    have hlowerBoundsHalf :
        cut.lowerLayer.rowLower .view012 ≤ cut.cut ∧
          cut.cut ≤ cut.lowerLayer.rowUpper .view012 := by
      constructor
      · have hbound := isVertex_planar_bounds cut.lowerLayer .view012 p0
          hlowerDimension hp0Half
        simpa [OrderedPlanarView.rowCoordinate, hp0Coordinate] using hbound.1
      · have hbound := isVertex_planar_bounds cut.lowerLayer .view012 p0
          hlowerDimension hp0Half
        simpa [OrderedPlanarView.rowCoordinate, hp0Coordinate] using hbound.2.1
    have hparentBounds :
        layer.rowLower .view012 ≤ cut.cut ∧
          cut.cut ≤ layer.rowUpper .view012 := ⟨hrowBounds.1, by omega⟩
    have hcolumnLower :
        cut.lowerLayer.columnLower .view012 cut.cut =
          layer.columnLower .view012 cut.cut := by
      simp only [columnLower, OrderedPlanarView.residualCoordinate]
      rw [cut.lowerLayer_capacity_of_ne 2 (by omega)]
      rfl
    have hcolumnUpper :
        cut.lowerLayer.columnUpper .view012 cut.cut =
          layer.columnUpper .view012 cut.cut := by
      simp only [columnUpper, OrderedPlanarView.columnCoordinate]
      rw [cut.lowerLayer_capacity_of_ne 1 (by omega)]
      rfl
    rw [rowLength, if_pos hlowerBoundsHalf, hcolumnLower, hcolumnUpper]
    simpa [rowLength, hparentBounds] using hlength
  have hlowerResidual :
      cut.lowerLayer.capacity 0 + 2 ≤ cut.lowerLayer.rank := by
    have hrankGap : cut.cut + 2 ≤ layer.rank := by omega
    rw [← hcoordinate, cut.lowerLayer_capacity_self]
    exact hrankGap
  have hnotBothLower :
      ¬ (cut.lowerLayer.ECSRejected lowerTerminal p0 ∧
        cut.lowerLayer.ECSRejected lowerTerminal p1) := by
    rintro ⟨hp0Rejected, hp1Rejected⟩
    exact directNoCompleteMaximumLengthTwoRejections cut.lowerLayer
      lowerTerminal p0 p1 hlowerHalf.1 hlowerHalf.2.1 hlowerDimension
      hlowerTerminalHalf hp0Half hp1Half hp0Maximum hp1Maximum
      hlowerResidual hp0NeP1 hlowerRowLength hp0Rejected hp1Rejected
  have hedge00 : cut.CrossingEdge p0 q0 :=
    crossingEdge_canonicalRowVertex_of_railAdj layer cut ⟨0, by omega⟩
      hrowBounds.1 hrowBounds.2 hdimension hcoordinate hlowerStep
      lower0 upper0 (Or.inl rfl)
  have hedge10 : cut.CrossingEdge p1 q0 :=
    crossingEdge_canonicalRowVertex_of_railAdj layer cut ⟨0, by omega⟩
      hrowBounds.1 hrowBounds.2 hdimension hcoordinate hlowerStep
      lower1 upper0 (Or.inr (by simp [lower1, upper0]))
  have hq0Rejected : cut.upperLayer.ECSRejected
      (cut.translateUpper q0) (cut.translateUpper upperTerminal) := by
    by_cases hp0Rejected :
        cut.lowerLayer.ECSRejected lowerTerminal p0
    · have hp1Clear :
          ¬ cut.lowerLayer.ECSRejected lowerTerminal p1 := by
        intro hp1Rejected
        exact hnotBothLower ⟨hp0Rejected, hp1Rejected⟩
      exact (hfailed p1 q0 hedge10).resolve_left hp1Clear
    · exact (hfailed p0 q0 hedge00).resolve_left hp0Rejected
  have hq0Zero :
      cut.upperLayer.coordinate (cut.translateUpper q0) 0 = 0 := by
    change layer.coordinate (cut.translateUpper q0) 0 = 0
    have hlengthQ0 := layer.isVertex_length q0 hq0Parent
    have hself := cut.translateUpper_coordinate_self q0 hlengthQ0
    rw [hcoordinate] at hself
    simpa [q0] using hself
  have hq0Minimum :
      cut.upperLayer.coordinate (cut.translateUpper q0) 0 =
        cut.upperLayer.coordinateMinimum 0 := by
    have hminimum := coordinateMinimum_le_coordinate_of_isVertex
      cut.upperLayer 0 (cut.translateUpper q0) hupperDimension (by omega)
      hq0Half
    omega
  have hupperRowLength :
      cut.upperLayer.rowLength .view012
          (cut.upperLayer.coordinate (cut.translateUpper q0) 0) = 2 := by
    rw [hq0Zero]
    have hbounds := isVertex_planar_bounds cut.upperLayer .view012
      (cut.translateUpper q0) hupperDimension hq0Half
    have hhalfBounds :
        cut.upperLayer.rowLower .view012 ≤ 0 ∧
          0 ≤ cut.upperLayer.rowUpper .view012 := by
      simpa only [OrderedPlanarView.rowCoordinate, hq0Zero] using
        And.intro hbounds.1 hbounds.2.1
    have hparentBounds :
        layer.rowLower .view012 ≤ cut.cut + 1 ∧
          cut.cut + 1 ≤ layer.rowUpper .view012 :=
      ⟨by omega, hrowBounds.2⟩
    have hcolumnLower :
        cut.upperLayer.columnLower .view012 0 =
          layer.columnLower .view012 (cut.cut + 1) := by
      simp only [columnLower, OrderedPlanarView.residualCoordinate]
      rw [cut.upperLayer_capacity_of_ne 2 (by omega)]
      simp [LayerCut.upperLayer]
      omega
    have hcolumnUpper :
        cut.upperLayer.columnUpper .view012 0 =
          layer.columnUpper .view012 (cut.cut + 1) := by
      simp only [columnUpper, OrderedPlanarView.columnCoordinate]
      rw [cut.upperLayer_capacity_of_ne 1 (by omega)]
      simp [LayerCut.upperLayer]
      omega
    rw [rowLength, if_pos hhalfBounds, hcolumnLower, hcolumnUpper]
    simpa [rowLength, hparentBounds] using hupperLength
  have hq0One :
      cut.upperLayer.coordinate (cut.translateUpper q0) 1 = 0 := by
    change layer.coordinate (cut.translateUpper q0) 1 = 0
    rw [cut.translateUpper_coordinate_of_ne q0 1 (by omega)]
    simp [q0, upper0, canonicalRowVertex, columnLower, capacity,
      OrderedPlanarView.residualCoordinate] at hregime ⊢
    omega
  have hupperAtQ0 :
      cut.translateUpper upperTerminal = cut.translateUpper q0 := by
    rcases hq0Rejected with hequal | hcorridor | hsmall
    · exact hequal.symm
    · have hsources :=
        (directCorridorSourceAlternatives_minimum cut.upperLayer
          (cut.translateUpper upperTerminal) (cut.translateUpper q0)
          hupperHalf.1 hupperHalf.2.1 hupperDimension hq0Minimum
          (corridor_symm cut.upperLayer _ _ hcorridor)).2
      rcases hsources with hsource | hsource
      · rcases hsource with
          ⟨_, _, view, hview, hrowLower, _, _, _⟩
        rcases hview with rfl | rfl
        all_goals
          simp only [OrderedPlanarView.rowCoordinate] at hrowLower
          rw [hq0One] at hrowLower
          omega
      · rcases hsource with ⟨_, hone, _⟩
        rw [hq0One] at hone
        omega
    · exact False.elim (directNoExtremeLengthTwoSmallFactor cut.upperLayer
        (cut.translateUpper upperTerminal) (cut.translateUpper q0)
        hupperHalf.1 hupperHalf.2.1 hupperDimension hupperTerminalHalf hq0Half
        (Or.inl hq0Minimum) hupperRowLength
        (smallFactorStar_symm cut.upperLayer _ _ hsmall))
  have hupperEqQ0 : upperTerminal = q0 := by
    have hlengthUpper := layer.isVertex_length upperTerminal hcut.1.2.1
    have hlengthQ0 := layer.isVertex_length q0 hq0Parent
    have hupperSide := hcut.1.2.2
    have hq0Side : cut.cut < layer.coordinate q0 cut.coordinate := by
      rw [hcoordinate]
      simp [q0]
    have := congrArg cut.liftUpper hupperAtQ0
    simpa [cut.liftUpper_translateUpper upperTerminal hlengthUpper hupperSide,
      cut.liftUpper_translateUpper q0 hlengthQ0 hq0Side] using this
  have hq1Zero :
      cut.upperLayer.coordinate (cut.translateUpper q1) 0 = 0 := by
    change layer.coordinate (cut.translateUpper q1) 0 = 0
    have hlengthQ1 := layer.isVertex_length q1 hq1Parent
    have hself := cut.translateUpper_coordinate_self q1 hlengthQ1
    rw [hcoordinate] at hself
    simpa [q1] using hself
  have hq1Minimum :
      cut.upperLayer.coordinate (cut.translateUpper q1) 0 =
        cut.upperLayer.coordinateMinimum 0 := by omega
  have hq1RowLength :
      cut.upperLayer.rowLength .view012
          (cut.upperLayer.coordinate (cut.translateUpper q1) 0) = 2 := by
    rw [hq1Zero, ← hq0Zero]
    exact hupperRowLength
  have hq1Clear : ¬ cut.upperLayer.ECSRejected
      (cut.translateUpper q1) (cut.translateUpper upperTerminal) := by
    subst upperTerminal
    rintro (hequal | hcorridor | hsmall)
    · have := congrArg (fun word => cut.upperLayer.coordinate word 1) hequal
      change layer.coordinate (cut.translateUpper q1) 1 =
        layer.coordinate (cut.translateUpper q0) 1 at this
      rw [cut.translateUpper_coordinate_of_ne q1 1 (by omega),
        cut.translateUpper_coordinate_of_ne q0 1 (by omega)] at this
      simp [q0, q1, upper0, upper1] at this
    · have hstep :=
        (directCorridorSourceAlternatives_minimum cut.upperLayer
          (cut.translateUpper q0) (cut.translateUpper q1)
          hupperHalf.1 hupperHalf.2.1 hupperDimension
          hq1Minimum
          (corridor_symm cut.upperLayer _ _ hcorridor)).1
      rw [hq0Zero, hq1Zero] at hstep
      omega
    · exact directNoExtremeLengthTwoSmallFactor cut.upperLayer
        (cut.translateUpper q0) (cut.translateUpper q1)
        hupperHalf.1 hupperHalf.2.1 hupperDimension hq0Half hq1Half
        (Or.inl hq1Minimum) hq1RowLength
        (smallFactorStar_symm cut.upperLayer _ _ hsmall)
  have hedge11 : cut.CrossingEdge p1 q1 :=
    crossingEdge_canonicalRowVertex_of_railAdj layer cut ⟨0, by omega⟩
      hrowBounds.1 hrowBounds.2 hdimension hcoordinate hlowerStep
      lower1 upper1 (Or.inl (by simp [lower1, upper1]))
  have hp1Rejected : cut.lowerLayer.ECSRejected lowerTerminal p1 :=
    (hfailed p1 q1 hedge11).resolve_right hq1Clear
  have hlowerEqP1 : lowerTerminal = p1 := by
    have hp1One : cut.lowerLayer.coordinate p1 1 = 1 := by
      change layer.coordinate p1 1 = 1
      simp [p1, lower1, canonicalRowVertex, columnLower, capacity,
        OrderedPlanarView.residualCoordinate] at hregime ⊢
      omega
    have hlowerCapacityOne : cut.lowerLayer.capacity 1 = 1 := by
      rw [cut.lowerLayer_capacity_of_ne 1 (by omega)]
      omega
    rcases hp1Rejected with hequal | hcorridor | hsmall
    · exact hequal
    · have hsources :=
        (directCorridorSourceAlternatives cut.lowerLayer lowerTerminal p1
          hlowerHalf.1 hlowerHalf.2.1 hlowerDimension hp1Maximum hcorridor).2
      rcases hsources with hsource | hsource
      · rcases hsource with
          ⟨_, _, view, hview, _, hrowUpper, _, _⟩
        have hrowUpperLe :
            cut.lowerLayer.rowUpper view ≤
              cut.lowerLayer.capacity view.rowCoordinate :=
          Nat.min_le_left _ _
        rcases hview with rfl | rfl
        all_goals
          simp only [OrderedPlanarView.rowCoordinate] at hrowUpper hrowUpperLe
          rw [hp1One] at hrowUpper
          rw [hlowerCapacityOne] at hrowUpperLe
          omega
      · rcases hsource with ⟨_, hone, _⟩
        have hterminalBound := coordinate_le_capacity_of_isVertex_of_dimension_three
          cut.lowerLayer lowerTerminal 1 hlowerDimension (by omega)
            hlowerTerminalHalf
        rw [hp1One] at hone
        rw [hlowerCapacityOne] at hterminalBound
        omega
    · exact False.elim (directNoExtremeLengthTwoSmallFactor cut.lowerLayer
        lowerTerminal p1 hlowerHalf.1 hlowerHalf.2.1 hlowerDimension
        hlowerTerminalHalf hp1Half (Or.inr hp1Maximum)
        (by rw [hp1Maximum, ← hp0Maximum]; exact hlowerRowLength) hsmall)
  refine ⟨lower1, upper0, by simp [lower1], by simp [upper0], ?_, ?_⟩
  · simpa [p1] using hlowerEqP1
  · simpa [q0] using hupperEqQ0

/-- In the length-three `00b` position, the translated upper split coordinate
cannot have the nominal value one.  This is the whole-word reflection
sub-step: edge coverage would have to reject the left interface edge, while
the Corridor source equations and the two length-three SmallFactor
exclusions clear both of its endpoints. -/
theorem directPositionCase_zeroZeroB_positiveDeltaSlack
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal)
    (hlowerStep :
      layer.columnLower .view012 cut.cut =
        layer.columnLower .view012 (cut.cut + 1))
    (hupperStep :
      layer.columnUpper .view012 cut.cut =
        layer.columnUpper .view012 (cut.cut + 1))
    (hlength : layer.rowLength .view012 cut.cut = 3)
    (hlowerZero :
      layer.coordinate lowerTerminal 0 = cut.cut)
    (hlowerOne :
      layer.coordinate lowerTerminal 1 =
        layer.columnLower .view012 cut.cut + 2)
    (hupperZero :
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0 = 1)
    (hupperOne :
      layer.coordinate upperTerminal 1 =
        layer.columnLower .view012 (cut.cut + 1) + 1) :
    2 ≤ cut.upperLayer.capacity 0 := by
  classical
  by_contra hcapacityNotTwo
  have hcut := hextremal.1
  have hrowBounds := directDisplayedRailRowBounds layer cut lowerTerminal
    upperTerminal hdimension hcoordinate hcut.1
  have hregime := directRailRegime_zero_zero layer cut.cut hrowBounds.1
    hrowBounds.2 hlowerStep hupperStep
  have hupperLength :
      layer.rowLength .view012 (cut.cut + 1) = 3 := by omega
  let lower0 : Fin (layer.rowLength .view012 cut.cut) := ⟨0, by omega⟩
  let upper0 : Fin (layer.rowLength .view012 (cut.cut + 1)) :=
    ⟨0, by omega⟩
  let p0 := layer.canonicalRowVertex cut.cut lower0
  let q0 := layer.canonicalRowVertex (cut.cut + 1) upper0
  have hp0Parent : layer.IsVertex p0 :=
    canonicalRowVertex_isVertex layer cut.cut lower0 hdimension
      hrowBounds.1 (by omega)
  have hq0Parent : layer.IsVertex q0 :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) upper0 hdimension
      (by omega) hrowBounds.2
  have hp0Half : cut.lowerLayer.IsVertex p0 :=
    cut.lowerLayer_isVertex_of_onLowerSide p0
      ⟨hp0Parent, by rw [hcoordinate]; simp [p0]⟩
  have hq0Half : cut.upperLayer.IsVertex (cut.translateUpper q0) :=
    cut.upperLayer_isVertex_translateUpper q0
      ⟨hq0Parent, by rw [hcoordinate]; simp [q0]⟩
  have hlowerHalf := lowerLayer_positive_proper_effective_of_t0_lt_cut
    layer cut hpositive hproper hdimension hcut.2.1
  have hupperHalf := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer cut hpositive hproper hdimension hcut.2.2
  have hlowerDimension : cut.lowerLayer.dimension = 3 :=
    cut.lowerLayer_dimension.trans hdimension
  have hupperDimension : cut.upperLayer.dimension = 3 :=
    cut.upperLayer_dimension.trans hdimension
  have hlowerTerminalHalf : cut.lowerLayer.IsVertex lowerTerminal :=
    cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hcut.1.1
  have hupperTerminalHalf :
      cut.upperLayer.IsVertex (cut.translateUpper upperTerminal) :=
    cut.upperLayer_isVertex_translateUpper upperTerminal hcut.1.2
  have hupperCapacityPositive :
      0 < cut.upperLayer.capacity 0 :=
    hupperHalf.1 ⟨0, by simpa [hupperDimension]⟩
  have hupperCapacityOne : cut.upperLayer.capacity 0 = 1 := by omega
  have hp0Coordinate : cut.lowerLayer.coordinate p0 0 = cut.cut := by
    change layer.coordinate p0 0 = cut.cut
    simp [p0]
  have hp0Maximum :
      cut.lowerLayer.coordinate p0 0 =
        cut.lowerLayer.coordinateMaximum 0 := by
    have hbound := coordinate_le_coordinateMaximum_of_isVertex
      cut.lowerLayer 0 p0 hlowerDimension (by omega) hp0Half
    have hmaximumLe :
        cut.lowerLayer.coordinateMaximum 0 ≤ cut.lowerLayer.capacity 0 :=
      Nat.min_le_left _ _
    have hcapacity : cut.lowerLayer.capacity 0 = cut.cut := by
      rw [← hcoordinate]
      exact cut.lowerLayer_capacity_self
    omega
  have hq0Zero :
      cut.upperLayer.coordinate (cut.translateUpper q0) 0 = 0 := by
    change layer.coordinate (cut.translateUpper q0) 0 = 0
    have hlengthQ0 := layer.isVertex_length q0 hq0Parent
    have hself := cut.translateUpper_coordinate_self q0 hlengthQ0
    rw [hcoordinate] at hself
    simpa [q0] using hself
  have hq0Minimum :
      cut.upperLayer.coordinate (cut.translateUpper q0) 0 =
        cut.upperLayer.coordinateMinimum 0 := by
    have hminimum := coordinateMinimum_le_coordinate_of_isVertex
      cut.upperLayer 0 (cut.translateUpper q0) hupperDimension (by omega)
      hq0Half
    omega
  have hp0One :
      cut.lowerLayer.coordinate p0 1 =
        layer.columnLower .view012 cut.cut := by
    change layer.coordinate p0 1 =
      layer.columnLower .view012 cut.cut
    simp [p0, lower0]
  have hq0One :
      cut.upperLayer.coordinate (cut.translateUpper q0) 1 =
        layer.columnLower .view012 (cut.cut + 1) := by
    change layer.coordinate (cut.translateUpper q0) 1 =
      layer.columnLower .view012 (cut.cut + 1)
    rw [cut.translateUpper_coordinate_of_ne q0 1 (by omega)]
    simp [q0, upper0]
  have hupperTerminalOne :
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 1 =
        layer.columnLower .view012 (cut.cut + 1) + 1 := by
    change layer.coordinate (cut.translateUpper upperTerminal) 1 =
      layer.columnLower .view012 (cut.cut + 1) + 1
    rw [cut.translateUpper_coordinate_of_ne upperTerminal 1 (by omega)]
    exact hupperOne
  have hlowerRowLength :
      cut.lowerLayer.rowLength .view012
          (cut.lowerLayer.coordinate p0 0) = 3 := by
    rw [hp0Coordinate]
    have hlowerBoundsHalf :
        cut.lowerLayer.rowLower .view012 ≤ cut.cut ∧
          cut.cut ≤ cut.lowerLayer.rowUpper .view012 := by
      have hbound := isVertex_planar_bounds cut.lowerLayer .view012 p0
        hlowerDimension hp0Half
      simpa [OrderedPlanarView.rowCoordinate, hp0Coordinate] using
        And.intro hbound.1 hbound.2.1
    have hparentBounds :
        layer.rowLower .view012 ≤ cut.cut ∧
          cut.cut ≤ layer.rowUpper .view012 := ⟨hrowBounds.1, by omega⟩
    have hcolumnLower :
        cut.lowerLayer.columnLower .view012 cut.cut =
          layer.columnLower .view012 cut.cut := by
      simp only [columnLower, OrderedPlanarView.residualCoordinate]
      rw [cut.lowerLayer_capacity_of_ne 2 (by omega)]
      rfl
    have hcolumnUpper :
        cut.lowerLayer.columnUpper .view012 cut.cut =
          layer.columnUpper .view012 cut.cut := by
      simp only [columnUpper, OrderedPlanarView.columnCoordinate]
      rw [cut.lowerLayer_capacity_of_ne 1 (by omega)]
      rfl
    rw [rowLength, if_pos hlowerBoundsHalf, hcolumnLower, hcolumnUpper]
    simpa [rowLength, hparentBounds] using hlength
  have hupperRowLength :
      cut.upperLayer.rowLength .view012
          (cut.upperLayer.coordinate (cut.translateUpper q0) 0) = 3 := by
    rw [hq0Zero]
    have hbounds := isVertex_planar_bounds cut.upperLayer .view012
      (cut.translateUpper q0) hupperDimension hq0Half
    have hhalfBounds :
        cut.upperLayer.rowLower .view012 ≤ 0 ∧
          0 ≤ cut.upperLayer.rowUpper .view012 := by
      simpa only [OrderedPlanarView.rowCoordinate, hq0Zero] using
        And.intro hbounds.1 hbounds.2.1
    have hparentBounds :
        layer.rowLower .view012 ≤ cut.cut + 1 ∧
          cut.cut + 1 ≤ layer.rowUpper .view012 :=
      ⟨by omega, hrowBounds.2⟩
    have hcolumnLower :
        cut.upperLayer.columnLower .view012 0 =
          layer.columnLower .view012 (cut.cut + 1) := by
      simp only [columnLower, OrderedPlanarView.residualCoordinate]
      rw [cut.upperLayer_capacity_of_ne 2 (by omega)]
      simp [LayerCut.upperLayer]
      omega
    have hcolumnUpper :
        cut.upperLayer.columnUpper .view012 0 =
          layer.columnUpper .view012 (cut.cut + 1) := by
      simp only [columnUpper, OrderedPlanarView.columnCoordinate]
      rw [cut.upperLayer_capacity_of_ne 1 (by omega)]
      simp [LayerCut.upperLayer]
      omega
    rw [rowLength, if_pos hhalfBounds, hcolumnLower, hcolumnUpper]
    simpa [rowLength, hparentBounds] using hupperLength
  have hlowerClear :
      ¬ cut.lowerLayer.ECSRejected lowerTerminal p0 := by
    rintro (hequal | hcorridor | hsmall)
    · have hone := congrArg (fun word =>
          cut.lowerLayer.coordinate word 1) hequal
      rw [hp0One] at hone
      change layer.coordinate lowerTerminal 1 =
        layer.columnLower .view012 cut.cut at hone
      omega
    · have hstep :=
        (directCorridorSourceAlternatives cut.lowerLayer lowerTerminal p0
          hlowerHalf.1 hlowerHalf.2.1 hlowerDimension hp0Maximum hcorridor).1
      change layer.coordinate lowerTerminal 0 + 1 =
        layer.coordinate p0 0 at hstep
      simp [p0] at hstep
      omega
    · exact directNoSameExtremeLengthThreeSmallFactor cut.lowerLayer
        lowerTerminal p0 hlowerHalf.1 hlowerHalf.2.1 hlowerDimension
        hlowerTerminalHalf hp0Half (by
          change layer.coordinate lowerTerminal 0 = layer.coordinate p0 0
          simp [p0, hlowerZero])
        (Or.inr hp0Maximum) hlowerRowLength hsmall
  have hupperClear :
      ¬ cut.upperLayer.ECSRejected
        (cut.translateUpper q0) (cut.translateUpper upperTerminal) := by
    rintro (hequal | hcorridor | hsmall)
    · have hone := congrArg (fun word =>
          cut.upperLayer.coordinate word 1) hequal
      rw [hq0One, hupperTerminalOne] at hone
      omega
    · have hsources :=
        (directCorridorSourceAlternatives_minimum cut.upperLayer
          (cut.translateUpper upperTerminal) (cut.translateUpper q0)
          hupperHalf.1 hupperHalf.2.1 hupperDimension hq0Minimum
          (corridor_symm cut.upperLayer _ _ hcorridor)).2
      rcases hsources with hsource | hsource
      · have hone := hsource.1
        rw [hupperTerminalOne, hq0One] at hone
        omega
      · have hone := hsource.2.1
        rw [hq0One, hupperTerminalOne] at hone
        omega
    · exact directNoMinimumLengthThreeSmallFactor_capacityOne
        cut.upperLayer (cut.translateUpper q0)
        (cut.translateUpper upperTerminal) hupperHalf.1 hupperHalf.2.1
        hupperDimension hq0Half hupperTerminalHalf hupperCapacityOne
        hq0Minimum (by omega) hupperRowLength hsmall
  have hedge : cut.CrossingEdge p0 q0 :=
    crossingEdge_canonicalRowVertex_of_railAdj layer cut ⟨0, by omega⟩
      hrowBounds.1 hrowBounds.2 hdimension hcoordinate hlowerStep
      lower0 upper0 (Or.inl rfl)
  exact (hfailed p0 q0 hedge).elim hlowerClear hupperClear

/-- The full length-three unshifted/equality branch is exactly `00b`.
The finite step is one reflected five-edge word calculation on the bounded
active-presentation carrier above; all parent atoms are recovered
arithmetically after reflection. -/
theorem directPositionCase_zeroZeroB
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal)
    (hlowerStep :
      layer.columnLower .view012 cut.cut =
        layer.columnLower .view012 (cut.cut + 1))
    (hupperStep :
      layer.columnUpper .view012 cut.cut =
        layer.columnUpper .view012 (cut.cut + 1))
    (hlength : layer.rowLength .view012 cut.cut = 3)
    (hlowerZero : layer.coordinate lowerTerminal 0 = cut.cut) :
    layer.capacity 1 = 2 ∧
      layer.rank - cut.cut = 3 ∧
      3 ≤ layer.capacity 2 ∧
      2 ≤ cut.upperLayer.capacity 0 ∧
      ∃ lowerIndex : Fin (layer.rowLength .view012 cut.cut),
        lowerIndex.val = 2 ∧
          lowerTerminal =
            layer.canonicalRowVertex cut.cut lowerIndex ∧
          cut.upperLayer.coordinate
              (cut.translateUpper upperTerminal) 0 = 1 ∧
          layer.coordinate upperTerminal 1 =
            layer.columnLower .view012 (cut.cut + 1) + 1 := by
  classical
  have hcut := hextremal.1
  have hrowBounds := directDisplayedRailRowBounds layer cut lowerTerminal
    upperTerminal hdimension hcoordinate hcut.1
  have hregime := directRailRegime_zero_zero layer cut.cut hrowBounds.1
    hrowBounds.2 hlowerStep hupperStep
  have hupperLength :
      layer.rowLength .view012 (cut.cut + 1) = 3 := by omega
  let lowerIndex : Fin (layer.rowLength .view012 cut.cut) :=
    ⟨(layer.rowPosition .view012 lowerTerminal).column, by
      have hbound := rowPosition_column_lt_rowLength layer .view012
        lowerTerminal hdimension hcut.1.1.1
      simpa [OrderedPlanarView.rowCoordinate, hlowerZero] using hbound⟩
  have hlowerEq :
      lowerTerminal =
        layer.canonicalRowVertex cut.cut lowerIndex := by
    apply rowPosition_injective_on_vertices layer .view012 lowerTerminal
      (layer.canonicalRowVertex cut.cut lowerIndex) hdimension hcut.1.1.1
      (canonicalRowVertex_isVertex layer cut.cut lowerIndex hdimension
        hrowBounds.1 (by omega))
    have hrow :
        (layer.rowPosition .view012 lowerTerminal).row =
          (layer.rowPosition .view012
            (layer.canonicalRowVertex cut.cut lowerIndex)).row := by
      simp [rowPosition, OrderedPlanarView.rowCoordinate, hlowerZero]
    have hcolumn :
        (layer.rowPosition .view012 lowerTerminal).column =
          (layer.rowPosition .view012
            (layer.canonicalRowVertex cut.cut lowerIndex)).column := by
      simp [rowPosition, canonicalRowVertex, lowerIndex]
    exact congrArg₂ RowPosition.mk hrow hcolumn
  let lower0 : Fin (layer.rowLength .view012 cut.cut) := ⟨0, by omega⟩
  let lower1 : Fin (layer.rowLength .view012 cut.cut) := ⟨1, by omega⟩
  let lower2 : Fin (layer.rowLength .view012 cut.cut) := ⟨2, by omega⟩
  let upper0 : Fin (layer.rowLength .view012 (cut.cut + 1)) :=
    ⟨0, by omega⟩
  let upper1 : Fin (layer.rowLength .view012 (cut.cut + 1)) :=
    ⟨1, by omega⟩
  let upper2 : Fin (layer.rowLength .view012 (cut.cut + 1)) :=
    ⟨2, by omega⟩
  let p0 := layer.canonicalRowVertex cut.cut lower0
  let p1 := layer.canonicalRowVertex cut.cut lower1
  let p2 := layer.canonicalRowVertex cut.cut lower2
  let q0 := layer.canonicalRowVertex (cut.cut + 1) upper0
  let q1 := layer.canonicalRowVertex (cut.cut + 1) upper1
  let q2 := layer.canonicalRowVertex (cut.cut + 1) upper2
  have hp0Parent : layer.IsVertex p0 :=
    canonicalRowVertex_isVertex layer cut.cut lower0 hdimension
      hrowBounds.1 (by omega)
  have hp1Parent : layer.IsVertex p1 :=
    canonicalRowVertex_isVertex layer cut.cut lower1 hdimension
      hrowBounds.1 (by omega)
  have hp2Parent : layer.IsVertex p2 :=
    canonicalRowVertex_isVertex layer cut.cut lower2 hdimension
      hrowBounds.1 (by omega)
  have hq0Parent : layer.IsVertex q0 :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) upper0 hdimension
      (by omega) hrowBounds.2
  have hq1Parent : layer.IsVertex q1 :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) upper1 hdimension
      (by omega) hrowBounds.2
  have hq2Parent : layer.IsVertex q2 :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) upper2 hdimension
      (by omega) hrowBounds.2
  have hp0Half : cut.lowerLayer.IsVertex p0 :=
    cut.lowerLayer_isVertex_of_onLowerSide p0
      ⟨hp0Parent, by rw [hcoordinate]; simp [p0]⟩
  have hp1Half : cut.lowerLayer.IsVertex p1 :=
    cut.lowerLayer_isVertex_of_onLowerSide p1
      ⟨hp1Parent, by rw [hcoordinate]; simp [p1]⟩
  have hp2Half : cut.lowerLayer.IsVertex p2 :=
    cut.lowerLayer_isVertex_of_onLowerSide p2
      ⟨hp2Parent, by rw [hcoordinate]; simp [p2]⟩
  have hq0Half : cut.upperLayer.IsVertex (cut.translateUpper q0) :=
    cut.upperLayer_isVertex_translateUpper q0
      ⟨hq0Parent, by rw [hcoordinate]; simp [q0]⟩
  have hq1Half : cut.upperLayer.IsVertex (cut.translateUpper q1) :=
    cut.upperLayer_isVertex_translateUpper q1
      ⟨hq1Parent, by rw [hcoordinate]; simp [q1]⟩
  have hq2Half : cut.upperLayer.IsVertex (cut.translateUpper q2) :=
    cut.upperLayer_isVertex_translateUpper q2
      ⟨hq2Parent, by rw [hcoordinate]; simp [q2]⟩
  have hlowerHalf := lowerLayer_positive_proper_effective_of_t0_lt_cut
    layer cut hpositive hproper hdimension hcut.2.1
  have hupperHalf := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer cut hpositive hproper hdimension hcut.2.2
  have hlowerDimension : cut.lowerLayer.dimension = 3 :=
    cut.lowerLayer_dimension.trans hdimension
  have hupperDimension : cut.upperLayer.dimension = 3 :=
    cut.upperLayer_dimension.trans hdimension
  have hlowerTerminalHalf : cut.lowerLayer.IsVertex lowerTerminal :=
    cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hcut.1.1
  have hupperTerminalHalf :
      cut.upperLayer.IsVertex (cut.translateUpper upperTerminal) :=
    cut.upperLayer_isVertex_translateUpper upperTerminal hcut.1.2
  have hpMaximum (p : Vertex) (hp : cut.lowerLayer.IsVertex p)
      (hpZero : cut.lowerLayer.coordinate p 0 = cut.cut) :
      cut.lowerLayer.coordinate p 0 =
        cut.lowerLayer.coordinateMaximum 0 := by
    have hbound := coordinate_le_coordinateMaximum_of_isVertex
      cut.lowerLayer 0 p hlowerDimension (by omega) hp
    have hmaximumLe :
        cut.lowerLayer.coordinateMaximum 0 ≤ cut.lowerLayer.capacity 0 :=
      Nat.min_le_left _ _
    have hcapacity : cut.lowerLayer.capacity 0 = cut.cut := by
      rw [← hcoordinate]
      exact cut.lowerLayer_capacity_self
    omega
  have hp0Zero : cut.lowerLayer.coordinate p0 0 = cut.cut := by
    change layer.coordinate p0 0 = cut.cut
    simp [p0]
  have hp1Zero : cut.lowerLayer.coordinate p1 0 = cut.cut := by
    change layer.coordinate p1 0 = cut.cut
    simp [p1]
  have hp2Zero : cut.lowerLayer.coordinate p2 0 = cut.cut := by
    change layer.coordinate p2 0 = cut.cut
    simp [p2]
  have hp0Maximum := hpMaximum p0 hp0Half hp0Zero
  have hp1Maximum := hpMaximum p1 hp1Half hp1Zero
  have hp2Maximum := hpMaximum p2 hp2Half hp2Zero
  have hlowerRowLength :
      cut.lowerLayer.rowLength .view012 cut.cut = 3 := by
    have hbounds := isVertex_planar_bounds cut.lowerLayer .view012 p0
      hlowerDimension hp0Half
    have hhalfBounds :
        cut.lowerLayer.rowLower .view012 ≤ cut.cut ∧
          cut.cut ≤ cut.lowerLayer.rowUpper .view012 := by
      simpa [OrderedPlanarView.rowCoordinate, hp0Zero] using
        And.intro hbounds.1 hbounds.2.1
    have hparentBounds :
        layer.rowLower .view012 ≤ cut.cut ∧
          cut.cut ≤ layer.rowUpper .view012 :=
      ⟨hrowBounds.1, by omega⟩
    have hcolumnLower :
        cut.lowerLayer.columnLower .view012 cut.cut =
          layer.columnLower .view012 cut.cut := by
      simp only [columnLower, OrderedPlanarView.residualCoordinate]
      rw [cut.lowerLayer_capacity_of_ne 2 (by omega)]
      rfl
    have hcolumnUpper :
        cut.lowerLayer.columnUpper .view012 cut.cut =
          layer.columnUpper .view012 cut.cut := by
      simp only [columnUpper, OrderedPlanarView.columnCoordinate]
      rw [cut.lowerLayer_capacity_of_ne 1 (by omega)]
      rfl
    rw [rowLength, if_pos hhalfBounds, hcolumnLower, hcolumnUpper]
    simpa [rowLength, hparentBounds] using hlength
  have hlowerRejectedOnly
      (index : Fin (layer.rowLength .view012 cut.cut)) :
      cut.lowerLayer.ECSRejected lowerTerminal
          (layer.canonicalRowVertex cut.cut index) ↔
        index.val = lowerIndex.val := by
    let p := layer.canonicalRowVertex cut.cut index
    have hpParent : layer.IsVertex p :=
      canonicalRowVertex_isVertex layer cut.cut index hdimension
        hrowBounds.1 (by omega)
    have hpHalf : cut.lowerLayer.IsVertex p :=
      cut.lowerLayer_isVertex_of_onLowerSide p
        ⟨hpParent, by rw [hcoordinate]; simp [p]⟩
    have hpZero : cut.lowerLayer.coordinate p 0 = cut.cut := by
      change layer.coordinate p 0 = cut.cut
      simp [p]
    have hpMaximum' := hpMaximum p hpHalf hpZero
    constructor
    · rintro (hequal | hcorridor | hsmall)
      · have hposition := congrArg
          (fun word => (layer.rowPosition .view012 word).column) hequal
        change index.val =
          (layer.rowPosition .view012 lowerTerminal).column
        rw [hposition]
        simp [p, rowPosition, canonicalRowVertex]
      · have hstep :=
          (directCorridorSourceAlternatives cut.lowerLayer lowerTerminal p
            hlowerHalf.1 hlowerHalf.2.1 hlowerDimension hpMaximum'
            hcorridor).1
        change layer.coordinate lowerTerminal 0 + 1 =
          layer.coordinate p 0 at hstep
        simp [p, hlowerZero] at hstep
      · exact False.elim
          (directNoSameExtremeLengthThreeSmallFactor cut.lowerLayer
            lowerTerminal p hlowerHalf.1 hlowerHalf.2.1 hlowerDimension
            hlowerTerminalHalf hpHalf (by
              change layer.coordinate lowerTerminal 0 =
                layer.coordinate p 0
              simp [p, hlowerZero])
            (Or.inr hpMaximum') (by simpa [hpZero] using hlowerRowLength)
            hsmall)
    · intro hindex
      left
      rw [hlowerEq]
      apply congrArg (layer.canonicalRowVertex cut.cut)
      exact Fin.ext hindex.symm
  have hedge00 : cut.CrossingEdge p0 q0 :=
    crossingEdge_canonicalRowVertex_of_railAdj layer cut ⟨0, by omega⟩
      hrowBounds.1 hrowBounds.2 hdimension hcoordinate hlowerStep
      lower0 upper0 (Or.inl rfl)
  have hedge10 : cut.CrossingEdge p1 q0 :=
    crossingEdge_canonicalRowVertex_of_railAdj layer cut ⟨0, by omega⟩
      hrowBounds.1 hrowBounds.2 hdimension hcoordinate hlowerStep
      lower1 upper0 (Or.inr (by simp [lower1, upper0]))
  have hedge11 : cut.CrossingEdge p1 q1 :=
    crossingEdge_canonicalRowVertex_of_railAdj layer cut ⟨0, by omega⟩
      hrowBounds.1 hrowBounds.2 hdimension hcoordinate hlowerStep
      lower1 upper1 (Or.inl (by simp [lower1, upper1]))
  have hedge21 : cut.CrossingEdge p2 q1 :=
    crossingEdge_canonicalRowVertex_of_railAdj layer cut ⟨0, by omega⟩
      hrowBounds.1 hrowBounds.2 hdimension hcoordinate hlowerStep
      lower2 upper1 (Or.inr (by simp [lower2, upper1]))
  have hedge22 : cut.CrossingEdge p2 q2 :=
    crossingEdge_canonicalRowVertex_of_railAdj layer cut ⟨0, by omega⟩
      hrowBounds.1 hrowBounds.2 hdimension hcoordinate hlowerStep
      lower2 upper2 (Or.inl (by simp [lower2, upper2]))
  have hcover (lower : Fin (layer.rowLength .view012 cut.cut))
      (upper : Fin (layer.rowLength .view012 (cut.cut + 1)))
      (edge : cut.CrossingEdge
        (layer.canonicalRowVertex cut.cut lower)
        (layer.canonicalRowVertex (cut.cut + 1) upper)) :
      lower.val = lowerIndex.val ∨
        cut.upperLayer.ECSRejected
          (cut.translateUpper
            (layer.canonicalRowVertex (cut.cut + 1) upper))
          (cut.translateUpper upperTerminal) := by
    rcases hfailed _ _ edge with hlowerRejected | hupperRejected
    · exact Or.inl ((hlowerRejectedOnly lower).1 hlowerRejected)
    · exact Or.inr hupperRejected
  have hcover00 := hcover lower0 upper0 hedge00
  have hcover10 := hcover lower1 upper0 hedge10
  have hcover11 := hcover lower1 upper1 hedge11
  have hcover21 := hcover lower2 upper1 hedge21
  have hcover22 := hcover lower2 upper2 hedge22
  have hq0Zero :
      cut.upperLayer.coordinate (cut.translateUpper q0) 0 = 0 := by
    change layer.coordinate (cut.translateUpper q0) 0 = 0
    have hself := cut.translateUpper_coordinate_self q0
      (layer.isVertex_length q0 hq0Parent)
    rw [hcoordinate] at hself
    simpa [q0] using hself
  have hq1Zero :
      cut.upperLayer.coordinate (cut.translateUpper q1) 0 = 0 := by
    change layer.coordinate (cut.translateUpper q1) 0 = 0
    have hself := cut.translateUpper_coordinate_self q1
      (layer.isVertex_length q1 hq1Parent)
    rw [hcoordinate] at hself
    simpa [q1] using hself
  have hq2Zero :
      cut.upperLayer.coordinate (cut.translateUpper q2) 0 = 0 := by
    change layer.coordinate (cut.translateUpper q2) 0 = 0
    have hself := cut.translateUpper_coordinate_self q2
      (layer.isVertex_length q2 hq2Parent)
    rw [hcoordinate] at hself
    simpa [q2] using hself
  have hupperMinimum : cut.upperLayer.coordinateMinimum 0 = 0 := by
    have hminimum := coordinateMinimum_le_coordinate_of_isVertex
      cut.upperLayer 0 (cut.translateUpper q0) hupperDimension (by omega)
      hq0Half
    omega
  have hupperRowLength :
      cut.upperLayer.rowLength .view012 0 = 3 := by
    have hrowLength :=
      direct_rowLength_normalizePlanarWord_view012 cut.upperLayer
        (cut.translateUpper q0) hupperHalf.1 hupperHalf.2.1
        hupperDimension hq0Half
    have hnormalizedCoordinate := coordinate_normalizePlanarWord
      cut.upperLayer (cut.translateUpper q0) 0 hupperDimension
      (by omega) hq0Half
    rw [hq0Zero, hupperMinimum] at hnormalizedCoordinate
    have hparentBounds :
        layer.rowLower .view012 ≤ cut.cut + 1 ∧
          cut.cut + 1 ≤ layer.rowUpper .view012 :=
      ⟨by omega, hrowBounds.2⟩
    have hhalfBounds := isVertex_planar_bounds cut.upperLayer .view012
      (cut.translateUpper q0) hupperDimension hq0Half
    have hbounds :
        cut.upperLayer.rowLower .view012 ≤ 0 ∧
          0 ≤ cut.upperLayer.rowUpper .view012 := by
      simpa [OrderedPlanarView.rowCoordinate, hq0Zero] using
        And.intro hhalfBounds.1 hhalfBounds.2.1
    have hcolumnLower :
        cut.upperLayer.columnLower .view012 0 =
          layer.columnLower .view012 (cut.cut + 1) := by
      simp only [columnLower, OrderedPlanarView.residualCoordinate]
      rw [cut.upperLayer_capacity_of_ne 2 (by omega)]
      simp [LayerCut.upperLayer]
      omega
    have hcolumnUpper :
        cut.upperLayer.columnUpper .view012 0 =
          layer.columnUpper .view012 (cut.cut + 1) := by
      simp only [columnUpper, OrderedPlanarView.columnCoordinate]
      rw [cut.upperLayer_capacity_of_ne 1 (by omega)]
      simp [LayerCut.upperLayer]
      omega
    rw [rowLength, if_pos hbounds, hcolumnLower, hcolumnUpper]
    simpa [rowLength, hparentBounds] using hupperLength
  have hqColumn
      (q : Vertex) (hqParent : layer.IsVertex q)
      (_hqHalf : cut.upperLayer.IsVertex (cut.translateUpper q))
      (hqZero : cut.upperLayer.coordinate (cut.translateUpper q) 0 = 0)
      (index : Fin (layer.rowLength .view012 (cut.cut + 1)))
      (hq : q = layer.canonicalRowVertex (cut.cut + 1) index) :
      (cut.upperLayer.rowPosition .view012
        (cut.translateUpper q)).column = index.val := by
    have htranslated := cut.translateUpper_coordinate_of_ne q 1 (by omega)
    have hcolumnLower :
        cut.upperLayer.columnLower .view012 0 =
          layer.columnLower .view012 (cut.cut + 1) := by
      simp only [columnLower, OrderedPlanarView.residualCoordinate]
      rw [cut.upperLayer_capacity_of_ne 2 (by omega)]
      simp [LayerCut.upperLayer]
      omega
    change layer.coordinate (cut.translateUpper q) 1 =
      layer.coordinate q 1 at htranslated
    change cut.upperLayer.coordinate (cut.translateUpper q) 1 -
        cut.upperLayer.columnLower .view012
          (cut.upperLayer.coordinate (cut.translateUpper q) 0) =
      index.val
    rw [hqZero, hcolumnLower]
    change layer.coordinate (cut.translateUpper q) 1 -
        layer.columnLower .view012 (cut.cut + 1) = index.val
    rw [htranslated, hq]
    simp [canonicalRowVertex]
  have hq0Column :
      (cut.upperLayer.rowPosition .view012
        (cut.translateUpper q0)).column = 0 := by
    simpa [upper0] using hqColumn q0 hq0Parent hq0Half hq0Zero upper0 rfl
  have hq1Column :
      (cut.upperLayer.rowPosition .view012
        (cut.translateUpper q1)).column = 1 := by
    simpa [upper1] using hqColumn q1 hq1Parent hq1Half hq1Zero upper1 rfl
  have hq2Column :
      (cut.upperLayer.rowPosition .view012
        (cut.translateUpper q2)).column = 2 := by
    simpa [upper2] using hqColumn q2 hq2Parent hq2Half hq2Zero upper2 rfl
  let index3 : Fin 3 := ⟨lowerIndex.val, by
    have := lowerIndex.isLt
    omega⟩
  have hlowerIndexTwo : lowerIndex.val = 2 := by
    by_contra hnotTwo
    have hq0Rejected :
        cut.upperLayer.ECSRejected
          (cut.translateUpper q0) (cut.translateUpper upperTerminal) := by
      rcases hcover00 with hindex | hreject
      · exact hcover10.resolve_left (by
          simp [lower0, lower1] at hindex ⊢
          omega)
      · exact hreject
    have hq1Rejected :
        cut.upperLayer.ECSRejected
          (cut.translateUpper q1) (cut.translateUpper upperTerminal) := by
      rcases hcover11 with hindex | hreject
      · exact hcover21.resolve_left (by
          simp [lower1, lower2] at hindex ⊢
          omega)
      · exact hreject
    have hq2Rejected :
        cut.upperLayer.ECSRejected
          (cut.translateUpper q2) (cut.translateUpper upperTerminal) :=
      hcover22.resolve_left (by
        simp [lower2] at *
        omega)
    have hwindow := upperECSWindow_canonical_twoWindow layer cut upperTerminal
      hrowBounds.1 hrowBounds.2 hdimension hcoordinate hupperHalf.1
      hupperHalf.2.1 hupperTerminalHalf
    let three : Finset
        (Fin (layer.rowLength .view012 (cut.cut + 1))) :=
      {upper0, upper1, upper2}
    have hthreeCard : three.card = 3 := by
      simp [three, upper0, upper1, upper2]
    have hthreeSubset :
        three ⊆ upperECSWindow cut upperTerminal
          (layer.canonicalRowVertex (cut.cut + 1)) := by
      intro index hindex
      simp only [three, Finset.mem_insert, Finset.mem_singleton] at hindex
      rcases hindex with rfl | rfl | rfl
      · simpa [q0] using hq0Rejected
      · simpa [q1] using hq1Rejected
      · simpa [q2] using hq2Rejected
    have hcard := Finset.card_le_card hthreeSubset
    rw [hthreeCard] at hcard
    have hcardUpper := hwindow.1
    exact (by omega : False)
  have hq0Rejected :
      cut.upperLayer.ECSRejected
        (cut.translateUpper q0) (cut.translateUpper upperTerminal) :=
    hcover00.resolve_left (by
      simp [lower0]
      omega)
  have hq1Rejected :
      cut.upperLayer.ECSRejected
        (cut.translateUpper q1) (cut.translateUpper upperTerminal) :=
    hcover11.resolve_left (by
      simp [lower1]
      omega)
  have hreason0 :
      appendixAReasonAt cut.upperLayer
        (cut.translateUpper q0) (cut.translateUpper upperTerminal) ≠
          .clear :=
    (appendixAReasonAt_ne_clear_iff _ _ _).2 hq0Rejected
  have hreason1 :
      appendixAReasonAt cut.upperLayer
        (cut.translateUpper q1) (cut.translateUpper upperTerminal) ≠
          .clear :=
    (appendixAReasonAt_ne_clear_iff _ _ _).2 hq1Rejected
  have hcovered :
      directZeroZeroLengthThreeCovered
        [appendixAReasonAt cut.upperLayer
            (cut.translateUpper q0) (cut.translateUpper upperTerminal),
          appendixAReasonAt cut.upperLayer
            (cut.translateUpper q1) (cut.translateUpper upperTerminal),
          appendixAReasonAt cut.upperLayer
            (cut.translateUpper q2) (cut.translateUpper upperTerminal)]
        index3.val = true := by
    simp [directZeroZeroLengthThreeCovered, index3, hlowerIndexTwo,
      hreason0, hreason1]
  have hq0One :
      cut.upperLayer.coordinate (cut.translateUpper q0) 1 = 0 := by
    change layer.coordinate (cut.translateUpper q0) 1 = 0
    rw [cut.translateUpper_coordinate_of_ne q0 1 (by omega)]
    simp [q0, upper0, canonicalRowVertex, columnLower, capacity,
      OrderedPlanarView.residualCoordinate] at hregime ⊢
    omega
  have hq0CorridorFalse :
      ¬ cut.upperLayer.Corridor
        (cut.translateUpper q0) (cut.translateUpper upperTerminal) := by
    intro hcorridor
    have hsources :=
      (directCorridorSourceAlternatives_minimum cut.upperLayer
        (cut.translateUpper upperTerminal) (cut.translateUpper q0)
        hupperHalf.1 hupperHalf.2.1 hupperDimension
        (hq0Zero.trans hupperMinimum.symm)
        (corridor_symm cut.upperLayer _ _ hcorridor)).2
    rcases hsources with hsource | hsource
    · rcases hsource with
        ⟨_, _, view, hview, hrowLower, _, _, _⟩
      rcases hview with rfl | rfl
      all_goals
        simp only [OrderedPlanarView.rowCoordinate] at hrowLower
        rw [hq0One] at hrowLower
        omega
    · rcases hsource with ⟨_, hone, _⟩
      rw [hq0One] at hone
      omega
  have hsmallReason :
      .smallFactor ∈
        [appendixAReasonAt cut.upperLayer
            (cut.translateUpper q0) (cut.translateUpper upperTerminal),
          appendixAReasonAt cut.upperLayer
            (cut.translateUpper q1) (cut.translateUpper upperTerminal),
          appendixAReasonAt cut.upperLayer
            (cut.translateUpper q2) (cut.translateUpper upperTerminal)] := by
    generalize hreasonQ0 :
      appendixAReasonAt cut.upperLayer
        (cut.translateUpper q0) (cut.translateUpper upperTerminal) = reason0
    cases reason0
    · exact False.elim (hreason0 hreasonQ0)
    · have hequal :=
        (appendixAReasonAt_eq_equality_iff _ _ _).1 hreasonQ0
      generalize hreasonQ1 :
        appendixAReasonAt cut.upperLayer
          (cut.translateUpper q1) (cut.translateUpper upperTerminal) = reason1
      cases reason1
      · exact False.elim (hreason1 hreasonQ1)
      · have hequal1 :=
          (appendixAReasonAt_eq_equality_iff _ _ _).1 hreasonQ1
        have hone := congrArg
          (fun word => cut.upperLayer.coordinate word 1)
          (hequal.trans hequal1.symm)
        change layer.coordinate (cut.translateUpper q0) 1 =
          layer.coordinate (cut.translateUpper q1) 1 at hone
        rw [cut.translateUpper_coordinate_of_ne q0 1 (by omega),
          cut.translateUpper_coordinate_of_ne q1 1 (by omega)] at hone
        simp [q0, q1, upper0, upper1] at hone
      · have hcorridor :=
          (appendixAReasonAt_eq_corridor_iff _ _ _).1 hreasonQ1 |>.2
        have hstep :=
          (directCorridorSourceAlternatives_minimum cut.upperLayer
            (cut.translateUpper upperTerminal) (cut.translateUpper q1)
            hupperHalf.1 hupperHalf.2.1 hupperDimension
            (hq1Zero.trans hupperMinimum.symm)
            (corridor_symm cut.upperLayer _ _ hcorridor)).1
        rw [hq1Zero, ← hequal, hq0Zero] at hstep
        omega
      · simp [hreasonQ1]
    · exact False.elim
        (hq0CorridorFalse
          ((appendixAReasonAt_eq_corridor_iff _ _ _).1 hreasonQ0 |>.2))
    · simp [hreasonQ0]
  obtain ⟨hlowerIndex, hnormalizedLayer, hnormalizedTerminal,
      _hreasons⟩ :=
    directZeroZeroLengthThreeWord_reflected cut.upperLayer
      (cut.translateUpper upperTerminal)
      (cut.translateUpper q0) (cut.translateUpper q1)
      (cut.translateUpper q2) index3 hupperHalf.1 hupperHalf.2.1
      hupperDimension hupperTerminalHalf hq0Half hq1Half hq2Half
      hupperMinimum hupperRowLength hq0Zero hq1Zero hq2Zero hq0Column
      hq1Column hq2Column hsmallReason hcovered
  have hlowerIndexValue : lowerIndex.val = 2 := by
    simpa [index3] using hlowerIndex
  have hbetaNormalized := congrArg
    (fun word => cut.upperLayer.normalizePlanar.coordinate word 0)
    hnormalizedTerminal
  have honeNormalized := congrArg
    (fun word => cut.upperLayer.normalizePlanar.coordinate word 1)
    hnormalizedTerminal
  have hbetaCoordinate := coordinate_normalizePlanarWord cut.upperLayer
    (cut.translateUpper upperTerminal) 0 hupperDimension (by omega)
    hupperTerminalHalf
  have honeCoordinate := coordinate_normalizePlanarWord cut.upperLayer
    (cut.translateUpper upperTerminal) 1 hupperDimension (by omega)
    hupperTerminalHalf
  have hbeta :
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0 = 1 := by
    rw [hbetaCoordinate, hupperMinimum] at hbetaNormalized
    rw [hnormalizedLayer] at hbetaNormalized
    simpa [BoundedCompositionLayer.coordinate] using hbetaNormalized
  have honeMinimum : cut.upperLayer.coordinateMinimum 1 = 0 := by
    have hminimum := coordinateMinimum_le_coordinate_of_isVertex
      cut.upperLayer 1 (cut.translateUpper q0) hupperDimension (by omega)
      hq0Half
    rw [hq0One] at hminimum
    omega
  have hupperTerminalOne :
      layer.coordinate upperTerminal 1 =
        layer.columnLower .view012 (cut.cut + 1) + 1 := by
    rw [honeCoordinate, honeMinimum] at honeNormalized
    rw [hnormalizedLayer] at honeNormalized
    simp [BoundedCompositionLayer.coordinate] at honeNormalized
    have htranslated :=
      cut.translateUpper_coordinate_of_ne upperTerminal 1 (by omega)
    have hcolumnLowerZero :
        layer.columnLower .view012 (cut.cut + 1) = 0 := by
      simp [columnLower, OrderedPlanarView.residualCoordinate]
      omega
    change layer.coordinate (cut.translateUpper upperTerminal) 1 =
      layer.coordinate upperTerminal 1 at htranslated
    simp [BoundedCompositionLayer.coordinate] at htranslated
    rw [htranslated] at honeNormalized
    change upperTerminal[1]?.getD 0 =
      layer.columnLower .view012 (cut.cut + 1) + 1
    rw [hcolumnLowerZero]
    exact honeNormalized
  have hdeltaSlack :=
    directPositionCase_zeroZeroB_positiveDeltaSlack layer cut lowerTerminal
      upperTerminal hpositive hproper hdimension hcoordinate hextremal
      hfailed hlowerStep hupperStep hlength hlowerZero
      (by rw [hlowerEq]
          simp [canonicalRowVertex, hlowerIndexValue])
      hbeta hupperTerminalOne
  have hupperCapacityOne : cut.upperLayer.capacity 1 = 2 := by
    rw [cut.upperLayer_capacity_of_ne 1 (by omega)]
    omega
  have hresidual :
      layer.rank - cut.cut = 3 := by
    have hrankFormula :=
      direct_rank_normalizePlanar cut.upperLayer hupperDimension
        hupperHalf.2.1
    rw [hnormalizedLayer, hupperMinimum, honeMinimum] at hrankFormula
    simp only at hrankFormula
    have hminimumTwo :=
      direct_coordinateMinimum_two cut.upperLayer hupperDimension
    have hupperRank : cut.upperLayer.rank = layer.rank - cut.cut - 1 := by
      simp [LayerCut.upperLayer]
    simp at hrankFormula
    omega
  refine ⟨by omega, hresidual, by omega, hdeltaSlack, lowerIndex,
    hlowerIndexValue, hlowerEq, hbeta, hupperTerminalOne⟩

/-- An arbitrary failed value-five context survives the executable coverage
filter and therefore belongs to the finite certificate carrier. -/
private theorem valueFiveContext_mem_concreteContexts
    (parameters : ValueFiveParameters)
    (hc : 1 ≤ parameters.c ∧ parameters.c ≤ 5)
    (hdelta : 1 ≤ parameters.delta ∧ parameters.delta ≤ 5)
    (hb : 1 ≤ parameters.b ∧ parameters.b ≤ 5)
    (hd : 1 ≤ parameters.d ∧ parameters.d ≤ 5)
    (hresidual : 2 ≤ parameters.residualRank ∧
      parameters.residualRank < parameters.b + parameters.d)
    (lowerTerminal upperTerminal : Vertex)
    (hseparates :
      parameters.cut.Separates lowerTerminal upperTerminal)
    (hfailed :
      FailedProperRailAt parameters.cut lowerTerminal upperTerminal) :
    ({ parameters := parameters,
        lowerTerminal := lowerTerminal,
        upperTerminal := parameters.cut.translateUpper upperTerminal } :
      ValueFiveConcreteContext) ∈ valueFiveConcreteContexts := by
  let lowerInterface :=
    valueFiveInterface parameters.cut.lowerLayer parameters.c
  let upperInterface :=
    valueFiveInterface parameters.cut.upperLayer 0
  let edges :=
    valueFiveCrossingIndexPairs parameters lowerInterface upperInterface
  let cache := valueFiveBuildCache parameters
  have hlowerHalf :
      parameters.cut.lowerLayer.IsVertex lowerTerminal :=
    parameters.cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal
      hseparates.1
  have hupperHalf :
      parameters.cut.upperLayer.IsVertex
        (parameters.cut.translateUpper upperTerminal) :=
    parameters.cut.upperLayer_isVertex_translateUpper upperTerminal
      hseparates.2
  obtain ⟨lowerIndex, hlowerIndex, hlowerTerminal⟩ :=
    List.mem_iff_getElem.mp hlowerHalf
  obtain ⟨upperIndex, hupperIndex, hupperTerminal⟩ :=
    List.mem_iff_getElem.mp hupperHalf
  have hlowerCacheIndex : lowerIndex < cache.lowerWords.size := by
    simpa [cache, valueFiveBuildCache] using hlowerIndex
  have hupperCacheIndex : upperIndex < cache.upperWords.size := by
    simpa [cache, valueFiveBuildCache] using hupperIndex
  have hlowerCached :
      (cache.lowerWords[lowerIndex]!).terminal = lowerTerminal := by
    rw [array_getElem!_eq_getElem _ _ hlowerCacheIndex]
    simpa [cache, valueFiveBuildCache] using hlowerTerminal
  have hupperCached :
      (cache.upperWords[upperIndex]!).terminal =
        parameters.cut.translateUpper upperTerminal := by
    rw [array_getElem!_eq_getElem _ _ hupperCacheIndex]
    simpa [cache, valueFiveBuildCache] using hupperTerminal
  have hlowerWordSize :
      (cache.lowerWords[lowerIndex]!).word.size = edges.size := by
    simp [cache, valueFiveBuildCache, edges, lowerInterface,
      upperInterface, hlowerCacheIndex, hlowerIndex]
  have hupperWordSize :
      (cache.upperWords[upperIndex]!).word.size = edges.size := by
    simp [cache, valueFiveBuildCache, edges, lowerInterface,
      upperInterface, hupperCacheIndex, hupperIndex]
  have hcovered :
      valueFiveCovered (cache.lowerWords[lowerIndex]!).word
        (cache.upperWords[upperIndex]!).word = true := by
    simp only [valueFiveCovered, List.all_eq_true]
    intro edgeIndex hedgeIndex
    have hedgeBound : edgeIndex < edges.size := by
      simpa [hlowerWordSize] using hedgeIndex
    have hedgeData := valueFiveCrossingIndexPairs_sound
        parameters hresidual.1
        lowerInterface upperInterface rfl rfl edgeIndex hedgeBound
    have hcrossing :
        parameters.cut.CrossingEdge
          lowerInterface[(edges[edgeIndex]!).1]!
          (parameters.liftUpper
            upperInterface[(edges[edgeIndex]!).2]!) :=
      hedgeData.1
    have hlowerInterfaceHalf :
        parameters.cut.lowerLayer.IsVertex
          lowerInterface[(edges[edgeIndex]!).1]! :=
      hedgeData.2.1
    have hupperInterfaceHalf :
        parameters.cut.upperLayer.IsVertex
          upperInterface[(edges[edgeIndex]!).2]! :=
      hedgeData.2.2
    have hlowerReason :
        valueFiveReasonAt parameters.cut.lowerLayer
            (valueFiveProfiles parameters.cut.lowerLayer) lowerTerminal
            lowerInterface[(edges[edgeIndex]!).1]! =
          appendixAReasonAt parameters.cut.lowerLayer lowerTerminal
            lowerInterface[(edges[edgeIndex]!).1]! :=
      valueFiveReasonAt_eq_appendixAReasonAt _ _ _
        (parameters.cut.lowerLayer_dimension.trans (by
          simp [ValueFiveParameters.parent,
            directValueFiveRepresentative, dimension]))
        hlowerHalf hlowerInterfaceHalf
    have hupperReason :
        valueFiveReasonAt parameters.cut.upperLayer
            (valueFiveProfiles parameters.cut.upperLayer)
            upperInterface[(edges[edgeIndex]!).2]!
            (parameters.cut.translateUpper upperTerminal) =
          appendixAReasonAt parameters.cut.upperLayer
            upperInterface[(edges[edgeIndex]!).2]!
            (parameters.cut.translateUpper upperTerminal) :=
      valueFiveReasonAt_eq_appendixAReasonAt _ _ _
        (parameters.cut.upperLayer_dimension.trans (by
          simp [ValueFiveParameters.parent,
            directValueFiveRepresentative, dimension]))
        hupperInterfaceHalf hupperHalf
    have hlowerWord :
        (cache.lowerWords[lowerIndex]!).word[edgeIndex]! =
          valueFiveReasonAt parameters.cut.lowerLayer
            (valueFiveProfiles parameters.cut.lowerLayer) lowerTerminal
            lowerInterface[(edges[edgeIndex]!).1]! := by
      simp [cache, valueFiveBuildCache, lowerInterface, upperInterface,
        edges, hlowerCacheIndex, hlowerIndex, hlowerTerminal, hedgeBound]
    have hupperWord :
        (cache.upperWords[upperIndex]!).word[edgeIndex]! =
          valueFiveReasonAt parameters.cut.upperLayer
            (valueFiveProfiles parameters.cut.upperLayer)
            upperInterface[(edges[edgeIndex]!).2]!
            (parameters.cut.translateUpper upperTerminal) := by
      simp [cache, valueFiveBuildCache, lowerInterface, upperInterface,
        edges, hupperCacheIndex, hupperIndex, hupperTerminal, hedgeBound]
    rcases hfailed _ _ hcrossing with hlowerRejected | hupperRejected
    all_goals rw [Bool.or_eq_true]
    · left
      rw [decide_eq_true_eq, hlowerWord, hlowerReason]
      exact (appendixAReasonAt_ne_clear_iff _ _ _).2 hlowerRejected
    · right
      rw [decide_eq_true_eq, hupperWord, hupperReason]
      have hinterfaceLength :
          upperInterface[(edges[edgeIndex]!).2]!.length =
            parameters.parent.dimension := by
        have hlength :=
          parameters.cut.upperLayer.isVertex_length
            upperInterface[(edges[edgeIndex]!).2]! hupperInterfaceHalf
        rw [parameters.cut.upperLayer_dimension] at hlength
        exact hlength
      have hinterfaceInverse :
          parameters.cut.translateUpper
              (parameters.liftUpper
                upperInterface[(edges[edgeIndex]!).2]!) =
            upperInterface[(edges[edgeIndex]!).2]! := by
        simpa [ValueFiveParameters.liftUpper, ValueFiveParameters.cut,
          directValueFiveRepresentativeCut, LayerCut.liftUpper] using
          parameters.cut.translateUpper_liftUpper
            upperInterface[(edges[edgeIndex]!).2]! hinterfaceLength
      rw [hinterfaceInverse] at hupperRejected
      exact (appendixAReasonAt_ne_clear_iff _ _ _).2 hupperRejected
  rw [Array.mem_def]
  simp only [valueFiveConcreteContexts, List.toList_toArray,
    List.mem_flatMap]
  refine ⟨parameters,
    valueFiveParameters_complete parameters hc hdelta hb hd hresidual, ?_⟩
  change
    ({ parameters := parameters,
        lowerTerminal := lowerTerminal,
        upperTerminal := parameters.cut.translateUpper upperTerminal } :
      ValueFiveConcreteContext) ∈ cache.coveredContexts.toList
  simp only [ValueFiveParentCache.coveredContexts, List.toList_toArray,
    List.mem_flatMap]
  refine ⟨lowerIndex, by simpa using hlowerCacheIndex, ?_⟩
  simp only [List.mem_filterMap]
  refine ⟨upperIndex, by simpa using hupperCacheIndex, ?_⟩
  have hcacheParameters : cache.parameters = parameters := by
    simp [cache, valueFiveBuildCache]
  simp [hcovered, hlowerCached, hupperCached, hcacheParameters]

private theorem valueFiveBadStarB_eq_true_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    valueFiveBadStarB layer (valueFiveProfiles layer) left right = true ↔
      layer.BadStar left right := by
  simp only [valueFiveBadStarB, Bool.or_eq_true, BadStar]
  rw [valueFiveCorridorCoreB_eq_true_iff layer left right hdimension
      hleft hright,
    valueFiveSmallFactorCoreB_eq_true_iff layer left right hdimension
      hleft hright]

private theorem valueFiveSeparatingProperAtB_eq_true_iff
    (parameters : ValueFiveParameters) (lowerTerminal upperTerminal : Vertex)
    (cutValue : Nat) (hcut : cutValue < parameters.parent.capacity 0)
    (hlower : parameters.parent.IsVertex lowerTerminal)
    (hupper : parameters.parent.IsVertex upperTerminal) :
    valueFiveSeparatingProperAtB parameters lowerTerminal upperTerminal
        cutValue = true ↔
      IsSeparatingProperRailCut (parameters.cutAt cutValue hcut)
        lowerTerminal upperTerminal := by
  simp [valueFiveSeparatingProperAtB, IsSeparatingProperRailCut,
    LayerCut.Separates, LayerCut.OnLowerSide, LayerCut.OnUpperSide,
    ValueFiveParameters.cutAt, hlower, hupper]
  omega

private theorem valueFiveLowerExtremalB_eq_true_of_extremal
    (context : ValueFiveConcreteContext)
    (hlower : context.parameters.parent.IsVertex context.lowerTerminal)
    (hupper : context.parameters.parent.IsVertex
      (context.parameters.liftUpper context.upperTerminal))
    (hextremal : IsLowerExtremalSeparatingProperRailCut
      context.parameters.cut context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal)) :
    valueFiveLowerExtremalB context = true := by
  simp only [valueFiveLowerExtremalB, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true]
  intro cutValue hcutValue
  have hcut : cutValue < context.parameters.parent.capacity 0 := by
    simpa using hcutValue
  by_cases hproper :
      valueFiveSeparatingProperAtB context.parameters context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) cutValue = true
  · right
    rw [decide_eq_true_eq]
    have hproper' :=
      (valueFiveSeparatingProperAtB_eq_true_iff context.parameters
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) cutValue hcut
        hlower hupper).1 hproper
    exact hextremal.2 (context.parameters.cutAt cutValue hcut) rfl hproper'
  · left
    simp [Bool.eq_false_of_not_eq_true hproper]

private theorem valueFiveCut_eq_cutAt
    (parameters : ValueFiveParameters) (other : LayerCut parameters.parent)
    (hcoordinate : other.coordinate = 0)
    (hcut : other.cut < parameters.parent.capacity 0) :
    other = parameters.cutAt other.cut hcut := by
  cases other
  simp_all [ValueFiveParameters.cutAt]

/-- Completeness companion for the lower-extremal Boolean on a context whose
displayed cut is already known to be separating and proper. -/
private theorem valueFiveLowerExtremalB_eq_true_iff
    (context : ValueFiveConcreteContext)
    (hlower : context.parameters.parent.IsVertex context.lowerTerminal)
    (hupper : context.parameters.parent.IsVertex
      (context.parameters.liftUpper context.upperTerminal))
    (hcurrent : IsSeparatingProperRailCut context.parameters.cut
      context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal)) :
    valueFiveLowerExtremalB context = true ↔
      IsLowerExtremalSeparatingProperRailCut context.parameters.cut
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) := by
  constructor
  · intro hall
    refine ⟨hcurrent, ?_⟩
    intro other hcoordinate hproper
    have hcoordinateZero : other.coordinate = 0 := by
      simpa [ValueFiveParameters.cut,
        directValueFiveRepresentativeCut] using hcoordinate
    have hcut : other.cut < context.parameters.parent.capacity 0 := by
      simpa [hcoordinateZero] using other.cut_lt_capacity
    have hother :
        other = context.parameters.cutAt other.cut hcut :=
      valueFiveCut_eq_cutAt context.parameters other hcoordinateZero hcut
    have hproper' : IsSeparatingProperRailCut
        (context.parameters.cutAt other.cut hcut) context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal) := by
      rwa [← hother]
    have hproperB :=
      (valueFiveSeparatingProperAtB_eq_true_iff context.parameters
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) other.cut hcut
        hlower hupper).2 hproper'
    have hentry := (List.all_eq_true.mp hall) other.cut (by simpa using hcut)
    simp only [Bool.or_eq_true, Bool.not_eq_true, decide_eq_true_eq] at hentry
    rcases hentry with hnotProper | hbound
    · rw [hproperB] at hnotProper
      contradiction
    · simpa [ValueFiveParameters.cut,
        directValueFiveRepresentativeCut] using hbound
  · exact valueFiveLowerExtremalB_eq_true_of_extremal context hlower hupper

private theorem valueFiveSoleB_eq_true_iff
    (context : ValueFiveConcreteContext)
    (hlower : context.parameters.parent.IsVertex context.lowerTerminal)
    (hupper : context.parameters.parent.IsVertex
      (context.parameters.liftUpper context.upperTerminal)) :
    valueFiveSoleB context = true ↔
      IsSoleSeparatingProperRailCut context.parameters.cut
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) := by
  constructor
  · intro hall other hcoordinate hproper
    have hcoordinateZero : other.coordinate = 0 := by
      simpa [ValueFiveParameters.cut,
        directValueFiveRepresentativeCut] using hcoordinate
    have hcut : other.cut < context.parameters.parent.capacity 0 := by
      simpa [hcoordinateZero] using other.cut_lt_capacity
    have hother :
        other = context.parameters.cutAt other.cut hcut :=
      valueFiveCut_eq_cutAt context.parameters other hcoordinateZero hcut
    have hproper' : IsSeparatingProperRailCut
        (context.parameters.cutAt other.cut hcut) context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal) := by
      rw [← hother]
      exact hproper
    have hproperB :=
      (valueFiveSeparatingProperAtB_eq_true_iff context.parameters
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) other.cut hcut
        hlower hupper).2 hproper'
    have hentry := (List.all_eq_true.mp hall) other.cut (by simpa using hcut)
    simp only [Bool.or_eq_true, Bool.not_eq_true, decide_eq_true_eq] at hentry
    rcases hentry with hnotProper | hcutEq
    · rw [hproperB] at hnotProper
      contradiction
    · change other.cut = context.parameters.c
      exact hcutEq
  · intro hsole
    simp only [valueFiveSoleB, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true]
    intro cutValue hcutValue
    have hcut : cutValue < context.parameters.parent.capacity 0 := by
      simpa using hcutValue
    by_cases hproper :
        valueFiveSeparatingProperAtB context.parameters context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal) cutValue = true
    · right
      rw [decide_eq_true_eq]
      have hproper' :=
        (valueFiveSeparatingProperAtB_eq_true_iff context.parameters
          context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal) cutValue hcut
          hlower hupper).1 hproper
      simpa [ValueFiveParameters.cut, ValueFiveParameters.cutAt,
        directValueFiveRepresentativeCut] using
        hsole (context.parameters.cutAt cutValue hcut) rfl hproper'
    · left
      simp [Bool.eq_false_of_not_eq_true hproper]

private theorem valueFiveNormalizedDiagonalB_sound
    (context : ValueFiveConcreteContext)
    (hchecked : valueFiveNormalizedDiagonalB context = true) :
    ThinProperRailNormalizedDiagonalNormalForm context.parameters.parent
      context.lowerTerminal
      (context.parameters.liftUpper context.upperTerminal) := by
  simp only [valueFiveNormalizedDiagonalB, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hchecked
  rcases hchecked with ⟨view, hview, ⟨⟨hm, hlayer⟩, horientation⟩⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at horientation
  exact ⟨view, context.parameters.parent.normalizePlanar.rank, hm, hlayer,
    horientation⟩

/-- The diagonal checker enumerates all six ordered planar views, so its
soundness theorem is an equivalence. -/
private theorem valueFiveNormalizedDiagonalB_eq_true_iff
    (context : ValueFiveConcreteContext) :
    valueFiveNormalizedDiagonalB context = true ↔
      ThinProperRailNormalizedDiagonalNormalForm context.parameters.parent
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) := by
  constructor
  · exact valueFiveNormalizedDiagonalB_sound context
  · rintro ⟨view, m, hm, hlayer, horientation⟩
    have hmRank : m = context.parameters.parent.normalizePlanar.rank := by
      have hrank := congrArg BoundedCompositionLayer.rank hlayer
      simpa using hrank.symm
    subst m
    simp only [valueFiveNormalizedDiagonalB, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨view, ?_, ?_⟩
    · cases view <;> simp [orderedPlanarViews]
    refine ⟨⟨hm, hlayer⟩, ?_⟩
    simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using
      horientation

private theorem valueFiveGoodAtB_sound
    (context : ValueFiveConcreteContext) (cutValue : Nat)
    (hlower : context.parameters.parent.IsVertex context.lowerTerminal)
    (hupper : context.parameters.parent.IsVertex
      (context.parameters.liftUpper context.upperTerminal))
    (hchecked : valueFiveGoodAtB context cutValue = true) :
    ∃ rescued : LayerCut context.parameters.parent,
      rescued.coordinate = 0 ∧
      rescued.cut = cutValue ∧
      IsSeparatingProperRailCut rescued context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) ∧
      HasGoodRailEdgeAt rescued context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) := by
  unfold valueFiveGoodAtB at hchecked
  dsimp only at hchecked
  split at hchecked
  next hcut =>
    let rescued := context.parameters.cutAt cutValue hcut
    change
      (valueFiveSeparatingProperAtB context.parameters context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal) cutValue &&
        (context.parameters.parent.crossingEdges rescued).any fun edge =>
          decide (valueFiveReasonAt rescued.lowerLayer
              (valueFiveProfiles rescued.lowerLayer) context.lowerTerminal
                edge.1 = .clear) &&
            decide (valueFiveReasonAt rescued.upperLayer
              (valueFiveProfiles rescued.upperLayer)
                (rescued.translateUpper edge.2)
                (rescued.translateUpper
                  (context.parameters.liftUpper
                    context.upperTerminal)) = .clear)) = true at hchecked
    simp only [Bool.and_eq_true] at hchecked
    rcases hchecked with ⟨hproperB, hedgeB⟩
    have hproper :=
      (valueFiveSeparatingProperAtB_eq_true_iff context.parameters
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) cutValue hcut
        hlower hupper).1 hproperB
    rcases List.any_eq_true.mp hedgeB with ⟨edge, hedgeMem, hreasons⟩
    have hedge : rescued.CrossingEdge edge.1 edge.2 :=
      (mem_crossingEdges_iff context.parameters.parent rescued edge).1
        hedgeMem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hreasons
    have hdimension : context.parameters.parent.dimension = 3 := by
      simp [ValueFiveParameters.parent, directValueFiveRepresentative,
        dimension]
    have hlowerTerminalHalf : rescued.lowerLayer.IsVertex
        context.lowerTerminal :=
      rescued.lowerLayer_isVertex_of_onLowerSide context.lowerTerminal
        hproper.1.1
    have hlowerInterfaceHalf : rescued.lowerLayer.IsVertex edge.1 :=
      rescued.lowerLayer_isVertex_of_onLowerSide edge.1
        ⟨hedge.1.1, by rw [hedge.2.1]⟩
    have hupperInterfaceHalf : rescued.upperLayer.IsVertex
        (rescued.translateUpper edge.2) :=
      rescued.upperLayer_isVertex_translateUpper edge.2
        ⟨hedge.1.2.1, by rw [hedge.2.2]; omega⟩
    have hupperTerminalHalf : rescued.upperLayer.IsVertex
        (rescued.translateUpper
          (context.parameters.liftUpper context.upperTerminal)) :=
      rescued.upperLayer_isVertex_translateUpper
        (context.parameters.liftUpper context.upperTerminal) hproper.1.2
    have hlowerReason :=
      valueFiveReasonAt_eq_appendixAReasonAt rescued.lowerLayer
        context.lowerTerminal edge.1
        (rescued.lowerLayer_dimension.trans hdimension)
        hlowerTerminalHalf hlowerInterfaceHalf
    have hupperReason :=
      valueFiveReasonAt_eq_appendixAReasonAt rescued.upperLayer
        (rescued.translateUpper edge.2)
        (rescued.translateUpper
          (context.parameters.liftUpper context.upperTerminal))
        (rescued.upperLayer_dimension.trans hdimension)
        hupperInterfaceHalf hupperTerminalHalf
    rw [hlowerReason] at hreasons
    rw [hupperReason] at hreasons
    have hlowerGood :
        ¬ rescued.lowerLayer.ECSRejected context.lowerTerminal edge.1 := by
      intro hreject
      exact ((appendixAReasonAt_ne_clear_iff _ _ _).2 hreject)
        hreasons.1
    have hupperGood :
        ¬ rescued.upperLayer.ECSRejected
          (rescued.translateUpper edge.2)
          (rescued.translateUpper
            (context.parameters.liftUpper context.upperTerminal)) := by
      intro hreject
      exact ((appendixAReasonAt_ne_clear_iff _ _ _).2 hreject)
        hreasons.2
    exact ⟨rescued, rfl, rfl, hproper, edge.1, edge.2, hedge,
      hlowerGood, hupperGood⟩
  next hcut =>
    contradiction

/-- Completeness of the good-edge checker at one specified coordinate-zero
cut. -/
private theorem valueFiveGoodAtB_eq_true_iff
    (context : ValueFiveConcreteContext) (cutValue : Nat)
    (hlower : context.parameters.parent.IsVertex context.lowerTerminal)
    (hupper : context.parameters.parent.IsVertex
      (context.parameters.liftUpper context.upperTerminal)) :
    valueFiveGoodAtB context cutValue = true ↔
      ∃ rescued : LayerCut context.parameters.parent,
        rescued.coordinate = 0 ∧
        rescued.cut = cutValue ∧
        IsSeparatingProperRailCut rescued context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal) ∧
        HasGoodRailEdgeAt rescued context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal) := by
  constructor
  · exact valueFiveGoodAtB_sound context cutValue hlower hupper
  · rintro ⟨rescued, hcoordinate, hcutValue, hproper,
      lowerInterface, upperInterface, hedge, hlowerGood, hupperGood⟩
    have hcut : cutValue < context.parameters.parent.capacity 0 := by
      have hbound := rescued.cut_lt_capacity
      rw [hcoordinate] at hbound
      simpa [hcutValue] using hbound
    have hrescued :
        rescued = context.parameters.cutAt cutValue hcut := by
      have := valueFiveCut_eq_cutAt context.parameters rescued hcoordinate
        (by simpa [hcoordinate] using rescued.cut_lt_capacity)
      simpa [hcutValue] using this
    subst rescued
    unfold valueFiveGoodAtB
    dsimp only
    rw [dif_pos hcut]
    rw [Bool.and_eq_true]
    constructor
    · exact (valueFiveSeparatingProperAtB_eq_true_iff context.parameters
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) cutValue hcut
        hlower hupper).2 hproper
    · rw [List.any_eq_true]
      refine ⟨(lowerInterface, upperInterface),
        (mem_crossingEdges_iff context.parameters.parent
          (context.parameters.cutAt cutValue hcut)
          (lowerInterface, upperInterface)).2 hedge, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      have hdimension : context.parameters.parent.dimension = 3 := by
        simp [ValueFiveParameters.parent, directValueFiveRepresentative,
          dimension]
      have hlowerTerminalHalf :
          (context.parameters.cutAt cutValue hcut).lowerLayer.IsVertex
            context.lowerTerminal :=
        (context.parameters.cutAt cutValue hcut).lowerLayer_isVertex_of_onLowerSide
          context.lowerTerminal hproper.1.1
      have hlowerInterfaceHalf :
          (context.parameters.cutAt cutValue hcut).lowerLayer.IsVertex
            lowerInterface :=
        (context.parameters.cutAt cutValue hcut).lowerLayer_isVertex_of_onLowerSide
          lowerInterface ⟨hedge.1.1, by rw [hedge.2.1]⟩
      have hupperInterfaceHalf :
          (context.parameters.cutAt cutValue hcut).upperLayer.IsVertex
            ((context.parameters.cutAt cutValue hcut).translateUpper
              upperInterface) :=
        (context.parameters.cutAt cutValue hcut).upperLayer_isVertex_translateUpper
          upperInterface ⟨hedge.1.2.1, by rw [hedge.2.2]; omega⟩
      have hupperTerminalHalf :
          (context.parameters.cutAt cutValue hcut).upperLayer.IsVertex
            ((context.parameters.cutAt cutValue hcut).translateUpper
              (context.parameters.liftUpper context.upperTerminal)) :=
        (context.parameters.cutAt cutValue hcut).upperLayer_isVertex_translateUpper
          (context.parameters.liftUpper context.upperTerminal) hproper.1.2
      constructor
      · rw [valueFiveReasonAt_eq_appendixAReasonAt _ _ _
          ((context.parameters.cutAt cutValue hcut).lowerLayer_dimension.trans
            hdimension) hlowerTerminalHalf hlowerInterfaceHalf]
        by_contra hnotClear
        exact hlowerGood
          ((appendixAReasonAt_ne_clear_iff _ _ _).1 hnotClear)
      · rw [valueFiveReasonAt_eq_appendixAReasonAt _ _ _
          ((context.parameters.cutAt cutValue hcut).upperLayer_dimension.trans
            hdimension) hupperInterfaceHalf hupperTerminalHalf]
        by_contra hnotClear
        exact hupperGood
          ((appendixAReasonAt_ne_clear_iff _ _ _).1 hnotClear)

/-- Named reflection fields extracted from the single sixteen-cell Boolean
certificate. -/
private structure DirectSaturationCellFacts
    (cell : DirectSaturationCell) : Prop where
  c_bounds :
    1 ≤ cell.context.parameters.c ∧ cell.context.parameters.c ≤ 5
  delta_bounds :
    1 ≤ cell.context.parameters.delta ∧ cell.context.parameters.delta ≤ 5
  b_bounds :
    1 ≤ cell.context.parameters.b ∧ cell.context.parameters.b ≤ 5
  d_bounds :
    1 ≤ cell.context.parameters.d ∧ cell.context.parameters.d ≤ 5
  residual_bounds :
    2 ≤ cell.context.parameters.residualRank ∧
      cell.context.parameters.residualRank <
        cell.context.parameters.b + cell.context.parameters.d
  lower_vertex :
    cell.context.parameters.parent.IsVertex cell.context.lowerTerminal
  upper_vertex :
    cell.context.parameters.parent.IsVertex
      (cell.context.parameters.liftUpper cell.context.upperTerminal)
  proper_at_cut :
    valueFiveSeparatingProperAtB cell.context.parameters
      cell.context.lowerTerminal
      (cell.context.parameters.liftUpper cell.context.upperTerminal)
      cell.context.parameters.c = true
  lower_length :
    cell.context.parameters.parent.rowLength .view012
      cell.context.parameters.c = cell.lowerLength
  upper_length :
    cell.context.parameters.parent.rowLength .view012
      (cell.context.parameters.c + 1) = cell.upperLength
  lower_shift :
    decide (cell.context.parameters.parent.columnLower .view012
      cell.context.parameters.c =
        cell.context.parameters.parent.columnLower .view012
          (cell.context.parameters.c + 1)) = !cell.lowerShift
  upper_shift :
    decide (cell.context.parameters.parent.columnUpper .view012
      cell.context.parameters.c =
        cell.context.parameters.parent.columnUpper .view012
          (cell.context.parameters.c + 1)) = !cell.upperShift
  whole_bad :
    valueFiveBadStarB cell.context.parameters.parent
      (valueFiveProfiles cell.context.parameters.parent)
      cell.context.lowerTerminal
      (cell.context.parameters.liftUpper cell.context.upperTerminal) =
        cell.wholeBad
  lower_extremal : valueFiveLowerExtremalB cell.context = true
  sole : valueFiveSoleB cell.context = cell.sole
  current_good : valueFiveGoodAtB cell.context
    cell.context.parameters.c = false
  successor_good : valueFiveGoodAtB cell.context
    (cell.context.parameters.c + 1) = cell.adjacent
  diagonal : valueFiveNormalizedDiagonalB cell.context = cell.diagonal

private theorem directSaturationCell_facts
    (cell : DirectSaturationCell) : DirectSaturationCellFacts cell := by
  have hchecked := directSaturationCells_checked cell
  simp only [DirectSaturationCell.IsChecked, directSaturationCellCheck,
    Bool.and_eq_true, decide_eq_true_eq] at hchecked
  have hdiagonal := hchecked.2
  have hchecked := hchecked.1
  have hsuccessorGood := hchecked.2
  have hchecked := hchecked.1
  have hcurrentGood := hchecked.2
  have hchecked := hchecked.1
  have hsole := hchecked.2
  have hchecked := hchecked.1
  have hextremal := hchecked.2
  have hchecked := hchecked.1
  have hwholeBad := hchecked.2
  have hchecked := hchecked.1
  have _hupperWord := hchecked.2
  have hchecked := hchecked.1
  have _hlowerWord := hchecked.2
  have hchecked := hchecked.1
  have _hdataUpperShift := hchecked.2
  have hchecked := hchecked.1
  have _hdataLowerShift := hchecked.2
  have hchecked := hchecked.1
  have _hdataUpperLength := hchecked.2
  have hchecked := hchecked.1
  have _hdataLowerLength := hchecked.2
  have hchecked := hchecked.1
  have hupperShift := hchecked.2
  have hchecked := hchecked.1
  have hlowerShift := hchecked.2
  have hchecked := hchecked.1
  have hupperLength := hchecked.2
  have hchecked := hchecked.1
  have hlowerLength := hchecked.2
  have hchecked := hchecked.1
  have hproper := hchecked.2
  have hchecked := hchecked.1
  have hupperVertex := hchecked.2
  have hchecked := hchecked.1
  have hlowerVertex := hchecked.2
  have hchecked := hchecked.1
  have hresidualUpper := hchecked.2
  have hchecked := hchecked.1
  have hresidualLower := hchecked.2
  have hchecked := hchecked.1
  have hdUpper := hchecked.2
  have hchecked := hchecked.1
  have hdLower := hchecked.2
  have hchecked := hchecked.1
  have hbUpper := hchecked.2
  have hchecked := hchecked.1
  have hbLower := hchecked.2
  have hchecked := hchecked.1
  have hdeltaUpper := hchecked.2
  have hchecked := hchecked.1
  have hdeltaLower := hchecked.2
  have hchecked := hchecked.1
  have hcLower := hchecked.1
  have hcUpper := hchecked.2
  exact {
    c_bounds := ⟨hcLower, hcUpper⟩
    delta_bounds := ⟨hdeltaLower, hdeltaUpper⟩
    b_bounds := ⟨hbLower, hbUpper⟩
    d_bounds := ⟨hdLower, hdUpper⟩
    residual_bounds := ⟨hresidualLower, hresidualUpper⟩
    lower_vertex := hlowerVertex
    upper_vertex := hupperVertex
    proper_at_cut := hproper
    lower_length := hlowerLength
    upper_length := hupperLength
    lower_shift := hlowerShift
    upper_shift := hupperShift
    whole_bad := hwholeBad
    lower_extremal := hextremal
    sole := hsole
    current_good := hcurrentGood
    successor_good := hsuccessorGood
    diagonal := hdiagonal
  }

/-- A false current-cut good-edge Boolean is the intrinsic whole-rail
failure assertion. -/
private theorem valueFiveFailedProperRailAt_of_goodAtB_false
    (context : ValueFiveConcreteContext)
    (hlower : context.parameters.parent.IsVertex context.lowerTerminal)
    (hupper : context.parameters.parent.IsVertex
      (context.parameters.liftUpper context.upperTerminal))
    (hproper : IsSeparatingProperRailCut context.parameters.cut
      context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal))
    (hfalse :
      valueFiveGoodAtB context context.parameters.c = false) :
    FailedProperRailAt context.parameters.cut context.lowerTerminal
      (context.parameters.liftUpper context.upperTerminal) := by
  intro lowerInterface upperInterface hedge
  by_cases hlowerRejected :
      context.parameters.cut.lowerLayer.ECSRejected
        context.lowerTerminal lowerInterface
  · exact Or.inl hlowerRejected
  · right
    by_contra hupperRejected
    have hgood : HasGoodRailEdgeAt context.parameters.cut
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) :=
      ⟨lowerInterface, upperInterface, hedge, hlowerRejected,
        hupperRejected⟩
    have htrue := (valueFiveGoodAtB_eq_true_iff context
      context.parameters.c hlower hupper).2
      ⟨context.parameters.cut, by
          simp [ValueFiveParameters.cut, directValueFiveRepresentativeCut],
        by simp [ValueFiveParameters.cut, directValueFiveRepresentativeCut],
        hproper, hgood⟩
    rw [hfalse] at htrue
    contradiction

/-- The successor Boolean is exactly `HasGoodImmediateSuccessor` for the
displayed representative cut. -/
private theorem valueFiveSuccessorGood_iff
    (context : ValueFiveConcreteContext)
    (hlower : context.parameters.parent.IsVertex context.lowerTerminal)
    (hupper : context.parameters.parent.IsVertex
      (context.parameters.liftUpper context.upperTerminal)) :
    valueFiveGoodAtB context (context.parameters.c + 1) = true ↔
      HasGoodImmediateSuccessor context.parameters.cut context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) := by
  rw [valueFiveGoodAtB_eq_true_iff context
    (context.parameters.c + 1) hlower hupper]
  constructor
  · rintro ⟨rescued, hcoordinate, hcut, hproper, hgood⟩
    exact ⟨rescued, ⟨by
      simpa [ValueFiveParameters.cut,
        directValueFiveRepresentativeCut] using hcoordinate, by
      simpa [ValueFiveParameters.cut,
        directValueFiveRepresentativeCut] using hcut⟩, hproper, hgood⟩
  · rintro ⟨rescued, himmediate, hproper, hgood⟩
    exact ⟨rescued, by
      simpa [ValueFiveParameters.cut,
        directValueFiveRepresentativeCut] using himmediate.1, by
      simpa [ValueFiveParameters.cut,
        directValueFiveRepresentativeCut] using himmediate.2,
      hproper, hgood⟩

private structure DirectSaturationCellSemanticFacts
    (cell : DirectSaturationCell) : Prop where
  positive : cell.context.parameters.parent.PositiveCapacities
  proper : cell.context.parameters.parent.ProperRank
  dimension : cell.context.parameters.parent.dimension = 3
  failed :
    FailedProperRailAt cell.context.parameters.cut
      cell.context.lowerTerminal
      (cell.context.parameters.liftUpper cell.context.upperTerminal)
  whole_bad :
    (cell.context.parameters.parent.BadStar cell.context.lowerTerminal
      (cell.context.parameters.liftUpper cell.context.upperTerminal) ↔
        cell.wholeBad = true)
  lower_extremal :
    IsLowerExtremalSeparatingProperRailCut cell.context.parameters.cut
      cell.context.lowerTerminal
      (cell.context.parameters.liftUpper cell.context.upperTerminal)
  sole :
    (IsSoleSeparatingProperRailCut cell.context.parameters.cut
      cell.context.lowerTerminal
      (cell.context.parameters.liftUpper cell.context.upperTerminal) ↔
        cell.sole = true)
  adjacent :
    (HasGoodImmediateSuccessor cell.context.parameters.cut
      cell.context.lowerTerminal
      (cell.context.parameters.liftUpper cell.context.upperTerminal) ↔
        cell.adjacent = true)
  diagonal :
    (ThinProperRailNormalizedDiagonalNormalForm
      cell.context.parameters.parent cell.context.lowerTerminal
      (cell.context.parameters.liftUpper cell.context.upperTerminal) ↔
        cell.diagonal = true)

private theorem ValueFiveParameters.positive
    (parameters : ValueFiveParameters)
    (hc : 1 ≤ parameters.c) (hdelta : 1 ≤ parameters.delta)
    (hb : 1 ≤ parameters.b) (hd : 1 ≤ parameters.d) :
    parameters.parent.PositiveCapacities := by
  intro coordinate
  have hcoordinate : coordinate.val < 3 := by
    simpa [ValueFiveParameters.parent, directValueFiveRepresentative,
      dimension] using coordinate.isLt
  interval_cases hvalue : coordinate.val <;>
    simp [ValueFiveParameters.parent, directValueFiveRepresentative,
      capacity, hvalue] <;> omega

private theorem ValueFiveParameters.proper
    (parameters : ValueFiveParameters)
    (hc : 1 ≤ parameters.c)
    (hresidual : 2 ≤ parameters.residualRank ∧
      parameters.residualRank < parameters.b + parameters.d) :
    parameters.parent.ProperRank := by
  simp [ProperRank, totalCapacity, ValueFiveParameters.parent,
    directValueFiveRepresentative]
  omega

private theorem directSaturationCell_semanticFacts
    (cell : DirectSaturationCell) :
    DirectSaturationCellSemanticFacts cell := by
  let context := cell.context
  have hfacts := directSaturationCell_facts cell
  have hcut : context.parameters.c <
      context.parameters.parent.capacity 0 := by
    simp [context, DirectSaturationCell.context,
      ValueFiveParameters.parent, directValueFiveRepresentative, capacity]
    omega
  have hproperAtCut :
      IsSeparatingProperRailCut context.parameters.cut context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) :=
    (valueFiveSeparatingProperAtB_eq_true_iff context.parameters
      context.lowerTerminal
      (context.parameters.liftUpper context.upperTerminal)
      context.parameters.c hcut hfacts.lower_vertex
      hfacts.upper_vertex).1 hfacts.proper_at_cut
  have hdimension : context.parameters.parent.dimension = 3 := by
    simp [context, DirectSaturationCell.context,
      ValueFiveParameters.parent, directValueFiveRepresentative, dimension]
  have hpositive : context.parameters.parent.PositiveCapacities :=
    context.parameters.positive hfacts.c_bounds.1 hfacts.delta_bounds.1
      hfacts.b_bounds.1 hfacts.d_bounds.1
  have hproper : context.parameters.parent.ProperRank :=
    context.parameters.proper hfacts.c_bounds.1 hfacts.residual_bounds
  refine {
    positive := hpositive
    proper := hproper
    dimension := hdimension
    failed := valueFiveFailedProperRailAt_of_goodAtB_false context
      hfacts.lower_vertex hfacts.upper_vertex hproperAtCut
      hfacts.current_good
    whole_bad := ?_
    lower_extremal :=
      (valueFiveLowerExtremalB_eq_true_iff context hfacts.lower_vertex
        hfacts.upper_vertex hproperAtCut).1 hfacts.lower_extremal
    sole := ?_
    adjacent := ?_
    diagonal := ?_
  }
  · calc
      context.parameters.parent.BadStar context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal) ↔
        valueFiveBadStarB context.parameters.parent
          (valueFiveProfiles context.parameters.parent)
          context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal) = true :=
        (valueFiveBadStarB_eq_true_iff context.parameters.parent
          context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal)
          hdimension hfacts.lower_vertex hfacts.upper_vertex).symm
      _ ↔ cell.wholeBad = true := by rw [hfacts.whole_bad]
  · calc
      IsSoleSeparatingProperRailCut context.parameters.cut
          context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal) ↔
        valueFiveSoleB context = true :=
        (valueFiveSoleB_eq_true_iff context hfacts.lower_vertex
          hfacts.upper_vertex).symm
      _ ↔ cell.sole = true := by rw [hfacts.sole]
  · calc
      HasGoodImmediateSuccessor context.parameters.cut context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal) ↔
        valueFiveGoodAtB context (context.parameters.c + 1) = true :=
        (valueFiveSuccessorGood_iff context hfacts.lower_vertex
          hfacts.upper_vertex).symm
      _ ↔ cell.adjacent = true := by rw [hfacts.successor_good]
  · calc
      ThinProperRailNormalizedDiagonalNormalForm context.parameters.parent
          context.lowerTerminal
          (context.parameters.liftUpper context.upperTerminal) ↔
        valueFiveNormalizedDiagonalB context = true :=
        (valueFiveNormalizedDiagonalB_eq_true_iff context).symm
      _ ↔ cell.diagonal = true := by rw [hfacts.diagonal]

/-- The sharp lower-position theorem is attained by the `00a` source. -/
theorem directLowerTerminal_splitPosition_concrete :
    1 - 1 ≤
        (directValueFiveRepresentative 1 1 1 2 2).coordinate [1, 1, 1] 0 ∧
      (directValueFiveRepresentative 1 1 1 2 2).coordinate [1, 1, 1] 0 ≤ 1 := by
  have hsemantic :=
    directSaturationCell_semanticFacts DirectSaturationCell.zeroZeroA
  exact directLowerTerminal_splitPosition 1 1 1 2 2 [1, 1, 1] [2, 0, 1]
    (by omega) (by omega) (by omega)
    (by
      simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
        DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
        ValueFiveParameters.parent, ValueFiveParameters.cut,
        ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
        directValueFiveRepresentative, replaceAt] using
          hsemantic.lower_extremal.1)
    (by
      simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
        DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
        ValueFiveParameters.parent, ValueFiveParameters.cut,
        ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
        directValueFiveRepresentative, replaceAt] using
          hsemantic.lower_extremal)

/-- The upper-side-hit theorem is nonvacuous on the same covered `00a`
source. -/
theorem directUpperSideHit_concrete :
    let layer := directValueFiveRepresentative 1 1 1 2 2
    let cut := directValueFiveRepresentativeCut 1 1 1 2 2
    ∃ upper : Fin (layer.rowLength .view012 (cut.cut + 1)),
      cut.upperLayer.ECSRejected
        (cut.translateUpper (layer.canonicalRowVertex (cut.cut + 1) upper))
        (cut.translateUpper [2, 0, 1]) := by
  have hsemantic :=
    directSaturationCell_semanticFacts DirectSaturationCell.zeroZeroA
  simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
    DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
    ValueFiveParameters.parent, ValueFiveParameters.cut,
    ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
    directValueFiveRepresentative, replaceAt] using
    (directUpperSideHit
      (DirectSaturationCell.zeroZeroA.context.parameters.parent)
      (DirectSaturationCell.zeroZeroA.context.parameters.cut)
      DirectSaturationCell.zeroZeroA.context.lowerTerminal
      (DirectSaturationCell.zeroZeroA.context.parameters.liftUpper
        DirectSaturationCell.zeroZeroA.context.upperTerminal)
      hsemantic.positive hsemantic.proper hsemantic.dimension
      (by
        simp [DirectSaturationCell.context, DirectSaturationCell.parameters,
          ValueFiveParameters.cut, directValueFiveRepresentativeCut])
      hsemantic.lower_extremal hsemantic.failed)

/-- The signed coarse upper-position bound is attained on the same nonempty
covered source domain. -/
theorem directUpperTerminal_coarsePosition_concrete :
    let layer := directValueFiveRepresentative 1 1 1 2 2
    let cut := directValueFiveRepresentativeCut 1 1 1 2 2
    let upperTerminal : Vertex := [2, 0, 1]
    let beta :=
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0
    let j : Int :=
      (layer.coordinate upperTerminal 1 : Int) -
        (layer.columnLower .view012 (cut.cut + 1) : Int)
    beta ≤ 9 ∧
      -(beta : Int) ≤ j ∧
      j ≤ (layer.rowLength .view012 (cut.cut + 1) : Int) - 1 := by
  have hsemantic :=
    directSaturationCell_semanticFacts DirectSaturationCell.zeroZeroA
  simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
    DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
    ValueFiveParameters.parent, ValueFiveParameters.cut,
    ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
    directValueFiveRepresentative, replaceAt] using
    (directUpperTerminal_coarsePosition
      (DirectSaturationCell.zeroZeroA.context.parameters.parent)
      (DirectSaturationCell.zeroZeroA.context.parameters.cut)
      DirectSaturationCell.zeroZeroA.context.lowerTerminal
      (DirectSaturationCell.zeroZeroA.context.parameters.liftUpper
        DirectSaturationCell.zeroZeroA.context.upperTerminal)
      hsemantic.positive hsemantic.proper hsemantic.dimension
      (by
        simp [DirectSaturationCell.context, DirectSaturationCell.parameters,
          ValueFiveParameters.cut, directValueFiveRepresentativeCut])
      hsemantic.lower_extremal hsemantic.failed)

/-- The first exact Lemma-P orientation is nonvacuous on its checked `00a`
representative. -/
theorem directPositionCase_zeroZeroA_concrete :
    let layer := directValueFiveRepresentative 1 1 1 2 2
    let cut := directValueFiveRepresentativeCut 1 1 1 2 2
    ∃ lowerIndex : Fin (layer.rowLength .view012 cut.cut),
      ∃ upperIndex : Fin (layer.rowLength .view012 (cut.cut + 1)),
        lowerIndex.val = 1 ∧ upperIndex.val = 0 ∧
        [1, 1, 1] = layer.canonicalRowVertex cut.cut lowerIndex ∧
        [2, 0, 1] =
          layer.canonicalRowVertex (cut.cut + 1) upperIndex := by
  have hsemantic :=
    directSaturationCell_semanticFacts DirectSaturationCell.zeroZeroA
  apply directPositionCase_zeroZeroA
  · exact hsemantic.positive
  · exact hsemantic.proper
  · exact hsemantic.dimension
  · rfl
  · simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
      DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
      ValueFiveParameters.parent, ValueFiveParameters.cut,
      ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, replaceAt] using hsemantic.lower_extremal
  · simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
      DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
      ValueFiveParameters.parent, ValueFiveParameters.cut,
      ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, replaceAt] using hsemantic.failed
  · decide
  · decide
  · decide

/-- Exact semantic data that the all-order source analysis must retain when
it maps an arbitrary parent into one of the sixteen cells. -/
structure DirectSaturationCellMatches
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (cell : DirectSaturationCell) : Prop where
  rail_shape :
    SameThinRailShape cut cell.context.parameters.cut
  whole_bad :
    (layer.BadStar lowerTerminal upperTerminal ↔ cell.wholeBad = true)
  sole :
    (IsSoleSeparatingProperRailCut cut lowerTerminal upperTerminal ↔
      cell.sole = true)
  adjacent :
    (HasGoodImmediateSuccessor cut lowerTerminal upperTerminal ↔
      cell.adjacent = true)
  diagonal :
    (ThinProperRailNormalizedDiagonalNormalForm
      layer lowerTerminal upperTerminal ↔ cell.diagonal = true)

/-- Once source resolution has selected a cell, every field of
`ThinRailSaturationWitness` is filled from the checked representative. -/
private theorem thinRailSaturationWitness_of_cell
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (cell : DirectSaturationCell)
    (hmatch :
      DirectSaturationCellMatches cut lowerTerminal upperTerminal cell)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal) :
    Nonempty (ThinRailSaturationWitness cut lowerTerminal upperTerminal) := by
  let context := cell.context
  have hfacts := directSaturationCell_facts cell
  have hsemantic := directSaturationCell_semanticFacts cell
  refine ⟨{
    representative := context.parameters.parent
    representativeLowerTerminal := context.lowerTerminal
    representativeUpperTerminal :=
      context.parameters.liftUpper context.upperTerminal
    representativeCut := context.parameters.cut
    c := context.parameters.c
    delta := context.parameters.delta
    b := context.parameters.b
    d := context.parameters.d
    residualRank := context.parameters.residualRank
    representative_eq := by
      rfl
    representative_cut_coordinate := by
      simp [ValueFiveParameters.cut, directValueFiveRepresentativeCut]
    representative_cut_value := by
      simp [ValueFiveParameters.cut, directValueFiveRepresentativeCut]
    c_bounds := hfacts.c_bounds
    delta_bounds := hfacts.delta_bounds
    b_bounds := hfacts.b_bounds
    d_bounds := hfacts.d_bounds
    residualRank_bounds := hfacts.residual_bounds
    representative_positive := hsemantic.positive
    representative_proper := hsemantic.proper
    representative_dimension := hsemantic.dimension
    rail_shape := hmatch.rail_shape
    failure := iff_of_true hfailed hsemantic.failed
    badStar := hmatch.whole_bad.trans hsemantic.whole_bad.symm
    lower_extremal := iff_of_true hextremal hsemantic.lower_extremal
    sole := hmatch.sole.trans hsemantic.sole.symm
    adjacent_good := hmatch.adjacent.trans hsemantic.adjacent.symm
    diagonal := hmatch.diagonal.trans hsemantic.diagonal.symm
  }⟩

/-- Exact all-order obligation left after the finite representative and
preservation fields have been discharged.  Its output is semantic: the
private cell tag is accompanied by every intrinsic fact that is transported
to the checked representative. -/
def DirectSaturationCellResolutionStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ lowerTerminal upperTerminal : Vertex,
    ∀ cut : LayerCut layer,
      layer.PositiveCapacities →
      layer.ProperRank →
      layer.dimension = 3 →
      cut.coordinate = 0 →
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal →
      FailedProperRailAt cut lowerTerminal upperTerminal →
      ∃ cell : DirectSaturationCell,
        DirectSaturationCellMatches
          cut lowerTerminal upperTerminal cell

/-- Source resolution is the only remaining premise of saturation
preservation: all representative and preservation fields are supplied by
`thinRailSaturationWitness_of_cell`. -/
theorem directThinRailSaturation_preservation_of_cellResolution
    (hresolution : DirectSaturationCellResolutionStatement) :
    DirectThinRailSaturationStatement := by
  intro layer lowerTerminal upperTerminal cut hpositive hproper hdimension
    hcoordinate hextremal hfailed
  obtain ⟨cell, hmatch⟩ :=
    hresolution layer lowerTerminal upperTerminal cut hpositive hproper
      hdimension hcoordinate hextremal hfailed
  exact thinRailSaturationWitness_of_cell cut lowerTerminal upperTerminal
    cell hmatch hextremal hfailed

/-- Intrinsic per-context conclusion reflected from the Boolean certificate. -/
private def ValueFiveContextOutcome
    (context : ValueFiveConcreteContext) : Prop :=
  ¬ context.parameters.parent.BadStar context.lowerTerminal
      (context.parameters.liftUpper context.upperTerminal) →
  IsLowerExtremalSeparatingProperRailCut context.parameters.cut
      context.lowerTerminal
      (context.parameters.liftUpper context.upperTerminal) →
  ((¬ IsSoleSeparatingProperRailCut context.parameters.cut
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal)) →
      HasGoodImmediateSuccessor context.parameters.cut
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal)) ∧
    (IsSoleSeparatingProperRailCut context.parameters.cut
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) →
      ThinProperRailNormalizedDiagonalNormalForm context.parameters.parent
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal))

/-- Semantic reflection: a true row/outcome Boolean yields the intrinsic
BadStar/adjacent/diagonal conclusion. -/
private theorem valueFiveConcreteOutcomeB_sound
    (context : ValueFiveConcreteContext)
    (hlower : context.parameters.parent.IsVertex context.lowerTerminal)
    (hupper : context.parameters.parent.IsVertex
      (context.parameters.liftUpper context.upperTerminal))
    (hchecked : valueFiveConcreteOutcomeB context = true) :
    ValueFiveContextOutcome context := by
  intro hnotBad hextremal
  have hdimension : context.parameters.parent.dimension = 3 := by
    simp [ValueFiveParameters.parent, directValueFiveRepresentative,
      dimension]
  have hbadFalse : valueFiveBadStarB context.parameters.parent
      (valueFiveProfiles context.parameters.parent) context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hbad
    exact hnotBad
      ((valueFiveBadStarB_eq_true_iff context.parameters.parent
        context.lowerTerminal
        (context.parameters.liftUpper context.upperTerminal) hdimension
        hlower hupper).1 hbad)
  have hextremalB :=
    valueFiveLowerExtremalB_eq_true_of_extremal context hlower hupper
      hextremal
  unfold valueFiveConcreteOutcomeB at hchecked
  cases hrow : valueFiveMatchingRow context with
  | none =>
      simp [hrow] at hchecked
  | some row =>
      rw [hrow] at hchecked
      dsimp only at hchecked
      by_cases hblocked : row.outcome = .blocked
      · simp [hblocked, hbadFalse] at hchecked
      · simp [hblocked, hbadFalse, hextremalB] at hchecked
        constructor
        · intro hnotSole
          have hsoleFalse : valueFiveSoleB context = false := by
            apply Bool.eq_false_of_not_eq_true
            intro hsoleB
            exact hnotSole
              ((valueFiveSoleB_eq_true_iff context hlower hupper).1 hsoleB)
          have hgoodB :
              valueFiveGoodAtB context (context.parameters.c + 1) = true := by
            simpa [hsoleFalse] using hchecked
          rcases valueFiveGoodAtB_sound context
              (context.parameters.c + 1) hlower hupper hgoodB with
            ⟨rescued, hcoordinate, hcut, hproper, hgood⟩
          refine ⟨rescued, ⟨?_, ?_⟩, hproper, hgood⟩
          · simpa [ValueFiveParameters.cut,
              directValueFiveRepresentativeCut] using hcoordinate
          · simpa [ValueFiveParameters.cut,
              directValueFiveRepresentativeCut] using hcut
        · intro hsole
          have hsoleB :=
            (valueFiveSoleB_eq_true_iff context hlower hupper).2 hsole
          have hdiagonalB :
              valueFiveNormalizedDiagonalB context = true := by
            simpa [hsoleB] using hchecked
          exact valueFiveNormalizedDiagonalB_sound context hdiagonalB

/-! ## Intrinsic O3 boundary -/

/-- The semantic statement to be discharged by decoding the private
Appendix-A certificate on the value-five domain. -/
def ValueFiveThinRailOutcomeStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ lowerTerminal upperTerminal : Vertex,
    ∀ cut : LayerCut layer,
    ∀ c delta b d residualRank : Nat,
      layer =
        ({ capacities := [c + 1 + delta, b, d],
            rank := c + residualRank } :
          BoundedCompositionLayer) →
      cut.coordinate = 0 →
      cut.cut = c →
      (1 ≤ c ∧ c ≤ 5) →
      (1 ≤ delta ∧ delta ≤ 5) →
      (1 ≤ b ∧ b ≤ 5) →
      (1 ≤ d ∧ d ≤ 5) →
      (2 ≤ residualRank ∧ residualRank < b + d) →
      layer.PositiveCapacities →
      layer.ProperRank →
      layer.dimension = 3 →
      ¬ layer.BadStar lowerTerminal upperTerminal →
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal →
      FailedProperRailAt cut lowerTerminal upperTerminal →
      ((¬ IsSoleSeparatingProperRailCut
          cut lowerTerminal upperTerminal) →
        HasGoodImmediateSuccessor cut lowerTerminal upperTerminal) ∧
      (IsSoleSeparatingProperRailCut cut lowerTerminal upperTerminal →
        ThinProperRailNormalizedDiagonalNormalForm
          layer lowerTerminal upperTerminal)

/-- The arbitrary intrinsic value-five context is one of the covered cached
contexts, so the finite certificate and its soundness reflection apply. -/
theorem valueFiveThinRailOutcome : ValueFiveThinRailOutcomeStatement := by
  intro layer lowerTerminal upperTerminal cut c delta b d residualRank hlayer
    hcoordinate hcut hc hdelta hb hd hresidual hpositive hproper hdimension
    hnotBad hextremal hfailed
  subst layer
  let parameters : ValueFiveParameters :=
    { c, delta, b, d, residualRank }
  have hcutEq : cut = parameters.cut := by
    cases cut with
    | mk coordinate hcoordinateBound cutValue hcutBound =>
        simp only at hcoordinate hcut
        subst coordinate
        subst cutValue
        rfl
  subst cut
  let context : ValueFiveConcreteContext :=
    { parameters := parameters
      lowerTerminal := lowerTerminal
      upperTerminal := parameters.cut.translateUpper upperTerminal }
  have hseparates :
      parameters.cut.Separates lowerTerminal upperTerminal := by
    simpa [parameters, ValueFiveParameters.parent,
      directValueFiveRepresentative] using hextremal.1.1
  have hcontextMem : context ∈ valueFiveConcreteContexts := by
    simpa [context] using
      valueFiveContext_mem_concreteContexts parameters
        (by simpa [parameters] using hc)
        (by simpa [parameters] using hdelta)
        (by simpa [parameters] using hb)
        (by simpa [parameters] using hd)
        (by simpa [parameters] using hresidual)
        lowerTerminal upperTerminal hseparates
        (by
          simpa [parameters, ValueFiveParameters.parent,
            directValueFiveRepresentative] using hfailed)
  rcases Array.mem_iff_getElem.mp hcontextMem with
    ⟨contextIndex, hcontextIndex, hcontextGet⟩
  have hcontextChecked :=
    (Array.all_eq_true.mp valueFiveConcreteOutcome_checked.1)
      contextIndex hcontextIndex
  rw [hcontextGet] at hcontextChecked
  have hlift :
      parameters.liftUpper
          (parameters.cut.translateUpper upperTerminal) =
        upperTerminal := by
    have hlength := parameters.parent.isVertex_length upperTerminal
      (by
        simpa [parameters, ValueFiveParameters.parent,
          directValueFiveRepresentative] using hseparates.2.1)
    have hinverse := parameters.cut.liftUpper_translateUpper upperTerminal
      hlength hseparates.2.2
    simpa [ValueFiveParameters.liftUpper, ValueFiveParameters.cut,
      directValueFiveRepresentativeCut, LayerCut.liftUpper] using hinverse
  have hlowerVertex :
      context.parameters.parent.IsVertex context.lowerTerminal := by
    simpa [context, parameters, ValueFiveParameters.parent,
      directValueFiveRepresentative] using hseparates.1.1
  have hupperVertex :
      context.parameters.parent.IsVertex
        (context.parameters.liftUpper context.upperTerminal) := by
    change parameters.parent.IsVertex
      (parameters.liftUpper
        (parameters.cut.translateUpper upperTerminal))
    rw [hlift]
    exact hseparates.2.1
  have houtcome := valueFiveConcreteOutcomeB_sound context
    hlowerVertex hupperVertex hcontextChecked
  have houtcome' := houtcome
    (by
      change ¬ parameters.parent.BadStar lowerTerminal
        (parameters.liftUpper
          (parameters.cut.translateUpper upperTerminal))
      rw [hlift]
      simpa [parameters, ValueFiveParameters.parent,
        directValueFiveRepresentative] using hnotBad)
    (by
      change IsLowerExtremalSeparatingProperRailCut parameters.cut
        lowerTerminal
          (parameters.liftUpper
            (parameters.cut.translateUpper upperTerminal))
      rw [hlift]
      exact hextremal)
  constructor
  · intro hnotSole
    have hgood := houtcome'.1 (by
      change ¬ IsSoleSeparatingProperRailCut parameters.cut lowerTerminal
        (parameters.liftUpper
          (parameters.cut.translateUpper upperTerminal))
      rw [hlift]
      exact hnotSole)
    change HasGoodImmediateSuccessor parameters.cut lowerTerminal
      (parameters.liftUpper
        (parameters.cut.translateUpper upperTerminal)) at hgood
    rw [hlift] at hgood
    exact hgood
  · intro hsole
    have hdiagonal := houtcome'.2 (by
      change IsSoleSeparatingProperRailCut parameters.cut lowerTerminal
        (parameters.liftUpper
          (parameters.cut.translateUpper upperTerminal))
      rw [hlift]
      exact hsole)
    change parameters.parent.ThinProperRailNormalizedDiagonalNormalForm
      lowerTerminal
        (parameters.liftUpper
          (parameters.cut.translateUpper upperTerminal)) at hdiagonal
    rw [hlift] at hdiagonal
    simpa [parameters, ValueFiveParameters.parent,
      directValueFiveRepresentative] using hdiagonal

private theorem normalizedDiagonal_symm
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdiagonal :
      ThinProperRailNormalizedDiagonalNormalForm layer left right) :
    ThinProperRailNormalizedDiagonalNormalForm layer right left := by
  rcases hdiagonal with ⟨view, m, hm, hlayer, horientation⟩
  exact ⟨view, m, hm, hlayer, horientation.elim
    (fun h => Or.inr ⟨h.2, h.1⟩)
    (fun h => Or.inl ⟨h.2, h.1⟩)⟩

/-! ## Row-free sole outcome and corrected assembly -/

/-- The sole residual strengthened, under the existing `¬ BadStar`
hypothesis, to return only the normalized diagonal family. -/
def ThinProperRailSoleDiagonalStatement : Prop :=
  ∀ layer : BoundedCompositionLayer, ∀ left right : Vertex,
    layer.PositiveCapacities →
    layer.ProperRank →
    layer.dimension = 3 →
    layer.IsVertex left →
    layer.IsVertex right →
    left ≠ right →
    ¬ layer.BadStar left right →
    layer.ThinSelectionCase left right →
    ∀ lowerTerminal upperTerminal : Vertex, ∀ cut : LayerCut layer,
      ((lowerTerminal = left ∧ upperTerminal = right) ∨
        (lowerTerminal = right ∧ upperTerminal = left)) →
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal →
      IsSoleSeparatingProperRailCut cut lowerTerminal upperTerminal →
      FailedProperRailAt cut lowerTerminal upperTerminal →
      ThinProperRailNormalizedDiagonalNormalForm layer left right

/-- Once the parametric saturation witness is supplied, the finite theorem
transports both outcomes back at the coordinate-zero direct boundary. -/
theorem directThinRailOutcomes_of_saturation
    (hsaturation : DirectThinRailSaturationStatement)
    (hvalueFive : ValueFiveThinRailOutcomeStatement) :
    ∀ layer : BoundedCompositionLayer,
      ∀ lowerTerminal upperTerminal : Vertex,
      ∀ cut : LayerCut layer,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 3 →
        cut.coordinate = 0 →
        ¬ layer.BadStar lowerTerminal upperTerminal →
        IsLowerExtremalSeparatingProperRailCut
          cut lowerTerminal upperTerminal →
        FailedProperRailAt cut lowerTerminal upperTerminal →
        ((¬ IsSoleSeparatingProperRailCut
            cut lowerTerminal upperTerminal) →
          HasGoodImmediateSuccessor cut lowerTerminal upperTerminal) ∧
        (IsSoleSeparatingProperRailCut cut lowerTerminal upperTerminal →
          ThinProperRailNormalizedDiagonalNormalForm
            layer lowerTerminal upperTerminal) := by
  intro layer lowerTerminal upperTerminal cut hpositive hproper hdimension
    hcoordinate hnotBad hextremal hfailed
  rcases hsaturation layer lowerTerminal upperTerminal cut hpositive hproper
      hdimension hcoordinate hextremal hfailed with ⟨witness⟩
  have hrepresentativeNotBad :
      ¬ witness.representative.BadStar
        witness.representativeLowerTerminal
        witness.representativeUpperTerminal := by
    intro hbad
    exact hnotBad (witness.badStar.mpr hbad)
  have hrepresentativeOutcome :=
    hvalueFive witness.representative
      witness.representativeLowerTerminal
      witness.representativeUpperTerminal witness.representativeCut
      witness.c witness.delta witness.b witness.d witness.residualRank
      witness.representative_eq witness.representative_cut_coordinate
      witness.representative_cut_value witness.c_bounds witness.delta_bounds
      witness.b_bounds witness.d_bounds witness.residualRank_bounds
      witness.representative_positive witness.representative_proper
      witness.representative_dimension hrepresentativeNotBad
      (witness.lower_extremal.mp hextremal)
      (witness.failedProperRailAt_iff.mp hfailed)
  constructor
  · intro hnotSole
    have hrepresentativeNotSole :
        ¬ IsSoleSeparatingProperRailCut witness.representativeCut
          witness.representativeLowerTerminal
          witness.representativeUpperTerminal := by
      intro hsole
      exact hnotSole (witness.sole.mpr hsole)
    exact witness.adjacent_good.mpr
      (hrepresentativeOutcome.1 hrepresentativeNotSole)
  · intro hsole
    exact witness.diagonal.mpr
      (hrepresentativeOutcome.2 (witness.sole.mp hsole))

/-! ## Intrinsic coordinate-permutation replay

The direct saturation boundary displays the split coordinate as zero.  The
following private transport package is replayed here from the primitive
permutation lemmas; this module does not import the retired source-class
route. -/

private def directRailSplittingView (coordinate : Nat) : OrderedPlanarView :=
  match coordinate with
  | 0 => .view012
  | 1 => .view102
  | _ => .view201

private theorem directRailSplittingView_fromDisplayedIndex
    (coordinate : Nat) (hcoordinate : coordinate < 3) :
    (directRailSplittingView coordinate).fromDisplayedIndex coordinate = 0 := by
  interval_cases coordinate <;> rfl

private theorem direct_t0_permute_index
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (index : Nat) (hdimension : layer.dimension = 3)
    (hindex : index < 3) :
    (layer.permute view).t0 index =
      layer.t0 (view.toDisplayedIndex index) := by
  simp [t0, permute_totalCapacity layer view hdimension,
    capacity_permute_index layer view index hindex]

private theorem direct_t1_permute_index
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (index : Nat) (hindex : index < 3) :
    (layer.permute view).t1 index =
      layer.t1 (view.toDisplayedIndex index) := by
  simp [t1, capacity_permute_index layer view index hindex]

private theorem direct_isSeparatingProperRailCut_permute
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (view : OrderedPlanarView) (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3)
    (hproper : IsSeparatingProperRailCut cut lowerTerminal upperTerminal) :
    IsSeparatingProperRailCut (cut.permute view hdimension)
      (view.permuteWord lowerTerminal) (view.permuteWord upperTerminal) := by
  have hcoordinate : cut.coordinate < 3 := by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension
  have hdisplayed : view.fromDisplayedIndex cut.coordinate < 3 :=
    view.fromDisplayedIndex_lt_three cut.coordinate hcoordinate
  refine ⟨cut.separates_permuteWord view lowerTerminal upperTerminal
    hdimension hproper.1, ?_, ?_⟩
  · change (layer.permute view).t0
      (view.fromDisplayedIndex cut.coordinate) < cut.cut
    rw [direct_t0_permute_index layer view _ hdimension hdisplayed,
      view.toDisplayedIndex_fromDisplayedIndex cut.coordinate hcoordinate]
    exact hproper.2.1
  · change cut.cut + 1 < (layer.permute view).t1
      (view.fromDisplayedIndex cut.coordinate)
    rw [direct_t1_permute_index layer view _ hdisplayed,
      view.toDisplayedIndex_fromDisplayedIndex cut.coordinate hcoordinate]
    exact hproper.2.2

private theorem direct_isSeparatingProperRailCut_permute_iff
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (view : OrderedPlanarView) (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3)
    (hlower : layer.IsVertex lowerTerminal)
    (hupper : layer.IsVertex upperTerminal) :
    IsSeparatingProperRailCut (cut.permute view hdimension)
        (view.permuteWord lowerTerminal) (view.permuteWord upperTerminal) ↔
      IsSeparatingProperRailCut cut lowerTerminal upperTerminal := by
  constructor
  · intro hproper
    have hcoordinate : cut.coordinate < 3 := by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension
    have hdisplayed : view.fromDisplayedIndex cut.coordinate < 3 :=
      view.fromDisplayedIndex_lt_three cut.coordinate hcoordinate
    refine ⟨⟨⟨hlower, ?_⟩, ⟨hupper, ?_⟩⟩, ?_, ?_⟩
    · have hside := hproper.1.1.2
      change (layer.permute view).coordinate (view.permuteWord lowerTerminal)
        (view.fromDisplayedIndex cut.coordinate) ≤ cut.cut at hside
      rw [coordinate_permuteWord layer view lowerTerminal _ hdisplayed,
        view.toDisplayedIndex_fromDisplayedIndex cut.coordinate hcoordinate]
        at hside
      exact hside
    · have hside := hproper.1.2.2
      change cut.cut < (layer.permute view).coordinate
        (view.permuteWord upperTerminal)
        (view.fromDisplayedIndex cut.coordinate) at hside
      rw [coordinate_permuteWord layer view upperTerminal _ hdisplayed,
        view.toDisplayedIndex_fromDisplayedIndex cut.coordinate hcoordinate]
        at hside
      exact hside
    · have ht0 := hproper.2.1
      change (layer.permute view).t0
        (view.fromDisplayedIndex cut.coordinate) < cut.cut at ht0
      rw [direct_t0_permute_index layer view _ hdimension hdisplayed,
        view.toDisplayedIndex_fromDisplayedIndex cut.coordinate hcoordinate]
        at ht0
      exact ht0
    · have ht1 := hproper.2.2
      change cut.cut + 1 < (layer.permute view).t1
        (view.fromDisplayedIndex cut.coordinate) at ht1
      rw [direct_t1_permute_index layer view _ hdisplayed,
        view.toDisplayedIndex_fromDisplayedIndex cut.coordinate hcoordinate]
        at ht1
      exact ht1
  · exact direct_isSeparatingProperRailCut_permute cut view lowerTerminal
      upperTerminal hdimension

private theorem direct_hasGoodRailEdgeAt_permute
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (view : OrderedPlanarView) (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3)
    (hseparates : cut.Separates lowerTerminal upperTerminal)
    (hgood : HasGoodRailEdgeAt cut lowerTerminal upperTerminal) :
    HasGoodRailEdgeAt (cut.permute view hdimension)
      (view.permuteWord lowerTerminal) (view.permuteWord upperTerminal) := by
  rcases hgood with
    ⟨lowerInterface, upperInterface, hedge, hlowerGood, hupperGood⟩
  have hlowerInterface : layer.IsVertex lowerInterface := hedge.1.1
  have hupperInterface : layer.IsVertex upperInterface := hedge.1.2.1
  refine ⟨view.permuteWord lowerInterface, view.permuteWord upperInterface,
    cut.crossingEdge_permuteWord view lowerInterface upperInterface
      hdimension hedge, ?_, ?_⟩
  · rw [← cut.permute_lowerLayer view hdimension]
    exact (not_congr (ecsRejected_permuteWord_iff cut.lowerLayer view
      lowerTerminal lowerInterface (cut.lowerLayer_dimension.trans hdimension)
      (cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hseparates.1)
      (cut.lowerLayer_isVertex_of_onLowerSide lowerInterface
        ⟨hlowerInterface, by rw [hedge.2.1]⟩))).2 hlowerGood
  · rw [← cut.permute_upperLayer view hdimension,
      ← cut.permuteWord_translateUpper view hdimension upperInterface
        ((layer.isVertex_length upperInterface hupperInterface).trans hdimension),
      ← cut.permuteWord_translateUpper view hdimension upperTerminal
        ((layer.isVertex_length upperTerminal hseparates.2.1).trans hdimension)]
    exact (not_congr (ecsRejected_permuteWord_iff cut.upperLayer view
      (cut.translateUpper upperInterface) (cut.translateUpper upperTerminal)
      (cut.upperLayer_dimension.trans hdimension)
      (cut.upperLayer_isVertex_translateUpper upperInterface
        ⟨hupperInterface, by rw [hedge.2.2]; omega⟩)
      (cut.upperLayer_isVertex_translateUpper upperTerminal
        hseparates.2))).2 hupperGood

private theorem direct_hasGoodRailEdgeAt_permute_iff
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (view : OrderedPlanarView) (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3)
    (hseparates : cut.Separates lowerTerminal upperTerminal) :
    HasGoodRailEdgeAt (cut.permute view hdimension)
        (view.permuteWord lowerTerminal) (view.permuteWord upperTerminal) ↔
      HasGoodRailEdgeAt cut lowerTerminal upperTerminal := by
  constructor
  · rintro ⟨lowerInterface, upperInterface, hedge,
      hlowerGood, hupperGood⟩
    have hlowerLength : lowerInterface.length = 3 :=
      (layer.permute view).isVertex_length lowerInterface hedge.1.1
    have hupperLength : upperInterface.length = 3 :=
      (layer.permute view).isVertex_length upperInterface hedge.1.2.1
    let sourceLower := view.restoreWord lowerInterface
    let sourceUpper := view.restoreWord upperInterface
    have hlowerPermute : view.permuteWord sourceLower = lowerInterface :=
      view.permuteWord_restoreWord lowerInterface hlowerLength
    have hupperPermute : view.permuteWord sourceUpper = upperInterface :=
      view.permuteWord_restoreWord upperInterface hupperLength
    have hlowerVertex : layer.IsVertex sourceLower :=
      isVertex_restoreWord layer view lowerInterface hdimension hedge.1.1
    have hupperVertex : layer.IsVertex sourceUpper :=
      isVertex_restoreWord layer view upperInterface hdimension hedge.1.2.1
    have hcoordinate : cut.coordinate < 3 := by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension
    have hdisplayed : view.fromDisplayedIndex cut.coordinate < 3 :=
      view.fromDisplayedIndex_lt_three cut.coordinate hcoordinate
    have hedgeSource : cut.CrossingEdge sourceLower sourceUpper := by
      refine ⟨?_, ?_, ?_⟩
      · exact (adjacent_permuteWord_iff layer view sourceLower sourceUpper
          hdimension
          ((layer.isVertex_length sourceLower hlowerVertex).trans hdimension)
          ((layer.isVertex_length sourceUpper hupperVertex).trans hdimension)).1
          (by simpa [hlowerPermute, hupperPermute] using hedge.1)
      · have hcut := hedge.2.1
        change (layer.permute view).coordinate lowerInterface
          (view.fromDisplayedIndex cut.coordinate) = cut.cut at hcut
        rw [← hlowerPermute,
          coordinate_permuteWord layer view sourceLower _ hdisplayed,
          view.toDisplayedIndex_fromDisplayedIndex cut.coordinate hcoordinate]
          at hcut
        exact hcut
      · have hcut := hedge.2.2
        change (layer.permute view).coordinate upperInterface
          (view.fromDisplayedIndex cut.coordinate) = cut.cut + 1 at hcut
        rw [← hupperPermute,
          coordinate_permuteWord layer view sourceUpper _ hdisplayed,
          view.toDisplayedIndex_fromDisplayedIndex cut.coordinate hcoordinate]
          at hcut
        exact hcut
    refine ⟨sourceLower, sourceUpper, hedgeSource, ?_, ?_⟩
    · have hlowerGood' : ¬ (cut.lowerLayer.permute view).ECSRejected
          (view.permuteWord lowerTerminal) (view.permuteWord sourceLower) := by
        rw [cut.permute_lowerLayer view hdimension, hlowerPermute]
        exact hlowerGood
      exact (not_congr (ecsRejected_permuteWord_iff cut.lowerLayer view
        lowerTerminal sourceLower (cut.lowerLayer_dimension.trans hdimension)
        (cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hseparates.1)
        (cut.lowerLayer_isVertex_of_onLowerSide sourceLower
          ⟨hlowerVertex, by rw [hedgeSource.2.1]⟩))).1 hlowerGood'
    · have hsourceUpperLength :=
        (layer.isVertex_length sourceUpper hupperVertex).trans hdimension
      have hupperTerminalLength :=
        (layer.isVertex_length upperTerminal hseparates.2.1).trans hdimension
      have hupperGood' : ¬ (cut.upperLayer.permute view).ECSRejected
          (view.permuteWord (cut.translateUpper sourceUpper))
          (view.permuteWord (cut.translateUpper upperTerminal)) := by
        rw [cut.permute_upperLayer view hdimension,
          cut.permuteWord_translateUpper view hdimension sourceUpper
            hsourceUpperLength,
          cut.permuteWord_translateUpper view hdimension upperTerminal
            hupperTerminalLength,
          hupperPermute]
        exact hupperGood
      exact (not_congr (ecsRejected_permuteWord_iff cut.upperLayer view
        (cut.translateUpper sourceUpper) (cut.translateUpper upperTerminal)
        (cut.upperLayer_dimension.trans hdimension)
        (cut.upperLayer_isVertex_translateUpper sourceUpper
          ⟨hupperVertex, by rw [hedgeSource.2.2]; omega⟩)
        (cut.upperLayer_isVertex_translateUpper upperTerminal
          hseparates.2))).1 hupperGood'
  · exact direct_hasGoodRailEdgeAt_permute cut view lowerTerminal upperTerminal
      hdimension hseparates

private theorem direct_failedProperRailAt_iff_not_hasGoodRailEdgeAt
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex) :
    FailedProperRailAt cut lowerTerminal upperTerminal ↔
      ¬ HasGoodRailEdgeAt cut lowerTerminal upperTerminal := by
  constructor
  · intro hfailed hgood
    rcases hgood with
      ⟨lowerInterface, upperInterface, hedge, hlowerGood, hupperGood⟩
    exact (hfailed lowerInterface upperInterface hedge).elim
      hlowerGood hupperGood
  · intro hnotGood lowerInterface upperInterface hedge
    by_cases hlower :
        cut.lowerLayer.ECSRejected lowerTerminal lowerInterface
    · exact Or.inl hlower
    · by_cases hupper : cut.upperLayer.ECSRejected
          (cut.translateUpper upperInterface)
          (cut.translateUpper upperTerminal)
      · exact Or.inr hupper
      · exact False.elim
          (hnotGood ⟨lowerInterface, upperInterface, hedge, hlower, hupper⟩)

private theorem direct_failedProperRailAt_permute_iff
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (view : OrderedPlanarView) (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3)
    (hseparates : cut.Separates lowerTerminal upperTerminal) :
    FailedProperRailAt (cut.permute view hdimension)
        (view.permuteWord lowerTerminal) (view.permuteWord upperTerminal) ↔
      FailedProperRailAt cut lowerTerminal upperTerminal := by
  rw [direct_failedProperRailAt_iff_not_hasGoodRailEdgeAt,
    direct_failedProperRailAt_iff_not_hasGoodRailEdgeAt]
  exact not_congr (direct_hasGoodRailEdgeAt_permute_iff cut view
    lowerTerminal upperTerminal hdimension hseparates)

private def directRestorePermutedRailCut
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3)
    (current : LayerCut (layer.permute view)) : LayerCut layer where
  coordinate := view.toDisplayedIndex current.coordinate
  coordinate_lt_dimension := by
    have hcurrent : current.coordinate < 3 := by
      simpa using current.coordinate_lt_dimension
    rw [hdimension]
    exact view.toDisplayedIndex_lt_three current.coordinate hcurrent
  cut := current.cut
  cut_lt_capacity := by
    have hcurrent : current.coordinate < 3 := by
      simpa using current.coordinate_lt_dimension
    rw [← capacity_permute_index layer view current.coordinate hcurrent]
    exact current.cut_lt_capacity

private theorem direct_permute_restorePermutedRailCut
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3)
    (current : LayerCut (layer.permute view)) :
    (directRestorePermutedRailCut layer view hdimension current).permute
        view hdimension = current := by
  rcases current with ⟨coordinate, hcoordinate, cutValue, hcutValue⟩
  have hcurrent : coordinate < 3 := by simpa using hcoordinate
  simp [directRestorePermutedRailCut, LayerCut.permute,
    view.fromDisplayedIndex_toDisplayedIndex coordinate hcurrent]

private theorem
    direct_isLowerExtremalSeparatingProperRailCut_permute_iff
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (view : OrderedPlanarView) (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3)
    (hseparates : cut.Separates lowerTerminal upperTerminal) :
    IsLowerExtremalSeparatingProperRailCut (cut.permute view hdimension)
        (view.permuteWord lowerTerminal) (view.permuteWord upperTerminal) ↔
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal := by
  have hlower := hseparates.1.1
  have hupper := hseparates.2.1
  constructor
  · intro hextremal
    refine ⟨(direct_isSeparatingProperRailCut_permute_iff cut view
      lowerTerminal upperTerminal hdimension hlower hupper).1 hextremal.1, ?_⟩
    intro other hcoordinate hproper
    exact hextremal.2 (other.permute view hdimension)
      (congrArg view.fromDisplayedIndex hcoordinate)
      (direct_isSeparatingProperRailCut_permute other view lowerTerminal
        upperTerminal hdimension hproper)
  · intro hextremal
    refine ⟨direct_isSeparatingProperRailCut_permute cut view lowerTerminal
      upperTerminal hdimension hextremal.1, ?_⟩
    intro other hcoordinate hproper
    let sourceOther :=
      directRestorePermutedRailCut layer view hdimension other
    have hotherEq : sourceOther.permute view hdimension = other :=
      direct_permute_restorePermutedRailCut layer view hdimension other
    have hsourceProper : IsSeparatingProperRailCut sourceOther
        lowerTerminal upperTerminal := by
      apply (direct_isSeparatingProperRailCut_permute_iff sourceOther view
        lowerTerminal upperTerminal hdimension hlower hupper).1
      simpa [hotherEq] using hproper
    have hcutCoordinate : cut.coordinate < 3 := by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension
    have hsourceCoordinate : sourceOther.coordinate = cut.coordinate := by
      change view.toDisplayedIndex other.coordinate = cut.coordinate
      have h := congrArg view.toDisplayedIndex hcoordinate
      simpa [LayerCut.permute,
        view.toDisplayedIndex_fromDisplayedIndex cut.coordinate
          hcutCoordinate] using h
    exact hextremal.2 sourceOther hsourceCoordinate hsourceProper

/-- Swapping displayed coordinates one and two is the single transport used
for the nontrivial orientation orbits.  Besides the intrinsic failed/extremal
cut data, this package transports the complete word position and each of the
E/C/S incidences.  Thus a bounded source word is reflected consistently as a
whole; no letter is re-chosen after the permutation. -/
theorem directCoordinateTwelve_rowLength
    (layer : BoundedCompositionLayer) (row : Nat) :
    layer.rowLength .view021 row = layer.rowLength .view012 row := by
  rcases layer with ⟨capacities, rank⟩
  simp [rowLength, rowLower, rowUpper, columnLower, columnUpper,
    capacity, totalCapacity, OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate, Nat.min_def]
  split_ifs <;> omega

theorem directCoordinateTwelve_columns
    (layer : BoundedCompositionLayer) (row : Nat) :
    layer.columnLower .view021 row +
        layer.columnUpper .view012 row = layer.rank - row ∧
      layer.columnUpper .view021 row +
        layer.columnLower .view012 row = layer.rank - row := by
  simp [columnLower, columnUpper, OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate, Nat.min_def]
  split_ifs <;> omega

theorem directCoordinateTwelve_rowPosition
    (layer : BoundedCompositionLayer) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    (layer.rowPosition .view021 word).row =
        (layer.rowPosition .view012 word).row ∧
      (layer.rowPosition .view021 word).column =
        (layer.rowLength .view012 (layer.coordinate word 0) - 1) -
          (layer.rowPosition .view012 word).column := by
  rcases List.length_eq_three.mp hdimension with
    ⟨first, second, third, hcapacities⟩
  rw [isVertex_iff_of_three_capacities layer word first second third
    hcapacities] at hword
  rcases hword with
    ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  simp [rowPosition, rowLength, rowLower, rowUpper, columnLower, columnUpper,
    coordinate, capacity, totalCapacity, hcapacities,
    OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate, Nat.min_def]
  split_ifs <;> omega

theorem directCoordinateTwelve_positionSourceTransport
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hseparates : cut.Separates lowerTerminal upperTerminal) :
    let swappedCut := cut.permute .view021 hdimension
    (layer.permute .view021).PositiveCapacities ∧
      (layer.permute .view021).ProperRank ∧
      (layer.permute .view021).dimension = 3 ∧
      swappedCut.coordinate = 0 ∧
      (IsLowerExtremalSeparatingProperRailCut swappedCut
          (OrderedPlanarView.view021.permuteWord lowerTerminal)
          (OrderedPlanarView.view021.permuteWord upperTerminal) ↔
        IsLowerExtremalSeparatingProperRailCut
          cut lowerTerminal upperTerminal) ∧
      (FailedProperRailAt swappedCut
          (OrderedPlanarView.view021.permuteWord lowerTerminal)
          (OrderedPlanarView.view021.permuteWord upperTerminal) ↔
        FailedProperRailAt cut lowerTerminal upperTerminal) ∧
      ∀ (half : BoundedCompositionLayer) (left right : Vertex),
        half.dimension = 3 →
        half.IsVertex left →
        half.IsVertex right →
        (half.permute .view021).coordinate
            (OrderedPlanarView.view021.permuteWord left) 0 =
          half.coordinate left 0 ∧
        (half.permute .view021).coordinate
            (OrderedPlanarView.view021.permuteWord left) 1 =
          half.coordinate left 2 ∧
        (half.permute .view021).coordinate
            (OrderedPlanarView.view021.permuteWord left) 2 =
          half.coordinate left 1 ∧
        (∀ row : Nat,
          (half.permute .view021).rowLength .view012 row =
            half.rowLength .view021 row) ∧
        (half.permute .view021).rowPosition .view012
            (OrderedPlanarView.view021.permuteWord left) =
          half.rowPosition .view021 left ∧
        ((half.permute .view021).Corridor
            (OrderedPlanarView.view021.permuteWord left)
            (OrderedPlanarView.view021.permuteWord right) ↔
          half.Corridor left right) ∧
        ((half.permute .view021).SmallFactorStar
            (OrderedPlanarView.view021.permuteWord left)
            (OrderedPlanarView.view021.permuteWord right) ↔
          half.SmallFactorStar left right) ∧
        ((half.permute .view021).ECSRejected
            (OrderedPlanarView.view021.permuteWord left)
            (OrderedPlanarView.view021.permuteWord right) ↔
          half.ECSRejected left right) := by
  dsimp only
  refine ⟨permute_positiveCapacities layer .view021 hdimension hpositive,
    permute_properRank layer .view021 hdimension hproper, by simp, ?_,
    direct_isLowerExtremalSeparatingProperRailCut_permute_iff cut .view021
      lowerTerminal upperTerminal hdimension hseparates,
    direct_failedProperRailAt_permute_iff cut .view021 lowerTerminal
      upperTerminal hdimension hseparates, ?_⟩
  · change OrderedPlanarView.view021.fromDisplayedIndex cut.coordinate = 0
    rw [hcoordinate]
    rfl
  · intro half left right hhalfDimension hleft hright
    refine ⟨?_, ?_, ?_, ?_, ?_,
      corridor_permuteWord_iff half .view021 left right hhalfDimension
        hleft hright,
      smallFactorStar_permuteWord_iff half .view021 left right hhalfDimension
        hleft hright,
      ecsRejected_permuteWord_iff half .view021 left right hhalfDimension
        hleft hright⟩
    · simpa [OrderedPlanarView.toDisplayedIndex,
        OrderedPlanarView.rowCoordinate] using
        coordinate_permuteWord half .view021 left 0 (by omega)
    · simpa [OrderedPlanarView.toDisplayedIndex,
        OrderedPlanarView.columnCoordinate] using
        coordinate_permuteWord half .view021 left 1 (by omega)
    · simpa [OrderedPlanarView.toDisplayedIndex,
        OrderedPlanarView.residualCoordinate] using
        coordinate_permuteWord half .view021 left 2 (by omega)
    · intro row
      rfl
    · rfl

/-- The first symmetry application: the closed `00a` position reflects to
the exact `11a` key. -/
theorem directPositionCase_oneOneA
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal)
    (hlowerStep :
      layer.columnLower .view012 (cut.cut + 1) + 1 =
        layer.columnLower .view012 cut.cut)
    (hupperStep :
      layer.columnUpper .view012 (cut.cut + 1) + 1 =
        layer.columnUpper .view012 cut.cut)
    (hlength : layer.rowLength .view012 cut.cut = 2) :
    ∃ lowerIndex : Fin (layer.rowLength .view012 cut.cut),
      ∃ upperIndex : Fin (layer.rowLength .view012 (cut.cut + 1)),
        lowerIndex.val = 0 ∧ upperIndex.val = 1 ∧
        lowerTerminal = layer.canonicalRowVertex cut.cut lowerIndex ∧
        upperTerminal =
          layer.canonicalRowVertex (cut.cut + 1) upperIndex := by
  classical
  let swappedLayer := layer.permute OrderedPlanarView.view021
  let swappedCut := cut.permute OrderedPlanarView.view021 hdimension
  have hseparates := hextremal.1.1
  rcases directCoordinateTwelve_positionSourceTransport cut lowerTerminal
      upperTerminal hpositive hproper hdimension hcoordinate hseparates with
    ⟨hswappedPositive, hswappedProper, hswappedDimension,
      hswappedCoordinate, hswappedExtremal, hswappedFailed, _⟩
  have hrowBounds := directDisplayedRailRowBounds layer cut lowerTerminal
    upperTerminal hdimension hcoordinate hseparates
  have hswappedLowerStep :
      swappedLayer.columnLower .view012 swappedCut.cut =
        swappedLayer.columnLower .view012 (swappedCut.cut + 1) := by
    change layer.columnLower .view021 cut.cut =
      layer.columnLower .view021 (cut.cut + 1)
    have hcurrent := (directCoordinateTwelve_columns layer cut.cut).1
    have hnext := (directCoordinateTwelve_columns layer (cut.cut + 1)).1
    have hrank : cut.cut + 1 ≤ layer.rank :=
      hrowBounds.2.trans (Nat.min_le_right _ _)
    omega
  have hswappedUpperStep :
      swappedLayer.columnUpper .view012 swappedCut.cut =
        swappedLayer.columnUpper .view012 (swappedCut.cut + 1) := by
    change layer.columnUpper .view021 cut.cut =
      layer.columnUpper .view021 (cut.cut + 1)
    have hcurrent := (directCoordinateTwelve_columns layer cut.cut).2
    have hnext := (directCoordinateTwelve_columns layer (cut.cut + 1)).2
    have hrank : cut.cut + 1 ≤ layer.rank :=
      hrowBounds.2.trans (Nat.min_le_right _ _)
    omega
  have hswappedLength :
      swappedLayer.rowLength .view012 swappedCut.cut = 2 := by
    change layer.rowLength .view021 cut.cut = 2
    rw [directCoordinateTwelve_rowLength]
    exact hlength
  have hswappedExtremal' :
      IsLowerExtremalSeparatingProperRailCut swappedCut
        (OrderedPlanarView.view021.permuteWord lowerTerminal)
        (OrderedPlanarView.view021.permuteWord upperTerminal) :=
    hswappedExtremal.2 hextremal
  have hswappedFailed' :
      FailedProperRailAt swappedCut
        (OrderedPlanarView.view021.permuteWord lowerTerminal)
        (OrderedPlanarView.view021.permuteWord upperTerminal) :=
    hswappedFailed.2 hfailed
  obtain ⟨swappedLowerIndex, swappedUpperIndex, hlowerIndex,
      hupperIndex, hlowerPermuted, hupperPermuted⟩ :=
    directPositionCase_zeroZeroA swappedLayer swappedCut
      (OrderedPlanarView.view021.permuteWord lowerTerminal)
      (OrderedPlanarView.view021.permuteWord upperTerminal)
      hswappedPositive hswappedProper hswappedDimension hswappedCoordinate
      hswappedExtremal' hswappedFailed' hswappedLowerStep hswappedUpperStep
      hswappedLength
  have hupperLength :
      layer.rowLength .view012 (cut.cut + 1) = 2 := by
    have hregime := directRailRegime_one_one layer cut.cut hrowBounds.1
      hrowBounds.2 hlowerStep hupperStep
    omega
  let lowerIndex : Fin (layer.rowLength .view012 cut.cut) := ⟨0, by omega⟩
  let upperIndex : Fin (layer.rowLength .view012 (cut.cut + 1)) :=
    ⟨1, by omega⟩
  have hlowerZero : layer.coordinate lowerTerminal 0 = cut.cut := by
    have hzero := congrArg (fun word => swappedLayer.coordinate word 0)
      hlowerPermuted
    change layer.coordinate lowerTerminal 0 = cut.cut at hzero
    simpa [swappedLayer] using hzero
  have hupperZero : layer.coordinate upperTerminal 0 = cut.cut + 1 := by
    have hzero := congrArg (fun word => swappedLayer.coordinate word 0)
      hupperPermuted
    change layer.coordinate upperTerminal 0 = cut.cut + 1 at hzero
    simpa [swappedLayer] using hzero
  have hlowerView021 :
      (layer.rowPosition .view021 lowerTerminal).column = 1 := by
    have hposition := congrArg (fun word =>
      (swappedLayer.rowPosition .view012 word).column) hlowerPermuted
    change (layer.rowPosition .view021 lowerTerminal).column =
      (swappedLayer.rowPosition .view012
        (swappedLayer.canonicalRowVertex swappedCut.cut
          swappedLowerIndex)).column at hposition
    simpa [rowPosition, canonicalRowVertex, hlowerIndex] using hposition
  have hupperView021 :
      (layer.rowPosition .view021 upperTerminal).column = 0 := by
    have hposition := congrArg (fun word =>
      (swappedLayer.rowPosition .view012 word).column) hupperPermuted
    change (layer.rowPosition .view021 upperTerminal).column =
      (swappedLayer.rowPosition .view012
        (swappedLayer.canonicalRowVertex (swappedCut.cut + 1)
          swappedUpperIndex)).column at hposition
    simpa [rowPosition, canonicalRowVertex, hupperIndex] using hposition
  have hlowerColumn :
      (layer.rowPosition .view012 lowerTerminal).column = 0 := by
    have hreflection := (directCoordinateTwelve_rowPosition layer
      lowerTerminal hdimension hseparates.1.1).2
    rw [hlowerZero, hlength] at hreflection
    rw [hlowerView021] at hreflection
    have hcolumnBound := rowPosition_column_lt_rowLength layer .view012
      lowerTerminal hdimension hseparates.1.1
    simp only [OrderedPlanarView.rowCoordinate] at hcolumnBound
    rw [hlowerZero, hlength] at hcolumnBound
    omega
  have hupperColumn :
      (layer.rowPosition .view012 upperTerminal).column = 1 := by
    have hreflection := (directCoordinateTwelve_rowPosition layer
      upperTerminal hdimension hseparates.2.1).2
    rw [hupperZero, hupperLength] at hreflection
    rw [hupperView021] at hreflection
    have hcolumnBound := rowPosition_column_lt_rowLength layer .view012
      upperTerminal hdimension hseparates.2.1
    simp only [OrderedPlanarView.rowCoordinate] at hcolumnBound
    rw [hupperZero, hupperLength] at hcolumnBound
    omega
  refine ⟨lowerIndex, upperIndex, by simp [lowerIndex],
    by simp [upperIndex], ?_, ?_⟩
  · apply rowPosition_injective_on_vertices layer .view012 lowerTerminal
      (layer.canonicalRowVertex cut.cut lowerIndex) hdimension
      hseparates.1.1
      (canonicalRowVertex_isVertex layer cut.cut lowerIndex hdimension
        hrowBounds.1 (by omega))
    have hrow :
        (layer.rowPosition .view012 lowerTerminal).row =
          (layer.rowPosition .view012
            (layer.canonicalRowVertex cut.cut lowerIndex)).row := by
      simp [rowPosition, OrderedPlanarView.rowCoordinate, hlowerZero]
    have hcolumn :
        (layer.rowPosition .view012 lowerTerminal).column =
          (layer.rowPosition .view012
            (layer.canonicalRowVertex cut.cut lowerIndex)).column := by
      simpa [rowPosition, canonicalRowVertex, lowerIndex] using hlowerColumn
    exact congrArg₂ RowPosition.mk hrow hcolumn
  · apply rowPosition_injective_on_vertices layer .view012 upperTerminal
      (layer.canonicalRowVertex (cut.cut + 1) upperIndex) hdimension
      hseparates.2.1
      (canonicalRowVertex_isVertex layer (cut.cut + 1) upperIndex hdimension
        (by omega) hrowBounds.2)
    have hrow :
        (layer.rowPosition .view012 upperTerminal).row =
          (layer.rowPosition .view012
            (layer.canonicalRowVertex (cut.cut + 1) upperIndex)).row := by
      simp [rowPosition, OrderedPlanarView.rowCoordinate, hupperZero]
    have hcolumn :
        (layer.rowPosition .view012 upperTerminal).column =
          (layer.rowPosition .view012
            (layer.canonicalRowVertex (cut.cut + 1) upperIndex)).column := by
      simpa [rowPosition, canonicalRowVertex, upperIndex] using hupperColumn
    exact congrArg₂ RowPosition.mk hrow hcolumn

/-- The coordinate-1/2 image of the closed `00b` branch is the exact `11d`
key.  No new finite calculation occurs in this theorem. -/
theorem directPositionCase_oneOneD
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal)
    (hlowerStep :
      layer.columnLower .view012 (cut.cut + 1) + 1 =
        layer.columnLower .view012 cut.cut)
    (hupperStep :
      layer.columnUpper .view012 (cut.cut + 1) + 1 =
        layer.columnUpper .view012 cut.cut)
    (hlength : layer.rowLength .view012 cut.cut = 3)
    (hlowerZero : layer.coordinate lowerTerminal 0 = cut.cut) :
    layer.capacity 2 = 2 ∧
      layer.rank - cut.cut = 3 ∧
      3 ≤ layer.capacity 1 ∧
      2 ≤ cut.upperLayer.capacity 0 ∧
      ∃ lowerIndex : Fin (layer.rowLength .view012 cut.cut),
        lowerIndex.val = 0 ∧
          lowerTerminal =
            layer.canonicalRowVertex cut.cut lowerIndex ∧
          cut.upperLayer.coordinate
              (cut.translateUpper upperTerminal) 0 = 1 ∧
          layer.coordinate upperTerminal 1 =
            layer.columnLower .view012 (cut.cut + 1) := by
  classical
  let swappedLayer := layer.permute OrderedPlanarView.view021
  let swappedCut := cut.permute OrderedPlanarView.view021 hdimension
  have hseparates := hextremal.1.1
  rcases directCoordinateTwelve_positionSourceTransport cut lowerTerminal
      upperTerminal hpositive hproper hdimension hcoordinate hseparates with
    ⟨hswappedPositive, hswappedProper, hswappedDimension,
      hswappedCoordinate, hswappedExtremal, hswappedFailed, _⟩
  have hrowBounds := directDisplayedRailRowBounds layer cut lowerTerminal
    upperTerminal hdimension hcoordinate hseparates
  have hswappedLowerStep :
      swappedLayer.columnLower .view012 swappedCut.cut =
        swappedLayer.columnLower .view012 (swappedCut.cut + 1) := by
    change layer.columnLower .view021 cut.cut =
      layer.columnLower .view021 (cut.cut + 1)
    have hcurrent := (directCoordinateTwelve_columns layer cut.cut).1
    have hnext := (directCoordinateTwelve_columns layer (cut.cut + 1)).1
    have hrank : cut.cut + 1 ≤ layer.rank :=
      hrowBounds.2.trans (Nat.min_le_right _ _)
    omega
  have hswappedUpperStep :
      swappedLayer.columnUpper .view012 swappedCut.cut =
        swappedLayer.columnUpper .view012 (swappedCut.cut + 1) := by
    change layer.columnUpper .view021 cut.cut =
      layer.columnUpper .view021 (cut.cut + 1)
    have hcurrent := (directCoordinateTwelve_columns layer cut.cut).2
    have hnext := (directCoordinateTwelve_columns layer (cut.cut + 1)).2
    have hrank : cut.cut + 1 ≤ layer.rank :=
      hrowBounds.2.trans (Nat.min_le_right _ _)
    omega
  have hswappedLength :
      swappedLayer.rowLength .view012 swappedCut.cut = 3 := by
    change layer.rowLength .view021 cut.cut = 3
    rw [directCoordinateTwelve_rowLength]
    exact hlength
  have hswappedLowerZero :
      swappedLayer.coordinate
          (OrderedPlanarView.view021.permuteWord lowerTerminal) 0 =
        swappedCut.cut := by
    change layer.coordinate lowerTerminal 0 = cut.cut
    exact hlowerZero
  have hswappedExtremal' :
      IsLowerExtremalSeparatingProperRailCut swappedCut
        (OrderedPlanarView.view021.permuteWord lowerTerminal)
        (OrderedPlanarView.view021.permuteWord upperTerminal) :=
    hswappedExtremal.2 hextremal
  have hswappedFailed' :
      FailedProperRailAt swappedCut
        (OrderedPlanarView.view021.permuteWord lowerTerminal)
        (OrderedPlanarView.view021.permuteWord upperTerminal) :=
    hswappedFailed.2 hfailed
  obtain ⟨hswappedCapacity, hresidual, hswappedOtherCapacity,
      hswappedDelta, swappedLowerIndex, hswappedLowerIndex,
      hlowerPermuted, hswappedBeta, hswappedUpperOne⟩ :=
    directPositionCase_zeroZeroB swappedLayer swappedCut
      (OrderedPlanarView.view021.permuteWord lowerTerminal)
      (OrderedPlanarView.view021.permuteWord upperTerminal)
      hswappedPositive hswappedProper hswappedDimension hswappedCoordinate
      hswappedExtremal' hswappedFailed' hswappedLowerStep hswappedUpperStep
      hswappedLength hswappedLowerZero
  have hcapacityTwo : layer.capacity 2 = 2 := by
    change swappedLayer.capacity 1 = 2 at hswappedCapacity
    rw [capacity_permute_index layer .view021 1 (by omega)] at hswappedCapacity
    simpa [OrderedPlanarView.toDisplayedIndex,
      OrderedPlanarView.columnCoordinate] using hswappedCapacity
  have hcapacityOne : 3 ≤ layer.capacity 1 := by
    change 3 ≤ swappedLayer.capacity 2 at hswappedOtherCapacity
    rw [capacity_permute_index layer .view021 2 (by omega)] at hswappedOtherCapacity
    simpa [OrderedPlanarView.toDisplayedIndex,
      OrderedPlanarView.residualCoordinate] using hswappedOtherCapacity
  have hupperLength :
      layer.rowLength .view012 (cut.cut + 1) = 3 := by
    have hregime := directRailRegime_one_one layer cut.cut hrowBounds.1
      hrowBounds.2 hlowerStep hupperStep
    omega
  have hlowerView021 :
      (layer.rowPosition .view021 lowerTerminal).column = 2 := by
    have hposition := congrArg (fun word =>
      (swappedLayer.rowPosition .view012 word).column) hlowerPermuted
    change (layer.rowPosition .view021 lowerTerminal).column =
      (swappedLayer.rowPosition .view012
        (swappedLayer.canonicalRowVertex swappedCut.cut
          swappedLowerIndex)).column at hposition
    simpa [rowPosition, canonicalRowVertex, hswappedLowerIndex] using hposition
  have hlowerColumn :
      (layer.rowPosition .view012 lowerTerminal).column = 0 := by
    have hreflection := (directCoordinateTwelve_rowPosition layer
      lowerTerminal hdimension hseparates.1.1).2
    rw [hlowerZero, hlength, hlowerView021] at hreflection
    have hbound := rowPosition_column_lt_rowLength layer .view012
      lowerTerminal hdimension hseparates.1.1
    simp only [OrderedPlanarView.rowCoordinate] at hbound
    rw [hlowerZero, hlength] at hbound
    omega
  let lowerIndex : Fin (layer.rowLength .view012 cut.cut) := ⟨0, by omega⟩
  have hlowerEq :
      lowerTerminal =
        layer.canonicalRowVertex cut.cut lowerIndex := by
    apply rowPosition_injective_on_vertices layer .view012 lowerTerminal
      (layer.canonicalRowVertex cut.cut lowerIndex) hdimension
      hseparates.1.1
      (canonicalRowVertex_isVertex layer cut.cut lowerIndex hdimension
        hrowBounds.1 (by omega))
    have hrow :
        (layer.rowPosition .view012 lowerTerminal).row =
          (layer.rowPosition .view012
            (layer.canonicalRowVertex cut.cut lowerIndex)).row := by
      simp [rowPosition, OrderedPlanarView.rowCoordinate, hlowerZero]
    have hcolumn :
        (layer.rowPosition .view012 lowerTerminal).column =
          (layer.rowPosition .view012
            (layer.canonicalRowVertex cut.cut lowerIndex)).column := by
      simpa [rowPosition, canonicalRowVertex, lowerIndex] using hlowerColumn
    exact congrArg₂ RowPosition.mk hrow hcolumn
  have hbeta :
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0 = 1 := by
    have hterminalLength :
        upperTerminal.length = 3 := by
      rw [layer.isVertex_length upperTerminal hseparates.2.1]
      exact hdimension
    change swappedCut.upperLayer.coordinate
      (swappedCut.translateUpper
        (OrderedPlanarView.view021.permuteWord upperTerminal)) 0 = 1 at hswappedBeta
    rw [← cut.permute_upperLayer .view021 hdimension,
      ← cut.permuteWord_translateUpper .view021 hdimension upperTerminal
        hterminalLength] at hswappedBeta
    rw [coordinate_permuteWord cut.upperLayer .view021
      (cut.translateUpper upperTerminal) 0 (by omega)] at hswappedBeta
    simpa [OrderedPlanarView.toDisplayedIndex,
      OrderedPlanarView.rowCoordinate] using hswappedBeta
  have hupperTwo :
      layer.coordinate upperTerminal 2 =
        layer.columnLower .view021 (cut.cut + 1) + 1 := by
    change swappedLayer.coordinate
        (OrderedPlanarView.view021.permuteWord upperTerminal) 1 =
      swappedLayer.columnLower .view012 (swappedCut.cut + 1) + 1 at hswappedUpperOne
    change layer.coordinate upperTerminal 2 =
      layer.columnLower .view021 (cut.cut + 1) + 1 at hswappedUpperOne
    exact hswappedUpperOne
  have hupperZero : layer.coordinate upperTerminal 0 = cut.cut + 2 := by
    have hlengthTerminal :=
      layer.isVertex_length upperTerminal hseparates.2.1
    have hself :=
      cut.translateUpper_coordinate_self upperTerminal hlengthTerminal
    change layer.coordinate (cut.translateUpper upperTerminal) 0 = 1 at hbeta
    rw [hcoordinate, hbeta] at hself
    omega
  have hsum := (isVertex_iff_forall₂ layer upperTerminal).1
      hseparates.2.1 |>.2
  have hcolumns := (directCoordinateTwelve_columns layer
    (cut.cut + 1)).1
  have hrowLengthFormula :
      layer.rowLength .view012 (cut.cut + 1) =
        layer.columnUpper .view012 (cut.cut + 1) -
          layer.columnLower .view012 (cut.cut + 1) + 1 := by
    rw [rowLength, if_pos ⟨by omega, hrowBounds.2⟩]
  have hupperOne :
      layer.coordinate upperTerminal 1 =
        layer.columnLower .view012 (cut.cut + 1) := by
    rcases List.length_eq_three.mp
        ((layer.isVertex_length upperTerminal hseparates.2.1).trans
          hdimension) with ⟨x, y, z, hword⟩
    rw [hword] at hsum hupperZero hupperTwo ⊢
    simp [BoundedCompositionLayer.coordinate] at hsum hupperZero hupperTwo ⊢
    omega
  have hresidual' : layer.rank - cut.cut = 3 := by
    change layer.rank - cut.cut = 3 at hresidual
    exact hresidual
  have hdelta : 2 ≤ cut.upperLayer.capacity 0 := by
    change 2 ≤ swappedCut.upperLayer.capacity 0 at hswappedDelta
    rw [← cut.permute_upperLayer .view021 hdimension,
      capacity_permute_index cut.upperLayer .view021 0 (by omega)] at hswappedDelta
    simpa [OrderedPlanarView.toDisplayedIndex,
      OrderedPlanarView.rowCoordinate] using hswappedDelta
  refine ⟨hcapacityTwo, hresidual',
    hcapacityOne, hdelta,
    lowerIndex, by simp [lowerIndex], hlowerEq, hbeta, hupperOne⟩

/-- The checked `00b` representative witnesses the positive-delta-slack
subtheorem on the existing sixteen-cell carrier. -/
theorem directPositionCase_zeroZeroB_positiveDeltaSlack_concrete :
    let layer := directValueFiveRepresentative 1 2 2 3 3
    let cut := directValueFiveRepresentativeCut 1 2 2 3 3
    2 ≤ cut.upperLayer.capacity 0 := by
  have hsemantic :=
    directSaturationCell_semanticFacts DirectSaturationCell.zeroZeroB
  apply directPositionCase_zeroZeroB_positiveDeltaSlack
      (DirectSaturationCell.zeroZeroB.context.parameters.parent)
      (DirectSaturationCell.zeroZeroB.context.parameters.cut)
      DirectSaturationCell.zeroZeroB.context.lowerTerminal
      (DirectSaturationCell.zeroZeroB.context.parameters.liftUpper
        DirectSaturationCell.zeroZeroB.context.upperTerminal)
  · exact hsemantic.positive
  · exact hsemantic.proper
  · exact hsemantic.dimension
  · decide
  · simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
      DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
      ValueFiveParameters.parent, ValueFiveParameters.cut,
      ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, replaceAt] using hsemantic.lower_extremal
  · simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
      DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
      ValueFiveParameters.parent, ValueFiveParameters.cut,
      ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, replaceAt] using hsemantic.failed
  all_goals decide

/-- The checked `00b` representative witnesses the full exact position and
parent-atom theorem. -/
theorem directPositionCase_zeroZeroB_concrete :
    let layer := directValueFiveRepresentative 1 2 2 3 3
    let cut := directValueFiveRepresentativeCut 1 2 2 3 3
    layer.capacity 1 = 2 ∧
      layer.rank - cut.cut = 3 ∧
      3 ≤ layer.capacity 2 ∧
      2 ≤ cut.upperLayer.capacity 0 ∧
      ∃ lowerIndex : Fin (layer.rowLength .view012 cut.cut),
        lowerIndex.val = 2 ∧
          [1, 2, 1] = layer.canonicalRowVertex cut.cut lowerIndex ∧
          cut.upperLayer.coordinate (cut.translateUpper [3, 1, 0]) 0 = 1 ∧
          layer.coordinate [3, 1, 0] 1 =
            layer.columnLower .view012 (cut.cut + 1) + 1 := by
  have hsemantic :=
    directSaturationCell_semanticFacts DirectSaturationCell.zeroZeroB
  apply directPositionCase_zeroZeroB
      (DirectSaturationCell.zeroZeroB.context.parameters.parent)
      (DirectSaturationCell.zeroZeroB.context.parameters.cut)
      DirectSaturationCell.zeroZeroB.context.lowerTerminal
      (DirectSaturationCell.zeroZeroB.context.parameters.liftUpper
        DirectSaturationCell.zeroZeroB.context.upperTerminal)
  · exact hsemantic.positive
  · exact hsemantic.proper
  · exact hsemantic.dimension
  · decide
  · simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
      DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
      ValueFiveParameters.parent, ValueFiveParameters.cut,
      ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, replaceAt] using hsemantic.lower_extremal
  · simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
      DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
      ValueFiveParameters.parent, ValueFiveParameters.cut,
      ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, replaceAt] using hsemantic.failed
  all_goals decide

/-- The checked `11d` representative makes the coordinate-1/2 image of
`directPositionCase_zeroZeroB` nonvacuous. -/
theorem directPositionCase_oneOneD_concrete :
    let layer := directValueFiveRepresentative 1 2 3 2 3
    let cut := directValueFiveRepresentativeCut 1 2 3 2 3
    layer.capacity 2 = 2 ∧
      layer.rank - cut.cut = 3 ∧
      3 ≤ layer.capacity 1 ∧
      2 ≤ cut.upperLayer.capacity 0 ∧
      ∃ lowerIndex : Fin (layer.rowLength .view012 cut.cut),
        lowerIndex.val = 0 ∧
          [1, 1, 2] = layer.canonicalRowVertex cut.cut lowerIndex ∧
          cut.upperLayer.coordinate (cut.translateUpper [3, 0, 1]) 0 = 1 ∧
          layer.coordinate [3, 0, 1] 1 =
            layer.columnLower .view012 (cut.cut + 1) := by
  have hsemantic :=
    directSaturationCell_semanticFacts DirectSaturationCell.oneOneD
  apply directPositionCase_oneOneD
  · exact hsemantic.positive
  · exact hsemantic.proper
  · exact hsemantic.dimension
  · decide
  · simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
      DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
      ValueFiveParameters.parent, ValueFiveParameters.cut,
      ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, replaceAt] using hsemantic.lower_extremal
  · simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
      DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
      ValueFiveParameters.parent, ValueFiveParameters.cut,
      ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, replaceAt] using hsemantic.failed
  all_goals decide

/-- The checked `11a` representative makes the first symmetry-derived exact
position theorem nonvacuous. -/
theorem directPositionCase_oneOneA_concrete :
    let layer := directValueFiveRepresentative 1 1 2 1 2
    let cut := directValueFiveRepresentativeCut 1 1 2 1 2
    ∃ lowerIndex : Fin (layer.rowLength .view012 cut.cut),
      ∃ upperIndex : Fin (layer.rowLength .view012 (cut.cut + 1)),
        lowerIndex.val = 0 ∧ upperIndex.val = 1 ∧
        [1, 1, 1] = layer.canonicalRowVertex cut.cut lowerIndex ∧
        [2, 1, 0] =
          layer.canonicalRowVertex (cut.cut + 1) upperIndex := by
  have hsemantic :=
    directSaturationCell_semanticFacts DirectSaturationCell.oneOneA
  apply directPositionCase_oneOneA
  · exact hsemantic.positive
  · exact hsemantic.proper
  · exact hsemantic.dimension
  · decide
  · simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
      DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
      ValueFiveParameters.parent, ValueFiveParameters.cut,
      ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, replaceAt] using hsemantic.lower_extremal
  · simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
      DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
      ValueFiveParameters.parent, ValueFiveParameters.cut,
      ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, replaceAt] using hsemantic.failed
  all_goals decide

private theorem direct_isSoleSeparatingProperRailCut_permute_iff
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (view : OrderedPlanarView) (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3)
    (hseparates : cut.Separates lowerTerminal upperTerminal) :
    IsSoleSeparatingProperRailCut (cut.permute view hdimension)
        (view.permuteWord lowerTerminal) (view.permuteWord upperTerminal) ↔
      IsSoleSeparatingProperRailCut cut lowerTerminal upperTerminal := by
  have hlower := hseparates.1.1
  have hupper := hseparates.2.1
  constructor
  · intro hsole other hcoordinate hproper
    exact hsole (other.permute view hdimension)
      (congrArg view.fromDisplayedIndex hcoordinate)
      (direct_isSeparatingProperRailCut_permute other view lowerTerminal
        upperTerminal hdimension hproper)
  · intro hsole other hcoordinate hproper
    let sourceOther :=
      directRestorePermutedRailCut layer view hdimension other
    have hotherEq : sourceOther.permute view hdimension = other :=
      direct_permute_restorePermutedRailCut layer view hdimension other
    have hsourceProper : IsSeparatingProperRailCut sourceOther
        lowerTerminal upperTerminal := by
      apply (direct_isSeparatingProperRailCut_permute_iff sourceOther view
        lowerTerminal upperTerminal hdimension hlower hupper).1
      simpa [hotherEq] using hproper
    have hcutCoordinate : cut.coordinate < 3 := by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension
    have hsourceCoordinate : sourceOther.coordinate = cut.coordinate := by
      change view.toDisplayedIndex other.coordinate = cut.coordinate
      have h := congrArg view.toDisplayedIndex hcoordinate
      simpa [LayerCut.permute,
        view.toDisplayedIndex_fromDisplayedIndex cut.coordinate
          hcutCoordinate] using h
    exact hsole sourceOther hsourceCoordinate hsourceProper

private theorem direct_isImmediateSuccessorCut_permute_iff
    {layer : BoundedCompositionLayer} (cut rescued : LayerCut layer)
    (view : OrderedPlanarView) (hdimension : layer.dimension = 3) :
    IsImmediateSuccessorCut (cut.permute view hdimension)
        (rescued.permute view hdimension) ↔
      IsImmediateSuccessorCut cut rescued := by
  simp only [IsImmediateSuccessorCut, LayerCut.permute]
  constructor
  · rintro ⟨hcoordinate, hcut⟩
    refine ⟨?_, hcut⟩
    have hcutCoordinate : cut.coordinate < 3 := by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension
    have hrescuedCoordinate : rescued.coordinate < 3 := by
      rw [← hdimension]
      exact rescued.coordinate_lt_dimension
    have hback := congrArg view.toDisplayedIndex hcoordinate
    simpa [view.toDisplayedIndex_fromDisplayedIndex cut.coordinate
      hcutCoordinate,
      view.toDisplayedIndex_fromDisplayedIndex rescued.coordinate
        hrescuedCoordinate] using hback
  · rintro ⟨hcoordinate, hcut⟩
    exact ⟨congrArg view.fromDisplayedIndex hcoordinate, hcut⟩

private theorem direct_hasGoodImmediateSuccessor_permute_iff
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (view : OrderedPlanarView) (lowerTerminal upperTerminal : Vertex)
    (hdimension : layer.dimension = 3)
    (hseparates : cut.Separates lowerTerminal upperTerminal) :
    HasGoodImmediateSuccessor (cut.permute view hdimension)
        (view.permuteWord lowerTerminal) (view.permuteWord upperTerminal) ↔
      HasGoodImmediateSuccessor cut lowerTerminal upperTerminal := by
  constructor
  · rintro ⟨rescued, himmediate, hproper, hgood⟩
    let sourceRescued :=
      directRestorePermutedRailCut layer view hdimension rescued
    have hrescuedEq : sourceRescued.permute view hdimension = rescued :=
      direct_permute_restorePermutedRailCut layer view hdimension rescued
    refine ⟨sourceRescued, ?_, ?_, ?_⟩
    · apply (direct_isImmediateSuccessorCut_permute_iff cut sourceRescued
        view hdimension).1
      simpa [hrescuedEq] using himmediate
    · apply (direct_isSeparatingProperRailCut_permute_iff sourceRescued view
        lowerTerminal upperTerminal hdimension hseparates.1.1
        hseparates.2.1).1
      simpa [hrescuedEq] using hproper
    · apply (direct_hasGoodRailEdgeAt_permute_iff sourceRescued view
        lowerTerminal upperTerminal hdimension ?_).1
      · simpa [hrescuedEq] using hgood
      · exact
          (direct_isSeparatingProperRailCut_permute_iff sourceRescued view
            lowerTerminal upperTerminal hdimension hseparates.1.1
            hseparates.2.1).1 (by simpa [hrescuedEq] using hproper) |>.1
  · rintro ⟨rescued, himmediate, hproper, hgood⟩
    exact ⟨rescued.permute view hdimension,
      (direct_isImmediateSuccessorCut_permute_iff cut rescued view
        hdimension).2 himmediate,
      direct_isSeparatingProperRailCut_permute rescued view lowerTerminal
        upperTerminal hdimension hproper,
      direct_hasGoodRailEdgeAt_permute rescued view lowerTerminal upperTerminal
        hdimension hproper.1 hgood⟩

private def directComposeView
    (outer inner : OrderedPlanarView) : OrderedPlanarView :=
  match outer.toDisplayedIndex inner.rowCoordinate,
      outer.toDisplayedIndex inner.columnCoordinate with
  | 0, 1 => .view012
  | 0, 2 => .view021
  | 1, 0 => .view102
  | 1, 2 => .view120
  | 2, 0 => .view201
  | 2, 1 => .view210
  | _, _ => .view012

private theorem direct_permute_composeView
    (layer : BoundedCompositionLayer) (outer inner : OrderedPlanarView) :
    (layer.permute outer).permute inner =
      layer.permute (directComposeView outer inner) := by
  cases outer <;> cases inner <;> rfl

private theorem direct_permuteWord_composeView
    (outer inner : OrderedPlanarView) (word : Vertex) :
    inner.permuteWord (outer.permuteWord word) =
      (directComposeView outer inner).permuteWord word := by
  cases outer <;> cases inner <;> rfl

private theorem direct_normalizedDiagonal_of_permute
    (layer : BoundedCompositionLayer) (outer : OrderedPlanarView)
    (left right : Vertex) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hform : ThinProperRailNormalizedDiagonalNormalForm (layer.permute outer)
      (outer.permuteWord left) (outer.permuteWord right)) :
    ThinProperRailNormalizedDiagonalNormalForm layer left right := by
  rcases hform with ⟨inner, m, hm, hlayer, horientation⟩
  refine ⟨directComposeView outer inner, m, hm, ?_, ?_⟩
  · rw [← direct_permute_composeView layer.normalizePlanar outer inner,
      ← normalizePlanar_permute layer outer hdimension hproper]
    exact hlayer
  · have hleftCommute := normalizePlanarWord_permute layer outer left
      hdimension hleft
    have hrightCommute := normalizePlanarWord_permute layer outer right
      hdimension hright
    rw [← direct_permuteWord_composeView outer inner,
      ← direct_permuteWord_composeView outer inner,
      ← hleftCommute, ← hrightCommute]
    exact horientation

private theorem direct_normalizedDiagonal_permute_iff
    (layer : BoundedCompositionLayer) (outer : OrderedPlanarView)
    (left right : Vertex) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    ThinProperRailNormalizedDiagonalNormalForm (layer.permute outer)
        (outer.permuteWord left) (outer.permuteWord right) ↔
      ThinProperRailNormalizedDiagonalNormalForm layer left right := by
  constructor
  · exact direct_normalizedDiagonal_of_permute layer outer left right hproper
      hdimension hleft hright
  · intro hform
    have hleftDisplayed :=
      isVertex_permuteWord layer outer left hdimension hleft
    have hrightDisplayed :=
      isVertex_permuteWord layer outer right hdimension hright
    have hleftLength :=
      (layer.isVertex_length left hleft).trans hdimension
    have hrightLength :=
      (layer.isVertex_length right hright).trans hdimension
    apply direct_normalizedDiagonal_of_permute (layer.permute outer)
      outer.inverse (outer.permuteWord left) (outer.permuteWord right)
      (permute_properRank layer outer hdimension hproper) (by simp)
      hleftDisplayed hrightDisplayed
    simpa [permute_inverse layer outer hdimension,
      outer.permuteWord_inverse_permuteWord left hleftLength,
      outer.permuteWord_inverse_permuteWord right hrightLength] using hform

private theorem directBadStar_permuteWord_iff
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (left right : Vertex) (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    (layer.permute view).BadStar (view.permuteWord left)
        (view.permuteWord right) ↔
      layer.BadStar left right := by
  exact badStar_permuteWord_iff layer view left right hdimension hleft hright

/-- The committed coordinate-1/2 source transport preserves all four Lemma-S
semantic fields at once. -/
private theorem directCoordinateTwelve_semanticsTransport
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hseparates : cut.Separates lowerTerminal upperTerminal) :
    let swappedCut := cut.permute .view021 hdimension
    ((layer.permute .view021).BadStar
          (OrderedPlanarView.view021.permuteWord lowerTerminal)
          (OrderedPlanarView.view021.permuteWord upperTerminal) ↔
        layer.BadStar lowerTerminal upperTerminal) ∧
      (IsSoleSeparatingProperRailCut swappedCut
          (OrderedPlanarView.view021.permuteWord lowerTerminal)
          (OrderedPlanarView.view021.permuteWord upperTerminal) ↔
        IsSoleSeparatingProperRailCut cut lowerTerminal upperTerminal) ∧
      (HasGoodImmediateSuccessor swappedCut
          (OrderedPlanarView.view021.permuteWord lowerTerminal)
          (OrderedPlanarView.view021.permuteWord upperTerminal) ↔
        HasGoodImmediateSuccessor cut lowerTerminal upperTerminal) ∧
      (ThinProperRailNormalizedDiagonalNormalForm
          (layer.permute .view021)
          (OrderedPlanarView.view021.permuteWord lowerTerminal)
          (OrderedPlanarView.view021.permuteWord upperTerminal) ↔
        ThinProperRailNormalizedDiagonalNormalForm
          layer lowerTerminal upperTerminal) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _⟩ :=
    directCoordinateTwelve_positionSourceTransport cut lowerTerminal
      upperTerminal hpositive hproper hdimension hcoordinate hseparates
  exact ⟨directBadStar_permuteWord_iff layer .view021 lowerTerminal
      upperTerminal hdimension hseparates.1.1 hseparates.2.1,
    direct_isSoleSeparatingProperRailCut_permute_iff cut .view021
      lowerTerminal upperTerminal hdimension hseparates,
    direct_hasGoodImmediateSuccessor_permute_iff cut .view021
      lowerTerminal upperTerminal hdimension hseparates,
    direct_normalizedDiagonal_permute_iff layer .view021 lowerTerminal
      upperTerminal hproper hdimension hseparates.1.1 hseparates.2.1⟩

def DirectPositionCaseSemanticTuple
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (whole sole successor diagonal : Bool) : Prop :=
  (layer.BadStar lowerTerminal upperTerminal ↔ whole = true) ∧
    (IsSoleSeparatingProperRailCut cut lowerTerminal upperTerminal ↔
      sole = true) ∧
    (HasGoodImmediateSuccessor cut lowerTerminal upperTerminal ↔
      successor = true) ∧
    (ThinProperRailNormalizedDiagonalNormalForm
        layer lowerTerminal upperTerminal ↔ diagonal = true)

private theorem directPositionCaseSemanticTuple_coordinateTwelve_iff
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (whole sole successor diagonal : Bool)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hseparates : cut.Separates lowerTerminal upperTerminal) :
    DirectPositionCaseSemanticTuple (layer.permute .view021)
        (cut.permute .view021 hdimension)
        (OrderedPlanarView.view021.permuteWord lowerTerminal)
        (OrderedPlanarView.view021.permuteWord upperTerminal)
        whole sole successor diagonal ↔
      DirectPositionCaseSemanticTuple layer cut lowerTerminal upperTerminal
        whole sole successor diagonal := by
  obtain ⟨hwhole, hsole, hsuccessor, hdiagonal⟩ :=
    directCoordinateTwelve_semanticsTransport cut lowerTerminal upperTerminal
      hpositive hproper hdimension hcoordinate hseparates
  simp only [DirectPositionCaseSemanticTuple]
  rw [hwhole, hsole, hsuccessor, hdiagonal]

theorem directPositionCaseSemanticTuple_of_coordinateTwelve
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (whole sole successor diagonal : Bool)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hsource :
      IsLowerExtremalSeparatingProperRailCut
          (cut.permute .view021 hdimension)
          (OrderedPlanarView.view021.permuteWord lowerTerminal)
          (OrderedPlanarView.view021.permuteWord upperTerminal) →
        DirectPositionCaseSemanticTuple (layer.permute .view021)
          (cut.permute .view021 hdimension)
          (OrderedPlanarView.view021.permuteWord lowerTerminal)
          (OrderedPlanarView.view021.permuteWord upperTerminal)
          whole sole successor diagonal) :
    DirectPositionCaseSemanticTuple layer cut lowerTerminal upperTerminal
      whole sole successor diagonal := by
  have hseparates := hextremal.1.1
  apply (directPositionCaseSemanticTuple_coordinateTwelve_iff cut
    lowerTerminal upperTerminal whole sole successor diagonal hpositive
    hproper hdimension hcoordinate hseparates).1
  apply hsource
  obtain ⟨_, _, _, _, hextremalTransport, _, _⟩ :=
    directCoordinateTwelve_positionSourceTransport cut lowerTerminal
      upperTerminal hpositive hproper hdimension hcoordinate hseparates
  exact hextremalTransport.2 hextremal

private theorem directValueFiveRepresentative_positive
    (c delta b d residualRank : Nat)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    (directValueFiveRepresentative c delta b d residualRank).PositiveCapacities := by
  intro coordinate
  have hcoordinate : coordinate.val < 3 := by
    simpa [directValueFiveRepresentative, dimension] using coordinate.isLt
  interval_cases hvalue : coordinate.val <;>
    simp [directValueFiveRepresentative, capacity, hvalue] <;> omega

private theorem directValueFiveRepresentative_proper
    (c delta b d residualRank : Nat) (hc : 1 ≤ c)
    (hresidual : 2 ≤ residualRank ∧ residualRank < b + d) :
    (directValueFiveRepresentative c delta b d residualRank).ProperRank := by
  simp [directValueFiveRepresentative, ProperRank, totalCapacity]
  omega

/-! ## Parametric semantics: direct orientation kernel

These lemmas work on arbitrary displayed parents.  Their arithmetic
parameters are not clipped to the finite source-classifier carrier. -/

/-- A sole separating proper cut cannot have a proper immediate successor. -/
theorem direct_noGoodImmediateSuccessor_of_sole
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hsole :
      IsSoleSeparatingProperRailCut cut lowerTerminal upperTerminal) :
    ¬ HasGoodImmediateSuccessor cut lowerTerminal upperTerminal := by
  rintro ⟨rescued, himmediate, hproper, _⟩
  have hequal := hsole rescued himmediate.1 hproper
  rw [himmediate.2] at hequal
  omega

/-- A normalized diagonal has a coordinate displacement of magnitude three,
so it is impossible when every raw coordinate displacement lies in
`[-2,2]`.  Active normalization preserves the three signed differences. -/
theorem direct_notNormalizedDiagonal_of_smallDisplacements
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hsmall :
      ∀ coordinate : Nat, coordinate < 3 →
        (-2 : Int) ≤
            (layer.coordinate left coordinate : Int) -
              (layer.coordinate right coordinate : Int) ∧
          (layer.coordinate left coordinate : Int) -
              (layer.coordinate right coordinate : Int) ≤ 2) :
    ¬ ThinProperRailNormalizedDiagonalNormalForm layer left right := by
  rintro ⟨view, m, hm, hlayer, horientation⟩
  have hsmall0 := hsmall 0 (by omega)
  have hsmall1 := hsmall 1 (by omega)
  have hsmall2 := hsmall 2 (by omega)
  have hdifference (coordinate : Nat) (hcoordinate : coordinate < 3) :
      (layer.normalizePlanar.coordinate
          (layer.normalizePlanarWord left) coordinate : Int) -
          (layer.normalizePlanar.coordinate
            (layer.normalizePlanarWord right) coordinate : Int) =
        (layer.coordinate left coordinate : Int) -
          (layer.coordinate right coordinate : Int) := by
    have hleftCoordinate := coordinate_normalizePlanarWord layer left
      coordinate hdimension hcoordinate hleft
    have hrightCoordinate := coordinate_normalizePlanarWord layer right
      coordinate hdimension hcoordinate hright
    have hleftMinimum := coordinateMinimum_le_coordinate_of_isVertex layer
      coordinate left hdimension hcoordinate hleft
    have hrightMinimum := coordinateMinimum_le_coordinate_of_isVertex layer
      coordinate right hdimension hcoordinate hright
    rw [hleftCoordinate, hrightCoordinate]
    omega
  have hdifference0 := hdifference 0 (by omega)
  have hdifference1 := hdifference 1 (by omega)
  have hdifference2 := hdifference 2 (by omega)
  rcases horientation with horientation | horientation
  all_goals
    rcases horientation with ⟨hleftWord, hrightWord⟩
    have hleft0 := congrArg
      (fun word : Vertex =>
        (layer.normalizePlanar.permute view).coordinate word 0) hleftWord
    have hleft1 := congrArg
      (fun word : Vertex =>
        (layer.normalizePlanar.permute view).coordinate word 1) hleftWord
    have hleft2 := congrArg
      (fun word : Vertex =>
        (layer.normalizePlanar.permute view).coordinate word 2) hleftWord
    have hright0 := congrArg
      (fun word : Vertex =>
        (layer.normalizePlanar.permute view).coordinate word 0) hrightWord
    have hright1 := congrArg
      (fun word : Vertex =>
        (layer.normalizePlanar.permute view).coordinate word 1) hrightWord
    have hright2 := congrArg
      (fun word : Vertex =>
        (layer.normalizePlanar.permute view).coordinate word 2) hrightWord
    rw [coordinate_permuteWord layer.normalizePlanar view
      (layer.normalizePlanarWord left) 0 (by omega)] at hleft0
    rw [coordinate_permuteWord layer.normalizePlanar view
      (layer.normalizePlanarWord left) 1 (by omega)] at hleft1
    rw [coordinate_permuteWord layer.normalizePlanar view
      (layer.normalizePlanarWord left) 2 (by omega)] at hleft2
    rw [coordinate_permuteWord layer.normalizePlanar view
      (layer.normalizePlanarWord right) 0 (by omega)] at hright0
    rw [coordinate_permuteWord layer.normalizePlanar view
      (layer.normalizePlanarWord right) 1 (by omega)] at hright1
    rw [coordinate_permuteWord layer.normalizePlanar view
      (layer.normalizePlanarWord right) 2 (by omega)] at hright2
    cases view <;>
      simp [OrderedPlanarView.permuteWord,
        OrderedPlanarView.toDisplayedIndex,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate,
        BoundedCompositionLayer.coordinate] at hsmall0 hsmall1 hsmall2 hleft0 hleft1 hleft2 hright0 hright1 hright2 hdifference0 hdifference1 hdifference2 ⊢ <;>
      omega

/-- Every normalized diagonal has an equal-coordinate pair in the raw
parent.  Active normalization and planar permutation preserve that equality. -/
theorem direct_notNormalizedDiagonal_of_noEqualCoordinate
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hnone :
      ∀ coordinate : Nat, coordinate < 3 →
        layer.coordinate left coordinate ≠
          layer.coordinate right coordinate) :
    ¬ ThinProperRailNormalizedDiagonalNormalForm layer left right := by
  rintro ⟨view, m, hm, _hlayer, horientation⟩
  have hcoordinate : view.toDisplayedIndex 1 < 3 :=
    view.toDisplayedIndex_lt_three 1 (by omega)
  have hequalNormalized :
      layer.normalizePlanar.coordinate (layer.normalizePlanarWord left)
          (view.toDisplayedIndex 1) =
        layer.normalizePlanar.coordinate (layer.normalizePlanarWord right)
          (view.toDisplayedIndex 1) := by
    rcases horientation with horientation | horientation
    all_goals
      rcases horientation with ⟨hleftWord, hrightWord⟩
      have hleftCoordinate := congrArg
        (fun word : Vertex =>
          (layer.normalizePlanar.permute view).coordinate word 1) hleftWord
      have hrightCoordinate := congrArg
        (fun word : Vertex =>
          (layer.normalizePlanar.permute view).coordinate word 1) hrightWord
      rw [coordinate_permuteWord layer.normalizePlanar view
        (layer.normalizePlanarWord left) 1 (by omega)] at hleftCoordinate
      rw [coordinate_permuteWord layer.normalizePlanar view
        (layer.normalizePlanarWord right) 1 (by omega)] at hrightCoordinate
      simp [BoundedCompositionLayer.coordinate] at hleftCoordinate hrightCoordinate
      change (layer.normalizePlanarWord left)[view.toDisplayedIndex 1]?.getD 0 =
        (layer.normalizePlanarWord right)[view.toDisplayedIndex 1]?.getD 0
      omega
  have hleftCoordinate := coordinate_normalizePlanarWord layer left
    (view.toDisplayedIndex 1) hdimension hcoordinate hleft
  have hrightCoordinate := coordinate_normalizePlanarWord layer right
    (view.toDisplayedIndex 1) hdimension hcoordinate hright
  have hleftMinimum := coordinateMinimum_le_coordinate_of_isVertex layer
    (view.toDisplayedIndex 1) left hdimension hcoordinate hleft
  have hrightMinimum := coordinateMinimum_le_coordinate_of_isVertex layer
    (view.toDisplayedIndex 1) right hdimension hcoordinate hright
  apply hnone (view.toDisplayedIndex 1) hcoordinate
  omega

/-- The `00a` parent pair is the complete internal length-two row in view
`201`, hence is a whole-parent Corridor for every value of the unbounded
parameters. -/
private theorem directWholeBadStar_zeroZeroA
    (c delta d residualRank : Nat)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta)
    (hresidual : 2 ≤ residualRank) (hd : residualRank ≤ d) :
    (directValueFiveRepresentative c delta 1 d residualRank).BadStar
      [c, 1, residualRank - 1] [c + 1, 0, residualRank - 1] := by
  left
  let layer := directValueFiveRepresentative c delta 1 d residualRank
  have hleft : layer.IsVertex [c, 1, residualRank - 1] := by
    apply (isVertex_iff_of_three_capacities layer
      [c, 1, residualRank - 1] (c + 1 + delta) 1 d rfl).2
    exact ⟨c, by omega, 1, by omega, residualRank - 1, by omega, rfl, by
      dsimp [layer, directValueFiveRepresentative]
      omega⟩
  have hright : layer.IsVertex [c + 1, 0, residualRank - 1] := by
    apply (isVertex_iff_of_three_capacities layer
      [c + 1, 0, residualRank - 1] (c + 1 + delta) 1 d rfl).2
    exact ⟨c + 1, by omega, 0, by omega, residualRank - 1, by omega, rfl,
      by
        dsimp [layer, directValueFiveRepresentative]
        omega⟩
  apply (corridor_permuteWord_iff layer .view201
      [c, 1, residualRank - 1] [c + 1, 0, residualRank - 1]
      (by simp [layer, directValueFiveRepresentative, dimension])
      hleft hright).1
  have hpermute :
      layer.permute .view201 =
        ({ capacities := [d, c + 1 + delta, 1],
            rank := c + residualRank } : BoundedCompositionLayer) := by
    rfl
  have hcorridor := corridor_rowEndpoints_of_internal_length_two
      (layer.permute .view201) (residualRank - 1)
      (by rw [hpermute]; rfl)
      (by
        rw [hpermute]
        simp [rowLower, capacity,
          OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate]
        omega)
      (by
        rw [hpermute]
        simp [rowUpper, capacity,
          OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate, Nat.min_def]
        split_ifs <;> omega)
      (by
        rw [hpermute]
        simp [rowLength, rowLower, rowUpper, columnLower, columnUpper,
          capacity,
          OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate, Nat.min_def]
        split_ifs <;> omega)
  rw [hpermute]
  rw [hpermute] at hcorridor
  have hlowerEndpoint :
      ({ capacities := [d, c + 1 + delta, 1],
          rank := c + residualRank } : BoundedCompositionLayer).rowLowerEndpoint
          (residualRank - 1) =
        [residualRank - 1, c, 1] := by
    simp [rowLowerEndpoint, canonicalRowVertex, columnLower, capacity,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]
    omega
  have hupperEndpoint :
      ({ capacities := [d, c + 1 + delta, 1],
          rank := c + residualRank } : BoundedCompositionLayer).rowUpperEndpoint
          (residualRank - 1) =
        [residualRank - 1, c + 1, 0] := by
    simp [rowUpperEndpoint, canonicalRowVertex, columnUpper, capacity,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate, Nat.min_def]
    split_ifs <;> omega
  simpa [hlowerEndpoint, hupperEndpoint,
    OrderedPlanarView.permuteWord,
    OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate] using hcorridor

/-- The resistant `00c` pair is not a whole-parent BadStar: its only shared
coordinate gives a row of length four, and its displacement is absent from
the active SmallFactor presentations. -/
private theorem directNotWholeBadStar_zeroZeroC
    (residualRank d : Nat) (hresidual : 4 ≤ residualRank)
    (hd : residualRank + 1 ≤ d) :
    ¬ (directValueFiveRepresentative 1 1 2 d residualRank).BadStar
      [0, 1, residualRank] [3, 1, residualRank - 3] := by
  let layer := directValueFiveRepresentative 1 1 2 d residualRank
  have hleft : layer.IsVertex [0, 1, residualRank] := by
    apply (isVertex_iff_of_three_capacities layer
      [0, 1, residualRank] 3 2 d rfl).2
    exact ⟨0, by omega, 1, by omega, residualRank, by omega, rfl, by
      dsimp [layer, directValueFiveRepresentative]⟩
  have hright : layer.IsVertex [3, 1, residualRank - 3] := by
    apply (isVertex_iff_of_three_capacities layer
      [3, 1, residualRank - 3] 3 2 d rfl).2
    exact ⟨3, by omega, 1, by omega, residualRank - 3, by omega, rfl, by
      dsimp [layer, directValueFiveRepresentative]
      omega⟩
  rintro (hcorridor | hsmall)
  · rcases hcorridor with
      ⟨_, _, _, _, view, _, hrow, _, _, hlength, _⟩
    cases view <;>
      simp [layer, directValueFiveRepresentative, coordinate,
        rowLength, rowLower, rowUpper, columnLower, columnUpper, capacity,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate, Nat.min_def] at hrow hlength <;>
      split_ifs at hlength <;> omega
  · have hpositive : layer.PositiveCapacities := by
      intro coordinate
      have hcoordinate : coordinate.val < 3 := by
        simpa [layer, directValueFiveRepresentative, dimension] using
          coordinate.isLt
      interval_cases hvalue : coordinate.val <;>
        simp [layer, directValueFiveRepresentative, capacity, hvalue] <;>
        omega
    have hproper : layer.ProperRank := by
      simp [layer, directValueFiveRepresentative, ProperRank, totalCapacity]
      omega
    have hdisplacement := directSmallFactorStar_displacement layer
      [0, 1, residualRank] [3, 1, residualRank - 3]
      hpositive hproper
      (by simp [layer, directValueFiveRepresentative, dimension])
      hleft hright hsmall
    simp [directSmallFactorDisplacementAllowed, layer,
      directValueFiveRepresentative, coordinate] at hdisplacement

/-- Active normalization sends the `00c` family to the canonical
`[5,2,3]` diagonal in view `210`. -/
private theorem directNormalizedDiagonal_zeroZeroC
    (residualRank d : Nat) (hresidual : 4 ≤ residualRank)
    (hd : residualRank + 1 ≤ d) :
    ThinProperRailNormalizedDiagonalNormalForm
      (directValueFiveRepresentative 1 1 2 d residualRank)
      [0, 1, residualRank] [3, 1, residualRank - 3] := by
  let layer := directValueFiveRepresentative 1 1 2 d residualRank
  have hleftWord :
      layer.normalizePlanarWord [0, 1, residualRank] = [0, 1, 4] := by
    rw [show layer =
        ({ capacities := [3, 2, d], rank := residualRank + 1 } :
          BoundedCompositionLayer) by
        simp [layer, directValueFiveRepresentative]
        omega,
      normalizePlanarWord_three 3 2 d (residualRank + 1)
        0 1 residualRank (by omega) (by omega) (by omega) (by omega)]
    simp
    omega
  have hrightWord :
      layer.normalizePlanarWord [3, 1, residualRank - 3] = [3, 1, 1] := by
    rw [show layer =
        ({ capacities := [3, 2, d], rank := residualRank + 1 } :
          BoundedCompositionLayer) by
        simp [layer, directValueFiveRepresentative]
        omega,
      normalizePlanarWord_three 3 2 d (residualRank + 1)
        3 1 (residualRank - 3) (by omega) (by omega) (by omega) (by omega)]
    simp
    omega
  have hnormalized :
      layer.normalizePlanar =
        ({ capacities := [3, 2, 5], rank := 5 } :
          BoundedCompositionLayer) := by
    rw [show layer =
        ({ capacities := [3, 2, d], rank := residualRank + 1 } :
          BoundedCompositionLayer) by
        simp [layer, directValueFiveRepresentative]
        omega,
      normalizePlanar_three_reflection 3 2 d (residualRank + 1) (by omega)]
    simp [Nat.min_def]
    split_ifs <;> omega
  refine ⟨.view210, 5, by omega, ?_, Or.inr ⟨?_, ?_⟩⟩
  · rw [hnormalized]
    rfl
  · rw [hleftWord]
    rfl
  · rw [hrightWord]
    rfl

/-- In orientation `10b`, the whole pair normalizes to the
parallelogram-nine `[3,3,3]` SmallFactor presentation. -/
private theorem directWholeBadStar_oneZeroB
    (c delta : Nat) (hc : 1 ≤ c) (hdelta : 2 ≤ delta) :
    (directValueFiveRepresentative c delta 2 2 3).BadStar
      [c, 2, 1] [c + 2, 1, 0] := by
  right
  let layer := directValueFiveRepresentative c delta 2 2 3
  have hpositive : layer.PositiveCapacities := by
    intro coordinate
    have hcoordinate : coordinate.val < 3 := by
      simpa [layer, directValueFiveRepresentative, dimension] using
        coordinate.isLt
    interval_cases hvalue : coordinate.val <;>
      simp [layer, directValueFiveRepresentative, capacity, hvalue] <;> omega
  have hproper : layer.ProperRank := by
    simp [layer, directValueFiveRepresentative, ProperRank, totalCapacity]
    omega
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hleft : layer.IsVertex [c, 2, 1] := by
    apply (isVertex_iff_of_three_capacities layer [c, 2, 1]
      (c + 1 + delta) 2 2 rfl).2
    exact ⟨c, by omega, 2, by omega, 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hright : layer.IsVertex [c + 2, 1, 0] := by
    apply (isVertex_iff_of_three_capacities layer [c + 2, 1, 0]
      (c + 1 + delta) 2 2 rfl).2
    exact ⟨c + 2, by omega, 1, by omega, 0, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  apply (smallFactorStar_normalizePlanarWord_iff layer [c, 2, 1]
    [c + 2, 1, 0] hpositive hproper hdimension hleft hright).1
  have hlayer :
      layer.normalizePlanar =
        ({ capacities := [4, 2, 2], rank := 4 } :
          BoundedCompositionLayer) := by
    rw [show layer =
        ({ capacities := [c + 1 + delta, 2, 2], rank := c + 3 } :
          BoundedCompositionLayer) by
        simp [layer, directValueFiveRepresentative],
      normalizePlanar_three_reflection (c + 1 + delta) 2 2 (c + 3)
        (by omega)]
    simp [Nat.min_def]
    split_ifs <;> omega
  have hleftWord : layer.normalizePlanarWord [c, 2, 1] = [1, 2, 1] := by
    rw [show layer =
        ({ capacities := [c + 1 + delta, 2, 2], rank := c + 3 } :
          BoundedCompositionLayer) by
        simp [layer, directValueFiveRepresentative],
      normalizePlanarWord_three (c + 1 + delta) 2 2 (c + 3)
        c 2 1 (by omega) (by omega) (by omega) (by omega)]
    simp
    omega
  have hrightWord :
      layer.normalizePlanarWord [c + 2, 1, 0] = [3, 1, 0] := by
    rw [show layer =
        ({ capacities := [c + 1 + delta, 2, 2], rank := c + 3 } :
          BoundedCompositionLayer) by
        simp [layer, directValueFiveRepresentative],
      normalizePlanarWord_three (c + 1 + delta) 2 2 (c + 3)
        (c + 2) 1 0 (by omega) (by omega) (by omega) (by omega)]
    simp
    omega
  rw [hlayer, hleftWord, hrightWord]
  rw [← smallFactorStarB_eq_true_iff]
  decide

/-- In orientation `10a`, the whole pair normalizes to the reversed
trapezoid-nine presentation when `d = 2`, and to the reversed
triangle-ten presentation when `d ≥ 3`. -/
private theorem directWholeBadStar_oneZeroA
    (c b d : Nat) (hc : 1 ≤ c) (hb : 3 ≤ b) (hd : 2 ≤ d) :
    (directValueFiveRepresentative c 1 b d (b + d - 1)).BadStar
      [c, b, d - 1] [c + 2, b - 2, d - 1] := by
  right
  let layer := directValueFiveRepresentative c 1 b d (b + d - 1)
  have hpositive : layer.PositiveCapacities := by
    intro coordinate
    have hcoordinate : coordinate.val < 3 := by
      simpa [layer, directValueFiveRepresentative, dimension] using
        coordinate.isLt
    interval_cases hvalue : coordinate.val <;>
      simp [layer, directValueFiveRepresentative, capacity, hvalue] <;> omega
  have hproper : layer.ProperRank := by
    simp [layer, directValueFiveRepresentative, ProperRank, totalCapacity]
    omega
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hleft : layer.IsVertex [c, b, d - 1] := by
    apply (isVertex_iff_of_three_capacities layer [c, b, d - 1]
      (c + 2) b d rfl).2
    exact ⟨c, by omega, b, by omega, d - 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]
      omega⟩
  have hright : layer.IsVertex [c + 2, b - 2, d - 1] := by
    apply (isVertex_iff_of_three_capacities layer
      [c + 2, b - 2, d - 1] (c + 2) b d rfl).2
    exact ⟨c + 2, by omega, b - 2, by omega, d - 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]
      omega⟩
  apply (smallFactorStar_normalizePlanarWord_iff layer [c, b, d - 1]
    [c + 2, b - 2, d - 1] hpositive hproper hdimension hleft hright).1
  by_cases hdTwo : d = 2
  · subst d
    have hlayer :
        layer.normalizePlanar =
          ({ capacities := [3, 3, 2], rank := 5 } :
            BoundedCompositionLayer) := by
      rw [show layer =
          ({ capacities := [c + 2, b, 2], rank := c + (b + 2 - 1) } :
            BoundedCompositionLayer) by
          simp [layer, directValueFiveRepresentative],
        normalizePlanar_three_reflection (c + 2) b 2 (c + (b + 2 - 1))
          (by omega)]
      simp [Nat.min_def]
      split_ifs <;> omega
    have hleftWord :
        layer.normalizePlanarWord [c, b, 2 - 1] = [1, 3, 1] := by
      rw [show layer =
          ({ capacities := [c + 2, b, 2], rank := c + (b + 2 - 1) } :
            BoundedCompositionLayer) by
          simp [layer, directValueFiveRepresentative],
        normalizePlanarWord_three (c + 2) b 2 (c + (b + 2 - 1))
          c b (2 - 1) (by omega) (by omega) (by omega) (by omega)]
      simp
      omega
    have hrightWord :
        layer.normalizePlanarWord [c + 2, b - 2, 2 - 1] =
          [3, 1, 1] := by
      rw [show layer =
          ({ capacities := [c + 2, b, 2], rank := c + (b + 2 - 1) } :
            BoundedCompositionLayer) by
          simp [layer, directValueFiveRepresentative],
        normalizePlanarWord_three (c + 2) b 2 (c + (b + 2 - 1))
          (c + 2) (b - 2) (2 - 1)
          (by omega) (by omega) (by omega) (by omega)]
      simp
      omega
    rw [hlayer, hleftWord, hrightWord]
    rw [← smallFactorStarB_eq_true_iff]
    decide
  · have hdThree : 3 ≤ d := by omega
    have hlayer :
        layer.normalizePlanar =
          ({ capacities := [3, 3, 3], rank := 6 } :
            BoundedCompositionLayer) := by
      rw [show layer =
          ({ capacities := [c + 2, b, d], rank := c + (b + d - 1) } :
            BoundedCompositionLayer) by
          simp [layer, directValueFiveRepresentative],
        normalizePlanar_three_reflection (c + 2) b d
          (c + (b + d - 1)) (by omega)]
      simp [Nat.min_def]
      split_ifs <;> omega
    have hleftWord :
        layer.normalizePlanarWord [c, b, d - 1] = [1, 3, 2] := by
      rw [show layer =
          ({ capacities := [c + 2, b, d], rank := c + (b + d - 1) } :
            BoundedCompositionLayer) by
          simp [layer, directValueFiveRepresentative],
        normalizePlanarWord_three (c + 2) b d (c + (b + d - 1))
          c b (d - 1) (by omega) (by omega) (by omega) (by omega)]
      simp
      omega
    have hrightWord :
        layer.normalizePlanarWord [c + 2, b - 2, d - 1] =
          [3, 1, 2] := by
      rw [show layer =
          ({ capacities := [c + 2, b, d], rank := c + (b + d - 1) } :
            BoundedCompositionLayer) by
          simp [layer, directValueFiveRepresentative],
        normalizePlanarWord_three (c + 2) b d (c + (b + d - 1))
          (c + 2) (b - 2) (d - 1)
          (by omega) (by omega) (by omega) (by omega)]
      simp
      omega
    rw [hlayer, hleftWord, hrightWord]
    rw [← smallFactorStarB_eq_true_iff]
    decide

/-- In orientation `01a`, the whole pair normalizes to the original
trapezoid-nine presentation when `d = 2`, and to the original triangle-ten
presentation when `d ≥ 3`. -/
private theorem directWholeBadStar_zeroOneA
    (delta b d : Nat) (hdelta : 1 ≤ delta) (hb : 3 ≤ b) (hd : 2 ≤ d) :
    (directValueFiveRepresentative 1 delta b d 2).BadStar
      [0, 2, 1] [2, 0, 1] := by
  right
  let layer := directValueFiveRepresentative 1 delta b d 2
  have hpositive : layer.PositiveCapacities := by
    intro coordinate
    have hcoordinate : coordinate.val < 3 := by
      simpa [layer, directValueFiveRepresentative, dimension] using
        coordinate.isLt
    interval_cases hvalue : coordinate.val <;>
      simp [layer, directValueFiveRepresentative, capacity, hvalue] <;> omega
  have hproper : layer.ProperRank := by
    simp [layer, directValueFiveRepresentative, ProperRank, totalCapacity]
    omega
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hleft : layer.IsVertex [0, 2, 1] := by
    apply (isVertex_iff_of_three_capacities layer [0, 2, 1]
      (2 + delta) b d rfl).2
    exact ⟨0, by omega, 2, by omega, 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hright : layer.IsVertex [2, 0, 1] := by
    apply (isVertex_iff_of_three_capacities layer [2, 0, 1]
      (2 + delta) b d rfl).2
    exact ⟨2, by omega, 0, by omega, 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  apply (smallFactorStar_normalizePlanarWord_iff layer [0, 2, 1]
    [2, 0, 1] hpositive hproper hdimension hleft hright).1
  by_cases hdTwo : d = 2
  · subst d
    have hlayer :
        layer.normalizePlanar =
          ({ capacities := [3, 3, 2], rank := 3 } :
            BoundedCompositionLayer) := by
      rw [show layer =
          ({ capacities := [2 + delta, b, 2], rank := 3 } :
            BoundedCompositionLayer) by
          simp [layer, directValueFiveRepresentative],
        normalizePlanar_three_reflection (2 + delta) b 2 3 (by omega)]
      simp [Nat.min_def]
      split_ifs <;> omega
    have hleftWord : layer.normalizePlanarWord [0, 2, 1] = [0, 2, 1] := by
      rw [show layer =
          ({ capacities := [2 + delta, b, 2], rank := 3 } :
            BoundedCompositionLayer) by
          simp [layer, directValueFiveRepresentative],
        normalizePlanarWord_three (2 + delta) b 2 3
          0 2 1 (by omega) (by omega) (by omega) (by omega)]
      simp
      omega
    have hrightWord : layer.normalizePlanarWord [2, 0, 1] = [2, 0, 1] := by
      rw [show layer =
          ({ capacities := [2 + delta, b, 2], rank := 3 } :
            BoundedCompositionLayer) by
          simp [layer, directValueFiveRepresentative],
        normalizePlanarWord_three (2 + delta) b 2 3
          2 0 1 (by omega) (by omega) (by omega) (by omega)]
      simp
      omega
    rw [hlayer, hleftWord, hrightWord]
    rw [← smallFactorStarB_eq_true_iff]
    decide
  · have hdThree : 3 ≤ d := by omega
    have hlayer :
        layer.normalizePlanar =
          ({ capacities := [3, 3, 3], rank := 3 } :
            BoundedCompositionLayer) := by
      rw [show layer =
          ({ capacities := [2 + delta, b, d], rank := 3 } :
            BoundedCompositionLayer) by
          simp [layer, directValueFiveRepresentative],
        normalizePlanar_three_reflection (2 + delta) b d 3 (by omega)]
      simp [Nat.min_def]
      split_ifs <;> omega
    have hleftWord : layer.normalizePlanarWord [0, 2, 1] = [0, 2, 1] := by
      rw [show layer =
          ({ capacities := [2 + delta, b, d], rank := 3 } :
            BoundedCompositionLayer) by
          simp [layer, directValueFiveRepresentative],
        normalizePlanarWord_three (2 + delta) b d 3
          0 2 1 (by omega) (by omega) (by omega) (by omega)]
      simp
      omega
    have hrightWord : layer.normalizePlanarWord [2, 0, 1] = [2, 0, 1] := by
      rw [show layer =
          ({ capacities := [2 + delta, b, d], rank := 3 } :
            BoundedCompositionLayer) by
          simp [layer, directValueFiveRepresentative],
        normalizePlanarWord_three (2 + delta) b d 3
          2 0 1 (by omega) (by omega) (by omega) (by omega)]
      simp
      omega
    rw [hlayer, hleftWord, hrightWord]
    rw [← smallFactorStarB_eq_true_iff]
    decide

/-- The first lower interface at the `10b` successor is the reversed
triangle-six SmallFactor incidence. -/
private theorem directOneZeroB_successorFirstSmallFactor
    (c : Nat) (hc : 1 ≤ c) :
    let half : BoundedCompositionLayer :=
      { capacities := [c + 1, 2, 2], rank := c + 3 }
    half.SmallFactorStar [c, 2, 1] [c + 1, 0, 2] := by
  dsimp only
  let half : BoundedCompositionLayer :=
    { capacities := [c + 1, 2, 2], rank := c + 3 }
  have hpositive : half.PositiveCapacities := by
    intro coordinate
    have hcoordinate : coordinate.val < 3 := by
      simpa [half, dimension] using coordinate.isLt
    interval_cases hvalue : coordinate.val <;>
      simp [half, capacity, hvalue] <;> omega
  have hproper : half.ProperRank := by
    simp [half, ProperRank, totalCapacity]
  have hdimension : half.dimension = 3 := by simp [half, dimension]
  have hleft : half.IsVertex [c, 2, 1] := by
    apply (isVertex_iff_of_three_capacities half [c, 2, 1]
      (c + 1) 2 2 rfl).2
    exact ⟨c, by omega, 2, by omega, 1, by omega, rfl, by
      simp [half]⟩
  have hright : half.IsVertex [c + 1, 0, 2] := by
    apply (isVertex_iff_of_three_capacities half [c + 1, 0, 2]
      (c + 1) 2 2 rfl).2
    exact ⟨c + 1, by omega, 0, by omega, 2, by omega, rfl, by
      simp [half]⟩
  apply (smallFactorStar_normalizePlanarWord_iff half [c, 2, 1]
    [c + 1, 0, 2] hpositive hproper hdimension hleft hright).1
  have hlayer :
      half.normalizePlanar =
        ({ capacities := [2, 2, 2], rank := 4 } :
          BoundedCompositionLayer) := by
    rw [show half =
        ({ capacities := [c + 1, 2, 2], rank := c + 3 } :
          BoundedCompositionLayer) by rfl,
      normalizePlanar_three_reflection (c + 1) 2 2 (c + 3) (by omega)]
    simp [Nat.min_def]
    split_ifs <;> omega
  have hleftWord : half.normalizePlanarWord [c, 2, 1] = [1, 2, 1] := by
    rw [show half =
        ({ capacities := [c + 1, 2, 2], rank := c + 3 } :
          BoundedCompositionLayer) by rfl,
      normalizePlanarWord_three (c + 1) 2 2 (c + 3)
        c 2 1 (by omega) (by omega) (by omega) (by omega)]
    simp
    omega
  have hrightWord :
      half.normalizePlanarWord [c + 1, 0, 2] = [2, 0, 2] := by
    rw [show half =
        ({ capacities := [c + 1, 2, 2], rank := c + 3 } :
          BoundedCompositionLayer) by rfl,
      normalizePlanarWord_three (c + 1) 2 2 (c + 3)
        (c + 1) 0 2 (by omega) (by omega) (by omega) (by omega)]
    simp
    omega
  rw [hlayer, hleftWord, hrightWord]
  rw [← smallFactorStarB_eq_true_iff]
  decide

/-- The middle lower interface at the `10b` successor is the complete
internal length-two row in view `201`. -/
private theorem directOneZeroB_successorMiddleCorridor
    (c : Nat) (hc : 1 ≤ c) :
    let half : BoundedCompositionLayer :=
      { capacities := [c + 1, 2, 2], rank := c + 3 }
    half.Corridor [c, 2, 1] [c + 1, 1, 1] := by
  dsimp only
  let half : BoundedCompositionLayer :=
    { capacities := [c + 1, 2, 2], rank := c + 3 }
  have hleft : half.IsVertex [c, 2, 1] := by
    apply (isVertex_iff_of_three_capacities half [c, 2, 1]
      (c + 1) 2 2 rfl).2
    exact ⟨c, by omega, 2, by omega, 1, by omega, rfl, by
      simp [half]⟩
  have hright : half.IsVertex [c + 1, 1, 1] := by
    apply (isVertex_iff_of_three_capacities half [c + 1, 1, 1]
      (c + 1) 2 2 rfl).2
    exact ⟨c + 1, by omega, 1, by omega, 1, by omega, rfl, by
      simp [half]⟩
  apply (corridor_permuteWord_iff half .view201 [c, 2, 1]
      [c + 1, 1, 1] (by simp [half, dimension]) hleft hright).1
  have hpermute :
      half.permute .view201 =
        ({ capacities := [2, c + 1, 2], rank := c + 3 } :
          BoundedCompositionLayer) := by
    rfl
  have hcorridor := corridor_rowEndpoints_of_internal_length_two
      (half.permute .view201) 1
      (by rw [hpermute]; rfl)
      (by
        rw [hpermute]
        simp [rowLower, capacity,
          OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate])
      (by
        rw [hpermute]
        simp [rowUpper, capacity,
          OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate, Nat.min_def])
      (by
        rw [hpermute]
        simp [rowLength, rowLower, rowUpper, columnLower, columnUpper,
          capacity,
          OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate, Nat.min_def])
  rw [hpermute]
  rw [hpermute] at hcorridor
  have hlowerEndpoint :
      ({ capacities := [2, c + 1, 2], rank := c + 3 } :
          BoundedCompositionLayer).rowLowerEndpoint 1 = [1, c, 2] := by
    simp [rowLowerEndpoint, canonicalRowVertex, columnLower, capacity,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]
  have hupperEndpoint :
      ({ capacities := [2, c + 1, 2], rank := c + 3 } :
          BoundedCompositionLayer).rowUpperEndpoint 1 = [1, c + 1, 1] := by
    simp [rowUpperEndpoint, canonicalRowVertex, columnUpper, capacity,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate, Nat.min_def]
  simpa [hlowerEndpoint, hupperEndpoint,
    OrderedPlanarView.permuteWord,
    OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate] using hcorridor

/-- Every edge of the `10b` successor rail is rejected.  The first lower
interface is SmallFactor, the middle one is Corridor, and the final edge is
rejected by upper equality with the terminal. -/
private theorem directNoGoodImmediateSuccessor_oneZeroB
    (c delta : Nat) (hc : 1 ≤ c) (_hdelta : 2 ≤ delta) :
    ¬ HasGoodImmediateSuccessor
      (directValueFiveRepresentativeCut c delta 2 2 3)
      [c, 2, 1] [c + 2, 1, 0] := by
  let layer := directValueFiveRepresentative c delta 2 2 3
  let cut := directValueFiveRepresentativeCut c delta 2 2 3
  rintro ⟨rescued, himmediate, _hproper, lowerInterface, upperInterface,
    hedge, hlowerGood, hupperGood⟩
  have hrescuedCoordinate : rescued.coordinate = 0 := by
    simpa [cut, directValueFiveRepresentativeCut] using himmediate.1
  have hrescuedCut : rescued.cut = c + 1 := by
    simpa [cut, directValueFiveRepresentativeCut] using himmediate.2
  have hlowerVertex : layer.IsVertex lowerInterface := hedge.1.1
  rw [isVertex_iff_of_three_capacities layer lowerInterface
      (c + 1 + delta) 2 2 (by
        simp [layer, directValueFiveRepresentative])] at hlowerVertex
  rcases hlowerVertex with
    ⟨lower0, hlower0, lower1, hlower1, lower2, hlower2,
      rfl, hlowerSum⟩
  have hlower0Value : lower0 = c + 1 := by
    have hcut := hedge.2.1
    rw [hrescuedCoordinate, hrescuedCut] at hcut
    simpa [layer, directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate] using hcut
  have hlower12 : lower1 + lower2 = 2 := by
    simp [layer, directValueFiveRepresentative] at hlowerSum
    omega
  have hlower1Bound : lower1 ≤ 2 := by omega
  interval_cases hlower1Value : lower1
  · have hlower2Value : lower2 = 2 := by omega
    apply hlowerGood
    exact Or.inr (Or.inr (by
      simpa [layer, cut, directValueFiveRepresentative,
        directValueFiveRepresentativeCut, LayerCut.lowerLayer, replaceAt,
        hrescuedCoordinate, hrescuedCut, hlower0Value, hlower1Value,
        hlower2Value] using
          directOneZeroB_successorFirstSmallFactor c hc))
  · have hlower2Value : lower2 = 1 := by omega
    apply hlowerGood
    exact Or.inr (Or.inl (by
      simpa [layer, cut, directValueFiveRepresentative,
        directValueFiveRepresentativeCut, LayerCut.lowerLayer, replaceAt,
        hrescuedCoordinate, hrescuedCut, hlower0Value, hlower1Value,
        hlower2Value] using
          directOneZeroB_successorMiddleCorridor c hc))
  · have hlower2Value : lower2 = 0 := by omega
    have hupperVertex : layer.IsVertex upperInterface := hedge.1.2.1
    rw [isVertex_iff_of_three_capacities layer upperInterface
        (c + 1 + delta) 2 2 (by
          simp [layer, directValueFiveRepresentative])] at hupperVertex
    rcases hupperVertex with
      ⟨upper0, hupper0, upper1, hupper1, upper2, hupper2,
        rfl, hupperSum⟩
    have hupper0Value : upper0 = c + 2 := by
      have hcut := hedge.2.2
      rw [hrescuedCoordinate, hrescuedCut] at hcut
      simpa [layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate] using hcut
    have hupper12 : upper1 + upper2 = 1 := by
      simp [layer, directValueFiveRepresentative] at hupperSum
      omega
    have hadjacent :
        layer.Adjacent [lower0, lower1, lower2]
          [upper0, upper1, upper2] := by
      simpa [layer, hlower1Value] using hedge.1
    have hcoordinateBounds :=
      adjacent_coordinate_bounds layer
        [lower0, lower1, lower2] [upper0, upper1, upper2]
        hadjacent 1
        (by simp [layer, directValueFiveRepresentative, dimension])
    simp [layer, directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate, hlower1Value,
      hlower2Value] at hcoordinateBounds
    have hupper1Value : upper1 = 1 := by omega
    have hupper2Value : upper2 = 0 := by omega
    apply hupperGood
    left
    apply congrArg rescued.translateUpper
    simp [hupper0Value, hupper1Value, hupper2Value]

/-- The two active-presentation refinements needed by `00b`.  The coarse
displacements alone occur in the literal table, but neither occurs with the
normalized capacity data forced by the whole parent and selected successor
half. -/
private def directZeroZeroBWholeActivePattern
    (half : BoundedCompositionLayer) (left right : Vertex) : Bool :=
  decide ((half.coordinate left 0 : Int) -
      half.coordinate right 0 = -2) &&
    decide ((half.coordinate left 1 : Int) -
      half.coordinate right 1 = 1) &&
    decide ((half.coordinate left 2 : Int) -
      half.coordinate right 2 = 1) &&
    decide (half.coordinate right 2 = 0) &&
    decide (3 ≤ half.capacity 2)

private def directZeroZeroBSuccessorActivePattern
    (half : BoundedCompositionLayer) (left right : Vertex) : Bool :=
  decide ((half.coordinate left 0 : Int) -
      half.coordinate right 0 = -1) &&
    decide ((half.coordinate left 1 : Int) -
      half.coordinate right 1 = 2) &&
    decide ((half.coordinate left 2 : Int) -
      half.coordinate right 2 = -1) &&
    decide (half.coordinate right 0 = half.capacity 0) &&
    decide (half.capacity 1 = 2) &&
    decide (3 ≤ half.capacity 2)

private def directZeroZeroBActivePatternExclusionCheck : Bool :=
  eligibleSmallActivePresentations.all fun presentation =>
    presentation.layer.vertices.all fun left =>
      presentation.layer.vertices.all fun right =>
        !smallFactorStarB presentation.layer left right ||
          (!directZeroZeroBWholeActivePattern presentation.layer left right &&
            !directZeroZeroBSuccessorActivePattern
              presentation.layer left right)

set_option maxHeartbeats 0 in
private theorem directZeroZeroBActivePatternExclusion_checked :
    directZeroZeroBActivePatternExclusionCheck = true := by
  decide

/-- Active normalization subtracts the same attainable minimum from both
coordinates of an actual vertex pair. -/
private theorem direct_normalizePlanarWord_coordinateDifference
    (half : BoundedCompositionLayer) (left right : Vertex)
    (coordinate : Nat) (hdimension : half.dimension = 3)
    (hcoordinate : coordinate < 3)
    (hleft : half.IsVertex left) (hright : half.IsVertex right) :
    (half.normalizePlanar.coordinate (half.normalizePlanarWord left)
          coordinate : Int) -
        half.normalizePlanar.coordinate (half.normalizePlanarWord right)
          coordinate =
      (half.coordinate left coordinate : Int) -
        half.coordinate right coordinate := by
  have hleftCoordinate := coordinate_normalizePlanarWord half left coordinate
    hdimension hcoordinate hleft
  have hrightCoordinate := coordinate_normalizePlanarWord half right coordinate
    hdimension hcoordinate hright
  have hleftMinimum := coordinateMinimum_le_coordinate_of_isVertex half
    coordinate left hdimension hcoordinate hleft
  have hrightMinimum := coordinateMinimum_le_coordinate_of_isVertex half
    coordinate right hdimension hcoordinate hright
  rw [hleftCoordinate, hrightCoordinate]
  omega

/-- Pull the checked `00b` refinements back through active normalization. -/
private theorem directZeroZeroBActivePatterns_excluded
    (half : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hleft : half.IsVertex left) (hright : half.IsVertex right)
    (hsmall : half.SmallFactorStar left right) :
    directZeroZeroBWholeActivePattern half.normalizePlanar
        (half.normalizePlanarWord left) (half.normalizePlanarWord right) =
      false ∧
    directZeroZeroBSuccessorActivePattern half.normalizePlanar
        (half.normalizePlanarWord left) (half.normalizePlanarWord right) =
      false := by
  obtain ⟨presentation, hpresentationMem, hpresentation⟩ :=
    directSmallFactorStar_activePresentation half left right hpositive hproper
      hdimension hleft hright hsmall
  have hleftNormalized :
      presentation.layer.IsVertex (half.normalizePlanarWord left) := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord half left hdimension hleft
  have hrightNormalized :
      presentation.layer.IsVertex (half.normalizePlanarWord right) := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord half right hdimension hright
  have hsmallNormalized :
      presentation.layer.SmallFactorStar
        (half.normalizePlanarWord left) (half.normalizePlanarWord right) := by
    rw [← hpresentation]
    exact (smallFactorStar_normalizePlanarWord_iff half left right hpositive
      hproper hdimension hleft hright).2 hsmall
  have hpresentationChecked :=
    (List.all_eq_true.mp directZeroZeroBActivePatternExclusion_checked)
      presentation hpresentationMem
  have hleftChecked :=
    (List.all_eq_true.mp hpresentationChecked)
      (half.normalizePlanarWord left) hleftNormalized
  have hentry :=
    (List.all_eq_true.mp hleftChecked)
      (half.normalizePlanarWord right) hrightNormalized
  have hsmallB :
      smallFactorStarB presentation.layer
          (half.normalizePlanarWord left)
          (half.normalizePlanarWord right) = true :=
    (smallFactorStarB_eq_true_iff _ _ _).2 hsmallNormalized
  rw [hsmallB] at hentry
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Bool.not_eq_true] at hentry
  rw [hpresentation]
  simpa using hentry

/-- The `00b` whole pair is not a SmallFactor incidence: its only coarse
displacement matches require normalized third capacity two, whereas this
parent has normalized third capacity at least three. -/
private theorem directZeroZeroB_notWholeSmallFactor
    (c delta d : Nat) (hc : 1 ≤ c) (hdelta : 2 ≤ delta) (hd : 3 ≤ d) :
    ¬ (directValueFiveRepresentative c delta 2 d 3).SmallFactorStar
      [c, 2, 1] [c + 2, 1, 0] := by
  let layer := directValueFiveRepresentative c delta 2 d 3
  have hpositive : layer.PositiveCapacities := by
    intro coordinate
    have hcoordinate : coordinate.val < 3 := by
      simpa [layer, directValueFiveRepresentative, dimension] using
        coordinate.isLt
    interval_cases hvalue : coordinate.val <;>
      simp [layer, directValueFiveRepresentative, capacity, hvalue] <;> omega
  have hproper : layer.ProperRank := by
    simp [layer, directValueFiveRepresentative, ProperRank, totalCapacity]
    omega
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hleft : layer.IsVertex [c, 2, 1] := by
    apply (isVertex_iff_of_three_capacities layer [c, 2, 1]
      (c + 1 + delta) 2 d rfl).2
    exact ⟨c, by omega, 2, by omega, 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hright : layer.IsVertex [c + 2, 1, 0] := by
    apply (isVertex_iff_of_three_capacities layer [c + 2, 1, 0]
      (c + 1 + delta) 2 d rfl).2
    exact ⟨c + 2, by omega, 1, by omega, 0, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  intro hsmall
  have hexcluded := directZeroZeroBActivePatterns_excluded layer
    [c, 2, 1] [c + 2, 1, 0] hpositive hproper hdimension hleft hright hsmall
  have hdifference0 :=
    direct_normalizePlanarWord_coordinateDifference layer
      [c, 2, 1] [c + 2, 1, 0] 0 hdimension (by omega) hleft hright
  have hdifference1 :=
    direct_normalizePlanarWord_coordinateDifference layer
      [c, 2, 1] [c + 2, 1, 0] 1 hdimension (by omega) hleft hright
  have hdifference2 :=
    direct_normalizePlanarWord_coordinateDifference layer
      [c, 2, 1] [c + 2, 1, 0] 2 hdimension (by omega) hleft hright
  have hright2 := coordinate_normalizePlanarWord layer [c + 2, 1, 0] 2
    hdimension (by omega) hright
  have hcapacity2 :=
    capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum layer 2
      hdimension (by omega) hproper
  have hdifference0Value :
      (layer.normalizePlanar.coordinate
            (layer.normalizePlanarWord [c, 2, 1]) 0 : Int) -
          layer.normalizePlanar.coordinate
            (layer.normalizePlanarWord [c + 2, 1, 0]) 0 = -2 := by
    rw [hdifference0]
    simp [layer, directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate]
  have hdifference1Value :
      (layer.normalizePlanar.coordinate
            (layer.normalizePlanarWord [c, 2, 1]) 1 : Int) -
          layer.normalizePlanar.coordinate
            (layer.normalizePlanarWord [c + 2, 1, 0]) 1 = 1 := by
    rw [hdifference1]
    simp [layer, directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate]
  have hdifference2Value :
      (layer.normalizePlanar.coordinate
            (layer.normalizePlanarWord [c, 2, 1]) 2 : Int) -
          layer.normalizePlanar.coordinate
            (layer.normalizePlanarWord [c + 2, 1, 0]) 2 = 1 := by
    rw [hdifference2]
    simp [layer, directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate]
  have hright2Zero :
      layer.normalizePlanar.coordinate
          (layer.normalizePlanarWord [c + 2, 1, 0]) 2 = 0 := by
    rw [hright2]
    simp [layer, directValueFiveRepresentative, coordinateMinimum,
      totalCapacity, capacity, BoundedCompositionLayer.coordinate]
  have hcapacity2Lower : 3 ≤ layer.normalizePlanar.capacity 2 := by
    rw [hcapacity2]
    simp [layer, directValueFiveRepresentative, coordinateMinimum,
      coordinateMaximum, totalCapacity, capacity]
    omega
  have hpattern :
      directZeroZeroBWholeActivePattern layer.normalizePlanar
          (layer.normalizePlanarWord [c, 2, 1])
          (layer.normalizePlanarWord [c + 2, 1, 0]) = true := by
    simp only [directZeroZeroBWholeActivePattern, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨⟨⟨hdifference0Value, hdifference1Value⟩,
      hdifference2Value⟩, hright2Zero⟩, hcapacity2Lower⟩
  exact Bool.noConfusion (hpattern.symm.trans hexcluded.1)

/-- The selected `00b` successor lower half is E/C/S-clear.  The same active
refinement now uses middle capacity two and third capacity at least three. -/
private theorem directZeroZeroB_successorLowerClear
    (c d : Nat) (hc : 1 ≤ c) (hd : 3 ≤ d) :
    let half : BoundedCompositionLayer :=
      { capacities := [c + 1, 2, d], rank := c + 3 }
    ¬ half.ECSRejected [c, 2, 1] [c + 1, 0, 2] := by
  dsimp only
  let half : BoundedCompositionLayer :=
    { capacities := [c + 1, 2, d], rank := c + 3 }
  have hpositive : half.PositiveCapacities := by
    intro coordinate
    have hcoordinate : coordinate.val < 3 := by
      simpa [half, dimension] using coordinate.isLt
    interval_cases hvalue : coordinate.val <;>
      simp [half, capacity, hvalue] <;> omega
  have hproper : half.ProperRank := by
    simp [half, ProperRank, totalCapacity]
    omega
  have hdimension : half.dimension = 3 := by simp [half, dimension]
  have hleft : half.IsVertex [c, 2, 1] := by
    apply (isVertex_iff_of_three_capacities half [c, 2, 1]
      (c + 1) 2 d rfl).2
    exact ⟨c, by omega, 2, by omega, 1, by omega, rfl, by simp [half]⟩
  have hright : half.IsVertex [c + 1, 0, 2] := by
    apply (isVertex_iff_of_three_capacities half [c + 1, 0, 2]
      (c + 1) 2 d rfl).2
    exact ⟨c + 1, by omega, 0, by omega, 2, by omega, rfl, by simp [half]⟩
  rintro (hequal | hcorridor | hsmall)
  · simp at hequal
  · rcases hcorridor with ⟨_, _, _, _, view, _, hrow, _, _, _, _⟩
    cases view <;>
      simp [BoundedCompositionLayer.coordinate,
        OrderedPlanarView.rowCoordinate] at hrow
  · have hexcluded := directZeroZeroBActivePatterns_excluded half
      [c, 2, 1] [c + 1, 0, 2] hpositive hproper hdimension hleft hright hsmall
    have hdifference0 :=
      direct_normalizePlanarWord_coordinateDifference half
        [c, 2, 1] [c + 1, 0, 2] 0 hdimension (by omega) hleft hright
    have hdifference1 :=
      direct_normalizePlanarWord_coordinateDifference half
        [c, 2, 1] [c + 1, 0, 2] 1 hdimension (by omega) hleft hright
    have hdifference2 :=
      direct_normalizePlanarWord_coordinateDifference half
        [c, 2, 1] [c + 1, 0, 2] 2 hdimension (by omega) hleft hright
    have hright0 := coordinate_normalizePlanarWord half [c + 1, 0, 2] 0
      hdimension (by omega) hright
    have hcapacity0 :=
      capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum half 0
        hdimension (by omega) hproper
    have hcapacity1 :=
      capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum half 1
        hdimension (by omega) hproper
    have hcapacity2 :=
      capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum half 2
        hdimension (by omega) hproper
    have hdifference0Value :
        (half.normalizePlanar.coordinate
              (half.normalizePlanarWord [c, 2, 1]) 0 : Int) -
            half.normalizePlanar.coordinate
              (half.normalizePlanarWord [c + 1, 0, 2]) 0 = -1 := by
      rw [hdifference0]
      simp [half, BoundedCompositionLayer.coordinate]
    have hdifference1Value :
        (half.normalizePlanar.coordinate
              (half.normalizePlanarWord [c, 2, 1]) 1 : Int) -
            half.normalizePlanar.coordinate
              (half.normalizePlanarWord [c + 1, 0, 2]) 1 = 2 := by
      rw [hdifference1]
      simp [half, BoundedCompositionLayer.coordinate]
    have hdifference2Value :
        (half.normalizePlanar.coordinate
              (half.normalizePlanarWord [c, 2, 1]) 2 : Int) -
            half.normalizePlanar.coordinate
              (half.normalizePlanarWord [c + 1, 0, 2]) 2 = -1 := by
      rw [hdifference2]
      simp [half, BoundedCompositionLayer.coordinate]
    have hright0Maximum :
        half.normalizePlanar.coordinate
            (half.normalizePlanarWord [c + 1, 0, 2]) 0 =
          half.normalizePlanar.capacity 0 := by
      rw [hright0, hcapacity0]
      simp [half, coordinateMinimum, coordinateMaximum, totalCapacity,
        capacity, BoundedCompositionLayer.coordinate]
    have hcapacity1Value : half.normalizePlanar.capacity 1 = 2 := by
      rw [hcapacity1]
      simp [half, coordinateMinimum, coordinateMaximum, totalCapacity,
        capacity]
      omega
    have hcapacity2Lower : 3 ≤ half.normalizePlanar.capacity 2 := by
      rw [hcapacity2]
      simp [half, coordinateMinimum, coordinateMaximum, totalCapacity,
        capacity]
      omega
    have hpattern :
        directZeroZeroBSuccessorActivePattern half.normalizePlanar
            (half.normalizePlanarWord [c, 2, 1])
            (half.normalizePlanarWord [c + 1, 0, 2]) = true := by
      simp only [directZeroZeroBSuccessorActivePattern, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨hdifference0Value, hdifference1Value⟩,
        hdifference2Value⟩, hright0Maximum⟩, hcapacity1Value⟩,
        hcapacity2Lower⟩
    exact Bool.noConfusion (hpattern.symm.trans hexcluded.2)

/-- The `00b` whole pair is clear: it has no shared coordinate for a
Corridor and the active-presentation refinement excludes SmallFactor. -/
private theorem directNotWholeBadStar_zeroZeroB
    (c delta d : Nat) (hc : 1 ≤ c) (hdelta : 2 ≤ delta) (hd : 3 ≤ d) :
    ¬ (directValueFiveRepresentative c delta 2 d 3).BadStar
      [c, 2, 1] [c + 2, 1, 0] := by
  rintro (hcorridor | hsmall)
  · rcases hcorridor with ⟨_, _, _, _, view, _, hrow, _, _, _, _⟩
    cases view <;>
      simp [BoundedCompositionLayer.coordinate,
        OrderedPlanarView.rowCoordinate] at hrow
  · exact directZeroZeroB_notWholeSmallFactor c delta d hc hdelta hd hsmall

/-- The rank-one upper corner used by the `00d` and `01c` successor edges
is E/C/S-clear in both endpoint orientations. -/
private theorem directRankOneCorner_notECSRejected
    (a b d : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    let half : BoundedCompositionLayer :=
      { capacities := [a, b, d], rank := 1 }
    (¬ half.ECSRejected [0, 0, 1] [0, 1, 0]) ∧
      (¬ half.ECSRejected [0, 1, 0] [0, 0, 1]) := by
  dsimp only
  let half : BoundedCompositionLayer :=
    { capacities := [a, b, d], rank := 1 }
  have hpositive : half.PositiveCapacities := by
    intro coordinate
    have hcoordinate : coordinate.val < 3 := by
      simpa [half, dimension] using coordinate.isLt
    interval_cases hvalue : coordinate.val <;>
      simp [half, capacity, hvalue] <;> omega
  have hproper : half.ProperRank := by
    simp [half, ProperRank, totalCapacity]
    omega
  have hdimension : half.dimension = 3 := by simp [half, dimension]
  have hleft : half.IsVertex [0, 0, 1] := by
    apply (isVertex_iff_of_three_capacities half [0, 0, 1]
      a b d rfl).2
    exact ⟨0, by omega, 0, by omega, 1, by omega, rfl, by simp [half]⟩
  have hright : half.IsVertex [0, 1, 0] := by
    apply (isVertex_iff_of_three_capacities half [0, 1, 0]
      a b d rfl).2
    exact ⟨0, by omega, 1, by omega, 0, by omega, rfl, by simp [half]⟩
  have hforward : ¬ half.ECSRejected [0, 0, 1] [0, 1, 0] := by
    rintro (hequal | hcorridor | hsmall)
    · simp at hequal
    · rcases hcorridor with
        ⟨_, _, _, _, view, _, hrow, hlower, _, _, _⟩
      cases view <;>
        simp [half, BoundedCompositionLayer.coordinate, rowLower, capacity,
          OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate] at hrow hlower <;> omega
    · have hdisplacement := directSmallFactorStar_displacement half
        [0, 0, 1] [0, 1, 0] hpositive hproper hdimension hleft hright hsmall
      simp [directSmallFactorDisplacementAllowed, half,
        BoundedCompositionLayer.coordinate] at hdisplacement
  refine ⟨hforward, ?_⟩
  rintro (hequal | hcorridor | hsmall)
  · exact hforward (Or.inl hequal.symm)
  · exact hforward (Or.inr (Or.inl
      (corridor_symm half [0, 1, 0] [0, 0, 1] hcorridor)))
  · exact hforward (Or.inr (Or.inr
      (smallFactorStar_symm half [0, 1, 0] [0, 0, 1] hsmall)))

/-- The explicit good successor edge for orientation `00b`. -/
private theorem directGoodImmediateSuccessor_zeroZeroB
    (c delta d : Nat) (hc : 1 ≤ c) (hdelta : 2 ≤ delta) (hd : 3 ≤ d) :
    HasGoodImmediateSuccessor
      (directValueFiveRepresentativeCut c delta 2 d 3)
      [c, 2, 1] [c + 2, 1, 0] := by
  let layer := directValueFiveRepresentative c delta 2 d 3
  let cut := directValueFiveRepresentativeCut c delta 2 d 3
  let rescued : LayerCut layer :=
    { coordinate := 0
      coordinate_lt_dimension := by
        simp [layer, directValueFiveRepresentative, dimension]
      cut := c + 1
      cut_lt_capacity := by
        simp [layer, directValueFiveRepresentative, capacity]
        omega }
  have hleft : layer.IsVertex [c, 2, 1] := by
    apply (isVertex_iff_of_three_capacities layer [c, 2, 1]
      (c + 1 + delta) 2 d rfl).2
    exact ⟨c, by omega, 2, by omega, 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hright : layer.IsVertex [c + 2, 1, 0] := by
    apply (isVertex_iff_of_three_capacities layer [c + 2, 1, 0]
      (c + 1 + delta) 2 d rfl).2
    exact ⟨c + 2, by omega, 1, by omega, 0, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hlowerInterface : layer.IsVertex [c + 1, 0, 2] := by
    apply (isVertex_iff_of_three_capacities layer [c + 1, 0, 2]
      (c + 1 + delta) 2 d rfl).2
    exact ⟨c + 1, by omega, 0, by omega, 2, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hupperInterface : layer.IsVertex [c + 2, 0, 1] := by
    apply (isVertex_iff_of_three_capacities layer [c + 2, 0, 1]
      (c + 1 + delta) 2 d rfl).2
    exact ⟨c + 2, by omega, 0, by omega, 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  refine ⟨rescued, ⟨rfl, by
      simp [rescued, cut, directValueFiveRepresentativeCut]⟩, ?_, ?_⟩
  · refine ⟨⟨⟨hleft, ?_⟩, ⟨hright, ?_⟩⟩, ?_, ?_⟩
    · simp [rescued, layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate]
    · simp [rescued, layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate]
    · simp [rescued, layer, directValueFiveRepresentative, t0,
        totalCapacity, capacity]
      omega
    · simp [rescued, layer, directValueFiveRepresentative, t1, capacity]
      omega
  · refine ⟨[c + 1, 0, 2], [c + 2, 0, 1], ?_, ?_, ?_⟩
    · exact crossingEdge_zero_gain_loss_two layer (c + 1) 0 2 rescued
        (by simp [layer, directValueFiveRepresentative, dimension])
        rfl rfl hlowerInterface hupperInterface (by omega)
    · simpa [rescued, layer, directValueFiveRepresentative,
        LayerCut.lowerLayer, replaceAt] using
        directZeroZeroB_successorLowerClear c d hc hd
    · simpa [rescued, layer, directValueFiveRepresentative,
        LayerCut.upperLayer, LayerCut.translateUpper, replaceAt,
        BoundedCompositionLayer.coordinate, capacity] using
        (directRankOneCorner_notECSRejected (delta - 1) 2 d
          (by omega) (by omega) (by omega)).1

/-- The `00d` whole pair has no shared coordinate, and its displacement is
absent from the eligible SmallFactor presentations. -/
private theorem directNotWholeBadStar_zeroZeroD
    (delta d : Nat) (hdelta : 2 ≤ delta) (hd : 4 ≤ d) :
    ¬ (directValueFiveRepresentative 1 delta 2 d 3).BadStar
      [0, 1, 3] [3, 0, 1] := by
  let layer := directValueFiveRepresentative 1 delta 2 d 3
  have hleft : layer.IsVertex [0, 1, 3] := by
    apply (isVertex_iff_of_three_capacities layer [0, 1, 3]
      (2 + delta) 2 d rfl).2
    exact ⟨0, by omega, 1, by omega, 3, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hright : layer.IsVertex [3, 0, 1] := by
    apply (isVertex_iff_of_three_capacities layer [3, 0, 1]
      (2 + delta) 2 d rfl).2
    exact ⟨3, by omega, 0, by omega, 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  rintro (hcorridor | hsmall)
  · rcases hcorridor with ⟨_, _, _, _, view, _, hrow, _, _, _, _⟩
    cases view <;>
      simp [layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate,
        OrderedPlanarView.rowCoordinate] at hrow
  · have hpositive : layer.PositiveCapacities := by
      intro coordinate
      have hcoordinate : coordinate.val < 3 := by
        simpa [layer, directValueFiveRepresentative, dimension] using
          coordinate.isLt
      interval_cases hvalue : coordinate.val <;>
        simp [layer, directValueFiveRepresentative, capacity, hvalue] <;> omega
    have hproper : layer.ProperRank := by
      simp [layer, directValueFiveRepresentative, ProperRank, totalCapacity]
      omega
    have hdisplacement := directSmallFactorStar_displacement layer
      [0, 1, 3] [3, 0, 1] hpositive hproper
      (by simp [layer, directValueFiveRepresentative, dimension])
      hleft hright hsmall
    simp [directSmallFactorDisplacementAllowed, layer,
      directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate] at hdisplacement

/-- The `01c` whole pair likewise has no shared coordinate and no eligible
SmallFactor displacement. -/
private theorem directNotWholeBadStar_zeroOneC
    (delta b d : Nat) (hdelta : 2 ≤ delta) (hb : 4 ≤ b) (hd : 3 ≤ d) :
    ¬ (directValueFiveRepresentative 1 delta b d 3).BadStar
      [0, 3, 1] [3, 1, 0] := by
  let layer := directValueFiveRepresentative 1 delta b d 3
  have hleft : layer.IsVertex [0, 3, 1] := by
    apply (isVertex_iff_of_three_capacities layer [0, 3, 1]
      (2 + delta) b d rfl).2
    exact ⟨0, by omega, 3, by omega, 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hright : layer.IsVertex [3, 1, 0] := by
    apply (isVertex_iff_of_three_capacities layer [3, 1, 0]
      (2 + delta) b d rfl).2
    exact ⟨3, by omega, 1, by omega, 0, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  rintro (hcorridor | hsmall)
  · rcases hcorridor with ⟨_, _, _, _, view, _, hrow, _, _, _, _⟩
    cases view <;>
      simp [layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate,
        OrderedPlanarView.rowCoordinate] at hrow
  · have hpositive : layer.PositiveCapacities := by
      intro coordinate
      have hcoordinate : coordinate.val < 3 := by
        simpa [layer, directValueFiveRepresentative, dimension] using
          coordinate.isLt
      interval_cases hvalue : coordinate.val <;>
        simp [layer, directValueFiveRepresentative, capacity, hvalue] <;> omega
    have hproper : layer.ProperRank := by
      simp [layer, directValueFiveRepresentative, ProperRank, totalCapacity]
      omega
    have hdisplacement := directSmallFactorStar_displacement layer
      [0, 3, 1] [3, 1, 0] hpositive hproper
      (by simp [layer, directValueFiveRepresentative, dimension])
      hleft hright hsmall
    simp [directSmallFactorDisplacementAllowed, layer,
      directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate] at hdisplacement

/-- The selected `00d` successor lower half is E/C/S-clear. -/
private theorem directZeroZeroD_successorLowerClear
    (d : Nat) (hd : 4 ≤ d) :
    let half : BoundedCompositionLayer :=
      { capacities := [2, 2, d], rank := 4 }
    ¬ half.ECSRejected [0, 1, 3] [2, 2, 0] := by
  dsimp only
  let half : BoundedCompositionLayer :=
    { capacities := [2, 2, d], rank := 4 }
  have hpositive : half.PositiveCapacities := by
    intro coordinate
    have hcoordinate : coordinate.val < 3 := by
      simpa [half, dimension] using coordinate.isLt
    interval_cases hvalue : coordinate.val <;>
      simp [half, capacity, hvalue] <;> omega
  have hproper : half.ProperRank := by
    simp [half, ProperRank, totalCapacity]
    omega
  have hdimension : half.dimension = 3 := by simp [half, dimension]
  have hleft : half.IsVertex [0, 1, 3] := by
    apply (isVertex_iff_of_three_capacities half [0, 1, 3]
      2 2 d rfl).2
    exact ⟨0, by omega, 1, by omega, 3, by omega, rfl, by simp [half]⟩
  have hright : half.IsVertex [2, 2, 0] := by
    apply (isVertex_iff_of_three_capacities half [2, 2, 0]
      2 2 d rfl).2
    exact ⟨2, by omega, 2, by omega, 0, by omega, rfl, by simp [half]⟩
  rintro (hequal | hcorridor | hsmall)
  · simp at hequal
  · rcases hcorridor with ⟨_, _, _, _, view, _, hrow, _, _, _, _⟩
    cases view <;>
      simp [BoundedCompositionLayer.coordinate,
        OrderedPlanarView.rowCoordinate] at hrow
  · have hdisplacement := directSmallFactorStar_displacement half
      [0, 1, 3] [2, 2, 0] hpositive hproper hdimension hleft hright hsmall
    simp [directSmallFactorDisplacementAllowed, half,
      BoundedCompositionLayer.coordinate] at hdisplacement

/-- The selected `01c` successor lower half is E/C/S-clear. -/
private theorem directZeroOneC_successorLowerClear
    (b d : Nat) (hb : 4 ≤ b) (hd : 3 ≤ d) :
    let half : BoundedCompositionLayer :=
      { capacities := [2, b, d], rank := 4 }
    ¬ half.ECSRejected [0, 3, 1] [2, 0, 2] := by
  dsimp only
  let half : BoundedCompositionLayer :=
    { capacities := [2, b, d], rank := 4 }
  have hpositive : half.PositiveCapacities := by
    intro coordinate
    have hcoordinate : coordinate.val < 3 := by
      simpa [half, dimension] using coordinate.isLt
    interval_cases hvalue : coordinate.val <;>
      simp [half, capacity, hvalue] <;> omega
  have hproper : half.ProperRank := by
    simp [half, ProperRank, totalCapacity]
    omega
  have hdimension : half.dimension = 3 := by simp [half, dimension]
  have hleft : half.IsVertex [0, 3, 1] := by
    apply (isVertex_iff_of_three_capacities half [0, 3, 1]
      2 b d rfl).2
    exact ⟨0, by omega, 3, by omega, 1, by omega, rfl, by simp [half]⟩
  have hright : half.IsVertex [2, 0, 2] := by
    apply (isVertex_iff_of_three_capacities half [2, 0, 2]
      2 b d rfl).2
    exact ⟨2, by omega, 0, by omega, 2, by omega, rfl, by simp [half]⟩
  rintro (hequal | hcorridor | hsmall)
  · simp at hequal
  · rcases hcorridor with ⟨_, _, _, _, view, _, hrow, _, _, _, _⟩
    cases view <;>
      simp [BoundedCompositionLayer.coordinate,
        OrderedPlanarView.rowCoordinate] at hrow
  · have hdisplacement := directSmallFactorStar_displacement half
      [0, 3, 1] [2, 0, 2] hpositive hproper hdimension hleft hright hsmall
    simp [directSmallFactorDisplacementAllowed, half,
      BoundedCompositionLayer.coordinate] at hdisplacement

/-- The explicit good successor edge for orientation `00d`. -/
private theorem directGoodImmediateSuccessor_zeroZeroD
    (delta d : Nat) (hdelta : 2 ≤ delta) (hd : 4 ≤ d) :
    HasGoodImmediateSuccessor
      (directValueFiveRepresentativeCut 1 delta 2 d 3)
      [0, 1, 3] [3, 0, 1] := by
  let layer := directValueFiveRepresentative 1 delta 2 d 3
  let cut := directValueFiveRepresentativeCut 1 delta 2 d 3
  let rescued : LayerCut layer :=
    { coordinate := 0
      coordinate_lt_dimension := by
        simp [layer, directValueFiveRepresentative, dimension]
      cut := 2
      cut_lt_capacity := by
        simp [layer, directValueFiveRepresentative, capacity]
        omega }
  have hleft : layer.IsVertex [0, 1, 3] := by
    apply (isVertex_iff_of_three_capacities layer [0, 1, 3]
      (2 + delta) 2 d rfl).2
    exact ⟨0, by omega, 1, by omega, 3, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hright : layer.IsVertex [3, 0, 1] := by
    apply (isVertex_iff_of_three_capacities layer [3, 0, 1]
      (2 + delta) 2 d rfl).2
    exact ⟨3, by omega, 0, by omega, 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hlowerInterface : layer.IsVertex [2, 2, 0] := by
    apply (isVertex_iff_of_three_capacities layer [2, 2, 0]
      (2 + delta) 2 d rfl).2
    exact ⟨2, by omega, 2, by omega, 0, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hupperInterface : layer.IsVertex [3, 1, 0] := by
    apply (isVertex_iff_of_three_capacities layer [3, 1, 0]
      (2 + delta) 2 d rfl).2
    exact ⟨3, by omega, 1, by omega, 0, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  refine ⟨rescued, ⟨rfl, by
      simp [rescued, cut, directValueFiveRepresentativeCut]⟩, ?_, ?_⟩
  · refine ⟨⟨⟨hleft, ?_⟩, ⟨hright, ?_⟩⟩, ?_, ?_⟩
    · simp [rescued, layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate]
    · simp [rescued, layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate]
    · simp [rescued, layer, directValueFiveRepresentative, t0,
        totalCapacity, capacity]
      omega
    · simp [rescued, layer, directValueFiveRepresentative, t1, capacity]
      omega
  · refine ⟨[2, 2, 0], [3, 1, 0], ?_, ?_, ?_⟩
    · exact crossingEdge_zero_gain_loss_one layer 2 2 0 rescued
        (by simp [layer, directValueFiveRepresentative, dimension])
        rfl rfl hlowerInterface hupperInterface (by omega)
    · simpa [rescued, layer, directValueFiveRepresentative,
        LayerCut.lowerLayer, replaceAt] using
        directZeroZeroD_successorLowerClear d hd
    · simpa [rescued, layer, directValueFiveRepresentative,
        LayerCut.upperLayer, LayerCut.translateUpper, replaceAt,
        BoundedCompositionLayer.coordinate, capacity] using
        (directRankOneCorner_notECSRejected (delta - 1) 2 d
          (by omega) (by omega) (by omega)).2

/-- The explicit good successor edge for orientation `01c`. -/
private theorem directGoodImmediateSuccessor_zeroOneC
    (delta b d : Nat) (hdelta : 2 ≤ delta) (hb : 4 ≤ b) (hd : 3 ≤ d) :
    HasGoodImmediateSuccessor
      (directValueFiveRepresentativeCut 1 delta b d 3)
      [0, 3, 1] [3, 1, 0] := by
  let layer := directValueFiveRepresentative 1 delta b d 3
  let cut := directValueFiveRepresentativeCut 1 delta b d 3
  let rescued : LayerCut layer :=
    { coordinate := 0
      coordinate_lt_dimension := by
        simp [layer, directValueFiveRepresentative, dimension]
      cut := 2
      cut_lt_capacity := by
        simp [layer, directValueFiveRepresentative, capacity]
        omega }
  have hleft : layer.IsVertex [0, 3, 1] := by
    apply (isVertex_iff_of_three_capacities layer [0, 3, 1]
      (2 + delta) b d rfl).2
    exact ⟨0, by omega, 3, by omega, 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hright : layer.IsVertex [3, 1, 0] := by
    apply (isVertex_iff_of_three_capacities layer [3, 1, 0]
      (2 + delta) b d rfl).2
    exact ⟨3, by omega, 1, by omega, 0, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hlowerInterface : layer.IsVertex [2, 0, 2] := by
    apply (isVertex_iff_of_three_capacities layer [2, 0, 2]
      (2 + delta) b d rfl).2
    exact ⟨2, by omega, 0, by omega, 2, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hupperInterface : layer.IsVertex [3, 0, 1] := by
    apply (isVertex_iff_of_three_capacities layer [3, 0, 1]
      (2 + delta) b d rfl).2
    exact ⟨3, by omega, 0, by omega, 1, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  refine ⟨rescued, ⟨rfl, by
      simp [rescued, cut, directValueFiveRepresentativeCut]⟩, ?_, ?_⟩
  · refine ⟨⟨⟨hleft, ?_⟩, ⟨hright, ?_⟩⟩, ?_, ?_⟩
    · simp [rescued, layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate]
    · simp [rescued, layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate]
    · simp [rescued, layer, directValueFiveRepresentative, t0,
        totalCapacity, capacity]
      omega
    · simp [rescued, layer, directValueFiveRepresentative, t1, capacity]
      omega
  · refine ⟨[2, 0, 2], [3, 0, 1], ?_, ?_, ?_⟩
    · exact crossingEdge_zero_gain_loss_two layer 2 0 2 rescued
        (by simp [layer, directValueFiveRepresentative, dimension])
        rfl rfl hlowerInterface hupperInterface (by omega)
    · simpa [rescued, layer, directValueFiveRepresentative,
        LayerCut.lowerLayer, replaceAt] using
        directZeroOneC_successorLowerClear b d hb hd
    · simpa [rescued, layer, directValueFiveRepresentative,
        LayerCut.upperLayer, LayerCut.translateUpper, replaceAt,
        BoundedCompositionLayer.coordinate, capacity] using
        (directRankOneCorner_notECSRejected (delta - 1) b d
          (by omega) (by omega) (by omega)).1

/-- Lemma S, orientation `00a`. -/
theorem directPositionCaseSemantics_zeroZeroA
    (c delta d residualRank : Nat)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta)
    (hresidual : 2 ≤ residualRank) (hd : residualRank ≤ d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta 1 d residualRank)
        [c, 1, residualRank - 1]
        [c + 1, 0, residualRank - 1]) :
    (directValueFiveRepresentative c delta 1 d residualRank).BadStar
        [c, 1, residualRank - 1] [c + 1, 0, residualRank - 1] ∧
      IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta 1 d residualRank)
        [c, 1, residualRank - 1] [c + 1, 0, residualRank - 1] ∧
      ¬ HasGoodImmediateSuccessor
        (directValueFiveRepresentativeCut c delta 1 d residualRank)
        [c, 1, residualRank - 1] [c + 1, 0, residualRank - 1] ∧
      ¬ ThinProperRailNormalizedDiagonalNormalForm
        (directValueFiveRepresentative c delta 1 d residualRank)
        [c, 1, residualRank - 1] [c + 1, 0, residualRank - 1] := by
  have hresidualBounds : 2 ≤ residualRank ∧ residualRank < 1 + d := by
    omega
  have hsole :
      IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta 1 d residualRank)
        [c, 1, residualRank - 1] [c + 1, 0, residualRank - 1] :=
    (directSole_iff c delta 1 d residualRank
      [c, 1, residualRank - 1] [c + 1, 0, residualRank - 1]
      hc hdelta hresidualBounds hextremal).2 (by
        left
        simp [directValueFiveRepresentative, coordinate])
  refine ⟨directWholeBadStar_zeroZeroA c delta d residualRank hc hdelta
    hresidual hd, hsole,
    direct_noGoodImmediateSuccessor_of_sole _ _ _ hsole, ?_⟩
  have hleft := hextremal.1.1.1.1
  have hright := hextremal.1.1.2.1
  apply direct_notNormalizedDiagonal_of_smallDisplacements
    (directValueFiveRepresentative c delta 1 d residualRank)
    [c, 1, residualRank - 1] [c + 1, 0, residualRank - 1]
    (by simp [directValueFiveRepresentative, dimension])
    hleft hright
  intro coordinate hcoordinate
  interval_cases coordinate <;>
    simp [directValueFiveRepresentative, BoundedCompositionLayer.coordinate] <;>
    omega

/-- Lemma S, orientation `00c`. -/
theorem directPositionCaseSemantics_zeroZeroC
    (residualRank d : Nat) (hresidual : 4 ≤ residualRank)
    (hd : residualRank + 1 ≤ d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 1 2 d residualRank)
        [0, 1, residualRank] [3, 1, residualRank - 3]) :
    ¬ (directValueFiveRepresentative 1 1 2 d residualRank).BadStar
        [0, 1, residualRank] [3, 1, residualRank - 3] ∧
      IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 1 2 d residualRank)
        [0, 1, residualRank] [3, 1, residualRank - 3] ∧
      ¬ HasGoodImmediateSuccessor
        (directValueFiveRepresentativeCut 1 1 2 d residualRank)
        [0, 1, residualRank] [3, 1, residualRank - 3] ∧
      ThinProperRailNormalizedDiagonalNormalForm
        (directValueFiveRepresentative 1 1 2 d residualRank)
        [0, 1, residualRank] [3, 1, residualRank - 3] := by
  have hsole :
      IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 1 2 d residualRank)
        [0, 1, residualRank] [3, 1, residualRank - 3] :=
    (directSole_iff 1 1 2 d residualRank
      [0, 1, residualRank] [3, 1, residualRank - 3]
      (by omega) (by omega) (by omega) hextremal).2 (Or.inr (Or.inl rfl))
  exact ⟨directNotWholeBadStar_zeroZeroC residualRank d hresidual hd,
    hsole, direct_noGoodImmediateSuccessor_of_sole _ _ _ hsole,
    directNormalizedDiagonal_zeroZeroC residualRank d hresidual hd⟩

/-- Lemma S, orientation `10a`. -/
theorem directPositionCaseSemantics_oneZeroA
    (c b d : Nat) (hc : 1 ≤ c) (hb : 3 ≤ b) (hd : 2 ≤ d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c 1 b d (b + d - 1))
        [c, b, d - 1] [c + 2, b - 2, d - 1]) :
    (directValueFiveRepresentative c 1 b d (b + d - 1)).BadStar
        [c, b, d - 1] [c + 2, b - 2, d - 1] ∧
      IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut c 1 b d (b + d - 1))
        [c, b, d - 1] [c + 2, b - 2, d - 1] ∧
      ¬ HasGoodImmediateSuccessor
        (directValueFiveRepresentativeCut c 1 b d (b + d - 1))
        [c, b, d - 1] [c + 2, b - 2, d - 1] ∧
      ¬ ThinProperRailNormalizedDiagonalNormalForm
        (directValueFiveRepresentative c 1 b d (b + d - 1))
        [c, b, d - 1] [c + 2, b - 2, d - 1] := by
  have hsole :
      IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut c 1 b d (b + d - 1))
        [c, b, d - 1] [c + 2, b - 2, d - 1] :=
    (directSole_iff c 1 b d (b + d - 1)
      [c, b, d - 1] [c + 2, b - 2, d - 1]
      hc (by omega) (by omega) hextremal).2 (Or.inr (Or.inl rfl))
  refine ⟨directWholeBadStar_oneZeroA c b d hc hb hd, hsole,
    direct_noGoodImmediateSuccessor_of_sole _ _ _ hsole, ?_⟩
  apply direct_notNormalizedDiagonal_of_smallDisplacements
    (directValueFiveRepresentative c 1 b d (b + d - 1))
    [c, b, d - 1] [c + 2, b - 2, d - 1]
    (by simp [directValueFiveRepresentative, dimension])
    hextremal.1.1.1.1 hextremal.1.1.2.1
  intro coordinate hcoordinate
  interval_cases coordinate <;>
    simp [BoundedCompositionLayer.coordinate] <;> omega

/-- Lemma S, orientation `01a`. -/
theorem directPositionCaseSemantics_zeroOneA
    (delta b d : Nat) (hdelta : 1 ≤ delta) (hb : 3 ≤ b) (hd : 2 ≤ d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta b d 2)
        [0, 2, 1] [2, 0, 1]) :
    (directValueFiveRepresentative 1 delta b d 2).BadStar
        [0, 2, 1] [2, 0, 1] ∧
      IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta b d 2)
        [0, 2, 1] [2, 0, 1] ∧
      ¬ HasGoodImmediateSuccessor
        (directValueFiveRepresentativeCut 1 delta b d 2)
        [0, 2, 1] [2, 0, 1] ∧
      ¬ ThinProperRailNormalizedDiagonalNormalForm
        (directValueFiveRepresentative 1 delta b d 2)
        [0, 2, 1] [2, 0, 1] := by
  have hsole :
      IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta b d 2)
        [0, 2, 1] [2, 0, 1] :=
    (directSole_iff 1 delta b d 2 [0, 2, 1] [2, 0, 1]
      (by omega) hdelta (by omega) hextremal).2 (Or.inr (Or.inr rfl))
  refine ⟨directWholeBadStar_zeroOneA delta b d hdelta hb hd, hsole,
    direct_noGoodImmediateSuccessor_of_sole _ _ _ hsole, ?_⟩
  apply direct_notNormalizedDiagonal_of_smallDisplacements
    (directValueFiveRepresentative 1 delta b d 2)
    [0, 2, 1] [2, 0, 1]
    (by simp [directValueFiveRepresentative, dimension])
    hextremal.1.1.1.1 hextremal.1.1.2.1
  intro coordinate hcoordinate
  interval_cases coordinate <;>
    simp [BoundedCompositionLayer.coordinate] <;> omega

/-- Lemma S, orientation `00b`. -/
theorem directPositionCaseSemantics_zeroZeroB
    (c delta d : Nat) (hc : 1 ≤ c) (hdelta : 2 ≤ delta) (hd : 3 ≤ d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta 2 d 3)
        [c, 2, 1] [c + 2, 1, 0]) :
    ¬ (directValueFiveRepresentative c delta 2 d 3).BadStar
        [c, 2, 1] [c + 2, 1, 0] ∧
      ¬ IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta 2 d 3)
        [c, 2, 1] [c + 2, 1, 0] ∧
      HasGoodImmediateSuccessor
        (directValueFiveRepresentativeCut c delta 2 d 3)
        [c, 2, 1] [c + 2, 1, 0] ∧
      ¬ ThinProperRailNormalizedDiagonalNormalForm
        (directValueFiveRepresentative c delta 2 d 3)
        [c, 2, 1] [c + 2, 1, 0] := by
  have hnotSole :
      ¬ IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta 2 d 3)
        [c, 2, 1] [c + 2, 1, 0] := by
    intro hsole
    have hatoms :=
      (directSole_iff c delta 2 d 3 [c, 2, 1] [c + 2, 1, 0]
        hc (by omega) (by omega) hextremal).1 hsole
    simp [directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate] at hatoms
    omega
  refine ⟨directNotWholeBadStar_zeroZeroB c delta d hc hdelta hd,
    hnotSole, directGoodImmediateSuccessor_zeroZeroB c delta d hc hdelta hd,
    ?_⟩
  apply direct_notNormalizedDiagonal_of_noEqualCoordinate
    (directValueFiveRepresentative c delta 2 d 3)
    [c, 2, 1] [c + 2, 1, 0]
    (by simp [directValueFiveRepresentative, dimension])
    hextremal.1.1.1.1 hextremal.1.1.2.1
  intro coordinate hcoordinate
  interval_cases coordinate <;>
    simp [BoundedCompositionLayer.coordinate] <;> omega

/-- Lemma S, orientation `00d`. -/
theorem directPositionCaseSemantics_zeroZeroD
    (delta d : Nat) (hdelta : 2 ≤ delta) (hd : 4 ≤ d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta 2 d 3)
        [0, 1, 3] [3, 0, 1]) :
    ¬ (directValueFiveRepresentative 1 delta 2 d 3).BadStar
        [0, 1, 3] [3, 0, 1] ∧
      ¬ IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta 2 d 3)
        [0, 1, 3] [3, 0, 1] ∧
      HasGoodImmediateSuccessor
        (directValueFiveRepresentativeCut 1 delta 2 d 3)
        [0, 1, 3] [3, 0, 1] ∧
      ¬ ThinProperRailNormalizedDiagonalNormalForm
        (directValueFiveRepresentative 1 delta 2 d 3)
        [0, 1, 3] [3, 0, 1] := by
  have hnotSole :
      ¬ IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta 2 d 3)
        [0, 1, 3] [3, 0, 1] := by
    intro hsole
    have hatoms :=
      (directSole_iff 1 delta 2 d 3 [0, 1, 3] [3, 0, 1]
        (by omega) (by omega) (by omega) hextremal).1 hsole
    simp [directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate] at hatoms
    omega
  refine ⟨directNotWholeBadStar_zeroZeroD delta d hdelta hd,
    hnotSole, directGoodImmediateSuccessor_zeroZeroD delta d hdelta hd, ?_⟩
  apply direct_notNormalizedDiagonal_of_noEqualCoordinate
    (directValueFiveRepresentative 1 delta 2 d 3)
    [0, 1, 3] [3, 0, 1]
    (by simp [directValueFiveRepresentative, dimension])
    hextremal.1.1.1.1 hextremal.1.1.2.1
  intro coordinate hcoordinate
  interval_cases coordinate <;>
    simp [BoundedCompositionLayer.coordinate]

/-- Lemma S, orientation `01c`. -/
theorem directPositionCaseSemantics_zeroOneC
    (delta b d : Nat) (hdelta : 2 ≤ delta) (hb : 4 ≤ b) (hd : 3 ≤ d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta b d 3)
        [0, 3, 1] [3, 1, 0]) :
    ¬ (directValueFiveRepresentative 1 delta b d 3).BadStar
        [0, 3, 1] [3, 1, 0] ∧
      ¬ IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta b d 3)
        [0, 3, 1] [3, 1, 0] ∧
      HasGoodImmediateSuccessor
        (directValueFiveRepresentativeCut 1 delta b d 3)
        [0, 3, 1] [3, 1, 0] ∧
      ¬ ThinProperRailNormalizedDiagonalNormalForm
        (directValueFiveRepresentative 1 delta b d 3)
        [0, 3, 1] [3, 1, 0] := by
  have hnotSole :
      ¬ IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta b d 3)
        [0, 3, 1] [3, 1, 0] := by
    intro hsole
    have hatoms :=
      (directSole_iff 1 delta b d 3 [0, 3, 1] [3, 1, 0]
        (by omega) (by omega) (by omega) hextremal).1 hsole
    simp [directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate] at hatoms
    omega
  refine ⟨directNotWholeBadStar_zeroOneC delta b d hdelta hb hd,
    hnotSole, directGoodImmediateSuccessor_zeroOneC delta b d hdelta hb hd, ?_⟩
  apply direct_notNormalizedDiagonal_of_noEqualCoordinate
    (directValueFiveRepresentative 1 delta b d 3)
    [0, 3, 1] [3, 1, 0]
    (by simp [directValueFiveRepresentative, dimension])
    hextremal.1.1.1.1 hextremal.1.1.2.1
  intro coordinate hcoordinate
  interval_cases coordinate <;>
    simp [BoundedCompositionLayer.coordinate]

/-- Lemma S, orientation `10b`. -/
theorem directPositionCaseSemantics_oneZeroB
    (c delta : Nat) (hc : 1 ≤ c) (hdelta : 2 ≤ delta)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta 2 2 3)
        [c, 2, 1] [c + 2, 1, 0]) :
    (directValueFiveRepresentative c delta 2 2 3).BadStar
        [c, 2, 1] [c + 2, 1, 0] ∧
      ¬ IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta 2 2 3)
        [c, 2, 1] [c + 2, 1, 0] ∧
      ¬ HasGoodImmediateSuccessor
        (directValueFiveRepresentativeCut c delta 2 2 3)
        [c, 2, 1] [c + 2, 1, 0] ∧
      ¬ ThinProperRailNormalizedDiagonalNormalForm
        (directValueFiveRepresentative c delta 2 2 3)
        [c, 2, 1] [c + 2, 1, 0] := by
  have hnotSole :
      ¬ IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta 2 2 3)
        [c, 2, 1] [c + 2, 1, 0] := by
    intro hsole
    have hatoms :=
      (directSole_iff c delta 2 2 3 [c, 2, 1] [c + 2, 1, 0]
        hc (by omega) (by omega) hextremal).1 hsole
    simp [directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate] at hatoms
    omega
  refine ⟨directWholeBadStar_oneZeroB c delta hc hdelta, hnotSole,
    directNoGoodImmediateSuccessor_oneZeroB c delta hc hdelta, ?_⟩
  apply direct_notNormalizedDiagonal_of_smallDisplacements
    (directValueFiveRepresentative c delta 2 2 3)
    [c, 2, 1] [c + 2, 1, 0]
    (by simp [directValueFiveRepresentative, dimension])
    hextremal.1.1.1.1 hextremal.1.1.2.1
  intro coordinate hcoordinate
  interval_cases coordinate <;>
    simp [directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate] <;> omega

/-- Lemma S, orientation `11a`, transported from `00a`. -/
theorem directPositionCaseSemantics_oneOneA
    (c delta b residualRank : Nat)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta)
    (hresidual : 2 ≤ residualRank) (hb : residualRank ≤ b)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b 1 residualRank)
        [c, residualRank - 1, 1] [c + 1, residualRank - 1, 0]) :
    DirectPositionCaseSemanticTuple
      (directValueFiveRepresentative c delta b 1 residualRank)
      (directValueFiveRepresentativeCut c delta b 1 residualRank)
      [c, residualRank - 1, 1] [c + 1, residualRank - 1, 0]
      true true false false := by
  apply directPositionCaseSemanticTuple_of_coordinateTwelve
    (directValueFiveRepresentativeCut c delta b 1 residualRank)
    [c, residualRank - 1, 1] [c + 1, residualRank - 1, 0]
    true true false false
    (directValueFiveRepresentative_positive c delta b 1 residualRank
      hc hdelta (by omega) (by omega))
    (directValueFiveRepresentative_proper c delta b 1 residualRank hc
      (by omega))
    (by simp [directValueFiveRepresentative, dimension])
    (by simp [directValueFiveRepresentativeCut]) hextremal
  intro hswappedExtremal
  change IsLowerExtremalSeparatingProperRailCut
    (directValueFiveRepresentativeCut c delta 1 b residualRank)
    [c, 1, residualRank - 1] [c + 1, 0, residualRank - 1] at hswappedExtremal
  have hbase := directPositionCaseSemantics_zeroZeroA c delta b residualRank
    hc hdelta hresidual hb hswappedExtremal
  change DirectPositionCaseSemanticTuple
    (directValueFiveRepresentative c delta 1 b residualRank)
    (directValueFiveRepresentativeCut c delta 1 b residualRank)
    [c, 1, residualRank - 1] [c + 1, 0, residualRank - 1]
    true true false false
  simpa [DirectPositionCaseSemanticTuple] using hbase

/-- Lemma S, orientation `11d`, transported from `00b`. -/
theorem directPositionCaseSemantics_oneOneD
    (c delta b : Nat) (hc : 1 ≤ c) (hdelta : 2 ≤ delta) (hb : 3 ≤ b)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b 2 3)
        [c, 1, 2] [c + 2, 0, 1]) :
    DirectPositionCaseSemanticTuple
      (directValueFiveRepresentative c delta b 2 3)
      (directValueFiveRepresentativeCut c delta b 2 3)
      [c, 1, 2] [c + 2, 0, 1] false false true false := by
  apply directPositionCaseSemanticTuple_of_coordinateTwelve
    (directValueFiveRepresentativeCut c delta b 2 3)
    [c, 1, 2] [c + 2, 0, 1] false false true false
    (directValueFiveRepresentative_positive c delta b 2 3
      hc (by omega) (by omega) (by omega))
    (directValueFiveRepresentative_proper c delta b 2 3 hc (by omega))
    (by simp [directValueFiveRepresentative, dimension])
    (by simp [directValueFiveRepresentativeCut]) hextremal
  intro hswappedExtremal
  change IsLowerExtremalSeparatingProperRailCut
    (directValueFiveRepresentativeCut c delta 2 b 3)
    [c, 2, 1] [c + 2, 1, 0] at hswappedExtremal
  have hbase := directPositionCaseSemantics_zeroZeroB c delta b
    hc hdelta hb hswappedExtremal
  change DirectPositionCaseSemanticTuple
    (directValueFiveRepresentative c delta 2 b 3)
    (directValueFiveRepresentativeCut c delta 2 b 3)
    [c, 2, 1] [c + 2, 1, 0] false false true false
  simpa [DirectPositionCaseSemanticTuple] using hbase

/-- Lemma S, orientation `11b`, transported from `00c`. -/
theorem directPositionCaseSemantics_oneOneB
    (residualRank b : Nat) (hresidual : 4 ≤ residualRank)
    (hb : residualRank + 1 ≤ b)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 1 b 2 residualRank)
        [0, residualRank, 1] [3, residualRank - 3, 1]) :
    DirectPositionCaseSemanticTuple
      (directValueFiveRepresentative 1 1 b 2 residualRank)
      (directValueFiveRepresentativeCut 1 1 b 2 residualRank)
      [0, residualRank, 1] [3, residualRank - 3, 1]
      false true false true := by
  apply directPositionCaseSemanticTuple_of_coordinateTwelve
    (directValueFiveRepresentativeCut 1 1 b 2 residualRank)
    [0, residualRank, 1] [3, residualRank - 3, 1]
    false true false true
    (directValueFiveRepresentative_positive 1 1 b 2 residualRank
      (by omega) (by omega) (by omega) (by omega))
    (directValueFiveRepresentative_proper 1 1 b 2 residualRank
      (by omega) (by omega))
    (by simp [directValueFiveRepresentative, dimension])
    (by simp [directValueFiveRepresentativeCut]) hextremal
  intro hswappedExtremal
  change IsLowerExtremalSeparatingProperRailCut
    (directValueFiveRepresentativeCut 1 1 2 b residualRank)
    [0, 1, residualRank] [3, 1, residualRank - 3] at hswappedExtremal
  have hbase := directPositionCaseSemantics_zeroZeroC residualRank b
    hresidual hb hswappedExtremal
  change DirectPositionCaseSemanticTuple
    (directValueFiveRepresentative 1 1 2 b residualRank)
    (directValueFiveRepresentativeCut 1 1 2 b residualRank)
    [0, 1, residualRank] [3, 1, residualRank - 3]
    false true false true
  simpa [DirectPositionCaseSemanticTuple] using hbase

/-- Lemma S, orientation `11c`, transported from `00d`. -/
theorem directPositionCaseSemantics_oneOneC
    (delta b : Nat) (hdelta : 2 ≤ delta) (hb : 4 ≤ b)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta b 2 3)
        [0, 3, 1] [3, 1, 0]) :
    DirectPositionCaseSemanticTuple
      (directValueFiveRepresentative 1 delta b 2 3)
      (directValueFiveRepresentativeCut 1 delta b 2 3)
      [0, 3, 1] [3, 1, 0] false false true false := by
  apply directPositionCaseSemanticTuple_of_coordinateTwelve
    (directValueFiveRepresentativeCut 1 delta b 2 3)
    [0, 3, 1] [3, 1, 0] false false true false
    (directValueFiveRepresentative_positive 1 delta b 2 3
      (by omega) (by omega) (by omega) (by omega))
    (directValueFiveRepresentative_proper 1 delta b 2 3
      (by omega) (by omega))
    (by simp [directValueFiveRepresentative, dimension])
    (by simp [directValueFiveRepresentativeCut]) hextremal
  intro hswappedExtremal
  change IsLowerExtremalSeparatingProperRailCut
    (directValueFiveRepresentativeCut 1 delta 2 b 3)
    [0, 1, 3] [3, 0, 1] at hswappedExtremal
  have hbase :=
    directPositionCaseSemantics_zeroZeroD delta b hdelta hb hswappedExtremal
  change DirectPositionCaseSemanticTuple
    (directValueFiveRepresentative 1 delta 2 b 3)
    (directValueFiveRepresentativeCut 1 delta 2 b 3)
    [0, 1, 3] [3, 0, 1] false false true false
  simpa [DirectPositionCaseSemanticTuple] using hbase

/-- Lemma S, orientation `10c`, transported from `10a`. -/
theorem directPositionCaseSemantics_oneZeroC
    (c b d : Nat) (hc : 1 ≤ c) (hb : 2 ≤ b) (hd : 3 ≤ d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c 1 b d (b + d - 1))
        [c, b - 1, d] [c + 2, b - 1, d - 2]) :
    DirectPositionCaseSemanticTuple
      (directValueFiveRepresentative c 1 b d (b + d - 1))
      (directValueFiveRepresentativeCut c 1 b d (b + d - 1))
      [c, b - 1, d] [c + 2, b - 1, d - 2]
      true true false false := by
  apply directPositionCaseSemanticTuple_of_coordinateTwelve
    (directValueFiveRepresentativeCut c 1 b d (b + d - 1))
    [c, b - 1, d] [c + 2, b - 1, d - 2] true true false false
    (directValueFiveRepresentative_positive c 1 b d (b + d - 1)
      hc (by omega) (by omega) (by omega))
    (directValueFiveRepresentative_proper c 1 b d (b + d - 1)
      hc (by omega))
    (by simp [directValueFiveRepresentative, dimension])
    (by simp [directValueFiveRepresentativeCut]) hextremal
  intro hswappedExtremal
  rw [Nat.add_comm b d] at hswappedExtremal ⊢
  change IsLowerExtremalSeparatingProperRailCut
    (directValueFiveRepresentativeCut c 1 d b (d + b - 1))
    [c, d, b - 1] [c + 2, d - 2, b - 1] at hswappedExtremal
  have hbase := directPositionCaseSemantics_oneZeroA c d b
    hc hd hb hswappedExtremal
  change DirectPositionCaseSemanticTuple
    (directValueFiveRepresentative c 1 d b (d + b - 1))
    (directValueFiveRepresentativeCut c 1 d b (d + b - 1))
    [c, d, b - 1] [c + 2, d - 2, b - 1] true true false false
  simpa [DirectPositionCaseSemanticTuple] using hbase

/-- Lemma S, orientation `10d`, transported from `10b`. -/
theorem directPositionCaseSemantics_oneZeroD
    (c delta : Nat) (hc : 1 ≤ c) (hdelta : 2 ≤ delta)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta 2 2 3)
        [c, 1, 2] [c + 2, 0, 1]) :
    DirectPositionCaseSemanticTuple
      (directValueFiveRepresentative c delta 2 2 3)
      (directValueFiveRepresentativeCut c delta 2 2 3)
      [c, 1, 2] [c + 2, 0, 1] true false false false := by
  apply directPositionCaseSemanticTuple_of_coordinateTwelve
    (directValueFiveRepresentativeCut c delta 2 2 3)
    [c, 1, 2] [c + 2, 0, 1] true false false false
    (directValueFiveRepresentative_positive c delta 2 2 3
      hc (by omega) (by omega) (by omega))
    (directValueFiveRepresentative_proper c delta 2 2 3 hc (by omega))
    (by simp [directValueFiveRepresentative, dimension])
    (by simp [directValueFiveRepresentativeCut]) hextremal
  intro hswappedExtremal
  change IsLowerExtremalSeparatingProperRailCut
    (directValueFiveRepresentativeCut c delta 2 2 3)
    [c, 2, 1] [c + 2, 1, 0] at hswappedExtremal
  have hbase :=
    directPositionCaseSemantics_oneZeroB c delta hc hdelta hswappedExtremal
  change DirectPositionCaseSemanticTuple
    (directValueFiveRepresentative c delta 2 2 3)
    (directValueFiveRepresentativeCut c delta 2 2 3)
    [c, 2, 1] [c + 2, 1, 0] true false false false
  simpa [DirectPositionCaseSemanticTuple] using hbase

/-- Lemma S, orientation `01b`, transported from `01a`. -/
theorem directPositionCaseSemantics_zeroOneB
    (delta b d : Nat) (hdelta : 1 ≤ delta) (hb : 2 ≤ b) (hd : 3 ≤ d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta b d 2)
        [0, 1, 2] [2, 1, 0]) :
    DirectPositionCaseSemanticTuple
      (directValueFiveRepresentative 1 delta b d 2)
      (directValueFiveRepresentativeCut 1 delta b d 2)
      [0, 1, 2] [2, 1, 0] true true false false := by
  apply directPositionCaseSemanticTuple_of_coordinateTwelve
    (directValueFiveRepresentativeCut 1 delta b d 2)
    [0, 1, 2] [2, 1, 0] true true false false
    (directValueFiveRepresentative_positive 1 delta b d 2
      (by omega) hdelta (by omega) (by omega))
    (directValueFiveRepresentative_proper 1 delta b d 2
      (by omega) (by omega))
    (by simp [directValueFiveRepresentative, dimension])
    (by simp [directValueFiveRepresentativeCut]) hextremal
  intro hswappedExtremal
  change IsLowerExtremalSeparatingProperRailCut
    (directValueFiveRepresentativeCut 1 delta d b 2)
    [0, 2, 1] [2, 0, 1] at hswappedExtremal
  have hbase := directPositionCaseSemantics_zeroOneA delta d b
    hdelta hd hb hswappedExtremal
  change DirectPositionCaseSemanticTuple
    (directValueFiveRepresentative 1 delta d b 2)
    (directValueFiveRepresentativeCut 1 delta d b 2)
    [0, 2, 1] [2, 0, 1] true true false false
  simpa [DirectPositionCaseSemanticTuple] using hbase

/-- Lemma S, orientation `01d`, transported from `01c`. -/
theorem directPositionCaseSemantics_zeroOneD
    (delta b d : Nat) (hdelta : 2 ≤ delta) (hb : 3 ≤ b) (hd : 4 ≤ d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta b d 3)
        [0, 1, 3] [3, 0, 1]) :
    DirectPositionCaseSemanticTuple
      (directValueFiveRepresentative 1 delta b d 3)
      (directValueFiveRepresentativeCut 1 delta b d 3)
      [0, 1, 3] [3, 0, 1] false false true false := by
  apply directPositionCaseSemanticTuple_of_coordinateTwelve
    (directValueFiveRepresentativeCut 1 delta b d 3)
    [0, 1, 3] [3, 0, 1] false false true false
    (directValueFiveRepresentative_positive 1 delta b d 3
      (by omega) (by omega) (by omega) (by omega))
    (directValueFiveRepresentative_proper 1 delta b d 3
      (by omega) (by omega))
    (by simp [directValueFiveRepresentative, dimension])
    (by simp [directValueFiveRepresentativeCut]) hextremal
  intro hswappedExtremal
  change IsLowerExtremalSeparatingProperRailCut
    (directValueFiveRepresentativeCut 1 delta d b 3)
    [0, 3, 1] [3, 1, 0] at hswappedExtremal
  have hbase := directPositionCaseSemantics_zeroOneC delta d b
    hdelta hd hb hswappedExtremal
  change DirectPositionCaseSemanticTuple
    (directValueFiveRepresentative 1 delta d b 3)
    (directValueFiveRepresentativeCut 1 delta d b 3)
    [0, 3, 1] [3, 1, 0] false false true false
  simpa [DirectPositionCaseSemanticTuple] using hbase

/-- The all-order `00c` semantic theorem has an inhabited source. -/
theorem directPositionCaseSemantics_zeroZeroC_nonvacuous :
    ¬ (directValueFiveRepresentative 1 1 2 5 4).BadStar
        [0, 1, 4] [3, 1, 1] ∧
      IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 1 2 5 4)
        [0, 1, 4] [3, 1, 1] ∧
      ¬ HasGoodImmediateSuccessor
        (directValueFiveRepresentativeCut 1 1 2 5 4)
        [0, 1, 4] [3, 1, 1] ∧
      ThinProperRailNormalizedDiagonalNormalForm
        (directValueFiveRepresentative 1 1 2 5 4)
        [0, 1, 4] [3, 1, 1] := by
  let layer := directValueFiveRepresentative 1 1 2 5 4
  let cut := directValueFiveRepresentativeCut 1 1 2 5 4
  have hleft : layer.IsVertex [0, 1, 4] := by
    apply (isVertex_iff_of_three_capacities layer [0, 1, 4] 3 2 5 rfl).2
    exact ⟨0, by omega, 1, by omega, 4, by omega, rfl, by
      dsimp [layer, directValueFiveRepresentative]⟩
  have hright : layer.IsVertex [3, 1, 1] := by
    apply (isVertex_iff_of_three_capacities layer [3, 1, 1] 3 2 5 rfl).2
    exact ⟨3, by omega, 1, by omega, 1, by omega, rfl, by
      dsimp [layer, directValueFiveRepresentative]⟩
  have hcut : IsSeparatingProperRailCut cut [0, 1, 4] [3, 1, 1] := by
    refine ⟨⟨⟨hleft, ?_⟩, ⟨hright, ?_⟩⟩, ?_, ?_⟩
    · simp [cut, directValueFiveRepresentativeCut, layer,
        directValueFiveRepresentative, coordinate]
    · simp [cut, directValueFiveRepresentativeCut, layer,
        directValueFiveRepresentative, coordinate]
    · simp [cut, directValueFiveRepresentativeCut, layer,
        directValueFiveRepresentative, t0, totalCapacity, capacity]
    · simp [cut, directValueFiveRepresentativeCut, layer,
        directValueFiveRepresentative, t1, capacity]
  have hextremal :
      IsLowerExtremalSeparatingProperRailCut cut [0, 1, 4] [3, 1, 1] := by
    refine ⟨hcut, ?_⟩
    intro other hcoordinate hproper
    have ht0 := hproper.2.1
    change layer.t0 other.coordinate < other.cut at ht0
    have hcoordinateZero : other.coordinate = 0 := by
      simpa [cut, directValueFiveRepresentativeCut] using hcoordinate
    rw [hcoordinateZero] at ht0
    simp [layer, directValueFiveRepresentative, t0, totalCapacity,
      capacity] at ht0
    change 1 ≤ other.cut
    omega
  exact directPositionCaseSemantics_zeroZeroC 4 5 (by omega) (by omega)
    hextremal

/-- The new nonsole/no-successor `10b` Lemma-S orientation is nonvacuous. -/
theorem directPositionCaseSemantics_oneZeroB_nonvacuous :
    (directValueFiveRepresentative 1 2 2 2 3).BadStar
        [1, 2, 1] [3, 1, 0] ∧
      ¬ IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 2 2 2 3)
        [1, 2, 1] [3, 1, 0] ∧
      ¬ HasGoodImmediateSuccessor
        (directValueFiveRepresentativeCut 1 2 2 2 3)
        [1, 2, 1] [3, 1, 0] ∧
      ¬ ThinProperRailNormalizedDiagonalNormalForm
        (directValueFiveRepresentative 1 2 2 2 3)
        [1, 2, 1] [3, 1, 0] := by
  have hsemantic :=
    directSaturationCell_semanticFacts DirectSaturationCell.oneZeroB
  apply directPositionCaseSemantics_oneZeroB 1 2 (by omega) (by omega)
  simpa [DirectSaturationCell.context, DirectSaturationCell.parameters,
    DirectSaturationCell.lowerTerminal, DirectSaturationCell.upperTerminal,
    ValueFiveParameters.parent, ValueFiveParameters.cut,
    ValueFiveParameters.liftUpper, directValueFiveRepresentativeCut,
    directValueFiveRepresentative, replaceAt] using hsemantic.lower_extremal

/-! ## Final bounded-source reflection and assembly -/

/-! ### Closed arithmetic bridge for reflected interface words

The source alternatives expose rows in the six planar views, while the
bounded classifier stores only ordinary arithmetic parameters.  The lemmas
below are the normalization boundary between those descriptions.  In
particular, no later carrier proof needs to unfold a dependent
`canonicalRowVertex` or a three-entry list lookup. -/

@[simp] private theorem directRepresentativeCut_lowerLayer
    (c delta b d residualRank : Nat) :
    (directValueFiveRepresentativeCut c delta b d residualRank).lowerLayer =
      ({ capacities := [c, b, d], rank := c + residualRank } :
        BoundedCompositionLayer) := by
  simp [directValueFiveRepresentativeCut, LayerCut.lowerLayer,
    directValueFiveRepresentative, replaceAt]

@[simp] private theorem directRepresentativeCut_upperLayer
    (c delta b d residualRank : Nat) :
    (directValueFiveRepresentativeCut c delta b d residualRank).upperLayer =
      ({ capacities := [delta, b, d], rank := residualRank - 1 } :
        BoundedCompositionLayer) := by
  simp [directValueFiveRepresentativeCut, LayerCut.upperLayer,
    directValueFiveRepresentative, replaceAt, capacity]
  omega

@[simp] private theorem directRepresentative_rowLower_view012
    (a b d rank : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).rowLower .view012 = rank - (b + d) := by
  simp [rowLower, capacity, OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_rowLower_view021
    (a b d rank : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).rowLower .view021 = rank - (d + b) := by
  simp [rowLower, capacity, OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_rowLower_view102
    (a b d rank : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).rowLower .view102 = rank - (a + d) := by
  simp [rowLower, capacity, OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_rowLower_view120
    (a b d rank : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).rowLower .view120 = rank - (d + a) := by
  simp [rowLower, capacity, OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_rowLower_view201
    (a b d rank : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).rowLower .view201 = rank - (a + b) := by
  simp [rowLower, capacity, OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_rowLower_view210
    (a b d rank : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).rowLower .view210 = rank - (b + a) := by
  simp [rowLower, capacity, OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_rowUpper_view012
    (a b d rank : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).rowUpper .view012 = min a rank := by
  simp [rowUpper, capacity, OrderedPlanarView.rowCoordinate]

@[simp] private theorem directRepresentative_rowUpper_view021
    (a b d rank : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).rowUpper .view021 = min a rank := by
  simp [rowUpper, capacity, OrderedPlanarView.rowCoordinate]

@[simp] private theorem directRepresentative_rowUpper_view102
    (a b d rank : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).rowUpper .view102 = min b rank := by
  simp [rowUpper, capacity, OrderedPlanarView.rowCoordinate]

@[simp] private theorem directRepresentative_rowUpper_view120
    (a b d rank : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).rowUpper .view120 = min b rank := by
  simp [rowUpper, capacity, OrderedPlanarView.rowCoordinate]

@[simp] private theorem directRepresentative_rowUpper_view201
    (a b d rank : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).rowUpper .view201 = min d rank := by
  simp [rowUpper, capacity, OrderedPlanarView.rowCoordinate]

@[simp] private theorem directRepresentative_rowUpper_view210
    (a b d rank : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).rowUpper .view210 = min d rank := by
  simp [rowUpper, capacity, OrderedPlanarView.rowCoordinate]

@[simp] private theorem directRepresentative_columnLower_view012
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnLower .view012 row =
        rank - row - d := by
  simp [columnLower, capacity, OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_columnLower_view021
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnLower .view021 row =
        rank - row - b := by
  simp [columnLower, capacity, OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_columnLower_view102
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnLower .view102 row =
        rank - row - d := by
  simp [columnLower, capacity, OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_columnLower_view120
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnLower .view120 row =
        rank - row - a := by
  simp [columnLower, capacity, OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_columnLower_view201
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnLower .view201 row =
        rank - row - b := by
  simp [columnLower, capacity, OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_columnLower_view210
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnLower .view210 row =
        rank - row - a := by
  simp [columnLower, capacity, OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_columnUpper_view012
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnUpper .view012 row =
        min b (rank - row) := by
  simp [columnUpper, capacity, OrderedPlanarView.columnCoordinate]

@[simp] private theorem directRepresentative_columnUpper_view021
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnUpper .view021 row =
        min d (rank - row) := by
  simp [columnUpper, capacity, OrderedPlanarView.columnCoordinate]

@[simp] private theorem directRepresentative_columnUpper_view102
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnUpper .view102 row =
        min a (rank - row) := by
  simp [columnUpper, capacity, OrderedPlanarView.columnCoordinate]

@[simp] private theorem directRepresentative_columnUpper_view120
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnUpper .view120 row =
        min d (rank - row) := by
  simp [columnUpper, capacity, OrderedPlanarView.columnCoordinate]

@[simp] private theorem directRepresentative_columnUpper_view201
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnUpper .view201 row =
        min a (rank - row) := by
  simp [columnUpper, capacity, OrderedPlanarView.columnCoordinate]

@[simp] private theorem directRepresentative_columnUpper_view210
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnUpper .view210 row =
        min b (rank - row) := by
  simp [columnUpper, capacity, OrderedPlanarView.columnCoordinate]

private theorem directRowLength_eq_columns_of_bounds
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (row : Nat)
    (hrowLower : layer.rowLower view ≤ row)
    (hrowUpper : row ≤ layer.rowUpper view) :
    layer.rowLength view row =
      layer.columnUpper view row - layer.columnLower view row + 1 := by
  rw [rowLength, if_pos ⟨hrowLower, hrowUpper⟩]

@[simp] private theorem directRepresentative_currentInterface_coordinates
    (c delta b d residualRank : Nat)
    (index : Fin
      ((directValueFiveRepresentative c delta b d residualRank
        ).rowLength .view012 c)) :
    let layer :=
      directValueFiveRepresentative c delta b d residualRank
    layer.coordinate (layer.canonicalRowVertex c index) 0 = c ∧
      layer.coordinate (layer.canonicalRowVertex c index) 1 =
        residualRank - d + index.val ∧
      layer.coordinate (layer.canonicalRowVertex c index) 2 =
        residualRank - (residualRank - d + index.val) := by
  dsimp only
  simp [canonicalRowVertex, coordinate, columnLower,
    directValueFiveRepresentative, capacity,
    OrderedPlanarView.residualCoordinate]

@[simp] private theorem directRepresentative_nextInterface_coordinates
    (c delta b d residualRank : Nat)
    (index : Fin
      ((directValueFiveRepresentative c delta b d residualRank
        ).rowLength .view012 (c + 1))) :
    let layer :=
      directValueFiveRepresentative c delta b d residualRank
    layer.coordinate (layer.canonicalRowVertex (c + 1) index) 0 = c + 1 ∧
      layer.coordinate (layer.canonicalRowVertex (c + 1) index) 1 =
        residualRank - 1 - d + index.val ∧
      layer.coordinate (layer.canonicalRowVertex (c + 1) index) 2 =
        residualRank - 1 -
          (residualRank - 1 - d + index.val) := by
  dsimp only
  simp [canonicalRowVertex, coordinate, columnLower,
    directValueFiveRepresentative, capacity,
    OrderedPlanarView.residualCoordinate]
  omega

/-- In a genuine length-two row, two adjacent displayed columns are exactly
the lower and upper endpoints.  This small lemma is what makes the source
slice equations linear before the classifier inequalities are opened. -/
private theorem directLengthTwo_adjacentColumnEndpoints
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (first second : Vertex)
    (hdimension : layer.dimension = 3)
    (hfirst : layer.IsVertex first) (hsecond : layer.IsVertex second)
    (hrow :
      layer.coordinate first view.rowCoordinate =
        layer.coordinate second view.rowCoordinate)
    (hstep :
      layer.coordinate first view.columnCoordinate + 1 =
        layer.coordinate second view.columnCoordinate)
    (hrowLower :
      layer.rowLower view <
        layer.coordinate first view.rowCoordinate)
    (hrowUpper :
      layer.coordinate first view.rowCoordinate <
        layer.rowUpper view)
    (hlength :
      layer.rowLength view
        (layer.coordinate first view.rowCoordinate) = 2) :
    layer.columnLower view
        (layer.coordinate first view.rowCoordinate) =
          layer.coordinate first view.columnCoordinate ∧
      layer.columnUpper view
        (layer.coordinate first view.rowCoordinate) =
          layer.coordinate second view.columnCoordinate := by
  have hfirstBounds :=
    isVertex_planar_bounds layer view first hdimension hfirst
  have hsecondBounds :=
    isVertex_planar_bounds layer view second hdimension hsecond
  have hlength' :=
    directRowLength_eq_columns_of_bounds layer view
      (layer.coordinate first view.rowCoordinate)
      (by omega) (by omega)
  rw [hlength] at hlength'
  have hsecondColumn := hsecondBounds.2.2
  rw [← hrow] at hsecondColumn
  omega

noncomputable def directLowerInterfaceReasonWord
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal : Vertex) : List AppendixAReason := by
  classical
  exact
    (List.finRange (layer.rowLength .view012 cut.cut)).map fun index =>
      appendixAReasonAt cut.lowerLayer lowerTerminal
        (layer.canonicalRowVertex cut.cut index)

noncomputable def directUpperInterfaceReasonWord
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (upperTerminal : Vertex) : List AppendixAReason := by
  classical
  exact
    (List.finRange
      (layer.rowLength .view012 (cut.cut + 1))).map fun index =>
      appendixAReasonAt cut.upperLayer
        (cut.translateUpper
          (layer.canonicalRowVertex (cut.cut + 1) index))
        (cut.translateUpper upperTerminal)

def directSourceFirstSlack
    (ell rho : Fin 2) (lowerLength b residualRank : Nat) : Nat :=
  if ell.val = 0 ∧ rho.val = 0 then
    residualRank - (lowerLength - 1)
  else if ell.val = 1 ∧ rho.val = 1 then
    residualRank - (lowerLength - 1)
  else if ell.val = 1 ∧ rho.val = 0 then
    b - lowerLength
  else
    b - (lowerLength - 1)

def directSourceSecondSlack
    (ell rho : Fin 2) (lowerLength b d residualRank : Nat) : Nat :=
  if ell.val = 0 ∧ rho.val = 0 then
    d - residualRank
  else if ell.val = 1 ∧ rho.val = 1 then
    b - residualRank
  else if ell.val = 1 ∧ rho.val = 0 then
    d - lowerLength
  else
    d - (lowerLength - 1)

/-- The exact bounded state attached to an arbitrary displayed source.  Only
comparison data are clipped: split capacities at three and free rail slacks
at the three classes `0`, `1`, and `≥ 2`. -/
noncomputable def directSourceBoundedState
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (c delta b d residualRank : Nat)
    (lowerWord upperWord : DirectBoundedReflectedWord) :
    DirectBoundedSourceState :=
  let lowerLength := layer.rowLength .view012 cut.cut
  { regime := ⟨ell, rho⟩
    lowerLength
    upperLength := layer.rowLength .view012 (cut.cut + 1)
    c := min c 3
    delta := min delta 3
    firstSlack :=
      directBoundedMagnitude
        (directSourceFirstSlack ell rho lowerLength b residualRank)
    secondSlack :=
      directBoundedMagnitude
        (directSourceSecondSlack ell rho lowerLength b d residualRank)
    alpha := cut.cut - layer.coordinate lowerTerminal 0
    lowerColumn :=
      layer.coordinate lowerTerminal 1 -
        layer.columnLower .view012 cut.cut
    beta := layer.coordinate upperTerminal 0 - (cut.cut + 1)
    upperColumn :=
      (layer.coordinate upperTerminal 1 : Int) -
        (layer.columnLower .view012 (cut.cut + 1) : Int)
    lowerWord
    upperWord }

def DirectSourceRegimeFacts
    (ell rho : Fin 2) (lowerLength upperLength b d residualRank : Nat) :
    Prop :=
  (ell.val = 0 ∧ rho.val = 0 ∧
      upperLength = lowerLength ∧ b = lowerLength - 1 ∧
      b < residualRank ∧ residualRank ≤ d) ∨
    (ell.val = 1 ∧ rho.val = 1 ∧
      upperLength = lowerLength ∧ d = lowerLength - 1 ∧
      d < residualRank ∧ residualRank ≤ b) ∨
    (ell.val = 1 ∧ rho.val = 0 ∧
      upperLength = lowerLength + 1 ∧
      lowerLength ≤ b ∧ lowerLength ≤ d ∧
      residualRank = b + d - lowerLength + 1) ∨
    (ell.val = 0 ∧ rho.val = 1 ∧
      lowerLength = upperLength + 1 ∧
      residualRank = lowerLength - 1 ∧
      residualRank ≤ b ∧ residualRank ≤ d)

private def DirectLowerCorridorA102Arithmetic
    (c b d residualRank index : Nat) : Prop :=
  c + residualRank - (c + d) < residualRank - d + index ∧
    residualRank - d + index < min b (c + residualRank) ∧
    c + residualRank - (residualRank - d + index) - d = c - 1 ∧
    min c (c + residualRank - (residualRank - d + index)) = c

private def DirectLowerCorridorA120Arithmetic
    (c b d residualRank index : Nat) : Prop :=
  c + residualRank - (d + c) < residualRank - d + index ∧
    residualRank - d + index < min b (c + residualRank) ∧
    c + residualRank - (residualRank - d + index) - c =
      residualRank - (residualRank - d + index) ∧
    min d (c + residualRank - (residualRank - d + index)) =
      residualRank - (residualRank - d + index) + 1

private def DirectLowerCorridorB201Arithmetic
    (c b d residualRank index : Nat) : Prop :=
  let z := residualRank - (residualRank - d + index)
  c + residualRank - (c + b) < z ∧
    z < min d (c + residualRank) ∧
    c + residualRank - z - b = c - 1 ∧
    min c (c + residualRank - z) = c

private def DirectLowerCorridorB210Arithmetic
    (c b d residualRank index : Nat) : Prop :=
  let y := residualRank - d + index
  let z := residualRank - y
  c + residualRank - (b + c) < z ∧
    z < min d (c + residualRank) ∧
    c + residualRank - z - c = y ∧
    min b (c + residualRank - z) = y + 1

/-- A purely arithmetic surrogate for the fields inspected by the lower
Corridor classifier.  The discarded word and upper-position fields are
deliberately fixed dummies: the predicate is definitionally independent of
them. -/
private def directLowerCorridorArithmeticState
    (c delta b d residualRank lowerLength upperLength index : Nat)
    (ell rho : Fin 2) : DirectBoundedSourceState :=
  { regime := ⟨ell, rho⟩
    lowerLength
    upperLength
    c := min c 3
    delta := min delta 3
    firstSlack :=
      directBoundedMagnitude
        (directSourceFirstSlack ell rho lowerLength b residualRank)
    secondSlack :=
      directBoundedMagnitude
        (directSourceSecondSlack ell rho lowerLength b d residualRank)
    alpha := 1
    lowerColumn := index
    beta := 0
    upperColumn := 0
    lowerWord := ⟨[], none⟩
    upperWord := ⟨[], none⟩ }

private def directLowerCorridorArithmeticStateB
    (c delta b d residualRank lowerLength upperLength index : Nat)
    (ell rho : Fin 2) : DirectBoundedSourceState :=
  { directLowerCorridorArithmeticState c delta b d residualRank
      lowerLength upperLength index ell rho with
    lowerColumn := index + 1 }

private theorem directLowerCorridorB_zeroOne_arithmetic
    (c b d lowerLength upperLength index : Nat)
    (hc : 1 ≤ c) (hindex : index < lowerLength)
    (hlength : lowerLength = upperLength + 1)
    (hb : lowerLength - 1 ≤ b) (hd : lowerLength - 1 ≤ d)
    (hsource :
      DirectLowerCorridorB201Arithmetic c b d (lowerLength - 1) index ∨
        DirectLowerCorridorB210Arithmetic c b d (lowerLength - 1) index) :
    index ≤ lowerLength - 2 ∧
      1 ≤ min (d - (lowerLength - 1)) 2 + index ∧
      (min c 3 = 1 ∨
        b - (lowerLength - 1) = 0 ∧ index = lowerLength - 2) := by
  rcases hsource with hsource | hsource
  · simp [DirectLowerCorridorB201Arithmetic, Nat.min_def] at hsource
    split_ifs at hsource ⊢ <;> omega
  · simp [DirectLowerCorridorB210Arithmetic, Nat.min_def] at hsource
    split_ifs at hsource ⊢ <;> omega

private theorem directLowerCorridorA_arithmetic
    (c delta b d residualRank lowerLength upperLength index : Nat)
    (ell rho : Fin 2)
    (hc : 1 ≤ c) (hindex : index < lowerLength)
    (hregime :
      DirectSourceRegimeFacts ell rho lowerLength upperLength b d
        residualRank)
    (hsource :
      DirectLowerCorridorA102Arithmetic c b d residualRank index ∨
        DirectLowerCorridorA120Arithmetic c b d residualRank index) :
    directBoundedLowerCorridorAllowed
      (directLowerCorridorArithmeticState c delta b d residualRank
        lowerLength upperLength index ell rho) index = true := by
  rcases hregime with h00 | h11 | h10 | h01
  · rcases h00 with ⟨hell, hrho, rfl, rfl, hresidualLower, hresidualUpper⟩
    have : ell = 0 := Fin.ext hell
    subst ell
    have : rho = 0 := Fin.ext hrho
    subst rho
    rcases hsource with hsource | hsource
    all_goals
      simp [DirectLowerCorridorA102Arithmetic,
        DirectLowerCorridorA120Arithmetic,
        directLowerCorridorArithmeticState, directSourceFirstSlack,
        directSourceSecondSlack, directBoundedLowerCorridorAllowed,
        directBoundedMagnitude_value, Nat.min_def] at *
      split_ifs at * <;> omega
  · rcases h11 with ⟨hell, hrho, rfl, rfl, hresidualLower, hresidualUpper⟩
    have : ell = 1 := Fin.ext hell
    subst ell
    have : rho = 1 := Fin.ext hrho
    subst rho
    rcases hsource with hsource | hsource
    all_goals
      simp [DirectLowerCorridorA102Arithmetic,
        DirectLowerCorridorA120Arithmetic,
        directLowerCorridorArithmeticState, directSourceFirstSlack,
        directSourceSecondSlack, directBoundedLowerCorridorAllowed,
        directBoundedMagnitude_value, Nat.min_def] at *
      split_ifs at * <;> omega
  · rcases h10 with ⟨hell, hrho, rfl, hb, hd, rfl⟩
    have : ell = 1 := Fin.ext hell
    subst ell
    have : rho = 0 := Fin.ext hrho
    subst rho
    rcases hsource with hsource | hsource
    all_goals
      simp [DirectLowerCorridorA102Arithmetic,
        DirectLowerCorridorA120Arithmetic,
        directLowerCorridorArithmeticState, directSourceFirstSlack,
        directSourceSecondSlack, directBoundedLowerCorridorAllowed,
        directBoundedMagnitude_value, Nat.min_def] at *
      split_ifs at * <;> omega
  · rcases h01 with
      ⟨hell, hrho, hlowerLength, rfl, hb, hd⟩
    have : ell = 0 := Fin.ext hell
    subst ell
    have : rho = 1 := Fin.ext hrho
    subst rho
    rcases hsource with hsource | hsource
    all_goals
      simp [DirectLowerCorridorA102Arithmetic,
        DirectLowerCorridorA120Arithmetic,
        directLowerCorridorArithmeticState, directSourceFirstSlack,
        directSourceSecondSlack, directBoundedLowerCorridorAllowed,
        directBoundedMagnitude_value, Nat.min_def] at *
      split_ifs at * <;> omega

private theorem directLowerCorridorB_arithmetic
    (c delta b d residualRank lowerLength upperLength index : Nat)
    (ell rho : Fin 2)
    (hc : 1 ≤ c) (hindex : index < lowerLength)
    (hregime :
      DirectSourceRegimeFacts ell rho lowerLength upperLength b d
        residualRank)
    (hsource :
      DirectLowerCorridorB201Arithmetic c b d residualRank index ∨
        DirectLowerCorridorB210Arithmetic c b d residualRank index) :
    directBoundedLowerCorridorAllowed
      (directLowerCorridorArithmeticStateB c delta b d residualRank
        lowerLength upperLength index ell rho) index = true := by
  rcases hregime with h00 | h11 | h10 | h01
  · rcases h00 with ⟨hell, hrho, rfl, rfl, hresidualLower, hresidualUpper⟩
    have : ell = 0 := Fin.ext hell
    subst ell
    have : rho = 0 := Fin.ext hrho
    subst rho
    rcases hsource with hsource | hsource
    all_goals
      simp [DirectLowerCorridorB201Arithmetic,
        DirectLowerCorridorB210Arithmetic,
        directLowerCorridorArithmeticStateB,
        directLowerCorridorArithmeticState, directSourceFirstSlack,
        directSourceSecondSlack, directBoundedLowerCorridorAllowed,
        directBoundedMagnitude_value, Nat.min_def] at *
      split_ifs at * <;> omega
  · rcases h11 with ⟨hell, hrho, rfl, rfl, hresidualLower, hresidualUpper⟩
    have : ell = 1 := Fin.ext hell
    subst ell
    have : rho = 1 := Fin.ext hrho
    subst rho
    rcases hsource with hsource | hsource
    all_goals
      simp [DirectLowerCorridorB201Arithmetic,
        DirectLowerCorridorB210Arithmetic,
        directLowerCorridorArithmeticStateB,
        directLowerCorridorArithmeticState, directSourceFirstSlack,
        directSourceSecondSlack, directBoundedLowerCorridorAllowed,
        directBoundedMagnitude_value, Nat.min_def] at *
      split_ifs at * <;> omega
  · rcases h10 with ⟨hell, hrho, rfl, hb, hd, rfl⟩
    have : ell = 1 := Fin.ext hell
    subst ell
    have : rho = 0 := Fin.ext hrho
    subst rho
    have hallowed :
        1 ≤ index ∧ index ≤ lowerLength - 2 ∧
          (min c 3 = 1 ∨ index = lowerLength - 2) := by
      rcases hsource with hsource | hsource
      · simp [DirectLowerCorridorB201Arithmetic, Nat.min_def] at hsource
        split_ifs at hsource <;> omega
      · simp [DirectLowerCorridorB210Arithmetic, Nat.min_def] at hsource
        split_ifs at hsource <;> omega
    simpa [directLowerCorridorArithmeticStateB,
      directLowerCorridorArithmeticState, directSourceFirstSlack,
      directSourceSecondSlack, directBoundedLowerCorridorAllowed,
      directBoundedMagnitude_value] using hallowed
  · rcases h01 with
      ⟨hell, hrho, hlowerLength, rfl, hb, hd⟩
    have : ell = 0 := Fin.ext hell
    subst ell
    have : rho = 1 := Fin.ext hrho
    subst rho
    have hallowed :
        index ≤ lowerLength - 2 ∧
          1 ≤ min (d - (lowerLength - 1)) 2 + index ∧
          (min c 3 = 1 ∨
            b - (lowerLength - 1) = 0 ∧
              index = lowerLength - 2) :=
      directLowerCorridorB_zeroOne_arithmetic c b d lowerLength
        upperLength index hc hindex hlowerLength hb hd hsource
    simpa [directLowerCorridorArithmeticStateB,
      directLowerCorridorArithmeticState, directSourceFirstSlack,
      directSourceSecondSlack, directBoundedLowerCorridorAllowed,
      directBoundedMagnitude_value] using hallowed

private theorem directBoundedLowerCorridorAllowed_congr
    (left right : DirectBoundedSourceState) (index : Nat)
    (hregime : left.regime = right.regime)
    (hlength : left.lowerLength = right.lowerLength)
    (hc : left.c = right.c)
    (hfirst : left.firstSlack.value = right.firstSlack.value)
    (hsecond : left.secondSlack.value = right.secondSlack.value)
    (halpha : left.alpha = right.alpha)
    (hcolumn : left.lowerColumn = right.lowerColumn) :
    directBoundedLowerCorridorAllowed left index =
      directBoundedLowerCorridorAllowed right index := by
  simp [directBoundedLowerCorridorAllowed, hregime, hlength, hc, hfirst,
    hsecond, halpha, hcolumn]

/-- Every actual lower-half Corridor source is accepted by the matching
bounded classifier position.  The source theorem first selects one of the
four complete length-two slices; the bridge above turns its endpoints and
strict row bounds into the arithmetic propositions consumed by the finite
predicate. -/
theorem directBoundedLowerCorridorAllowed_of_source
    (c delta b d residualRank : Nat) (ell rho : Fin 2)
    (lowerTerminal upperTerminal : Vertex)
    (lowerWord upperWord : DirectBoundedReflectedWord)
    (hc : 1 ≤ c)
    (index : Fin
      ((directValueFiveRepresentative c delta b d residualRank
        ).rowLength .view012 c))
    (hregime :
      DirectSourceRegimeFacts ell rho
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 c)
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 (c + 1))
        b d residualRank)
    (hhalfPositive :
      (directValueFiveRepresentativeCut c delta b d residualRank
        ).lowerLayer.PositiveCapacities)
    (hhalfProper :
      (directValueFiveRepresentativeCut c delta b d residualRank
        ).lowerLayer.ProperRank)
    (hinterfaceMaximum :
      (directValueFiveRepresentativeCut c delta b d residualRank
        ).lowerLayer.coordinate
          ((directValueFiveRepresentative c delta b d residualRank
            ).canonicalRowVertex c index) 0 =
        (directValueFiveRepresentativeCut c delta b d residualRank
          ).lowerLayer.coordinateMaximum 0)
    (hcorridor :
      (directValueFiveRepresentativeCut c delta b d residualRank
        ).lowerLayer.Corridor lowerTerminal
          ((directValueFiveRepresentative c delta b d residualRank
            ).canonicalRowVertex c index)) :
    let layer :=
      directValueFiveRepresentative c delta b d residualRank
    let cut :=
      directValueFiveRepresentativeCut c delta b d residualRank
    let state :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord upperWord
    directBoundedLowerCorridorAllowed state index.val = true := by
  dsimp only
  let layer :=
    directValueFiveRepresentative c delta b d residualRank
  let cut :=
    directValueFiveRepresentativeCut c delta b d residualRank
  let interface := layer.canonicalRowVertex c index
  let state :=
    directSourceBoundedState layer cut lowerTerminal upperTerminal
      ell rho c delta b d residualRank lowerWord upperWord
  let arithmeticStateA :=
    directLowerCorridorArithmeticState c delta b d residualRank
      (layer.rowLength .view012 c)
      (layer.rowLength .view012 (c + 1)) index.val ell rho
  let arithmeticStateB :=
    directLowerCorridorArithmeticStateB c delta b d residualRank
      (layer.rowLength .view012 c)
      (layer.rowLength .view012 (c + 1)) index.val ell rho
  let lowerHalf : BoundedCompositionLayer :=
    { capacities := [c, b, d], rank := c + residualRank }
  have hcutLower : cut.lowerLayer = lowerHalf := by
    simpa only [cut, lowerHalf] using
      directRepresentativeCut_lowerLayer c delta b d residualRank
  have hhalfDimension : cut.lowerLayer.dimension = 3 := by
    rw [hcutLower]
    simp [lowerHalf, dimension]
  have hsource :=
    directCorridorSourceAlternatives cut.lowerLayer lowerTerminal interface
      hhalfPositive hhalfProper hhalfDimension hinterfaceMaximum hcorridor
  have hinterfaceCoordinates :=
    directRepresentative_currentInterface_coordinates
      c delta b d residualRank index
  have hhalfInterfaceZero :
      cut.lowerLayer.coordinate interface 0 = c := by
    change layer.coordinate interface 0 = c
    exact hinterfaceCoordinates.1
  have hhalfInterfaceOne :
      cut.lowerLayer.coordinate interface 1 =
        residualRank - d + index.val := by
    change layer.coordinate interface 1 = residualRank - d + index.val
    exact hinterfaceCoordinates.2.1
  have hhalfInterfaceTwo :
      cut.lowerLayer.coordinate interface 2 =
        residualRank - (residualRank - d + index.val) := by
    change layer.coordinate interface 2 =
      residualRank - (residualRank - d + index.val)
    exact hinterfaceCoordinates.2.2
  have hconcreteInterfaceZero :
      lowerHalf.coordinate interface 0 = c := by
    rw [← hcutLower]
    exact hhalfInterfaceZero
  have hconcreteInterfaceOne :
      lowerHalf.coordinate interface 1 =
        residualRank - d + index.val := by
    rw [← hcutLower]
    exact hhalfInterfaceOne
  have hconcreteInterfaceTwo :
      lowerHalf.coordinate interface 2 =
        residualRank - (residualRank - d + index.val) := by
    rw [← hcutLower]
    exact hhalfInterfaceTwo
  have hparentColumnLower :
      layer.columnLower .view012 c = residualRank - d := by
    simp [layer, directValueFiveRepresentative,
      directRepresentative_columnLower_view012]
  have hterminalVertex := hcorridor.2.1
  have hinterfaceVertex := hcorridor.2.2.1
  rcases hsource with ⟨hsplit, hbranchA | hbranchB⟩
  · rcases hbranchA with
      ⟨hone, htwo, view, hview, hrowLower, hrowUpper, hrowLength, _⟩
    have hterminalZero :
        cut.lowerLayer.coordinate lowerTerminal 0 = c - 1 := by
      omega
    have hterminalOne :
        cut.lowerLayer.coordinate lowerTerminal 1 =
          residualRank - d + index.val := by
      omega
    have hterminalTwo :
        cut.lowerLayer.coordinate lowerTerminal 2 =
          residualRank - (residualRank - d + index.val) + 1 := by
      omega
    have hconcreteTerminalZero :
        lowerHalf.coordinate lowerTerminal 0 = c - 1 := by
      rw [← hcutLower]
      exact hterminalZero
    have hconcreteTerminalOne :
        lowerHalf.coordinate lowerTerminal 1 =
          residualRank - d + index.val := by
      rw [← hcutLower]
      exact hterminalOne
    have hconcreteTerminalTwo :
        lowerHalf.coordinate lowerTerminal 2 =
          residualRank - (residualRank - d + index.val) + 1 := by
      rw [← hcutLower]
      exact hterminalTwo
    have halpha : state.alpha = 1 := by
      simp only [state, directSourceBoundedState]
      change c - layer.coordinate lowerTerminal 0 = 1
      change c - cut.lowerLayer.coordinate lowerTerminal 0 = 1
      omega
    have hlowerColumn : state.lowerColumn = index.val := by
      simp only [state, directSourceBoundedState]
      change layer.coordinate lowerTerminal 1 -
          layer.columnLower .view012 c = index.val
      change cut.lowerLayer.coordinate lowerTerminal 1 -
          layer.columnLower .view012 c = index.val
      rw [hparentColumnLower]
      omega
    rcases hview with rfl | rfl
    · have hendpoints :=
        directLengthTwo_adjacentColumnEndpoints cut.lowerLayer .view102
          lowerTerminal interface hhalfDimension hterminalVertex
          hinterfaceVertex
          (by
            simpa [OrderedPlanarView.rowCoordinate] using hone)
          (by
            simpa [OrderedPlanarView.columnCoordinate] using hsplit)
          (by
            simpa [OrderedPlanarView.rowCoordinate, hone] using hrowLower)
          (by
            simpa [OrderedPlanarView.rowCoordinate, hone] using hrowUpper)
          (by
            simpa [OrderedPlanarView.rowCoordinate, hone] using hrowLength)
      have hsourceArithmetic :
          DirectLowerCorridorA102Arithmetic c b d residualRank index.val := by
        simp only [DirectLowerCorridorA102Arithmetic]
        constructor
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_rowLower_view102,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceOne] using
            hrowLower
        constructor
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_rowUpper_view102,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceOne] using
            hrowUpper
        constructor
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_columnLower_view102,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteTerminalOne,
            hconcreteTerminalZero] using hendpoints.1
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_columnUpper_view102,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteTerminalOne,
            hconcreteInterfaceZero] using hendpoints.2
      have harithmetic :=
        directLowerCorridorA_arithmetic c delta b d residualRank
          (layer.rowLength .view012 c)
          (layer.rowLength .view012 (c + 1)) index.val ell rho hc index.isLt
          hregime (Or.inl hsourceArithmetic)
      rw [directBoundedLowerCorridorAllowed_congr state arithmeticStateA
        index.val (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) halpha
        hlowerColumn]
      exact harithmetic
    · have hendpoints :=
        directLengthTwo_adjacentColumnEndpoints cut.lowerLayer .view120
          interface lowerTerminal hhalfDimension hinterfaceVertex
          hterminalVertex
          (by
            simpa [OrderedPlanarView.rowCoordinate] using hone.symm)
          (by
            simpa [OrderedPlanarView.columnCoordinate] using htwo.symm)
          hrowLower hrowUpper hrowLength
      have hsourceArithmetic :
          DirectLowerCorridorA120Arithmetic c b d residualRank index.val := by
        simp only [DirectLowerCorridorA120Arithmetic]
        constructor
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_rowLower_view120,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceOne] using
            hrowLower
        constructor
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_rowUpper_view120,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceOne] using
            hrowUpper
        constructor
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_columnLower_view120,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteInterfaceOne,
            hconcreteInterfaceTwo] using hendpoints.1
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_columnUpper_view120,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteInterfaceOne,
            hconcreteTerminalTwo] using hendpoints.2
      have harithmetic :=
        directLowerCorridorA_arithmetic c delta b d residualRank
          (layer.rowLength .view012 c)
          (layer.rowLength .view012 (c + 1)) index.val ell rho hc index.isLt
          hregime (Or.inr hsourceArithmetic)
      rw [directBoundedLowerCorridorAllowed_congr state arithmeticStateA
        index.val (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) halpha
        hlowerColumn]
      exact harithmetic
  · rcases hbranchB with
      ⟨htwo, hone, view, hview, hrowLower, hrowUpper, hrowLength, _⟩
    have hterminalZero :
        cut.lowerLayer.coordinate lowerTerminal 0 = c - 1 := by
      omega
    have hterminalOne :
        cut.lowerLayer.coordinate lowerTerminal 1 =
          residualRank - d + index.val + 1 := by
      omega
    have hterminalTwo :
        cut.lowerLayer.coordinate lowerTerminal 2 =
          residualRank - (residualRank - d + index.val) := by
      omega
    have hconcreteTerminalZero :
        lowerHalf.coordinate lowerTerminal 0 = c - 1 := by
      rw [← hcutLower]
      exact hterminalZero
    have hconcreteTerminalOne :
        lowerHalf.coordinate lowerTerminal 1 =
          residualRank - d + index.val + 1 := by
      rw [← hcutLower]
      exact hterminalOne
    have hconcreteTerminalTwo :
        lowerHalf.coordinate lowerTerminal 2 =
          residualRank - (residualRank - d + index.val) := by
      rw [← hcutLower]
      exact hterminalTwo
    have halpha : state.alpha = 1 := by
      simp only [state, directSourceBoundedState]
      change c - layer.coordinate lowerTerminal 0 = 1
      change c - cut.lowerLayer.coordinate lowerTerminal 0 = 1
      omega
    have hlowerColumn : state.lowerColumn = index.val + 1 := by
      simp only [state, directSourceBoundedState]
      change layer.coordinate lowerTerminal 1 -
          layer.columnLower .view012 c = index.val + 1
      change cut.lowerLayer.coordinate lowerTerminal 1 -
          layer.columnLower .view012 c = index.val + 1
      rw [hparentColumnLower]
      omega
    rcases hview with rfl | rfl
    · have hendpoints :=
        directLengthTwo_adjacentColumnEndpoints cut.lowerLayer .view201
          lowerTerminal interface hhalfDimension hterminalVertex
          hinterfaceVertex
          (by
            simpa [OrderedPlanarView.rowCoordinate] using htwo)
          (by
            simpa [OrderedPlanarView.columnCoordinate] using hsplit)
          (by
            simpa [OrderedPlanarView.rowCoordinate, htwo] using hrowLower)
          (by
            simpa [OrderedPlanarView.rowCoordinate, htwo] using hrowUpper)
          (by
            simpa [OrderedPlanarView.rowCoordinate, htwo] using hrowLength)
      have hsourceArithmetic :
          DirectLowerCorridorB201Arithmetic c b d residualRank index.val := by
        simp only [DirectLowerCorridorB201Arithmetic]
        constructor
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_rowLower_view201,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceTwo] using
            hrowLower
        constructor
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_rowUpper_view201,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceTwo] using
            hrowUpper
        constructor
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_columnLower_view201,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteTerminalTwo,
            hconcreteTerminalZero] using hendpoints.1
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_columnUpper_view201,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteTerminalTwo,
            hconcreteInterfaceZero] using hendpoints.2
      have harithmetic :=
        directLowerCorridorB_arithmetic c delta b d residualRank
          (layer.rowLength .view012 c)
          (layer.rowLength .view012 (c + 1)) index.val ell rho hc index.isLt
          hregime (Or.inl hsourceArithmetic)
      rw [directBoundedLowerCorridorAllowed_congr state arithmeticStateB
        index.val (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) halpha
        hlowerColumn]
      exact harithmetic
    · have hendpoints :=
        directLengthTwo_adjacentColumnEndpoints cut.lowerLayer .view210
          interface lowerTerminal hhalfDimension hinterfaceVertex
          hterminalVertex
          (by
            simpa [OrderedPlanarView.rowCoordinate] using htwo.symm)
          (by
            simpa [OrderedPlanarView.columnCoordinate] using hone.symm)
          hrowLower hrowUpper hrowLength
      have hsourceArithmetic :
          DirectLowerCorridorB210Arithmetic c b d residualRank index.val := by
        simp only [DirectLowerCorridorB210Arithmetic]
        constructor
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_rowLower_view210,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceTwo] using
            hrowLower
        constructor
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_rowUpper_view210,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceTwo] using
            hrowUpper
        constructor
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_columnLower_view210,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteInterfaceTwo,
            hconcreteInterfaceOne] using hendpoints.1
        · simpa only [hcutLower, lowerHalf,
            directRepresentative_columnUpper_view210,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteInterfaceTwo,
            hconcreteTerminalOne] using hendpoints.2
      have harithmetic :=
        directLowerCorridorB_arithmetic c delta b d residualRank
          (layer.rowLength .view012 c)
          (layer.rowLength .view012 (c + 1)) index.val ell rho hc index.isLt
          hregime (Or.inr hsourceArithmetic)
      rw [directBoundedLowerCorridorAllowed_congr state arithmeticStateB
        index.val (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) halpha
        hlowerColumn]
      exact harithmetic

private def DirectUpperCorridorA102Arithmetic
    (delta b d residualRank index : Nat) : Prop :=
  let upperRank := residualRank - 1
  let y := upperRank - d + index
  upperRank - (delta + d) < y ∧
    y < min b upperRank ∧
    upperRank - y - d = 0 ∧
    min delta (upperRank - y) = 1

private def DirectUpperCorridorA120Arithmetic
    (delta b d residualRank index : Nat) : Prop :=
  let upperRank := residualRank - 1
  let y := upperRank - d + index
  let z := upperRank - y
  upperRank - (d + delta) < y ∧
    y < min b upperRank ∧
    upperRank - y - delta = z - 1 ∧
    min d (upperRank - y) = z

private def DirectUpperCorridorB201Arithmetic
    (delta b d residualRank index : Nat) : Prop :=
  let upperRank := residualRank - 1
  let y := upperRank - d + index
  let z := upperRank - y
  upperRank - (delta + b) < z ∧
    z < min d upperRank ∧
    upperRank - z - b = 0 ∧
    min delta (upperRank - z) = 1

private def DirectUpperCorridorB210Arithmetic
    (delta b d residualRank index : Nat) : Prop :=
  let upperRank := residualRank - 1
  let y := upperRank - d + index
  let z := upperRank - y
  upperRank - (b + delta) < z ∧
    z < min d upperRank ∧
    upperRank - z - delta = y - 1 ∧
    min b (upperRank - z) = y

private def directUpperCorridorArithmeticState
    (c delta b d residualRank lowerLength upperLength index : Nat)
    (ell rho : Fin 2) : DirectBoundedSourceState :=
  { regime := ⟨ell, rho⟩
    lowerLength
    upperLength
    c := min c 3
    delta := min delta 3
    firstSlack :=
      directBoundedMagnitude
        (directSourceFirstSlack ell rho lowerLength b residualRank)
    secondSlack :=
      directBoundedMagnitude
        (directSourceSecondSlack ell rho lowerLength b d residualRank)
    alpha := 0
    lowerColumn := 0
    beta := 1
    upperColumn := index
    lowerWord := ⟨[], none⟩
    upperWord := ⟨[], none⟩ }

private def directUpperCorridorArithmeticStateB
    (c delta b d residualRank lowerLength upperLength index : Nat)
    (ell rho : Fin 2) : DirectBoundedSourceState :=
  { directUpperCorridorArithmeticState c delta b d residualRank
      lowerLength upperLength index ell rho with
    upperColumn := (index : Int) - 1 }

private theorem directUpperCorridorA_zeroZero_arithmetic
    (c delta d residualRank lowerLength index : Nat)
    (hdelta : 1 ≤ delta) (hindex : index < lowerLength)
    (hresidualLower : lowerLength - 1 < residualRank)
    (hresidualUpper : residualRank ≤ d)
    (hsource :
      DirectUpperCorridorA102Arithmetic delta (lowerLength - 1) d
          residualRank index ∨
        DirectUpperCorridorA120Arithmetic delta (lowerLength - 1) d
          residualRank index) :
    directBoundedUpperCorridorAllowed
      (directUpperCorridorArithmeticState c delta (lowerLength - 1) d
        residualRank lowerLength lowerLength index 0 0) index = true := by
  rcases hsource with hsource | hsource
  all_goals
    simp [DirectUpperCorridorA102Arithmetic,
      DirectUpperCorridorA120Arithmetic,
      directUpperCorridorArithmeticState, directSourceFirstSlack,
      directSourceSecondSlack, directBoundedUpperCorridorAllowed,
      directBoundedMagnitude_value, Nat.min_def] at *
    split_ifs at * <;> omega

private theorem directUpperCorridorA_oneOne_102_arithmetic
    (c delta b residualRank lowerLength index : Nat)
    (hdelta : 1 ≤ delta) (hindex : index < lowerLength)
    (hresidualLower : lowerLength - 1 < residualRank)
    (hresidualUpper : residualRank ≤ b)
    (hsource :
      DirectUpperCorridorA102Arithmetic delta b (lowerLength - 1)
        residualRank index) :
    directBoundedUpperCorridorAllowed
      (directUpperCorridorArithmeticState c delta b (lowerLength - 1)
        residualRank lowerLength lowerLength index 1 1) index = true := by
  simp [DirectUpperCorridorA102Arithmetic,
    directUpperCorridorArithmeticState, directSourceFirstSlack,
    directSourceSecondSlack, directBoundedUpperCorridorAllowed,
    directBoundedMagnitude_value, Nat.min_def] at *
  split_ifs at * <;> omega

private theorem directUpperCorridorA_oneOne_120_arithmetic
    (c delta b residualRank lowerLength index : Nat)
    (hdelta : 1 ≤ delta) (hindex : index < lowerLength)
    (hresidualLower : lowerLength - 1 < residualRank)
    (hresidualUpper : residualRank ≤ b)
    (hsource :
      DirectUpperCorridorA120Arithmetic delta b (lowerLength - 1)
        residualRank index) :
    directBoundedUpperCorridorAllowed
      (directUpperCorridorArithmeticState c delta b (lowerLength - 1)
        residualRank lowerLength lowerLength index 1 1) index = true := by
  have hallowed :
      index ≤ lowerLength - 2 ∧
        2 ≤ min (residualRank - (lowerLength - 1)) 2 + index ∧
        (min delta 3 = 1 ∨ index = lowerLength - 2) := by
    simp [DirectUpperCorridorA120Arithmetic, Nat.min_def] at hsource
    split_ifs at hsource ⊢ <;> omega
  simp [directUpperCorridorArithmeticState, directSourceFirstSlack,
    directSourceSecondSlack, directBoundedUpperCorridorAllowed,
    directBoundedMagnitude_value]
  exact Or.inl hallowed

private theorem directUpperCorridorA_oneOne_arithmetic
    (c delta b residualRank lowerLength index : Nat)
    (hdelta : 1 ≤ delta) (hindex : index < lowerLength)
    (hresidualLower : lowerLength - 1 < residualRank)
    (hresidualUpper : residualRank ≤ b)
    (hsource :
      DirectUpperCorridorA102Arithmetic delta b (lowerLength - 1)
          residualRank index ∨
        DirectUpperCorridorA120Arithmetic delta b (lowerLength - 1)
          residualRank index) :
    directBoundedUpperCorridorAllowed
      (directUpperCorridorArithmeticState c delta b (lowerLength - 1)
        residualRank lowerLength lowerLength index 1 1) index = true := by
  rcases hsource with hsource | hsource
  · exact directUpperCorridorA_oneOne_102_arithmetic c delta b residualRank
      lowerLength index hdelta hindex hresidualLower hresidualUpper hsource
  · exact directUpperCorridorA_oneOne_120_arithmetic c delta b residualRank
      lowerLength index hdelta hindex hresidualLower hresidualUpper hsource

private theorem directUpperCorridorA_oneZero_arithmetic
    (c delta b d lowerLength index : Nat)
    (hdelta : 1 ≤ delta) (hindex : index < lowerLength + 1)
    (hb : lowerLength ≤ b) (hd : lowerLength ≤ d)
    (hsource :
      DirectUpperCorridorA102Arithmetic delta b d
          (b + d - lowerLength + 1) index ∨
        DirectUpperCorridorA120Arithmetic delta b d
          (b + d - lowerLength + 1) index) :
    directBoundedUpperCorridorAllowed
      (directUpperCorridorArithmeticState c delta b d
        (b + d - lowerLength + 1) lowerLength (lowerLength + 1)
        index 1 0) index = true := by
  rcases hsource with hsource | hsource
  all_goals
    simp [DirectUpperCorridorA102Arithmetic,
      DirectUpperCorridorA120Arithmetic,
      directUpperCorridorArithmeticState, directSourceFirstSlack,
      directSourceSecondSlack, directBoundedUpperCorridorAllowed,
      directBoundedMagnitude_value, Nat.min_def] at *
    split_ifs at * <;> omega

private theorem directUpperCorridorA_zeroOne_arithmetic
    (c delta b d upperLength index : Nat)
    (hdelta : 1 ≤ delta) (hindex : index < upperLength)
    (hb : upperLength ≤ b) (hd : upperLength ≤ d)
    (hsource :
      DirectUpperCorridorA102Arithmetic delta b d upperLength index ∨
        DirectUpperCorridorA120Arithmetic delta b d upperLength index) :
    directBoundedUpperCorridorAllowed
      (directUpperCorridorArithmeticState c delta b d upperLength
        (upperLength + 1) upperLength index 0 1) index = true := by
  rcases hsource with hsource | hsource
  all_goals
    simp [DirectUpperCorridorA102Arithmetic,
      DirectUpperCorridorA120Arithmetic,
      directUpperCorridorArithmeticState, directSourceFirstSlack,
      directSourceSecondSlack, directBoundedUpperCorridorAllowed,
      directBoundedMagnitude_value, Nat.min_def] at *
    split_ifs at * <;> omega

private theorem directUpperCorridorB_zeroZero_arithmetic
    (c delta d residualRank lowerLength index : Nat)
    (hdelta : 1 ≤ delta) (hindex : index < lowerLength)
    (hresidualLower : lowerLength - 1 < residualRank)
    (hresidualUpper : residualRank ≤ d)
    (hsource :
      DirectUpperCorridorB201Arithmetic delta (lowerLength - 1) d
          residualRank index ∨
        DirectUpperCorridorB210Arithmetic delta (lowerLength - 1) d
          residualRank index) :
    directBoundedUpperCorridorAllowed
      (directUpperCorridorArithmeticStateB c delta (lowerLength - 1) d
        residualRank lowerLength lowerLength index 0 0) index = true := by
  rcases hsource with hsource | hsource
  all_goals
    simp [DirectUpperCorridorB201Arithmetic,
      DirectUpperCorridorB210Arithmetic,
      directUpperCorridorArithmeticStateB,
      directUpperCorridorArithmeticState, directSourceFirstSlack,
      directSourceSecondSlack, directBoundedUpperCorridorAllowed,
      directBoundedMagnitude_value, Nat.min_def] at *
    split_ifs at * <;> omega

private theorem directUpperCorridorB_oneOne_arithmetic
    (c delta b residualRank lowerLength index : Nat)
    (hdelta : 1 ≤ delta) (hindex : index < lowerLength)
    (hresidualLower : lowerLength - 1 < residualRank)
    (hresidualUpper : residualRank ≤ b)
    (hsource :
      DirectUpperCorridorB201Arithmetic delta b (lowerLength - 1)
          residualRank index ∨
        DirectUpperCorridorB210Arithmetic delta b (lowerLength - 1)
          residualRank index) :
    directBoundedUpperCorridorAllowed
      (directUpperCorridorArithmeticStateB c delta b (lowerLength - 1)
        residualRank lowerLength lowerLength index 1 1) index = true := by
  rcases hsource with hsource | hsource
  all_goals
    simp [DirectUpperCorridorB201Arithmetic,
      DirectUpperCorridorB210Arithmetic,
      directUpperCorridorArithmeticStateB,
      directUpperCorridorArithmeticState, directSourceFirstSlack,
      directSourceSecondSlack, directBoundedUpperCorridorAllowed,
      directBoundedMagnitude_value, Nat.min_def] at *
    split_ifs at * <;> omega

private theorem directUpperCorridorB_oneZero_arithmetic
    (c delta b d lowerLength index : Nat)
    (hdelta : 1 ≤ delta) (hindex : index < lowerLength + 1)
    (hb : lowerLength ≤ b) (hd : lowerLength ≤ d)
    (hsource :
      DirectUpperCorridorB201Arithmetic delta b d
          (b + d - lowerLength + 1) index ∨
        DirectUpperCorridorB210Arithmetic delta b d
          (b + d - lowerLength + 1) index) :
    directBoundedUpperCorridorAllowed
      (directUpperCorridorArithmeticStateB c delta b d
        (b + d - lowerLength + 1) lowerLength (lowerLength + 1)
        index 1 0) index = true := by
  rcases hsource with hsource | hsource
  all_goals
    simp [DirectUpperCorridorB201Arithmetic,
      DirectUpperCorridorB210Arithmetic,
      directUpperCorridorArithmeticStateB,
      directUpperCorridorArithmeticState, directSourceFirstSlack,
      directSourceSecondSlack, directBoundedUpperCorridorAllowed,
      directBoundedMagnitude_value, Nat.min_def] at *
    split_ifs at * <;> omega

private theorem directUpperCorridorB_zeroOne_arithmetic
    (c delta b d upperLength index : Nat)
    (hdelta : 1 ≤ delta) (hindex : index < upperLength)
    (hb : upperLength ≤ b) (hd : upperLength ≤ d)
    (hsource :
      DirectUpperCorridorB201Arithmetic delta b d upperLength index ∨
        DirectUpperCorridorB210Arithmetic delta b d upperLength index) :
    directBoundedUpperCorridorAllowed
      (directUpperCorridorArithmeticStateB c delta b d upperLength
        (upperLength + 1) upperLength index 0 1) index = true := by
  rcases hsource with hsource | hsource
  all_goals
    simp [DirectUpperCorridorB201Arithmetic,
      DirectUpperCorridorB210Arithmetic,
      directUpperCorridorArithmeticStateB,
      directUpperCorridorArithmeticState, directSourceFirstSlack,
      directSourceSecondSlack, directBoundedUpperCorridorAllowed,
      directBoundedMagnitude_value, Nat.min_def] at *
    split_ifs at * <;> omega

private theorem directUpperCorridorA_arithmetic
    (c delta b d residualRank lowerLength upperLength index : Nat)
    (ell rho : Fin 2)
    (hdelta : 1 ≤ delta) (hindex : index < upperLength)
    (hregime :
      DirectSourceRegimeFacts ell rho lowerLength upperLength b d
        residualRank)
    (hsource :
      DirectUpperCorridorA102Arithmetic delta b d residualRank index ∨
        DirectUpperCorridorA120Arithmetic delta b d residualRank index) :
    directBoundedUpperCorridorAllowed
      (directUpperCorridorArithmeticState c delta b d residualRank
        lowerLength upperLength index ell rho) index = true := by
  rcases hregime with h00 | h11 | h10 | h01
  · rcases h00 with
      ⟨hell, hrho, hlength, hb, hresidualLower, hresidualUpper⟩
    have : ell = 0 := Fin.ext hell
    subst ell
    have : rho = 0 := Fin.ext hrho
    subst rho
    subst upperLength
    subst b
    exact directUpperCorridorA_zeroZero_arithmetic c delta d residualRank
      lowerLength index hdelta hindex hresidualLower hresidualUpper hsource
  · rcases h11 with
      ⟨hell, hrho, hlength, hd, hresidualLower, hresidualUpper⟩
    have : ell = 1 := Fin.ext hell
    subst ell
    have : rho = 1 := Fin.ext hrho
    subst rho
    subst upperLength
    subst d
    exact directUpperCorridorA_oneOne_arithmetic c delta b residualRank
      lowerLength index hdelta hindex hresidualLower hresidualUpper hsource
  · rcases h10 with ⟨hell, hrho, hlength, hb, hd, hresidual⟩
    have : ell = 1 := Fin.ext hell
    subst ell
    have : rho = 0 := Fin.ext hrho
    subst rho
    subst upperLength
    subst residualRank
    exact directUpperCorridorA_oneZero_arithmetic c delta b d lowerLength
      index hdelta hindex hb hd hsource
  · rcases h01 with ⟨hell, hrho, hlength, hresidual, hb, hd⟩
    have : ell = 0 := Fin.ext hell
    subst ell
    have : rho = 1 := Fin.ext hrho
    subst rho
    subst lowerLength
    subst residualRank
    exact directUpperCorridorA_zeroOne_arithmetic c delta b d upperLength
      index hdelta hindex hb hd hsource

private theorem directUpperCorridorB_arithmetic
    (c delta b d residualRank lowerLength upperLength index : Nat)
    (ell rho : Fin 2)
    (hdelta : 1 ≤ delta) (hindex : index < upperLength)
    (hregime :
      DirectSourceRegimeFacts ell rho lowerLength upperLength b d
        residualRank)
    (hsource :
      DirectUpperCorridorB201Arithmetic delta b d residualRank index ∨
        DirectUpperCorridorB210Arithmetic delta b d residualRank index) :
    directBoundedUpperCorridorAllowed
      (directUpperCorridorArithmeticStateB c delta b d residualRank
        lowerLength upperLength index ell rho) index = true := by
  rcases hregime with h00 | h11 | h10 | h01
  · rcases h00 with
      ⟨hell, hrho, hlength, hb, hresidualLower, hresidualUpper⟩
    have : ell = 0 := Fin.ext hell
    subst ell
    have : rho = 0 := Fin.ext hrho
    subst rho
    subst upperLength
    subst b
    exact directUpperCorridorB_zeroZero_arithmetic c delta d residualRank
      lowerLength index hdelta hindex hresidualLower hresidualUpper hsource
  · rcases h11 with
      ⟨hell, hrho, hlength, hd, hresidualLower, hresidualUpper⟩
    have : ell = 1 := Fin.ext hell
    subst ell
    have : rho = 1 := Fin.ext hrho
    subst rho
    subst upperLength
    subst d
    exact directUpperCorridorB_oneOne_arithmetic c delta b residualRank
      lowerLength index hdelta hindex hresidualLower hresidualUpper hsource
  · rcases h10 with ⟨hell, hrho, hlength, hb, hd, hresidual⟩
    have : ell = 1 := Fin.ext hell
    subst ell
    have : rho = 0 := Fin.ext hrho
    subst rho
    subst upperLength
    subst residualRank
    exact directUpperCorridorB_oneZero_arithmetic c delta b d lowerLength
      index hdelta hindex hb hd hsource
  · rcases h01 with ⟨hell, hrho, hlength, hresidual, hb, hd⟩
    have : ell = 0 := Fin.ext hell
    subst ell
    have : rho = 1 := Fin.ext hrho
    subst rho
    subst lowerLength
    subst residualRank
    exact directUpperCorridorB_zeroOne_arithmetic c delta b d upperLength
      index hdelta hindex hb hd hsource

private theorem directBoundedUpperCorridorAllowed_congr
    (left right : DirectBoundedSourceState) (index : Nat)
    (hregime : left.regime = right.regime)
    (hlength : left.lowerLength = right.lowerLength)
    (hdelta : left.delta = right.delta)
    (hfirst : left.firstSlack.value = right.firstSlack.value)
    (hsecond : left.secondSlack.value = right.secondSlack.value)
    (hbeta : left.beta = right.beta)
    (hcolumn : left.upperColumn = right.upperColumn) :
    directBoundedUpperCorridorAllowed left index =
      directBoundedUpperCorridorAllowed right index := by
  simp [directBoundedUpperCorridorAllowed, hregime, hlength, hdelta, hfirst,
    hsecond, hbeta, hcolumn]

theorem directBoundedUpperCorridorAllowed_of_source
    (c delta b d residualRank : Nat) (ell rho : Fin 2)
    (lowerTerminal upperTerminal : Vertex)
    (lowerWord upperWord : DirectBoundedReflectedWord)
    (hdelta : 1 ≤ delta)
    (index : Fin
      ((directValueFiveRepresentative c delta b d residualRank
        ).rowLength .view012 (c + 1)))
    (hregime :
      DirectSourceRegimeFacts ell rho
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 c)
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 (c + 1))
        b d residualRank)
    (hupperTerminal :
      (directValueFiveRepresentative c delta b d residualRank
        ).IsVertex upperTerminal)
    (hhalfPositive :
      (directValueFiveRepresentativeCut c delta b d residualRank
        ).upperLayer.PositiveCapacities)
    (hhalfProper :
      (directValueFiveRepresentativeCut c delta b d residualRank
        ).upperLayer.ProperRank)
    (hinterfaceZero :
      (directValueFiveRepresentativeCut c delta b d residualRank
        ).upperLayer.coordinate
          ((directValueFiveRepresentativeCut c delta b d residualRank
            ).translateUpper
            ((directValueFiveRepresentative c delta b d residualRank
              ).canonicalRowVertex (c + 1) index)) 0 = 0)
    (hinterfaceMinimum :
      (directValueFiveRepresentativeCut c delta b d residualRank
        ).upperLayer.coordinate
          ((directValueFiveRepresentativeCut c delta b d residualRank
            ).translateUpper
            ((directValueFiveRepresentative c delta b d residualRank
              ).canonicalRowVertex (c + 1) index)) 0 =
        (directValueFiveRepresentativeCut c delta b d residualRank
          ).upperLayer.coordinateMinimum 0)
    (hcorridor :
      (directValueFiveRepresentativeCut c delta b d residualRank
        ).upperLayer.Corridor
          ((directValueFiveRepresentativeCut c delta b d residualRank
            ).translateUpper
            ((directValueFiveRepresentative c delta b d residualRank
              ).canonicalRowVertex (c + 1) index))
          ((directValueFiveRepresentativeCut c delta b d residualRank
            ).translateUpper upperTerminal)) :
    let layer :=
      directValueFiveRepresentative c delta b d residualRank
    let cut :=
      directValueFiveRepresentativeCut c delta b d residualRank
    let state :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord upperWord
    directBoundedUpperCorridorAllowed state index.val = true := by
  dsimp only
  let layer :=
    directValueFiveRepresentative c delta b d residualRank
  let cut :=
    directValueFiveRepresentativeCut c delta b d residualRank
  let parentInterface := layer.canonicalRowVertex (c + 1) index
  let interface := cut.translateUpper parentInterface
  let terminal := cut.translateUpper upperTerminal
  let state :=
    directSourceBoundedState layer cut lowerTerminal upperTerminal
      ell rho c delta b d residualRank lowerWord upperWord
  let arithmeticStateA :=
    directUpperCorridorArithmeticState c delta b d residualRank
      (layer.rowLength .view012 c)
      (layer.rowLength .view012 (c + 1)) index.val ell rho
  let arithmeticStateB :=
    directUpperCorridorArithmeticStateB c delta b d residualRank
      (layer.rowLength .view012 c)
      (layer.rowLength .view012 (c + 1)) index.val ell rho
  let upperHalf : BoundedCompositionLayer :=
    { capacities := [delta, b, d], rank := residualRank - 1 }
  have hcutUpper : cut.upperLayer = upperHalf := by
    simpa only [cut, upperHalf] using
      directRepresentativeCut_upperLayer c delta b d residualRank
  have hhalfDimension : cut.upperLayer.dimension = 3 := by
    rw [hcutUpper]
    simp [upperHalf, dimension]
  have hsource :=
    directCorridorSourceAlternatives_minimum cut.upperLayer terminal interface
      hhalfPositive hhalfProper hhalfDimension hinterfaceMinimum
      (corridor_symm cut.upperLayer interface terminal hcorridor)
  have hhalfInterfaceZero :
      cut.upperLayer.coordinate interface 0 = 0 := by
    exact hinterfaceZero
  have hinterfaceCoordinates :=
    directRepresentative_nextInterface_coordinates
      c delta b d residualRank index
  have hhalfInterfaceOne :
      cut.upperLayer.coordinate interface 1 =
        residualRank - 1 - d + index.val := by
    change layer.coordinate (cut.translateUpper parentInterface) 1 =
      residualRank - 1 - d + index.val
    rw [cut.translateUpper_coordinate_of_ne parentInterface 1
      (by simp [cut, directValueFiveRepresentativeCut])]
    exact hinterfaceCoordinates.2.1
  have hhalfInterfaceTwo :
      cut.upperLayer.coordinate interface 2 =
        residualRank - 1 -
          (residualRank - 1 - d + index.val) := by
    change layer.coordinate (cut.translateUpper parentInterface) 2 =
      residualRank - 1 - (residualRank - 1 - d + index.val)
    rw [cut.translateUpper_coordinate_of_ne parentInterface 2
      (by simp [cut, directValueFiveRepresentativeCut])]
    exact hinterfaceCoordinates.2.2
  have hconcreteInterfaceZero :
      upperHalf.coordinate interface 0 = 0 := by
    rw [← hcutUpper]
    exact hinterfaceZero
  have hconcreteInterfaceOne :
      upperHalf.coordinate interface 1 =
        residualRank - 1 - d + index.val := by
    rw [← hcutUpper]
    exact hhalfInterfaceOne
  have hconcreteInterfaceTwo :
      upperHalf.coordinate interface 2 =
        residualRank - 1 -
          (residualRank - 1 - d + index.val) := by
    rw [← hcutUpper]
    exact hhalfInterfaceTwo
  have hparentColumnLower :
      layer.columnLower .view012 (c + 1) =
        residualRank - 1 - d := by
    simp [layer, directValueFiveRepresentative,
      directRepresentative_columnLower_view012]
    omega
  have hterminalLength : upperTerminal.length = layer.dimension :=
    layer.isVertex_length upperTerminal hupperTerminal
  have htranslateTerminalZero :
      cut.upperLayer.coordinate terminal 0 =
        layer.coordinate upperTerminal 0 - c - 1 := by
    change layer.coordinate (cut.translateUpper upperTerminal) 0 =
      layer.coordinate upperTerminal 0 - c - 1
    have hself :=
      cut.translateUpper_coordinate_self upperTerminal hterminalLength
    simpa only [cut, directValueFiveRepresentativeCut] using hself
  have hterminalVertex := hcorridor.2.2.1
  have hinterfaceVertex := hcorridor.2.1
  rcases hsource with ⟨hsplit, hbranchA | hbranchB⟩
  · rcases hbranchA with
      ⟨hone, htwo, view, hview, hrowLower, hrowUpper, hrowLength, _⟩
    have hterminalZero :
        cut.upperLayer.coordinate terminal 0 = 1 := by
      omega
    have hterminalOne :
        cut.upperLayer.coordinate terminal 1 =
          residualRank - 1 - d + index.val := by
      omega
    have hterminalTwo :
        cut.upperLayer.coordinate terminal 2 =
          (residualRank - 1 -
            (residualRank - 1 - d + index.val)) - 1 := by
      omega
    have hconcreteTerminalZero :
        upperHalf.coordinate terminal 0 = 1 := by
      rw [← hcutUpper]
      exact hterminalZero
    have hconcreteTerminalOne :
        upperHalf.coordinate terminal 1 =
          residualRank - 1 - d + index.val := by
      rw [← hcutUpper]
      exact hterminalOne
    have hconcreteTerminalTwo :
        upperHalf.coordinate terminal 2 =
          (residualRank - 1 -
            (residualRank - 1 - d + index.val)) - 1 := by
      rw [← hcutUpper]
      exact hterminalTwo
    have hbeta : state.beta = 1 := by
      simp only [state, directSourceBoundedState]
      change layer.coordinate upperTerminal 0 - (c + 1) = 1
      omega
    have hupperColumn : state.upperColumn = (index.val : Int) := by
      simp only [state, directSourceBoundedState]
      change (layer.coordinate upperTerminal 1 : Int) -
          (layer.columnLower .view012 (c + 1) : Int) = index.val
      have hterminalParentOne :
          cut.upperLayer.coordinate terminal 1 =
            layer.coordinate upperTerminal 1 := by
        change layer.coordinate (cut.translateUpper upperTerminal) 1 =
          layer.coordinate upperTerminal 1
        rw [cut.translateUpper_coordinate_of_ne upperTerminal 1
          (by simp [cut, directValueFiveRepresentativeCut])]
      rw [← hterminalParentOne, hparentColumnLower, hterminalOne]
      omega
    rcases hview with rfl | rfl
    · have hendpoints :=
        directLengthTwo_adjacentColumnEndpoints cut.upperLayer .view102
          interface terminal hhalfDimension hinterfaceVertex hterminalVertex
          (by
            simpa [OrderedPlanarView.rowCoordinate] using hone.symm)
          (by
            simpa [OrderedPlanarView.columnCoordinate] using hsplit)
          hrowLower hrowUpper hrowLength
      have hsourceArithmetic :
          DirectUpperCorridorA102Arithmetic delta b d residualRank
            index.val := by
        simp only [DirectUpperCorridorA102Arithmetic]
        constructor
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_rowLower_view102,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceOne] using
            hrowLower
        constructor
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_rowUpper_view102,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceOne] using
            hrowUpper
        constructor
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_columnLower_view102,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteInterfaceOne,
            hconcreteInterfaceZero] using hendpoints.1
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_columnUpper_view102,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteInterfaceOne,
            hconcreteTerminalZero] using hendpoints.2
      have harithmetic :=
        directUpperCorridorA_arithmetic c delta b d residualRank
          (layer.rowLength .view012 c)
          (layer.rowLength .view012 (c + 1)) index.val ell rho hdelta
          index.isLt hregime (Or.inl hsourceArithmetic)
      rw [directBoundedUpperCorridorAllowed_congr state arithmeticStateA
        index.val (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hbeta
        hupperColumn]
      exact harithmetic
    · have hendpoints :=
        directLengthTwo_adjacentColumnEndpoints cut.upperLayer .view120
          terminal interface hhalfDimension hterminalVertex hinterfaceVertex
          (by
            simpa [OrderedPlanarView.rowCoordinate] using hone)
          (by
            simpa [OrderedPlanarView.columnCoordinate] using htwo.symm)
          (by
            simpa [OrderedPlanarView.rowCoordinate, hone] using hrowLower)
          (by
            simpa [OrderedPlanarView.rowCoordinate, hone] using hrowUpper)
          (by
            simpa [OrderedPlanarView.rowCoordinate, hone] using hrowLength)
      have hsourceArithmetic :
          DirectUpperCorridorA120Arithmetic delta b d residualRank
            index.val := by
        simp only [DirectUpperCorridorA120Arithmetic]
        constructor
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_rowLower_view120,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceOne] using
            hrowLower
        constructor
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_rowUpper_view120,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceOne] using
            hrowUpper
        constructor
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_columnLower_view120,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteTerminalOne,
            hconcreteTerminalTwo] using hendpoints.1
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_columnUpper_view120,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteTerminalOne,
            hconcreteInterfaceTwo] using hendpoints.2
      have harithmetic :=
        directUpperCorridorA_arithmetic c delta b d residualRank
          (layer.rowLength .view012 c)
          (layer.rowLength .view012 (c + 1)) index.val ell rho hdelta
          index.isLt hregime (Or.inr hsourceArithmetic)
      rw [directBoundedUpperCorridorAllowed_congr state arithmeticStateA
        index.val (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hbeta
        hupperColumn]
      exact harithmetic
  · rcases hbranchB with
      ⟨htwo, hone, view, hview, hrowLower, hrowUpper, hrowLength, _⟩
    have hterminalZero :
        cut.upperLayer.coordinate terminal 0 = 1 := by
      omega
    have hterminalOne :
        cut.upperLayer.coordinate terminal 1 =
          (residualRank - 1 - d + index.val) - 1 := by
      omega
    have hterminalTwo :
        cut.upperLayer.coordinate terminal 2 =
          residualRank - 1 -
            (residualRank - 1 - d + index.val) := by
      omega
    have hconcreteTerminalZero :
        upperHalf.coordinate terminal 0 = 1 := by
      rw [← hcutUpper]
      exact hterminalZero
    have hconcreteTerminalOne :
        upperHalf.coordinate terminal 1 =
          (residualRank - 1 - d + index.val) - 1 := by
      rw [← hcutUpper]
      exact hterminalOne
    have hconcreteTerminalTwo :
        upperHalf.coordinate terminal 2 =
          residualRank - 1 -
            (residualRank - 1 - d + index.val) := by
      rw [← hcutUpper]
      exact hterminalTwo
    have hbeta : state.beta = 1 := by
      simp only [state, directSourceBoundedState]
      change layer.coordinate upperTerminal 0 - (c + 1) = 1
      omega
    have hupperColumn :
        state.upperColumn = (index.val : Int) - 1 := by
      simp only [state, directSourceBoundedState]
      change (layer.coordinate upperTerminal 1 : Int) -
          (layer.columnLower .view012 (c + 1) : Int) =
        (index.val : Int) - 1
      have hterminalParentOne :
          cut.upperLayer.coordinate terminal 1 =
            layer.coordinate upperTerminal 1 := by
        change layer.coordinate (cut.translateUpper upperTerminal) 1 =
          layer.coordinate upperTerminal 1
        rw [cut.translateUpper_coordinate_of_ne upperTerminal 1
          (by simp [cut, directValueFiveRepresentativeCut])]
      rw [← hterminalParentOne, hparentColumnLower, hterminalOne]
      omega
    rcases hview with rfl | rfl
    · have hendpoints :=
        directLengthTwo_adjacentColumnEndpoints cut.upperLayer .view201
          interface terminal hhalfDimension hinterfaceVertex hterminalVertex
          (by
            simpa [OrderedPlanarView.rowCoordinate] using htwo.symm)
          (by
            simpa [OrderedPlanarView.columnCoordinate] using hsplit)
          hrowLower hrowUpper hrowLength
      have hsourceArithmetic :
          DirectUpperCorridorB201Arithmetic delta b d residualRank
            index.val := by
        simp only [DirectUpperCorridorB201Arithmetic]
        constructor
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_rowLower_view201,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceTwo] using
            hrowLower
        constructor
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_rowUpper_view201,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceTwo] using
            hrowUpper
        constructor
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_columnLower_view201,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteInterfaceTwo,
            hconcreteInterfaceZero] using hendpoints.1
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_columnUpper_view201,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteInterfaceTwo,
            hconcreteTerminalZero] using hendpoints.2
      have harithmetic :=
        directUpperCorridorB_arithmetic c delta b d residualRank
          (layer.rowLength .view012 c)
          (layer.rowLength .view012 (c + 1)) index.val ell rho hdelta
          index.isLt hregime (Or.inl hsourceArithmetic)
      rw [directBoundedUpperCorridorAllowed_congr state arithmeticStateB
        index.val (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hbeta
        hupperColumn]
      exact harithmetic
    · have hendpoints :=
        directLengthTwo_adjacentColumnEndpoints cut.upperLayer .view210
          terminal interface hhalfDimension hterminalVertex hinterfaceVertex
          (by
            simpa [OrderedPlanarView.rowCoordinate] using htwo)
          (by
            simpa [OrderedPlanarView.columnCoordinate] using hone.symm)
          (by
            simpa [OrderedPlanarView.rowCoordinate, htwo] using hrowLower)
          (by
            simpa [OrderedPlanarView.rowCoordinate, htwo] using hrowUpper)
          (by
            simpa [OrderedPlanarView.rowCoordinate, htwo] using hrowLength)
      have hsourceArithmetic :
          DirectUpperCorridorB210Arithmetic delta b d residualRank
            index.val := by
        simp only [DirectUpperCorridorB210Arithmetic]
        constructor
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_rowLower_view210,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceTwo] using
            hrowLower
        constructor
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_rowUpper_view210,
            OrderedPlanarView.rowCoordinate, hconcreteInterfaceTwo] using
            hrowUpper
        constructor
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_columnLower_view210,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteTerminalTwo,
            hconcreteTerminalOne] using hendpoints.1
        · simpa only [hcutUpper, upperHalf,
            directRepresentative_columnUpper_view210,
            OrderedPlanarView.rowCoordinate,
            OrderedPlanarView.columnCoordinate, hconcreteTerminalTwo,
            hconcreteInterfaceOne] using hendpoints.2
      have harithmetic :=
        directUpperCorridorB_arithmetic c delta b d residualRank
          (layer.rowLength .view012 c)
          (layer.rowLength .view012 (c + 1)) index.val ell rho hdelta
          index.isLt hregime (Or.inr hsourceArithmetic)
      rw [directBoundedUpperCorridorAllowed_congr state arithmeticStateB
        index.val (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) hbeta
        hupperColumn]
      exact harithmetic

structure DirectSourceRailData
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (b d residualRank : Nat) (ell rho : Fin 2) : Prop where
  length :
    layer.rowLength .view012 (cut.cut + 1) + rho.val =
      layer.rowLength .view012 cut.cut + ell.val
  lower_shift :
    layer.columnLower .view012 cut.cut =
      layer.columnLower .view012 (cut.cut + 1) + ell.val
  upper_shift :
    layer.columnUpper .view012 cut.cut =
      layer.columnUpper .view012 (cut.cut + 1) + rho.val
  regime :
    DirectSourceRegimeFacts ell rho
      (layer.rowLength .view012 cut.cut)
      (layer.rowLength .view012 (cut.cut + 1)) b d residualRank
  rail_edge :
    ∀ lower upper, RailAdj ell lower upper →
      cut.CrossingEdge (layer.canonicalRowVertex cut.cut lower)
        (layer.canonicalRowVertex (cut.cut + 1) upper)

theorem directRepresentative_sourceRailData
    (c delta b d residualRank : Nat)
    (hrowLower :
      (directValueFiveRepresentative c delta b d residualRank
        ).rowLower .view012 ≤ c)
    (hrowUpper :
      c + 1 ≤
        (directValueFiveRepresentative c delta b d residualRank
          ).rowUpper .view012) :
    ∃ ell rho,
      DirectSourceRailData
        (directValueFiveRepresentative c delta b d residualRank)
        (directValueFiveRepresentativeCut c delta b d residualRank)
        b d residualRank ell rho := by
  let layer := directValueFiveRepresentative c delta b d residualRank
  let cut := directValueFiveRepresentativeCut c delta b d residualRank
  have hsteps := directInterfaceEndpointStep layer c hrowLower hrowUpper
  rcases hsteps.1 with hlower | hlower <;>
    rcases hsteps.2 with hupper | hupper
  · have hregime :=
      directRailRegime_zero_zero layer c hrowLower hrowUpper hlower hupper
    refine ⟨0, 0, {
      length := by
        simpa [directValueFiveRepresentativeCut] using hregime.1
      lower_shift := by
        simpa [directValueFiveRepresentativeCut] using hlower
      upper_shift := by
        simpa [directValueFiveRepresentativeCut] using hupper
      regime := ?_
      rail_edge := ?_ }⟩
    · left
      simpa [layer, directValueFiveRepresentativeCut,
        directValueFiveRepresentative, capacity] using hregime
    · intro lower upper hadjacent
      exact crossingEdge_canonicalRowVertex_of_railAdj layer cut
        ⟨0, by omega⟩ hrowLower hrowUpper
        (by simp [layer, directValueFiveRepresentative, dimension])
        (by simp [cut, directValueFiveRepresentativeCut])
        (by simpa [cut, directValueFiveRepresentativeCut] using hlower)
        lower upper hadjacent
  · have hregime :=
      directRailRegime_zero_one layer c hrowLower hrowUpper hlower hupper
    refine ⟨0, 1, {
      length := by
        simpa [directValueFiveRepresentativeCut] using hregime.1.symm
      lower_shift := by
        simpa [directValueFiveRepresentativeCut] using hlower
      upper_shift := by
        simpa [directValueFiveRepresentativeCut] using hupper.symm
      regime := ?_
      rail_edge := ?_ }⟩
    · right; right; right
      simpa [layer, directValueFiveRepresentativeCut,
        directValueFiveRepresentative, capacity] using hregime
    · intro lower upper hadjacent
      exact crossingEdge_canonicalRowVertex_of_railAdj layer cut
        ⟨0, by omega⟩ hrowLower hrowUpper
        (by simp [layer, directValueFiveRepresentative, dimension])
        (by simp [cut, directValueFiveRepresentativeCut])
        (by simpa [cut, directValueFiveRepresentativeCut] using hlower)
        lower upper hadjacent
  · have hregime :=
      directRailRegime_one_zero layer c hrowLower hrowUpper hlower hupper
    refine ⟨1, 0, {
      length := by
        simpa [directValueFiveRepresentativeCut] using hregime.1
      lower_shift := by
        simpa [directValueFiveRepresentativeCut] using hlower.symm
      upper_shift := by
        simpa [directValueFiveRepresentativeCut] using hupper
      regime := ?_
      rail_edge := ?_ }⟩
    · right; right; left
      simpa [layer, directValueFiveRepresentativeCut,
        directValueFiveRepresentative, capacity] using hregime
    · intro lower upper hadjacent
      exact crossingEdge_canonicalRowVertex_of_railAdj layer cut
        ⟨1, by omega⟩ hrowLower hrowUpper
        (by simp [layer, directValueFiveRepresentative, dimension])
        (by simp [cut, directValueFiveRepresentativeCut])
        (by simpa [cut, directValueFiveRepresentativeCut] using hlower.symm)
        lower upper hadjacent
  · have hregime :=
      directRailRegime_one_one layer c hrowLower hrowUpper hlower hupper
    refine ⟨1, 1, {
      length := by
        simpa [directValueFiveRepresentativeCut] using hregime.1
      lower_shift := by
        simpa [directValueFiveRepresentativeCut] using hlower.symm
      upper_shift := by
        simpa [directValueFiveRepresentativeCut] using hupper.symm
      regime := ?_
      rail_edge := ?_ }⟩
    · right; left
      simpa [layer, directValueFiveRepresentativeCut,
        directValueFiveRepresentative, capacity] using hregime
    · intro lower upper hadjacent
      exact crossingEdge_canonicalRowVertex_of_railAdj layer cut
        ⟨1, by omega⟩ hrowLower hrowUpper
        (by simp [layer, directValueFiveRepresentative, dimension])
        (by simp [cut, directValueFiveRepresentativeCut])
        (by simpa [cut, directValueFiveRepresentativeCut] using hlower.symm)
        lower upper hadjacent

/-- The source-facing equality package for one bounded carrier state.  Its
fields are precisely the regime, lengths, terminal positions, and two
whole reflected words used by the finite classifier. -/
structure DirectBoundedSourceStateMatches
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (state : DirectBoundedSourceState) : Prop where
  regime_ell : state.regime.ell = ell
  regime_rho : state.regime.rho = rho
  lower_length :
    state.lowerLength = layer.rowLength .view012 cut.cut
  upper_length :
    state.upperLength = layer.rowLength .view012 (cut.cut + 1)
  lower_shift :
    layer.columnLower .view012 cut.cut =
      layer.columnLower .view012 (cut.cut + 1) + ell.val
  upper_shift :
    layer.columnUpper .view012 cut.cut =
      layer.columnUpper .view012 (cut.cut + 1) + rho.val
  alpha :
    state.alpha =
      cut.cut - layer.coordinate lowerTerminal 0
  lower_column :
    state.lowerColumn =
      layer.coordinate lowerTerminal 1 -
        layer.columnLower .view012 cut.cut
  beta :
    state.beta =
      layer.coordinate upperTerminal 0 - (cut.cut + 1)
  upper_column :
    state.upperColumn =
      (layer.coordinate upperTerminal 1 : Int) -
        (layer.columnLower .view012 (cut.cut + 1) : Int)
  lower_word :
    state.lowerWord.reasons =
      directLowerInterfaceReasonWord layer cut lowerTerminal
  upper_word :
    state.upperWord.reasons =
      directUpperInterfaceReasonWord layer cut upperTerminal

private theorem directExtremeWordRecord_mem_records
    (presentation : SmallActivePresentation)
    (hpresentation : presentation ∈ eligibleSmallActivePresentations)
    (minimumSide : Bool) (terminal : Vertex)
    (hterminal : presentation.layer.IsVertex terminal)
    (hlengthLower :
      2 ≤ (directExtremeWordRecord presentation minimumSide terminal).length)
    (hlengthUpper :
      (directExtremeWordRecord presentation minimumSide terminal).length ≤ 4)
    (hsmall :
      .smallFactor ∈
        (directExtremeWordRecord presentation minimumSide terminal).reasons) :
    directExtremeWordRecord presentation minimumSide terminal ∈
      directExtremeWordRecords := by
  simp only [directExtremeWordRecords, List.mem_filter]
  constructor
  · simp only [List.mem_flatMap]
    refine ⟨presentation, hpresentation, terminal, hterminal, ?_⟩
    cases minimumSide <;> simp
  · simp [hlengthLower, hlengthUpper, hsmall]

private theorem direct_coordinateMinimum_zero_eq_rowLower
    (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = 3) :
    layer.coordinateMinimum 0 = layer.rowLower .view012 := by
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with
    ⟨a, b, d, hcapacities⟩
  change capacities = [a, b, d] at hcapacities
  subst capacities
  simp [coordinateMinimum, rowLower, totalCapacity, capacity,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate]

/-- At a maximum coordinate-zero row, active normalization sends an actual
interface vertex to the canonical vertex with the same displayed column
index.  The target index is supplied explicitly so dependent row-length
equalities do not enter the statement. -/
theorem directNormalizePlanarWord_eq_canonicalRowVertex_maximum
    (half : BoundedCompositionLayer) (interface : Vertex)
    (index : Nat)
    (normalizedIndex : Fin
      (half.normalizePlanar.rowLength .view012
        (half.normalizePlanar.capacity 0)))
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hinterface : half.IsVertex interface)
    (hmaximum :
      half.coordinate interface 0 = half.coordinateMaximum 0)
    (hcolumn :
      (half.rowPosition .view012 interface).column = index)
    (hindex : normalizedIndex.val = index) :
    half.normalizePlanarWord interface =
      half.normalizePlanar.canonicalRowVertex
        (half.normalizePlanar.capacity 0) normalizedIndex := by
  have hactive :=
    normalizePlanar_isActivelyTrimmed half hpositive hproper hdimension
  have hnormalized :
      half.normalizePlanar.IsVertex
        (half.normalizePlanarWord interface) :=
    isVertex_normalizePlanarWord half interface hdimension hinterface
  have hcanonical :
      half.normalizePlanar.IsVertex
        (half.normalizePlanar.canonicalRowVertex
          (half.normalizePlanar.capacity 0) normalizedIndex) :=
    canonicalRowVertex_isVertex half.normalizePlanar
      (half.normalizePlanar.capacity 0) normalizedIndex hactive.1
      (by rw [hactive.2.1]; omega) (by rw [hactive.2.2.1])
  apply rowPosition_injective_on_vertices half.normalizePlanar .view012
    _ _ hactive.1 hnormalized hcanonical
  rw [direct_rowPosition_normalizePlanarWord_view012 half interface
    hpositive hproper hdimension hinterface]
  apply congrArg₂ RowPosition.mk
  · change half.coordinate interface 0 - half.rowLower .view012 =
      half.normalizePlanar.coordinate
          (half.normalizePlanar.canonicalRowVertex
            (half.normalizePlanar.capacity 0) normalizedIndex) 0 -
        half.normalizePlanar.rowLower .view012
    have hminimumRow :
        half.coordinateMinimum 0 = half.rowLower .view012 :=
      direct_coordinateMinimum_zero_eq_rowLower half hdimension
    rw [coordinate_canonicalRowVertex_zero, hactive.2.1, ← hminimumRow]
    have hcapacity :=
      capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum half 0
        hdimension (by omega) hproper
    omega
  · change (half.rowPosition .view012 interface).column =
      half.normalizePlanar.coordinate
          (half.normalizePlanar.canonicalRowVertex
            (half.normalizePlanar.capacity 0) normalizedIndex) 1 -
        half.normalizePlanar.columnLower .view012
          (half.normalizePlanar.coordinate
            (half.normalizePlanar.canonicalRowVertex
              (half.normalizePlanar.capacity 0) normalizedIndex) 0)
    rw [hcolumn, coordinate_canonicalRowVertex_zero,
      coordinate_canonicalRowVertex_one, hindex]
    omega

/-- Minimum-side companion of
`directNormalizePlanarWord_eq_canonicalRowVertex_maximum`. -/
theorem directNormalizePlanarWord_eq_canonicalRowVertex_minimum
    (half : BoundedCompositionLayer) (interface : Vertex)
    (index : Nat)
    (normalizedIndex : Fin
      (half.normalizePlanar.rowLength .view012 0))
    (hpositive : half.PositiveCapacities) (hproper : half.ProperRank)
    (hdimension : half.dimension = 3)
    (hinterface : half.IsVertex interface)
    (hminimum :
      half.coordinate interface 0 = half.coordinateMinimum 0)
    (hcolumn :
      (half.rowPosition .view012 interface).column = index)
    (hindex : normalizedIndex.val = index) :
    half.normalizePlanarWord interface =
      half.normalizePlanar.canonicalRowVertex 0 normalizedIndex := by
  have hactive :=
    normalizePlanar_isActivelyTrimmed half hpositive hproper hdimension
  have hnormalized :
      half.normalizePlanar.IsVertex
        (half.normalizePlanarWord interface) :=
    isVertex_normalizePlanarWord half interface hdimension hinterface
  have hcanonical :
      half.normalizePlanar.IsVertex
        (half.normalizePlanar.canonicalRowVertex 0 normalizedIndex) :=
    canonicalRowVertex_isVertex half.normalizePlanar 0 normalizedIndex
      hactive.1 (by rw [hactive.2.1]) (by rw [hactive.2.2.1]; omega)
  apply rowPosition_injective_on_vertices half.normalizePlanar .view012
    _ _ hactive.1 hnormalized hcanonical
  rw [direct_rowPosition_normalizePlanarWord_view012 half interface
    hpositive hproper hdimension hinterface]
  apply congrArg₂ RowPosition.mk
  · change half.coordinate interface 0 - half.rowLower .view012 =
      half.normalizePlanar.coordinate
          (half.normalizePlanar.canonicalRowVertex 0 normalizedIndex) 0 -
        half.normalizePlanar.rowLower .view012
    have hminimumRow :
        half.coordinateMinimum 0 = half.rowLower .view012 :=
      direct_coordinateMinimum_zero_eq_rowLower half hdimension
    rw [coordinate_canonicalRowVertex_zero, hactive.2.1, ← hminimumRow]
    omega
  · change (half.rowPosition .view012 interface).column =
      half.normalizePlanar.coordinate
          (half.normalizePlanar.canonicalRowVertex 0 normalizedIndex) 1 -
        half.normalizePlanar.columnLower .view012
          (half.normalizePlanar.coordinate
            (half.normalizePlanar.canonicalRowVertex 0 normalizedIndex) 0)
    rw [hcolumn, coordinate_canonicalRowVertex_zero,
      coordinate_canonicalRowVertex_one, hindex]
    omega

/-- The parent canonical lower interface is the maximum coordinate-zero row
of the lower half, with the same row length and local column index. -/
theorem directLowerCanonicalInterface_halfData
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (index : Fin (layer.rowLength .view012 cut.cut))
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hrowLower : layer.rowLower .view012 ≤ cut.cut)
    (hrowUpper : cut.cut + 1 ≤ layer.rowUpper .view012) :
    let interface := layer.canonicalRowVertex cut.cut index
    cut.lowerLayer.IsVertex interface ∧
      cut.lowerLayer.coordinate interface 0 =
        cut.lowerLayer.coordinateMaximum 0 ∧
      (cut.lowerLayer.rowPosition .view012 interface).column = index.val ∧
      cut.lowerLayer.rowLength .view012
          (cut.lowerLayer.coordinate interface 0) =
        layer.rowLength .view012 cut.cut := by
  let interface := layer.canonicalRowVertex cut.cut index
  have hparent : layer.IsVertex interface :=
    canonicalRowVertex_isVertex layer cut.cut index hdimension hrowLower
      (by omega)
  have hhalf : cut.lowerLayer.IsVertex interface :=
    cut.lowerLayer_isVertex_of_onLowerSide interface
      ⟨hparent, by rw [hcoordinate]; simp [interface]⟩
  have hhalfDimension : cut.lowerLayer.dimension = 3 :=
    cut.lowerLayer_dimension.trans hdimension
  have hinterfaceCoordinate :
      cut.lowerLayer.coordinate interface 0 = cut.cut := by
    change layer.coordinate interface 0 = cut.cut
    simp [interface]
  have hmaximum :
      cut.lowerLayer.coordinate interface 0 =
        cut.lowerLayer.coordinateMaximum 0 := by
    have hbound := coordinate_le_coordinateMaximum_of_isVertex
      cut.lowerLayer 0 interface hhalfDimension (by omega) hhalf
    have hmaximumLe :
        cut.lowerLayer.coordinateMaximum 0 ≤
          cut.lowerLayer.capacity 0 :=
      Nat.min_le_left _ _
    have hcapacity : cut.lowerLayer.capacity 0 = cut.cut := by
      rw [← hcoordinate]
      exact cut.lowerLayer_capacity_self
    omega
  have hcolumnLower :
      cut.lowerLayer.columnLower .view012 cut.cut =
        layer.columnLower .view012 cut.cut := by
    simp only [columnLower, OrderedPlanarView.residualCoordinate]
    rw [cut.lowerLayer_capacity_of_ne 2 (by omega)]
    rfl
  have hcolumnUpper :
      cut.lowerLayer.columnUpper .view012 cut.cut =
        layer.columnUpper .view012 cut.cut := by
    simp only [columnUpper, OrderedPlanarView.columnCoordinate]
    rw [cut.lowerLayer_capacity_of_ne 1 (by omega)]
    rfl
  have hcolumn :
      (cut.lowerLayer.rowPosition .view012 interface).column = index.val := by
    change cut.lowerLayer.coordinate interface 1 -
        cut.lowerLayer.columnLower .view012
          (cut.lowerLayer.coordinate interface 0) = index.val
    rw [hinterfaceCoordinate, hcolumnLower]
    change layer.coordinate interface 1 -
      layer.columnLower .view012 cut.cut = index.val
    simp [interface]
  have hhalfBoundsData :=
    isVertex_planar_bounds cut.lowerLayer .view012 interface
      hhalfDimension hhalf
  have hhalfBounds :
      cut.lowerLayer.rowLower .view012 ≤ cut.cut ∧
        cut.cut ≤ cut.lowerLayer.rowUpper .view012 := by
    simpa only [OrderedPlanarView.rowCoordinate, hinterfaceCoordinate] using
      And.intro hhalfBoundsData.1 hhalfBoundsData.2.1
  have hparentBounds :
      layer.rowLower .view012 ≤ cut.cut ∧
        cut.cut ≤ layer.rowUpper .view012 :=
    ⟨hrowLower, by omega⟩
  have hlength :
      cut.lowerLayer.rowLength .view012
          (cut.lowerLayer.coordinate interface 0) =
        layer.rowLength .view012 cut.cut := by
    rw [hinterfaceCoordinate, rowLength, if_pos hhalfBounds,
      hcolumnLower, hcolumnUpper, rowLength, if_pos hparentBounds]
  exact ⟨hhalf, hmaximum, hcolumn, hlength⟩

/-- The translated parent canonical upper interface is the minimum
coordinate-zero row of the upper half, again with the same row length and
local column index. -/
theorem directUpperCanonicalInterface_halfData
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (index : Fin (layer.rowLength .view012 (cut.cut + 1)))
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hrowLower : layer.rowLower .view012 ≤ cut.cut)
    (hrowUpper : cut.cut + 1 ≤ layer.rowUpper .view012) :
    let parentInterface :=
      layer.canonicalRowVertex (cut.cut + 1) index
    let interface := cut.translateUpper parentInterface
    cut.upperLayer.IsVertex interface ∧
      cut.upperLayer.coordinate interface 0 =
        cut.upperLayer.coordinateMinimum 0 ∧
      (cut.upperLayer.rowPosition .view012 interface).column = index.val ∧
      cut.upperLayer.rowLength .view012
          (cut.upperLayer.coordinate interface 0) =
        layer.rowLength .view012 (cut.cut + 1) := by
  let parentInterface :=
    layer.canonicalRowVertex (cut.cut + 1) index
  let interface := cut.translateUpper parentInterface
  have hparent : layer.IsVertex parentInterface :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) index hdimension
      (by omega) hrowUpper
  have hside : cut.OnUpperSide parentInterface :=
    ⟨hparent, by rw [hcoordinate]; simp [parentInterface]⟩
  have hhalf : cut.upperLayer.IsVertex interface := by
    exact cut.upperLayer_isVertex_translateUpper parentInterface hside
  have hhalfDimension : cut.upperLayer.dimension = 3 :=
    cut.upperLayer_dimension.trans hdimension
  have hparentLength : parentInterface.length = layer.dimension :=
    layer.isVertex_length parentInterface hparent
  have hinterfaceCoordinate :
      cut.upperLayer.coordinate interface 0 = 0 := by
    change layer.coordinate (cut.translateUpper parentInterface) 0 = 0
    have hself :=
      cut.translateUpper_coordinate_self parentInterface hparentLength
    rw [hcoordinate] at hself
    simpa [parentInterface] using hself
  have hminimum :
      cut.upperLayer.coordinate interface 0 =
        cut.upperLayer.coordinateMinimum 0 := by
    have hbound := coordinateMinimum_le_coordinate_of_isVertex
      cut.upperLayer 0 interface hhalfDimension (by omega) hhalf
    omega
  have hcolumnLower :
      cut.upperLayer.columnLower .view012 0 =
        layer.columnLower .view012 (cut.cut + 1) := by
    simp only [columnLower, OrderedPlanarView.residualCoordinate]
    rw [cut.upperLayer_capacity_of_ne 2 (by omega)]
    simp [LayerCut.upperLayer]
    omega
  have hcolumnUpper :
      cut.upperLayer.columnUpper .view012 0 =
        layer.columnUpper .view012 (cut.cut + 1) := by
    simp only [columnUpper, OrderedPlanarView.columnCoordinate]
    rw [cut.upperLayer_capacity_of_ne 1 (by omega)]
    simp [LayerCut.upperLayer]
    omega
  have hcolumn :
      (cut.upperLayer.rowPosition .view012 interface).column = index.val := by
    change layer.coordinate (cut.translateUpper parentInterface) 1 -
        cut.upperLayer.columnLower .view012
          (cut.upperLayer.coordinate interface 0) = index.val
    rw [cut.translateUpper_coordinate_of_ne parentInterface 1 (by omega),
      hinterfaceCoordinate, hcolumnLower]
    simp [parentInterface]
  have hhalfBoundsData :=
    isVertex_planar_bounds cut.upperLayer .view012 interface
      hhalfDimension hhalf
  have hhalfBounds :
      cut.upperLayer.rowLower .view012 ≤ 0 ∧
        0 ≤ cut.upperLayer.rowUpper .view012 := by
    simpa only [OrderedPlanarView.rowCoordinate, hinterfaceCoordinate] using
      And.intro hhalfBoundsData.1 hhalfBoundsData.2.1
  have hparentBounds :
      layer.rowLower .view012 ≤ cut.cut + 1 ∧
        cut.cut + 1 ≤ layer.rowUpper .view012 :=
    ⟨by omega, hrowUpper⟩
  have hlength :
      cut.upperLayer.rowLength .view012
          (cut.upperLayer.coordinate interface 0) =
        layer.rowLength .view012 (cut.cut + 1) := by
    rw [hinterfaceCoordinate, rowLength, if_pos hhalfBounds,
      hcolumnLower, hcolumnUpper, rowLength, if_pos hparentBounds]
  exact ⟨hhalf, hminimum, hcolumn, hlength⟩

/-- A lower rail word containing an `S` is exactly the maximum-side word
of one eligible normalized active presentation.  The single presentation
reflects the entire word, not merely the incidence used to select it. -/
private theorem directLowerSmallFactorRecord_length_reasons
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hsmall :
      .smallFactor ∈
        directLowerInterfaceReasonWord layer cut lowerTerminal) :
    ∃ presentation : SmallActivePresentation,
      presentation ∈ eligibleSmallActivePresentations ∧
      cut.lowerLayer.normalizePlanar = presentation.layer ∧
      let record := directExtremeWordRecord presentation false
        (cut.lowerLayer.normalizePlanarWord lowerTerminal)
      record.length = layer.rowLength .view012 cut.cut ∧
        record.reasons =
          directLowerInterfaceReasonWord layer cut lowerTerminal := by
  classical
  have hcut := hextremal.1
  have hrowBounds := directDisplayedRailRowBounds layer cut lowerTerminal
    upperTerminal hdimension hcoordinate hcut.1
  have hlowerHalf := lowerLayer_positive_proper_effective_of_t0_lt_cut
    layer cut hpositive hproper hdimension hcut.2.1
  have hlowerDimension : cut.lowerLayer.dimension = 3 :=
    cut.lowerLayer_dimension.trans hdimension
  have hlowerTerminalHalf : cut.lowerLayer.IsVertex lowerTerminal :=
    cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hcut.1.1
  simp only [directLowerInterfaceReasonWord, List.mem_map] at hsmall
  obtain ⟨anchorIndex, _, hanchorReason⟩ := hsmall
  let anchorInterface :=
    layer.canonicalRowVertex cut.cut anchorIndex
  have hanchorData :=
    directLowerCanonicalInterface_halfData layer cut anchorIndex hdimension
      hcoordinate hrowBounds.1 hrowBounds.2
  have hanchorSmall :
      cut.lowerLayer.SmallFactorStar lowerTerminal anchorInterface :=
    (appendixAReasonAt_eq_smallFactor_iff cut.lowerLayer lowerTerminal
      anchorInterface).1 hanchorReason |>.2.2
  obtain ⟨presentation, hpresentationMem, hpresentation, hword⟩ :=
    directSmallFactorStar_wholeWordPresentation cut.lowerLayer lowerTerminal
      anchorInterface hlowerHalf.1 hlowerHalf.2.1 hlowerDimension
      hlowerTerminalHalf hanchorData.1 hanchorSmall
  have hanchorCoordinate :=
    coordinate_normalizePlanarWord cut.lowerLayer anchorInterface 0
      hlowerDimension (by omega) hanchorData.1
  have hnormalizedCapacity :=
    capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum
      cut.lowerLayer 0 hlowerDimension (by omega) hlowerHalf.2.1
  have hanchorMaximum :
      cut.lowerLayer.coordinate anchorInterface 0 =
        cut.lowerLayer.coordinateMaximum 0 := by
    simpa only [anchorInterface] using hanchorData.2.1
  have hanchorAtMaximum :
      cut.lowerLayer.normalizePlanar.coordinate
          (cut.lowerLayer.normalizePlanarWord anchorInterface) 0 =
        cut.lowerLayer.normalizePlanar.capacity 0 := by
    rw [hanchorCoordinate, hnormalizedCapacity]
    omega
  have hnormalizedLengthHalf :
      cut.lowerLayer.normalizePlanar.rowLength .view012
          (cut.lowerLayer.normalizePlanar.capacity 0) =
        layer.rowLength .view012 cut.cut := by
    rw [← hanchorAtMaximum]
    exact
      (direct_rowLength_normalizePlanarWord_view012 cut.lowerLayer
        anchorInterface hlowerHalf.1 hlowerHalf.2.1 hlowerDimension
        hanchorData.1).trans hanchorData.2.2.2
  have hnormalizedLength :
      presentation.layer.rowLength .view012
          (presentation.layer.capacity 0) =
        layer.rowLength .view012 cut.cut := by
    rw [← hpresentation]
    exact hnormalizedLengthHalf
  have hreasons :
      (directExtremeWordRecord presentation false
        (cut.lowerLayer.normalizePlanarWord lowerTerminal)).reasons =
          directLowerInterfaceReasonWord layer cut lowerTerminal := by
    simp only [directExtremeWordRecord, Bool.false_eq_true, if_false]
    simp only [directLowerInterfaceReasonWord]
    apply List.ext_getElem
    · simp [hnormalizedLength]
    · intro current hleft hright
      simp only [List.getElem_map, List.getElem_finRange]
      let index : Fin (layer.rowLength .view012 cut.cut) :=
        ⟨current, by simpa using hright⟩
      let normalizedSourceIndex : Fin
          (presentation.layer.rowLength .view012
            (presentation.layer.capacity 0)) :=
        ⟨current, by simpa using hleft⟩
      let sourceInterface :=
        layer.canonicalRowVertex cut.cut index
      have hsourceData :=
        directLowerCanonicalInterface_halfData layer cut index hdimension
          hcoordinate hrowBounds.1 hrowBounds.2
      let normalizedIndex : Fin
          (cut.lowerLayer.normalizePlanar.rowLength .view012
            (cut.lowerLayer.normalizePlanar.capacity 0)) :=
        ⟨current, by
          rw [hpresentation]
          exact normalizedSourceIndex.isLt⟩
      have hnormalizedInterface :=
        directNormalizePlanarWord_eq_canonicalRowVertex_maximum
          cut.lowerLayer sourceInterface index.val normalizedIndex
          hlowerHalf.1 hlowerHalf.2.1 hlowerDimension hsourceData.1
          hsourceData.2.1 hsourceData.2.2.1 rfl
      have hnormalizedInterface' :
          cut.lowerLayer.normalizePlanarWord sourceInterface =
            presentation.layer.canonicalRowVertex
              (presentation.layer.capacity 0) normalizedSourceIndex := by
        calc
          cut.lowerLayer.normalizePlanarWord sourceInterface =
              cut.lowerLayer.normalizePlanar.canonicalRowVertex
                (cut.lowerLayer.normalizePlanar.capacity 0) normalizedIndex :=
            hnormalizedInterface
          _ = presentation.layer.canonicalRowVertex
                (presentation.layer.capacity 0) normalizedSourceIndex := by
            have hcapacityEq :
                cut.lowerLayer.normalizePlanar.capacity 0 =
                  presentation.layer.capacity 0 :=
              congrArg (fun half => half.capacity 0) hpresentation
            have hrankEq :
                cut.lowerLayer.normalizePlanar.rank =
                  presentation.layer.rank :=
              congrArg BoundedCompositionLayer.rank hpresentation
            have hcolumnLowerEq :
                cut.lowerLayer.normalizePlanar.columnLower .view012
                    (presentation.layer.capacity 0) =
                  presentation.layer.columnLower .view012
                    (presentation.layer.capacity 0) := by
              rw [hpresentation]
            have hindexEq :
                (normalizedIndex : Nat) =
                  (normalizedSourceIndex : Nat) := rfl
            simp only [canonicalRowVertex]
            congr 1
            congr 1
            all_goals
              simp only [hcapacityEq, hcolumnLowerEq, hrankEq, hindexEq]
      have hreflected :=
        hword lowerTerminal sourceInterface hlowerTerminalHalf hsourceData.1
      rw [hnormalizedInterface'] at hreflected
      exact hreflected.symm
  refine ⟨presentation, hpresentationMem, hpresentation, ?_, hreasons⟩
  simpa only [directExtremeWordRecord, Bool.false_eq_true, if_false] using
    hnormalizedLength

/-- Minimum-side companion of
`directLowerSmallFactorRecord_length_reasons` for the translated upper
half. -/
private theorem directUpperSmallFactorRecord_length_reasons
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hsmall :
      .smallFactor ∈
        directUpperInterfaceReasonWord layer cut upperTerminal) :
    ∃ presentation : SmallActivePresentation,
      presentation ∈ eligibleSmallActivePresentations ∧
      cut.upperLayer.normalizePlanar = presentation.layer ∧
      let record := directExtremeWordRecord presentation true
        (cut.upperLayer.normalizePlanarWord
          (cut.translateUpper upperTerminal))
      record.length = layer.rowLength .view012 (cut.cut + 1) ∧
        record.reasons =
          directUpperInterfaceReasonWord layer cut upperTerminal := by
  classical
  have hcut := hextremal.1
  have hrowBounds := directDisplayedRailRowBounds layer cut lowerTerminal
    upperTerminal hdimension hcoordinate hcut.1
  have hupperHalf := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer cut hpositive hproper hdimension hcut.2.2
  have hupperDimension : cut.upperLayer.dimension = 3 :=
    cut.upperLayer_dimension.trans hdimension
  have hupperTerminalHalf :
      cut.upperLayer.IsVertex (cut.translateUpper upperTerminal) :=
    cut.upperLayer_isVertex_translateUpper upperTerminal hcut.1.2
  simp only [directUpperInterfaceReasonWord, List.mem_map] at hsmall
  obtain ⟨anchorIndex, _, hanchorReason⟩ := hsmall
  let parentAnchor :=
    layer.canonicalRowVertex (cut.cut + 1) anchorIndex
  let anchorInterface := cut.translateUpper parentAnchor
  have hanchorData :=
    directUpperCanonicalInterface_halfData layer cut anchorIndex hdimension
      hcoordinate hrowBounds.1 hrowBounds.2
  have hanchorSmall :
      cut.upperLayer.SmallFactorStar anchorInterface
        (cut.translateUpper upperTerminal) :=
    (appendixAReasonAt_eq_smallFactor_iff cut.upperLayer anchorInterface
      (cut.translateUpper upperTerminal)).1 hanchorReason |>.2.2
  obtain ⟨presentation, hpresentationMem, hpresentation, hword⟩ :=
    directSmallFactorStar_wholeWordPresentation cut.upperLayer
      anchorInterface (cut.translateUpper upperTerminal)
      hupperHalf.1 hupperHalf.2.1 hupperDimension hanchorData.1
      hupperTerminalHalf hanchorSmall
  have hanchorCoordinate :=
    coordinate_normalizePlanarWord cut.upperLayer anchorInterface 0
      hupperDimension (by omega) hanchorData.1
  have hanchorMinimum :
      cut.upperLayer.coordinate anchorInterface 0 =
        cut.upperLayer.coordinateMinimum 0 := by
    simpa only [anchorInterface, parentAnchor] using hanchorData.2.1
  have hanchorAtMinimum :
      cut.upperLayer.normalizePlanar.coordinate
          (cut.upperLayer.normalizePlanarWord anchorInterface) 0 = 0 := by
    rw [hanchorCoordinate, hanchorMinimum]
    omega
  have hnormalizedLengthHalf :
      cut.upperLayer.normalizePlanar.rowLength .view012 0 =
        layer.rowLength .view012 (cut.cut + 1) := by
    rw [← hanchorAtMinimum]
    exact
      (direct_rowLength_normalizePlanarWord_view012 cut.upperLayer
        anchorInterface hupperHalf.1 hupperHalf.2.1 hupperDimension
        hanchorData.1).trans hanchorData.2.2.2
  have hnormalizedLength :
      presentation.layer.rowLength .view012 0 =
        layer.rowLength .view012 (cut.cut + 1) := by
    rw [← hpresentation]
    exact hnormalizedLengthHalf
  have hreasons :
      (directExtremeWordRecord presentation true
        (cut.upperLayer.normalizePlanarWord
          (cut.translateUpper upperTerminal))).reasons =
          directUpperInterfaceReasonWord layer cut upperTerminal := by
    simp only [directExtremeWordRecord, if_true]
    simp only [directUpperInterfaceReasonWord]
    apply List.ext_getElem
    · simp [hnormalizedLength]
    · intro current hleft hright
      simp only [List.getElem_map, List.getElem_finRange]
      let index : Fin
          (layer.rowLength .view012 (cut.cut + 1)) :=
        ⟨current, by simpa using hright⟩
      let normalizedSourceIndex : Fin
          (presentation.layer.rowLength .view012 0) :=
        ⟨current, by simpa using hleft⟩
      let parentInterface :=
        layer.canonicalRowVertex (cut.cut + 1) index
      let sourceInterface := cut.translateUpper parentInterface
      have hsourceData :=
        directUpperCanonicalInterface_halfData layer cut index hdimension
          hcoordinate hrowBounds.1 hrowBounds.2
      let normalizedIndex : Fin
          (cut.upperLayer.normalizePlanar.rowLength .view012 0) :=
        ⟨current, by
          rw [hpresentation]
          exact normalizedSourceIndex.isLt⟩
      have hnormalizedInterface :=
        directNormalizePlanarWord_eq_canonicalRowVertex_minimum
          cut.upperLayer sourceInterface index.val normalizedIndex
          hupperHalf.1 hupperHalf.2.1 hupperDimension hsourceData.1
          hsourceData.2.1 hsourceData.2.2.1 rfl
      have hnormalizedInterface' :
          cut.upperLayer.normalizePlanarWord sourceInterface =
            presentation.layer.canonicalRowVertex
              0 normalizedSourceIndex := by
        calc
          cut.upperLayer.normalizePlanarWord sourceInterface =
              cut.upperLayer.normalizePlanar.canonicalRowVertex
                0 normalizedIndex :=
            hnormalizedInterface
          _ = presentation.layer.canonicalRowVertex
                0 normalizedSourceIndex := by
            have hcolumnLowerEq :
                cut.upperLayer.normalizePlanar.columnLower .view012 0 =
                  presentation.layer.columnLower .view012 0 := by
              rw [hpresentation]
            have hrankEq :
                cut.upperLayer.normalizePlanar.rank =
                  presentation.layer.rank :=
              congrArg BoundedCompositionLayer.rank hpresentation
            have hindexEq :
                (normalizedIndex : Nat) =
                  (normalizedSourceIndex : Nat) := rfl
            simp only [canonicalRowVertex]
            congr 1
            congr 1
            all_goals
              simp only [hcolumnLowerEq, hrankEq, hindexEq]
      have hreflected :=
        hword sourceInterface (cut.translateUpper upperTerminal)
          hsourceData.1 hupperTerminalHalf
      rw [hnormalizedInterface'] at hreflected
      exact hreflected.symm
  refine ⟨presentation, hpresentationMem, hpresentation, ?_, hreasons⟩
  simpa only [directExtremeWordRecord, if_true] using hnormalizedLength

/-- Complete maximum-side record match used by the bounded word-candidate
constructor. -/
theorem directLowerSmallFactorRecord_complete
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal)
    (hsmall :
      .smallFactor ∈
        directLowerInterfaceReasonWord layer cut lowerTerminal) :
    ∃ record : DirectExtremeWordRecord,
      record ∈ directExtremeWordRecords ∧
      record.minimumSide = false ∧
      record.length = layer.rowLength .view012 cut.cut ∧
      record.depth = cut.cut - layer.coordinate lowerTerminal 0 ∧
      record.column =
        (layer.coordinate lowerTerminal 1 : Int) -
          (layer.columnLower .view012 cut.cut : Int) ∧
      record.capacity0 ≤ min cut.cut 3 ∧
      record.reasons =
        directLowerInterfaceReasonWord layer cut lowerTerminal := by
  classical
  have hcut := hextremal.1
  have hrowBounds := directDisplayedRailRowBounds layer cut lowerTerminal
    upperTerminal hdimension hcoordinate hcut.1
  have hlengths := directFailedProperRail_lengths_two_to_four layer cut
    lowerTerminal upperTerminal hpositive hproper hdimension hcoordinate
    hcut hfailed
  have hlowerHalf := lowerLayer_positive_proper_effective_of_t0_lt_cut
    layer cut hpositive hproper hdimension hcut.2.1
  have hlowerDimension : cut.lowerLayer.dimension = 3 :=
    cut.lowerLayer_dimension.trans hdimension
  have hlowerTerminalHalf : cut.lowerLayer.IsVertex lowerTerminal :=
    cut.lowerLayer_isVertex_of_onLowerSide lowerTerminal hcut.1.1
  obtain ⟨presentation, hpresentationMem, hpresentation, hlength,
      hreasons⟩ :=
    directLowerSmallFactorRecord_length_reasons layer cut lowerTerminal
      upperTerminal hpositive hproper hdimension hcoordinate hextremal hsmall
  let terminal := cut.lowerLayer.normalizePlanarWord lowerTerminal
  let record := directExtremeWordRecord presentation false terminal
  have hterminal : presentation.layer.IsVertex terminal := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord cut.lowerLayer lowerTerminal
      hlowerDimension hlowerTerminalHalf
  have hrecord : record ∈ directExtremeWordRecords := by
    apply directExtremeWordRecord_mem_records presentation hpresentationMem
      false terminal hterminal
    · simpa only [record, terminal, hlength] using hlengths.1
    · simpa only [record, terminal, hlength] using hlengths.2.1
    · simpa only [record, terminal, hreasons] using hsmall
  let firstIndex : Fin (layer.rowLength .view012 cut.cut) :=
    ⟨0, by omega⟩
  let firstInterface :=
    layer.canonicalRowVertex cut.cut firstIndex
  have hfirstData :=
    directLowerCanonicalInterface_halfData layer cut firstIndex hdimension
      hcoordinate hrowBounds.1 hrowBounds.2
  have hmaximum :
      cut.lowerLayer.coordinateMaximum 0 = cut.cut := by
    have hfirstCoordinate :
        cut.lowerLayer.coordinate firstInterface 0 = cut.cut := by
      change layer.coordinate firstInterface 0 = cut.cut
      simp [firstInterface]
    have hfirstMaximum :
        cut.lowerLayer.coordinate firstInterface 0 =
          cut.lowerLayer.coordinateMaximum 0 := by
      simpa only [firstInterface] using hfirstData.2.1
    exact hfirstMaximum.symm.trans hfirstCoordinate
  have hterminalZero :=
    coordinate_normalizePlanarWord cut.lowerLayer lowerTerminal 0
      hlowerDimension (by omega) hlowerTerminalHalf
  have hnormalizedCapacity :=
    capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum
      cut.lowerLayer 0 hlowerDimension (by omega) hlowerHalf.2.1
  have hdepth :
      record.depth = cut.cut - layer.coordinate lowerTerminal 0 := by
    change presentation.layer.capacity 0 -
        presentation.layer.coordinate terminal 0 =
      cut.cut - layer.coordinate lowerTerminal 0
    rw [← hpresentation]
    simp only [terminal]
    rw [hnormalizedCapacity, hterminalZero, hmaximum]
    have hminimum :=
      coordinateMinimum_le_coordinate_of_isVertex cut.lowerLayer 0
        lowerTerminal hlowerDimension (by omega) hlowerTerminalHalf
    have hmaximumTerminal :=
      coordinate_le_coordinateMaximum_of_isVertex cut.lowerLayer 0
        lowerTerminal hlowerDimension (by omega) hlowerTerminalHalf
    have hterminalParentZero :
        cut.lowerLayer.coordinate lowerTerminal 0 =
          layer.coordinate lowerTerminal 0 := rfl
    rw [hterminalParentZero] at hminimum hmaximumTerminal ⊢
    omega
  have hnormalizedLengthHalf :
      cut.lowerLayer.normalizePlanar.rowLength .view012
          (cut.lowerLayer.normalizePlanar.capacity 0) =
        layer.rowLength .view012 cut.cut := by
    rw [hpresentation]
    exact hlength
  let normalizedIndex : Fin
      (cut.lowerLayer.normalizePlanar.rowLength .view012
        (cut.lowerLayer.normalizePlanar.capacity 0)) :=
    ⟨0, by rw [hnormalizedLengthHalf]; omega⟩
  have hnormalizedInterface :=
    directNormalizePlanarWord_eq_canonicalRowVertex_maximum
      cut.lowerLayer firstInterface firstIndex.val normalizedIndex
      hlowerHalf.1 hlowerHalf.2.1 hlowerDimension hfirstData.1
      hfirstData.2.1 hfirstData.2.2.1 rfl
  have hfirstOne :=
    coordinate_normalizePlanarWord cut.lowerLayer firstInterface 1
      hlowerDimension (by omega) hfirstData.1
  have hnormalizedColumnLower :
      cut.lowerLayer.normalizePlanar.columnLower .view012
          (cut.lowerLayer.normalizePlanar.capacity 0) =
        layer.columnLower .view012 cut.cut -
          cut.lowerLayer.coordinateMinimum 1 := by
    have hone := congrArg
      (fun word => cut.lowerLayer.normalizePlanar.coordinate word 1)
      hnormalizedInterface
    rw [coordinate_canonicalRowVertex_one] at hone
    rw [hfirstOne] at hone
    have hfirstParentOne :
        cut.lowerLayer.coordinate firstInterface 1 =
          layer.columnLower .view012 cut.cut := by
      change layer.coordinate firstInterface 1 =
        layer.columnLower .view012 cut.cut
      simp [firstInterface, firstIndex]
    have hnormalizedIndexZero : normalizedIndex.val = 0 := rfl
    rw [hfirstParentOne, hnormalizedIndexZero, Nat.add_zero] at hone
    exact hone.symm
  have hterminalOne :=
    coordinate_normalizePlanarWord cut.lowerLayer lowerTerminal 1
      hlowerDimension (by omega) hlowerTerminalHalf
  have hminimumTerminal :=
    coordinateMinimum_le_coordinate_of_isVertex cut.lowerLayer 1
      lowerTerminal hlowerDimension (by omega) hlowerTerminalHalf
  have hminimumInterface :=
    coordinateMinimum_le_coordinate_of_isVertex cut.lowerLayer 1
      firstInterface hlowerDimension (by omega) hfirstData.1
  have hfirstParentOne :
      cut.lowerLayer.coordinate firstInterface 1 =
        layer.columnLower .view012 cut.cut := by
    change layer.coordinate firstInterface 1 =
      layer.columnLower .view012 cut.cut
    simp [firstInterface, firstIndex]
  have hminimumColumn :
      cut.lowerLayer.coordinateMinimum 1 ≤
        layer.columnLower .view012 cut.cut := by
    rw [← hfirstParentOne]
    exact hminimumInterface
  have hcolumn :
      record.column =
        (layer.coordinate lowerTerminal 1 : Int) -
          (layer.columnLower .view012 cut.cut : Int) := by
    change
      (presentation.layer.coordinate terminal 1 : Int) -
          (presentation.layer.columnLower .view012
            (presentation.layer.capacity 0) : Int) =
        (layer.coordinate lowerTerminal 1 : Int) -
          (layer.columnLower .view012 cut.cut : Int)
    rw [← hpresentation]
    simp only [terminal]
    rw [hterminalOne, hnormalizedColumnLower]
    have hterminalParentOne :
        cut.lowerLayer.coordinate lowerTerminal 1 =
          layer.coordinate lowerTerminal 1 := rfl
    rw [hterminalParentOne]
    omega
  have hcapacitySplit :
      record.capacity0 ≤ cut.cut := by
    change presentation.layer.capacity 0 ≤ cut.cut
    rw [← hpresentation, hnormalizedCapacity, hmaximum]
    omega
  have hcapacityThree :
      record.capacity0 ≤ 3 :=
    directExtremeWordRecord_capacity0_le_three record hrecord
  refine ⟨record, hrecord, rfl, hlength, hdepth, hcolumn, ?_, hreasons⟩
  exact Nat.le_min.mpr ⟨hcapacitySplit, hcapacityThree⟩

/-- Complete minimum-side record match used by the bounded word-candidate
constructor. -/
theorem directUpperSmallFactorRecord_complete
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal)
    (hsmall :
      .smallFactor ∈
        directUpperInterfaceReasonWord layer cut upperTerminal) :
    ∃ record : DirectExtremeWordRecord,
      record ∈ directExtremeWordRecords ∧
      record.minimumSide = true ∧
      record.length = layer.rowLength .view012 (cut.cut + 1) ∧
      record.depth =
        cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0 ∧
      record.column =
        (layer.coordinate upperTerminal 1 : Int) -
          (layer.columnLower .view012 (cut.cut + 1) : Int) ∧
      record.capacity0 ≤
        min (layer.capacity 0 - cut.cut - 1) 3 ∧
      record.reasons =
        directUpperInterfaceReasonWord layer cut upperTerminal := by
  classical
  have hcut := hextremal.1
  have hrowBounds := directDisplayedRailRowBounds layer cut lowerTerminal
    upperTerminal hdimension hcoordinate hcut.1
  have hlengths := directFailedProperRail_lengths_two_to_four layer cut
    lowerTerminal upperTerminal hpositive hproper hdimension hcoordinate
    hcut hfailed
  have hupperHalf := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer cut hpositive hproper hdimension hcut.2.2
  have hupperDimension : cut.upperLayer.dimension = 3 :=
    cut.upperLayer_dimension.trans hdimension
  have hupperTerminalHalf :
      cut.upperLayer.IsVertex (cut.translateUpper upperTerminal) :=
    cut.upperLayer_isVertex_translateUpper upperTerminal hcut.1.2
  obtain ⟨presentation, hpresentationMem, hpresentation, hlength,
      hreasons⟩ :=
    directUpperSmallFactorRecord_length_reasons layer cut lowerTerminal
      upperTerminal hpositive hproper hdimension hcoordinate hextremal hsmall
  let terminal :=
    cut.upperLayer.normalizePlanarWord (cut.translateUpper upperTerminal)
  let record := directExtremeWordRecord presentation true terminal
  have hterminal : presentation.layer.IsVertex terminal := by
    rw [← hpresentation]
    exact isVertex_normalizePlanarWord cut.upperLayer
      (cut.translateUpper upperTerminal) hupperDimension hupperTerminalHalf
  have hrecord : record ∈ directExtremeWordRecords := by
    apply directExtremeWordRecord_mem_records presentation hpresentationMem
      true terminal hterminal
    · simpa only [record, terminal, hlength] using hlengths.2.2.1
    · simpa only [record, terminal, hlength] using hlengths.2.2.2
    · simpa only [record, terminal, hreasons] using hsmall
  let firstIndex : Fin
      (layer.rowLength .view012 (cut.cut + 1)) :=
    ⟨0, by omega⟩
  let parentInterface :=
    layer.canonicalRowVertex (cut.cut + 1) firstIndex
  let firstInterface := cut.translateUpper parentInterface
  have hfirstData :=
    directUpperCanonicalInterface_halfData layer cut firstIndex hdimension
      hcoordinate hrowBounds.1 hrowBounds.2
  have hminimumZero :
      cut.upperLayer.coordinateMinimum 0 = 0 := by
    have hfirstCoordinate :
        cut.upperLayer.coordinate firstInterface 0 = 0 := by
      have hparentVertex : layer.IsVertex parentInterface :=
        canonicalRowVertex_isVertex layer (cut.cut + 1) firstIndex
          hdimension (by omega) hrowBounds.2
      have hparentLength := layer.isVertex_length parentInterface
        hparentVertex
      change layer.coordinate (cut.translateUpper parentInterface) 0 = 0
      have hself := cut.translateUpper_coordinate_self parentInterface
        hparentLength
      rw [hcoordinate] at hself
      have hparentCoordinate :
          layer.coordinate parentInterface 0 = cut.cut + 1 := by
        simp [parentInterface]
      omega
    have hfirstMinimum :
        cut.upperLayer.coordinate firstInterface 0 =
          cut.upperLayer.coordinateMinimum 0 := by
      simpa only [firstInterface, parentInterface] using hfirstData.2.1
    omega
  have hterminalZero :=
    coordinate_normalizePlanarWord cut.upperLayer
      (cut.translateUpper upperTerminal) 0 hupperDimension (by omega)
      hupperTerminalHalf
  have hdepth :
      record.depth =
        cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0 := by
    change presentation.layer.coordinate terminal 0 =
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0
    rw [← hpresentation]
    simp only [terminal]
    rw [hterminalZero, hminimumZero]
    omega
  have hnormalizedLengthHalf :
      cut.upperLayer.normalizePlanar.rowLength .view012 0 =
        layer.rowLength .view012 (cut.cut + 1) := by
    rw [hpresentation]
    exact hlength
  let normalizedIndex : Fin
      (cut.upperLayer.normalizePlanar.rowLength .view012 0) :=
    ⟨0, by rw [hnormalizedLengthHalf]; omega⟩
  have hnormalizedInterface :=
    directNormalizePlanarWord_eq_canonicalRowVertex_minimum
      cut.upperLayer firstInterface firstIndex.val normalizedIndex
      hupperHalf.1 hupperHalf.2.1 hupperDimension hfirstData.1
      hfirstData.2.1 hfirstData.2.2.1 rfl
  have hfirstOne :=
    coordinate_normalizePlanarWord cut.upperLayer firstInterface 1
      hupperDimension (by omega) hfirstData.1
  have hfirstParentOne :
      cut.upperLayer.coordinate firstInterface 1 =
        layer.columnLower .view012 (cut.cut + 1) := by
    change layer.coordinate (cut.translateUpper parentInterface) 1 =
      layer.columnLower .view012 (cut.cut + 1)
    rw [cut.translateUpper_coordinate_of_ne parentInterface 1 (by omega)]
    simp [parentInterface, firstIndex]
  have hnormalizedColumnLower :
      cut.upperLayer.normalizePlanar.columnLower .view012 0 =
        layer.columnLower .view012 (cut.cut + 1) -
          cut.upperLayer.coordinateMinimum 1 := by
    have hone := congrArg
      (fun word => cut.upperLayer.normalizePlanar.coordinate word 1)
      hnormalizedInterface
    rw [coordinate_canonicalRowVertex_one] at hone
    rw [hfirstOne] at hone
    have hnormalizedIndexZero : normalizedIndex.val = 0 := rfl
    rw [hfirstParentOne, hnormalizedIndexZero, Nat.add_zero] at hone
    exact hone.symm
  have hterminalOne :=
    coordinate_normalizePlanarWord cut.upperLayer
      (cut.translateUpper upperTerminal) 1 hupperDimension (by omega)
      hupperTerminalHalf
  have hminimumTerminal :=
    coordinateMinimum_le_coordinate_of_isVertex cut.upperLayer 1
      (cut.translateUpper upperTerminal) hupperDimension (by omega)
      hupperTerminalHalf
  have hminimumInterface :=
    coordinateMinimum_le_coordinate_of_isVertex cut.upperLayer 1
      firstInterface hupperDimension (by omega) hfirstData.1
  have hminimumColumn :
      cut.upperLayer.coordinateMinimum 1 ≤
        layer.columnLower .view012 (cut.cut + 1) := by
    rw [← hfirstParentOne]
    exact hminimumInterface
  have hupperTerminalOne :
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 1 =
        layer.coordinate upperTerminal 1 := by
    change layer.coordinate (cut.translateUpper upperTerminal) 1 =
      layer.coordinate upperTerminal 1
    rw [cut.translateUpper_coordinate_of_ne upperTerminal 1 (by omega)]
  have hcolumn :
      record.column =
        (layer.coordinate upperTerminal 1 : Int) -
          (layer.columnLower .view012 (cut.cut + 1) : Int) := by
    change
      (presentation.layer.coordinate terminal 1 : Int) -
          (presentation.layer.columnLower .view012 0 : Int) =
        (layer.coordinate upperTerminal 1 : Int) -
          (layer.columnLower .view012 (cut.cut + 1) : Int)
    rw [← hpresentation]
    simp only [terminal]
    rw [hterminalOne, hnormalizedColumnLower, hupperTerminalOne]
    omega
  have hnormalizedCapacity :=
    capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum
      cut.upperLayer 0 hupperDimension (by omega) hupperHalf.2.1
  have hcapacitySplit :
      record.capacity0 ≤ layer.capacity 0 - cut.cut - 1 := by
    change presentation.layer.capacity 0 ≤
      layer.capacity 0 - cut.cut - 1
    rw [← hpresentation, hnormalizedCapacity]
    have hmaximumLe :
        cut.upperLayer.coordinateMaximum 0 ≤
          cut.upperLayer.capacity 0 :=
      Nat.min_le_left _ _
    have hupperCapacity := cut.upperLayer_capacity_self
    rw [hcoordinate] at hupperCapacity
    omega
  have hcapacityThree :
      record.capacity0 ≤ 3 :=
    directExtremeWordRecord_capacity0_le_three record hrecord
  refine ⟨record, hrecord, rfl, hlength, hdepth, hcolumn, ?_, hreasons⟩
  exact Nat.le_min.mpr ⟨hcapacitySplit, hcapacityThree⟩

/-- Equality letters in the lower reflected word are exactly the bounded
source position equalities. -/
private theorem directLowerInterfaceEquality_iff
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (index : Fin (layer.rowLength .view012 cut.cut))
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hseparates : cut.Separates lowerTerminal upperTerminal)
    (hrowLower : layer.rowLower .view012 ≤ cut.cut)
    (hrowUpper : cut.cut ≤ layer.rowUpper .view012) :
    appendixAReasonAt cut.lowerLayer lowerTerminal
        (layer.canonicalRowVertex cut.cut index) = .equality ↔
      cut.cut - layer.coordinate lowerTerminal 0 = 0 ∧
        layer.coordinate lowerTerminal 1 -
          layer.columnLower .view012 cut.cut = index.val := by
  rw [appendixAReasonAt_eq_equality_iff]
  let interface := layer.canonicalRowVertex cut.cut index
  have hinterfaceVertex : layer.IsVertex interface :=
    canonicalRowVertex_isVertex layer cut.cut index hdimension
      hrowLower hrowUpper
  constructor
  · intro heq
    rw [heq]
    simp [interface]
  · rintro ⟨halpha, hcolumn⟩
    have hzero : layer.coordinate lowerTerminal 0 = cut.cut := by
      have hside : layer.coordinate lowerTerminal 0 ≤ cut.cut := by
        simpa only [hcoordinate] using hseparates.1.2
      omega
    apply rowPosition_injective_on_vertices layer .view012 lowerTerminal
      interface hdimension hseparates.1.1 hinterfaceVertex
    simp [rowPosition, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, interface, hzero]
    omega

/-- Equality letters in the translated upper reflected word are exactly the
bounded source position equalities. -/
private theorem directUpperInterfaceEquality_iff
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (index : Fin (layer.rowLength .view012 (cut.cut + 1)))
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hseparates : cut.Separates lowerTerminal upperTerminal)
    (hrowLower : layer.rowLower .view012 ≤ cut.cut + 1)
    (hrowUpper : cut.cut + 1 ≤ layer.rowUpper .view012) :
    let parentInterface :=
      layer.canonicalRowVertex (cut.cut + 1) index
    appendixAReasonAt cut.upperLayer (cut.translateUpper parentInterface)
        (cut.translateUpper upperTerminal) = .equality ↔
      layer.coordinate upperTerminal 0 - (cut.cut + 1) = 0 ∧
        (layer.coordinate upperTerminal 1 : Int) -
          (layer.columnLower .view012 (cut.cut + 1) : Int) = index.val := by
  let parentInterface :=
    layer.canonicalRowVertex (cut.cut + 1) index
  dsimp only
  rw [appendixAReasonAt_eq_equality_iff]
  have hinterfaceVertex : layer.IsVertex parentInterface :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) index hdimension
      hrowLower hrowUpper
  have hinterfaceLength :=
    layer.isVertex_length parentInterface hinterfaceVertex
  have hterminalLength :=
    layer.isVertex_length upperTerminal hseparates.2.1
  constructor
  · intro heq
    have hzero := congrArg
      (fun word => layer.coordinate word 0) heq
    have hone := congrArg
      (fun word => layer.coordinate word 1) heq
    rw [← hcoordinate] at hzero
    rw [cut.translateUpper_coordinate_self parentInterface hinterfaceLength,
      cut.translateUpper_coordinate_self upperTerminal hterminalLength,
      hcoordinate] at hzero
    simp only [parentInterface, coordinate_canonicalRowVertex_zero] at hzero
    rw [cut.translateUpper_coordinate_of_ne parentInterface 1 (by omega),
      cut.translateUpper_coordinate_of_ne upperTerminal 1 (by omega)] at hone
    simp only [parentInterface, coordinate_canonicalRowVertex_one] at hone
    constructor
    · omega
    · omega
  · rintro ⟨hbeta, hcolumn⟩
    have hzero : layer.coordinate upperTerminal 0 = cut.cut + 1 := by
      have hside : cut.cut < layer.coordinate upperTerminal 0 := by
        simpa only [hcoordinate] using hseparates.2.2
      omega
    have hparentEq : parentInterface = upperTerminal := by
      apply rowPosition_injective_on_vertices layer .view012 parentInterface
        upperTerminal hdimension hinterfaceVertex hseparates.2.1
      simp [rowPosition, OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate, parentInterface, hzero]
      omega
    exact congrArg cut.translateUpper hparentEq

theorem directBoundedGeometryValid_of_facts
    (state : DirectBoundedSourceState)
    (hlowerLength : 2 ≤ state.lowerLength ∧ state.lowerLength ≤ 4)
    (hupperLength : 2 ≤ state.upperLength ∧ state.upperLength ≤ 4)
    (hlength :
      state.upperLength + state.regime.rho.val =
        state.lowerLength + state.regime.ell.val)
    (hc : 1 ≤ state.c ∧ state.c ≤ 3)
    (hdelta : 1 ≤ state.delta ∧ state.delta ≤ 3)
    (halpha : state.alpha ≤ 1)
    (hlowerColumn : state.lowerColumn ≤ state.lowerLength)
    (hbeta : state.beta ≤ 9)
    (hupperColumnLower :
      -(state.beta : Int) ≤ state.upperColumn)
    (hupperColumnUpper :
      state.upperColumn ≤ (state.upperLength : Int) - 1)
    (halphaCapacity : state.alpha ≤ state.c)
    (hlowerY :
      state.lowerBase + state.lowerColumn ≤ state.m₁)
    (hlowerZ :
      let lowerY := state.lowerBase + state.lowerColumn
      let lowerZ : Int :=
        (state.residualRank + state.alpha : Int) - (lowerY : Int)
      0 ≤ lowerZ ∧ lowerZ ≤ (state.m₂ : Int))
    (hbetaCapacity : state.beta ≤ state.delta)
    (hupperY :
      let upperY : Int :=
        (state.upperBase : Int) + state.upperColumn
      0 ≤ upperY ∧ upperY ≤ (state.m₁ : Int))
    (hupperZ :
      let upperY : Int :=
        (state.upperBase : Int) + state.upperColumn
      let upperZ : Int :=
        (state.residualRank : Int) - 1 - state.beta - upperY
      0 ≤ upperZ ∧ upperZ ≤ (state.m₂ : Int))
    (hslack :
      state.regime.ell.val = state.regime.rho.val →
        state.firstSlack ≠ .zero) :
    directBoundedGeometryValid state = true := by
  simp only [directBoundedGeometryValid, Bool.and_eq_true,
    decide_eq_true_eq]
  split
  · simp_all
  · simp_all

theorem directBoundedLowerExtremal_of_facts
    (state : DirectBoundedSourceState)
    (h : state.alpha = 0 ∨ state.c = 1 ∨
      state.m₁ + state.m₂ - state.residualRank = 1) :
    directBoundedLowerExtremal state = true := by
  simpa only [directBoundedLowerExtremal, decide_eq_true_eq] using h

theorem directBoundedCovered_of_facts
    (state : DirectBoundedSourceState)
    (hlowerLength :
      state.lowerWord.reasons.length = state.lowerLength)
    (hupperLength :
      state.upperWord.reasons.length = state.upperLength)
    (hcover :
      ∀ lower : Fin state.lowerLength,
        ∀ upper : Fin state.upperLength,
          RailAdj state.regime.ell lower upper →
            state.lowerWord.reasons[lower.val] ≠ .clear ∨
              state.upperWord.reasons[upper.val] ≠ .clear) :
    directBoundedCovered state = true := by
  simp only [directBoundedCovered, List.all_eq_true]
  intro lower hlower
  simp only [List.mem_range] at hlower
  intro upper hupper
  simp only [List.mem_range] at hupper
  let lowerIndex : Fin state.lowerLength := ⟨lower, hlower⟩
  let upperIndex : Fin state.upperLength := ⟨upper, hupper⟩
  by_cases hadjacent : RailAdj state.regime.ell lowerIndex upperIndex
  · have hreason := hcover lowerIndex upperIndex hadjacent
    have hadjacent' :
        upper = lower + state.regime.ell.val ∨
          upper + 1 = lower + state.regime.ell.val := by
      simpa only [RailAdj, lowerIndex, upperIndex] using hadjacent
    simp only [hadjacent', decide_true, Bool.not_true, Bool.false_or]
    have hlowerBound : lower < state.lowerWord.reasons.length := by
      omega
    have hupperBound : upper < state.upperWord.reasons.length := by
      omega
    rw [List.getElem?_eq_getElem hlowerBound,
      List.getElem?_eq_getElem hupperBound]
    simp only [Option.getD_some, Bool.or_eq_true, decide_eq_true_eq]
    simpa only [Option.getD_some, lowerIndex, upperIndex] using hreason
  · have hnotAdjacent :
        ¬ (upper = lower + state.regime.ell.val ∨
          upper + 1 = lower + state.regime.ell.val) := by
      simpa only [RailAdj, lowerIndex, upperIndex] using hadjacent
    simp [hnotAdjacent]

theorem directBoundedUpperSideHit_of_facts
    (state : DirectBoundedSourceState)
    (index : Fin state.upperWord.reasons.length)
    (hreason : state.upperWord.reasons[index] ≠ .clear) :
    directBoundedUpperSideHit state = true := by
  simp only [directBoundedUpperSideHit, List.any_eq_true]
  refine ⟨state.upperWord.reasons[index], List.getElem_mem _,
    by simpa only [decide_eq_true_eq]⟩

private theorem directBoundedPlainLowerChoice
    (state : DirectBoundedSourceState) (index : Nat)
    (reason : AppendixAReason)
    (hequality :
      reason = .equality ↔
        state.alpha = 0 ∧ state.lowerColumn = index)
    (hsmall : reason ≠ .smallFactor)
    (hcorridor :
      reason = .corridor →
        directBoundedLowerCorridorAllowed state index = true) :
    reason ∈ directBoundedPlainReasonChoices state false index := by
  cases reason
  · have hne : ¬ (state.alpha = 0 ∧ state.lowerColumn = index) := by
      exact fun h => (by simpa using hequality.mpr h)
    simp only [directBoundedPlainReasonChoices, if_neg hne]
    by_cases hallowed :
        directBoundedLowerCorridorAllowed state index = true
    · rw [if_pos hallowed]
      simp
    · rw [if_neg hallowed]
      simp
  · have heq := hequality.mp rfl
    simp [directBoundedPlainReasonChoices, heq]
  · have heq : ¬ (state.alpha = 0 ∧ state.lowerColumn = index) := by
      exact fun h => (by simpa using hequality.mpr h)
    have hallowed := hcorridor rfl
    simp [directBoundedPlainReasonChoices, heq, hallowed]
  · exact False.elim (hsmall rfl)

private theorem directBoundedPlainUpperChoice
    (state : DirectBoundedSourceState) (index : Nat)
    (reason : AppendixAReason)
    (hequality :
      reason = .equality ↔
        state.beta = 0 ∧ state.upperColumn = (index : Int))
    (hsmall : reason ≠ .smallFactor)
    (hcorridor :
      reason = .corridor →
        directBoundedUpperCorridorAllowed state index = true) :
    reason ∈ directBoundedPlainReasonChoices state true index := by
  cases reason
  · have hne :
        ¬ (state.beta = 0 ∧ state.upperColumn = (index : Int)) := by
      exact fun h => (by simpa using hequality.mpr h)
    simp only [directBoundedPlainReasonChoices, if_true, if_neg hne]
    by_cases hallowed :
        directBoundedUpperCorridorAllowed state index = true
    · rw [if_pos hallowed]
      simp
    · rw [if_neg hallowed]
      simp
  · have heq := hequality.mp rfl
    simp [directBoundedPlainReasonChoices, heq]
  · have heq :
        ¬ (state.beta = 0 ∧ state.upperColumn = (index : Int)) := by
      exact fun h => (by simpa using hequality.mpr h)
    have hallowed := hcorridor rfl
    simp [directBoundedPlainReasonChoices, heq, hallowed]
  · exact False.elim (hsmall rfl)

/-- Assemble the complete lower reflected word.  If an `S` occurs, the
whole-word presentation theorem supplies the finite record; otherwise each
`E`/`C`/clear letter is admitted by its source equality or Corridor proof. -/
private theorem directLowerWordCandidate_of_sourceLetters
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (c delta b d residualRank : Nat)
    (upperWord : DirectBoundedReflectedWord)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal)
    (hrowLower : layer.rowLower .view012 ≤ cut.cut)
    (hrowUpper : cut.cut ≤ layer.rowUpper .view012)
    (hcValue : c = cut.cut)
    (hlowerColumnNonnegative :
      layer.columnLower .view012 cut.cut ≤
        layer.coordinate lowerTerminal 1)
    (hcorridor :
      ∀ lowerWord
        (index : Fin (layer.rowLength .view012 cut.cut)),
        appendixAReasonAt cut.lowerLayer lowerTerminal
            (layer.canonicalRowVertex cut.cut index) = .corridor →
          let state :=
            directSourceBoundedState layer cut lowerTerminal upperTerminal
              ell rho c delta b d residualRank lowerWord upperWord
          directBoundedLowerCorridorAllowed state index.val = true) :
    ∃ lowerWord,
      lowerWord.reasons =
          directLowerInterfaceReasonWord layer cut lowerTerminal ∧
        let state :=
          directSourceBoundedState layer cut lowerTerminal upperTerminal
            ell rho c delta b d residualRank lowerWord upperWord
        lowerWord ∈ directBoundedWordCandidates state false := by
  classical
  let reasons := directLowerInterfaceReasonWord layer cut lowerTerminal
  by_cases hsmall : .smallFactor ∈ reasons
  · obtain ⟨record, hrecord, hminimum, hlength, hdepth, hcolumn,
        hcapacity, hreasons⟩ :=
      directLowerSmallFactorRecord_complete layer cut lowerTerminal
        upperTerminal hpositive hproper hdimension hcoordinate hextremal
        hfailed (by simpa only [reasons] using hsmall)
    let lowerWord : DirectBoundedReflectedWord :=
      ⟨record.reasons, some record⟩
    let state :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord upperWord
    refine ⟨lowerWord, ?_, ?_⟩
    · simpa only [lowerWord] using hreasons
    · apply directBoundedWordCandidate_of_record state false record hrecord
      · simpa only [Bool.false_eq_true, if_false] using hminimum
      · simpa only [Bool.false_eq_true, if_false, state,
          directSourceBoundedState] using hlength
      · simpa only [Bool.false_eq_true, if_false, state,
          directSourceBoundedState] using hdepth
      · have hcolumn' :
            record.column =
              ((layer.coordinate lowerTerminal 1 -
                layer.columnLower .view012 cut.cut : Nat) : Int) := by
          rw [Nat.cast_sub hlowerColumnNonnegative]
          exact hcolumn
        simpa only [Bool.false_eq_true, if_false, state,
          directSourceBoundedState] using hcolumn'
      · simpa only [Bool.false_eq_true, if_false, state,
          directSourceBoundedState, hcValue] using hcapacity
  · let lowerWord : DirectBoundedReflectedWord :=
      ⟨reasons, none⟩
    let state :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord upperWord
    refine ⟨lowerWord, rfl, ?_⟩
    let reason :
        Fin (if false then state.upperLength else state.lowerLength) →
          AppendixAReason :=
      fun index =>
        appendixAReasonAt cut.lowerLayer lowerTerminal
            (layer.canonicalRowVertex cut.cut
              ⟨index.val, by
              simpa only [state, directSourceBoundedState,
                Bool.false_eq_true, if_false] using index.isLt⟩)
    have hcandidate :=
      directBoundedWordCandidate_of_plainFinMap state false reason (by
        intro index
        let sourceIndex : Fin (layer.rowLength .view012 cut.cut) :=
          ⟨index.val, by
            simpa only [state, directSourceBoundedState,
              Bool.false_eq_true, if_false] using index.isLt⟩
        let currentReason :=
          appendixAReasonAt cut.lowerLayer lowerTerminal
            (layer.canonicalRowVertex cut.cut sourceIndex)
        apply directBoundedPlainLowerChoice state index.val currentReason
        · simpa only [state, directSourceBoundedState, currentReason] using
            directLowerInterfaceEquality_iff layer cut lowerTerminal
              upperTerminal sourceIndex hdimension hcoordinate
              hextremal.1.1 hrowLower hrowUpper
        · intro hreason
          apply hsmall
          simp only [reasons, directLowerInterfaceReasonWord, List.mem_map]
          exact ⟨sourceIndex, List.mem_finRange sourceIndex, hreason⟩
        · intro hreason
          exact hcorridor lowerWord sourceIndex hreason)
    simpa [lowerWord, reasons, reason, state, directSourceBoundedState,
      directLowerInterfaceReasonWord] using hcandidate

/-- Minimum-side companion of
`directLowerWordCandidate_of_sourceLetters`. -/
private theorem directUpperWordCandidate_of_sourceLetters
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (c delta b d residualRank : Nat)
    (lowerWord : DirectBoundedReflectedWord)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal)
    (hrowLower : layer.rowLower .view012 ≤ cut.cut + 1)
    (hrowUpper : cut.cut + 1 ≤ layer.rowUpper .view012)
    (hdeltaValue : delta = layer.capacity 0 - cut.cut - 1)
    (hcorridor :
      ∀ upperWord
        (index : Fin (layer.rowLength .view012 (cut.cut + 1))),
        appendixAReasonAt cut.upperLayer
            (cut.translateUpper
              (layer.canonicalRowVertex (cut.cut + 1) index))
            (cut.translateUpper upperTerminal) = .corridor →
          let state :=
            directSourceBoundedState layer cut lowerTerminal upperTerminal
              ell rho c delta b d residualRank lowerWord upperWord
          directBoundedUpperCorridorAllowed state index.val = true) :
    ∃ upperWord,
      upperWord.reasons =
          directUpperInterfaceReasonWord layer cut upperTerminal ∧
        let state :=
          directSourceBoundedState layer cut lowerTerminal upperTerminal
            ell rho c delta b d residualRank lowerWord upperWord
        upperWord ∈ directBoundedWordCandidates state true := by
  classical
  let reasons := directUpperInterfaceReasonWord layer cut upperTerminal
  by_cases hsmall : .smallFactor ∈ reasons
  · obtain ⟨record, hrecord, hminimum, hlength, hdepth, hcolumn,
        hcapacity, hreasons⟩ :=
      directUpperSmallFactorRecord_complete layer cut lowerTerminal
        upperTerminal hpositive hproper hdimension hcoordinate hextremal
        hfailed (by simpa only [reasons] using hsmall)
    let upperWord : DirectBoundedReflectedWord :=
      ⟨record.reasons, some record⟩
    let state :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord upperWord
    refine ⟨upperWord, ?_, ?_⟩
    · simpa only [upperWord] using hreasons
    · apply directBoundedWordCandidate_of_record state true record hrecord
      · simpa only [if_true] using hminimum
      · simpa only [if_true, state, directSourceBoundedState] using hlength
      · have hterminalLength :=
          layer.isVertex_length upperTerminal hextremal.1.1.2.1
        have hself :=
          cut.translateUpper_coordinate_self upperTerminal hterminalLength
        rw [hcoordinate] at hself
        have hdepth' :
            record.depth =
              layer.coordinate upperTerminal 0 - (cut.cut + 1) := by
          rw [hdepth]
          change layer.coordinate (cut.translateUpper upperTerminal) 0 =
            layer.coordinate upperTerminal 0 - (cut.cut + 1)
          simpa only [Nat.sub_sub, Nat.add_comm] using hself
        simpa only [if_true, state, directSourceBoundedState] using hdepth'
      · simpa only [if_true, state, directSourceBoundedState] using hcolumn
      · simpa only [if_true, state, directSourceBoundedState,
          hdeltaValue] using hcapacity
  · let upperWord : DirectBoundedReflectedWord :=
      ⟨reasons, none⟩
    let state :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord upperWord
    refine ⟨upperWord, rfl, ?_⟩
    let reason :
        Fin (if true then state.upperLength else state.lowerLength) →
          AppendixAReason :=
      fun index =>
        appendixAReasonAt cut.upperLayer
          (cut.translateUpper
            (layer.canonicalRowVertex (cut.cut + 1)
              ⟨index.val, by
                simpa only [state, directSourceBoundedState, if_true] using
                  index.isLt⟩))
          (cut.translateUpper upperTerminal)
    have hcandidate :=
      directBoundedWordCandidate_of_plainFinMap state true reason (by
        intro index
        let sourceIndex :
            Fin (layer.rowLength .view012 (cut.cut + 1)) :=
          ⟨index.val, by
            simpa only [state, directSourceBoundedState, if_true] using
              index.isLt⟩
        let currentReason :=
          appendixAReasonAt cut.upperLayer
            (cut.translateUpper
              (layer.canonicalRowVertex (cut.cut + 1) sourceIndex))
            (cut.translateUpper upperTerminal)
        apply directBoundedPlainUpperChoice state index.val currentReason
        · simpa only [state, directSourceBoundedState, currentReason] using
            directUpperInterfaceEquality_iff layer cut lowerTerminal
              upperTerminal sourceIndex hdimension hcoordinate
              hextremal.1.1 hrowLower hrowUpper
        · intro hreason
          apply hsmall
          simp only [reasons, directUpperInterfaceReasonWord, List.mem_map]
          exact ⟨sourceIndex, List.mem_finRange sourceIndex, hreason⟩
        · intro hreason
          exact hcorridor upperWord sourceIndex hreason)
    simpa [upperWord, reasons, reason, state, directSourceBoundedState,
      directUpperInterfaceReasonWord] using hcandidate

/-- The representative-specific specialization of the whole-word assembly.
All Corridor obligations are discharged by the four-regime arithmetic bridge. -/
theorem directRepresentative_wordCandidates
    (c delta b d residualRank : Nat) (ell rho : Fin 2)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive :
      (directValueFiveRepresentative c delta b d residualRank
        ).PositiveCapacities)
    (hproper :
      (directValueFiveRepresentative c delta b d residualRank).ProperRank)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal)
    (hfailed :
      FailedProperRailAt
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal)
    (hregime :
      DirectSourceRegimeFacts ell rho
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 c)
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 (c + 1))
        b d residualRank) :
    let layer := directValueFiveRepresentative c delta b d residualRank
    let cut := directValueFiveRepresentativeCut c delta b d residualRank
    ∃ lowerWord upperWord,
      lowerWord.reasons =
          directLowerInterfaceReasonWord layer cut lowerTerminal ∧
        upperWord.reasons =
          directUpperInterfaceReasonWord layer cut upperTerminal ∧
        let state :=
          directSourceBoundedState layer cut lowerTerminal upperTerminal
            ell rho c delta b d residualRank lowerWord upperWord
        lowerWord ∈ directBoundedWordCandidates state false ∧
          upperWord ∈ directBoundedWordCandidates state true := by
  classical
  dsimp only
  let layer := directValueFiveRepresentative c delta b d residualRank
  let cut := directValueFiveRepresentativeCut c delta b d residualRank
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hcoordinate : cut.coordinate = 0 := by
    simp [cut, directValueFiveRepresentativeCut]
  have hcut := hextremal.1
  have hrowBounds :=
    directDisplayedRailRowBounds layer cut lowerTerminal upperTerminal
      hdimension hcoordinate hcut.1
  have hlowerHalf :=
    lowerLayer_positive_proper_effective_of_t0_lt_cut layer cut hpositive
      hproper hdimension hcut.2.1
  have hupperHalf :=
    upperLayer_positive_proper_effective_of_cut_succ_lt_t1 layer cut hpositive
      hproper hdimension hcut.2.2
  have hlowerColumnNonnegative :
      layer.columnLower .view012 cut.cut ≤
        layer.coordinate lowerTerminal 1 := by
    have hz :=
      coordinate_le_capacity_of_isVertex_of_dimension_three layer
        lowerTerminal 2 hdimension (by omega) hcut.1.1.1
    have hsum := (isVertex_iff_forall₂ layer lowerTerminal).1
      hcut.1.1.1 |>.2
    have hside : layer.coordinate lowerTerminal 0 ≤ c := by
      simpa [hcoordinate, cut, directValueFiveRepresentativeCut] using
        hcut.1.1.2
    rcases List.length_eq_three.mp
        ((layer.isVertex_length lowerTerminal hcut.1.1.1).trans
          hdimension) with ⟨x, y, z, hword⟩
    rw [hword] at hz hsum hside ⊢
    simp [layer, cut, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, BoundedCompositionLayer.coordinate,
      capacity, directRepresentative_columnLower_view012] at hz hsum hside
    simp [layer, cut, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, BoundedCompositionLayer.coordinate,
      capacity, directRepresentative_columnLower_view012]
    omega
  let emptyWord : DirectBoundedReflectedWord := ⟨[], none⟩
  obtain ⟨lowerWord, hlowerReasons, hlowerCandidate⟩ :=
    directLowerWordCandidate_of_sourceLetters layer cut lowerTerminal
      upperTerminal ell rho c delta b d residualRank emptyWord hpositive
      hproper hdimension hcoordinate hextremal hfailed hrowBounds.1
      (by omega)
      (by simp [cut, directValueFiveRepresentativeCut])
      hlowerColumnNonnegative (by
        intro currentWord index hreason
        have hdata :=
          directLowerCanonicalInterface_halfData layer cut index hdimension
            hcoordinate hrowBounds.1 hrowBounds.2
        have hcorridor :=
          (appendixAReasonAt_eq_corridor_iff cut.lowerLayer lowerTerminal
            (layer.canonicalRowVertex cut.cut index)).1 hreason |>.2
        simpa [layer, cut, directValueFiveRepresentativeCut] using
          directBoundedLowerCorridorAllowed_of_source
            c delta b d residualRank ell rho lowerTerminal upperTerminal
            currentWord emptyWord hc index hregime hlowerHalf.1
            hlowerHalf.2.1 hdata.2.1 hcorridor)
  obtain ⟨upperWord, hupperReasons, hupperCandidate⟩ :=
    directUpperWordCandidate_of_sourceLetters layer cut lowerTerminal
      upperTerminal ell rho c delta b d residualRank lowerWord hpositive
      hproper hdimension hcoordinate hextremal hfailed (by omega)
      hrowBounds.2
      (by
        simp [layer, cut, directValueFiveRepresentativeCut,
          directValueFiveRepresentative, capacity]
        omega)
      (by
        intro currentWord index hreason
        let parentInterface :=
          layer.canonicalRowVertex (cut.cut + 1) index
        have hparentVertex : layer.IsVertex parentInterface :=
          canonicalRowVertex_isVertex layer (cut.cut + 1) index hdimension
            (by omega) hrowBounds.2
        have hparentLength :=
          layer.isVertex_length parentInterface hparentVertex
        have hinterfaceZero :
            cut.upperLayer.coordinate
                (cut.translateUpper parentInterface) 0 = 0 := by
          change layer.coordinate (cut.translateUpper parentInterface) 0 = 0
          have hself :=
            cut.translateUpper_coordinate_self parentInterface hparentLength
          rw [hcoordinate] at hself
          change layer.coordinate (cut.translateUpper parentInterface) 0 =
            layer.coordinate parentInterface 0 - cut.cut - 1 at hself
          have hparentCoordinate :
              layer.coordinate parentInterface 0 = cut.cut + 1 := by
            simp [parentInterface]
          omega
        have hdata :=
          directUpperCanonicalInterface_halfData layer cut index hdimension
            hcoordinate hrowBounds.1 hrowBounds.2
        have hcorridor :=
          (appendixAReasonAt_eq_corridor_iff cut.upperLayer
            (cut.translateUpper parentInterface)
            (cut.translateUpper upperTerminal)).1 hreason |>.2
        simpa [layer, cut, parentInterface,
          directValueFiveRepresentativeCut] using
          directBoundedUpperCorridorAllowed_of_source
            c delta b d residualRank ell rho lowerTerminal upperTerminal
            lowerWord currentWord hdelta index hregime hcut.1.2.1
            hupperHalf.1 hupperHalf.2.1 hinterfaceZero hdata.2.1 hcorridor)
  refine ⟨lowerWord, upperWord, hlowerReasons, hupperReasons, ?_, ?_⟩
  · let emptyState :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord emptyWord
    let fullState :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord upperWord
    have hwords :
        directBoundedWordCandidates emptyState false =
          directBoundedWordCandidates fullState false := by
      rfl
    rw [← hwords]
    exact hlowerCandidate
  · exact hupperCandidate

/-- The finite pre-carrier used only to certify that the source word
constraints force the clipped scalar geometry.  Unlike the committed carrier,
this list deliberately omits the geometry and lower-extremal filters. -/
def directBoundedClippedSourceCarrier :
    List DirectBoundedSourceState :=
  directBoundedRegimes.flatMap fun regime =>
    [2, 3, 4].flatMap fun lowerLength =>
      let upperLength :=
        lowerLength + regime.ell.val - regime.rho.val
      [1, 2, 3].flatMap fun c =>
        [1, 2, 3].flatMap fun delta =>
          directBoundedMagnitudes.flatMap fun firstSlack =>
            directBoundedMagnitudes.flatMap fun secondSlack =>
              [0, 1].flatMap fun alpha =>
                (List.range (lowerLength + 1)).flatMap fun lowerColumn =>
                  (List.range 10).flatMap fun beta =>
                    (List.range (beta + upperLength)).flatMap fun offset =>
                      let upperColumn : Int := (offset : Int) - beta
                      let seed : DirectBoundedSourceState :=
                        { regime, lowerLength, upperLength, c, delta,
                          firstSlack, secondSlack, alpha, lowerColumn,
                          beta, upperColumn,
                          lowerWord := ⟨[], none⟩,
                          upperWord := ⟨[], none⟩ }
                      (directBoundedWordCandidates seed false).flatMap
                        fun lowerWord =>
                          (directBoundedWordCandidates seed true).map
                            fun upperWord =>
                              { seed with lowerWord, upperWord }

theorem directBoundedClippedSourceState_mem
    (regime : DirectBoundedRegime)
    (lowerLength upperLength c delta : Nat)
    (firstSlack secondSlack : DirectBoundedMagnitude)
    (alpha lowerColumn beta : Nat) (upperColumn : Int)
    (lowerWord upperWord : DirectBoundedReflectedWord)
    (hregime : regime ∈ directBoundedRegimes)
    (hlowerLength : lowerLength ∈ [2, 3, 4])
    (hupperLength :
      upperLength =
        lowerLength + regime.ell.val - regime.rho.val)
    (hc : c ∈ [1, 2, 3]) (hdelta : delta ∈ [1, 2, 3])
    (hfirstSlack : firstSlack ∈ directBoundedMagnitudes)
    (hsecondSlack : secondSlack ∈ directBoundedMagnitudes)
    (halpha : alpha ∈ [0, 1])
    (hlowerColumn : lowerColumn < lowerLength + 1)
    (hbeta : beta < 10)
    (hoffset : ∃ offset < beta + upperLength,
      upperColumn = (offset : Int) - beta)
    (hlowerWord :
      lowerWord ∈ directBoundedWordCandidates
        { regime, lowerLength, upperLength, c, delta,
          firstSlack, secondSlack, alpha, lowerColumn, beta, upperColumn,
          lowerWord := ⟨[], none⟩, upperWord := ⟨[], none⟩ } false)
    (hupperWord :
      upperWord ∈ directBoundedWordCandidates
        { regime, lowerLength, upperLength, c, delta,
          firstSlack, secondSlack, alpha, lowerColumn, beta, upperColumn,
          lowerWord := ⟨[], none⟩, upperWord := ⟨[], none⟩ } true) :
    ({ regime, lowerLength, upperLength, c, delta,
        firstSlack, secondSlack, alpha, lowerColumn, beta, upperColumn,
        lowerWord, upperWord } : DirectBoundedSourceState) ∈
      directBoundedClippedSourceCarrier := by
  subst upperLength
  rcases hoffset with ⟨offset, hoffset, hupperColumn⟩
  subst upperColumn
  have hoffsetMem :
      (offset : Int) ∈
        (do
          let value ←
            List.range
              (beta + (lowerLength + regime.ell.val - regime.rho.val))
          pure (value : Int)) := by
    simp [hoffset]
  simp only [directBoundedClippedSourceCarrier, List.mem_flatMap]
  refine ⟨regime, hregime, lowerLength, hlowerLength, c, hc, delta,
    hdelta, firstSlack, hfirstSlack, secondSlack, hsecondSlack, alpha,
    halpha, lowerColumn, List.mem_range.mpr hlowerColumn, beta,
    List.mem_range.mpr hbeta, (offset : Int), hoffsetMem, ?_⟩
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨lowerWord, hlowerWord, upperWord, hupperWord, rfl⟩

def directBoundedClippedSourceLike
    (state : DirectBoundedSourceState) : Bool :=
  decide
    (state.upperLength ∈ [2, 3, 4] ∧
      (state.regime.ell.val = state.regime.rho.val →
        state.firstSlack ≠ .zero))

/-- Bounded-carrier-only native certificate: after word membership, upper hit,
coverage, and lower extremality, the raw clipped source geometry filter is
automatic.  No arbitrary parent or source proposition is evaluated here. -/
private theorem directBoundedClippedSource_geometry_checked :
    directBoundedClippedSourceCarrier.all fun state =>
      !directBoundedClippedSourceLike state ||
      !directBoundedLowerExtremal state ||
      !directBoundedUpperSideHit state ||
      !directBoundedCovered state ||
      directBoundedGeometryValid state := by
  native_decide

theorem directBoundedGeometryValid_of_rawSource
    (state : DirectBoundedSourceState)
    (hmem : state ∈ directBoundedClippedSourceCarrier)
    (hsource : directBoundedClippedSourceLike state = true)
    (hextremal : directBoundedLowerExtremal state = true)
    (hhit : directBoundedUpperSideHit state = true)
    (hcovered : directBoundedCovered state = true) :
    directBoundedGeometryValid state = true := by
  have hentry :=
    (List.all_eq_true.mp directBoundedClippedSource_geometry_checked) state hmem
  simp [hsource, hextremal, hhit, hcovered] at hentry
  exact hentry

/-! ## Reflection of an arbitrary displayed source into the bounded carrier -/

private theorem directRepresentative_lowerColumnBound
    (c delta b d residualRank : Nat) (ell rho : Fin 2)
    (lowerTerminal upperTerminal : Vertex)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta)
    (hresidual : 2 ≤ residualRank ∧ residualRank < b + d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal)
    (hregime :
      DirectSourceRegimeFacts ell rho
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 c)
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 (c + 1))
        b d residualRank) :
    let layer := directValueFiveRepresentative c delta b d residualRank
    layer.coordinate lowerTerminal 1 -
        layer.columnLower .view012 c ≤
      layer.rowLength .view012 c := by
  dsimp only
  let layer := directValueFiveRepresentative c delta b d residualRank
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hposition :=
    directLowerTerminal_splitPosition c delta b d residualRank
      lowerTerminal upperTerminal hc hdelta hresidual hextremal.1 hextremal
  have hvertex := hextremal.1.1.1.1
  have hsum := (isVertex_iff_forall₂ layer lowerTerminal).1 hvertex |>.2
  have hy :=
    coordinate_le_capacity_of_isVertex_of_dimension_three layer
      lowerTerminal 1 hdimension (by omega) hvertex
  rcases List.length_eq_three.mp
      ((layer.isVertex_length lowerTerminal hvertex).trans hdimension) with
    ⟨x, y, z, hword⟩
  rw [hword] at hposition hsum hy
  have hposition' : c - 1 ≤ x ∧ x ≤ c := by
    simpa [layer, directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate] using hposition
  have hsum' : x + (y + z) = c + residualRank := by
    simpa [layer, directValueFiveRepresentative] using hsum
  have hy' : y ≤ b := by
    simpa [layer, directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate, capacity] using hy
  rw [hword]
  rcases hregime with h00 | h11 | h10 | h01 <;>
    simp [layer, directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate, capacity, columnLower,
      rowLength, rowLower, rowUpper, columnUpper,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate, Nat.min_def] at * <;>
    split_ifs at * <;> omega

private theorem directSource_lowerExtremal
    (c delta b d residualRank : Nat) (ell rho : Fin 2)
    (lowerTerminal upperTerminal : Vertex)
    (lowerWord upperWord : DirectBoundedReflectedWord)
    (hregime :
      DirectSourceRegimeFacts ell rho
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 c)
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 (c + 1))
        b d residualRank)
    (hatoms :
      (directValueFiveRepresentative c delta b d residualRank
        ).coordinate lowerTerminal 0 = c ∨
        c = 1 ∨ b + d - residualRank = 1) :
    let layer := directValueFiveRepresentative c delta b d residualRank
    let cut := directValueFiveRepresentativeCut c delta b d residualRank
    let state :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord upperWord
    directBoundedLowerExtremal state = true := by
  dsimp only
  apply directBoundedLowerExtremal_of_facts
  rcases hatoms with heq | hc | hgap
  · left
    simpa [directSourceBoundedState, directValueFiveRepresentativeCut] using
      congrArg (fun value => c - value) heq
  · right; left
    simp [directSourceBoundedState, hc]
  · right; right
    rcases hregime with h00 | h11 | h10 | h01 <;>
      simp [directSourceBoundedState, directValueFiveRepresentativeCut,
        DirectSourceRegimeFacts,
        DirectBoundedSourceState.m₁, DirectBoundedSourceState.m₂,
        DirectBoundedSourceState.residualRank, directSourceFirstSlack,
        directSourceSecondSlack, directBoundedMagnitude_value,
        Nat.min_def] at * <;>
      split_ifs at * <;> omega

private theorem directSource_upperHit
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (c delta b d residualRank : Nat)
    (lowerWord upperWord : DirectBoundedReflectedWord)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hcoordinate : cut.coordinate = 0)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal)
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal)
    (hupperReasons :
      upperWord.reasons =
        directUpperInterfaceReasonWord layer cut upperTerminal) :
    let state :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord upperWord
    directBoundedUpperSideHit state = true := by
  dsimp only
  obtain ⟨index, hreject⟩ :=
    directUpperSideHit layer cut lowerTerminal upperTerminal hpositive hproper
      hdimension hcoordinate hextremal hfailed
  simp only [directBoundedUpperSideHit, List.any_eq_true]
  let reason :=
    appendixAReasonAt cut.upperLayer
      (cut.translateUpper
        (layer.canonicalRowVertex (cut.cut + 1) index))
      (cut.translateUpper upperTerminal)
  refine ⟨reason, ?_, ?_⟩
  · change reason ∈ upperWord.reasons
    rw [hupperReasons]
    simp only [directUpperInterfaceReasonWord, List.mem_map]
    exact ⟨index, List.mem_finRange index, rfl⟩
  · simpa only [decide_eq_true_eq, reason] using
      (appendixAReasonAt_ne_clear_iff _ _ _).2 hreject

private theorem directSource_covered
    (layer : BoundedCompositionLayer) (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (c delta b d residualRank : Nat)
    (lowerWord upperWord : DirectBoundedReflectedWord)
    (hrailEdge :
      ∀ lower upper, RailAdj ell lower upper →
        cut.CrossingEdge (layer.canonicalRowVertex cut.cut lower)
          (layer.canonicalRowVertex (cut.cut + 1) upper))
    (hfailed : FailedProperRailAt cut lowerTerminal upperTerminal)
    (hlowerReasons :
      lowerWord.reasons =
        directLowerInterfaceReasonWord layer cut lowerTerminal)
    (hupperReasons :
      upperWord.reasons =
        directUpperInterfaceReasonWord layer cut upperTerminal) :
    let state :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord upperWord
    directBoundedCovered state = true := by
  dsimp only
  let state :=
    directSourceBoundedState layer cut lowerTerminal upperTerminal
      ell rho c delta b d residualRank lowerWord upperWord
  have hlowerLength :
      state.lowerWord.reasons.length = state.lowerLength := by
    simp [state, directSourceBoundedState, hlowerReasons,
      directLowerInterfaceReasonWord]
  have hupperLength :
      state.upperWord.reasons.length = state.upperLength := by
    simp [state, directSourceBoundedState, hupperReasons,
      directUpperInterfaceReasonWord]
  apply directBoundedCovered_of_facts state hlowerLength hupperLength
  intro lower upper hadjacent
  have hcover :=
    directReasonWords_cover layer cut lowerTerminal upperTerminal ell
      hrailEdge hfailed
      ⟨lower.val, by
        simpa [state, directSourceBoundedState] using lower.isLt⟩
      ⟨upper.val, by
        simpa [state, directSourceBoundedState] using upper.isLt⟩
      (by simpa [state, directSourceBoundedState] using hadjacent)
  have hlowerBound : lower.val < lowerWord.reasons.length := by
    have : lower.val < state.lowerWord.reasons.length := by omega
    simpa [state, directSourceBoundedState] using this
  have hupperBound : upper.val < upperWord.reasons.length := by
    have : upper.val < state.upperWord.reasons.length := by omega
    simpa [state, directSourceBoundedState] using this
  change lowerWord.reasons[lower.val]'hlowerBound ≠ .clear ∨
    upperWord.reasons[upper.val]'hupperBound ≠ .clear
  simpa [hlowerReasons, hupperReasons, directLowerInterfaceReasonWord,
    directUpperInterfaceReasonWord] using hcover

private theorem directSource_firstSlack_ne_zero
    (ell rho : Fin 2) (lowerLength upperLength b d residualRank : Nat)
    (hregime :
      DirectSourceRegimeFacts ell rho lowerLength upperLength b d
        residualRank)
    (heq : ell.val = rho.val) :
    directBoundedMagnitude
        (directSourceFirstSlack ell rho lowerLength b residualRank) ≠
      .zero := by
  rcases hregime with h00 | h11 | h10 | h01
  · rcases h00 with ⟨hell, hrho, _, hb, hlt, _⟩
    have hne : residualRank - (lowerLength - 1) ≠ 0 := by omega
    simp [directSourceFirstSlack, hell, hrho, directBoundedMagnitude, hne]
    split <;> simp
  · rcases h11 with ⟨hell, hrho, _, hd, hlt, _⟩
    have hne : residualRank - (lowerLength - 1) ≠ 0 := by omega
    simp [directSourceFirstSlack, hell, hrho, directBoundedMagnitude, hne]
    split <;> simp
  · rcases h10 with ⟨hell, hrho, _⟩
    omega
  · rcases h01 with ⟨hell, hrho, _⟩
    omega

set_option maxHeartbeats 2000000 in
-- The nested finite-carrier constructor and its dependent source equalities
-- require a larger elaboration budget than the surrounding arithmetic.
/-- Every arbitrary displayed failure source reflects to an actual member of
the disclosed bounded classifier carrier, with exact source-facing data. -/
theorem directRepresentative_sourceState
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (hpositive :
      (directValueFiveRepresentative c delta b d residualRank
        ).PositiveCapacities)
    (hproper :
      (directValueFiveRepresentative c delta b d residualRank).ProperRank)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta)
    (hresidual : 2 ≤ residualRank ∧ residualRank < b + d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal)
    (hfailed :
      FailedProperRailAt
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal) :
    let layer := directValueFiveRepresentative c delta b d residualRank
    let cut := directValueFiveRepresentativeCut c delta b d residualRank
    ∃ ell rho lowerWord upperWord,
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      state ∈ directBoundedSourceCarrier ∧
        DirectBoundedSourceStateMatches cut lowerTerminal upperTerminal
          ell rho state := by
  dsimp only
  let layer := directValueFiveRepresentative c delta b d residualRank
  let cut := directValueFiveRepresentativeCut c delta b d residualRank
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hcoordinate : cut.coordinate = 0 := by
    simp [cut, directValueFiveRepresentativeCut]
  have hcut := hextremal.1
  have hrowBounds :=
    directDisplayedRailRowBounds layer cut lowerTerminal upperTerminal
      hdimension hcoordinate hcut.1
  have hlengths :=
    directFailedProperRail_lengths_two_to_four layer cut lowerTerminal
      upperTerminal hpositive hproper hdimension hcoordinate hcut hfailed
  obtain ⟨ell, rho, hrail⟩ :=
    directRepresentative_sourceRailData c delta b d residualRank
      (by simpa [layer, cut, directValueFiveRepresentativeCut] using
        hrowBounds.1)
      (by simpa [layer, cut, directValueFiveRepresentativeCut] using
        hrowBounds.2)
  obtain ⟨lowerWord, upperWord, hlowerReasons, hupperReasons,
      hlowerCandidate, hupperCandidate⟩ :=
    directRepresentative_wordCandidates c delta b d residualRank ell rho
      lowerTerminal upperTerminal hpositive hproper hc hdelta hextremal
      hfailed hrail.regime
  let state :=
    directSourceBoundedState layer cut lowerTerminal upperTerminal
      ell rho c delta b d residualRank lowerWord upperWord
  let seed : DirectBoundedSourceState :=
    { state with lowerWord := ⟨[], none⟩, upperWord := ⟨[], none⟩ }
  have hregimeMem : state.regime ∈ directBoundedRegimes := by
    rcases hrail.regime with h00 | h11 | h10 | h01
    · have hell : ell = 0 := Fin.ext h00.1
      have hrho : rho = 0 := Fin.ext h00.2.1
      simp [state, directSourceBoundedState, directBoundedRegimes, hell, hrho]
    · have hell : ell = 1 := Fin.ext h11.1
      have hrho : rho = 1 := Fin.ext h11.2.1
      simp [state, directSourceBoundedState, directBoundedRegimes, hell, hrho]
    · have hell : ell = 1 := Fin.ext h10.1
      have hrho : rho = 0 := Fin.ext h10.2.1
      simp [state, directSourceBoundedState, directBoundedRegimes, hell, hrho]
    · have hell : ell = 0 := Fin.ext h01.1
      have hrho : rho = 1 := Fin.ext h01.2.1
      simp [state, directSourceBoundedState, directBoundedRegimes, hell, hrho]
  have hlowerLengthMem : state.lowerLength ∈ [2, 3, 4] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    simp only [state, directSourceBoundedState]
    omega
  have hupperLengthEq :
      state.upperLength =
        state.lowerLength + state.regime.ell.val - state.regime.rho.val := by
    have hlength :
        state.upperLength + state.regime.rho.val =
          state.lowerLength + state.regime.ell.val := by
      simpa only [state, directSourceBoundedState] using hrail.length
    have hell := state.regime.ell.isLt
    have hrho := state.regime.rho.isLt
    omega
  have hcMem : state.c ∈ [1, 2, 3] := by
    simp only [state, directSourceBoundedState]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    change min c 3 = 1 ∨ min c 3 = 2 ∨ min c 3 = 3
    simp [Nat.min_def]
    split_ifs <;> omega
  have hdeltaMem : state.delta ∈ [1, 2, 3] := by
    simp only [state, directSourceBoundedState]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    change min delta 3 = 1 ∨ min delta 3 = 2 ∨ min delta 3 = 3
    simp [Nat.min_def]
    split_ifs <;> omega
  have hfirstSlackMem :
      state.firstSlack ∈ directBoundedMagnitudes := by
    simp only [state, directSourceBoundedState]
    exact directBoundedMagnitude_mem _
  have hsecondSlackMem :
      state.secondSlack ∈ directBoundedMagnitudes := by
    simp only [state, directSourceBoundedState]
    exact directBoundedMagnitude_mem _
  have hposition :=
    directLowerTerminal_splitPosition c delta b d residualRank
      lowerTerminal upperTerminal hc hdelta hresidual hcut hextremal
  have halphaMem : state.alpha ∈ [0, 1] := by
    have hposition' :
        c - 1 ≤ layer.coordinate lowerTerminal 0 ∧
          layer.coordinate lowerTerminal 0 ≤ c := by
      simpa [layer] using hposition
    simp only [state, directSourceBoundedState]
    simp only [List.mem_cons, List.mem_singleton]
    have hcutEq : cut.cut = c := by
      simp [cut, directValueFiveRepresentativeCut]
    omega
  have hlowerColumn :
      state.lowerColumn < state.lowerLength + 1 := by
    have hbound :=
      directRepresentative_lowerColumnBound c delta b d residualRank ell rho
        lowerTerminal upperTerminal hc hdelta hresidual hextremal hrail.regime
    have hbound' :
        layer.coordinate lowerTerminal 1 -
            layer.columnLower .view012 c ≤
          layer.rowLength .view012 c := by
      simpa [layer] using hbound
    change layer.coordinate lowerTerminal 1 -
        layer.columnLower .view012 cut.cut <
      layer.rowLength .view012 cut.cut + 1
    have hcutEq : cut.cut = c := by
      simp [cut, directValueFiveRepresentativeCut]
    simpa [hcutEq] using (show
      layer.coordinate lowerTerminal 1 -
          layer.columnLower .view012 c <
        layer.rowLength .view012 c + 1 by omega)
  have hupperPosition :=
    directUpperTerminal_coarsePosition layer cut lowerTerminal upperTerminal
      hpositive hproper hdimension hcoordinate hextremal hfailed
  have hupperTerminalLength :=
    layer.isVertex_length upperTerminal hcut.1.2.1
  have htranslate :=
    cut.translateUpper_coordinate_self upperTerminal hupperTerminalLength
  rw [hcoordinate] at htranslate
  have hbetaEq :
      cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0 =
        layer.coordinate upperTerminal 0 - (cut.cut + 1) := by
    change layer.coordinate (cut.translateUpper upperTerminal) 0 =
      layer.coordinate upperTerminal 0 - (cut.cut + 1)
    change layer.coordinate (cut.translateUpper upperTerminal) 0 =
      layer.coordinate upperTerminal 0 - cut.cut - 1 at htranslate
    omega
  have hbeta : state.beta < 10 := by
    simp only [state, directSourceBoundedState]
    rw [← hbetaEq]
    exact Nat.lt_succ_iff.mpr hupperPosition.1
  let beta :=
    cut.upperLayer.coordinate (cut.translateUpper upperTerminal) 0
  let j : Int :=
    (layer.coordinate upperTerminal 1 : Int) -
      (layer.columnLower .view012 (cut.cut + 1) : Int)
  have hjlower : -(beta : Int) ≤ j := by
    simpa [beta, j] using hupperPosition.2.1
  have hjupper :
      j ≤ (layer.rowLength .view012 (cut.cut + 1) : Int) - 1 := by
    simpa [beta, j] using hupperPosition.2.2
  let offset := Int.toNat (j + (beta : Int))
  have hoffsetCast : (offset : Int) = j + (beta : Int) := by
    exact Int.toNat_of_nonneg (by omega)
  have hoffset : ∃ offset < state.beta + state.upperLength,
      state.upperColumn = (offset : Int) - state.beta := by
    refine ⟨offset, ?_, ?_⟩
    · simp only [state, directSourceBoundedState]
      rw [← hbetaEq]
      change offset <
        beta + layer.rowLength .view012 (cut.cut + 1)
      omega
    · simp only [state, directSourceBoundedState]
      rw [← hbetaEq]
      change j = (offset : Int) - beta
      omega
  have hatoms :=
    (directLowerExtremal_iff c delta b d residualRank lowerTerminal
      upperTerminal hc hdelta hresidual hcut).1 hextremal
  have hlowerExtremal : directBoundedLowerExtremal state = true :=
    directSource_lowerExtremal c delta b d residualRank ell rho lowerTerminal
      upperTerminal lowerWord upperWord hrail.regime hatoms
  have hupperHit : directBoundedUpperSideHit state = true :=
    directSource_upperHit layer cut lowerTerminal upperTerminal ell rho c delta
      b d residualRank lowerWord upperWord hpositive hproper hdimension
      hcoordinate hextremal hfailed hupperReasons
  have hcovered : directBoundedCovered state = true :=
    directSource_covered layer cut lowerTerminal upperTerminal ell rho c delta
      b d residualRank lowerWord upperWord hrail.rail_edge hfailed
      hlowerReasons hupperReasons
  have hupperLengthMem : state.upperLength ∈ [2, 3, 4] := by
    simp only [List.mem_cons, List.mem_singleton]
    simp only [state, directSourceBoundedState]
    omega
  have hslack :
      state.regime.ell.val = state.regime.rho.val →
        state.firstSlack ≠ .zero := by
    intro heq
    change directBoundedMagnitude
        (directSourceFirstSlack ell rho state.lowerLength b residualRank) ≠
      .zero
    apply directSource_firstSlack_ne_zero ell rho state.lowerLength
      state.upperLength b d residualRank
    · simpa only [state, directSourceBoundedState] using hrail.regime
    · simpa only [state, directSourceBoundedState] using heq
  have hsourceLike : directBoundedClippedSourceLike state = true := by
    simpa only [directBoundedClippedSourceLike, decide_eq_true_eq] using
      And.intro hupperLengthMem hslack
  have hlowerSeed :
      lowerWord ∈ directBoundedWordCandidates seed false := by
    have hstate :
        lowerWord ∈ directBoundedWordCandidates state false := by
      simpa only [state, layer, cut] using hlowerCandidate
    have hwords :
        directBoundedWordCandidates state false =
          directBoundedWordCandidates seed false := by
      rfl
    rw [← hwords]
    exact hstate
  have hupperSeed :
      upperWord ∈ directBoundedWordCandidates seed true := by
    have hstate :
        upperWord ∈ directBoundedWordCandidates state true := by
      simpa only [state, layer, cut] using hupperCandidate
    have hwords :
        directBoundedWordCandidates state true =
          directBoundedWordCandidates seed true := by
      rfl
    rw [← hwords]
    exact hstate
  have hraw : state ∈ directBoundedClippedSourceCarrier := by
    exact directBoundedClippedSourceState_mem state.regime state.lowerLength
      state.upperLength state.c state.delta state.firstSlack state.secondSlack
      state.alpha state.lowerColumn state.beta state.upperColumn lowerWord
      upperWord hregimeMem hlowerLengthMem hupperLengthEq hcMem hdeltaMem
      hfirstSlackMem hsecondSlackMem halphaMem hlowerColumn hbeta hoffset
      hlowerSeed hupperSeed
  have hgeometry : directBoundedGeometryValid state = true :=
    directBoundedGeometryValid_of_rawSource state hraw hsourceLike
      hlowerExtremal hupperHit hcovered
  have hmem : state ∈ directBoundedSourceCarrier := by
    exact directBoundedSourceState_mem_carrier state.regime state.lowerLength
      state.upperLength state.c state.delta state.firstSlack state.secondSlack
      state.alpha state.lowerColumn state.beta state.upperColumn lowerWord
      upperWord hregimeMem hlowerLengthMem hupperLengthEq hcMem hdeltaMem
      hfirstSlackMem hsecondSlackMem halphaMem hlowerColumn hbeta hoffset
      (by
        have hsame :
            directBoundedGeometryValid seed =
              directBoundedGeometryValid state := by rfl
        rw [hsame]
        exact hgeometry)
      (by
        have hsame :
            directBoundedLowerExtremal seed =
              directBoundedLowerExtremal state := by rfl
        rw [hsame]
        exact hlowerExtremal)
      hlowerSeed hupperSeed hupperHit hcovered
  refine ⟨ell, rho, lowerWord, upperWord, ?_⟩
  exact ⟨hmem, {
      regime_ell := rfl
      regime_rho := rfl
      lower_length := rfl
      upper_length := rfl
      lower_shift := hrail.lower_shift
      upper_shift := hrail.upper_shift
      alpha := rfl
      lower_column := rfl
      beta := rfl
      upper_column := rfl
      lower_word := hlowerReasons
      upper_word := hupperReasons }⟩

/-! ## Saturated source-state elimination -/

/-- The abstract regime carried by the reflected source state is the actual
shared-parent regime.  This is the point where the four equations of
Section 5.4 are recovered after the finite word classifier has run. -/
private theorem directRepresentative_sourceRegime_of_match
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal)
    (hmatch :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceStateMatches cut lowerTerminal upperTerminal
        ell rho state) :
    DirectSourceRegimeFacts ell rho
      ((directValueFiveRepresentative c delta b d residualRank
        ).rowLength .view012 c)
      ((directValueFiveRepresentative c delta b d residualRank
        ).rowLength .view012 (c + 1))
      b d residualRank := by
  dsimp only at hmatch
  let layer := directValueFiveRepresentative c delta b d residualRank
  let cut := directValueFiveRepresentativeCut c delta b d residualRank
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hcoordinate : cut.coordinate = 0 := by
    simp [cut, directValueFiveRepresentativeCut]
  have hrowBounds :=
    directDisplayedRailRowBounds layer cut lowerTerminal upperTerminal
      hdimension hcoordinate hextremal.1.1
  obtain ⟨sourceEll, sourceRho, hrail⟩ :=
    directRepresentative_sourceRailData c delta b d residualRank
      (by simpa [layer, cut, directValueFiveRepresentativeCut] using
        hrowBounds.1)
      (by simpa [layer, cut, directValueFiveRepresentativeCut] using
        hrowBounds.2)
  have hell : sourceEll = ell := by
    apply Fin.ext
    have hsource := hrail.lower_shift
    have htarget := hmatch.lower_shift
    simp only [cut, directValueFiveRepresentativeCut] at hsource htarget
    omega
  have hrho : sourceRho = rho := by
    apply Fin.ext
    have hsource := hrail.upper_shift
    have htarget := hmatch.upper_shift
    simp only [cut, directValueFiveRepresentativeCut] at hsource htarget
    omega
  simpa [layer, cut, directValueFiveRepresentativeCut, hell, hrho] using
    hrail.regime

@[simp] private theorem draftRepresentative_columnLower_view012
    (a b d rank row : Nat) :
    ({ capacities := [a, b, d], rank } :
      BoundedCompositionLayer).columnLower .view012 row =
        rank - row - d := by
  simp [columnLower, capacity, OrderedPlanarView.residualCoordinate]

private theorem corridor_strict_coordinate_bounds
    (half : BoundedCompositionLayer) (first second : Vertex)
    (hcorridor : half.Corridor first second) :
    ∃ view ∈ orderedPlanarViews,
      half.coordinate first view.rowCoordinate =
          half.coordinate second view.rowCoordinate ∧
        half.rowLower view <
          half.coordinate first view.rowCoordinate ∧
        half.coordinate first view.rowCoordinate <
          half.rowUpper view := by
  rcases hcorridor with
    ⟨_, _, _, _, view, hview, heq, hlower, hupper, _⟩
  exact ⟨view, hview, heq, hlower, hupper⟩

private theorem directZeroOneA_sourceCorridor_b_ge_three
    (delta b d : Nat)
    (sourceIndex :
      Fin ((directValueFiveRepresentative 1 delta b d 2).rowLength
        .view012 1))
    (hindex : sourceIndex.val = 2)
    (hcorridor :
      (directValueFiveRepresentativeCut 1 delta b d 2).lowerLayer.Corridor
        [0, 2, 1]
        ((directValueFiveRepresentative 1 delta b d 2
          ).canonicalRowVertex 1 sourceIndex)) :
    3 ≤ b := by
  obtain ⟨view, hview, heq, hlower, hupper⟩ :=
    corridor_strict_coordinate_bounds _ _ _ hcorridor
  simp [orderedPlanarViews] at hview
  rcases hview with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [directValueFiveRepresentativeCut,
      directValueFiveRepresentative, LayerCut.lowerLayer, replaceAt,
      canonicalRowVertex, BoundedCompositionLayer.coordinate,
      rowLower, rowUpper, columnLower, capacity,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate, hindex] at heq hlower hupper
  all_goals omega

private theorem directZeroOneC_sourceCorridor_b_ge_four
    (delta b d : Nat)
    (sourceIndex :
      Fin ((directValueFiveRepresentative 1 delta b d 3).rowLength
        .view012 1))
    (hindex : sourceIndex.val = 3)
    (hcorridor :
      (directValueFiveRepresentativeCut 1 delta b d 3).lowerLayer.Corridor
        [0, 3, 1]
        ((directValueFiveRepresentative 1 delta b d 3
          ).canonicalRowVertex 1 sourceIndex)) :
    4 ≤ b := by
  obtain ⟨view, hview, heq, hlower, hupper⟩ :=
    corridor_strict_coordinate_bounds _ _ _ hcorridor
  simp [orderedPlanarViews] at hview
  rcases hview with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [directValueFiveRepresentativeCut,
      directValueFiveRepresentative, LayerCut.lowerLayer, replaceAt,
      canonicalRowVertex, BoundedCompositionLayer.coordinate,
      rowLower, rowUpper, columnLower, capacity,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate, hindex] at heq hlower hupper
  all_goals omega

private def DirectSaturationCell.sourceLowerTerminal
    (cell : DirectSaturationCell) (c b d residualRank : Nat) : Vertex :=
  match cell with
  | .zeroZeroA => [c, 1, residualRank - 1]
  | .zeroZeroB => [c, 2, residualRank - 2]
  | .zeroZeroC | .zeroZeroD => [0, 1, residualRank]
  | .oneOneA => [c, residualRank - 1, 1]
  | .oneOneB | .oneOneC => [0, residualRank, 1]
  | .oneOneD => [c, residualRank - 2, 2]
  | .oneZeroA | .oneZeroB => [c, b, d - 1]
  | .oneZeroC | .oneZeroD => [c, b - 1, d]
  | .zeroOneA => [0, 2, 1]
  | .zeroOneB => [0, 1, 2]
  | .zeroOneC => [0, 3, 1]
  | .zeroOneD => [0, 1, 3]

private def DirectSaturationCell.sourceUpperTerminal
    (cell : DirectSaturationCell) (c b d residualRank : Nat) : Vertex :=
  match cell with
  | .zeroZeroA => [c + 1, 0, residualRank - 1]
  | .zeroZeroB => [c + 2, 1, residualRank - 3]
  | .zeroZeroC => [3, 1, residualRank - 3]
  | .zeroZeroD => [3, 0, residualRank - 2]
  | .oneOneA => [c + 1, residualRank - 1, 0]
  | .oneOneB => [3, residualRank - 3, 1]
  | .oneOneC => [3, residualRank - 2, 0]
  | .oneOneD => [c + 2, residualRank - 3, 1]
  | .oneZeroA => [c + 2, b - 2, d - 1]
  | .oneZeroB => [c + 2, b - 1, d - 2]
  | .oneZeroC => [c + 2, b - 1, d - 2]
  | .oneZeroD => [c + 2, b - 2, d - 1]
  | .zeroOneA => [2, 0, 1]
  | .zeroOneB => [2, 1, 0]
  | .zeroOneC => [3, 1, 0]
  | .zeroOneD => [3, 0, 1]

private theorem directRepresentative_lowerColumn_nonnegative
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal) :
    (directValueFiveRepresentative c delta b d residualRank).columnLower
        .view012 c ≤
      (directValueFiveRepresentative c delta b d residualRank).coordinate
        lowerTerminal 1 := by
  let layer := directValueFiveRepresentative c delta b d residualRank
  have hz :=
    coordinate_le_capacity_of_isVertex_of_dimension_three layer
      lowerTerminal 2 (by
        simp [layer, directValueFiveRepresentative, dimension])
      (by omega) hextremal.1.1.1.1
  have hsum := (isVertex_iff_forall₂ layer lowerTerminal).1
    hextremal.1.1.1.1 |>.2
  have hside : layer.coordinate lowerTerminal 0 ≤ c := by
    simpa [directValueFiveRepresentativeCut] using
      hextremal.1.1.1.2
  rcases List.length_eq_three.mp
      ((layer.isVertex_length lowerTerminal hextremal.1.1.1.1).trans
        (by simp [layer, directValueFiveRepresentative, dimension])) with
    ⟨x, y, z, hword⟩
  rw [hword] at hz hsum hside ⊢
  simp [layer, directValueFiveRepresentative,
    BoundedCompositionLayer.coordinate, capacity,
    draftRepresentative_columnLower_view012] at hz hsum hside ⊢
  omega

set_option maxHeartbeats 2000000 in
private theorem directRepresentative_sourceTerminals_of_match
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (cell : DirectSaturationCell)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal)
    (hregime :
      DirectSourceRegimeFacts ell rho
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 c)
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 (c + 1))
        b d residualRank)
    (hsource :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceStateMatches cut lowerTerminal upperTerminal
        ell rho state)
    (hcell :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceCellMatchData state cell)
    (hcapacity :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      cell.sourceCapacityB state = true) :
    lowerTerminal =
        cell.sourceLowerTerminal c b d residualRank ∧
      upperTerminal =
        cell.sourceUpperTerminal c b d residualRank := by
  dsimp only at hsource hcell hcapacity
  let layer := directValueFiveRepresentative c delta b d residualRank
  have hlowerVertex := hextremal.1.1.1.1
  have hupperVertex := hextremal.1.1.2.1
  have hlowerLength :
      lowerTerminal.length = 3 := by
    simpa [layer, directValueFiveRepresentative, dimension] using
      layer.isVertex_length lowerTerminal hlowerVertex
  have hupperLength :
      upperTerminal.length = 3 := by
    simpa [layer, directValueFiveRepresentative, dimension] using
      layer.isVertex_length upperTerminal hupperVertex
  rcases List.length_eq_three.mp hlowerLength with ⟨x, y, z, hlower⟩
  rcases List.length_eq_three.mp hupperLength with ⟨u, v, w, hupper⟩
  subst lowerTerminal
  subst upperTerminal
  have hlowerNonnegative :=
    directRepresentative_lowerColumn_nonnegative c delta b d residualRank
      [x, y, z] [u, v, w] hextremal
  have hlowerSum :=
    (isVertex_iff_forall₂ layer [x, y, z]).1 hlowerVertex |>.2
  have hupperSum :=
    (isVertex_iff_forall₂ layer [u, v, w]).1 hupperVertex |>.2
  have hlowerSide : x ≤ c := by
    simpa [directValueFiveRepresentativeCut,
      BoundedCompositionLayer.coordinate] using hextremal.1.1.1.2
  have hupperSide : c < u := by
    simpa [directValueFiveRepresentativeCut,
      BoundedCompositionLayer.coordinate] using hextremal.1.1.2.2
  have hcellLowerLength := hcell.lower_length
  have hcellUpperLength := hcell.upper_length
  have hcellLowerShift := hcell.lower_shift
  have hcellUpperShift := hcell.upper_shift
  have hcellAlpha := hcell.alpha
  have hcellLowerColumn := hcell.lower_column
  have hcellBeta := hcell.beta
  have hcellUpperColumn := hcell.upper_column
  dsimp [directSourceBoundedState] at hcellLowerLength hcellUpperLength hcellLowerShift hcellUpperShift hcellAlpha hcellLowerColumn hcellBeta hcellUpperColumn
  dsimp [directSourceBoundedState] at hcapacity
  cases cell <;> fin_cases ell <;> fin_cases rho
  all_goals
    simp [DirectSaturationCell.sourceLowerTerminal,
      DirectSaturationCell.sourceUpperTerminal,
      DirectSaturationCell.lowerLength, DirectSaturationCell.upperLength,
      DirectSaturationCell.lowerShift, DirectSaturationCell.upperShift,
      DirectSaturationCell.alpha, DirectSaturationCell.lowerColumn,
      DirectSaturationCell.beta, DirectSaturationCell.upperColumn,
      DirectSaturationCell.sourceCapacityB,
      DirectSourceRegimeFacts,
      directValueFiveRepresentativeCut,
      directValueFiveRepresentative, BoundedCompositionLayer.coordinate,
      draftRepresentative_columnLower_view012, layer] at hcellLowerLength hcellUpperLength hcellLowerShift hcellUpperShift hcellAlpha hcellLowerColumn hcellBeta hcellUpperColumn hcapacity hregime hlowerNonnegative hlowerSum hupperSum hlowerSide hupperSide
  all_goals
    simp [DirectSaturationCell.sourceLowerTerminal,
      DirectSaturationCell.sourceUpperTerminal]
  all_goals omega

private def DirectSaturationCell.sourceParameterFacts
    (cell : DirectSaturationCell)
    (c delta b d residualRank : Nat) : Prop :=
  match cell with
  | .zeroZeroA => b = 1 ∧ 2 ≤ residualRank ∧ residualRank ≤ d
  | .zeroZeroB => b = 2 ∧ residualRank = 3 ∧ 3 ≤ d ∧ 2 ≤ delta
  | .zeroZeroC =>
      c = 1 ∧ delta = 1 ∧ b = 2 ∧
        4 ≤ residualRank ∧ residualRank + 1 ≤ d
  | .zeroZeroD =>
      c = 1 ∧ b = 2 ∧ 3 ≤ residualRank ∧
        residualRank + 1 ≤ d ∧ 2 ≤ delta
  | .oneOneA => d = 1 ∧ 2 ≤ residualRank ∧ residualRank ≤ b
  | .oneOneB =>
      c = 1 ∧ delta = 1 ∧ d = 2 ∧
        4 ≤ residualRank ∧ residualRank + 1 ≤ b
  | .oneOneC =>
      c = 1 ∧ d = 2 ∧ 3 ≤ residualRank ∧
        residualRank + 1 ≤ b ∧ 2 ≤ delta
  | .oneOneD => d = 2 ∧ residualRank = 3 ∧ 3 ≤ b ∧ 2 ≤ delta
  | .oneZeroA =>
      delta = 1 ∧ 3 ≤ b ∧ 2 ≤ d ∧ residualRank = b + d - 1
  | .oneZeroB =>
      2 ≤ b ∧ 2 ≤ d ∧ residualRank = b + d - 1 ∧ 2 ≤ delta
  | .oneZeroC =>
      delta = 1 ∧ 2 ≤ b ∧ 3 ≤ d ∧ residualRank = b + d - 1
  | .oneZeroD =>
      2 ≤ b ∧ 2 ≤ d ∧ residualRank = b + d - 1 ∧ 2 ≤ delta
  | .zeroOneA => c = 1 ∧ residualRank = 2 ∧ 3 ≤ b ∧ 2 ≤ d
  | .zeroOneB => c = 1 ∧ residualRank = 2 ∧ 2 ≤ b ∧ 3 ≤ d
  | .zeroOneC =>
      c = 1 ∧ residualRank = 3 ∧ 4 ≤ b ∧ 3 ≤ d ∧ 2 ≤ delta
  | .zeroOneD =>
      c = 1 ∧ residualRank = 3 ∧ 3 ≤ b ∧ 4 ≤ d ∧ 2 ≤ delta

private theorem directRepresentative_lowerCorridor_of_cellReason
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (cell : DirectSaturationCell)
    (hsource :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceStateMatches cut lowerTerminal upperTerminal
        ell rho state)
    (hwords :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      state.lowerWord.reasons = cell.lowerInterfaceReasons)
    (hcell :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceCellMatchData state cell)
    (index : Fin cell.lowerLength)
    (hreason : cell.lowerInterfaceReasons[index.val]? = some .corridor) :
    let layer := directValueFiveRepresentative c delta b d residualRank
    let cut := directValueFiveRepresentativeCut c delta b d residualRank
    ∃ sourceIndex : Fin (layer.rowLength .view012 c),
      sourceIndex.val = index.val ∧
        cut.lowerLayer.Corridor lowerTerminal
          (layer.canonicalRowVertex c sourceIndex) := by
  dsimp only at hsource hwords hcell ⊢
  let layer := directValueFiveRepresentative c delta b d residualRank
  let cut := directValueFiveRepresentativeCut c delta b d residualRank
  let state :=
    directSourceBoundedState layer cut lowerTerminal upperTerminal
      ell rho c delta b d residualRank lowerWord upperWord
  have hlength : layer.rowLength .view012 c = cell.lowerLength := by
    simpa [state, directSourceBoundedState, layer, cut,
      directValueFiveRepresentativeCut] using hcell.lower_length
  let sourceIndex : Fin (layer.rowLength .view012 c) :=
    ⟨index.val, by rw [hlength]; exact index.isLt⟩
  have hreasons :
      directLowerInterfaceReasonWord layer cut lowerTerminal =
        cell.lowerInterfaceReasons :=
    hsource.lower_word.symm.trans hwords
  have hcellLength :
      cell.lowerInterfaceReasons.length = cell.lowerLength := by
    cases cell <;> rfl
  have hcellBound : index.val < cell.lowerInterfaceReasons.length := by
    rw [hcellLength]
    exact index.isLt
  have hcellReason :
      cell.lowerInterfaceReasons[index.val] = .corridor := by
    rw [List.getElem?_eq_getElem hcellBound] at hreason
    simpa using hreason
  have hactualBound :
      index.val <
        (directLowerInterfaceReasonWord layer cut lowerTerminal).length := by
    simp [directLowerInterfaceReasonWord, cut,
      directValueFiveRepresentativeCut, hlength, index.isLt]
  have hgetOpt :=
    congrArg (fun reasons => reasons[index.val]?) hreasons
  rw [List.getElem?_eq_getElem hactualBound,
    List.getElem?_eq_getElem hcellBound] at hgetOpt
  have hget :
      (directLowerInterfaceReasonWord layer cut lowerTerminal
        )[index.val]'hactualBound = .corridor := by
    exact (Option.some.inj hgetOpt).trans hcellReason
  have hreasonAt :
      appendixAReasonAt cut.lowerLayer lowerTerminal
        (layer.canonicalRowVertex c sourceIndex) = .corridor := by
    simpa [directLowerInterfaceReasonWord, sourceIndex,
      List.getElem_map, List.getElem_finRange, cut,
      directValueFiveRepresentativeCut] using hget
  refine ⟨sourceIndex, rfl, ?_⟩
  exact
    (appendixAReasonAt_eq_corridor_iff cut.lowerLayer lowerTerminal
      (layer.canonicalRowVertex c sourceIndex)).1 hreasonAt |>.2

private theorem directRepresentative_lowerAllowed_of_cellCorridor
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (cell : DirectSaturationCell)
    (hpositive :
      (directValueFiveRepresentative c delta b d residualRank

        ).PositiveCapacities)
    (hproper :
      (directValueFiveRepresentative c delta b d residualRank).ProperRank)
    (hc : 1 ≤ c)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal)
    (hregime :
      DirectSourceRegimeFacts ell rho
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 c)
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 (c + 1))
        b d residualRank)
    (hsource :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceStateMatches cut lowerTerminal upperTerminal
        ell rho state)
    (hwords :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      state.lowerWord.reasons = cell.lowerInterfaceReasons)
    (hcell :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceCellMatchData state cell)
    (index : Fin cell.lowerLength)
    (hreason : cell.lowerInterfaceReasons[index.val]? = some .corridor) :
    let layer := directValueFiveRepresentative c delta b d residualRank
    let cut := directValueFiveRepresentativeCut c delta b d residualRank
    let state :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord upperWord
    directBoundedLowerCorridorAllowed state index.val = true := by
  dsimp only at hsource hwords hcell ⊢
  let layer := directValueFiveRepresentative c delta b d residualRank
  let cut := directValueFiveRepresentativeCut c delta b d residualRank
  obtain ⟨sourceIndex, hindex, hcorridor⟩ :=
    directRepresentative_lowerCorridor_of_cellReason c delta b d
      residualRank lowerTerminal upperTerminal ell rho lowerWord upperWord
      cell hsource hwords hcell index hreason
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hcoordinate : cut.coordinate = 0 := by
    simp [cut, directValueFiveRepresentativeCut]
  have hrowBounds :=
    directDisplayedRailRowBounds layer cut lowerTerminal upperTerminal
      hdimension hcoordinate hextremal.1.1
  have hhalf :=
    lowerLayer_positive_proper_effective_of_t0_lt_cut layer cut hpositive
      hproper hdimension hextremal.1.2.1
  have hdata :=
    directLowerCanonicalInterface_halfData layer cut sourceIndex hdimension
      hcoordinate hrowBounds.1 hrowBounds.2
  have hallowed :=
    directBoundedLowerCorridorAllowed_of_source c delta b d residualRank
      ell rho lowerTerminal upperTerminal lowerWord upperWord hc sourceIndex
      hregime hhalf.1 hhalf.2.1 hdata.2.1 hcorridor
  simpa [hindex] using hallowed

private theorem directRepresentative_upperReason_of_cellReason
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (cell : DirectSaturationCell)
    (hsource :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceStateMatches cut lowerTerminal upperTerminal
        ell rho state)
    (hwords :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      state.upperWord.reasons = cell.upperInterfaceReasons)
    (hcell :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceCellMatchData state cell)
    (reason : AppendixAReason)
    (index : Fin cell.upperLength)
    (hreason : cell.upperInterfaceReasons[index.val]? = some reason) :
    let layer := directValueFiveRepresentative c delta b d residualRank
    let cut := directValueFiveRepresentativeCut c delta b d residualRank
    ∃ sourceIndex : Fin (layer.rowLength .view012 (c + 1)),
      sourceIndex.val = index.val ∧
        appendixAReasonAt cut.upperLayer
          (cut.translateUpper
            (layer.canonicalRowVertex (c + 1) sourceIndex))
          (cut.translateUpper upperTerminal) = reason := by
  dsimp only at hsource hwords hcell ⊢
  let layer := directValueFiveRepresentative c delta b d residualRank
  let cut := directValueFiveRepresentativeCut c delta b d residualRank
  let state :=
    directSourceBoundedState layer cut lowerTerminal upperTerminal
      ell rho c delta b d residualRank lowerWord upperWord
  have hlength : layer.rowLength .view012 (c + 1) = cell.upperLength := by
    simpa [state, directSourceBoundedState, layer, cut,
      directValueFiveRepresentativeCut] using hcell.upper_length
  let sourceIndex : Fin (layer.rowLength .view012 (c + 1)) :=
    ⟨index.val, by rw [hlength]; exact index.isLt⟩
  have hreasons :
      directUpperInterfaceReasonWord layer cut upperTerminal =
        cell.upperInterfaceReasons :=
    hsource.upper_word.symm.trans hwords
  have hcellLength :
      cell.upperInterfaceReasons.length = cell.upperLength := by
    cases cell <;> rfl
  have hcellBound : index.val < cell.upperInterfaceReasons.length := by
    rw [hcellLength]
    exact index.isLt
  have hcellReason :
      cell.upperInterfaceReasons[index.val] = reason := by
    rw [List.getElem?_eq_getElem hcellBound] at hreason
    simpa using hreason
  have hactualBound :
      index.val <
        (directUpperInterfaceReasonWord layer cut upperTerminal).length := by
    simp [directUpperInterfaceReasonWord, cut,
      directValueFiveRepresentativeCut, hlength, index.isLt]
  have hgetOpt :=
    congrArg (fun reasons => reasons[index.val]?) hreasons
  rw [List.getElem?_eq_getElem hactualBound,
    List.getElem?_eq_getElem hcellBound] at hgetOpt
  have hget :
      (directUpperInterfaceReasonWord layer cut upperTerminal
        )[index.val]'hactualBound = reason := by
    exact (Option.some.inj hgetOpt).trans hcellReason
  have hreasonAt :
      appendixAReasonAt cut.upperLayer
          (cut.translateUpper
            (layer.canonicalRowVertex (c + 1) sourceIndex))
          (cut.translateUpper upperTerminal) = reason := by
    simpa [directUpperInterfaceReasonWord, sourceIndex,
      List.getElem_map, List.getElem_finRange, cut,
      directValueFiveRepresentativeCut] using hget
  exact ⟨sourceIndex, rfl, hreasonAt⟩

private theorem directRepresentative_upperAllowed_of_cellCorridor
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (cell : DirectSaturationCell)
    (hpositive :
      (directValueFiveRepresentative c delta b d residualRank
        ).PositiveCapacities)
    (hproper :
      (directValueFiveRepresentative c delta b d residualRank).ProperRank)
    (hdelta : 1 ≤ delta)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal)
    (hregime :
      DirectSourceRegimeFacts ell rho
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 c)
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 (c + 1))
        b d residualRank)
    (hsource :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceStateMatches cut lowerTerminal upperTerminal
        ell rho state)
    (hwords :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      state.upperWord.reasons = cell.upperInterfaceReasons)
    (hcell :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceCellMatchData state cell)
    (index : Fin cell.upperLength)
    (hreason : cell.upperInterfaceReasons[index.val]? = some .corridor) :
    let layer := directValueFiveRepresentative c delta b d residualRank
    let cut := directValueFiveRepresentativeCut c delta b d residualRank
    let state :=
      directSourceBoundedState layer cut lowerTerminal upperTerminal
        ell rho c delta b d residualRank lowerWord upperWord
    directBoundedUpperCorridorAllowed state index.val = true := by
  dsimp only at hsource hwords hcell ⊢
  let layer := directValueFiveRepresentative c delta b d residualRank
  let cut := directValueFiveRepresentativeCut c delta b d residualRank
  obtain ⟨sourceIndex, hindex, hreasonAt⟩ :=
    directRepresentative_upperReason_of_cellReason c delta b d
      residualRank lowerTerminal upperTerminal ell rho lowerWord upperWord
      cell hsource hwords hcell .corridor index hreason
  have hcorridor :=
    (appendixAReasonAt_eq_corridor_iff
      (directValueFiveRepresentativeCut c delta b d residualRank).upperLayer
      ((directValueFiveRepresentativeCut c delta b d residualRank
        ).translateUpper
        ((directValueFiveRepresentative c delta b d residualRank
          ).canonicalRowVertex (c + 1) sourceIndex))
      ((directValueFiveRepresentativeCut c delta b d residualRank
        ).translateUpper upperTerminal)).1 hreasonAt |>.2
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hcoordinate : cut.coordinate = 0 := by
    simp [cut, directValueFiveRepresentativeCut]
  have hrowBounds :=
    directDisplayedRailRowBounds layer cut lowerTerminal upperTerminal
      hdimension hcoordinate hextremal.1.1
  have hhalf :=
    upperLayer_positive_proper_effective_of_cut_succ_lt_t1 layer cut
      hpositive hproper hdimension hextremal.1.2.2
  let parentInterface :=
    layer.canonicalRowVertex (c + 1) sourceIndex
  have hparentVertex : layer.IsVertex parentInterface :=
    canonicalRowVertex_isVertex layer (c + 1) sourceIndex hdimension
      (by
        have := hrowBounds.1
        simpa [cut, directValueFiveRepresentativeCut] using
          this.trans (Nat.le_succ c))
      (by
        simpa [cut, directValueFiveRepresentativeCut] using hrowBounds.2)
  have hparentLength :=
    layer.isVertex_length parentInterface hparentVertex
  have hinterfaceZero :
      cut.upperLayer.coordinate
          (cut.translateUpper parentInterface) 0 = 0 := by
    change layer.coordinate (cut.translateUpper parentInterface) 0 = 0
    have hself :=
      cut.translateUpper_coordinate_self parentInterface hparentLength
    rw [hcoordinate] at hself
    change layer.coordinate (cut.translateUpper parentInterface) 0 =
      layer.coordinate parentInterface 0 - cut.cut - 1 at hself
    have hparentCoordinate :
        layer.coordinate parentInterface 0 = cut.cut + 1 := by
      simp [parentInterface, cut, directValueFiveRepresentativeCut]
    omega
  have hdata :=
    directUpperCanonicalInterface_halfData layer cut sourceIndex hdimension
      hcoordinate hrowBounds.1 hrowBounds.2
  have hallowed :=
    directBoundedUpperCorridorAllowed_of_source c delta b d residualRank
      ell rho lowerTerminal upperTerminal lowerWord upperWord hdelta
      sourceIndex hregime hextremal.1.1.2.1 hhalf.1 hhalf.2.1
      hinterfaceZero hdata.2.1 hcorridor
  simpa [hindex] using hallowed

private theorem directRepresentative_upperCorridorCore_false_of_cellSmall
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (cell : DirectSaturationCell)
    (hpositive :
      (directValueFiveRepresentative c delta b d residualRank
        ).PositiveCapacities)
    (hproper :
      (directValueFiveRepresentative c delta b d residualRank).ProperRank)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal)
    (hsource :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceStateMatches cut lowerTerminal upperTerminal
        ell rho state)
    (hwords :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      state.upperWord.reasons = cell.upperInterfaceReasons)
    (hcell :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceCellMatchData state cell)
    (index : Fin cell.upperLength)
    (hreason :
      cell.upperInterfaceReasons[index.val]? = some .smallFactor) :
    let layer := directValueFiveRepresentative c delta b d residualRank
    let cut := directValueFiveRepresentativeCut c delta b d residualRank
      ∃ sourceIndex : Fin (layer.rowLength .view012 (c + 1)),
      sourceIndex.val = index.val ∧
        valueFiveCorridorCoreB cut.upperLayer
          (cut.translateUpper
            (layer.canonicalRowVertex (c + 1) sourceIndex))
          (cut.translateUpper upperTerminal) = false ∧
        directSmallFactorDisplacementAllowed cut.upperLayer
          (cut.translateUpper
            (layer.canonicalRowVertex (c + 1) sourceIndex))
          (cut.translateUpper upperTerminal) = true ∧
        cut.upperLayer.SmallFactorStar
          (cut.translateUpper
            (layer.canonicalRowVertex (c + 1) sourceIndex))
          (cut.translateUpper upperTerminal) := by
  dsimp only at hsource hwords hcell ⊢
  let layer := directValueFiveRepresentative c delta b d residualRank
  let cut := directValueFiveRepresentativeCut c delta b d residualRank
  obtain ⟨sourceIndex, hindex, hreasonAt⟩ :=
    directRepresentative_upperReason_of_cellReason c delta b d
      residualRank lowerTerminal upperTerminal ell rho lowerWord upperWord
      cell hsource hwords hcell .smallFactor index hreason
  have hsmallData :=
    (appendixAReasonAt_eq_smallFactor_iff _ _ _).1 hreasonAt
  have hnotCorridor :
      ¬ cut.upperLayer.Corridor
        (cut.translateUpper
          (layer.canonicalRowVertex (c + 1) sourceIndex))
        (cut.translateUpper upperTerminal) :=
    hsmallData.2.1
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hinterfaceParent :
      layer.IsVertex (layer.canonicalRowVertex (c + 1) sourceIndex) :=
    canonicalRowVertex_isVertex layer (c + 1) sourceIndex hdimension
      (by
        have hrowBounds :=
          directDisplayedRailRowBounds layer cut lowerTerminal upperTerminal
            hdimension (by simp [cut, directValueFiveRepresentativeCut])
            hextremal.1.1
        simpa [cut, directValueFiveRepresentativeCut] using
          hrowBounds.1.trans (Nat.le_succ c))
      (by
        have hrowBounds :=
          directDisplayedRailRowBounds layer cut lowerTerminal upperTerminal
            hdimension (by simp [cut, directValueFiveRepresentativeCut])
            hextremal.1.1
        simpa [cut, directValueFiveRepresentativeCut] using hrowBounds.2)
  have hinterfaceHalf :
      cut.upperLayer.IsVertex
        (cut.translateUpper
          (layer.canonicalRowVertex (c + 1) sourceIndex)) :=
    cut.upperLayer_isVertex_translateUpper _ ⟨hinterfaceParent, by
      change c <
        layer.coordinate (layer.canonicalRowVertex (c + 1) sourceIndex) 0
      rw [coordinate_canonicalRowVertex_zero]
      omega⟩
  have hterminalHalf :
      cut.upperLayer.IsVertex (cut.translateUpper upperTerminal) :=
    cut.upperLayer_isVertex_translateUpper upperTerminal hextremal.1.1.2
  have hcoreFalse :
      valueFiveCorridorCoreB cut.upperLayer
        (cut.translateUpper
          (layer.canonicalRowVertex (c + 1) sourceIndex))
        (cut.translateUpper upperTerminal) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hcore
    apply hnotCorridor
    exact
      (valueFiveCorridorCoreB_eq_true_iff cut.upperLayer _ _
        (cut.upperLayer_dimension.trans hdimension)
        hinterfaceHalf hterminalHalf).1 hcore
  have hhalf :=
    upperLayer_positive_proper_effective_of_cut_succ_lt_t1 layer cut
      hpositive hproper hdimension hextremal.1.2.2
  have hdisplacement :=
    directSmallFactorStar_displacement cut.upperLayer
      (cut.translateUpper
        (layer.canonicalRowVertex (c + 1) sourceIndex))
      (cut.translateUpper upperTerminal)
      hhalf.1 hhalf.2.1 (cut.upperLayer_dimension.trans hdimension)
      hinterfaceHalf hterminalHalf hsmallData.2.2
  exact ⟨sourceIndex, hindex, hcoreFalse, hdisplacement, hsmallData.2.2⟩

private def DirectSaturationCell.sourceExtraParameterFacts
    (cell : DirectSaturationCell) (b d : Nat) : Prop :=
  match cell with
  | .zeroOneA => 3 ≤ b
  | .zeroOneC => 4 ≤ b ∧ 3 ≤ d
  | _ => True


set_option maxHeartbeats 2000000 in
private theorem directRepresentative_sourceExtraParameterFacts_of_match
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (cell : DirectSaturationCell)
    (hpositive :
      (directValueFiveRepresentative c delta b d residualRank
        ).PositiveCapacities)
    (hproper :
      (directValueFiveRepresentative c delta b d residualRank).ProperRank)
    (hc : 1 ≤ c) (hresidual : 2 ≤ residualRank)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal)
    (hregime :
      DirectSourceRegimeFacts ell rho
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 c)
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 (c + 1))
        b d residualRank)
    (hsource :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceStateMatches cut lowerTerminal upperTerminal
        ell rho state)
    (hcell :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceCellMatchData state cell)
    (hcapacity :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      cell.sourceCapacityB state = true)
    (hwords :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      state.lowerWord.reasons = cell.lowerInterfaceReasons ∧
        state.upperWord.reasons = cell.upperInterfaceReasons) :
    cell.sourceExtraParameterFacts b d := by
  have hterm :=
    directRepresentative_sourceTerminals_of_match c delta b d residualRank
      lowerTerminal upperTerminal ell rho lowerWord upperWord cell
      hextremal hregime hsource hcell hcapacity
  let layer := directValueFiveRepresentative c delta b d residualRank
  have hlowerSum :=
    (isVertex_iff_forall₂ layer lowerTerminal).1 hextremal.1.1.1.1 |>.2
  rw [hterm.1] at hlowerSum
  dsimp only at hsource hcell hcapacity hwords
  cases cell
  all_goals
    simp [DirectSaturationCell.sourceExtraParameterFacts]
  case zeroOneA =>
    have hcOne : c = 1 := by
      have := hcapacity
      simp [DirectSaturationCell.sourceCapacityB,
        directSourceBoundedState, layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate] at this
      omega
    have hresidualTwo : residualRank = 2 := by
      simp [DirectSaturationCell.sourceLowerTerminal, layer,
        directValueFiveRepresentative, BoundedCompositionLayer.coordinate]
        at hlowerSum
      omega
    obtain ⟨sourceIndex, hindex, hcorridor⟩ :=
      directRepresentative_lowerCorridor_of_cellReason c delta b d
        residualRank lowerTerminal upperTerminal ell rho lowerWord upperWord
        .zeroOneA hsource hwords.1 hcell ⟨2, by decide⟩ (by decide)
    subst c
    subst residualRank
    rw [hterm.1] at hcorridor
    exact directZeroOneA_sourceCorridor_b_ge_three delta b d sourceIndex
      hindex (by simpa [DirectSaturationCell.sourceLowerTerminal] using hcorridor)
  case zeroOneC =>
    have hcOne : c = 1 := by
      have := hcapacity
      simp [DirectSaturationCell.sourceCapacityB,
        directSourceBoundedState, layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate] at this
      omega
    have hresidualThree : residualRank = 3 := by
      simp [DirectSaturationCell.sourceLowerTerminal, layer,
        directValueFiveRepresentative, BoundedCompositionLayer.coordinate]
        at hlowerSum
      omega
    obtain ⟨lowerIndex, hlowerIndex, hlowerCorridor⟩ :=
      directRepresentative_lowerCorridor_of_cellReason c delta b d
        residualRank lowerTerminal upperTerminal ell rho lowerWord upperWord
        .zeroOneC hsource hwords.1 hcell ⟨3, by decide⟩ (by decide)
    have hcellLowerLength := hcell.lower_length
    dsimp [directSourceBoundedState] at hcellLowerLength
    subst c
    subst residualRank
    rw [hterm.1] at hlowerCorridor
    have hbFour :=
      directZeroOneC_sourceCorridor_b_ge_four delta b d lowerIndex
        hlowerIndex (by
          simpa [DirectSaturationCell.sourceLowerTerminal] using
            hlowerCorridor)
    have hdThree : 3 ≤ d := by
      simp [directValueFiveRepresentativeCut, directValueFiveRepresentative,
        DirectSaturationCell.lowerLength, rowLength, rowLower, rowUpper,
        columnLower, columnUpper, totalCapacity, capacity,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate, Nat.min_def] at hcellLowerLength
      split_ifs at hcellLowerLength <;> omega
    constructor
    · exact hbFour
    · exact hdThree

set_option maxHeartbeats 2000000 in
private theorem directRepresentative_sourceParameterFacts_of_match
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (cell : DirectSaturationCell)
    (hpositive :
      (directValueFiveRepresentative c delta b d residualRank
        ).PositiveCapacities)
    (hproper :
      (directValueFiveRepresentative c delta b d residualRank).ProperRank)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta)
    (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hresidual : 2 ≤ residualRank ∧ residualRank < b + d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal)
    (hregime :
      DirectSourceRegimeFacts ell rho
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 c)
        ((directValueFiveRepresentative c delta b d residualRank
          ).rowLength .view012 (c + 1))
        b d residualRank)
    (hsource :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceStateMatches cut lowerTerminal upperTerminal
        ell rho state)
    (hcell :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceCellMatchData state cell)
    (hcapacity :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      cell.sourceCapacityB state = true)
    (hwords :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      state.lowerWord.reasons = cell.lowerInterfaceReasons ∧
        state.upperWord.reasons = cell.upperInterfaceReasons) :
    cell.sourceParameterFacts c delta b d residualRank := by
  have hterm :=
    directRepresentative_sourceTerminals_of_match c delta b d residualRank
      lowerTerminal upperTerminal ell rho lowerWord upperWord cell
      hextremal hregime hsource hcell hcapacity
  let layer := directValueFiveRepresentative c delta b d residualRank
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hlowerTwo :=
    coordinate_le_capacity_of_isVertex_of_dimension_three layer
      lowerTerminal 2 hdimension (by omega) hextremal.1.1.1.1
  have hupperTwo :=
    coordinate_le_capacity_of_isVertex_of_dimension_three layer
      upperTerminal 2 hdimension (by omega) hextremal.1.1.2.1
  have hlowerSum :=
    (isVertex_iff_forall₂ layer lowerTerminal).1 hextremal.1.1.1.1 |>.2
  rw [hterm.1] at hlowerTwo
  rw [hterm.2] at hupperTwo
  rw [hterm.1] at hlowerSum
  dsimp only at hsource hcell hcapacity hwords
  have hLowerAllowed :=
    directRepresentative_lowerAllowed_of_cellCorridor c delta b d
      residualRank lowerTerminal upperTerminal ell rho lowerWord upperWord
      cell hpositive hproper hc hextremal hregime hsource hwords.1 hcell
  have hUpperAllowed :=
    directRepresentative_upperAllowed_of_cellCorridor c delta b d
      residualRank lowerTerminal upperTerminal ell rho lowerWord upperWord
      cell hpositive hproper hdelta hextremal hregime hsource hwords.2 hcell
  have hExtra :=
    directRepresentative_sourceExtraParameterFacts_of_match c delta b d
      residualRank lowerTerminal upperTerminal ell rho lowerWord upperWord
      cell hpositive hproper hc hresidual.1 hextremal hregime hsource hcell
      hcapacity hwords
  have hcellData := hcell
  have hcellLowerLength := hcell.lower_length
  have hcellUpperLength := hcell.upper_length
  have hcellLowerShift := hcell.lower_shift
  have hcellUpperShift := hcell.upper_shift
  dsimp [directSourceBoundedState] at hcellLowerLength hcellUpperLength hcellLowerShift hcellUpperShift
  dsimp [directSourceBoundedState] at hcapacity
  cases cell <;> fin_cases ell <;> fin_cases rho
  all_goals
    try
      have hlower0 :=
        hLowerAllowed ⟨0, by decide⟩ (by decide)
      rw [hterm.1] at hlower0
      simp [directBoundedLowerCorridorAllowed, directSourceBoundedState,
        directSourceFirstSlack, directSourceSecondSlack,
        directBoundedMagnitude_value,
        DirectSaturationCell.sourceLowerTerminal,
        directValueFiveRepresentativeCut, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate,
        draftRepresentative_columnLower_view012] at hlower0
  all_goals
    try
      have hlower1 :=
        hLowerAllowed ⟨1, by decide⟩ (by decide)
      rw [hterm.1] at hlower1
      simp [directBoundedLowerCorridorAllowed, directSourceBoundedState,
        directSourceFirstSlack, directSourceSecondSlack,
        directBoundedMagnitude_value,
        DirectSaturationCell.sourceLowerTerminal,
        directValueFiveRepresentativeCut, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate,
        draftRepresentative_columnLower_view012] at hlower1
  all_goals
    try
      have hlower2 :=
        hLowerAllowed ⟨2, by decide⟩ (by decide)
      rw [hterm.1] at hlower2
      simp [directBoundedLowerCorridorAllowed, directSourceBoundedState,
        directSourceFirstSlack, directSourceSecondSlack,
        directBoundedMagnitude_value,
        DirectSaturationCell.sourceLowerTerminal,
        directValueFiveRepresentativeCut, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate,
        draftRepresentative_columnLower_view012] at hlower2
  all_goals
    try
      have hlower3 :=
        hLowerAllowed ⟨3, by decide⟩ (by decide)
      rw [hterm.1] at hlower3
      simp [directBoundedLowerCorridorAllowed, directSourceBoundedState,
        directSourceFirstSlack, directSourceSecondSlack,
        directBoundedMagnitude_value,
        DirectSaturationCell.sourceLowerTerminal,
        directValueFiveRepresentativeCut, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate,
        draftRepresentative_columnLower_view012] at hlower3
  all_goals
    try
      have hupper0 :=
        hUpperAllowed ⟨0, by decide⟩ (by decide)
      rw [hterm.2] at hupper0
      simp [directBoundedUpperCorridorAllowed, directSourceBoundedState,
        directSourceFirstSlack, directSourceSecondSlack,
        directBoundedMagnitude_value,
        DirectSaturationCell.sourceUpperTerminal,
        directValueFiveRepresentativeCut, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate,
        draftRepresentative_columnLower_view012] at hupper0
  all_goals
    try
      have hupper1 :=
        hUpperAllowed ⟨1, by decide⟩ (by decide)
      rw [hterm.2] at hupper1
      simp [directBoundedUpperCorridorAllowed, directSourceBoundedState,
        directSourceFirstSlack, directSourceSecondSlack,
        directBoundedMagnitude_value,
        DirectSaturationCell.sourceUpperTerminal,
        directValueFiveRepresentativeCut, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate,
        draftRepresentative_columnLower_view012] at hupper1
  all_goals
    try
      have hupper2 :=
        hUpperAllowed ⟨2, by decide⟩ (by decide)
      rw [hterm.2] at hupper2
      simp [directBoundedUpperCorridorAllowed, directSourceBoundedState,
        directSourceFirstSlack, directSourceSecondSlack,
        directBoundedMagnitude_value,
        DirectSaturationCell.sourceUpperTerminal,
        directValueFiveRepresentativeCut, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate,
        draftRepresentative_columnLower_view012] at hupper2
  all_goals
    simp [DirectSaturationCell.sourceParameterFacts,
      DirectSaturationCell.sourceLowerTerminal,
      DirectSaturationCell.sourceUpperTerminal,
      DirectSaturationCell.lowerLength, DirectSaturationCell.upperLength,
      DirectSaturationCell.lowerShift, DirectSaturationCell.upperShift,
      DirectSaturationCell.sourceCapacityB, DirectSourceRegimeFacts,
      directValueFiveRepresentativeCut, directValueFiveRepresentative,
      DirectSaturationCell.sourceExtraParameterFacts,
      BoundedCompositionLayer.coordinate, capacity, layer] at hcellLowerLength hcellUpperLength hcellLowerShift hcellUpperShift hcapacity hregime hExtra hlowerTwo hupperTwo hlowerSum ⊢
  all_goals first | omega | trace_state

private theorem directOneZero_upperInterfaceReasonWord_formula
    (c delta b d : Nat) (upperTerminal : Vertex)
    (hb : 2 ≤ b) (hd : 2 ≤ d) :
    let layer := directValueFiveRepresentative c delta b d (b + d - 1)
    let cut := directValueFiveRepresentativeCut c delta b d (b + d - 1)
    directUpperInterfaceReasonWord layer cut upperTerminal =
      [appendixAReasonAt cut.upperLayer
          (cut.translateUpper [c + 1, b - 2, d])
          (cut.translateUpper upperTerminal),
        appendixAReasonAt cut.upperLayer
          (cut.translateUpper [c + 1, b - 1, d - 1])
          (cut.translateUpper upperTerminal),
        appendixAReasonAt cut.upperLayer
          (cut.translateUpper [c + 1, b, d - 2])
          (cut.translateUpper upperTerminal)] := by
  classical
  dsimp only
  let layer := directValueFiveRepresentative c delta b d (b + d - 1)
  let cut := directValueFiveRepresentativeCut c delta b d (b + d - 1)
  have hlength : layer.rowLength .view012 (cut.cut + 1) = 3 := by
    simp [layer, cut, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, rowLength, rowLower, rowUpper,
      columnLower, columnUpper, totalCapacity, capacity,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate, Nat.min_def]
    split_ifs <;> omega
  change directUpperInterfaceReasonWord layer cut upperTerminal = _
  simp [directUpperInterfaceReasonWord, hlength, layer, cut,
    directValueFiveRepresentativeCut, directValueFiveRepresentative,
    canonicalRowVertex, draftRepresentative_columnLower_view012]
  have hlength' :
      ({ capacities := [c + 1 + delta, b, d],
          rank := c + (b + d - 1) } : BoundedCompositionLayer).rowLength
        .view012 (c + 1) = 3 := by
    simpa [layer, cut, directValueFiveRepresentativeCut,
      directValueFiveRepresentative] using hlength
  have hsecond0 :
      c + (b + d - 1) - (c + 1) - d + 0 = b - 2 := by omega
  have hthird0 :
      c + (b + d - 1) - (c + 1) -
          (c + (b + d - 1) - (c + 1) - d + 0) = d := by omega
  have hsecond1 :
      c + (b + d - 1) - (c + 1) - d + 1 = b - 1 := by omega
  have hthird1 :
      c + (b + d - 1) - (c + 1) -
          (c + (b + d - 1) - (c + 1) - d + 1) = d - 1 := by omega
  have hsecond2 :
      c + (b + d - 1) - (c + 1) - d + 2 = b := by omega
  have hthird2 :
      c + (b + d - 1) - (c + 1) -
          (c + (b + d - 1) - (c + 1) - d + 2) = d - 2 := by omega
  have hthird0' :
      c + (b + d - 1) - (c + 1) - (b - 2) = d := by omega
  have hthird1' :
      c + (b + d - 1) - (c + 1) - (b - 1) = d - 1 := by omega
  have hthird2' :
      c + (b + d - 1) - (c + 1) - b = d - 2 := by omega
  rw [hlength']
  simp [List.finRange_succ, hsecond0, hthird0, hsecond1, hthird1,
    hsecond2, hthird2, hthird0', hthird1', hthird2']

private theorem directOneZeroB_upperWord_reflected
    (c delta b d : Nat)
    (hc : 1 ≤ c) (hdelta : 2 ≤ delta) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hpositive :
      (directValueFiveRepresentative c delta b d (b + d - 1)
        ).PositiveCapacities)
    (hproper :
      (directValueFiveRepresentative c delta b d (b + d - 1)
        ).ProperRank)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d (b + d - 1))
        [c, b, d - 1] [c + 2, b - 1, d - 2])
    (hword :
      directUpperInterfaceReasonWord
          (directValueFiveRepresentative c delta b d (b + d - 1))
          (directValueFiveRepresentativeCut c delta b d (b + d - 1))
          [c + 2, b - 1, d - 2] =
        [.smallFactor, .corridor, .clear]) :
    let cut :=

      directValueFiveRepresentativeCut c delta b d (b + d - 1)
    cut.upperLayer.normalizePlanar =
        ({ capacities := [2, 2, 2], rank := 2 } :
          BoundedCompositionLayer) ∧
      cut.upperLayer.normalizePlanarWord
          (cut.translateUpper [c + 2, b - 1, d - 2]) =
        [1, 1, 0] := by
  classical
  dsimp only
  let layer := directValueFiveRepresentative c delta b d (b + d - 1)
  let cut := directValueFiveRepresentativeCut c delta b d (b + d - 1)
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hcoordinate : cut.coordinate = 0 := by
    simp [cut, directValueFiveRepresentativeCut]
  have hcut : cut.cut = c := by
    simp [cut, directValueFiveRepresentativeCut]
  change directUpperInterfaceReasonWord layer cut
      [c + 2, b - 1, d - 2] =
    [.smallFactor, .corridor, .clear] at hword
  have hrowBounds :=
    directDisplayedRailRowBounds layer cut [c, b, d - 1]
      [c + 2, b - 1, d - 2] hdimension hcoordinate hextremal.1.1
  have hupperLength :
      layer.rowLength .view012 (cut.cut + 1) = 3 := by
    rw [hcut]
    simp [layer, directValueFiveRepresentative, rowLength, rowLower,
      rowUpper, columnLower, columnUpper, totalCapacity, capacity,
      OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate, Nat.min_def]
    split_ifs <;> omega
  let upper0 : Fin (layer.rowLength .view012 (cut.cut + 1)) :=
    ⟨0, by omega⟩
  let upper1 : Fin (layer.rowLength .view012 (cut.cut + 1)) :=
    ⟨1, by omega⟩
  let upper2 : Fin (layer.rowLength .view012 (cut.cut + 1)) :=
    ⟨2, by omega⟩
  let q0 := layer.canonicalRowVertex (cut.cut + 1) upper0
  let q1 := layer.canonicalRowVertex (cut.cut + 1) upper1
  let q2 := layer.canonicalRowVertex (cut.cut + 1) upper2
  have hq0Parent : layer.IsVertex q0 :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) upper0 hdimension
      (by omega) hrowBounds.2
  have hq1Parent : layer.IsVertex q1 :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) upper1 hdimension
      (by omega) hrowBounds.2
  have hq2Parent : layer.IsVertex q2 :=
    canonicalRowVertex_isVertex layer (cut.cut + 1) upper2 hdimension
      (by omega) hrowBounds.2
  have hq0Half : cut.upperLayer.IsVertex (cut.translateUpper q0) :=
    cut.upperLayer_isVertex_translateUpper q0
      ⟨hq0Parent, by
        change cut.cut < layer.coordinate q0 cut.coordinate
        simp [cut, layer, q0, directValueFiveRepresentativeCut,
          directValueFiveRepresentative]⟩
  have hq1Half : cut.upperLayer.IsVertex (cut.translateUpper q1) :=
    cut.upperLayer_isVertex_translateUpper q1
      ⟨hq1Parent, by
        change cut.cut < layer.coordinate q1 cut.coordinate
        simp [cut, layer, q1, directValueFiveRepresentativeCut,
          directValueFiveRepresentative]⟩
  have hq2Half : cut.upperLayer.IsVertex (cut.translateUpper q2) :=
    cut.upperLayer_isVertex_translateUpper q2
      ⟨hq2Parent, by
        change cut.cut < layer.coordinate q2 cut.coordinate
        simp [cut, layer, q2, directValueFiveRepresentativeCut,
          directValueFiveRepresentative]⟩
  have hterminalHalf :
      cut.upperLayer.IsVertex
        (cut.translateUpper [c + 2, b - 1, d - 2]) :=
    cut.upperLayer_isVertex_translateUpper _ hextremal.1.1.2
  have hupperHalf :=
    upperLayer_positive_proper_effective_of_cut_succ_lt_t1
      layer cut hpositive hproper hdimension hextremal.1.2.2
  have hupperDimension : cut.upperLayer.dimension = 3 :=
    cut.upperLayer_dimension.trans hdimension
  have hqZero
      (q : Vertex) (hqParent : layer.IsVertex q)
      (index : Fin (layer.rowLength .view012 (cut.cut + 1)))
      (hq : q = layer.canonicalRowVertex (cut.cut + 1) index) :
      cut.upperLayer.coordinate (cut.translateUpper q) 0 = 0 := by
    change layer.coordinate (cut.translateUpper q) 0 = 0
    have hself := cut.translateUpper_coordinate_self q
      (layer.isVertex_length q hqParent)
    rw [hcoordinate] at hself
    rw [hself, hq, coordinate_canonicalRowVertex_zero]
    omega
  have hq0Zero := hqZero q0 hq0Parent upper0 rfl
  have hq1Zero := hqZero q1 hq1Parent upper1 rfl
  have hq2Zero := hqZero q2 hq2Parent upper2 rfl
  have hupperMinimum : cut.upperLayer.coordinateMinimum 0 = 0 := by
    have hminimum := coordinateMinimum_le_coordinate_of_isVertex
      cut.upperLayer 0 (cut.translateUpper q0) hupperDimension
      (by omega) hq0Half
    omega
  have hupperRowLength :
      cut.upperLayer.rowLength .view012 0 = 3 := by
    simp [cut, layer, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, LayerCut.upperLayer, replaceAt, rowLength,
      rowLower, rowUpper, columnLower, columnUpper, totalCapacity,
      capacity, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate, Nat.min_def]
    split_ifs <;> omega
  have hqColumn
      (q : Vertex) (hqParent : layer.IsVertex q)
      (hqZero : cut.upperLayer.coordinate (cut.translateUpper q) 0 = 0)
      (index : Fin (layer.rowLength .view012 (cut.cut + 1)))
      (hq : q = layer.canonicalRowVertex (cut.cut + 1) index) :
      (cut.upperLayer.rowPosition .view012
        (cut.translateUpper q)).column = index.val := by
    have htranslated := cut.translateUpper_coordinate_of_ne q 1 (by omega)
    have hcolumnLower :
        cut.upperLayer.columnLower .view012 0 =
          layer.columnLower .view012 (cut.cut + 1) := by
      simp only [columnLower, OrderedPlanarView.residualCoordinate]
      rw [cut.upperLayer_capacity_of_ne 2 (by omega)]
      simp [LayerCut.upperLayer]
      change layer.rank - cut.cut - 1 - layer.capacity 2 =
        layer.rank - (cut.cut + 1) - layer.capacity 2
      exact congrArg (fun value => value - layer.capacity 2)
        (Nat.sub_sub layer.rank cut.cut 1)
    change layer.coordinate (cut.translateUpper q) 1 =
      layer.coordinate q 1 at htranslated
    change cut.upperLayer.coordinate (cut.translateUpper q) 1 -
        cut.upperLayer.columnLower .view012
          (cut.upperLayer.coordinate (cut.translateUpper q) 0) =
      index.val
    rw [hqZero, hcolumnLower]
    change layer.coordinate (cut.translateUpper q) 1 -
        layer.columnLower .view012 (cut.cut + 1) = index.val
    rw [htranslated, hq]
    simp [canonicalRowVertex]
  have hq0Column := hqColumn q0 hq0Parent hq0Zero upper0 rfl
  have hq1Column := hqColumn q1 hq1Parent hq1Zero upper1 rfl
  have hq2Column := hqColumn q2 hq2Parent hq2Zero upper2 rfl
  have hindex0 :
      (List.finRange
        (layer.rowLength .view012 (cut.cut + 1)))[0]? = some upper0 := by
    rw [List.getElem?_eq_getElem (by simp [hupperLength])]
    simp [List.getElem_finRange, upper0]
  have hindex1 :
      (List.finRange
        (layer.rowLength .view012 (cut.cut + 1)))[1]? = some upper1 := by
    rw [List.getElem?_eq_getElem (by simp [hupperLength])]
    simp [List.getElem_finRange, upper1]
  have hindex2 :
      (List.finRange
        (layer.rowLength .view012 (cut.cut + 1)))[2]? = some upper2 := by
    rw [List.getElem?_eq_getElem (by simp [hupperLength])]
    simp [List.getElem_finRange, upper2]
  have hreason0' :
      appendixAReasonAt cut.upperLayer
          (cut.translateUpper q0)
          (cut.translateUpper [c + 2, b - 1, d - 2]) =
        .smallFactor := by
    have hget := congrArg (fun reasons => reasons[0]?) hword
    simp only [directUpperInterfaceReasonWord, List.getElem?_map] at hget
    rw [hindex0] at hget
    simpa [q0] using hget
  have hreason1' :
      appendixAReasonAt cut.upperLayer
          (cut.translateUpper q1)
          (cut.translateUpper [c + 2, b - 1, d - 2]) =
        .corridor := by
    have hget := congrArg (fun reasons => reasons[1]?) hword
    simp only [directUpperInterfaceReasonWord, List.getElem?_map] at hget
    rw [hindex1] at hget
    simpa [q1] using hget
  have hreason2' :
      appendixAReasonAt cut.upperLayer
          (cut.translateUpper q2)
          (cut.translateUpper [c + 2, b - 1, d - 2]) =
        .clear := by
    have hget := congrArg (fun reasons => reasons[2]?) hword
    simp only [directUpperInterfaceReasonWord, List.getElem?_map] at hget
    rw [hindex2] at hget
    simpa [q2] using hget
  let index3 : Fin 3 := ⟨2, by decide⟩
  obtain ⟨_, hnormalized, hterminal, _⟩ :=
    directZeroZeroLengthThreeWord_reflected cut.upperLayer
      (cut.translateUpper [c + 2, b - 1, d - 2])
      (cut.translateUpper q0) (cut.translateUpper q1)
      (cut.translateUpper q2) index3 hupperHalf.1 hupperHalf.2.1
      hupperDimension hterminalHalf hq0Half hq1Half hq2Half
      hupperMinimum hupperRowLength hq0Zero hq1Zero hq2Zero
      hq0Column hq1Column hq2Column
      (by simp [hreason0'])
      (by
        simp [directZeroZeroLengthThreeCovered, index3, hreason0',
          hreason1', hreason2'])
  exact ⟨hnormalized, hterminal⟩

private theorem directOneZeroB_parameters_of_upperNormalized
    (c delta b d : Nat)
    (hdelta : 2 ≤ delta) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hnormalized :
      (directValueFiveRepresentativeCut c delta b d
        (b + d - 1)).upperLayer.normalizePlanar =
          ({ capacities := [2, 2, 2], rank := 2 } :
            BoundedCompositionLayer)) :
    b = 2 ∧ d = 2 := by
  let half :=
    (directValueFiveRepresentativeCut c delta b d
      (b + d - 1)).upperLayer
  have hhalf :
      half =
        ({ capacities := [delta, b, d], rank := b + d - 2 } :
          BoundedCompositionLayer) := by
    simp [half, directValueFiveRepresentativeCut,
      directValueFiveRepresentative, LayerCut.upperLayer, replaceAt]
    omega
  have htotal : b + d - 2 ≤ delta + b + d := by omega
  have hnormalized' := hnormalized
  change half.normalizePlanar =
      ({ capacities := [2, 2, 2], rank := 2 } :
        BoundedCompositionLayer) at hnormalized'
  rw [hhalf, normalizePlanar_three_reflection delta b d (b + d - 2)
    htotal] at hnormalized'
  have hrank := congrArg BoundedCompositionLayer.rank hnormalized'
  dsimp only at hrank
  omega

private theorem directRepresentative_oneZeroB_parameters_exact
    (c delta b d : Nat)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (hc : 1 ≤ c) (hdelta : 2 ≤ delta) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hpositive :
      (directValueFiveRepresentative c delta b d (b + d - 1)
        ).PositiveCapacities)
    (hproper :
      (directValueFiveRepresentative c delta b d (b + d - 1)
        ).ProperRank)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d (b + d - 1))
        [c, b, d - 1] [c + 2, b - 1, d - 2])
    (hsource :
      let layer :=
        directValueFiveRepresentative c delta b d (b + d - 1)
      let cut :=
        directValueFiveRepresentativeCut c delta b d (b + d - 1)
      let state :=
        directSourceBoundedState layer cut [c, b, d - 1]
          [c + 2, b - 1, d - 2] ell rho c delta b d
          (b + d - 1) lowerWord upperWord
      DirectBoundedSourceStateMatches cut [c, b, d - 1]
        [c + 2, b - 1, d - 2] ell rho state)
    (hwords :
      let layer :=
        directValueFiveRepresentative c delta b d (b + d - 1)
      let cut :=
        directValueFiveRepresentativeCut c delta b d (b + d - 1)
      let state :=
        directSourceBoundedState layer cut [c, b, d - 1]
          [c + 2, b - 1, d - 2] ell rho c delta b d
          (b + d - 1) lowerWord upperWord
      state.upperWord.reasons =
        DirectSaturationCell.oneZeroB.upperInterfaceReasons) :
    b = 2 ∧ d = 2 := by
  dsimp only at hsource hwords
  have hword :
      directUpperInterfaceReasonWord
          (directValueFiveRepresentative c delta b d (b + d - 1))
          (directValueFiveRepresentativeCut c delta b d (b + d - 1))
          [c + 2, b - 1, d - 2] =
        [.smallFactor, .corridor, .clear] := by
    simpa [DirectSaturationCell.upperInterfaceReasons] using
      hsource.upper_word.symm.trans hwords
  have hnormalized :=
    directOneZeroB_upperWord_reflected c delta b d hc hdelta hb hd
      hpositive hproper hextremal hword
  exact directOneZeroB_parameters_of_upperNormalized c delta b d
    hdelta hb hd hnormalized.1

theorem appendixAReasonAt_permuteWord
    (half : BoundedCompositionLayer) (view : OrderedPlanarView)
    (first second : Vertex)
    (hdimension : half.dimension = 3)
    (hfirst : half.IsVertex first) (hsecond : half.IsVertex second) :
    appendixAReasonAt (half.permute view)
        (view.permuteWord first) (view.permuteWord second) =
      appendixAReasonAt half first second := by
  classical
  have heq :
      view.permuteWord first = view.permuteWord second ↔ first = second := by
    constructor
    · intro hpermuted
      have hrestored := congrArg view.restoreWord hpermuted
      simpa [view.restoreWord_permuteWord first
          ((half.isVertex_length first hfirst).trans hdimension),
        view.restoreWord_permuteWord second
          ((half.isVertex_length second hsecond).trans hdimension)] using
        hrestored
    · exact congrArg view.permuteWord
  have hcorridor :=
    corridor_permuteWord_iff half view first second hdimension hfirst hsecond
  have hsmall :=
    smallFactorStar_permuteWord_iff half view first second hdimension hfirst
      hsecond
  simp only [appendixAReasonAt]
  split_ifs <;> simp_all

private theorem directOneZeroD_parameters_of_upperWord
    (c delta b d : Nat)
    (hc : 1 ≤ c) (hdelta : 2 ≤ delta) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hpositive :
      (directValueFiveRepresentative c delta b d (b + d - 1)
        ).PositiveCapacities)
    (hproper :
      (directValueFiveRepresentative c delta b d (b + d - 1)
        ).ProperRank)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d (b + d - 1))
        [c, b - 1, d] [c + 2, b - 2, d - 1])
    (hword :
      directUpperInterfaceReasonWord
          (directValueFiveRepresentative c delta b d (b + d - 1))
          (directValueFiveRepresentativeCut c delta b d (b + d - 1))
          [c + 2, b - 2, d - 1] =
        [.clear, .corridor, .smallFactor]) :
    b = 2 ∧ d = 2 := by
  classical
  let layer := directValueFiveRepresentative c delta b d (b + d - 1)
  let cut := directValueFiveRepresentativeCut c delta b d (b + d - 1)
  let q0 : Vertex := [c + 1, b - 2, d]
  let q1 : Vertex := [c + 1, b - 1, d - 1]
  let q2 : Vertex := [c + 1, b, d - 2]
  let terminal : Vertex := [c + 2, b - 2, d - 1]
  have hdimension : layer.dimension = 3 := by
    simp [layer, directValueFiveRepresentative, dimension]
  have hformula :=
    directOneZero_upperInterfaceReasonWord_formula c delta b d terminal hb hd
  change directUpperInterfaceReasonWord layer cut terminal =
    [.clear, .corridor, .smallFactor] at hword
  change directUpperInterfaceReasonWord layer cut terminal =
    [appendixAReasonAt cut.upperLayer (cut.translateUpper q0)
        (cut.translateUpper terminal),
      appendixAReasonAt cut.upperLayer (cut.translateUpper q1)
        (cut.translateUpper terminal),
      appendixAReasonAt cut.upperLayer (cut.translateUpper q2)
        (cut.translateUpper terminal)] at hformula
  have hreasons := hformula.symm.trans hword
  simp only [List.cons.injEq, and_true] at hreasons
  have hq0Parent : layer.IsVertex q0 := by
    apply (isVertex_iff_of_three_capacities layer q0
      (c + 1 + delta) b d rfl).2
    refine ⟨c + 1, by omega, b - 2, by omega, d, by omega, rfl, ?_⟩
    simp [layer, q0, directValueFiveRepresentative]
    omega
  have hq1Parent : layer.IsVertex q1 := by
    apply (isVertex_iff_of_three_capacities layer q1
      (c + 1 + delta) b d rfl).2
    refine ⟨c + 1, by omega, b - 1, by omega, d - 1, by omega, rfl, ?_⟩
    simp [layer, q1, directValueFiveRepresentative]
    omega
  have hq2Parent : layer.IsVertex q2 := by
    apply (isVertex_iff_of_three_capacities layer q2
      (c + 1 + delta) b d rfl).2
    refine ⟨c + 1, by omega, b, by omega, d - 2, by omega, rfl, ?_⟩
    simp [layer, q2, directValueFiveRepresentative]
    omega
  have hq0Half : cut.upperLayer.IsVertex (cut.translateUpper q0) :=
    cut.upperLayer_isVertex_translateUpper q0
      ⟨hq0Parent, by
        simp [cut, layer, q0, directValueFiveRepresentativeCut,
          directValueFiveRepresentative]⟩
  have hq1Half : cut.upperLayer.IsVertex (cut.translateUpper q1) :=
    cut.upperLayer_isVertex_translateUpper q1
      ⟨hq1Parent, by
        simp [cut, layer, q1, directValueFiveRepresentativeCut,
          directValueFiveRepresentative]⟩
  have hq2Half : cut.upperLayer.IsVertex (cut.translateUpper q2) :=
    cut.upperLayer_isVertex_translateUpper q2
      ⟨hq2Parent, by
        simp [cut, layer, q2, directValueFiveRepresentativeCut,
          directValueFiveRepresentative]⟩
  have hterminalHalf :
      cut.upperLayer.IsVertex (cut.translateUpper terminal) :=
    cut.upperLayer_isVertex_translateUpper terminal hextremal.1.1.2
  have hhalfDimension : cut.upperLayer.dimension = 3 :=
    cut.upperLayer_dimension.trans hdimension
  have hreasonSwapped0 :
      appendixAReasonAt (cut.permute .view021 hdimension).upperLayer
          ((cut.permute .view021 hdimension).translateUpper
            (OrderedPlanarView.view021.permuteWord q2))
          ((cut.permute .view021 hdimension).translateUpper
            (OrderedPlanarView.view021.permuteWord terminal)) =
        .smallFactor := by
    rw [← cut.permute_upperLayer .view021 hdimension,
      ← cut.permuteWord_translateUpper .view021 hdimension q2 (by simp [q2]),
      ← cut.permuteWord_translateUpper .view021 hdimension terminal
        (by simp [terminal])]
    exact (appendixAReasonAt_permuteWord cut.upperLayer .view021
      (cut.translateUpper q2) (cut.translateUpper terminal)
      hhalfDimension hq2Half hterminalHalf).trans hreasons.2.2
  have hreasonSwapped1 :
      appendixAReasonAt (cut.permute .view021 hdimension).upperLayer

          ((cut.permute .view021 hdimension).translateUpper
            (OrderedPlanarView.view021.permuteWord q1))
          ((cut.permute .view021 hdimension).translateUpper
            (OrderedPlanarView.view021.permuteWord terminal)) =
        .corridor := by
    rw [← cut.permute_upperLayer .view021 hdimension,
      ← cut.permuteWord_translateUpper .view021 hdimension q1 (by simp [q1]),
      ← cut.permuteWord_translateUpper .view021 hdimension terminal
        (by simp [terminal])]
    exact (appendixAReasonAt_permuteWord cut.upperLayer .view021
      (cut.translateUpper q1) (cut.translateUpper terminal)
      hhalfDimension hq1Half hterminalHalf).trans hreasons.2.1
  have hreasonSwapped2 :
      appendixAReasonAt (cut.permute .view021 hdimension).upperLayer
          ((cut.permute .view021 hdimension).translateUpper
            (OrderedPlanarView.view021.permuteWord q0))
          ((cut.permute .view021 hdimension).translateUpper
            (OrderedPlanarView.view021.permuteWord terminal)) =
        .clear := by
    rw [← cut.permute_upperLayer .view021 hdimension,
      ← cut.permuteWord_translateUpper .view021 hdimension q0 (by simp [q0]),
      ← cut.permuteWord_translateUpper .view021 hdimension terminal
        (by simp [terminal])]
    exact (appendixAReasonAt_permuteWord cut.upperLayer .view021
      (cut.translateUpper q0) (cut.translateUpper terminal)
      hhalfDimension hq0Half hterminalHalf).trans hreasons.1
  have hcomm : d + b - 1 = b + d - 1 := by omega
  have hreasonSwapped0' : appendixAReasonAt
      (directValueFiveRepresentativeCut c delta d b
        (d + b - 1)).upperLayer
      ((directValueFiveRepresentativeCut c delta d b
        (d + b - 1)).translateUpper [c + 1, d - 2, b])
      ((directValueFiveRepresentativeCut c delta d b
        (d + b - 1)).translateUpper [c + 2, d - 1, b - 2]) =
      .smallFactor := by
    rw [hcomm]
    simpa [cut, layer, q2, terminal, LayerCut.permute,
      BoundedCompositionLayer.permute, OrderedPlanarView.permuteWord,
      OrderedPlanarView.fromDisplayedIndex, OrderedPlanarView.inverse,
      OrderedPlanarView.toDisplayedIndex, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate,
      directValueFiveRepresentativeCut, directValueFiveRepresentative] using
      hreasonSwapped0
  have hreasonSwapped1' : appendixAReasonAt
      (directValueFiveRepresentativeCut c delta d b
        (d + b - 1)).upperLayer
      ((directValueFiveRepresentativeCut c delta d b
        (d + b - 1)).translateUpper [c + 1, d - 1, b - 1])
      ((directValueFiveRepresentativeCut c delta d b
        (d + b - 1)).translateUpper [c + 2, d - 1, b - 2]) =
      .corridor := by
    rw [hcomm]
    simpa [cut, layer, q1, terminal, LayerCut.permute,
      BoundedCompositionLayer.permute, OrderedPlanarView.permuteWord,
      OrderedPlanarView.fromDisplayedIndex, OrderedPlanarView.inverse,
      OrderedPlanarView.toDisplayedIndex, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate,
      directValueFiveRepresentativeCut, directValueFiveRepresentative] using
      hreasonSwapped1
  have hreasonSwapped2' : appendixAReasonAt
      (directValueFiveRepresentativeCut c delta d b
        (d + b - 1)).upperLayer
      ((directValueFiveRepresentativeCut c delta d b
        (d + b - 1)).translateUpper [c + 1, d, b - 2])
      ((directValueFiveRepresentativeCut c delta d b
        (d + b - 1)).translateUpper [c + 2, d - 1, b - 2]) =
      .clear := by
    rw [hcomm]
    simpa [cut, layer, q0, terminal, LayerCut.permute,
      BoundedCompositionLayer.permute, OrderedPlanarView.permuteWord,
      OrderedPlanarView.fromDisplayedIndex, OrderedPlanarView.inverse,
      OrderedPlanarView.toDisplayedIndex, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate,
      directValueFiveRepresentativeCut, directValueFiveRepresentative] using
      hreasonSwapped2
  have hswappedWord :
      directUpperInterfaceReasonWord
          (directValueFiveRepresentative c delta d b (d + b - 1))
          (directValueFiveRepresentativeCut c delta d b (d + b - 1))
          [c + 2, d - 1, b - 2] =
        [.smallFactor, .corridor, .clear] := by
    rw [directOneZero_upperInterfaceReasonWord_formula c delta d b
      [c + 2, d - 1, b - 2] hd hb]
    rw [hreasonSwapped0', hreasonSwapped1', hreasonSwapped2']
  obtain ⟨hswappedPositive, hswappedProper, _, _, hswappedExtremal, _, _⟩ :=
    directCoordinateTwelve_positionSourceTransport cut
      [c, b - 1, d] terminal hpositive hproper hdimension
      (by simp [cut, directValueFiveRepresentativeCut]) hextremal.1.1
  have hswappedPositive' :
      (directValueFiveRepresentative c delta d b
        (d + b - 1)).PositiveCapacities := by
    rw [hcomm]
    simpa [cut, layer, BoundedCompositionLayer.permute,
      OrderedPlanarView.permuteWord, directValueFiveRepresentative,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] using hswappedPositive
  have hswappedProper' :
      (directValueFiveRepresentative c delta d b
        (d + b - 1)).ProperRank := by
    rw [hcomm]
    simpa [cut, layer, BoundedCompositionLayer.permute,
      OrderedPlanarView.permuteWord, directValueFiveRepresentative,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] using hswappedProper
  have hswappedExtremal' : IsLowerExtremalSeparatingProperRailCut
      (directValueFiveRepresentativeCut c delta d b (d + b - 1))
      [c, d, b - 1] [c + 2, d - 1, b - 2] := by
    rw [hcomm]
    simpa [cut, layer, terminal, LayerCut.permute,
      BoundedCompositionLayer.permute, OrderedPlanarView.permuteWord,
      OrderedPlanarView.fromDisplayedIndex, OrderedPlanarView.inverse,
      OrderedPlanarView.toDisplayedIndex, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate,
      directValueFiveRepresentativeCut, directValueFiveRepresentative] using
      hswappedExtremal.2 hextremal
  have hnormalized :=
    directOneZeroB_upperWord_reflected c delta d b hc hdelta hd hb
      hswappedPositive' hswappedProper' hswappedExtremal' hswappedWord
  have hexact :=
    directOneZeroB_parameters_of_upperNormalized c delta d b
      hdelta hd hb hnormalized.1
  exact ⟨hexact.2, hexact.1⟩

private theorem directRepresentative_oneZeroD_parameters_exact
    (c delta b d : Nat)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (hc : 1 ≤ c) (hdelta : 2 ≤ delta) (hb : 2 ≤ b) (hd : 2 ≤ d)
    (hpositive :
      (directValueFiveRepresentative c delta b d (b + d - 1)
        ).PositiveCapacities)
    (hproper :
      (directValueFiveRepresentative c delta b d (b + d - 1)
        ).ProperRank)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d (b + d - 1))
        [c, b - 1, d] [c + 2, b - 2, d - 1])
    (hsource :
      let layer :=
        directValueFiveRepresentative c delta b d (b + d - 1)
      let cut :=
        directValueFiveRepresentativeCut c delta b d (b + d - 1)
      let state :=
        directSourceBoundedState layer cut [c, b - 1, d]
          [c + 2, b - 2, d - 1] ell rho c delta b d
          (b + d - 1) lowerWord upperWord
      DirectBoundedSourceStateMatches cut [c, b - 1, d]
        [c + 2, b - 2, d - 1] ell rho state)
    (hwords :
      let layer :=
        directValueFiveRepresentative c delta b d (b + d - 1)
      let cut :=
        directValueFiveRepresentativeCut c delta b d (b + d - 1)
      let state :=
        directSourceBoundedState layer cut [c, b - 1, d]
          [c + 2, b - 2, d - 1] ell rho c delta b d
          (b + d - 1) lowerWord upperWord
      state.upperWord.reasons =
        DirectSaturationCell.oneZeroD.upperInterfaceReasons) :
    b = 2 ∧ d = 2 := by
  dsimp only at hsource hwords
  have hword :
      directUpperInterfaceReasonWord
          (directValueFiveRepresentative c delta b d (b + d - 1))
          (directValueFiveRepresentativeCut c delta b d (b + d - 1))
          [c + 2, b - 2, d - 1] =
        [.clear, .corridor, .smallFactor] := by
    simpa [DirectSaturationCell.upperInterfaceReasons] using
      hsource.upper_word.symm.trans hwords
  exact directOneZeroD_parameters_of_upperWord c delta b d hc hdelta hb hd
    hpositive hproper hextremal hword

private theorem directNotWholeBadStar_zeroZeroD_saturated
    (delta d residualRank : Nat)
    (hdelta : 2 ≤ delta) (hresidual : 3 ≤ residualRank)
    (hd : residualRank + 1 ≤ d) :
    ¬ (directValueFiveRepresentative 1 delta 2 d residualRank).BadStar
      [0, 1, residualRank] [3, 0, residualRank - 2] := by
  let layer := directValueFiveRepresentative 1 delta 2 d residualRank
  have hleft : layer.IsVertex [0, 1, residualRank] := by
    apply (isVertex_iff_of_three_capacities layer [0, 1, residualRank]
      (2 + delta) 2 d rfl).2
    exact ⟨0, by omega, 1, by omega, residualRank, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hright : layer.IsVertex [3, 0, residualRank - 2] := by
    apply (isVertex_iff_of_three_capacities layer
      [3, 0, residualRank - 2] (2 + delta) 2 d rfl).2
    exact ⟨3, by omega, 0, by omega, residualRank - 2, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]
      omega⟩
  rintro (hcorridor | hsmall)
  · rcases hcorridor with ⟨_, _, _, _, view, _, hrow, _, _, _, _⟩
    cases view <;>
      simp [layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate,
        OrderedPlanarView.rowCoordinate] at hrow <;>
      omega
  · have hpositive : layer.PositiveCapacities := by
      intro coordinate
      have hcoordinate : coordinate.val < 3 := by
        simpa [layer, directValueFiveRepresentative, dimension] using
          coordinate.isLt
      interval_cases hvalue : coordinate.val <;>
        simp [layer, directValueFiveRepresentative, capacity, hvalue] <;>
        omega
    have hproper : layer.ProperRank := by
      simp [layer, directValueFiveRepresentative, ProperRank, totalCapacity]
      omega
    have hdisplacement := directSmallFactorStar_displacement layer
      [0, 1, residualRank] [3, 0, residualRank - 2]
      hpositive hproper
      (by simp [layer, directValueFiveRepresentative, dimension])
      hleft hright hsmall
    simp [directSmallFactorDisplacementAllowed, layer,
      directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate] at hdisplacement

private theorem directZeroZeroD_successorLowerClear_saturated
    (d residualRank : Nat)
    (hresidual : 3 ≤ residualRank) (hd : residualRank + 1 ≤ d) :
    let half : BoundedCompositionLayer :=
      { capacities := [2, 2, d], rank := 1 + residualRank }
    ¬ half.ECSRejected [0, 1, residualRank]
      [2, 2, residualRank - 3] := by
  dsimp only
  let half : BoundedCompositionLayer :=
    { capacities := [2, 2, d], rank := 1 + residualRank }
  have hpositive : half.PositiveCapacities := by
    intro coordinate
    have hcoordinate : coordinate.val < 3 := by
      simpa [half, dimension] using coordinate.isLt
    interval_cases hvalue : coordinate.val <;>
      simp [half, capacity, hvalue] <;> omega
  have hproper : half.ProperRank := by
    simp [half, ProperRank, totalCapacity]
    omega
  have hdimension : half.dimension = 3 := by simp [half, dimension]
  have hleft : half.IsVertex [0, 1, residualRank] := by
    apply (isVertex_iff_of_three_capacities half [0, 1, residualRank]
      2 2 d rfl).2
    exact ⟨0, by omega, 1, by omega, residualRank, by omega, rfl, by
      simp [half]⟩
  have hright : half.IsVertex [2, 2, residualRank - 3] := by
    apply (isVertex_iff_of_three_capacities half
      [2, 2, residualRank - 3] 2 2 d rfl).2
    exact ⟨2, by omega, 2, by omega, residualRank - 3, by omega, rfl, by
      simp [half]
      omega⟩
  rintro (hequal | hcorridor | hsmall)
  · simp at hequal
  · rcases hcorridor with ⟨_, _, _, _, view, _, hrow, _, _, _, _⟩
    cases view <;>
      simp [BoundedCompositionLayer.coordinate,
        OrderedPlanarView.rowCoordinate] at hrow <;>
      omega
  · have hdisplacement := directSmallFactorStar_displacement half
      [0, 1, residualRank] [2, 2, residualRank - 3]
      hpositive hproper hdimension hleft hright hsmall
    simp [directSmallFactorDisplacementAllowed, half,
      BoundedCompositionLayer.coordinate] at hdisplacement

private theorem directZeroZeroD_successorUpperClear_saturated
    (delta d residualRank : Nat)
    (hdelta : 2 ≤ delta) (hresidual : 3 ≤ residualRank)
    (hd : residualRank + 1 ≤ d) :
    let half : BoundedCompositionLayer :=
      { capacities := [delta - 1, 2, d],
        rank := 1 + residualRank - 2 - 1 }
    ¬ half.ECSRejected [0, 1, residualRank - 3]
      [0, 0, residualRank - 2] := by
  dsimp only
  let half : BoundedCompositionLayer :=
    { capacities := [delta - 1, 2, d],
      rank := 1 + residualRank - 2 - 1 }
  have hleft : half.IsVertex [0, 1, residualRank - 3] := by
    apply (isVertex_iff_of_three_capacities half
      [0, 1, residualRank - 3] (delta - 1) 2 d rfl).2
    exact ⟨0, by omega, 1, by omega, residualRank - 3, by omega, rfl, by
      simp [half]
      omega⟩
  have hright : half.IsVertex [0, 0, residualRank - 2] := by
    apply (isVertex_iff_of_three_capacities half
      [0, 0, residualRank - 2] (delta - 1) 2 d rfl).2
    exact ⟨0, by omega, 0, by omega, residualRank - 2, by omega, rfl, by
      simp [half]
      omega⟩
  rintro (hequal | hcorridor | hsmall)
  · simp at hequal
  · rcases hcorridor with
      ⟨_, _, _, _, view, _, hrow, hlower, hupper, _, _⟩
    cases view <;>
      simp [half, BoundedCompositionLayer.coordinate, rowLower, rowUpper,
        capacity, OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate] at hrow hlower hupper <;>
      omega
  · apply hsmall.2.2.2.2.1
    refine ⟨hleft, hright, Or.inl ?_⟩
    have hstep : residualRank - 2 = residualRank - 3 + 1 := by omega
    change half.unitTransferB [0, 1, residualRank - 3]
      [0, 0, residualRank - 2] = true
    simp only [unitTransferB, half, dimension, List.length_cons,
      List.length_nil, Nat.reduceAdd, List.any_eq_true,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨2, by omega, 1, by omega, ?_⟩
    simp [BoundedCompositionLayer.coordinate, hstep]
    intro current hcurrent
    interval_cases current <;>
      simp [BoundedCompositionLayer.coordinate]

private theorem directGoodImmediateSuccessor_zeroZeroD_saturated
    (delta d residualRank : Nat)
    (hdelta : 2 ≤ delta) (hresidual : 3 ≤ residualRank)
    (hd : residualRank + 1 ≤ d) :
    HasGoodImmediateSuccessor
      (directValueFiveRepresentativeCut 1 delta 2 d residualRank)
      [0, 1, residualRank] [3, 0, residualRank - 2] := by
  let layer := directValueFiveRepresentative 1 delta 2 d residualRank
  let cut := directValueFiveRepresentativeCut 1 delta 2 d residualRank
  let rescued : LayerCut layer :=
    { coordinate := 0
      coordinate_lt_dimension := by
        simp [layer, directValueFiveRepresentative, dimension]
      cut := 2
      cut_lt_capacity := by
        simp [layer, directValueFiveRepresentative, capacity]
        omega }
  have hleft : layer.IsVertex [0, 1, residualRank] := by
    apply (isVertex_iff_of_three_capacities layer [0, 1, residualRank]
      (2 + delta) 2 d rfl).2
    exact ⟨0, by omega, 1, by omega, residualRank, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]⟩
  have hright : layer.IsVertex [3, 0, residualRank - 2] := by
    apply (isVertex_iff_of_three_capacities layer
      [3, 0, residualRank - 2] (2 + delta) 2 d rfl).2
    exact ⟨3, by omega, 0, by omega, residualRank - 2, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]
      omega⟩
  have hlowerInterface :
      layer.IsVertex [2, 2, residualRank - 3] := by
    apply (isVertex_iff_of_three_capacities layer
      [2, 2, residualRank - 3] (2 + delta) 2 d rfl).2
    exact ⟨2, by omega, 2, by omega, residualRank - 3, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]
      omega⟩
  have hupperInterface :
      layer.IsVertex [3, 1, residualRank - 3] := by
    apply (isVertex_iff_of_three_capacities layer
      [3, 1, residualRank - 3] (2 + delta) 2 d rfl).2
    exact ⟨3, by omega, 1, by omega, residualRank - 3, by omega, rfl, by
      simp [layer, directValueFiveRepresentative]
      omega⟩
  refine ⟨rescued, ⟨rfl, by
      simp [rescued, cut, directValueFiveRepresentativeCut]⟩, ?_, ?_⟩
  · refine ⟨⟨⟨hleft, ?_⟩, ⟨hright, ?_⟩⟩, ?_, ?_⟩
    · simp [rescued, layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate]
    · simp [rescued, layer, directValueFiveRepresentative,
        BoundedCompositionLayer.coordinate]
    · simp [rescued, layer, directValueFiveRepresentative, t0,
        totalCapacity, capacity]
      omega
    · simp [rescued, layer, directValueFiveRepresentative, t1, capacity]
      omega
  · refine ⟨[2, 2, residualRank - 3],
      [3, 1, residualRank - 3], ?_, ?_, ?_⟩
    · exact crossingEdge_zero_gain_loss_one layer 2 2
        (residualRank - 3) rescued
        (by simp [layer, directValueFiveRepresentative, dimension])
        rfl rfl hlowerInterface hupperInterface (by omega)
    · simpa [rescued, layer, directValueFiveRepresentative,
        LayerCut.lowerLayer, replaceAt] using
        directZeroZeroD_successorLowerClear_saturated d residualRank
          hresidual hd
    · simpa [rescued, layer, directValueFiveRepresentative,
        LayerCut.upperLayer, LayerCut.translateUpper, replaceAt,
        BoundedCompositionLayer.coordinate, capacity] using
        directZeroZeroD_successorUpperClear_saturated delta d residualRank
          hdelta hresidual hd

theorem directPositionCaseSemantics_zeroZeroD_saturated
    (delta d residualRank : Nat)
    (hdelta : 2 ≤ delta) (hresidual : 3 ≤ residualRank)
    (hd : residualRank + 1 ≤ d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta 2 d residualRank)
        [0, 1, residualRank] [3, 0, residualRank - 2]) :
    DirectPositionCaseSemanticTuple
      (directValueFiveRepresentative 1 delta 2 d residualRank)
      (directValueFiveRepresentativeCut 1 delta 2 d residualRank)
      [0, 1, residualRank] [3, 0, residualRank - 2]
      false false true false := by
  have hnotSole :
      ¬ IsSoleSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta 2 d residualRank)
        [0, 1, residualRank] [3, 0, residualRank - 2] := by
    intro hsole
    have hatoms :=
      (directSole_iff 1 delta 2 d residualRank
        [0, 1, residualRank] [3, 0, residualRank - 2]
        (by omega) (by omega) (by omega) hextremal).1 hsole
    simp [directValueFiveRepresentative,
      BoundedCompositionLayer.coordinate] at hatoms
    omega
  simp only [DirectPositionCaseSemanticTuple, Bool.false_eq_true,
    iff_false, iff_true]
  refine ⟨directNotWholeBadStar_zeroZeroD_saturated delta d residualRank
      hdelta hresidual hd,
    hnotSole,
    directGoodImmediateSuccessor_zeroZeroD_saturated delta d residualRank
      hdelta hresidual hd, ?_⟩
  apply direct_notNormalizedDiagonal_of_noEqualCoordinate
    (directValueFiveRepresentative 1 delta 2 d residualRank)
    [0, 1, residualRank] [3, 0, residualRank - 2]
    (by simp [directValueFiveRepresentative, dimension])
    hextremal.1.1.1.1 hextremal.1.1.2.1
  intro coordinate hcoordinate
  interval_cases coordinate <;>
    simp [BoundedCompositionLayer.coordinate] <;>
    omega

theorem directPositionCaseSemantics_oneOneC_saturated
    (delta b residualRank : Nat)
    (hdelta : 2 ≤ delta) (hresidual : 3 ≤ residualRank)
    (hb : residualRank + 1 ≤ b)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut 1 delta b 2 residualRank)
        [0, residualRank, 1] [3, residualRank - 2, 0]) :
    DirectPositionCaseSemanticTuple
      (directValueFiveRepresentative 1 delta b 2 residualRank)
      (directValueFiveRepresentativeCut 1 delta b 2 residualRank)
      [0, residualRank, 1] [3, residualRank - 2, 0]
      false false true false := by
  apply directPositionCaseSemanticTuple_of_coordinateTwelve
    (directValueFiveRepresentativeCut 1 delta b 2 residualRank)
    [0, residualRank, 1] [3, residualRank - 2, 0]
    false false true false
    (directValueFiveRepresentative_positive 1 delta b 2 residualRank
      (by omega) (by omega) (by omega) (by omega))
    (directValueFiveRepresentative_proper 1 delta b 2 residualRank
      (by omega) (by omega))
    (by simp [directValueFiveRepresentative, dimension])
    (by simp [directValueFiveRepresentativeCut]) hextremal
  intro hswappedExtremal
  change IsLowerExtremalSeparatingProperRailCut
    (directValueFiveRepresentativeCut 1 delta 2 b residualRank)
    [0, 1, residualRank] [3, 0, residualRank - 2] at hswappedExtremal
  have hbase :=
    directPositionCaseSemantics_zeroZeroD_saturated delta b residualRank
      hdelta hresidual hb hswappedExtremal
  change DirectPositionCaseSemanticTuple
    (directValueFiveRepresentative 1 delta 2 b residualRank)
    (directValueFiveRepresentativeCut 1 delta 2 b residualRank)
    [0, 1, residualRank] [3, 0, residualRank - 2]
    false false true false
  simpa [DirectPositionCaseSemanticTuple] using hbase

private theorem directRepresentative_sameThinRailShape_of_match
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (cell : DirectSaturationCell)
    (hsource :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceStateMatches cut lowerTerminal upperTerminal
        ell rho state)
    (hcell :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceCellMatchData state cell) :
    SameThinRailShape
      (directValueFiveRepresentativeCut c delta b d residualRank)
      cell.context.parameters.cut := by
  dsimp only at hsource hcell
  let layer := directValueFiveRepresentative c delta b d residualRank
  let cut := directValueFiveRepresentativeCut c delta b d residualRank
  let state :=
    directSourceBoundedState layer cut lowerTerminal upperTerminal
      ell rho c delta b d residualRank lowerWord upperWord
  have hfacts := directSaturationCell_facts cell
  have hlowerLength :
      layer.rowLength .view012 cut.cut =
        cell.context.parameters.parent.rowLength .view012
          cell.context.parameters.c := by
    calc
      layer.rowLength .view012 cut.cut = state.lowerLength :=
        hsource.lower_length.symm
      _ = cell.lowerLength := hcell.lower_length
      _ = cell.context.parameters.parent.rowLength .view012
          cell.context.parameters.c := hfacts.lower_length.symm
  have hupperLength :
      layer.rowLength .view012 (cut.cut + 1) =
        cell.context.parameters.parent.rowLength .view012
          (cell.context.parameters.c + 1) := by
    calc
      layer.rowLength .view012 (cut.cut + 1) = state.upperLength :=
        hsource.upper_length.symm
      _ = cell.upperLength := hcell.upper_length
      _ = cell.context.parameters.parent.rowLength .view012
          (cell.context.parameters.c + 1) := hfacts.upper_length.symm
  refine ⟨hlowerLength, hupperLength, ?_, ?_⟩
  · have hshift := hsource.lower_shift
    change layer.columnLower .view012 cut.cut =
      layer.columnLower .view012 (cut.cut + 1) + ell.val at hshift
    have hcellShift := hcell.lower_shift
    dsimp [state, directSourceBoundedState] at hcellShift
    have hactual :
        (layer.columnLower .view012 cut.cut =
            layer.columnLower .view012 (cut.cut + 1)) ↔
          ell.val = 0 := by
      constructor
      · intro hequal
        rw [hequal] at hshift
        omega
      · intro hell
        omega
    have hbit : ell.val = 0 ↔ cell.lowerShift = false := by
      cases hvalue : cell.lowerShift <;>
        simp [hvalue] at hcellShift ⊢ <;>
        omega
    have hrepresentative :
        (cell.context.parameters.parent.columnLower .view012
              cell.context.parameters.c =
            cell.context.parameters.parent.columnLower .view012
              (cell.context.parameters.c + 1)) ↔
          cell.lowerShift = false := by
      have hchecked := hfacts.lower_shift
      cases hvalue : cell.lowerShift <;>
        simpa [hvalue] using hchecked
    simpa [DirectSaturationCell.context, ValueFiveParameters.cut,
      directValueFiveRepresentativeCut, layer, cut] using
      hactual.trans (hbit.trans hrepresentative.symm)
  · have hshift := hsource.upper_shift
    change layer.columnUpper .view012 cut.cut =
      layer.columnUpper .view012 (cut.cut + 1) + rho.val at hshift
    have hcellShift := hcell.upper_shift
    dsimp [state, directSourceBoundedState] at hcellShift
    have hactual :
        (layer.columnUpper .view012 cut.cut =
            layer.columnUpper .view012 (cut.cut + 1)) ↔
          rho.val = 0 := by
      constructor
      · intro hequal
        rw [hequal] at hshift
        omega
      · intro hrho
        omega
    have hbit : rho.val = 0 ↔ cell.upperShift = false := by
      cases hvalue : cell.upperShift <;>
        simp [hvalue] at hcellShift ⊢ <;>
        omega
    have hrepresentative :
        (cell.context.parameters.parent.columnUpper .view012
              cell.context.parameters.c =
            cell.context.parameters.parent.columnUpper .view012
              (cell.context.parameters.c + 1)) ↔
          cell.upperShift = false := by
      have hchecked := hfacts.upper_shift
      cases hvalue : cell.upperShift <;>
        simpa [hvalue] using hchecked
    simpa [DirectSaturationCell.context, ValueFiveParameters.cut,
      directValueFiveRepresentativeCut, layer, cut] using
      hactual.trans (hbit.trans hrepresentative.symm)

set_option maxHeartbeats 4000000 in
private theorem directRepresentative_positionSemantics_of_match
    (c delta b d residualRank : Nat)
    (lowerTerminal upperTerminal : Vertex)
    (ell rho : Fin 2) (lowerWord upperWord : DirectBoundedReflectedWord)
    (cell : DirectSaturationCell)
    (hpositive :
      (directValueFiveRepresentative c delta b d residualRank
        ).PositiveCapacities)
    (hproper :
      (directValueFiveRepresentative c delta b d residualRank).ProperRank)
    (hc : 1 ≤ c) (hdelta : 1 ≤ delta)
    (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hresidual : 2 ≤ residualRank ∧ residualRank < b + d)
    (hextremal :
      IsLowerExtremalSeparatingProperRailCut
        (directValueFiveRepresentativeCut c delta b d residualRank)
        lowerTerminal upperTerminal)
    (hsource :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceStateMatches cut lowerTerminal upperTerminal
        ell rho state)
    (hcell :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      DirectBoundedSourceCellMatchData state cell)
    (hcapacity :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      cell.sourceCapacityB state = true)
    (hwords :
      let layer := directValueFiveRepresentative c delta b d residualRank
      let cut := directValueFiveRepresentativeCut c delta b d residualRank
      let state :=
        directSourceBoundedState layer cut lowerTerminal upperTerminal
          ell rho c delta b d residualRank lowerWord upperWord
      state.lowerWord.reasons = cell.lowerInterfaceReasons ∧
        state.upperWord.reasons = cell.upperInterfaceReasons) :
    DirectPositionCaseSemanticTuple
      (directValueFiveRepresentative c delta b d residualRank)
      (directValueFiveRepresentativeCut c delta b d residualRank)
      lowerTerminal upperTerminal cell.wholeBad cell.sole cell.adjacent
      cell.diagonal := by
  have hregime :=
    directRepresentative_sourceRegime_of_match c delta b d residualRank
      lowerTerminal upperTerminal ell rho lowerWord upperWord hextremal hsource
  have hterm :=
    directRepresentative_sourceTerminals_of_match c delta b d residualRank
      lowerTerminal upperTerminal ell rho lowerWord upperWord cell hextremal
      hregime hsource hcell hcapacity
  have hparams :=
    directRepresentative_sourceParameterFacts_of_match c delta b d residualRank
      lowerTerminal upperTerminal ell rho lowerWord upperWord cell hpositive
      hproper hc hdelta hb hd hresidual hextremal hregime hsource hcell
      hcapacity hwords
  cases cell
  all_goals
    simp only [DirectSaturationCell.sourceLowerTerminal,
      DirectSaturationCell.sourceUpperTerminal] at hterm
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with ⟨rfl, hresidualLower, hresidualUpper⟩
    simpa [DirectPositionCaseSemanticTuple, DirectSaturationCell.wholeBad,
      DirectSaturationCell.sole, DirectSaturationCell.adjacent,
      DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_zeroZeroA c delta d residualRank hc hdelta
        hresidualLower hresidualUpper hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with ⟨rfl, rfl, hdThree, hdeltaTwo⟩
    simpa [DirectPositionCaseSemanticTuple, DirectSaturationCell.wholeBad,
      DirectSaturationCell.sole, DirectSaturationCell.adjacent,
      DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_zeroZeroB c delta d hc hdeltaTwo hdThree
        hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with ⟨rfl, rfl, rfl, hresidualFour, hdLarge⟩
    simpa [DirectPositionCaseSemanticTuple, DirectSaturationCell.wholeBad,
      DirectSaturationCell.sole, DirectSaturationCell.adjacent,
      DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_zeroZeroC residualRank d hresidualFour
        hdLarge hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with
      ⟨rfl, rfl, hresidualThree, hdLarge, hdeltaTwo⟩
    simpa [DirectSaturationCell.wholeBad, DirectSaturationCell.sole,
      DirectSaturationCell.adjacent, DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_zeroZeroD_saturated delta d residualRank
        hdeltaTwo hresidualThree hdLarge hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with ⟨rfl, hresidualLower, hresidualUpper⟩
    simpa [DirectSaturationCell.wholeBad, DirectSaturationCell.sole,
      DirectSaturationCell.adjacent, DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_oneOneA c delta b residualRank hc hdelta
        hresidualLower hresidualUpper hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with ⟨rfl, rfl, rfl, hresidualFour, hbLarge⟩
    simpa [DirectSaturationCell.wholeBad, DirectSaturationCell.sole,
      DirectSaturationCell.adjacent, DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_oneOneB residualRank b hresidualFour
        hbLarge hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with
      ⟨rfl, rfl, hresidualThree, hbLarge, hdeltaTwo⟩
    simpa [DirectSaturationCell.wholeBad, DirectSaturationCell.sole,
      DirectSaturationCell.adjacent, DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_oneOneC_saturated delta b residualRank
        hdeltaTwo hresidualThree hbLarge hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with ⟨rfl, rfl, hbThree, hdeltaTwo⟩
    simpa [DirectSaturationCell.wholeBad, DirectSaturationCell.sole,
      DirectSaturationCell.adjacent, DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_oneOneD c delta b hc hdeltaTwo hbThree
        hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with ⟨rfl, hbThree, hdTwo, rfl⟩
    simpa [DirectPositionCaseSemanticTuple, DirectSaturationCell.wholeBad,
      DirectSaturationCell.sole, DirectSaturationCell.adjacent,
      DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_oneZeroA c b d hc hbThree hdTwo hextremal
  · rcases hparams with ⟨hbTwo, hdTwo, hresidualEq, hdeltaTwo⟩
    subst residualRank
    rcases hterm with ⟨rfl, rfl⟩
    have hexact :=
      directRepresentative_oneZeroB_parameters_exact c delta b d ell rho
        lowerWord upperWord hc hdeltaTwo hbTwo hdTwo hpositive hproper
        hextremal hsource hwords.2
    rcases hexact with ⟨rfl, rfl⟩
    simpa [DirectPositionCaseSemanticTuple, DirectSaturationCell.wholeBad,
      DirectSaturationCell.sole, DirectSaturationCell.adjacent,
      DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_oneZeroB c delta hc hdeltaTwo hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with ⟨rfl, hbTwo, hdThree, rfl⟩
    simpa [DirectSaturationCell.wholeBad, DirectSaturationCell.sole,
      DirectSaturationCell.adjacent, DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_oneZeroC c b d hc hbTwo hdThree hextremal
  · rcases hparams with ⟨hbTwo, hdTwo, hresidualEq, hdeltaTwo⟩
    subst residualRank
    rcases hterm with ⟨rfl, rfl⟩
    have hexact :=
      directRepresentative_oneZeroD_parameters_exact c delta b d ell rho
        lowerWord upperWord hc hdeltaTwo hbTwo hdTwo hpositive hproper
        hextremal hsource hwords.2
    rcases hexact with ⟨rfl, rfl⟩
    simpa [DirectSaturationCell.wholeBad, DirectSaturationCell.sole,
      DirectSaturationCell.adjacent, DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_oneZeroD c delta hc hdeltaTwo hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with ⟨rfl, rfl, hbThree, hdTwo⟩
    simpa [DirectPositionCaseSemanticTuple, DirectSaturationCell.wholeBad,
      DirectSaturationCell.sole, DirectSaturationCell.adjacent,
      DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_zeroOneA delta b d hdelta hbThree hdTwo
        hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with ⟨rfl, rfl, hbTwo, hdThree⟩
    simpa [DirectSaturationCell.wholeBad, DirectSaturationCell.sole,
      DirectSaturationCell.adjacent, DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_zeroOneB delta b d hdelta hbTwo hdThree
        hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with ⟨rfl, rfl, hbFour, hdThree, hdeltaTwo⟩
    simpa [DirectPositionCaseSemanticTuple, DirectSaturationCell.wholeBad,
      DirectSaturationCell.sole, DirectSaturationCell.adjacent,
      DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_zeroOneC delta b d hdeltaTwo hbFour hdThree
        hextremal
  · rcases hterm with ⟨rfl, rfl⟩
    rcases hparams with ⟨rfl, rfl, hbThree, hdFour, hdeltaTwo⟩
    simpa [DirectSaturationCell.wholeBad, DirectSaturationCell.sole,
      DirectSaturationCell.adjacent, DirectSaturationCell.diagonal] using
      directPositionCaseSemantics_zeroOneD delta b d hdeltaTwo hbThree hdFour
        hextremal

theorem directSaturationCellResolution :
    DirectSaturationCellResolutionStatement := by
  intro layer lowerTerminal upperTerminal cut hpositive hproper hdimension
    hcoordinate hextremal hfailed
  obtain ⟨c, delta, b, d, residualRank, hlayer, hcut, hc, hdelta, hb, hd,
      hresidualLower, hresidualUpper⟩ :=
    directDisplayedParentParameters layer cut lowerTerminal upperTerminal
      hpositive hdimension hcoordinate hextremal.1
  have hlayerRepresentative :
      layer = directValueFiveRepresentative c delta b d residualRank := by
    simpa [directValueFiveRepresentative] using hlayer
  subst layer
  have hcutRepresentative :
      cut = directValueFiveRepresentativeCut c delta b d residualRank := by
    cases cut with
    | mk coordinate coordinate_lt_dimension cutValue cut_lt_capacity =>
        simp only at hcoordinate hcut
        subst coordinate
        subst cutValue
        rfl
  subst cut
  have hresidual :
      2 ≤ residualRank ∧ residualRank < b + d :=
    ⟨hresidualLower, hresidualUpper⟩
  obtain ⟨ell, rho, lowerWord, upperWord, hstateMem, hsource⟩ :=
    directRepresentative_sourceState c delta b d residualRank lowerTerminal
      upperTerminal hpositive hproper hc hdelta hresidual hextremal hfailed
  let state :=
    directSourceBoundedState
      (directValueFiveRepresentative c delta b d residualRank)
      (directValueFiveRepresentativeCut c delta b d residualRank)
      lowerTerminal upperTerminal ell rho c delta b d residualRank lowerWord
      upperWord
  change state ∈ directBoundedSourceCarrier at hstateMem
  change DirectBoundedSourceStateMatches
    (directValueFiveRepresentativeCut c delta b d residualRank)
    lowerTerminal upperTerminal ell rho state at hsource
  obtain ⟨cell, hcellMem, hmatches, _⟩ :=
    directBoundedSourceClassification_of_mem state hstateMem
  have hcell : DirectBoundedSourceCellMatchData state cell :=
    state.cellMatchData cell hmatches
  have hwords :=
    directBoundedSourceInterfaceWords_of_mem state cell hstateMem hcellMem
      hmatches
  have hcapacity :=
    directBoundedSourceCapacity_of_mem state cell hstateMem hcellMem hmatches
  have hrail :=
    directRepresentative_sameThinRailShape_of_match c delta b d residualRank
      lowerTerminal upperTerminal ell rho lowerWord upperWord cell hsource hcell
  have hsemantics :=
    directRepresentative_positionSemantics_of_match c delta b d residualRank
      lowerTerminal upperTerminal ell rho lowerWord upperWord cell hpositive
      hproper hc hdelta hb hd hresidual hextremal hsource hcell hcapacity hwords
  rcases hsemantics with ⟨hwhole, hsole, hadjacent, hdiagonal⟩
  exact ⟨cell, {
    rail_shape := hrail
    whole_bad := hwhole
    sole := hsole
    adjacent := hadjacent
    diagonal := hdiagonal }⟩

private theorem directThinRailOutcomes_of_saturation_allCoordinates
    (hsaturation : DirectThinRailSaturationStatement)
    (hvalueFive : ValueFiveThinRailOutcomeStatement) :
    ∀ layer : BoundedCompositionLayer,
      ∀ lowerTerminal upperTerminal : Vertex,
      ∀ cut : LayerCut layer,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 3 →
        ¬ layer.BadStar lowerTerminal upperTerminal →
        IsLowerExtremalSeparatingProperRailCut
          cut lowerTerminal upperTerminal →
        FailedProperRailAt cut lowerTerminal upperTerminal →
        ((¬ IsSoleSeparatingProperRailCut
            cut lowerTerminal upperTerminal) →
          HasGoodImmediateSuccessor cut lowerTerminal upperTerminal) ∧
        (IsSoleSeparatingProperRailCut cut lowerTerminal upperTerminal →
          ThinProperRailNormalizedDiagonalNormalForm
            layer lowerTerminal upperTerminal) := by
  intro layer lowerTerminal upperTerminal cut hpositive hproper hdimension
    hnotBad hextremal hfailed
  let view := directRailSplittingView cut.coordinate
  have hcoordinateThree : cut.coordinate < 3 := by
    rw [← hdimension]
    exact cut.coordinate_lt_dimension
  have hdisplayedCoordinate :
      (cut.permute view hdimension).coordinate = 0 := by
    change view.fromDisplayedIndex cut.coordinate = 0
    exact directRailSplittingView_fromDisplayedIndex cut.coordinate
      hcoordinateThree
  have hlower := hextremal.1.1.1.1
  have hupper := hextremal.1.1.2.1
  have hdisplayedOutcome :=
    directThinRailOutcomes_of_saturation hsaturation hvalueFive
      (layer.permute view) (view.permuteWord lowerTerminal)
      (view.permuteWord upperTerminal) (cut.permute view hdimension)
      (permute_positiveCapacities layer view hdimension hpositive)
      (permute_properRank layer view hdimension hproper) (by simp)
      hdisplayedCoordinate
      (by
        intro hbad
        exact hnotBad ((directBadStar_permuteWord_iff layer view
          lowerTerminal upperTerminal hdimension hlower hupper).1 hbad))
      ((direct_isLowerExtremalSeparatingProperRailCut_permute_iff cut view
        lowerTerminal upperTerminal hdimension hextremal.1.1).2 hextremal)
      ((direct_failedProperRailAt_permute_iff cut view lowerTerminal
        upperTerminal hdimension hextremal.1.1).2 hfailed)
  constructor
  · intro hnotSole
    apply (direct_hasGoodImmediateSuccessor_permute_iff cut view
      lowerTerminal upperTerminal hdimension hextremal.1.1).1
    exact hdisplayedOutcome.1 (by
      intro hsole
      exact hnotSole
        ((direct_isSoleSeparatingProperRailCut_permute_iff cut view
          lowerTerminal upperTerminal hdimension hextremal.1.1).1 hsole))
  · intro hsole
    apply direct_normalizedDiagonal_of_permute layer view lowerTerminal
      upperTerminal hproper hdimension hlower hupper
    exact hdisplayedOutcome.2
      ((direct_isSoleSeparatingProperRailCut_permute_iff cut view
        lowerTerminal upperTerminal hdimension hextremal.1.1).2 hsole)

/-- The collision disjunct in the repaired classification is contradictory
under its own `¬ BadStar` hypothesis. -/
theorem thinProperRailSoleDiagonal_of_classification
    (hclassification : ThinProperRailSoleFailureClassificationStatement') :
    ThinProperRailSoleDiagonalStatement := by
  intro layer left right hpositive hproper hdimension hleft hright hne hbad
    hthin lowerTerminal upperTerminal cut horientation hextremal hsole hfailed
  rcases hclassification layer left right hpositive hproper hdimension hleft
      hright hne hbad hthin lowerTerminal upperTerminal cut horientation
      hextremal hsole hfailed with hdiagonal | hcollision
  · exact hdiagonal
  · exact False.elim (hbad
      (badStar_of_normalizedInternalLengthTwoCollision layer left right
        hpositive hproper hdimension hleft hright hcollision))

/-- The strengthened sole residual implies the repaired classification by
choosing its diagonal disjunct. -/
theorem thinProperRailSoleClassification_of_diagonal
    (hdiagonal : ThinProperRailSoleDiagonalStatement) :
    ThinProperRailSoleFailureClassificationStatement' := by
  intro layer left right hpositive hproper hdimension hleft hright hne hbad
    hthin lowerTerminal upperTerminal cut horientation hextremal hsole hfailed
  exact Or.inl (hdiagonal layer left right hpositive hproper hdimension hleft
    hright hne hbad hthin lowerTerminal upperTerminal cut horientation
    hextremal hsole hfailed)

/-- The repaired sole classification and its direct diagonal strengthening
are equivalent at the intrinsic theorem boundary. -/
theorem thinProperRailSoleClassification_iff_diagonal :
    ThinProperRailSoleFailureClassificationStatement' ↔
      ThinProperRailSoleDiagonalStatement :=
  ⟨thinProperRailSoleDiagonal_of_classification,
    thinProperRailSoleClassification_of_diagonal⟩

/-- A concrete member of the normalized diagonal family witnesses that the
new sole conclusion is nonempty. -/
theorem normalizedDiagonalNormalForm_five :
    let layer : BoundedCompositionLayer :=
      { capacities := [5, 2, 3], rank := 5 }
    ThinProperRailNormalizedDiagonalNormalForm layer
      [1, 1, 3] [4, 1, 0] := by
  dsimp [ThinProperRailNormalizedDiagonalNormalForm]
  refine ⟨.view012, 5, by omega, ?_, Or.inl ⟨?_, ?_⟩⟩
  · rw [normalizePlanar_three_reflection]
    · rfl
    · omega
  · rw [normalizePlanarWord_three]
    · rfl
    all_goals omega
  · rw [normalizePlanarWord_three]
    · rfl
    all_goals omega

/-- Corrected assembler from exactly the two direct intrinsic outcomes. -/
theorem thinProperRailSelection_of_directRescue
    (hadjacent : ThinProperRailAdjacentRescueStatement)
    (hsole : ThinProperRailSoleDiagonalStatement) :
    ThinProperRailSelectionStatement :=
  thinProperRailSelection_of_repairedCompatibility
    ⟨hadjacent, thinProperRailSoleClassification_of_diagonal hsole⟩

/-- Root-facing planar selector from the same two direct intrinsic outcomes. -/
theorem planarSelection_of_directRescue
    (hadjacent : ThinProperRailAdjacentRescueStatement)
    (hsole : ThinProperRailSoleDiagonalStatement) :
    PlanarSelectionStatement :=
  planarSelection_of_thinProperRailSelection
    (thinProperRailSelection_of_directRescue hadjacent hsole)

/-- The intrinsic coordinate-permutation wrapper: a coordinate-zero direct
saturation theorem supplies both arbitrary-coordinate thin residuals. -/
private theorem directThinRailRescueStatements_of_saturation
    (hsaturation : DirectThinRailSaturationStatement) :
    ThinProperRailAdjacentRescueStatement ∧
      ThinProperRailSoleDiagonalStatement := by
  have houtcomes :=
    directThinRailOutcomes_of_saturation_allCoordinates hsaturation
      valueFiveThinRailOutcome
  constructor
  · intro layer left right hpositive hproper hdimension hleft hright hne hbad
      hthin lowerTerminal upperTerminal cut horientation hextremal hnotSole
      hfailed
    have horientedNotBad :
        ¬ layer.BadStar lowerTerminal upperTerminal := by
      rcases horientation with horientation | horientation
      · simpa [horientation.1, horientation.2] using hbad
      · intro horientedBad
        exact hbad (by
          simpa [horientation.1, horientation.2] using
            badStar_symm layer lowerTerminal upperTerminal horientedBad)
    exact (houtcomes layer lowerTerminal upperTerminal cut hpositive hproper
      hdimension horientedNotBad hextremal hfailed).1 hnotSole
  · intro layer left right hpositive hproper hdimension hleft hright hne hbad
      hthin lowerTerminal upperTerminal cut horientation hextremal hsole
      hfailed
    have horientedNotBad :
        ¬ layer.BadStar lowerTerminal upperTerminal := by
      rcases horientation with horientation | horientation
      · simpa [horientation.1, horientation.2] using hbad
      · intro horientedBad
        exact hbad (by
          simpa [horientation.1, horientation.2] using
            badStar_symm layer lowerTerminal upperTerminal horientedBad)
    have hdiagonal :=
      (houtcomes layer lowerTerminal upperTerminal cut hpositive hproper
        hdimension horientedNotBad hextremal hfailed).2 hsole
    rcases horientation with horientation | horientation
    · simpa [horientation.1, horientation.2] using hdiagonal
    · have hreversed :=
        normalizedDiagonal_symm layer lowerTerminal upperTerminal hdiagonal
      simpa [horientation.1, horientation.2] using hreversed

/-- Root-facing coordinate-permutation wrapper from direct saturation. -/
theorem planarSelection_of_directSaturation
    (hsaturation : DirectThinRailSaturationStatement) :
    PlanarSelectionStatement := by
  rcases directThinRailRescueStatements_of_saturation hsaturation with
    ⟨hadjacent, hsole⟩
  exact planarSelection_of_directRescue hadjacent hsole

theorem planarSelection : PlanarSelectionStatement :=
  planarSelection_of_directSaturation
    (directThinRailSaturation_preservation_of_cellResolution
      directSaturationCellResolution)

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
