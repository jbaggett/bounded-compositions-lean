/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarThinSelection

/-! # Traversal T2: active-normalization repair transport

This module lifts the resistant diagonal good cut from the actively normalized
parent back to the raw parent. It covers every coordinate display and both
endpoint orientations, exactly repairing the presentation mismatch documented
by the thin-rail counterexample.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-! ## Corrected active-parent compatibility boundary

The false raw-presentation classification remains in
`PlanarThinSelection`. The repaired alternatives use active normalization.
-/

/-- The resistant diagonal family on the normalized parent and endpoints. -/
def ThinProperRailNormalizedDiagonalNormalForm
    (layer : BoundedCompositionLayer) (left right : Vertex) : Prop :=
  ThinProperRailDiagonalNormalForm layer.normalizePlanar
    (layer.normalizePlanarWord left) (layer.normalizePlanarWord right)

/-- The collision alternative at the same normalized layer. -/
def ThinProperRailNormalizedInternalLengthTwoCollision
    (layer : BoundedCompositionLayer) (left right : Vertex) : Prop :=
  ThinProperRailInternalLengthTwoCollision layer.normalizePlanar
    (layer.normalizePlanarWord left) (layer.normalizePlanarWord right)

/-- Exact transport required to lift the normalized resistant diagonal cut. -/
def ThinProperRailNormalizedDiagonalTransportStatement : Prop :=
  ∀ layer : BoundedCompositionLayer, ∀ left right : Vertex,
    layer.PositiveCapacities →
    layer.ProperRank →
    layer.dimension = 3 →
    layer.IsVertex left →
    layer.IsVertex right →
    ThinProperRailNormalizedDiagonalNormalForm layer left right →
    layer.HasGoodSeparatingProperCut left right

/-- A normalized internal length-two collision is a raw-parent `BadStar`
obstruction. -/
theorem badStar_of_normalizedInternalLengthTwoCollision
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hcollision :
      ThinProperRailNormalizedInternalLengthTwoCollision layer left right) :
    layer.BadStar left right := by
  have hleftNormalized :=
    isVertex_normalizePlanarWord layer left hdimension hleft
  have hrightNormalized :=
    isVertex_normalizePlanarWord layer right hdimension hright
  have hdimensionNormalized : layer.normalizePlanar.dimension = 3 :=
    (normalizePlanar_isActivelyTrimmed layer hpositive hproper hdimension).1
  have hbadNormalized : layer.normalizePlanar.BadStar
      (layer.normalizePlanarWord left) (layer.normalizePlanarWord right) :=
    badStar_of_internalLengthTwoCollision layer.normalizePlanar
      (layer.normalizePlanarWord left) (layer.normalizePlanarWord right)
      hdimensionNormalized hleftNormalized hrightNormalized hcollision
  exact (badStar_normalizePlanarWord_iff layer left right hpositive hproper
    hdimension hleft hright).1 hbadNormalized

/-- Corrected sole classification with both alternatives on the normalized
parent. -/
def ThinProperRailSoleFailureClassificationStatement' : Prop :=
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
      ThinProperRailNormalizedDiagonalNormalForm layer left right ∨
        ThinProperRailNormalizedInternalLengthTwoCollision layer left right

/-- The repaired compatibility conjunction. -/
def ThinProperRailCompatibilityStatement' : Prop :=
  ThinProperRailAdjacentRescueStatement ∧
    ThinProperRailSoleFailureClassificationStatement'

private theorem repaired_hasGoodSeparatingProperCut_of_goodRailEdgeAt
    (layer : BoundedCompositionLayer)
    (left right lowerTerminal upperTerminal : Vertex) (cut : LayerCut layer)
    (horientation : (lowerTerminal = left ∧ upperTerminal = right) ∨
      (lowerTerminal = right ∧ upperTerminal = left))
    (hproper : IsSeparatingProperRailCut cut lowerTerminal upperTerminal)
    (hgood : HasGoodRailEdgeAt cut lowerTerminal upperTerminal) :
    layer.HasGoodSeparatingProperCut left right := by
  rcases hgood with
    ⟨lowerInterface, upperInterface, hedge, hlowerGood, hupperGood⟩
  exact ⟨lowerTerminal, upperTerminal, cut, lowerInterface, upperInterface,
    horientation, hproper.1, hproper.2.1, hproper.2.2, hedge,
    hlowerGood, hupperGood⟩

private theorem repaired_failedProperRailAt_of_not_hasGoodRailEdgeAt
    {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hnotGood : ¬ HasGoodRailEdgeAt cut lowerTerminal upperTerminal) :
    FailedProperRailAt cut lowerTerminal upperTerminal := by
  intro lowerInterface upperInterface hedge
  by_cases hlower : cut.lowerLayer.ECSRejected lowerTerminal lowerInterface
  · exact Or.inl hlower
  · by_cases hupper : cut.upperLayer.ECSRejected
        (cut.translateUpper upperInterface) (cut.translateUpper upperTerminal)
    · exact Or.inr hupper
    · exact False.elim (hnotGood
        ⟨lowerInterface, upperInterface, hedge, hlower, hupper⟩)

private theorem repaired_exists_lowerExtremalSeparatingProperRailCut
    {layer : BoundedCompositionLayer} (base : LayerCut layer)
    (lowerTerminal upperTerminal : Vertex)
    (hbase : IsSeparatingProperRailCut base lowerTerminal upperTerminal) :
    ∃ cut : LayerCut layer,
      cut.coordinate = base.coordinate ∧
      IsLowerExtremalSeparatingProperRailCut
        cut lowerTerminal upperTerminal := by
  classical
  let P : Nat → Prop := fun n => ∃ cut : LayerCut layer,
    cut.coordinate = base.coordinate ∧ cut.cut = n ∧
      IsSeparatingProperRailCut cut lowerTerminal upperTerminal
  have hP : ∃ n, P n := ⟨base.cut, base, rfl, rfl, hbase⟩
  obtain ⟨cut, hcoordinate, hcut, hproper⟩ := Nat.find_spec hP
  refine ⟨cut, hcoordinate, hproper, ?_⟩
  intro other hotherCoordinate hotherProper
  have hotherP : P other.cut :=
    ⟨other, hotherCoordinate.trans hcoordinate, rfl, hotherProper⟩
  have hminimal := Nat.find_min' hP hotherP
  rw [hcut]
  exact hminimal

/-- Assemble the corrected compatibility pair with diagonal transport. -/
theorem thinProperRailSelection_of_compatibility'
    (htransport : ThinProperRailNormalizedDiagonalTransportStatement)
    (hcompatibility : ThinProperRailCompatibilityStatement') :
    ThinProperRailSelectionStatement := by
  intro layer left right hpositive hproper hdimension hleft hright hne hbad
    hthin hseparating
  rcases hseparating with
    ⟨lowerTerminal, upperTerminal, base, horientation, hseparates, ht0, ht1⟩
  have hbase : IsSeparatingProperRailCut base lowerTerminal upperTerminal :=
    ⟨hseparates, ht0, ht1⟩
  obtain ⟨first, _, hfirstExtremal⟩ :=
    repaired_exists_lowerExtremalSeparatingProperRailCut base lowerTerminal
      upperTerminal hbase
  by_cases hfirstGood : HasGoodRailEdgeAt first lowerTerminal upperTerminal
  · exact repaired_hasGoodSeparatingProperCut_of_goodRailEdgeAt layer left right
      lowerTerminal upperTerminal first horientation hfirstExtremal.1 hfirstGood
  · have hfirstFailed := repaired_failedProperRailAt_of_not_hasGoodRailEdgeAt
      first lowerTerminal upperTerminal hfirstGood
    by_cases hsole :
        IsSoleSeparatingProperRailCut first lowerTerminal upperTerminal
    · rcases hcompatibility.2 layer left right hpositive hproper hdimension
        hleft hright hne hbad hthin lowerTerminal upperTerminal first
        horientation hfirstExtremal hsole hfirstFailed with hnormal | hcollision
      · exact htransport layer left right hpositive hproper hdimension hleft
          hright hnormal
      · exact False.elim (hbad
          (badStar_of_normalizedInternalLengthTwoCollision layer left right
            hpositive hproper hdimension hleft hright hcollision))
    · rcases hcompatibility.1 layer left right hpositive hproper hdimension
        hleft hright hne hbad hthin lowerTerminal upperTerminal first
        horientation hfirstExtremal hsole hfirstFailed with
        ⟨rescued, _, hrescuedProper, hrescuedGood⟩
      exact repaired_hasGoodSeparatingProperCut_of_goodRailEdgeAt layer left
        right lowerTerminal upperTerminal rescued horientation hrescuedProper
        hrescuedGood


set_option maxHeartbeats 1000000 in
-- Explicit three-coordinate normalization requires arithmetic case splitting.
/-- Active normalization commutes with every three-coordinate display. -/
theorem normalizePlanar_permute
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3) (hproper : layer.ProperRank) :
    (layer.permute view).normalizePlanar = layer.normalizePlanar.permute view := by
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  change capacities = [a, b, c] at hcapacities
  subst capacities
  simp [ProperRank, totalCapacity] at hproper
  have hraw := normalizePlanar_three_reflection a b c rank (by omega)
  cases view <;>
    rw [hraw] <;>
    dsimp [BoundedCompositionLayer.permute,
      OrderedPlanarView.permuteWord, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] <;>
    rw [normalizePlanar_three_reflection] <;>
    (try simp) <;> omega

set_option maxHeartbeats 1000000 in
-- Explicit three-coordinate normalization requires arithmetic case splitting.
/-- Normalizing a vertex word commutes with every three-coordinate display. -/
theorem normalizePlanarWord_permute
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (word : Vertex) (hdimension : layer.dimension = 3)
    (hword : layer.IsVertex word) :
    (layer.permute view).normalizePlanarWord (view.permuteWord word) =
      view.permuteWord (layer.normalizePlanarWord word) := by
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  change capacities = [a, b, c] at hcapacities
  subst capacities
  rcases (isVertex_iff_of_three_capacities
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
    word a b c rfl).1 hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  have hraw := normalizePlanarWord_three a b c rank x y z hx hy hz (by
    simpa using hsum)
  rw [hraw]
  cases view <;>
    dsimp [BoundedCompositionLayer.permute,
      OrderedPlanarView.permuteWord, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] <;>
    rw [normalizePlanarWord_three] <;>
    simp at hsum ⊢ <;> omega

set_option maxHeartbeats 1000000 in
-- Explicit three-coordinate normalization requires arithmetic case splitting.
private theorem normalizedDiagonal_upper_normalize
    (a b c rank m l0 l1 l2 n : Nat)
    (hl0 : l0 = rank - (b + c))
    (hl1 : l1 = rank - (a + c))
    (hl2 : l2 = rank - (a + b))
    (hn : n = rank - l0 - l1 - l2)
    (hnm : n = m)
    (hcap0 : min (a - l0) n = m)
    (hcap1 : min (b - l1) n = 2)
    (hcap2 : min (c - l2) n = 3)
    (hm : 5 ≤ m) :
    ({ capacities := [a - (l0 + (m - 4)) - 1, b, c],
        rank := rank - (l0 + (m - 4)) - 1 } :
      BoundedCompositionLayer).normalizePlanar =
      ({ capacities := [3, 2, 3], rank := 3 } :
        BoundedCompositionLayer) := by
  rw [normalizePlanar_three_reflection]
  · simp [min_def] at hcap0 hcap1 hcap2 ⊢
    split_ifs at hcap0 hcap1 hcap2 ⊢ <;> omega
  · omega

set_option maxHeartbeats 1000000 in
-- Explicit three-coordinate normalization requires arithmetic case splitting.
private theorem normalizedDiagonal_upper_words
    (a b c rank m l0 l1 l2 n : Nat)
    (htotal : rank ≤ a + b + c)
    (hl0 : l0 = rank - (b + c))
    (hl1 : l1 = rank - (a + c))
    (hl2 : l2 = rank - (a + b))
    (hn : n = rank - l0 - l1 - l2)
    (hnm : n = m)
    (hcap0 : min (a - l0) n = m)
    (hcap1 : min (b - l1) n = 2)
    (hcap2 : min (c - l2) n = 3)
    (hm : 5 ≤ m) :
    let upper : BoundedCompositionLayer :=
      { capacities := [a - (l0 + (m - 4)) - 1, b, c],
        rank := rank - (l0 + (m - 4)) - 1 }
    upper.normalizePlanarWord [0, l1 + 2, l2 + 1] = [0, 2, 1] ∧
      upper.normalizePlanarWord [2, l1 + 1, l2] = [2, 1, 0] := by
  dsimp
  have ha : l0 + m ≤ a := by
    simp [min_def] at hcap0
    split_ifs at hcap0 <;> omega
  have hb : l1 + 2 ≤ b := by
    simp [min_def] at hcap1
    split_ifs at hcap1 <;> omega
  have hc : l2 + 3 ≤ c := by
    simp [min_def] at hcap2
    split_ifs at hcap2 <;> omega
  have hrank : l0 + l1 + l2 + m = rank := by omega
  have hupperCap : 2 ≤ a - (l0 + (m - 4)) - 1 := by omega
  have hupperRank : rank - (l0 + (m - 4)) - 1 = l1 + l2 + 3 := by
    omega
  have hminimum0 :
      rank - (l0 + (m - 4)) - 1 - (b + c) = 0 := by omega
  have hminimum1 :
      rank - (l0 + (m - 4)) - 1 -
        (a - (l0 + (m - 4)) - 1 + c) = l1 := by omega
  have hminimum2 :
      rank - (l0 + (m - 4)) - 1 -
        (a - (l0 + (m - 4)) - 1 + b) = l2 := by omega
  constructor <;> rw [normalizePlanarWord_three]
  all_goals try simp only [hminimum0, hminimum1, hminimum2, Nat.sub_zero]
  all_goals try simp
  all_goals omega

set_option maxHeartbeats 2000000 in
-- The raw diagonal lift constructs and checks both recursive halves.
private theorem canonicalNormalizedDiagonal_hasGoodSeparatingProperCut
    (layer : BoundedCompositionLayer) (left right : Vertex) (m : Nat)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hm : 5 ≤ m)
    (hnormal : layer.normalizePlanar =
      ({ capacities := [m, 2, 3], rank := m } :
        BoundedCompositionLayer))
    (hleftNormal : layer.normalizePlanarWord left = [m - 4, 1, 3])
    (hrightNormal : layer.normalizePlanarWord right = [m - 1, 1, 0]) :
    layer.HasGoodSeparatingProperCut left right := by
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  change capacities = [a, b, c] at hcapacities
  subst capacities
  let l0 := rank - (b + c)
  let l1 := rank - (a + c)
  let l2 := rank - (a + b)
  let n := rank - l0 - l1 - l2
  have htotal : rank ≤ a + b + c := by
    have htotal' := Nat.le_of_lt hproper.2
    simp [totalCapacity] at htotal'
    omega
  have hnormalFormula := normalizePlanar_three_reflection a b c rank htotal
  rw [hnormalFormula] at hnormal
  have hn : n = m := by
    have := congrArg BoundedCompositionLayer.rank hnormal
    simpa [n, l0, l1, l2] using this
  have hcap0 : min (a - l0) n = m := by
    have := congrArg (fun current : BoundedCompositionLayer =>
      current.capacity 0) hnormal
    simpa [capacity, n, l0, l1, l2] using this
  have hcap1 : min (b - l1) n = 2 := by
    have := congrArg (fun current : BoundedCompositionLayer =>
      current.capacity 1) hnormal
    simpa [capacity, n, l0, l1, l2] using this
  have hcap2 : min (c - l2) n = 3 := by
    have := congrArg (fun current : BoundedCompositionLayer =>
      current.capacity 2) hnormal
    simpa [capacity, n, l0, l1, l2] using this
  have ha : l0 + m ≤ a := by
    simp [min_def] at hcap0
    split_ifs at hcap0 <;> omega
  have hb : l1 + 2 ≤ b := by
    simp [min_def] at hcap1
    split_ifs at hcap1 <;> omega
  have hc : l2 + 3 ≤ c := by
    simp [min_def] at hcap2
    split_ifs at hcap2 <;> omega
  have hrank : l0 + l1 + l2 + m = rank := by
    dsimp [n] at hn
    omega
  rcases (isVertex_iff_of_three_capacities
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      left a b c rfl).1 hleft with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  rw [normalizePlanarWord_three a b c rank x y z hx hy hz hsum] at hleftNormal
  simp at hleftNormal
  have hxLower : l0 ≤ x := by
    have := coordinateMinimum_le_coordinate_of_isVertex
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      0 [x, y, z] (by simp [dimension]) (by omega) hleft
    simp [coordinateMinimum, totalCapacity, capacity, coordinate] at this
    dsimp [l0]
    omega
  have hyLower : l1 ≤ y := by
    have := coordinateMinimum_le_coordinate_of_isVertex
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      1 [x, y, z] (by simp [dimension]) (by omega) hleft
    simp [coordinateMinimum, totalCapacity, capacity, coordinate] at this
    dsimp [l1]
    omega
  have hzLower : l2 ≤ z := by
    have := coordinateMinimum_le_coordinate_of_isVertex
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      2 [x, y, z] (by simp [dimension]) (by omega) hleft
    simp [coordinateMinimum, totalCapacity, capacity, coordinate] at this
    dsimp [l2]
    omega
  have hleftRaw : [x, y, z] = [l0 + (m - 4), l1 + 1, l2 + 3] := by
    simp
    omega
  rcases (isVertex_iff_of_three_capacities
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      right a b c rfl).1 hright with ⟨u, hu, v, hv, w, hw, rfl, hsumRight⟩
  rw [normalizePlanarWord_three a b c rank u v w hu hv hw hsumRight]
      at hrightNormal
  simp at hrightNormal
  have huLower : l0 ≤ u := by
    have := coordinateMinimum_le_coordinate_of_isVertex
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      0 [u, v, w] (by simp [dimension]) (by omega) hright
    simp [coordinateMinimum, totalCapacity, capacity, coordinate] at this
    dsimp [l0]
    omega
  have hvLower : l1 ≤ v := by
    have := coordinateMinimum_le_coordinate_of_isVertex
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      1 [u, v, w] (by simp [dimension]) (by omega) hright
    simp [coordinateMinimum, totalCapacity, capacity, coordinate] at this
    dsimp [l1]
    omega
  have hwLower : l2 ≤ w := by
    have := coordinateMinimum_le_coordinate_of_isVertex
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      2 [u, v, w] (by simp [dimension]) (by omega) hright
    simp [coordinateMinimum, totalCapacity, capacity, coordinate] at this
    dsimp [l2]
    omega
  have hrightRaw : [u, v, w] = [l0 + (m - 1), l1 + 1, l2] := by
    simp
    omega
  let lowerTerminal : Vertex := [l0 + (m - 4), l1 + 1, l2 + 3]
  let upperTerminal : Vertex := [l0 + (m - 1), l1 + 1, l2]
  let lowerInterface : Vertex := [l0 + (m - 4), l1 + 2, l2 + 2]
  let upperInterface : Vertex := [l0 + (m - 3), l1 + 2, l2 + 1]
  let current : LayerCut
      ({ capacities := [a, b, c], rank := rank } :
        BoundedCompositionLayer) :=
    { coordinate := 0
      coordinate_lt_dimension := by simp [dimension]
      cut := l0 + (m - 4)
      cut_lt_capacity := by simp [capacity]; omega }
  have hlowerTerminal :
      ({ capacities := [a, b, c], rank := rank } :
        BoundedCompositionLayer).IsVertex lowerTerminal := by
    apply (isVertex_iff_of_three_capacities _ _ a b c rfl).2
    refine ⟨_, by omega, _, by omega, _, by omega, rfl, ?_⟩
    simp [lowerTerminal]
    omega
  have hupperTerminal :
      ({ capacities := [a, b, c], rank := rank } :
        BoundedCompositionLayer).IsVertex upperTerminal := by
    apply (isVertex_iff_of_three_capacities _ _ a b c rfl).2
    refine ⟨_, by omega, _, by omega, _, by omega, rfl, ?_⟩
    simp [upperTerminal]
    omega
  have hlowerInterface :
      ({ capacities := [a, b, c], rank := rank } :
        BoundedCompositionLayer).IsVertex lowerInterface := by
    apply (isVertex_iff_of_three_capacities _ _ a b c rfl).2
    refine ⟨_, by omega, _, by omega, _, by omega, rfl, ?_⟩
    simp [lowerInterface]
    omega
  have hupperInterface :
      ({ capacities := [a, b, c], rank := rank } :
        BoundedCompositionLayer).IsVertex upperInterface := by
    apply (isVertex_iff_of_three_capacities _ _ a b c rfl).2
    refine ⟨_, by omega, _, by omega, _, by omega, rfl, ?_⟩
    simp [upperInterface]
    omega
  have hseparates : current.Separates lowerTerminal upperTerminal := by
    exact ⟨⟨hlowerTerminal, by simp [current, lowerTerminal, coordinate]⟩,
      ⟨hupperTerminal, by simp [current, upperTerminal, coordinate]; omega⟩⟩
  have ht0 :
      ({ capacities := [a, b, c], rank := rank } :
        BoundedCompositionLayer).t0 current.coordinate < current.cut := by
    simp [current, t0, totalCapacity, capacity, l0]
    omega
  have hcapacityNormalized :=
    capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum
      ({ capacities := [a, b, c], rank := rank } :
        BoundedCompositionLayer) 0 (by simp [dimension]) (by omega) hproper
  rw [hnormalFormula, hnormal] at hcapacityNormalized
  have hmaximum : min a rank = l0 + m := by
    simp [capacity, coordinateMaximum, coordinateMinimum, totalCapacity, l0]
      at hcapacityNormalized
    have hminimumLeMaximum := coordinateMinimum_le_coordinate_of_isVertex
      ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
      0 lowerTerminal (by simp [dimension]) (by omega) hlowerTerminal
    simp [coordinateMinimum, coordinateMaximum, totalCapacity, capacity,
      coordinate, lowerTerminal, l0] at hminimumLeMaximum
    omega
  have ht1 : current.cut + 1 <
      ({ capacities := [a, b, c], rank := rank } :
        BoundedCompositionLayer).t1 current.coordinate := by
    simp [current, t1, capacity, hmaximum]
    omega
  have hedge : current.CrossingEdge lowerInterface upperInterface := by
    have hxStep : l0 + (m - 4) + 1 = l0 + (m - 3) := by omega
    have hzStep : l2 + 2 - 1 = l2 + 1 := by omega
    have hupperInterface' :
        ({ capacities := [a, b, c], rank := rank } :
          BoundedCompositionLayer).IsVertex
          [l0 + (m - 4) + 1, l1 + 2, l2 + 2 - 1] := by
      rw [hxStep, hzStep]
      exact hupperInterface
    simpa [lowerInterface, upperInterface, hxStep, hzStep] using
      (crossingEdge_zero_gain_loss_two
        ({ capacities := [a, b, c], rank := rank } :
          BoundedCompositionLayer)
        (l0 + (m - 4)) (l1 + 2) (l2 + 2) current
        (by simp [dimension]) rfl rfl hlowerInterface hupperInterface'
        (by omega))
  have hlowerGood : ¬ current.lowerLayer.ECSRejected
      lowerTerminal lowerInterface := by
    intro hrejected
    rcases hrejected with hequal | hcorridor | hsmall
    · simp [lowerTerminal, lowerInterface] at hequal
    · have hbad : current.lowerLayer.BadStar lowerTerminal lowerInterface :=
        Or.inl hcorridor
      exact (not_badStar_of_distinct_max_coordinate current.lowerLayer
        lowerTerminal lowerInterface
        (current.lowerLayer_dimension.trans (by simp [dimension]))
        (current.lowerLayer_isVertex_of_onLowerSide lowerTerminal hseparates.1)
        (current.lowerLayer_isVertex_of_onLowerSide lowerInterface
          ⟨hlowerInterface, by rw [hedge.2.1]⟩)
        (by
          rw [current.lowerLayer_capacity_self]
          simp [current, lowerTerminal, coordinate])
        (by
          rw [current.lowerLayer_capacity_self]
          simp [current, lowerInterface, coordinate])
        (by simp [lowerTerminal, lowerInterface])) hbad
    · have hbad : current.lowerLayer.BadStar lowerTerminal lowerInterface :=
        Or.inr hsmall
      exact (not_badStar_of_distinct_max_coordinate current.lowerLayer
        lowerTerminal lowerInterface
        (current.lowerLayer_dimension.trans (by simp [dimension]))
        (current.lowerLayer_isVertex_of_onLowerSide lowerTerminal hseparates.1)
        (current.lowerLayer_isVertex_of_onLowerSide lowerInterface
          ⟨hlowerInterface, by rw [hedge.2.1]⟩)
        (by
          rw [current.lowerLayer_capacity_self]
          simp [current, lowerTerminal, coordinate])
        (by
          rw [current.lowerLayer_capacity_self]
          simp [current, lowerInterface, coordinate])
        (by simp [lowerTerminal, lowerInterface])) hbad
  have hupperLayer : current.upperLayer =
      ({ capacities := [a - (l0 + (m - 4)) - 1, b, c],
          rank := rank - (l0 + (m - 4)) - 1 } :
        BoundedCompositionLayer) := by
    rfl
  have hinterfaceTranslate : current.translateUpper upperInterface =
      [0, l1 + 2, l2 + 1] := by
    simp [current, upperInterface, LayerCut.translateUpper, coordinate,
      replaceAt]
    omega
  have hterminalTranslate : current.translateUpper upperTerminal =
      [2, l1 + 1, l2] := by
    simp [current, upperTerminal, LayerCut.translateUpper, coordinate,
      replaceAt]
    omega
  have hupperNormalized : current.upperLayer.normalizePlanar =
      ({ capacities := [3, 2, 3], rank := 3 } :
        BoundedCompositionLayer) := by
    rw [hupperLayer]
    exact normalizedDiagonal_upper_normalize a b c rank m l0 l1 l2 n
      rfl rfl rfl rfl hn hcap0 hcap1 hcap2 hm
  have hupperWords :
      current.upperLayer.normalizePlanarWord
          (current.translateUpper upperInterface) = [0, 2, 1] ∧
        current.upperLayer.normalizePlanarWord
          (current.translateUpper upperTerminal) = [2, 1, 0] := by
    rw [hupperLayer, hinterfaceTranslate, hterminalTranslate]
    exact normalizedDiagonal_upper_words a b c rank m l0 l1 l2 n htotal
      rfl rfl rfl rfl hn hcap0 hcap1 hcap2 hm
  have hupperHalfPositive := upperLayer_positiveCapacities
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
    current hpositive ht1
  have hupperHalfProper := upperLayer_properRank
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
    current hproper ht1
  have hupperInterfaceVertex :=
    current.upperLayer_isVertex_translateUpper upperInterface
      ⟨hupperInterface, by rw [hedge.2.2]; omega⟩
  have hupperTerminalVertex :=
    current.upperLayer_isVertex_translateUpper upperTerminal hseparates.2
  have hupperGood : ¬ current.upperLayer.ECSRejected
      (current.translateUpper upperInterface)
      (current.translateUpper upperTerminal) := by
    intro hrejected
    rcases hrejected with hequal | hcorridor | hsmall
    · rw [hinterfaceTranslate, hterminalTranslate] at hequal
      simp at hequal
    · apply diagonalUpper_ecs_uncovered
      have hbadNormalized := (badStar_normalizePlanarWord_iff current.upperLayer
        (current.translateUpper upperInterface)
        (current.translateUpper upperTerminal) hupperHalfPositive
        hupperHalfProper (current.upperLayer_dimension.trans (by simp [dimension]))
        hupperInterfaceVertex hupperTerminalVertex).2 (Or.inl hcorridor)
      rw [hupperNormalized, hupperWords.1, hupperWords.2] at hbadNormalized
      exact Or.inr hbadNormalized
    · apply diagonalUpper_ecs_uncovered
      have hsmallNormalized := (smallFactorStar_normalizePlanarWord_iff current.upperLayer
        (current.translateUpper upperInterface)
        (current.translateUpper upperTerminal) hupperHalfPositive
        hupperHalfProper (current.upperLayer_dimension.trans (by simp [dimension]))
        hupperInterfaceVertex hupperTerminalVertex).2 hsmall
      rw [hupperNormalized, hupperWords.1, hupperWords.2] at hsmallNormalized
      exact Or.inr (Or.inr hsmallNormalized)
  rw [hleftRaw, hrightRaw]
  exact ⟨lowerTerminal, upperTerminal, current, lowerInterface, upperInterface,
    Or.inl ⟨rfl, rfl⟩, hseparates, ht0, ht1, hedge, hlowerGood, hupperGood⟩

set_option maxHeartbeats 3000000 in
-- This wrapper covers all six displays and both endpoint orientations.
/-- The normalized resistant diagonal good cut lifts to the raw parent for all
coordinate displays and both endpoint orientations. -/
theorem thinProperRailNormalizedDiagonalTransport :
    ThinProperRailNormalizedDiagonalTransportStatement := by
  intro layer left right hpositive hproper hdimension hleft hright hform
  rcases hform with ⟨view, m, hm, hlayer, horientation⟩
  have hdisplayedPositive := permute_positiveCapacities layer view
    hdimension hpositive
  have hdisplayedProper := permute_properRank layer view hdimension hproper
  have hdisplayedDimension : (layer.permute view).dimension = 3 := by simp
  have hdisplayedLeft := isVertex_permuteWord layer view left hdimension hleft
  have hdisplayedRight := isVertex_permuteWord layer view right hdimension hright
  have hdisplayedNormal : (layer.permute view).normalizePlanar =
      ({ capacities := [m, 2, 3], rank := m } :
        BoundedCompositionLayer) := by
    rw [normalizePlanar_permute layer view hdimension hproper]
    exact hlayer
  have hleftCommute := normalizePlanarWord_permute layer view left
    hdimension hleft
  have hrightCommute := normalizePlanarWord_permute layer view right
    hdimension hright
  have hdisplayedGood : (layer.permute view).HasGoodSeparatingProperCut
      (view.permuteWord left) (view.permuteWord right) := by
    rcases horientation with hforward | hreverse
    · apply canonicalNormalizedDiagonal_hasGoodSeparatingProperCut
        (layer.permute view) (view.permuteWord left)
        (view.permuteWord right) m hdisplayedPositive hdisplayedProper
        hdisplayedDimension hdisplayedLeft hdisplayedRight hm hdisplayedNormal
      · rw [hleftCommute]
        exact hforward.1
      · rw [hrightCommute]
        exact hforward.2
    · apply hasGoodSeparatingProperCut_swap
      apply canonicalNormalizedDiagonal_hasGoodSeparatingProperCut
        (layer.permute view) (view.permuteWord right)
        (view.permuteWord left) m hdisplayedPositive hdisplayedProper
        hdisplayedDimension hdisplayedRight hdisplayedLeft hm hdisplayedNormal
      · rw [hrightCommute]
        exact hreverse.2
      · rw [hleftCommute]
        exact hreverse.1
  exact (hasGoodSeparatingProperCut_permute_iff layer view left right
    hdimension hleft hright).1 hdisplayedGood


/-- With the normalization transport discharged, corrected compatibility is
sufficient for the complete thin proper-rail selection statement. -/
theorem thinProperRailSelection_of_repairedCompatibility
    (hcompatibility : ThinProperRailCompatibilityStatement') :
    ThinProperRailSelectionStatement :=
  thinProperRailSelection_of_compatibility'
    thinProperRailNormalizedDiagonalTransport hcompatibility

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
