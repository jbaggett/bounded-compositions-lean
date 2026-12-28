/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarE22Witness

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- Closed three-coordinate normalization in terms of the three lower
offsets. -/
theorem normalizePlanar_three_raw (a b c rank : Nat)
    (htotal : rank ≤ a + b + c) :
    let l₀ := rank - (b + c)
    let l₁ := rank - (a + c)
    let l₂ := rank - (a + b)
    let normalizedRank := rank - l₀ - l₁ - l₂
    ({ capacities := [a, b, c], rank := rank } :
        BoundedCompositionLayer).normalizePlanar =
      { capacities :=
          [min (a - l₀) normalizedRank, min (b - l₁) normalizedRank,
            min (c - l₂) normalizedRank],
        rank := normalizedRank } := by
  dsimp
  rw [normalizePlanar, trimPlanar_three _ _ _ _ htotal,
    clipPlanar_three]
  omega

/-- The first E211 cut has a uniform normalized upper presentation.  The
capacities `b₁` and `b₂` are retained before the final upper-slack clipping,
because the finite Bad* residues are stated in that presentation. -/
theorem e211_upper_normalize
    (a b c rank x v w : Nat)
    (hxa : x + 2 ≤ a) (hvb : v + 1 ≤ b) (hwc : w + 1 ≤ c)
    (hsourceSum : x + (v + 1) + (w + 1) = rank)
    (hzeroLower : x = rank - (b + c))
    (hzeroUpper : x + 2 = min a rank) :
    let l₁ := rank - (a + c)
    let l₂ := rank - (a + b)
    let normalizedRank := rank - x - l₁ - l₂
    let b₁ := min (b - l₁) normalizedRank
    let b₂ := min (c - l₂) normalizedRank
    ({ capacities := [a - x - 1, b, c], rank := rank - x - 1 } :
        BoundedCompositionLayer).normalizePlanar =
      ({ capacities := [1, b₁, b₂], rank := normalizedRank - 1 } :
        BoundedCompositionLayer).clipPlanar := by
  dsimp
  have hminimumZero : rank - x - 1 - (b + c) = 0 := by omega
  have hminimumOne :
      rank - x - 1 - (a - x - 1 + c) = rank - (a + c) := by
    omega
  have hminimumTwo :
      rank - x - 1 - (a - x - 1 + b) = rank - (a + b) := by
    omega
  rw [normalizePlanar_three_raw, clipPlanar_three]
  · change BoundedCompositionLayer.mk _ _ = BoundedCompositionLayer.mk _ _
    simp only [hminimumZero, hminimumOne, hminimumTwo, Nat.sub_zero]
    have hfirst :
        min (a - x - 1)
            (rank - x - 1 - (rank - (a + c)) - (rank - (a + b))) =
          min 1 (rank - x - (rank - (a + c)) - (rank - (a + b)) - 1) := by
      simp [min_def]
      split_ifs <;> omega
    rw [hfirst]
    simp [min_assoc, min_left_comm, min_comm]
    omega
  · omega
  · omega

/-- Normal coordinates of a translated word in the first E211 upper half. -/
theorem e211_upper_normalizeWord
    (a b c rank x q y z : Nat)
    (hxa : x + 2 ≤ a) (hq : q ≤ a - x - 1)
    (hy : y ≤ b) (hz : z ≤ c)
    (hsum : q + y + z = rank - x - 1)
    (hzeroLower : x = rank - (b + c)) :
    ({ capacities := [a - x - 1, b, c], rank := rank - x - 1 } :
        BoundedCompositionLayer).normalizePlanarWord [q, y, z] =
      [q, y - (rank - (a + c)), z - (rank - (a + b))] := by
  have hminimumZero : rank - x - 1 - (b + c) = 0 := by omega
  have hminimumOne :
      rank - x - 1 - (a - x - 1 + c) = rank - (a + c) := by
    omega
  have hminimumTwo :
      rank - x - 1 - (a - x - 1 + b) = rank - (a + b) := by
    omega
  rw [normalizePlanarWord_three]
  all_goals try omega
  simp [hminimumZero, hminimumOne, hminimumTwo]

/-- Displaying an E211 template makes it the canonical `view012` template. -/
theorem isE211CornerTemplate_permute_to_view012
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target) :
    IsE211CornerTemplate layer view source target ↔
      IsE211CornerTemplate (layer.permute view) .view012
        (view.permuteWord source) (view.permuteWord target) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have hsourceLength := (layer.isVertex_length source hsource).trans hdimension
  have htargetLength := (layer.isVertex_length target htarget).trans hdimension
  rcases List.length_eq_three.mp hsourceLength with ⟨x, y, z, rfl⟩
  rcases List.length_eq_three.mp htargetLength with ⟨u, v, w, rfl⟩
  cases view <;>
    simp [IsE211CornerTemplate, IsE211Difference, permute, hcapacities,
      OrderedPlanarView.permuteWord, coordinate, t0, t1, totalCapacity,
      capacity, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]

/-- The E211 template is symmetric in its two unit-loss coordinates. -/
theorem isE211CornerTemplate_view021_iff_view012
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target) :
    IsE211CornerTemplate layer .view021 source target ↔
      IsE211CornerTemplate layer .view012 source target := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have hsourceLength := (layer.isVertex_length source hsource).trans hdimension
  have htargetLength := (layer.isVertex_length target htarget).trans hdimension
  rcases List.length_eq_three.mp hsourceLength with ⟨x, y, z, rfl⟩
  rcases List.length_eq_three.mp htargetLength with ⟨u, v, w, rfl⟩
  simp [IsE211CornerTemplate, IsE211Difference, permute, hcapacities,
    OrderedPlanarView.permuteWord, coordinate, t0, t1, totalCapacity,
    capacity, OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate,
    OrderedPlanarView.residualCoordinate, and_left_comm, and_comm, or_comm,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- Swapping the two unit-loss coordinates transports their lower/upper side
bits exactly as expected. -/
theorem e211_view021_side_transport
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target) :
    (((layer.permute .view021).coordinate
          (OrderedPlanarView.view021.permuteWord target) 1 =
        (layer.permute .view021).t0 1) ↔
      layer.coordinate target 2 = layer.t0 2) ∧
    (((layer.permute .view021).coordinate
          (OrderedPlanarView.view021.permuteWord source) 2 =
        (layer.permute .view021).t1 2) ↔
      layer.coordinate source 1 = layer.t1 1) ∧
    (((layer.permute .view021).coordinate
          (OrderedPlanarView.view021.permuteWord target) 2 =
        (layer.permute .view021).t0 2) ↔
      layer.coordinate target 1 = layer.t0 1) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have hsourceLength := (layer.isVertex_length source hsource).trans hdimension
  have htargetLength := (layer.isVertex_length target htarget).trans hdimension
  rcases List.length_eq_three.mp hsourceLength with ⟨x, y, z, rfl⟩
  rcases List.length_eq_three.mp htargetLength with ⟨u, v, w, rfl⟩
  simp [permute, hcapacities, OrderedPlanarView.permuteWord, coordinate, t0,
    t1, totalCapacity, capacity, OrderedPlanarView.rowCoordinate,
    OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- The mixed E211 upper pair is Bad*-negative.  The only small bounded
profiles are discharged by reflection; the large range is excluded by the
length of every literal row profile. -/
theorem e211_lh_upper_not_badStar
    (b₁ b₂ : Nat) (hb₁ : 1 ≤ b₁) (hb₂ : 2 ≤ b₂)
    (hclose₁ : b₁ ≤ b₂ + 1) (hclose₂ : b₂ ≤ b₁ + 1) :
    let upper : BoundedCompositionLayer :=
      { capacities := [1, b₁, b₂], rank := b₂ }
    let kappa := b₂ + 1 - b₁
    let interface : Vertex :=
      if b₁ = 2 then [0, b₁, kappa - 1]
      else [0, b₁ - 1, kappa]
    ¬ upper.BadStar interface [1, 0, b₂ - 1] := by
  dsimp
  rintro (hcorridor | hsmall)
  · rcases hcorridor with
      ⟨_, _, _, _, view, _, hrow, hlower, _, _, _⟩
    split_ifs at hrow hlower <;> cases view <;>
      simp [coordinate, rowLower, capacity, totalCapacity,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate] at hrow hlower <;> omega
  · by_cases hpair : (b₁ = 2 ∧ b₂ = 3) ∨ (b₁ = 4 ∧ b₂ = 4) ∨
        (b₁ = 4 ∧ b₂ = 5) ∨ (b₁ = 5 ∧ b₂ = 4)
    · exact e211_lh_upper_smallFactorStar_residue b₁ b₂ hpair hsmall
    · by_cases hsmallRange : b₁ ≤ 5
      · have hb₂Upper : b₂ ≤ 6 := by omega
        interval_cases b₁ <;> interval_cases b₂
        all_goals first | omega | exact
          (smallFactorStarB_eq_false_iff _ _ _).1 (by decide) hsmall
      · rcases hsmall with
          ⟨_, _, _, _, _, view, _, literal, hliteral, hprofile, _⟩
        have hlength := congrArg List.length hprofile
        simp only [badStarLiteralRows, List.mem_cons, List.not_mem_nil,
          or_false] at hliteral
        rcases hliteral with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        all_goals cases view
        all_goals simp [rowProfile, rowValues, rowLower, rowUpper, capacity,
          totalCapacity, OrderedPlanarView.rowCoordinate,
          OrderedPlanarView.columnCoordinate,
          OrderedPlanarView.residualCoordinate] at hlength
        all_goals omega

/-- The three surviving LL upper pairs, assembled from the landed finite
residues and the (extreme-row) Corridor exclusion. -/
theorem e211_ll_upper_not_badStar
    (b₁ b₂ : Nat) (hb₁ : 1 ≤ b₁) (hb₁' : b₁ ≤ 2)
    (hb₂ : 1 ≤ b₂) (hb₂' : b₂ ≤ 2)
    (hnotTriangle : ¬ (b₁ = 2 ∧ b₂ = 2)) :
    let upper : BoundedCompositionLayer :=
      { capacities := [1, b₁, b₂], rank := 1 }
    let interface : Vertex :=
      if b₁ = 1 then [0, 0, 1] else [0, 1, 0]
    ¬ upper.BadStar interface [1, 0, 0] := by
  dsimp
  rintro (hcorridor | hsmall)
  · interval_cases b₁ <;> interval_cases b₂
    all_goals
      rcases hcorridor with
        ⟨_, _, _, _, view, _, hrow, hlower, hupper, _, _⟩
    all_goals cases view <;>
      simp_all [coordinate, rowLower, rowUpper, capacity, totalCapacity,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate]
  · interval_cases b₁ <;> interval_cases b₂
    · exact e211_ll_upper_smallFactorStar_11 hsmall
    · exact e211_ll_upper_smallFactorStar_12 hsmall
    · exact e211_ll_upper_smallFactorStar_21 hsmall
    · exact (hnotTriangle ⟨rfl, rfl⟩).elim

set_option maxHeartbeats 1000000 in
/-- The canonical E211 witness when coordinate one is lower-extremal and
coordinate two is strictly upper-extremal. -/
theorem witness_E211_view012_lower_upper
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (_hne : source ≠ target) (_hbad : ¬ layer.BadStar source target)
    (htemplate : IsE211CornerTemplate layer .view012 source target)
    (hsecondLower : layer.coordinate target 1 = layer.t0 1)
    (hthirdUpper : layer.coordinate source 2 = layer.t1 2)
    (hthirdNotLower : layer.coordinate target 2 ≠ layer.t0 2) :
    layer.SelectedCutWitness source target := by
  rcases planarChart layer source target hdimension hpositive hsource htarget with
    ⟨a, b, c, x, y, z, u, v, w, hcapacities, ha, hb, hc,
      rfl, hx, hy, hz, hsourceSum, rfl, hu, hv, hw, htargetSum⟩
  simp [IsE211CornerTemplate, IsE211Difference, permute, hcapacities,
    coordinate, t0, t1, totalCapacity, capacity] at htemplate
  have huEq : u = x + 2 := htemplate.1.1
  have hyEq : y = v + 1 := htemplate.1.2.1
  have hzEq : z = w + 1 := htemplate.1.2.2
  subst u
  subst y
  subst z
  simp [coordinate, t0, t1, totalCapacity, capacity, hcapacities] at hsecondLower
  simp [coordinate, t0, t1, totalCapacity, capacity, hcapacities] at hthirdUpper
  simp [coordinate, t0, t1, totalCapacity, capacity, hcapacities] at hthirdNotLower
  have hzeroLower : x = layer.rank - (b + c) := htemplate.2.1
  have hzeroUpper : x + 2 = min a layer.rank := htemplate.2.2.1
  have hsecondLower' : v = layer.rank - (a + c) := by omega
  have hthirdUpper' : w + 1 = min c layer.rank := by omega
  let l₁ := layer.rank - (a + c)
  let l₂ := layer.rank - (a + b)
  let normalizedRank := layer.rank - x - l₁ - l₂
  let b₁ := min (b - l₁) normalizedRank
  let b₂ := min (c - l₂) normalizedRank
  let kappa := b₂ + 1 - b₁
  have hl₂LeW : l₂ ≤ w := by
    dsimp [l₂]
    omega
  have hnormalizedRankWord : normalizedRank = 1 + (w + 1 - l₂) := by
    dsimp [normalizedRank, l₁]
    omega
  have hb₂Word : b₂ = w + 1 - l₂ := by
    dsimp [b₂]
    simp [min_def]
    split_ifs <;> omega
  have hnormalizedRank : normalizedRank = 1 + b₂ := by omega
  have hb₂Lower : 2 ≤ b₂ := by
    dsimp [l₂] at hl₂LeW
    omega
  have hb₁Lower : 1 ≤ b₁ := by
    dsimp [b₁]
    simp [min_def]
    split_ifs <;> omega
  have hclose₁ : b₁ ≤ b₂ + 1 := by omega
  have hclose₂ : b₂ ≤ b₁ + 1 := by
    dsimp [b₁, b₂, normalizedRank, l₁, l₂]
    simp [min_def]
    split_ifs <;> omega
  have hkappaUpper : kappa ≤ 2 := by
    dsimp [kappa]
    omega
  have hproperNorm : 0 < layer.rank ∧ layer.rank < a + b + c := by
    simpa [ProperRank, totalCapacity, hcapacities, Nat.add_assoc] using hproper
  let lowerInterface := layer.rowUpperEndpoint x
  let column := layer.coordinate lowerInterface 1
  let residual := layer.coordinate lowerInterface 2
  let upperInterface : Vertex :=
    if b₁ = 2 then [x + 1, column, residual - 1]
    else [x + 1, column - 1, residual]
  have hsourceLower : [x, v + 1, w + 1] = layer.rowLowerEndpoint x := by
    apply eq_rowLowerEndpoint_of_coordinates layer [x, v + 1, w + 1] x
      hdimension hsource (by simp [coordinate])
    simp [coordinate, columnLower, capacity, hcapacities,
      OrderedPlanarView.residualCoordinate]
    omega
  have hrowBounds := isVertex_planar_bounds layer .view012
    [x, v + 1, w + 1] hdimension hsource
  have hlowerVertex : layer.IsVertex lowerInterface := by
    exact rowUpperEndpoint_isVertex layer x hdimension
      (by simpa using hrowBounds.1) (by simpa using hrowBounds.2.1)
  have hlowerForm : lowerInterface = [x, column, residual] := by
    simp [lowerInterface, column, residual, rowUpperEndpoint]
  have hcolumnNorm : column - l₁ = b₁ := by
    simp [column, lowerInterface, columnUpper, capacity, hcapacities,
      OrderedPlanarView.columnCoordinate, b₁, normalizedRank, l₁, l₂,
      min_def]
    split_ifs <;> omega
  have hlowerSum : x + column + residual = layer.rank := by
    have hdata := hlowerVertex
    rw [isVertex_iff_forall₂] at hdata
    simpa [hlowerForm, Nat.add_assoc] using hdata.2
  have hl₁LeColumn : l₁ ≤ column := by
    dsimp [l₁]
    have hbound := coordinate_le_capacity_of_isVertex_of_dimension_three layer
      lowerInterface 2 hdimension (by omega) hlowerVertex
    simp [residual, capacity, hcapacities] at hbound
    omega
  have hl₂LeResidual : l₂ ≤ residual := by
    dsimp [l₂]
    have hbound := coordinate_le_capacity_of_isVertex_of_dimension_three layer
      lowerInterface 1 hdimension (by omega) hlowerVertex
    simp [column, capacity, hcapacities] at hbound
    omega
  have hresidualNorm : residual - l₂ = kappa := by
    dsimp [kappa]
    omega
  have hcolumnPositive : 0 < column := by omega
  have hupperVertex : layer.IsVertex upperInterface := by
    apply (isVertex_iff_of_three_capacities layer upperInterface a b c
      hcapacities).2
    dsimp [upperInterface]
    split_ifs <;> simp
    all_goals
      have hdata := hlowerVertex
      rw [isVertex_iff_forall₂] at hdata
      simp [hlowerForm, Nat.add_assoc] at hdata
      omega
  have hcutCapacity : x < a := by omega
  let current : LayerCut layer :=
    { coordinate := 0
      coordinate_lt_dimension := by omega
      cut := x
      cut_lt_capacity := by
        simpa [capacity, hcapacities] using hcutCapacity }
  have hseparates : current.Separates
      [x, v + 1, w + 1] [x + 2, v, w] := by
    exact ⟨⟨hsource, by simp [current, coordinate]⟩,
      ⟨htarget, by simp [current, coordinate]⟩⟩
  have hedge : current.CrossingEdge lowerInterface upperInterface := by
    dsimp [upperInterface]
    split_ifs with hb₁Two
    · rw [hlowerForm]
      exact crossingEdge_zero_gain_loss_two layer x column residual current
        hdimension rfl rfl hlowerVertex
        (by simpa [upperInterface, if_pos hb₁Two] using hupperVertex)
        (by omega)
    · rw [hlowerForm]
      exact crossingEdge_zero_gain_loss_one layer x column residual current
        hdimension rfl rfl hlowerVertex
        (by simpa [upperInterface, if_neg hb₁Two] using hupperVertex)
        hcolumnPositive
  have hlowerDA : current.lowerLayer.DegenerateAwarePair
      [x, v + 1, w + 1] lowerInterface := by
    rw [hsourceLower]
    exact lowerLayer_degenerateAwarePair_rowEndpoints_of_cut_eq_t0
      layer current [x, v + 1, w + 1] hdimension hpositive rfl
      (by simpa [current, t0, totalCapacity, capacity, hcapacities] using
        hzeroLower) hsource (by simp [current, coordinate])
  have hupperProper : current.cut + 1 < layer.t1 current.coordinate := by
    simpa [current, t1, capacity, hcapacities] using
      (show x + 1 < min a layer.rank by omega)
  have hupperHalf := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer current hpositive hproper hdimension hupperProper
  have hupperInterfaceHalf : current.upperLayer.IsVertex
      (current.translateUpper upperInterface) :=
    current.upperLayer_isVertex_translateUpper upperInterface
      ⟨hupperVertex, by have := hedge.2.2; omega⟩
  have htargetHalf : current.upperLayer.IsVertex
      (current.translateUpper [x + 2, v, w]) :=
    current.upperLayer_isVertex_translateUpper [x + 2, v, w]
      ⟨htarget, by simp [current, coordinate]⟩
  have hupperRaw : current.upperLayer =
      ({ capacities := [a - x - 1, b, c], rank := layer.rank - x - 1 } :
        BoundedCompositionLayer) := by
    simp [current, LayerCut.upperLayer, hcapacities, capacity, replaceAt]
  have hnormalized : current.upperLayer.normalizePlanar =
      ({ capacities := [1, b₁, b₂], rank := b₂ } :
        BoundedCompositionLayer).clipPlanar := by
    rw [hupperRaw]
    have hnorm := e211_upper_normalize a b c layer.rank x v w hu hy hz
      hsourceSum hzeroLower hzeroUpper
    change ({ capacities := [a - x - 1, b, c], rank := layer.rank - x - 1 } :
        BoundedCompositionLayer).normalizePlanar =
      ({ capacities := [1, b₁, b₂], rank := normalizedRank - 1 } :
        BoundedCompositionLayer).clipPlanar at hnorm
    have hrank : normalizedRank - 1 = b₂ := by omega
    rw [hrank] at hnorm
    exact hnorm
  have htargetNormalized : current.upperLayer.normalizePlanarWord
      (current.translateUpper [x + 2, v, w]) = [1, 0, b₂ - 1] := by
    rw [hupperRaw]
    have htranslated : current.translateUpper [x + 2, v, w] = [1, v, w] := by
      simp [current, LayerCut.translateUpper, coordinate, replaceAt]
    rw [htranslated]
    have hword := e211_upper_normalizeWord a b c layer.rank x 1 v w
      hu (by omega) hv hw (by omega) hzeroLower
    have hvNorm : v - (layer.rank - (a + c)) = 0 := by omega
    have hwNorm : w - (layer.rank - (a + b)) = b₂ - 1 := by
      dsimp [l₂] at hl₂LeW
      omega
    rw [hvNorm, hwNorm] at hword
    exact hword
  have hinterfaceNormalized : current.upperLayer.normalizePlanarWord
      (current.translateUpper upperInterface) =
        (if b₁ = 2 then [0, b₁, kappa - 1]
          else [0, b₁ - 1, kappa]) := by
    rw [hupperRaw]
    dsimp [upperInterface]
    split_ifs with hb₁Two
    · have htranslated : current.translateUpper
          [x + 1, column, residual - 1] = [0, column, residual - 1] := by
        simp [current, LayerCut.translateUpper, coordinate, replaceAt]
      rw [htranslated]
      have hword := e211_upper_normalizeWord a b c layer.rank x 0 column
        (residual - 1) hu (by omega) (by
          have := coordinate_le_capacity_of_isVertex_of_dimension_three layer
            lowerInterface 1 hdimension (by omega) hlowerVertex
          simpa [column, capacity, hcapacities] using this) (by omega)
        (by
          have hdata := hupperVertex
          rw [isVertex_iff_forall₂] at hdata
          simp [upperInterface, if_pos hb₁Two] at hdata
          omega)
        hzeroLower
      have hcolumnWord : column - (layer.rank - (a + c)) = b₁ := by
        simpa [l₁] using hcolumnNorm
      have hresidualWord : residual - 1 - (layer.rank - (a + b)) =
          kappa - 1 := by
        dsimp [l₂] at hl₂LeResidual
        omega
      rw [hcolumnWord, hresidualWord] at hword
      exact hword
    · have htranslated : current.translateUpper
          [x + 1, column - 1, residual] = [0, column - 1, residual] := by
        simp [current, LayerCut.translateUpper, coordinate, replaceAt]
      rw [htranslated]
      have hword := e211_upper_normalizeWord a b c layer.rank x 0
        (column - 1) residual hu (by omega) (by omega) (by
          have := coordinate_le_capacity_of_isVertex_of_dimension_three layer
            lowerInterface 2 hdimension (by omega) hlowerVertex
          simpa [residual, capacity, hcapacities] using this)
        (by
          have hdata := hupperVertex
          rw [isVertex_iff_forall₂] at hdata
          simp [upperInterface, if_neg hb₁Two] at hdata
          omega)
        hzeroLower
      have hcolumnWord : column - 1 - (layer.rank - (a + c)) =
          b₁ - 1 := by
        dsimp [l₁] at hl₁LeColumn
        omega
      have hresidualWord : residual - (layer.rank - (a + b)) = kappa := by
        simpa [l₂] using hresidualNorm
      rw [hcolumnWord, hresidualWord] at hword
      exact hword
  have hupperNotBad : ¬ current.upperLayer.BadStar
      (current.translateUpper upperInterface)
      (current.translateUpper [x + 2, v, w]) := by
    intro hbadUpper
    have hbadNormalized :=
      (badStar_normalizePlanarWord_iff current.upperLayer
        (current.translateUpper upperInterface)
        (current.translateUpper [x + 2, v, w]) hupperHalf.1 hupperHalf.2.1
        (current.upperLayer_dimension.trans hdimension) hupperInterfaceHalf
        htargetHalf).2 hbadUpper
    rw [hnormalized, hinterfaceNormalized, htargetNormalized] at hbadNormalized
    let canonical : BoundedCompositionLayer :=
      { capacities := [1, b₁, b₂], rank := b₂ }
    let interfaceNormalized : Vertex :=
      if b₁ = 2 then [0, b₁, kappa - 1]
      else [0, b₁ - 1, kappa]
    have hcanonicalPositive : canonical.PositiveCapacities := by
      intro coordinate
      fin_cases coordinate <;> simp [canonical, capacity] <;> omega
    have hcanonicalProper : canonical.ProperRank := by
      simp [canonical, ProperRank, totalCapacity]
      omega
    have hcanonicalDimension : canonical.dimension = 3 := by
      simp [canonical, dimension]
    have hcanonicalInterface : canonical.IsVertex interfaceNormalized := by
      apply (isVertex_iff_of_three_capacities canonical interfaceNormalized
        1 b₁ b₂ (by simp [canonical])).2
      dsimp [interfaceNormalized]
      split_ifs <;> simp
      all_goals dsimp [canonical, kappa]
      all_goals omega
    have hcanonicalTarget : canonical.IsVertex [1, 0, b₂ - 1] := by
      apply (isVertex_iff_of_three_capacities canonical [1, 0, b₂ - 1]
        1 b₁ b₂ (by simp [canonical])).2
      simp [canonical]
      omega
    have hclipInterface : canonical.clipPlanarWord interfaceNormalized =
        interfaceNormalized := by
      dsimp [interfaceNormalized]
      split_ifs with hb₁Two
      · exact clipPlanarWord_three 1 b₁ b₂ b₂ 0 b₁ (kappa - 1)
          (by omega) (by omega) (by omega) (by omega)
      · exact clipPlanarWord_three 1 b₁ b₂ b₂ 0 (b₁ - 1) kappa
          (by omega) (by omega) (by omega) (by omega)
    have hclipTarget : canonical.clipPlanarWord [1, 0, b₂ - 1] =
        [1, 0, b₂ - 1] :=
      clipPlanarWord_three 1 b₁ b₂ b₂ 1 0 (b₂ - 1)
        (by omega) (by omega) (by omega) (by omega)
    have hbadCanonical : canonical.BadStar interfaceNormalized
        [1, 0, b₂ - 1] := by
      apply (badStar_clipPlanarWord_iff canonical interfaceNormalized
        [1, 0, b₂ - 1] hcanonicalPositive hcanonicalProper
        hcanonicalDimension hcanonicalInterface hcanonicalTarget).1
      rw [hclipInterface, hclipTarget]
      simpa [canonical, interfaceNormalized] using hbadNormalized
    exact e211_lh_upper_not_badStar b₁ b₂ hb₁Lower hb₂Lower hclose₁ hclose₂
      hbadCanonical
  have htranslatedNe : current.translateUpper upperInterface ≠
      current.translateUpper [x + 2, v, w] := by
    intro hequal
    have := congrArg (fun word => word.getD 0 0) hequal
    dsimp [upperInterface] at this
    split_ifs at this <;>
      simp [current, LayerCut.translateUpper, coordinate, replaceAt] at this
  have hupperDA : current.upperLayer.DegenerateAwarePair
      (current.translateUpper upperInterface)
      (current.translateUpper [x + 2, v, w]) :=
    da_of_proper_half current.upperLayer
      (current.translateUpper upperInterface)
      (current.translateUpper [x + 2, v, w]) hupperInterfaceHalf htargetHalf
      hupperHalf.1 hupperHalf.2.1
      (current.upperLayer_dimension.trans hdimension) htranslatedNe hupperNotBad
  exact ⟨[x, v + 1, w + 1], [x + 2, v, w], current, lowerInterface,
    upperInterface, Or.inl ⟨rfl, rfl⟩, hseparates, hedge, hlowerDA, hupperDA⟩

set_option maxHeartbeats 1000000 in
/-- The canonical E211 witness when both unit-loss coordinates are
lower-extremal.  Bad*-negativity removes exactly the `(2,2)` triangle. -/
theorem witness_E211_view012_lower_lower
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (_hne : source ≠ target) (hbad : ¬ layer.BadStar source target)
    (htemplate : IsE211CornerTemplate layer .view012 source target)
    (hsecondLower : layer.coordinate target 1 = layer.t0 1)
    (hthirdLower : layer.coordinate target 2 = layer.t0 2) :
    layer.SelectedCutWitness source target := by
  rcases planarChart layer source target hdimension hpositive hsource htarget with
    ⟨a, b, c, x, y, z, u, v, w, hcapacities, ha, hb, hc,
      rfl, hx, hy, hz, hsourceSum, rfl, hu, hv, hw, htargetSum⟩
  simp [IsE211CornerTemplate, IsE211Difference, permute, hcapacities,
    coordinate, t0, t1, totalCapacity, capacity] at htemplate
  have huEq : u = x + 2 := htemplate.1.1
  have hyEq : y = v + 1 := htemplate.1.2.1
  have hzEq : z = w + 1 := htemplate.1.2.2
  subst u
  subst y
  subst z
  simp [coordinate, t0, totalCapacity, capacity, hcapacities] at hsecondLower
  simp [coordinate, t0, totalCapacity, capacity, hcapacities] at hthirdLower
  have hzeroLower : x = layer.rank - (b + c) := htemplate.2.1
  have hzeroUpper : x + 2 = min a layer.rank := htemplate.2.2.1
  have hsecondLower' : v = layer.rank - (a + c) := by omega
  have hthirdLower' : w = layer.rank - (a + b) := by omega
  let l₁ := layer.rank - (a + c)
  let l₂ := layer.rank - (a + b)
  let normalizedRank := layer.rank - x - l₁ - l₂
  let b₁ := min (b - l₁) normalizedRank
  let b₂ := min (c - l₂) normalizedRank
  have hnormalizedRank : normalizedRank = 2 := by
    dsimp [normalizedRank, l₁, l₂]
    omega
  have hb₁Bounds : 1 ≤ b₁ ∧ b₁ ≤ 2 := by
    dsimp [b₁]
    simp [min_def]
    split_ifs <;> omega
  have hb₂Bounds : 1 ≤ b₂ ∧ b₂ ≤ 2 := by
    dsimp [b₂]
    simp [min_def]
    split_ifs <;> omega
  have hlayerRaw : layer =
      ({ capacities := [a, b, c], rank := layer.rank } :
        BoundedCompositionLayer) := by
    cases layer
    simp_all
  have hnotTriangle : ¬ (b₁ = 2 ∧ b₂ = 2) := by
    rintro ⟨hb₁Two, hb₂Two⟩
    have hb₁Raw : min (b - (layer.rank - (a + c))) 2 = 2 := by
      change min (b - l₁) 2 = 2
      dsimp [b₁] at hb₁Two
      rw [hnormalizedRank] at hb₁Two
      exact hb₁Two
    have hb₂Raw : min (c - (layer.rank - (a + b))) 2 = 2 := by
      change min (c - l₂) 2 = 2
      dsimp [b₂] at hb₂Two
      rw [hnormalizedRank] at hb₂Two
      exact hb₂Two
    have hfirstRaw : min (a - (layer.rank - (b + c))) 2 = 2 := by
      rw [← hzeroLower]
      exact min_eq_right (by omega)
    have hnormalizedParent : layer.normalizePlanar =
        ({ capacities := [2, 2, 2], rank := 2 } :
          BoundedCompositionLayer) := by
      rw [hlayerRaw]
      rw [normalizePlanar_three_raw]
      · change BoundedCompositionLayer.mk _ _ = BoundedCompositionLayer.mk _ _
        rw [← hzeroLower, ← hsecondLower', ← hthirdLower']
        have hrank : layer.rank - x - v - w = 2 := by omega
        have hfirstX : min (a - x) 2 = 2 := by
          exact min_eq_right (by omega)
        have hb₁V : min (b - v) 2 = 2 := by
          simpa [hsecondLower'] using hb₁Raw
        have hb₂W : min (c - w) 2 = 2 := by
          simpa [hthirdLower'] using hb₂Raw
        rw [hrank, hfirstX, hb₁V, hb₂W]
      · omega
    have hsourceNormalized : layer.normalizePlanarWord
        [x, v + 1, w + 1] = [0, 1, 1] := by
      rw [hlayerRaw]
      have hword := normalizePlanarWord_three a b c layer.rank x (v + 1)
        (w + 1) hx hy hz hsourceSum
      have hzeroWord : x - (layer.rank - (b + c)) = 0 := by omega
      have honeWord : v + 1 - (layer.rank - (a + c)) = 1 := by omega
      have htwoWord : w + 1 - (layer.rank - (a + b)) = 1 := by omega
      rw [hzeroWord, honeWord, htwoWord] at hword
      exact hword
    have htargetNormalized : layer.normalizePlanarWord
        [x + 2, v, w] = [2, 0, 0] := by
      rw [hlayerRaw]
      have hword := normalizePlanarWord_three a b c layer.rank (x + 2) v w
        hu hv hw htargetSum
      have hzeroWord : x + 2 - (layer.rank - (b + c)) = 2 := by omega
      have honeWord : v - (layer.rank - (a + c)) = 0 := by omega
      have htwoWord : w - (layer.rank - (a + b)) = 0 := by omega
      rw [hzeroWord, honeWord, htwoWord] at hword
      exact hword
    apply hbad
    apply (badStar_normalizePlanarWord_iff layer [x, v + 1, w + 1]
      [x + 2, v, w] hpositive hproper hdimension hsource htarget).1
    rw [hnormalizedParent, hsourceNormalized, htargetNormalized]
    exact Or.inr e211_triangle_rank_two_smallFactorStar
  let lowerInterface : Vertex :=
    if b₁ = 1 then
      if b₂ = 1 then [x, v + 1, w + 1] else [x, v, w + 2]
    else [x, v + 2, w]
  let upperInterface : Vertex :=
    if b₁ = 1 then [x + 1, v, w + 1] else [x + 1, v + 1, w]
  have hlowerVertex : layer.IsVertex lowerInterface := by
    apply (isVertex_iff_of_three_capacities layer lowerInterface a b c
      hcapacities).2
    dsimp [lowerInterface]
    split_ifs <;> simp <;> omega
  have hupperVertex : layer.IsVertex upperInterface := by
    apply (isVertex_iff_of_three_capacities layer upperInterface a b c
      hcapacities).2
    dsimp [upperInterface]
    split_ifs <;> simp <;> omega
  have hcutCapacity : x < a := by omega
  let current : LayerCut layer :=
    { coordinate := 0
      coordinate_lt_dimension := by omega
      cut := x
      cut_lt_capacity := by
        simpa [capacity, hcapacities] using hcutCapacity }
  have hseparates : current.Separates
      [x, v + 1, w + 1] [x + 2, v, w] := by
    exact ⟨⟨hsource, by simp [current, coordinate]⟩,
      ⟨htarget, by simp [current, coordinate]⟩⟩
  have hedge : current.CrossingEdge lowerInterface upperInterface := by
    dsimp [lowerInterface, upperInterface]
    split_ifs with hb₁One hb₂One
    · exact crossingEdge_zero_gain_loss_one layer x (v + 1) (w + 1)
        current hdimension rfl rfl
        (by simpa [lowerInterface, hb₁One, hb₂One] using hlowerVertex)
        (by simpa [upperInterface, hb₁One] using hupperVertex) (by omega)
    · exact crossingEdge_zero_gain_loss_two layer x v (w + 2)
        current hdimension rfl rfl
        (by simpa [lowerInterface, hb₁One, hb₂One] using hlowerVertex)
        (by simpa [upperInterface, hb₁One] using hupperVertex) (by omega)
    · exact crossingEdge_zero_gain_loss_one layer x (v + 2) w
        current hdimension rfl rfl
        (by simpa [lowerInterface, hb₁One] using hlowerVertex)
        (by simpa [upperInterface, hb₁One] using hupperVertex) (by omega)
  have hlowerDA : current.lowerLayer.DegenerateAwarePair
      [x, v + 1, w + 1] lowerInterface := by
    by_cases hb₁One : b₁ = 1
    · have hsourceUpper : [x, v + 1, w + 1] =
          layer.rowUpperEndpoint x := by
        apply eq_rowUpperEndpoint_of_coordinates layer [x, v + 1, w + 1] x
          hdimension hsource (by simp [coordinate])
        simp [coordinate, columnUpper, capacity, hcapacities,
          OrderedPlanarView.columnCoordinate, b₁, normalizedRank, l₁, l₂,
          min_def] at hb₁One ⊢
        split_ifs at hb₁One ⊢ <;> omega
      have hlowerForm : lowerInterface = layer.rowLowerEndpoint x := by
        by_cases hb₂One : b₂ = 1
        · have hform : lowerInterface = [x, v + 1, w + 1] := by
            simp [lowerInterface, hb₁One, hb₂One]
          rw [hform]
          apply eq_rowLowerEndpoint_of_coordinates layer [x, v + 1, w + 1] x
            hdimension hsource (by simp [coordinate])
          simp [coordinate, columnLower, capacity, hcapacities,
            OrderedPlanarView.residualCoordinate, b₂, normalizedRank, l₁, l₂,
            min_def] at hb₂One ⊢
          split_ifs at hb₂One ⊢ <;> omega
        · have hb₂Two : b₂ = 2 := by omega
          have hform : lowerInterface = [x, v, w + 2] := by
            simp [lowerInterface, hb₁One, hb₂One]
          have hvertex : layer.IsVertex [x, v, w + 2] := by
            simpa only [hform] using hlowerVertex
          rw [hform]
          apply eq_rowLowerEndpoint_of_coordinates layer [x, v, w + 2] x
            hdimension hvertex (by simp [coordinate])
          simp [coordinate, columnLower, capacity, hcapacities,
            OrderedPlanarView.residualCoordinate, b₂, normalizedRank, l₁, l₂,
            min_def] at hb₂Two ⊢
          split_ifs at hb₂Two ⊢ <;> omega
      rw [hsourceUpper, hlowerForm]
      exact lowerLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_eq_t0
        layer current [x, v + 1, w + 1] hdimension hpositive rfl
        (by simpa [current, t0, totalCapacity, capacity, hcapacities] using
          hzeroLower) hsource (by simp [current, coordinate])
    · have hb₁Two : b₁ = 2 := by omega
      have hb₂One : b₂ = 1 := by omega
      have hsourceLower : [x, v + 1, w + 1] =
          layer.rowLowerEndpoint x := by
        apply eq_rowLowerEndpoint_of_coordinates layer [x, v + 1, w + 1] x
          hdimension hsource (by simp [coordinate])
        simp [coordinate, columnLower, capacity, hcapacities,
          OrderedPlanarView.residualCoordinate, b₂, normalizedRank, l₁, l₂,
          min_def] at hb₂One ⊢
        split_ifs at hb₂One ⊢ <;> omega
      have hlowerForm : lowerInterface = layer.rowUpperEndpoint x := by
        have hform : lowerInterface = [x, v + 2, w] := by
          simp [lowerInterface, hb₁One]
        have hvertex : layer.IsVertex [x, v + 2, w] := by
          simpa only [hform] using hlowerVertex
        rw [hform]
        apply eq_rowUpperEndpoint_of_coordinates layer [x, v + 2, w] x
          hdimension hvertex (by simp [coordinate])
        simp [coordinate, columnUpper, capacity, hcapacities,
          OrderedPlanarView.columnCoordinate, b₁, normalizedRank, l₁, l₂,
          min_def] at hb₁Two ⊢
        split_ifs at hb₁Two ⊢ <;> omega
      rw [hsourceLower, hlowerForm]
      exact lowerLayer_degenerateAwarePair_rowEndpoints_of_cut_eq_t0
        layer current [x, v + 1, w + 1] hdimension hpositive rfl
        (by simpa [current, t0, totalCapacity, capacity, hcapacities] using
          hzeroLower) hsource (by simp [current, coordinate])
  have hupperProper : current.cut + 1 < layer.t1 current.coordinate := by
    simpa [current, t1, capacity, hcapacities] using
      (show x + 1 < min a layer.rank by omega)
  have hupperHalf := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer current hpositive hproper hdimension hupperProper
  have hupperInterfaceHalf : current.upperLayer.IsVertex
      (current.translateUpper upperInterface) :=
    current.upperLayer_isVertex_translateUpper upperInterface
      ⟨hupperVertex, by have := hedge.2.2; omega⟩
  have htargetHalf : current.upperLayer.IsVertex
      (current.translateUpper [x + 2, v, w]) :=
    current.upperLayer_isVertex_translateUpper [x + 2, v, w]
      ⟨htarget, by simp [current, coordinate]⟩
  have hupperRaw : current.upperLayer =
      ({ capacities := [a - x - 1, b, c], rank := layer.rank - x - 1 } :
        BoundedCompositionLayer) := by
    simp [current, LayerCut.upperLayer, hcapacities, capacity, replaceAt]
  have hnormalized : current.upperLayer.normalizePlanar =
      ({ capacities := [1, b₁, b₂], rank := 1 } :
        BoundedCompositionLayer).clipPlanar := by
    rw [hupperRaw]
    have hnorm := e211_upper_normalize a b c layer.rank x v w hu hy hz
      hsourceSum hzeroLower hzeroUpper
    change ({ capacities := [a - x - 1, b, c], rank := layer.rank - x - 1 } :
        BoundedCompositionLayer).normalizePlanar =
      ({ capacities := [1, b₁, b₂], rank := normalizedRank - 1 } :
        BoundedCompositionLayer).clipPlanar at hnorm
    have hrank : normalizedRank - 1 = 1 := by omega
    rw [hrank] at hnorm
    exact hnorm
  have htargetNormalized : current.upperLayer.normalizePlanarWord
      (current.translateUpper [x + 2, v, w]) = [1, 0, 0] := by
    rw [hupperRaw]
    have htranslated : current.translateUpper [x + 2, v, w] = [1, v, w] := by
      simp [current, LayerCut.translateUpper, coordinate, replaceAt]
    rw [htranslated]
    have hword := e211_upper_normalizeWord a b c layer.rank x 1 v w
      hu (by omega) hv hw (by omega) hzeroLower
    have hvWord : v - (layer.rank - (a + c)) = 0 := by omega
    have hwWord : w - (layer.rank - (a + b)) = 0 := by omega
    rw [hvWord, hwWord] at hword
    exact hword
  have hinterfaceNormalized : current.upperLayer.normalizePlanarWord
      (current.translateUpper upperInterface) =
        (if b₁ = 1 then [0, 0, 1] else [0, 1, 0]) := by
    rw [hupperRaw]
    dsimp [upperInterface]
    split_ifs with hb₁One
    · have htranslated : current.translateUpper [x + 1, v, w + 1] =
          [0, v, w + 1] := by
        simp [current, LayerCut.translateUpper, coordinate, replaceAt]
      rw [htranslated]
      have hword := e211_upper_normalizeWord a b c layer.rank x 0 v (w + 1)
        hu (by omega) hv hz (by omega) hzeroLower
      have hvWord : v - (layer.rank - (a + c)) = 0 := by omega
      have hwWord : w + 1 - (layer.rank - (a + b)) = 1 := by omega
      rw [hvWord, hwWord] at hword
      exact hword
    · have htranslated : current.translateUpper [x + 1, v + 1, w] =
          [0, v + 1, w] := by
        simp [current, LayerCut.translateUpper, coordinate, replaceAt]
      rw [htranslated]
      have hword := e211_upper_normalizeWord a b c layer.rank x 0 (v + 1) w
        hu (by omega) hy hw (by omega) hzeroLower
      have hvWord : v + 1 - (layer.rank - (a + c)) = 1 := by omega
      have hwWord : w - (layer.rank - (a + b)) = 0 := by omega
      rw [hvWord, hwWord] at hword
      exact hword
  have hupperNotBad : ¬ current.upperLayer.BadStar
      (current.translateUpper upperInterface)
      (current.translateUpper [x + 2, v, w]) := by
    intro hbadUpper
    have hbadNormalized :=
      (badStar_normalizePlanarWord_iff current.upperLayer
        (current.translateUpper upperInterface)
        (current.translateUpper [x + 2, v, w]) hupperHalf.1 hupperHalf.2.1
        (current.upperLayer_dimension.trans hdimension) hupperInterfaceHalf
        htargetHalf).2 hbadUpper
    rw [hnormalized, hinterfaceNormalized, htargetNormalized] at hbadNormalized
    let canonical : BoundedCompositionLayer :=
      { capacities := [1, b₁, b₂], rank := 1 }
    let interfaceNormalized : Vertex :=
      if b₁ = 1 then [0, 0, 1] else [0, 1, 0]
    have hcanonicalPositive : canonical.PositiveCapacities := by
      intro coordinate
      fin_cases coordinate <;> simp [canonical, capacity] <;> omega
    have hcanonicalProper : canonical.ProperRank := by
      simp [canonical, ProperRank, totalCapacity]
      omega
    have hcanonicalDimension : canonical.dimension = 3 := by
      simp [canonical, dimension]
    have hcanonicalInterface : canonical.IsVertex interfaceNormalized := by
      apply (isVertex_iff_of_three_capacities canonical interfaceNormalized
        1 b₁ b₂ (by simp [canonical])).2
      dsimp [interfaceNormalized]
      split_ifs <;> simp [canonical] <;> omega
    have hcanonicalTarget : canonical.IsVertex [1, 0, 0] := by
      apply (isVertex_iff_of_three_capacities canonical [1, 0, 0]
        1 b₁ b₂ (by simp [canonical])).2
      simp [canonical]
    have hclipInterface : canonical.clipPlanarWord interfaceNormalized =
        interfaceNormalized := by
      dsimp [interfaceNormalized]
      split_ifs with hb₁One
      · exact clipPlanarWord_three 1 b₁ b₂ 1 0 0 1
          (by omega) (by omega) (by omega) (by omega)
      · exact clipPlanarWord_three 1 b₁ b₂ 1 0 1 0
          (by omega) (by omega) (by omega) (by omega)
    have hclipTarget : canonical.clipPlanarWord [1, 0, 0] = [1, 0, 0] :=
      clipPlanarWord_three 1 b₁ b₂ 1 1 0 0
        (by omega) (by omega) (by omega) (by omega)
    have hbadCanonical : canonical.BadStar interfaceNormalized [1, 0, 0] := by
      apply (badStar_clipPlanarWord_iff canonical interfaceNormalized [1, 0, 0]
        hcanonicalPositive hcanonicalProper hcanonicalDimension
        hcanonicalInterface hcanonicalTarget).1
      rw [hclipInterface, hclipTarget]
      simpa [canonical, interfaceNormalized] using hbadNormalized
    exact e211_ll_upper_not_badStar b₁ b₂ hb₁Bounds.1 hb₁Bounds.2
      hb₂Bounds.1 hb₂Bounds.2 hnotTriangle hbadCanonical
  have htranslatedNe : current.translateUpper upperInterface ≠
      current.translateUpper [x + 2, v, w] := by
    intro hequal
    have := congrArg (fun word => word.getD 0 0) hequal
    dsimp [upperInterface] at this
    split_ifs at this <;>
      simp [current, LayerCut.translateUpper, coordinate, replaceAt] at this
  have hupperDA : current.upperLayer.DegenerateAwarePair
      (current.translateUpper upperInterface)
      (current.translateUpper [x + 2, v, w]) :=
    da_of_proper_half current.upperLayer
      (current.translateUpper upperInterface)
      (current.translateUpper [x + 2, v, w]) hupperInterfaceHalf htargetHalf
      hupperHalf.1 hupperHalf.2.1
      (current.upperLayer_dimension.trans hdimension) htranslatedNe hupperNotBad
  exact ⟨[x, v + 1, w + 1], [x + 2, v, w], current, lowerInterface,
    upperInterface, Or.inl ⟨rfl, rfl⟩, hseparates, hedge, hlowerDA, hupperDA⟩

set_option maxHeartbeats 400000 in
/-- A strict double-upper E211 template is the complementary rank-four
`triangle_6` obstruction. -/
theorem e211_badStar_of_view012_strict_upper_upper
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (htemplate : IsE211CornerTemplate layer .view012 source target)
    (hsecondUpper : layer.coordinate source 1 = layer.t1 1)
    (hsecondNotLower : layer.coordinate target 1 ≠ layer.t0 1)
    (hthirdUpper : layer.coordinate source 2 = layer.t1 2)
    (hthirdNotLower : layer.coordinate target 2 ≠ layer.t0 2) :
    layer.BadStar source target := by
  rcases planarChart layer source target hdimension hpositive hsource htarget with
    ⟨a, b, c, x, y, z, u, v, w, hcapacities, ha, hb, hc,
      rfl, hx, hy, hz, hsourceSum, rfl, hu, hv, hw, htargetSum⟩
  simp [IsE211CornerTemplate, IsE211Difference, permute, hcapacities,
    coordinate, t0, t1, totalCapacity, capacity] at htemplate
  have huEq : u = x + 2 := htemplate.1.1
  have hyEq : y = v + 1 := htemplate.1.2.1
  have hzEq : z = w + 1 := htemplate.1.2.2
  subst u
  subst y
  subst z
  simp [coordinate, t0, t1, totalCapacity, capacity, hcapacities] at hsecondUpper
  simp [coordinate, t0, t1, totalCapacity, capacity, hcapacities] at hsecondNotLower
  simp [coordinate, t0, t1, totalCapacity, capacity, hcapacities] at hthirdUpper
  simp [coordinate, t0, t1, totalCapacity, capacity, hcapacities] at hthirdNotLower
  have hzeroLower : x = layer.rank - (b + c) := htemplate.2.1
  have hzeroUpper : x + 2 = min a layer.rank := htemplate.2.2.1
  have hlayerRaw : layer =
      ({ capacities := [a, b, c], rank := layer.rank } :
        BoundedCompositionLayer) := by
    cases layer
    simp_all
  let l₁ := layer.rank - (a + c)
  let l₂ := layer.rank - (a + b)
  have hl₁LeV : l₁ ≤ v := by
    dsimp [l₁]
    omega
  have hl₂LeW : l₂ ≤ w := by
    dsimp [l₂]
    omega
  have hvActive : v + 1 - l₁ = 2 := by
    dsimp [l₁]
    simp [min_def] at hzeroUpper hsecondUpper hthirdUpper
    split_ifs at hzeroUpper hsecondUpper hthirdUpper <;> omega
  have hwActive : w + 1 - l₂ = 2 := by
    dsimp [l₂]
    simp [min_def] at hzeroUpper hsecondUpper hthirdUpper
    split_ifs at hzeroUpper hsecondUpper hthirdUpper <;> omega
  have hnormalizedRank :
      layer.rank - (layer.rank - (b + c)) - l₁ - l₂ = 4 := by
    omega
  have hfirstCapacity :
      min (a - (layer.rank - (b + c))) 4 = 2 := by
    simp [min_def] at hzeroUpper
    split_ifs at hzeroUpper ⊢ <;> omega
  have hsecondCapacity : min (b - l₁) 4 = 2 := by
    dsimp [l₁]
    simp [min_def] at hsecondUpper hthirdUpper hzeroUpper
    split_ifs at hsecondUpper hthirdUpper hzeroUpper ⊢ <;> omega
  have hthirdCapacity : min (c - l₂) 4 = 2 := by
    dsimp [l₂]
    simp [min_def] at hsecondUpper hthirdUpper hzeroUpper
    split_ifs at hsecondUpper hthirdUpper hzeroUpper ⊢ <;> omega
  have hnormalizedParent : layer.normalizePlanar =
      ({ capacities := [2, 2, 2], rank := 4 } :
        BoundedCompositionLayer) := by
    rw [hlayerRaw]
    rw [normalizePlanar_three_raw]
    · change BoundedCompositionLayer.mk _ _ = BoundedCompositionLayer.mk _ _
      rw [hnormalizedRank, hfirstCapacity, hsecondCapacity, hthirdCapacity]
    · omega
  have hsourceNormalized : layer.normalizePlanarWord
      [x, v + 1, w + 1] = [0, 2, 2] := by
    rw [hlayerRaw]
    have hword := normalizePlanarWord_three a b c layer.rank x (v + 1)
      (w + 1) hx hy hz hsourceSum
    have hzeroWord : x - (layer.rank - (b + c)) = 0 := by omega
    have honeWord : v + 1 - (layer.rank - (a + c)) = 2 := by
      simpa [l₁] using hvActive
    have htwoWord : w + 1 - (layer.rank - (a + b)) = 2 := by
      simpa [l₂] using hwActive
    rw [hzeroWord, honeWord, htwoWord] at hword
    exact hword
  have htargetNormalized : layer.normalizePlanarWord
      [x + 2, v, w] = [2, 1, 1] := by
    rw [hlayerRaw]
    have hword := normalizePlanarWord_three a b c layer.rank (x + 2) v w
      hu hv hw htargetSum
    have hzeroWord : x + 2 - (layer.rank - (b + c)) = 2 := by omega
    have honeWord : v - l₁ = 1 := by omega
    have htwoWord : w - l₂ = 1 := by omega
    have honeWord' : v - (layer.rank - (a + c)) = 1 := by
      simpa [l₁] using honeWord
    have htwoWord' : w - (layer.rank - (a + b)) = 1 := by
      simpa [l₂] using htwoWord
    rw [hzeroWord, honeWord', htwoWord'] at hword
    exact hword
  apply (badStar_normalizePlanarWord_iff layer [x, v + 1, w + 1]
    [x + 2, v, w] hpositive hproper hdimension hsource htarget).1
  rw [hnormalizedParent, hsourceNormalized, htargetNormalized]
  exact Or.inr e211_triangle_rank_four_smallFactorStar


end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
