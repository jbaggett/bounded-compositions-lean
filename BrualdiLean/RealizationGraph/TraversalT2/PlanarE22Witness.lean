/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarCornerWitnesses

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

theorem nat_sub_add_one_add (rank x amount : Nat) :
    rank - (x + (1 + amount)) = rank - x - 1 - amount := by
  omega

set_option maxHeartbeats 200000 in
/-- The canonical first-coordinate E22 construction. -/
theorem witness_E22_view012
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (_hne : source ≠ target) (_hbad : ¬ layer.BadStar source target)
    (htemplate : IsE22CornerTemplate layer .view012 source target) :
    layer.SelectedCutWitness source target := by
  rcases planarChart layer source target hdimension hpositive hsource htarget with
    ⟨a, b, c, x, y, z, u, v, w, hcapacities, ha, hb, hc,
      rfl, hx, hy, hz, hsourceSum, rfl, hu, hv, hw, htargetSum⟩
  simp [IsE22CornerTemplate, IsE22Difference, permute, hcapacities,
    coordinate, t0, t1, totalCapacity, capacity] at htemplate
  have huEq : u = x + 2 := htemplate.1.1
  have hyEq : y = v + 2 := htemplate.1.2.1
  have hwEq : w = z := htemplate.1.2.2.symm
  subst u
  subst y
  subst w
  have hzeroLower : x = layer.rank - (b + c) := htemplate.2.1
  have hzeroUpper : x + 2 = min a layer.rank := htemplate.2.2.1
  have honeLower : v = layer.rank - (a + c) := by
    have := htemplate.2.2.2.1
    omega
  have honeUpper : v + 2 = min b layer.rank := htemplate.2.2.2.2
  let ell := layer.rank - (a + b)
  let z₀ := z - ell
  let b₂ := min (c - ell) (2 + z₀)
  let lambda := 2 + z₀ - b₂
  have hproperNorm : 0 < layer.rank ∧ layer.rank < a + b + c := by
    simpa [ProperRank, totalCapacity, hcapacities, Nat.add_assoc] using hproper
  have hellLeZ : ell ≤ z := by
    dsimp [ell]
    omega
  have hzSplit : z = ell + z₀ := by
    dsimp [z₀]
    omega
  have hb₂Bounds : 1 ≤ b₂ ∧ b₂ ≤ 4 := by
    have hellLtC : ell < c := by
      dsimp [ell]
      omega
    have hcapZero : min (a - x) (2 + z₀) = 2 := by
      dsimp [z₀, ell]
      by_cases haRank : a ≤ layer.rank
      · rw [min_eq_left haRank] at hzeroUpper
        simp [min_def]
        split_ifs <;> omega
      · rw [min_eq_right (Nat.le_of_not_ge haRank)] at hzeroUpper
        simp [min_def]
        split_ifs <;> omega
    have hcapOne : min (b - v) (2 + z₀) = 2 := by
      dsimp [z₀, ell]
      by_cases hbRank : b ≤ layer.rank
      · rw [min_eq_left hbRank] at honeUpper
        simp [min_def]
        split_ifs <;> omega
      · rw [min_eq_right (Nat.le_of_not_ge hbRank)] at honeUpper
        simp [min_def]
        split_ifs <;> omega
    have hminimumZero :
        2 + z₀ - ((b - v) + (c - ell)) = 0 := by
      dsimp [z₀, ell]
      omega
    have hminimumOne :
        2 + z₀ - ((a - x) + (c - ell)) = 0 := by
      dsimp [z₀, ell]
      omega
    have hminimumTwo :
        2 + z₀ - ((a - x) + (b - v)) = 0 := by
      dsimp [z₀, ell]
      omega
    have htriangle := activeCapacity_triangle
      (a - x) (b - v) (c - ell) (2 + z₀)
    have hb₂Positive : 0 < b₂ := by
      dsimp [b₂]
      simp [min_def]
      split_ifs <;> omega
    change min (c - ell) (2 + z₀) -
      (2 + z₀ - ((a - x) + (b - v))) ≤
        (min (a - x) (2 + z₀) -
          (2 + z₀ - ((b - v) + (c - ell)))) +
        (min (b - v) (2 + z₀) -
          (2 + z₀ - ((a - x) + (c - ell)))) at htriangle
    rw [hminimumZero, hminimumOne, hminimumTwo] at htriangle
    simp [hcapZero, hcapOne] at htriangle
    omega
  have hz₀Bounds : b₂ - 2 ≤ z₀ ∧ z₀ ≤ min 2 b₂ := by
    have hz₀LeB₂ : z₀ ≤ b₂ := by
      dsimp [b₂, z₀, ell]
      simp [min_def]
      split_ifs <;> omega
    have hb₂LeRank : b₂ ≤ 2 + z₀ := min_le_right _ _
    have hz₀LeTwo : z₀ ≤ 2 := by
      have hcapZero : min (a - x) (2 + z₀) = 2 := by
        dsimp [z₀, ell]
        by_cases haRank : a ≤ layer.rank
        · rw [min_eq_left haRank] at hzeroUpper
          simp [min_def]
          split_ifs <;> omega
        · rw [min_eq_right (Nat.le_of_not_ge haRank)] at hzeroUpper
          simp [min_def]
          split_ifs <;> omega
      have hcapOne : min (b - v) (2 + z₀) = 2 := by
        dsimp [z₀, ell]
        by_cases hbRank : b ≤ layer.rank
        · rw [min_eq_left hbRank] at honeUpper
          simp [min_def]
          split_ifs <;> omega
        · rw [min_eq_right (Nat.le_of_not_ge hbRank)] at honeUpper
          simp [min_def]
          split_ifs <;> omega
      have hminimumTwo :
          2 + z₀ - ((a - x) + (b - v)) = 0 := by
        dsimp [z₀, ell]
        omega
      simp [min_def] at hcapZero hcapOne
      split_ifs at hcapZero <;> split_ifs at hcapOne <;> omega
    exact ⟨by omega, by simp [min_def]; split_ifs <;> omega⟩
  have hlambdaLeTwo : lambda ≤ 2 := by
    dsimp [lambda]
    omega
  let lowerInterface : Vertex :=
    [x, v + lambda, ell + (2 + z₀ - lambda)]
  let upperInterface : Vertex :=
    if 0 < lambda then
      [x + 1, v + lambda - 1, ell + (2 + z₀ - lambda)]
    else
      [x + 1, v, ell + (1 + z₀)]
  have hsourceUpper : [x, v + 2, z] = layer.rowUpperEndpoint x := by
    exact e22_source_eq_rowUpperEndpoint layer a b c x v z hcapacities
      hsourceSum honeUpper
  have hcolumnLower : layer.rank - (x + c) = v + lambda := by
    dsimp [lambda, b₂, z₀, ell]
    exact e22_columnLower_arithmetic a b c layer.rank x v z hx (by omega) hz
      hsourceSum hzeroLower honeLower
  have hlowerForm : lowerInterface = layer.rowLowerEndpoint x := by
    simp [lowerInterface, rowLowerEndpoint, columnLower, capacity,
      hcapacities, OrderedPlanarView.residualCoordinate]
    omega
  have hlowerVertex : layer.IsVertex lowerInterface := by
    rw [hlowerForm]
    have hbounds := isVertex_planar_bounds layer .view012 [x, v + 2, z]
      hdimension hsource
    apply rowLowerEndpoint_isVertex layer x hdimension
    · simpa using hbounds.1
    · simpa using hbounds.2.1
  have hupperVertex : layer.IsVertex upperInterface := by
    apply (isVertex_iff_of_three_capacities layer upperInterface a b c
      hcapacities).2
    dsimp [upperInterface]
    split_ifs with hlambda
    · simp
      omega
    · simp
      omega
  have hcutCapacity : x < a := by omega
  let current : LayerCut layer :=
    { coordinate := 0
      coordinate_lt_dimension := by omega
      cut := x
      cut_lt_capacity := by
        simpa [capacity, hcapacities] using hcutCapacity }
  have hseparates : current.Separates [x, v + 2, z] [x + 2, v, z] := by
    exact ⟨⟨hsource, by simp [current, coordinate]⟩,
      ⟨htarget, by simp [current, coordinate]⟩⟩
  have hedge : current.CrossingEdge lowerInterface upperInterface := by
    dsimp [upperInterface]
    split_ifs with hlambda
    · rw [show lowerInterface =
          [x, v + lambda, ell + (2 + z₀ - lambda)] by rfl]
      exact crossingEdge_zero_gain_loss_one layer x (v + lambda)
        (ell + (2 + z₀ - lambda)) current hdimension rfl rfl
        hlowerVertex
        (by simpa [upperInterface, if_pos hlambda] using hupperVertex)
        (by omega)
    · have hlambdaZero : lambda = 0 := by omega
      rw [show lowerInterface =
          [x, v + lambda, ell + (2 + z₀ - lambda)] by rfl]
      convert
        (crossingEdge_zero_gain_loss_two layer x v (ell + (2 + z₀))
          current hdimension rfl rfl
          (by simpa [lowerInterface, hlambdaZero] using hlowerVertex)
          (by convert hupperVertex using 1 <;> simp [upperInterface,
              hlambdaZero] <;> omega) (by omega)) using 1 <;>
        simp [hlambdaZero] <;> omega
  have hlowerDA : current.lowerLayer.DegenerateAwarePair
      [x, v + 2, z] lowerInterface := by
    rw [hsourceUpper, hlowerForm]
    exact lowerLayer_degenerateAwarePair_rowEndpoints_reverse_of_cut_eq_t0
      layer current [x, v + 2, z] hdimension hpositive rfl
      (by simpa [current, t0, totalCapacity, capacity, hcapacities] using
        hzeroLower) hsource
      (by simp [current, coordinate])
  have hupperProper : current.cut + 1 < layer.t1 current.coordinate := by
    simpa [current, t1, capacity, hcapacities] using
      (show x + 1 < min a layer.rank by omega)
  have hupperHalf := upperLayer_positive_proper_effective_of_cut_succ_lt_t1
    layer current hpositive hproper hdimension hupperProper
  have hupperInterfaceHalf : current.upperLayer.IsVertex
      (current.translateUpper upperInterface) :=
    current.upperLayer_isVertex_translateUpper upperInterface
      ⟨hupperVertex, by
        have := hedge.2.2
        omega⟩
  have htargetHalf : current.upperLayer.IsVertex
      (current.translateUpper [x + 2, v, z]) :=
    current.upperLayer_isVertex_translateUpper [x + 2, v, z]
      ⟨htarget, by simp [current, coordinate]⟩
  have hupperRaw : current.upperLayer =
      ({ capacities := [a - x - 1, b, c], rank := layer.rank - x - 1 } :
        BoundedCompositionLayer) := by
    simp [current, LayerCut.upperLayer, hcapacities, capacity, replaceAt]
  have hnormalized : current.upperLayer.normalizePlanar =
      ({ capacities := [1, 2, b₂], rank := 1 + z₀ } :
        BoundedCompositionLayer).clipPlanar := by
    rw [hupperRaw]
    exact e22_upper_normalize a b c layer.rank x v z hx hv hz hsourceSum
      hzeroLower hzeroUpper honeLower honeUpper
  have htargetNormalized : current.upperLayer.normalizePlanarWord
      (current.translateUpper [x + 2, v, z]) = [1, 0, z₀] := by
    rw [hupperRaw]
    have htranslated : current.translateUpper [x + 2, v, z] = [1, v, z] := by
      simp [current, LayerCut.translateUpper, coordinate, replaceAt]
    rw [htranslated]
    simpa [z₀, ell] using e22_upper_target_normalizeWord a b c layer.rank
      x v z (by omega) (by omega) hz hsourceSum hzeroLower honeLower
  have hupperMinimumZero :
      layer.rank - x - 1 - (b + c) = 0 :=
    e22_upper_minimum_zero a b c layer.rank x v z (by omega) (by omega)
      hsourceSum hzeroLower
  have hupperMinimumOne :
      layer.rank - x - 1 - (a - x - 1 + c) = v :=
    e22_upper_minimum_one a b c layer.rank x v z (by omega) (by omega)
      hsourceSum honeLower
  have hupperMinimumTwo :
      layer.rank - x - 1 - (a - x - 1 + b) = ell := by
    dsimp [ell]
    exact e22_upper_minimum_two a b c layer.rank x v z (by omega)
      (by omega) hsourceSum hzeroLower honeLower
  have hinterfaceNormalized : current.upperLayer.normalizePlanarWord
      (current.translateUpper upperInterface) =
        (if 0 < lambda then [0, lambda - 1, 2 + z₀ - lambda]
          else [0, 0, 1 + z₀]) := by
    rw [hupperRaw]
    dsimp [upperInterface]
    split_ifs with hlambda
    · simp [current, LayerCut.translateUpper, coordinate, replaceAt]
      rw [normalizePlanarWord_three]
      all_goals try dsimp [ell]
      all_goals try simp only [hupperMinimumZero, hupperMinimumOne,
        hupperMinimumTwo, nat_sub_add_one_add]
      all_goals try omega
      all_goals simp [ell]
      all_goals omega
    · simp [current, LayerCut.translateUpper, coordinate, replaceAt]
      rw [normalizePlanarWord_three]
      all_goals try dsimp [ell]
      all_goals try simp only [hupperMinimumZero, hupperMinimumOne,
        hupperMinimumTwo, nat_sub_add_one_add]
      all_goals try omega
      all_goals simp [ell]
      all_goals omega
  have hupperNotBad : ¬ current.upperLayer.BadStar
      (current.translateUpper upperInterface)
      (current.translateUpper [x + 2, v, z]) := by
    intro hbadUpper
    have hbadNormalized :=
      (badStar_normalizePlanarWord_iff current.upperLayer
        (current.translateUpper upperInterface)
        (current.translateUpper [x + 2, v, z]) hupperHalf.1 hupperHalf.2.1
        (current.upperLayer_dimension.trans hdimension) hupperInterfaceHalf
        htargetHalf).2 hbadUpper
    rw [hnormalized, hinterfaceNormalized, htargetNormalized] at hbadNormalized
    let canonical : BoundedCompositionLayer :=
      { capacities := [1, 2, b₂], rank := 1 + z₀ }
    let interfaceNormalized : Vertex :=
      if 0 < lambda then [0, lambda - 1, 2 + z₀ - lambda]
      else [0, 0, 1 + z₀]
    have hcanonicalData := e22_upper_residue_transport_data b₂ z₀
      hb₂Bounds.1 hb₂Bounds.2 hz₀Bounds.1 hz₀Bounds.2
    change canonical.PositiveCapacities ∧ canonical.ProperRank ∧
      canonical.dimension = 3 ∧ canonical.IsVertex interfaceNormalized ∧
      canonical.IsVertex [1, 0, z₀] ∧
      canonical.clipPlanarWord interfaceNormalized = interfaceNormalized ∧
      canonical.clipPlanarWord [1, 0, z₀] = [1, 0, z₀] at hcanonicalData
    rcases hcanonicalData with ⟨hcanonicalPositive, hcanonicalProper,
      hcanonicalDimension, hcanonicalInterface, hcanonicalTarget,
      hclipInterface, hclipTarget⟩
    have hbadCanonical : canonical.BadStar interfaceNormalized [1, 0, z₀] := by
      apply (badStar_clipPlanarWord_iff canonical interfaceNormalized
        [1, 0, z₀] hcanonicalPositive hcanonicalProper hcanonicalDimension
        hcanonicalInterface hcanonicalTarget).1
      rw [hclipInterface, hclipTarget]
      simpa [canonical, interfaceNormalized] using hbadNormalized
    exact e22_upper_not_badStar_residue b₂ z₀ hb₂Bounds.1 hb₂Bounds.2
      hz₀Bounds.1 hz₀Bounds.2 hbadCanonical
  have htranslatedNe : current.translateUpper upperInterface ≠
      current.translateUpper [x + 2, v, z] := by
    intro hequal
    have := congrArg (fun word => word.getD 0 0) hequal
    dsimp [upperInterface] at this
    split_ifs at this <;>
      simp [current, LayerCut.translateUpper, coordinate, replaceAt] at this
  have hupperDA : current.upperLayer.DegenerateAwarePair
      (current.translateUpper upperInterface)
      (current.translateUpper [x + 2, v, z]) :=
    da_of_proper_half current.upperLayer
      (current.translateUpper upperInterface)
      (current.translateUpper [x + 2, v, z]) hupperInterfaceHalf htargetHalf
      hupperHalf.1 hupperHalf.2.1
      (current.upperLayer_dimension.trans hdimension) htranslatedNe hupperNotBad
  exact ⟨[x, v + 2, z], [x + 2, v, z], current, lowerInterface,
    upperInterface, Or.inl ⟨rfl, rfl⟩, hseparates, hedge, hlowerDA, hupperDA⟩

/-- The full E22 witness in an arbitrary displayed coordinate view. -/
theorem witness_E22
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hne : source ≠ target) (hbad : ¬ layer.BadStar source target)
    (htemplate : IsE22CornerTemplate layer view source target) :
    layer.SelectedCutWitness source target := by
  let displayed := layer.permute view
  let displayedSource := view.permuteWord source
  let displayedTarget := view.permuteWord target
  have hsourceDisplayed : displayed.IsVertex displayedSource :=
    isVertex_permuteWord layer view source hdimension hsource
  have htargetDisplayed : displayed.IsVertex displayedTarget :=
    isVertex_permuteWord layer view target hdimension htarget
  have hneDisplayed : displayedSource ≠ displayedTarget := by
    intro hequal
    apply hne
    have := congrArg view.restoreWord hequal
    simpa [displayedSource, displayedTarget,
      view.restoreWord_permuteWord source
        ((layer.isVertex_length source hsource).trans hdimension),
      view.restoreWord_permuteWord target
        ((layer.isVertex_length target htarget).trans hdimension)] using this
  have hbadDisplayed : ¬ displayed.BadStar displayedSource displayedTarget := by
    intro hstar
    apply hbad
    exact (badStar_permuteWord_iff layer view source target hdimension
      hsource htarget).1 hstar
  have htemplateDisplayed : IsE22CornerTemplate displayed .view012
      displayedSource displayedTarget :=
    (isE22CornerTemplate_permute_to_view012 layer view source target
      hdimension hsource htarget).1 htemplate
  have hwitness := witness_E22_view012 displayed displayedSource displayedTarget
    (permute_positiveCapacities layer view hdimension hpositive)
    (permute_properRank layer view hdimension hproper) (by simp [displayed])
    hsourceDisplayed htargetDisplayed hneDisplayed hbadDisplayed
    htemplateDisplayed
  exact selectedCutWitness_of_permute layer view source target hdimension
    hsource htarget hwitness

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
