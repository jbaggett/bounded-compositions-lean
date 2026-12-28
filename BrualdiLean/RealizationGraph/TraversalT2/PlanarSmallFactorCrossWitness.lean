/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSmallFactorReflection
import Mathlib.Tactic

/-! # Traversal T2: SmallFactor* cross-witness reflection

An individual SmallFactor* witness makes the common active normalization
small.  Every other rejection witness is transported into that same
presentation before the finite certificate is consulted.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- Vertexhood is preserved by simultaneous upper clipping. -/
theorem isVertex_clipPlanarWord_reflection
    (layer : BoundedCompositionLayer) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    layer.clipPlanar.IsVertex (layer.clipPlanarWord word) := by
  rw [clipPlanar, clipPlanarWord]
  let layer0 := layer.clipCoordinate 0
  let word0 := layer.clipCoordinateWord 0 word
  let layer1 := layer0.clipCoordinate 1
  let word1 := layer0.clipCoordinateWord 1 word0
  have hword0 : layer0.IsVertex word0 :=
    isVertex_clipCoordinateWord layer 0 word hdimension (by omega) hword
  have hdimension0 : layer0.dimension = 3 := by simpa [layer0] using hdimension
  have hword1 : layer1.IsVertex word1 :=
    isVertex_clipCoordinateWord layer0 1 word0 hdimension0 (by omega) hword0
  have hdimension1 : layer1.dimension = 3 := by
    simpa [layer1] using hdimension0
  exact isVertex_clipCoordinateWord layer1 2 word1 hdimension1 (by omega) hword1

/-- Vertexhood is preserved by the common active normalization. -/
theorem isVertex_normalizePlanarWord
    (layer : BoundedCompositionLayer) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    layer.normalizePlanar.IsVertex (layer.normalizePlanarWord word) := by
  rw [normalizePlanar, normalizePlanarWord]
  exact isVertex_clipPlanarWord_reflection layer.trimPlanar
    (layer.trimPlanarWord word)
    (by simpa [trimPlanar, trimCoordinate_dimension] using hdimension)
    (isVertex_trimPlanarWord layer word hdimension hword)

/-- Normalization translates each displayed coordinate by its attainable
minimum; upper clipping does not move vertices. -/
theorem coordinate_normalizePlanarWord
    (layer : BoundedCompositionLayer) (word : Vertex) (current : Nat)
    (hdimension : layer.dimension = 3) (hcurrent : current < 3)
    (hword : layer.IsVertex word) :
    layer.normalizePlanar.coordinate (layer.normalizePlanarWord word) current =
      layer.coordinate word current - layer.coordinateMinimum current := by
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  change capacities = [a, b, c] at hcapacities
  subst capacities
  rw [isVertex_iff_of_three_capacities
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer)
    word a b c rfl] at hword
  rcases hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  rw [normalizePlanarWord_three a b c rank x y z hx hy hz hsum]
  interval_cases current <;>
    simp [coordinate, coordinateMinimum, totalCapacity, capacity] <;>
    omega

/-- The active capacity is the length of the attainable coordinate interval. -/
theorem capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum
    (layer : BoundedCompositionLayer) (current : Nat)
    (hdimension : layer.dimension = 3) (hcurrent : current < 3)
    (hproper : layer.ProperRank) :
    layer.normalizePlanar.capacity current =
      layer.coordinateMaximum current - layer.coordinateMinimum current := by
  rcases layer with ⟨capacities, rank⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  change capacities = [a, b, c] at hcapacities
  subst capacities
  simp [ProperRank, totalCapacity] at hproper
  rw [normalizePlanar_three_reflection a b c rank (by omega)]
  interval_cases current <;>
    simp [capacity, coordinateMaximum, coordinateMinimum, totalCapacity,
      min_def] <;>
    split_ifs <;> omega

/-- One SmallFactor* witness controls two independently supplied rejected
interfaces because all three words are reflected into the same presentation. -/
theorem close_extreme_rejections_of_smallFactorStar
    (layer : BoundedCompositionLayer) (terminal first second : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hterminal : layer.IsVertex terminal) (hfirst : layer.IsVertex first)
    (hsecond : layer.IsVertex second)
    (hextreme :
      (layer.coordinate first 0 = layer.coordinateMinimum 0 ∧
          layer.coordinate second 0 = layer.coordinateMinimum 0) ∨
        (layer.coordinate first 0 = layer.coordinateMaximum 0 ∧
          layer.coordinate second 0 = layer.coordinateMaximum 0))
    (hfirstRejected : terminal = first ∨ layer.BadStar terminal first)
    (hsecondRejected : terminal = second ∨ layer.BadStar terminal second)
    (hsmall : layer.SmallFactorStar terminal first ∨
      layer.SmallFactorStar terminal second) :
    layer.coordinate first 1 ≤ layer.coordinate second 1 + 1 ∧
      layer.coordinate second 1 ≤ layer.coordinate first 1 + 1 := by
  let normalized := layer.normalizePlanar
  let normalizedWord := layer.normalizePlanarWord
  have hterminalNormalized : normalized.IsVertex (normalizedWord terminal) :=
    isVertex_normalizePlanarWord layer terminal hdimension hterminal
  have hfirstNormalized : normalized.IsVertex (normalizedWord first) :=
    isVertex_normalizePlanarWord layer first hdimension hfirst
  have hsecondNormalized : normalized.IsVertex (normalizedWord second) :=
    isVertex_normalizePlanarWord layer second hdimension hsecond
  have hpositiveNormalized : normalized.PositiveCapacities :=
    normalizePlanar_positiveCapacities layer hpositive hproper hdimension
  have hproperNormalized : normalized.ProperRank :=
    normalizePlanar_properRank layer hpositive hproper hdimension
  have hactiveNormalized : normalized.IsActivelyTrimmed :=
    normalizePlanar_isActivelyTrimmed layer hpositive hproper hdimension
  have hdimensionNormalized : normalized.dimension = 3 := hactiveNormalized.1
  have hsmallNormalized :
      normalized.SmallFactorStar (normalizedWord terminal) (normalizedWord first) ∨
        normalized.SmallFactorStar (normalizedWord terminal) (normalizedWord second) := by
    rcases hsmall with hsmall | hsmall
    · exact Or.inl ((smallFactorStar_normalizePlanarWord_iff layer terminal first
        hpositive hproper hdimension hterminal hfirst).2 hsmall)
    · exact Or.inr ((smallFactorStar_normalizePlanarWord_iff layer terminal second
        hpositive hproper hdimension hterminal hsecond).2 hsmall)
  have hpresentationExists : ∃ presentation : SmallActivePresentation,
      normalized = presentation.layer := by
    rcases hsmall with hsmall | hsmall
    · exact (exists_unique_smallActivePresentation_of_smallFactorStar layer
        terminal first hpositive hproper hdimension hterminal hfirst hsmall).exists
    · exact (exists_unique_smallActivePresentation_of_smallFactorStar layer
        terminal second hpositive hproper hdimension hterminal hsecond hsmall).exists
  obtain ⟨presentation, hpresentation⟩ := hpresentationExists
  have horder : normalized.vertices.length ≤ 10 := by
    rcases hsmallNormalized with hsmall | hsmall
    · exact vertices_length_le_ten_of_smallFactorStar normalized _ _ hsmall
    · exact vertices_length_le_ten_of_smallFactorStar normalized _ _ hsmall
  have hfirstRejectedNormalized :
      normalizedWord terminal = normalizedWord first ∨
        normalized.BadStar (normalizedWord terminal) (normalizedWord first) := by
    rcases hfirstRejected with rfl | hbad
    · exact Or.inl rfl
    · exact Or.inr ((badStar_normalizePlanarWord_iff layer terminal first
        hpositive hproper hdimension hterminal hfirst).2 hbad)
  have hsecondRejectedNormalized :
      normalizedWord terminal = normalizedWord second ∨
        normalized.BadStar (normalizedWord terminal) (normalizedWord second) := by
    rcases hsecondRejected with rfl | hbad
    · exact Or.inl rfl
    · exact Or.inr ((badStar_normalizePlanarWord_iff layer terminal second
        hpositive hproper hdimension hterminal hsecond).2 hbad)
  have hextremeNormalized :
      (normalized.coordinate (normalizedWord first) 0 = 0 ∧
          normalized.coordinate (normalizedWord second) 0 = 0) ∨
        (normalized.coordinate (normalizedWord first) 0 = normalized.capacity 0 ∧
          normalized.coordinate (normalizedWord second) 0 = normalized.capacity 0) := by
    have hfirstCoordinate := coordinate_normalizePlanarWord layer first 0
      hdimension (by omega) hfirst
    have hsecondCoordinate := coordinate_normalizePlanarWord layer second 0
      hdimension (by omega) hsecond
    rcases hextreme with hminimum | hmaximum
    · left
      dsimp [normalized, normalizedWord]
      omega
    · right
      have hcapacity :=
        capacity_normalizePlanar_eq_coordinateMaximum_sub_minimum layer 0
          hdimension (by omega) hproper
      dsimp [normalized, normalizedWord] at hcapacity ⊢
      omega
  have hcloseNormalized :
      normalized.coordinate (normalizedWord first) 1 ≤
          normalized.coordinate (normalizedWord second) 1 + 1 ∧
        normalized.coordinate (normalizedWord second) 1 ≤
          normalized.coordinate (normalizedWord first) 1 + 1 := by
    rw [hpresentation]
    exact close_extreme_rejections_of_smallActivePresentation presentation
      (by simpa [← hpresentation] using hpositiveNormalized)
      (by simpa [← hpresentation] using hproperNormalized)
      (by simpa [← hpresentation] using hactiveNormalized)
      (by simpa [← hpresentation] using horder)
      (normalizedWord terminal) (normalizedWord first) (normalizedWord second)
      (by simpa [← hpresentation] using hterminalNormalized)
      (by simpa [← hpresentation] using hfirstNormalized)
      (by simpa [← hpresentation] using hsecondNormalized)
      (by simpa [← hpresentation] using hextremeNormalized)
      (by simpa [← hpresentation] using hfirstRejectedNormalized)
      (by simpa [← hpresentation] using hsecondRejectedNormalized)
  have hfirstCoordinate := coordinate_normalizePlanarWord layer first 1
    hdimension (by omega) hfirst
  have hsecondCoordinate := coordinate_normalizePlanarWord layer second 1
    hdimension (by omega) hsecond
  have hfirstMinimum := coordinateMinimum_le_coordinate_of_isVertex layer 1
    first hdimension (by omega) hfirst
  have hsecondMinimum := coordinateMinimum_le_coordinate_of_isVertex layer 1
    second hdimension (by omega) hsecond
  dsimp [normalized, normalizedWord] at hcloseNormalized
  omega

/-! ## Symbolic equality/Corridor residue -/

/-- Corridor is symmetric in its two endpoints. -/
theorem corridor_symm
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hcorridor : layer.Corridor left right) :
    layer.Corridor right left := by
  rcases hcorridor with
    ⟨hdimension, hleft, hright, hne, view, hview, hrow,
      hlower, hupper, hlength, hcomplete⟩
  refine ⟨hdimension, hright, hleft, hne.symm, view, hview, hrow.symm,
    ?_, ?_, ?_, ?_⟩
  · rwa [← hrow]
  · rwa [← hrow]
  · rwa [← hrow]
  · intro vertex
    rw [← hrow]
    simpa [or_comm] using hcomplete vertex

/-- SmallFactor* is symmetric in its two endpoints. -/
theorem smallFactorStar_symm
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hsmall : layer.SmallFactorStar left right) :
    layer.SmallFactorStar right left := by
  rcases hsmall with
    ⟨hdimension, hleft, hright, hne, hnotAdjacent, view, hview,
      literal, hliteral, hprofile, hpairs⟩
  have hnotAdjacent' : ¬ layer.Adjacent right left := by
    intro hadjacent
    apply hnotAdjacent
    rcases hadjacent with ⟨hright', hleft', htransfer | htransfer⟩
    · exact ⟨hleft', hright', Or.inr htransfer⟩
    · exact ⟨hleft', hright', Or.inl htransfer⟩
  refine ⟨hdimension, hright, hleft, hne.symm, hnotAdjacent', view, hview,
    literal, hliteral, hprofile, ?_⟩
  rcases hpairs with hpairs | hpairs
  · exact Or.inr ⟨hpairs.2, hpairs.1⟩
  · exact Or.inl ⟨hpairs.2, hpairs.1⟩

/-- Bad* is symmetric in its two endpoints. -/
theorem badStar_symm
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hbad : layer.BadStar left right) :
    layer.BadStar right left := by
  rcases hbad with hcorridor | hsmall
  · exact Or.inl (corridor_symm layer left right hcorridor)
  · exact Or.inr (smallFactorStar_symm layer left right hsmall)

set_option maxHeartbeats 1000000 in
-- The proof closes the 36 ordered-view pairs by Presburger arithmetic.
/-- Two Corridor rejections on one coordinate-zero extreme interface have
column coordinates at distance at most one. -/
theorem close_extreme_corridor_rejections
    (layer : BoundedCompositionLayer) (terminal first second : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hterminal : layer.IsVertex terminal) (hfirst : layer.IsVertex first)
    (hsecond : layer.IsVertex second)
    (hextreme :
      (layer.coordinate first 0 = layer.coordinateMinimum 0 ∧
          layer.coordinate second 0 = layer.coordinateMinimum 0) ∨
        (layer.coordinate first 0 = layer.coordinateMaximum 0 ∧
          layer.coordinate second 0 = layer.coordinateMaximum 0))
    (hfirstCorridor : layer.Corridor terminal first)
    (hsecondCorridor : layer.Corridor terminal second) :
    layer.coordinate first 1 ≤ layer.coordinate second 1 + 1 ∧
      layer.coordinate second 1 ≤ layer.coordinate first 1 + 1 := by
  have hfirstExtreme :
      layer.coordinate first 0 = layer.coordinateMinimum 0 ∨
        layer.coordinate first 0 = layer.coordinateMaximum 0 := by
    rcases hextreme with hminimum | hmaximum
    · exact Or.inl hminimum.1
    · exact Or.inr hmaximum.1
  have hsecondExtreme :
      layer.coordinate second 0 = layer.coordinateMinimum 0 ∨
        layer.coordinate second 0 = layer.coordinateMaximum 0 := by
    rcases hextreme with hminimum | hmaximum
    · exact Or.inl hminimum.2
    · exact Or.inr hmaximum.2
  have hfirstLocal := proper_half_reject_locality layer terminal first 0
    hpositive hproper hdimension (by omega) hfirstExtreme hfirstCorridor
  have hsecondLocal := proper_half_reject_locality layer terminal second 0
    hpositive hproper hdimension (by omega) hsecondExtreme hsecondCorridor
  rcases hfirstCorridor with
    ⟨_, _, _, _, firstView, _, hfirstShared, _, _, _, _⟩
  rcases hsecondCorridor with
    ⟨_, _, _, _, secondView, _, hsecondShared, _, _, _, _⟩
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rw [isVertex_iff_of_three_capacities layer terminal a b c hcapacities] at hterminal
  rw [isVertex_iff_of_three_capacities layer first a b c hcapacities] at hfirst
  rw [isVertex_iff_of_three_capacities layer second a b c hcapacities] at hsecond
  rcases hterminal with ⟨x, hx, y, hy, z, hz, rfl, hterminalSum⟩
  rcases hfirst with ⟨u, hu, v, hv, w, hw, rfl, hfirstSum⟩
  rcases hsecond with ⟨p, hp, q, hq, r, hr, rfl, hsecondSum⟩
  cases firstView <;> cases secondView
  all_goals simp [coordinate, OrderedPlanarView.rowCoordinate] at *
  all_goals omega

/-- Equality and Corridor rejections already satisfy the common-interface
bound, without any finite classification. -/
theorem close_extreme_eq_or_corridor_rejections
    (layer : BoundedCompositionLayer) (terminal first second : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hterminal : layer.IsVertex terminal) (hfirst : layer.IsVertex first)
    (hsecond : layer.IsVertex second)
    (hextreme :
      (layer.coordinate first 0 = layer.coordinateMinimum 0 ∧
          layer.coordinate second 0 = layer.coordinateMinimum 0) ∨
        (layer.coordinate first 0 = layer.coordinateMaximum 0 ∧
          layer.coordinate second 0 = layer.coordinateMaximum 0))
    (hfirstRejected : terminal = first ∨ layer.Corridor terminal first)
    (hsecondRejected : terminal = second ∨ layer.Corridor terminal second) :
    layer.coordinate first 1 ≤ layer.coordinate second 1 + 1 ∧
      layer.coordinate second 1 ≤ layer.coordinate first 1 + 1 := by
  rcases hfirstRejected with rfl | hfirstCorridor
  · rcases hsecondRejected with rfl | hsecondCorridor
    · omega
    · have hterminalExtreme :
          layer.coordinate terminal 0 = layer.coordinateMinimum 0 ∨
            layer.coordinate terminal 0 = layer.coordinateMaximum 0 := by
        rcases hextreme with hminimum | hmaximum
        · exact Or.inl hminimum.1
        · exact Or.inr hmaximum.1
      have hlocal := proper_half_reject_locality layer terminal second 0
        hpositive hproper hdimension (by omega)
        (by
          rcases hextreme with hminimum | hmaximum
          · exact Or.inl hminimum.2
          · exact Or.inr hmaximum.2)
        hsecondCorridor
      rcases hextreme with hminimum | hmaximum <;> simp_all
  · rcases hsecondRejected with rfl | hsecondCorridor
    · have hlocal := proper_half_reject_locality layer terminal first 0
        hpositive hproper hdimension (by omega)
        (by
          rcases hextreme with hminimum | hmaximum
          · exact Or.inl hminimum.1
          · exact Or.inr hmaximum.1)
        hfirstCorridor
      rcases hextreme with hminimum | hmaximum <;> simp_all
    · exact close_extreme_corridor_rejections layer terminal first second
        hpositive hproper hdimension hterminal hfirst hsecond hextreme
        hfirstCorridor hsecondCorridor

/-- Complete cross-witness locality for equality/Corridor/SmallFactor*
rejection at an extreme coordinate-zero interface. -/
theorem close_extreme_ecs_rejections
    (layer : BoundedCompositionLayer) (terminal first second : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hterminal : layer.IsVertex terminal) (hfirst : layer.IsVertex first)
    (hsecond : layer.IsVertex second)
    (hextreme :
      (layer.coordinate first 0 = layer.coordinateMinimum 0 ∧
          layer.coordinate second 0 = layer.coordinateMinimum 0) ∨
        (layer.coordinate first 0 = layer.coordinateMaximum 0 ∧
          layer.coordinate second 0 = layer.coordinateMaximum 0))
    (hfirstRejected : terminal = first ∨ layer.BadStar terminal first)
    (hsecondRejected : terminal = second ∨ layer.BadStar terminal second) :
    layer.coordinate first 1 ≤ layer.coordinate second 1 + 1 ∧
      layer.coordinate second 1 ≤ layer.coordinate first 1 + 1 := by
  by_cases hfirstSmall : layer.SmallFactorStar terminal first
  · exact close_extreme_rejections_of_smallFactorStar layer terminal first second
      hpositive hproper hdimension hterminal hfirst hsecond hextreme
      hfirstRejected hsecondRejected (Or.inl hfirstSmall)
  by_cases hsecondSmall : layer.SmallFactorStar terminal second
  · exact close_extreme_rejections_of_smallFactorStar layer terminal first second
      hpositive hproper hdimension hterminal hfirst hsecond hextreme
      hfirstRejected hsecondRejected (Or.inr hsecondSmall)
  apply close_extreme_eq_or_corridor_rejections layer terminal first second
    hpositive hproper hdimension hterminal hfirst hsecond hextreme
  · rcases hfirstRejected with hequal | hbad
    · exact Or.inl hequal
    · rcases hbad with hcorridor | hsmall
      · exact Or.inr hcorridor
      · exact False.elim (hfirstSmall hsmall)
  · rcases hsecondRejected with hequal | hbad
    · exact Or.inl hequal
    · rcases hbad with hcorridor | hsmall
      · exact Or.inr hcorridor
      · exact False.elim (hsecondSmall hsmall)

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
