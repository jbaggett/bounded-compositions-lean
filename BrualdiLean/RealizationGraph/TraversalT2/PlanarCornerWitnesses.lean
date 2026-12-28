/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarE11Witness
import BrualdiLean.RealizationGraph.TraversalT2.PlanarCornerWitnessResidues
import Mathlib.Tactic

/-! # Traversal T2: complete E22 and E211 corner witnesses

This module completes the two double-transfer corner families.  All finite
Bad* leaves are discharged by the reflected residues in
`PlanarCornerWitnessResidues`; the surrounding construction remains uniform
in the capacities and rank.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-! ## Simultaneous planar trimming -/

/-- Apply the landed one-coordinate trim successively in all three displayed
coordinates.  This is proof-side normalization only. -/
def trimPlanar (layer : BoundedCompositionLayer) : BoundedCompositionLayer :=
  (((layer.trimCoordinate 0).trimCoordinate 1).trimCoordinate 2)

/-- The corresponding successive translation of a displayed word. -/
def trimPlanarWord (layer : BoundedCompositionLayer) (word : Vertex) : Vertex :=
  let layer0 := layer.trimCoordinate 0
  let word0 := layer.trimCoordinateWord 0 word
  let layer1 := layer0.trimCoordinate 1
  let word1 := layer0.trimCoordinateWord 1 word0
  layer1.trimCoordinateWord 2 word1

/-- Vertexhood is preserved by the successive planar trim. -/
theorem isVertex_trimPlanarWord
    (layer : BoundedCompositionLayer) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    layer.trimPlanar.IsVertex (layer.trimPlanarWord word) := by
  let layer0 := layer.trimCoordinate 0
  let word0 := layer.trimCoordinateWord 0 word
  let layer1 := layer0.trimCoordinate 1
  let word1 := layer0.trimCoordinateWord 1 word0
  have hword0 : layer0.IsVertex word0 :=
    isVertex_trimCoordinateWord layer 0 word hdimension (by omega) hword
  have hdimension0 : layer0.dimension = 3 := by
    simpa [layer0, trimCoordinate_dimension] using hdimension
  have hword1 : layer1.IsVertex word1 :=
    isVertex_trimCoordinateWord layer0 1 word0 hdimension0 (by omega) hword0
  have hdimension1 : layer1.dimension = 3 := by
    simpa [layer1, trimCoordinate_dimension] using hdimension0
  exact isVertex_trimCoordinateWord layer1 2 word1 hdimension1 (by omega) hword1

/-- Bad* is invariant under the successive three-coordinate trim. -/
theorem badStar_trimPlanarWord_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.trimPlanar.BadStar (layer.trimPlanarWord left)
        (layer.trimPlanarWord right) ↔
      layer.BadStar left right := by
  let layer0 := layer.trimCoordinate 0
  let left0 := layer.trimCoordinateWord 0 left
  let right0 := layer.trimCoordinateWord 0 right
  let layer1 := layer0.trimCoordinate 1
  let left1 := layer0.trimCoordinateWord 1 left0
  let right1 := layer0.trimCoordinateWord 1 right0
  have hpositive0 : layer0.PositiveCapacities :=
    trimCoordinate_positiveCapacities layer 0 hpositive hproper hdimension
      (by omega)
  have hproper0 : layer0.ProperRank :=
    trimCoordinate_properRank layer 0 hpositive hproper hdimension (by omega)
  have hdimension0 : layer0.dimension = 3 := by
    simpa [layer0, trimCoordinate_dimension] using hdimension
  have hleft0 : layer0.IsVertex left0 :=
    isVertex_trimCoordinateWord layer 0 left hdimension (by omega) hleft
  have hright0 : layer0.IsVertex right0 :=
    isVertex_trimCoordinateWord layer 0 right hdimension (by omega) hright
  have hpositive1 : layer1.PositiveCapacities :=
    trimCoordinate_positiveCapacities layer0 1 hpositive0 hproper0 hdimension0
      (by omega)
  have hproper1 : layer1.ProperRank :=
    trimCoordinate_properRank layer0 1 hpositive0 hproper0 hdimension0
      (by omega)
  have hdimension1 : layer1.dimension = 3 := by
    simpa [layer1, trimCoordinate_dimension] using hdimension0
  have hleft1 : layer1.IsVertex left1 :=
    isVertex_trimCoordinateWord layer0 1 left0 hdimension0 (by omega) hleft0
  have hright1 : layer1.IsVertex right1 :=
    isVertex_trimCoordinateWord layer0 1 right0 hdimension0 (by omega) hright0
  rw [show layer.trimPlanar = layer1.trimCoordinate 2 by
      rfl]
  change (layer1.trimCoordinate 2).BadStar
      (layer1.trimCoordinateWord 2 left1)
      (layer1.trimCoordinateWord 2 right1) ↔ layer.BadStar left right
  rw [badStar_trimCoordinateWord_iff layer1 2 left1 right1 hpositive1
      hproper1 hdimension1 (by omega) hleft1 hright1]
  rw [badStar_trimCoordinateWord_iff layer0 1 left0 right0 hpositive0
      hproper0 hdimension0 (by omega) hleft0 hright0]
  exact badStar_trimCoordinateWord_iff layer 0 left right hpositive hproper
    hdimension (by omega) hleft hright

/-- Remove the unattainable upper slack of one coordinate by trimming the
corresponding minimum in the complemented presentation. -/
def clipCoordinate (layer : BoundedCompositionLayer)
    (coordinate : Nat) : BoundedCompositionLayer :=
  (layer.globalComplement.trimCoordinate coordinate).globalComplement

/-- The word map belonging to `clipCoordinate`. -/
def clipCoordinateWord (layer : BoundedCompositionLayer)
    (coordinate : Nat) (word : Vertex) : Vertex :=
  (layer.globalComplement.trimCoordinate coordinate).complementWord
    (layer.globalComplement.trimCoordinateWord coordinate
      (layer.complementWord word))

@[simp] theorem clipCoordinate_dimension (layer : BoundedCompositionLayer)
    (coordinate : Nat) :
    (layer.clipCoordinate coordinate).dimension = layer.dimension := by
  simp [clipCoordinate, trimCoordinate_dimension]

theorem clipCoordinate_positiveCapacities
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    (layer.clipCoordinate coordinate).PositiveCapacities := by
  exact globalComplement_positiveCapacities _
    (trimCoordinate_positiveCapacities layer.globalComplement coordinate
      (globalComplement_positiveCapacities layer hpositive)
      (globalComplement_properRank layer hproper) (by simpa) hcoordinate)

theorem clipCoordinate_properRank
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3) :
    (layer.clipCoordinate coordinate).ProperRank := by
  exact globalComplement_properRank _
    (trimCoordinate_properRank layer.globalComplement coordinate
      (globalComplement_positiveCapacities layer hpositive)
      (globalComplement_properRank layer hproper) (by simpa) hcoordinate)

theorem isVertex_clipCoordinateWord
    (layer : BoundedCompositionLayer) (coordinate : Nat) (word : Vertex)
    (hdimension : layer.dimension = 3) (hcoordinate : coordinate < 3)
    (hword : layer.IsVertex word) :
    (layer.clipCoordinate coordinate).IsVertex
      (layer.clipCoordinateWord coordinate word) := by
  have hcomplement := isVertex_complementWord layer word hdimension hword
  have htrim := isVertex_trimCoordinateWord layer.globalComplement coordinate
    (layer.complementWord word) (by simpa) hcoordinate hcomplement
  exact isVertex_complementWord
    (layer.globalComplement.trimCoordinate coordinate)
    (layer.globalComplement.trimCoordinateWord coordinate
      (layer.complementWord word)) (by simpa [trimCoordinate_dimension]) htrim

/-- Bad* is invariant under removal of one coordinate's upper slack. -/
theorem badStar_clipCoordinateWord_iff
    (layer : BoundedCompositionLayer) (coordinate : Nat)
    (left right : Vertex) (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdimension : layer.dimension = 3)
    (hcoordinate : coordinate < 3) (hleft : layer.IsVertex left)
    (hright : layer.IsVertex right) :
    (layer.clipCoordinate coordinate).BadStar
        (layer.clipCoordinateWord coordinate left)
        (layer.clipCoordinateWord coordinate right) ↔
      layer.BadStar left right := by
  let complement := layer.globalComplement
  let leftComplement := layer.complementWord left
  let rightComplement := layer.complementWord right
  let trimmed := complement.trimCoordinate coordinate
  let leftTrimmed := complement.trimCoordinateWord coordinate leftComplement
  let rightTrimmed := complement.trimCoordinateWord coordinate rightComplement
  have hleftComplement : complement.IsVertex leftComplement :=
    isVertex_complementWord layer left hdimension hleft
  have hrightComplement : complement.IsVertex rightComplement :=
    isVertex_complementWord layer right hdimension hright
  have hcomplementPositive : complement.PositiveCapacities :=
    globalComplement_positiveCapacities layer hpositive
  have hcomplementProper : complement.ProperRank :=
    globalComplement_properRank layer hproper
  have hcomplementDimension : complement.dimension = 3 := by simpa [complement]
  have hleftTrimmed : trimmed.IsVertex leftTrimmed :=
    isVertex_trimCoordinateWord complement coordinate leftComplement
      hcomplementDimension hcoordinate hleftComplement
  have hrightTrimmed : trimmed.IsVertex rightTrimmed :=
    isVertex_trimCoordinateWord complement coordinate rightComplement
      hcomplementDimension hcoordinate hrightComplement
  have htrimmedDimension : trimmed.dimension = 3 := by
    simpa [trimmed, trimCoordinate_dimension] using hcomplementDimension
  change trimmed.globalComplement.BadStar
      (trimmed.complementWord leftTrimmed)
      (trimmed.complementWord rightTrimmed) ↔ layer.BadStar left right
  rw [badStar_complementWord_iff trimmed leftTrimmed rightTrimmed
      htrimmedDimension hleftTrimmed hrightTrimmed]
  rw [badStar_trimCoordinateWord_iff complement coordinate leftComplement
      rightComplement hcomplementPositive hcomplementProper
      hcomplementDimension hcoordinate hleftComplement hrightComplement]
  exact badStar_complementWord_iff layer left right hdimension hleft hright

/-- Clip upper slack in all three displayed coordinates. -/
def clipPlanar (layer : BoundedCompositionLayer) : BoundedCompositionLayer :=
  (((layer.clipCoordinate 0).clipCoordinate 1).clipCoordinate 2)

/-- The corresponding word map for `clipPlanar`. -/
def clipPlanarWord (layer : BoundedCompositionLayer) (word : Vertex) : Vertex :=
  let layer0 := layer.clipCoordinate 0
  let word0 := layer.clipCoordinateWord 0 word
  let layer1 := layer0.clipCoordinate 1
  let word1 := layer0.clipCoordinateWord 1 word0
  layer1.clipCoordinateWord 2 word1

/-- Canonical active-cap normalization: first translate all minima to zero,
then remove all upper slack. -/
def normalizePlanar (layer : BoundedCompositionLayer) : BoundedCompositionLayer :=
  layer.trimPlanar.clipPlanar

/-- The word map for `normalizePlanar`. -/
def normalizePlanarWord (layer : BoundedCompositionLayer) (word : Vertex) : Vertex :=
  layer.trimPlanar.clipPlanarWord (layer.trimPlanarWord word)

theorem badStar_clipPlanarWord_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.clipPlanar.BadStar (layer.clipPlanarWord left)
        (layer.clipPlanarWord right) ↔
      layer.BadStar left right := by
  let layer0 := layer.clipCoordinate 0
  let left0 := layer.clipCoordinateWord 0 left
  let right0 := layer.clipCoordinateWord 0 right
  let layer1 := layer0.clipCoordinate 1
  let left1 := layer0.clipCoordinateWord 1 left0
  let right1 := layer0.clipCoordinateWord 1 right0
  have hp0 := clipCoordinate_positiveCapacities layer 0 hpositive hproper
    hdimension (by omega)
  have hr0 := clipCoordinate_properRank layer 0 hpositive hproper hdimension
    (by omega)
  have hd0 : layer0.dimension = 3 := by simpa [layer0] using hdimension
  have hl0 := isVertex_clipCoordinateWord layer 0 left hdimension (by omega) hleft
  have hh0 := isVertex_clipCoordinateWord layer 0 right hdimension (by omega) hright
  have hp1 := clipCoordinate_positiveCapacities layer0 1 hp0 hr0 hd0 (by omega)
  have hr1 := clipCoordinate_properRank layer0 1 hp0 hr0 hd0 (by omega)
  have hd1 : layer1.dimension = 3 := by simpa [layer1] using hd0
  have hl1 := isVertex_clipCoordinateWord layer0 1 left0 hd0 (by omega) hl0
  have hh1 := isVertex_clipCoordinateWord layer0 1 right0 hd0 (by omega) hh0
  change (layer1.clipCoordinate 2).BadStar
      (layer1.clipCoordinateWord 2 left1)
      (layer1.clipCoordinateWord 2 right1) ↔ layer.BadStar left right
  rw [badStar_clipCoordinateWord_iff layer1 2 left1 right1 hp1 hr1 hd1
      (by omega) hl1 hh1]
  rw [badStar_clipCoordinateWord_iff layer0 1 left0 right0 hp0 hr0 hd0
      (by omega) hl0 hh0]
  exact badStar_clipCoordinateWord_iff layer 0 left right hpositive hproper
    hdimension (by omega) hleft hright

theorem badStar_normalizePlanarWord_iff
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right) :
    layer.normalizePlanar.BadStar (layer.normalizePlanarWord left)
        (layer.normalizePlanarWord right) ↔
      layer.BadStar left right := by
  have htrimPositive := trimCoordinate_positiveCapacities layer 0 hpositive
    hproper hdimension (by omega)
  have htrimProper := trimCoordinate_properRank layer 0 hpositive hproper
    hdimension (by omega)
  have htrim0Dimension : (layer.trimCoordinate 0).dimension = 3 := by
    rw [trimCoordinate_dimension]
    exact hdimension
  have htrim1Positive := trimCoordinate_positiveCapacities
    (layer.trimCoordinate 0) 1 htrimPositive htrimProper htrim0Dimension (by omega)
  have htrim1Proper := trimCoordinate_properRank (layer.trimCoordinate 0) 1
    htrimPositive htrimProper htrim0Dimension (by omega)
  have htrim1Dimension :
      ((layer.trimCoordinate 0).trimCoordinate 1).dimension = 3 := by
    rw [trimCoordinate_dimension, trimCoordinate_dimension]
    exact hdimension
  have htrimPositiveAll := trimCoordinate_positiveCapacities
    ((layer.trimCoordinate 0).trimCoordinate 1) 2 htrim1Positive htrim1Proper
      htrim1Dimension (by omega)
  have htrimProperAll := trimCoordinate_properRank
    ((layer.trimCoordinate 0).trimCoordinate 1) 2 htrim1Positive htrim1Proper
      htrim1Dimension (by omega)
  have htrimDimension : layer.trimPlanar.dimension = 3 := by
    simpa [trimPlanar, trimCoordinate_dimension] using hdimension
  have hleftTrim := isVertex_trimPlanarWord layer left hdimension hleft
  have hrightTrim := isVertex_trimPlanarWord layer right hdimension hright
  change layer.trimPlanar.clipPlanar.BadStar
      (layer.trimPlanar.clipPlanarWord (layer.trimPlanarWord left))
      (layer.trimPlanar.clipPlanarWord (layer.trimPlanarWord right)) ↔
    layer.BadStar left right
  rw [badStar_clipPlanarWord_iff layer.trimPlanar
      (layer.trimPlanarWord left) (layer.trimPlanarWord right)
      htrimPositiveAll htrimProperAll htrimDimension hleftTrim hrightTrim]
  exact badStar_trimPlanarWord_iff layer left right hpositive hproper hdimension
    hleft hright

/-- One upper-slack clipping step has the expected active-cap form. -/
theorem clipCoordinate_three
    (a b c rank coordinate : Nat) (hcoordinate : coordinate < 3)
    (htotal : rank ≤ a + b + c) :
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).clipCoordinate
        coordinate =
      { capacities :=
          match coordinate with
          | 0 => [min a rank, b, c]
          | 1 => [a, min b rank, c]
          | _ => [a, b, min c rank],
        rank := rank } := by
  interval_cases coordinate
  · by_cases ha : a ≤ rank <;>
      simp [clipCoordinate, globalComplement, trimCoordinate,
        coordinateMinimum, totalCapacity, capacity, replaceAt, min_def, ha] <;>
      omega
  · by_cases hb : b ≤ rank <;>
      simp [clipCoordinate, globalComplement, trimCoordinate,
        coordinateMinimum, totalCapacity, capacity, replaceAt, min_def, hb] <;>
      omega
  · by_cases hc : c ≤ rank <;>
      simp [clipCoordinate, globalComplement, trimCoordinate,
        coordinateMinimum, totalCapacity, capacity, replaceAt, min_def, hc] <;>
      omega

/-- The clipping word map is the identity on vertices. -/
theorem clipCoordinateWord_three
    (a b c rank coordinate x y z : Nat) (hcoordinate : coordinate < 3)
    (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c)
    (hsum : x + y + z = rank) :
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).clipCoordinateWord
        coordinate [x, y, z] = [x, y, z] := by
  interval_cases coordinate <;>
    simp [clipCoordinateWord, globalComplement, complementWord,
      trimCoordinate, trimCoordinateWord, coordinateMinimum, totalCapacity,
      capacity, BoundedCompositionLayer.coordinate, replaceAt] <;> omega

/-- Closed form after translating all three coordinate minima. -/
theorem trimPlanar_three (a b c rank : Nat) (htotal : rank ≤ a + b + c) :
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).trimPlanar =
      { capacities :=
          [a - (rank - (b + c)), b - (rank - (a + c)),
            c - (rank - (a + b))],
        rank := rank - (rank - (b + c)) - (rank - (a + c)) -
          (rank - (a + b)) } := by
  change BoundedCompositionLayer.mk _ _ = BoundedCompositionLayer.mk _ _
  congr 1 <;>
    simp [trimPlanar, trimCoordinate, coordinateMinimum, totalCapacity,
      capacity, replaceAt] <;> omega

/-- Closed form of the three-coordinate minimum translation on words. -/
theorem trimPlanarWord_three
    (a b c rank x y z : Nat)
    (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c)
    (hsum : x + y + z = rank) :
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).trimPlanarWord
        [x, y, z] =
      [x - (rank - (b + c)), y - (rank - (a + c)),
        z - (rank - (a + b))] := by
  simp [trimPlanarWord, trimCoordinate, trimCoordinateWord,
    coordinateMinimum, totalCapacity, capacity,
    BoundedCompositionLayer.coordinate, replaceAt]
  omega

/-- Closed form after clipping all upper slack. -/
theorem clipPlanar_three (a b c rank : Nat) (htotal : rank ≤ a + b + c) :
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).clipPlanar =
      { capacities := [min a rank, min b rank, min c rank], rank := rank } := by
  simp only [clipPlanar]
  have hzero := clipCoordinate_three a b c rank 0 (by omega) htotal
  simp at hzero
  rw [hzero]
  have hone := clipCoordinate_three (min a rank) b c rank 1 (by omega)
    (by by_cases ha : a ≤ rank <;> simp [min_def, ha] <;> omega)
  simp at hone
  rw [hone]
  have htwo := clipCoordinate_three (min a rank) (min b rank) c rank 2
    (by omega) (by
      by_cases ha : a ≤ rank <;> by_cases hb : b ≤ rank <;>
        simp [min_def, ha, hb] <;> omega)
  simpa using htwo

/-- Clipping all upper slack fixes every vertex word. -/
theorem clipPlanarWord_three
    (a b c rank x y z : Nat)
    (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c)
    (hsum : x + y + z = rank) :
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).clipPlanarWord
        [x, y, z] = [x, y, z] := by
  simp only [clipPlanarWord]
  rw [clipCoordinateWord_three a b c rank 0 x y z (by omega) hx hy hz hsum]
  have hzero := clipCoordinate_three a b c rank 0 (by omega) (by omega)
  simp at hzero
  rw [hzero]
  rw [clipCoordinateWord_three (min a rank) b c rank 1 x y z (by omega)
      (by omega) hy hz hsum]
  have hone := clipCoordinate_three (min a rank) b c rank 1 (by omega)
    (by omega)
  simp at hone
  rw [hone]
  rw [clipCoordinateWord_three (min a rank) (min b rank) c rank 2 x y z
      (by omega) (by omega) (by omega) hz hsum]

/-- Closed form of the normalized word map in three displayed coordinates. -/
theorem normalizePlanarWord_three
    (a b c rank x y z : Nat)
    (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c)
    (hsum : x + y + z = rank) :
    ({ capacities := [a, b, c], rank := rank } : BoundedCompositionLayer).normalizePlanarWord
        [x, y, z] =
      [x - (rank - (b + c)), y - (rank - (a + c)),
        z - (rank - (a + b))] := by
  rw [normalizePlanarWord,
    trimPlanar_three _ _ _ _ (by omega),
    trimPlanarWord_three _ _ _ _ _ _ _ hx hy hz hsum]
  apply clipPlanarWord_three
  all_goals omega

attribute [irreducible] clipCoordinate clipCoordinateWord clipPlanar
  clipPlanarWord normalizePlanar normalizePlanarWord

/-- Each displayed active capacity stays positive in a positive proper
three-coordinate layer. -/
theorem activeCapacity_positive
    (a b c rank : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hrank : 0 < rank) (hproper : rank < a + b + c) :
    0 < min c rank - (rank - (a + b)) := by
  simp [min_def]
  split_ifs <;> omega

/-- The active capacities of a three-coordinate layer satisfy the triangle
inequality. -/
theorem activeCapacity_triangle
    (a b c rank : Nat) :
    min c rank - (rank - (a + b)) ≤
      (min a rank - (rank - (b + c))) +
        (min b rank - (rank - (a + c))) := by
  simp [min_def]
  split_ifs <;> omega

/-! ## Reflected finite Bad* leaves -/

/-- The E22 residue also avoids Corridor.  Keeping the Corridor check beside
the landed SmallFactor* residue makes explicit which finite fact is reused. -/
theorem e22_upper_not_badStar_residue
    (b z : Nat) (hbLower : 1 ≤ b) (hbUpper : b ≤ 4)
    (hzLower : b - 2 ≤ z) (hzUpper : z ≤ min 2 b) :
    let upper : BoundedCompositionLayer :=
      { capacities := [1, 2, b], rank := 1 + z }
    let lambda := 2 + z - b
    let interface : Vertex :=
      if 0 < lambda then [0, lambda - 1, 2 + z - lambda]
      else [0, 0, 1 + z]
    ¬ upper.BadStar interface [1, 0, z] := by
  dsimp
  rintro (hcorridor | hsmall)
  · have hzTwo : z ≤ 2 := le_trans hzUpper (min_le_left 2 b)
    interval_cases b <;> interval_cases z <;> simp_all
    all_goals
      rcases hcorridor with
        ⟨_, _, _, _, view, _, hrow, hlower, hupper, _, _⟩
    all_goals cases view <;>
      simp_all [coordinate, rowLower, rowUpper, capacity, totalCapacity,
        OrderedPlanarView.rowCoordinate,
        OrderedPlanarView.columnCoordinate,
        OrderedPlanarView.residualCoordinate]
  · exact e22_upper_smallFactorStar_residue b z hbLower hbUpper hzLower
      hzUpper hsmall

/-- Finite structural data needed to transport the landed E22 residue through
upper-slack clipping. -/
theorem e22_upper_residue_transport_data
    (b z : Nat) (hbLower : 1 ≤ b) (hbUpper : b ≤ 4)
    (hzLower : b - 2 ≤ z) (hzUpper : z ≤ min 2 b) :
    let upper : BoundedCompositionLayer :=
      { capacities := [1, 2, b], rank := 1 + z }
    let lambda := 2 + z - b
    let interface : Vertex :=
      if 0 < lambda then [0, lambda - 1, 2 + z - lambda]
      else [0, 0, 1 + z]
    upper.PositiveCapacities ∧ upper.ProperRank ∧ upper.dimension = 3 ∧
      upper.IsVertex interface ∧ upper.IsVertex [1, 0, z] ∧
      upper.clipPlanarWord interface = interface ∧
      upper.clipPlanarWord [1, 0, z] = [1, 0, z] := by
  dsimp
  have hzTwo : z ≤ 2 := le_trans hzUpper (min_le_left 2 b)
  have hzB : z ≤ b := le_trans hzUpper (min_le_right 2 b)
  refine ⟨?_, ?_, by simp [dimension], ?_, ?_, ?_, ?_⟩
  · intro coordinate
    fin_cases coordinate <;> simp [capacity] <;> omega
  · simp [ProperRank, totalCapacity]
    omega
  · apply (isVertex_iff_of_three_capacities _ _ 1 2 b (by simp)).2
    split_ifs <;> simp <;> omega
  · apply (isVertex_iff_of_three_capacities _ _ 1 2 b (by simp)).2
    simp
    omega
  · split_ifs with hlambda
    · exact clipPlanarWord_three 1 2 b (1 + z) 0
        (2 + z - b - 1) (2 + z - (2 + z - b))
        (by omega) (by omega) (by omega) (by omega)
    · exact clipPlanarWord_three 1 2 b (1 + z) 0 0 (1 + z)
        (by omega) (by omega) (by omega) (by omega)
  · exact clipPlanarWord_three 1 2 b (1 + z) 1 0 z
      (by omega) (by omega) (by omega) (by omega)

/-! ## E22 -/

/-- Displaying an E22 template makes it the canonical `view012` template. -/
theorem isE22CornerTemplate_permute_to_view012
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target) :
    IsE22CornerTemplate layer view source target ↔
      IsE22CornerTemplate (layer.permute view) .view012
        (view.permuteWord source) (view.permuteWord target) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have hsourceLength := (layer.isVertex_length source hsource).trans hdimension
  have htargetLength := (layer.isVertex_length target htarget).trans hdimension
  rcases List.length_eq_three.mp hsourceLength with ⟨x, y, z, rfl⟩
  rcases List.length_eq_three.mp htargetLength with ⟨u, v, w, rfl⟩
  cases view <;>
    simp [IsE22CornerTemplate, IsE22Difference, permute, hcapacities,
      OrderedPlanarView.permuteWord, coordinate, t0, t1, totalCapacity,
      capacity, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate]

/-- Lower-slack removal for the E22 upper half.  Kept separate so the
subtraction normalization does not enlarge the main witness proof state. -/
theorem e22_upper_trim
    (a b c rank x v z : Nat)
    (hxa : x + 2 ≤ a) (hvb : v + 2 ≤ b)
    (hsourceSum : x + (v + 2) + z = rank)
    (hzeroLower : x = rank - (b + c))
    (honeLower : v = rank - (a + c)) :
    ({ capacities := [a - x - 1, b, c], rank := rank - x - 1 } :
        BoundedCompositionLayer).trimPlanar =
      { capacities :=
          [a - x - 1, b - v, c - (rank - (a + b))],
        rank := 1 + (z - (rank - (a + b))) } := by
  have hrankTotal : rank ≤ a + b + c := by omega
  have hminimumZero : rank - x - 1 - (b + c) = 0 := by omega
  have hminimumOne :
      rank - x - 1 - (a - x - 1 + c) = v := by omega
  have hminimumTwo :
      rank - x - 1 - (a - x - 1 + b) = rank - (a + b) := by omega
  rw [trimPlanar_three]
  · simp [hminimumZero, hminimumOne, hminimumTwo]
    congr 1 <;> omega
  · omega

/-- The translated E22 target in upper-half normal coordinates. -/
theorem e22_upper_target_normalizeWord
    (a b c rank x v z : Nat)
    (hxa : x + 2 ≤ a) (hvb : v + 2 ≤ b) (hz : z ≤ c)
    (hsourceSum : x + (v + 2) + z = rank)
    (hzeroLower : x = rank - (b + c))
    (honeLower : v = rank - (a + c)) :
    ({ capacities := [a - x - 1, b, c], rank := rank - x - 1 } :
        BoundedCompositionLayer).normalizePlanarWord [1, v, z] =
      [1, 0, z - (rank - (a + b))] := by
  have hminimumZero : rank - x - 1 - (b + c) = 0 := by omega
  have hminimumOne :
      rank - x - 1 - (a - x - 1 + c) = v := by omega
  have hminimumTwo :
      rank - x - 1 - (a - x - 1 + b) = rank - (a + b) := by omega
  rw [normalizePlanarWord_three]
  all_goals try omega
  simp [hminimumZero, hminimumOne, hminimumTwo]

theorem e22_upper_minimum_two
    (a b c rank x v z : Nat)
    (hxa : x + 2 ≤ a) (hvb : v + 2 ≤ b)
    (hsourceSum : x + (v + 2) + z = rank)
    (hzeroLower : x = rank - (b + c))
    (honeLower : v = rank - (a + c)) :
    rank - x - 1 - (a - x - 1 + b) = rank - (a + b) := by
  omega

theorem e22_upper_minimum_zero
    (a b c rank x v z : Nat)
    (hxa : x + 2 ≤ a) (hvb : v + 2 ≤ b)
    (hsourceSum : x + (v + 2) + z = rank)
    (hzeroLower : x = rank - (b + c)) :
    rank - x - 1 - (b + c) = 0 := by
  omega

theorem e22_upper_minimum_one
    (a b c rank x v z : Nat)
    (hxa : x + 2 ≤ a) (hvb : v + 2 ≤ b)
    (hsourceSum : x + (v + 2) + z = rank)
    (honeLower : v = rank - (a + c)) :
    rank - x - 1 - (a - x - 1 + c) = v := by
  omega

/-- The E22 source is the upper endpoint of its first-coordinate row. -/
theorem e22_source_eq_rowUpperEndpoint
    (layer : BoundedCompositionLayer) (a b c x v z : Nat)
    (hcapacities : layer.capacities = [a, b, c])
    (hsourceSum : x + (v + 2) + z = layer.rank)
    (honeUpper : v + 2 = min b layer.rank) :
    [x, v + 2, z] = layer.rowUpperEndpoint x := by
  simp [rowUpperEndpoint, columnUpper, capacity, hcapacities,
    OrderedPlanarView.columnCoordinate]
  by_cases hbRow : b ≤ layer.rank - x
  · rw [min_eq_left hbRow]
    by_cases hbRank : b ≤ layer.rank
    · rw [min_eq_left hbRank] at honeUpper
      omega
    · omega
  · rw [min_eq_right (Nat.le_of_not_ge hbRow)]
    omega

/-- Arithmetic form of the opposite endpoint in the E22 source row. -/
theorem e22_columnLower_arithmetic
    (a b c rank x v z : Nat)
    (hx : x ≤ a) (hvb : v + 2 ≤ b) (hz : z ≤ c)
    (hsourceSum : x + (v + 2) + z = rank)
    (hzeroLower : x = rank - (b + c))
    (honeLower : v = rank - (a + c)) :
    rank - (x + c) =
      v + (2 + (z - (rank - (a + b))) -
        min (c - (rank - (a + b)))
          (2 + (z - (rank - (a + b))))) := by
  have hellLeZ : rank - (a + b) ≤ z := by omega
  have hellLeC : rank - (a + b) ≤ c := by omega
  by_cases hcap :
      c - (rank - (a + b)) ≤ 2 + (z - (rank - (a + b)))
  · rw [min_eq_left hcap]
    omega
  · rw [min_eq_right (Nat.le_of_not_ge hcap)]
    omega

set_option maxHeartbeats 200000 in
/-- Normal form of the proper E22 upper half after the first cut. -/
theorem e22_upper_normalize
    (a b c rank x v z : Nat)
    (hx : x ≤ a) (hv : v ≤ b) (hz : z ≤ c)
    (hsourceSum : x + (v + 2) + z = rank)
    (hzeroLower : x = rank - (b + c))
    (hzeroUpper : x + 2 = min a rank)
    (honeLower : v = rank - (a + c))
    (honeUpper : v + 2 = min b rank) :
    let ell := rank - (a + b)
    let z₀ := z - ell
    let b₂ := min (c - ell) (2 + z₀)
    ({ capacities := [a - x - 1, b, c], rank := rank - x - 1 } :
        BoundedCompositionLayer).normalizePlanar =
      ({ capacities := [1, 2, b₂], rank := 1 + z₀ } :
        BoundedCompositionLayer).clipPlanar := by
  simp only
  have hrankTotal : rank ≤ a + b + c := by omega
  have hellLeRank : rank - (a + b) ≤ rank := Nat.sub_le _ _
  have hellLeC : rank - (a + b) ≤ c := by omega
  have hellLeZ : rank - (a + b) ≤ z := by omega
  have hfirstCapacity : 1 ≤ a - x - 1 := by omega
  have hsecondCapacity : 2 ≤ b - v := by omega
  have hthirdWordBound :
      z - (rank - (a + b)) ≤ c - (rank - (a + b)) := by omega
  rw [normalizePlanar]
  have htrim := e22_upper_trim a b c rank x v z (by omega) (by omega)
    hsourceSum hzeroLower honeLower
  rw [htrim]
  rw [clipPlanar_three]
  · change BoundedCompositionLayer.mk _ _ = BoundedCompositionLayer.mk _ _
    have hcapZero :
        min (a - x - 1) (1 + (z - (rank - (a + b)))) =
          min 1 (1 + (z - (rank - (a + b)))) := by
      by_cases haRank : a ≤ rank
      · rw [min_eq_left haRank] at hzeroUpper
        simp [min_def]
        split_ifs <;> omega
      · rw [min_eq_right (Nat.le_of_not_ge haRank)] at hzeroUpper
        simp [min_def]
        split_ifs <;> omega
    have hcapOne :
        min (b - v) (1 + (z - (rank - (a + b)))) =
          min 2 (1 + (z - (rank - (a + b)))) := by
      by_cases hbRank : b ≤ rank
      · rw [min_eq_left hbRank] at honeUpper
        simp [min_def]
        split_ifs <;> omega
      · rw [min_eq_right (Nat.le_of_not_ge hbRank)] at honeUpper
        simp [min_def]
        split_ifs <;> omega
    have hcapTwo :
        min (c - (rank - (a + b)))
            (1 + (z - (rank - (a + b)))) =
          min (min (c - (rank - (a + b)))
            (2 + (z - (rank - (a + b)))))
            (1 + (z - (rank - (a + b)))) := by
      simp [min_assoc, min_left_comm]
    have hcanonical := clipPlanar_three 1 2
      (min (c - (rank - (a + b)))
        (2 + (z - (rank - (a + b)))))
      (1 + (z - (rank - (a + b)))) (by omega)
    rw [hcapZero, hcapOne, hcapTwo]
    exact hcanonical.symm
  · omega

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
