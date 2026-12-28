/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Shared.KonigDuality
import BrualdiLean.RealizationGraph.TraversalT2.CycleTheorem
import BrualdiLean.RealizationGraph.TraversalT2.UnblockedPartners
import BrualdiLean.RealizationGraph.TraversalT2.HigherDimAssembly
import Mathlib.Tactic

/-!
# Traversal T2: four-dimensional boundary avoidance

This file proves Proposition 6.4 of the paper.  A boundary cut in a bin of
capacity one makes both halves planar; there an all-order counting argument
handles large interfaces, while an explicitly bounded decision handles the
exact active forms below the threshold (26 forms, 955 configurations).  A
boundary cut in a bin of capacity at least two makes exactly one half planar
and is settled structurally, from a Hamilton cycle of the planar half
(`fourDimensionalBoundaryAvoidance_onePlanar`); no finite decision enters
that case.  The planar endpoint characterization is therefore a hypothesis
of `fourDimensionalBoundaryAvoidance`.

The residual rejection predicates and the parent-level transport remain
polymorphic in `BoundaryDecisionMode`, because both cases share them; the
finite pipeline carries the hypothesis `mode = .bothPlanar`.
-/

set_option autoImplicit false
set_option linter.style.nativeDecide false

namespace BrualdiInterchange.TraversalT2
namespace BoundedCompositionLayer

/-! ## The bounded active-form decision -/

/-- A sorted actively trimmed residual box, together with the lower of the
two consecutive ranks. -/
structure BoundaryActiveForm where
  rank : Nat
  capacities : List Nat
deriving DecidableEq, Repr

def BoundaryActiveForm.lowerLayer
    (form : BoundaryActiveForm) : BoundedCompositionLayer :=
  { capacities := form.capacities, rank := form.rank + 1 }

def BoundaryActiveForm.upperLayer
    (form : BoundaryActiveForm) : BoundedCompositionLayer :=
  { capacities := form.capacities, rank := form.rank }

/-- The 26 exact active forms with smaller level of order at most eight.
The last three entries represent the stable tails `1h(r+1)`, `h=1,2,3`,
translated to `r=5`. -/
def boundaryActiveFormsEight : List BoundaryActiveForm := [
  ⟨0, [1, 1, 1]⟩,
  ⟨1, [1, 1, 1]⟩, ⟨1, [1, 1, 2]⟩,
  ⟨1, [1, 2, 2]⟩, ⟨1, [2, 2, 2]⟩,
  ⟨2, [1, 1, 3]⟩, ⟨2, [1, 2, 2]⟩,
  ⟨2, [1, 2, 3]⟩, ⟨2, [1, 3, 3]⟩,
  ⟨2, [2, 2, 2]⟩, ⟨2, [2, 2, 3]⟩,
  ⟨2, [2, 3, 3]⟩, ⟨2, [3, 3, 3]⟩,
  ⟨3, [1, 1, 4]⟩, ⟨3, [1, 2, 4]⟩,
  ⟨3, [1, 3, 3]⟩, ⟨3, [1, 3, 4]⟩,
  ⟨3, [1, 4, 4]⟩, ⟨3, [2, 2, 3]⟩,
  ⟨3, [2, 2, 4]⟩,
  ⟨4, [1, 1, 5]⟩, ⟨4, [1, 2, 5]⟩,
  ⟨4, [1, 3, 5]⟩,
  ⟨5, [1, 1, 6]⟩, ⟨5, [1, 2, 6]⟩,
  ⟨5, [1, 3, 6]⟩
]

/-- Boolean cover incidence from rank `r+1` to rank `r` in a
three-coordinate box. -/
def boundaryIncidenceB (lower upper : Vertex) : Bool :=
  (List.range 3).any fun changed =>
    decide (lower.getD changed 0 = upper.getD changed 0 + 1) &&
      (List.range 3).all fun current =>
        decide (current = changed) ||
          decide (lower.getD current 0 = upper.getD current 0)

def BoundaryActiveForm.incidenceEdges
    (form : BoundaryActiveForm) : List (Vertex × Vertex) :=
  form.lowerLayer.vertices.flatMap fun lower =>
    form.upperLayer.vertices.filterMap fun upper =>
      if boundaryIncidenceB lower upper then some (lower, upper) else none

/-- The exact executable planar rejection predicate used by the finite
decision.  On valid vertices, `corridorCandidateB` is the literal
length-two internal-row test, and `smallFactorStarB` is the proved Boolean
reflection of `SmallFactorStar`. -/
def boundaryPlanarRejectedB
    (layer : BoundedCompositionLayer) (terminal interface : Vertex) : Bool :=
  if layer.vertices.length = 1 then false
  else layer.ecsCandidateB terminal interface

inductive BoundaryDecisionMode where
  | bothPlanar
  | lowerPlanar
  | upperPlanar
deriving DecidableEq, Repr

/-- One literal both-planar configuration: an active form with a terminal
on each of its two consecutive levels. -/
structure BoundaryRejectionConfiguration where
  form : BoundaryActiveForm
  lowerTerminal : Vertex
  upperTerminal : Vertex
deriving DecidableEq, Repr

def boundaryBothPlanarConfigurations :
    List BoundaryRejectionConfiguration :=
  boundaryActiveFormsEight.flatMap fun form =>
    form.lowerLayer.vertices.flatMap fun lowerTerminal =>
      form.upperLayer.vertices.map fun upperTerminal =>
        ⟨form, lowerTerminal, upperTerminal⟩

def BoundaryRejectionConfiguration.lowerRejectedB
    (configuration : BoundaryRejectionConfiguration) (interface : Vertex) : Bool :=
  boundaryPlanarRejectedB configuration.form.lowerLayer
    configuration.lowerTerminal interface

def BoundaryRejectionConfiguration.upperRejectedB
    (configuration : BoundaryRejectionConfiguration) (interface : Vertex) : Bool :=
  boundaryPlanarRejectedB configuration.form.upperLayer
    configuration.upperTerminal interface

def BoundaryRejectionConfiguration.survivingEdges
    (configuration : BoundaryRejectionConfiguration) : List (Vertex × Vertex) :=
  configuration.form.incidenceEdges.filter fun edge =>
    !configuration.lowerRejectedB edge.1 &&
      !configuration.upperRejectedB edge.2

def BoundaryRejectionConfiguration.hasSurvivingEdge
    (configuration : BoundaryRejectionConfiguration) : Bool :=
  !configuration.survivingEdges.isEmpty

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The active-form and literal-configuration counts: 26 active forms and
955 both-planar configurations. -/
theorem boundary_active_form_and_configuration_counts :
    boundaryActiveFormsEight.length = 26 ∧
      boundaryBothPlanarConfigurations.length = 955 := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Every one of the 955 bounded both-planar literal configurations has a
surviving incidence edge. -/
theorem boundary_finite_decision :
    ∀ configuration ∈ boundaryBothPlanarConfigurations,
      configuration.hasSurvivingEdge = true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The minimum survivor count over the both-planar configurations is at
least 1. -/
theorem boundary_finite_decision_mode_minima :
    ∀ configuration ∈ boundaryBothPlanarConfigurations,
      1 ≤ configuration.survivingEdges.length := by
  native_decide

/-! ## Equation (6.9): the active rank count -/

/-- The inclusion-exclusion count for a three-chain product at rank `r`.
The three positive terms are the pair corrections.  Under the middle-rank
normalization the omitted triple correction is zero. -/
def boundaryInclusionExclusionCount (a b c r : Nat) : Rat :=
  (Nat.choose (r + 2) 2 : Rat) -
    (Nat.choose (r + 1 - a) 2 : Rat) -
    (Nat.choose (r + 1 - b) 2 : Rat) -
    (Nat.choose (r + 1 - c) 2 : Rat) +
    (Nat.choose (r - a - b) 2 : Rat) +
    (Nat.choose (r - a - c) 2 : Rat) +
    (Nat.choose (r - b - c) 2 : Rat)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Equation (6.9) on every exact active form used by the decision.  This is
a finite check over the closed 26-form carrier; the stable all-order tails
are proved separately below by the strip translation. -/
theorem boundary_active_forms_inclusion_exclusion_count :
    ∀ form ∈ boundaryActiveFormsEight,
      (form.upperLayer.vertices.length : Rat) =
        boundaryInclusionExclusionCount
          (form.capacities.getD 0 0) (form.capacities.getD 1 0)
          (form.capacities.getD 2 0) form.rank := by
  native_decide

/-- The triple correction in inclusion-exclusion vanishes throughout the
normalized lower half `2r+1 ≤ A+B+C`. -/
theorem boundary_triple_correction_vanishes
    (A B C r : Nat) (hmiddle : 2 * r + 1 ≤ A + B + C) :
    Nat.choose (r - A - B - C - 1) 2 = 0 := by
  have hzero : r - A - B - C - 1 = 0 := by omega
  simp [hzero]

/-! ## Lemma 6.2: at most three blocked partners -/

/-- Exact Boolean superset used for the bounded exceptional-graph
inspection.  Its corridor branch omits only the redundant complete-row
clause. -/
def boundaryBadStarCandidateB
    (layer : BoundedCompositionLayer) (terminal partner : Vertex) : Bool :=
  layer.corridorCandidateB terminal partner ||
    layer.smallFactorStarB terminal partner

def SmallActivePresentation.hasThreePartnerBound
    (presentation : SmallActivePresentation) : Bool :=
  let layer := presentation.layer
  if decide (presentation ∈ eligibleSmallActivePresentations) then
    layer.vertices.all fun terminal =>
      decide ((layer.vertices.filter fun partner =>
        boundaryBadStarCandidateB layer terminal partner).length ≤ 3)
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Finite inspection of the 64 bounded active presentations containing all
four exceptional graphs.  The maximum total number of
Corridor/SmallFactor* partners is three. -/
theorem boundary_small_active_partner_bound :
    ∀ presentation ∈ eligibleSmallActivePresentations,
      presentation.hasThreePartnerBound = true := by
  native_decide

noncomputable def badStarPartners (layer : BoundedCompositionLayer)
    (terminal : Vertex) : Finset Vertex := by
  classical
  exact layer.vertices.toFinset.filter fun partner =>
    layer.BadStar terminal partner

theorem badStarPartners_mem
    (layer : BoundedCompositionLayer) (terminal partner : Vertex) :
    partner ∈ layer.badStarPartners terminal ↔
      layer.IsVertex partner ∧ layer.BadStar terminal partner := by
  classical
  simp [badStarPartners, IsVertex]

private theorem boundary_length_le_of_injective_into
    {α β : Type} (source : List α) (target : List β) (map : α → β)
    (hsource : source.Nodup)
    (hinjective : ∀ first ∈ source, ∀ second ∈ source,
      map first = map second → first = second)
    (hinto : ∀ item ∈ source, map item ∈ target) :
    source.length ≤ target.length := by
  classical
  have hmapNodup : (source.map map).Nodup := by
    rw [List.nodup_map_iff_inj_on hsource]
    exact hinjective
  have hsubset : (source.map map).toFinset ⊆ target.toFinset := by
    intro item hitem
    simp only [List.mem_toFinset, List.mem_map] at hitem ⊢
    rcases hitem with ⟨sourceItem, hsourceItem, rfl⟩
    exact hinto sourceItem hsourceItem
  have hcard := Finset.card_le_card hsubset
  rw [List.toFinset_card_of_nodup hmapNodup, List.length_map] at hcard
  exact hcard.trans (List.toFinset_card_le target)

theorem normalizePlanarWord_injective_on_vertices
    (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = 3) :
    ∀ first, layer.IsVertex first →
      ∀ second, layer.IsVertex second →
        layer.normalizePlanarWord first = layer.normalizePlanarWord second →
          first = second := by
  intro first hfirst second hsecond hequal
  have hfirstLength := layer.isVertex_length first hfirst
  have hsecondLength := layer.isVertex_length second hsecond
  apply List.ext_get
  · exact hfirstLength.trans hsecondLength.symm
  · intro index hindexFirst hindexSecond
    have hindex : index < 3 := by
      omega
    have hcoordinate := congrArg
      (fun word => layer.normalizePlanar.coordinate word index) hequal
    rw [coordinate_normalizePlanarWord layer first index hdimension hindex hfirst,
      coordinate_normalizePlanarWord layer second index hdimension hindex hsecond]
      at hcoordinate
    have hminimumFirst :=
      coordinateMinimum_le_coordinate_of_isVertex layer index first
        hdimension hindex hfirst
    have hminimumSecond :=
      coordinateMinimum_le_coordinate_of_isVertex layer index second
        hdimension hindex hsecond
    have hcoordinateEqual :
        layer.coordinate first index = layer.coordinate second index := by
      omega
    rw [List.get_eq_getElem, List.get_eq_getElem]
    calc
      first[index] = first.getD index 0 :=
        (List.getD_eq_getElem first 0 hindexFirst).symm
      _ = second.getD index 0 := by simpa [coordinate] using hcoordinateEqual
      _ = second[index] := List.getD_eq_getElem second 0 hindexSecond

/-- Lemma 6.2.  Every terminal of a positive proper planar layer has at most
three distinct blocked partners.  The corridor-only branch injects partners
into the three row coordinates.  If any SmallFactor* partner occurs, common
active normalization places every partner in the bounded exceptional-graph
inspection above. -/
theorem badStarPartners_card_le_three
    (layer : BoundedCompositionLayer) (terminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hterminal : layer.IsVertex terminal) :
    (layer.badStarPartners terminal).card ≤ 3 := by
  classical
  by_cases hsmallExists :
      ∃ partner ∈ layer.badStarPartners terminal,
        layer.SmallFactorStar terminal partner
  · obtain ⟨smallPartner, hsmallPartnerMem, hsmall⟩ := hsmallExists
    have hsmallPartnerVertex : layer.IsVertex smallPartner :=
      (badStarPartners_mem layer terminal smallPartner).1
        hsmallPartnerMem |>.1
    obtain ⟨presentation, hpresentation⟩ :=
      (exists_unique_smallActivePresentation_of_smallFactorStar
        layer terminal smallPartner hpositive hproper hdimension
        hterminal hsmallPartnerVertex hsmall).exists
    let normalized := layer.normalizePlanar
    let normalizedTerminal := layer.normalizePlanarWord terminal
    let target := normalized.vertices.filter fun partner =>
      boundaryBadStarCandidateB normalized normalizedTerminal partner
    have hpositiveNormalized : normalized.PositiveCapacities :=
      normalizePlanar_positiveCapacities layer hpositive hproper hdimension
    have hproperNormalized : normalized.ProperRank :=
      normalizePlanar_properRank layer hpositive hproper hdimension
    have hactiveNormalized : normalized.IsActivelyTrimmed :=
      normalizePlanar_isActivelyTrimmed layer hpositive hproper hdimension
    have horderNormalized : normalized.vertices.length ≤ 10 := by
      have hsmallNormalized :
          normalized.SmallFactorStar normalizedTerminal
            (layer.normalizePlanarWord smallPartner) :=
        (smallFactorStar_normalizePlanarWord_iff layer terminal smallPartner
          hpositive hproper hdimension hterminal hsmallPartnerVertex).2 hsmall
      exact vertices_length_le_ten_of_smallFactorStar normalized _ _
        hsmallNormalized
    have heligible :
        presentation ∈ eligibleSmallActivePresentations := by
      apply presentation.mem_eligibleSmallActivePresentations
      · simpa [normalized, ← hpresentation] using hpositiveNormalized
      · simpa [normalized, ← hpresentation] using hproperNormalized
      · simpa [normalized, ← hpresentation] using hactiveNormalized
      · simpa [normalized, ← hpresentation] using horderNormalized
    have hcertificate :=
      boundary_small_active_partner_bound presentation heligible
    have htargetLength : target.length ≤ 3 := by
      have hterminalNormalized :
          normalizedTerminal ∈ normalized.vertices := by
        exact isVertex_normalizePlanarWord layer terminal hdimension hterminal
      simp only [SmallActivePresentation.hasThreePartnerBound] at hcertificate
      have heligibleDecide :
          decide (presentation ∈ eligibleSmallActivePresentations) = true :=
        by simp [heligible]
      rw [if_pos heligibleDecide] at hcertificate
      simp only [List.all_eq_true] at hcertificate
      have hterminalResult := hcertificate normalizedTerminal
      have hterminalPresentation :
          normalizedTerminal ∈ presentation.layer.vertices := by
        simpa [normalized, ← hpresentation] using hterminalNormalized
      have := hterminalResult hterminalPresentation
      simpa [target, normalized, normalizedTerminal, ← hpresentation] using
        of_decide_eq_true this
    have hsourceNodup :
        (layer.badStarPartners terminal).toList.Nodup :=
      Finset.nodup_toList _
    have hmapInjective :
        ∀ first ∈ (layer.badStarPartners terminal).toList,
          ∀ second ∈ (layer.badStarPartners terminal).toList,
            layer.normalizePlanarWord first =
                layer.normalizePlanarWord second →
              first = second := by
      intro first hfirst second hsecond hequal
      exact normalizePlanarWord_injective_on_vertices layer hdimension
        first ((badStarPartners_mem layer terminal first).1
          (by simpa using hfirst)).1
        second ((badStarPartners_mem layer terminal second).1
          (by simpa using hsecond)).1 hequal
    have hmapInto :
        ∀ partner ∈ (layer.badStarPartners terminal).toList,
          layer.normalizePlanarWord partner ∈ target := by
      intro partner hpartner
      have hpartnerMem : partner ∈ layer.badStarPartners terminal := by
        simpa using hpartner
      have hpartnerData :=
        (badStarPartners_mem layer terminal partner).1 hpartnerMem
      have hpartnerNormalized :
          normalized.IsVertex (layer.normalizePlanarWord partner) :=
        isVertex_normalizePlanarWord layer partner hdimension hpartnerData.1
      have hbadNormalized :
          normalized.BadStar normalizedTerminal
            (layer.normalizePlanarWord partner) :=
        (badStar_normalizePlanarWord_iff layer terminal partner hpositive
          hproper hdimension hterminal hpartnerData.1).2 hpartnerData.2
      change layer.normalizePlanarWord partner ∈
        normalized.vertices.filter fun candidate =>
          boundaryBadStarCandidateB normalized normalizedTerminal candidate
      rw [List.mem_filter]
      refine ⟨hpartnerNormalized, ?_⟩
      rcases hbadNormalized with hcorridor | hsmallNormalized
      · simp [boundaryBadStarCandidateB,
          corridorCandidateB_eq_true_of_corridor normalized _ _ hcorridor]
      · simp [boundaryBadStarCandidateB, smallFactorStarB_eq_true_iff,
          hsmallNormalized]
    have hlength := boundary_length_le_of_injective_into
      (layer.badStarPartners terminal).toList target
      layer.normalizePlanarWord hsourceNodup hmapInjective hmapInto
    simpa using hlength.trans htargetLength
  · push_neg at hsmallExists
    let corridorProof :
        ∀ partner : {v // v ∈ layer.badStarPartners terminal},
          layer.Corridor terminal partner.1 := fun partner => by
      have hbad :=
        (badStarPartners_mem layer terminal partner.1).1 partner.2 |>.2
      rcases hbad with hcorridor | hsmall
      · exact hcorridor
      · exact False.elim (hsmallExists partner.1 partner.2 hsmall)
    let chosenView :
        {v // v ∈ layer.badStarPartners terminal} → OrderedPlanarView :=
      fun partner => Classical.choose (corridorProof partner).2.2.2.2
    let rowCoordinate :
        {v // v ∈ layer.badStarPartners terminal} → Fin 3 :=
      fun partner => ⟨(chosenView partner).rowCoordinate, by
        cases chosenView partner <;> decide⟩
    have hrowInjective : Function.Injective rowCoordinate := by
      intro first second hequal
      apply Subtype.ext
      have hfirstCorridor := corridorProof first
      have hsecondCorridor := corridorProof second
      have hfirstSpec :=
        Classical.choose_spec (corridorProof first).2.2.2.2
      have hsecondSpec :=
        Classical.choose_spec (corridorProof second).2.2.2.2
      rcases hfirstSpec with
        ⟨_, hfirstShared, _, _, _, hfirstComplete⟩
      rcases hsecondSpec with
        ⟨_, hsecondShared, _, _, _, _⟩
      have hcoordinate :
          (chosenView first).rowCoordinate =
            (chosenView second).rowCoordinate :=
        congrArg Fin.val hequal
      have hsecondSameRow :
          layer.coordinate second.1 (chosenView first).rowCoordinate =
            layer.coordinate terminal (chosenView first).rowCoordinate := by
        rw [hcoordinate]
        exact hsecondShared.symm
      have hsecondInFirstRow :
          second.1 ∈ layer.rowVertices (chosenView first)
            (layer.coordinate terminal (chosenView first).rowCoordinate) := by
        rw [rowVertices, List.mem_filter]
        exact ⟨hsecondCorridor.2.2.1, by simp [hsecondSameRow]⟩
      have hchoice :=
        (hfirstComplete second.1).1 hsecondInFirstRow
      rcases hchoice with hterminalEqual | hfirstEqual
      · exact False.elim (hsecondCorridor.2.2.2.1 hterminalEqual.symm)
      · exact hfirstEqual.symm
    have hcard :=
      Fintype.card_le_of_injective rowCoordinate hrowInjective
    simpa using hcard

/-! ## Lemma 6.3: symmetric chains and saturated rank matching -/

/-- The chain label of a point in `[0,D] × [0,m]` for the explicit
rectangle decomposition (6.6). -/
def rectangleChainLabel (D m x y : Nat) : Nat :=
  if D ≤ m then
    if x + y ≤ D then y else D - x
  else
    if x + y ≤ m then x else m - y

/-- The point at offset `k` on rectangle chain `t`.  When `m < D`, the two
rectangle factors are interchanged exactly as in the paper. -/
def rectangleChainPoint (D m t k : Nat) : Nat × Nat :=
  if D ≤ m then
    if k ≤ D - t then
      (k, t)
    else
      (D - t, t + (k - (D - t)))
  else
    if k ≤ m - t then
      (t, k)
    else
      (t + (k - (m - t)), m - t)

theorem rectangleChainLabel_bounds
    (D m x y : Nat) (hx : x ≤ D) (hy : y ≤ m) :
    let t := rectangleChainLabel D m x y
    t ≤ D ∧ t ≤ m ∧ t ≤ x + y := by
  simp only [rectangleChainLabel]
  split_ifs <;> omega

theorem rectangleChain_decode
    (D m x y : Nat) (hx : x ≤ D) (hy : y ≤ m) :
    let t := rectangleChainLabel D m x y
    rectangleChainPoint D m t (x + y - t) = (x, y) := by
  by_cases hDm : D ≤ m
  · by_cases hsum : x + y ≤ D
    · have hyD : y ≤ D := by omega
      have hDy := Nat.sub_add_cancel hyD
      have hposition : x + y - y = x := by omega
      have hfirst : x ≤ D - y := by omega
      simp [rectangleChainLabel, rectangleChainPoint, hDm, hsum,
        hposition, hfirst]
    · have hDx := Nat.sub_add_cancel hx
      have hDDx : D - (D - x) = x := Nat.sub_sub_self hx
      have htY : D - x < y := by omega
      let t := D - x
      let k := x + y - t
      have hk : k = x + (y - t) := by
        dsimp [k, t]
        omega
      have hnotFirst : ¬ k ≤ D - t := by
        dsimp [t]
        omega
      simp only [rectangleChainLabel, if_pos hDm, if_neg hsum]
      change rectangleChainPoint D m t k = (x, y)
      simp only [rectangleChainPoint, if_pos hDm, if_neg hnotFirst]
      apply Prod.ext
      · simpa [t] using hDDx
      · simp only [Prod.snd]
        dsimp [t] at hk ⊢
        omega
  · have hmD : m < D := by omega
    by_cases hsum : x + y ≤ m
    · have hxM : x ≤ m := by omega
      have hmx := Nat.sub_add_cancel hxM
      have hposition : x + y - x = y := by omega
      have hfirst : y ≤ m - x := by omega
      simp [rectangleChainLabel, rectangleChainPoint, hDm, hsum,
        hposition, hfirst]
    · have hmy := Nat.sub_add_cancel hy
      have hmmy : m - (m - y) = y := Nat.sub_sub_self hy
      have htX : m - y < x := by omega
      let t := m - y
      let k := x + y - t
      have hk : k = y + (x - t) := by
        dsimp [k, t]
        omega
      have hnotFirst : ¬ k ≤ m - t := by
        dsimp [t]
        omega
      simp only [rectangleChainLabel, if_neg hDm, if_neg hsum]
      change rectangleChainPoint D m t k = (x, y)
      simp only [rectangleChainPoint, if_neg hDm, if_neg hnotFirst]
      apply Prod.ext
      · simp only [Prod.fst]
        dsimp [t] at hk ⊢
        omega
      · simpa [t] using hmmy

theorem rectangleChain_position_bound
    (D m x y : Nat) (hx : x ≤ D) (hy : y ≤ m) :
    let t := rectangleChainLabel D m x y
    x + y - t ≤ D + m - 2 * t := by
  have hDx := Nat.sub_add_cancel hx
  have hmy := Nat.sub_add_cancel hy
  have hxySubY : x + y - y = x := by omega
  have hxySubX : x + y - x = y := by omega
  simp only [rectangleChainLabel]
  split_ifs <;> omega

theorem rectangleChainPoint_bounds_and_rank
    (D m t k : Nat) (htD : t ≤ D) (htm : t ≤ m)
    (hk : k ≤ D + m - 2 * t) :
    (rectangleChainPoint D m t k).1 ≤ D ∧
      (rectangleChainPoint D m t k).2 ≤ m ∧
    (rectangleChainPoint D m t k).1 +
        (rectangleChainPoint D m t k).2 = t + k := by
  have hDt := Nat.sub_add_cancel htD
  have hmt := Nat.sub_add_cancel htm
  have htwice : 2 * t ≤ D + m := by omega
  simp only [rectangleChainPoint]
  split_ifs <;> omega

/-- Consecutive points of an explicit rectangle chain differ by increasing
exactly one factor by one. -/
theorem rectangleChainPoint_successor
    (D m t k : Nat) (htD : t ≤ D) (htm : t ≤ m)
    (hk : k + 1 ≤ D + m - 2 * t) :
    let current := rectangleChainPoint D m t k
    let next := rectangleChainPoint D m t (k + 1)
    (next.1 = current.1 + 1 ∧ next.2 = current.2) ∨
      (next.1 = current.1 ∧ next.2 = current.2 + 1) := by
  have hDt := Nat.sub_add_cancel htD
  have hmt := Nat.sub_add_cancel htm
  have htwice : 2 * t ≤ D + m := by omega
  simp only [rectangleChainPoint]
  split_ifs <;> omega

theorem rectangleChainPoint_label
    (D m t k : Nat) (htD : t ≤ D) (htm : t ≤ m)
    (hk : k ≤ D + m - 2 * t) :
    rectangleChainLabel D m
      (rectangleChainPoint D m t k).1
      (rectangleChainPoint D m t k).2 = t := by
  have hDt := Nat.sub_add_cancel htD
  have hmt := Nat.sub_add_cancel htm
  have htwice : 2 * t ≤ D + m := by omega
  simp only [rectangleChainPoint, rectangleChainLabel]
  split_ifs <;> omega

structure BoundaryBoxPoint where
  first : Nat
  second : Nat
  third : Nat
deriving DecidableEq, Repr

def BoundaryBoxPoint.rank (point : BoundaryBoxPoint) : Nat :=
  point.first + point.second + point.third

def firstRectangleLabel (a b : Nat) (point : BoundaryBoxPoint) : Nat :=
  rectangleChainLabel a b point.first point.second

def firstRectanglePosition (a b : Nat) (point : BoundaryBoxPoint) : Nat :=
  point.first + point.second - firstRectangleLabel a b point

def firstRectangleLength (a b : Nat) (point : BoundaryBoxPoint) : Nat :=
  a + b - 2 * firstRectangleLabel a b point

def secondRectangleLabel (a b c : Nat) (point : BoundaryBoxPoint) : Nat :=
  rectangleChainLabel (firstRectangleLength a b point) c
    (firstRectanglePosition a b point) point.third

def BoundaryBoxPoint.chainStart (a b c : Nat)
    (point : BoundaryBoxPoint) : Nat :=
  firstRectangleLabel a b point + secondRectangleLabel a b c point

def BoundaryBoxPoint.chainPosition (a b c : Nat)
    (point : BoundaryBoxPoint) : Nat :=
  point.rank - point.chainStart a b c

def BoundaryBoxPoint.chainLength (a b c : Nat)
    (point : BoundaryBoxPoint) : Nat :=
  firstRectangleLength a b point + c -
    2 * secondRectangleLabel a b c point

/-- Reconstruct a point from the two successive rectangle-chain labels. -/
def boundaryBoxChainPoint (a b c t₁ t₂ k : Nat) : BoundaryBoxPoint :=
  let outer := rectangleChainPoint (a + b - 2 * t₁) c t₂ k
  let inner := rectangleChainPoint a b t₁ outer.1
  ⟨inner.1, inner.2, outer.2⟩

theorem boundaryBoxPoint_chain_data
    (a b c : Nat) (point : BoundaryBoxPoint)
    (hfirst : point.first ≤ a) (hsecond : point.second ≤ b)
    (hthird : point.third ≤ c) :
    let t₁ := firstRectangleLabel a b point
    let t₂ := secondRectangleLabel a b c point
    t₁ ≤ a ∧ t₁ ≤ b ∧
      t₂ ≤ a + b - 2 * t₁ ∧ t₂ ≤ c ∧
      point.chainPosition a b c ≤ point.chainLength a b c ∧
      boundaryBoxChainPoint a b c t₁ t₂
        (point.chainPosition a b c) = point := by
  have hfirstBounds :=
    rectangleChainLabel_bounds a b point.first point.second hfirst hsecond
  have hfirstPosition :=
    rectangleChain_position_bound a b point.first point.second hfirst hsecond
  have hfirstDecode :=
    rectangleChain_decode a b point.first point.second hfirst hsecond
  let t₁ := firstRectangleLabel a b point
  let p₁ := firstRectanglePosition a b point
  let D₁ := firstRectangleLength a b point
  have ht₁a : t₁ ≤ a := by simpa [t₁, firstRectangleLabel] using hfirstBounds.1
  have ht₁b : t₁ ≤ b := by
    simpa [t₁, firstRectangleLabel] using hfirstBounds.2.1
  have ht₁sum : t₁ ≤ point.first + point.second := by
    simpa [t₁, firstRectangleLabel] using hfirstBounds.2.2
  have hp₁ : p₁ ≤ D₁ := by
    simpa [p₁, D₁, firstRectanglePosition, firstRectangleLength,
      firstRectangleLabel] using hfirstPosition
  have hfirstDecode' :
      rectangleChainPoint a b t₁ p₁ = (point.first, point.second) := by
    simpa [t₁, p₁, firstRectangleLabel, firstRectanglePosition] using
      hfirstDecode
  have hsecondBounds :=
    rectangleChainLabel_bounds D₁ c p₁ point.third hp₁ hthird
  have hsecondPosition :=
    rectangleChain_position_bound D₁ c p₁ point.third hp₁ hthird
  have hsecondDecode :=
    rectangleChain_decode D₁ c p₁ point.third hp₁ hthird
  let t₂ := secondRectangleLabel a b c point
  have ht₂D : t₂ ≤ D₁ := by
    simpa [t₂, secondRectangleLabel, D₁, p₁] using hsecondBounds.1
  have ht₂c : t₂ ≤ c := by
    simpa [t₂, secondRectangleLabel, D₁, p₁] using hsecondBounds.2.1
  have ht₂sum : t₂ ≤ p₁ + point.third := by
    simpa [t₂, secondRectangleLabel, D₁, p₁] using hsecondBounds.2.2
  have hpositionIdentity :
      point.chainPosition a b c = p₁ + point.third - t₂ := by
    simp only [BoundaryBoxPoint.chainPosition, BoundaryBoxPoint.rank,
      BoundaryBoxPoint.chainStart]
    dsimp [p₁, t₁, t₂, firstRectanglePosition]
    omega
  have hpositionBound :
      point.chainPosition a b c ≤ point.chainLength a b c := by
    rw [hpositionIdentity]
    change p₁ + point.third - t₂ ≤ D₁ + c - 2 * t₂
    simpa [t₂, secondRectangleLabel, D₁, p₁] using hsecondPosition
  have hsecondDecode' :
      rectangleChainPoint D₁ c t₂
          (point.chainPosition a b c) = (p₁, point.third) := by
    rw [hpositionIdentity]
    simpa [t₂, secondRectangleLabel, D₁, p₁] using hsecondDecode
  change t₁ ≤ a ∧ t₁ ≤ b ∧
    t₂ ≤ a + b - 2 * t₁ ∧ t₂ ≤ c ∧
    point.chainPosition a b c ≤ point.chainLength a b c ∧
    boundaryBoxChainPoint a b c t₁ t₂
      (point.chainPosition a b c) = point
  refine ⟨ht₁a, ht₁b, ?_, ht₂c, hpositionBound, ?_⟩
  · change t₂ ≤ D₁ at ht₂D
    simpa [D₁, t₁, firstRectangleLength] using ht₂D
  · simp only [boundaryBoxChainPoint]
    rw [show a + b - 2 * t₁ = D₁ by rfl, hsecondDecode']
    simpa [hfirstDecode']

theorem boundaryBoxChainPoint_bounds_rank_and_successor
    (a b c t₁ t₂ k : Nat)
    (ht₁a : t₁ ≤ a) (ht₁b : t₁ ≤ b)
    (ht₂D : t₂ ≤ a + b - 2 * t₁) (ht₂c : t₂ ≤ c)
    (hk : k + 1 ≤ (a + b - 2 * t₁) + c - 2 * t₂) :
    let current := boundaryBoxChainPoint a b c t₁ t₂ k
    let next := boundaryBoxChainPoint a b c t₁ t₂ (k + 1)
    current.first ≤ a ∧ current.second ≤ b ∧ current.third ≤ c ∧
      next.first ≤ a ∧ next.second ≤ b ∧ next.third ≤ c ∧
      current.rank = t₁ + t₂ + k ∧
      next.rank = current.rank + 1 ∧
      ((next.first = current.first + 1 ∧
          next.second = current.second ∧ next.third = current.third) ∨
        (next.first = current.first ∧
          next.second = current.second + 1 ∧ next.third = current.third) ∨
        (next.first = current.first ∧ next.second = current.second ∧
          next.third = current.third + 1)) := by
  let D₁ := a + b - 2 * t₁
  have houterCurrent := rectangleChainPoint_bounds_and_rank
    D₁ c t₂ k ht₂D ht₂c (by omega)
  have houterNext := rectangleChainPoint_bounds_and_rank
    D₁ c t₂ (k + 1) ht₂D ht₂c hk
  have houterStep := rectangleChainPoint_successor
    D₁ c t₂ k ht₂D ht₂c hk
  let outerCurrent := rectangleChainPoint D₁ c t₂ k
  let outerNext := rectangleChainPoint D₁ c t₂ (k + 1)
  have hinnerCurrent := rectangleChainPoint_bounds_and_rank
    a b t₁ outerCurrent.1 ht₁a ht₁b houterCurrent.1
  have hinnerNext := rectangleChainPoint_bounds_and_rank
    a b t₁ outerNext.1 ht₁a ht₁b houterNext.1
  dsimp [boundaryBoxChainPoint, D₁, outerCurrent, outerNext] at *
  rcases houterStep with hfirstFactor | hthirdFactor
  · have hinnerStep := rectangleChainPoint_successor
      a b t₁
        (rectangleChainPoint (a + b - 2 * t₁) c t₂ k).1
        ht₁a ht₁b (by omega)
    rcases hinnerStep with hfirstCoordinate | hsecondCoordinate
    · refine ⟨hinnerCurrent.1, hinnerCurrent.2.1, houterCurrent.2.1,
        hinnerNext.1, hinnerNext.2.1, houterNext.2.1, ?_, ?_, Or.inl ?_⟩
      · simp [BoundaryBoxPoint.rank, hinnerCurrent.2.2,
          houterCurrent.2.2]
        omega
      · simp [BoundaryBoxPoint.rank, hinnerCurrent.2.2,
          hinnerNext.2.2, houterCurrent.2.2, houterNext.2.2]
        omega
      · simpa [hfirstFactor.1] using
          (show
            (rectangleChainPoint a b t₁
                ((rectangleChainPoint
                  (a + b - 2 * t₁) c t₂ k).1 + 1)).1 =
                (rectangleChainPoint a b t₁
                  (rectangleChainPoint
                    (a + b - 2 * t₁) c t₂ k).1).1 + 1 ∧
              (rectangleChainPoint a b t₁
                ((rectangleChainPoint
                  (a + b - 2 * t₁) c t₂ k).1 + 1)).2 =
                (rectangleChainPoint a b t₁
                  (rectangleChainPoint
                    (a + b - 2 * t₁) c t₂ k).1).2 ∧
              (rectangleChainPoint
                (a + b - 2 * t₁) c t₂ (k + 1)).2 =
                (rectangleChainPoint
                  (a + b - 2 * t₁) c t₂ k).2 from
            ⟨hfirstCoordinate.1, hfirstCoordinate.2, hfirstFactor.2⟩)
    · refine ⟨hinnerCurrent.1, hinnerCurrent.2.1, houterCurrent.2.1,
        hinnerNext.1, hinnerNext.2.1, houterNext.2.1, ?_, ?_,
        Or.inr (Or.inl ?_)⟩
      · simp [BoundaryBoxPoint.rank, hinnerCurrent.2.2,
          houterCurrent.2.2]
        omega
      · simp [BoundaryBoxPoint.rank, hinnerCurrent.2.2,
          hinnerNext.2.2, houterCurrent.2.2, houterNext.2.2]
        omega
      · simpa [hfirstFactor.1] using
          (show
            (rectangleChainPoint a b t₁
                ((rectangleChainPoint
                  (a + b - 2 * t₁) c t₂ k).1 + 1)).1 =
                (rectangleChainPoint a b t₁
                  (rectangleChainPoint
                    (a + b - 2 * t₁) c t₂ k).1).1 ∧
              (rectangleChainPoint a b t₁
                ((rectangleChainPoint
                  (a + b - 2 * t₁) c t₂ k).1 + 1)).2 =
                (rectangleChainPoint a b t₁
                  (rectangleChainPoint
                    (a + b - 2 * t₁) c t₂ k).1).2 + 1 ∧
              (rectangleChainPoint
                (a + b - 2 * t₁) c t₂ (k + 1)).2 =
                (rectangleChainPoint
                  (a + b - 2 * t₁) c t₂ k).2 from
            ⟨hsecondCoordinate.1, hsecondCoordinate.2, hfirstFactor.2⟩)
  · have hinnerEqual :
        rectangleChainPoint a b t₁
            (rectangleChainPoint (a + b - 2 * t₁) c t₂ (k + 1)).1 =
          rectangleChainPoint a b t₁
            (rectangleChainPoint (a + b - 2 * t₁) c t₂ k).1 := by
      rw [hthirdFactor.1]
    refine ⟨hinnerCurrent.1, hinnerCurrent.2.1, houterCurrent.2.1,
      hinnerNext.1, hinnerNext.2.1, houterNext.2.1, ?_, ?_,
      Or.inr (Or.inr ?_)⟩
    · simp [BoundaryBoxPoint.rank, hinnerCurrent.2.2,
        houterCurrent.2.2]
      omega
    · simp [BoundaryBoxPoint.rank, hinnerCurrent.2.2,
        hinnerNext.2.2, houterCurrent.2.2, houterNext.2.2]
      omega
    · exact ⟨congrArg Prod.fst hinnerEqual,
        congrArg Prod.snd hinnerEqual, hthirdFactor.2⟩

theorem boundaryBoxChainPoint_labels_and_position
    (a b c t₁ t₂ k : Nat)
    (ht₁a : t₁ ≤ a) (ht₁b : t₁ ≤ b)
    (ht₂D : t₂ ≤ a + b - 2 * t₁) (ht₂c : t₂ ≤ c)
    (hk : k ≤ (a + b - 2 * t₁) + c - 2 * t₂) :
    let point := boundaryBoxChainPoint a b c t₁ t₂ k
    firstRectangleLabel a b point = t₁ ∧
      secondRectangleLabel a b c point = t₂ ∧
      point.rank = t₁ + t₂ + k ∧
      point.chainPosition a b c = k := by
  let D₁ := a + b - 2 * t₁
  let outer := rectangleChainPoint D₁ c t₂ k
  let inner := rectangleChainPoint a b t₁ outer.1
  have houter := rectangleChainPoint_bounds_and_rank
    D₁ c t₂ k ht₂D ht₂c hk
  have hinner := rectangleChainPoint_bounds_and_rank
    a b t₁ outer.1 ht₁a ht₁b houter.1
  have hinnerLabel := rectangleChainPoint_label
    a b t₁ outer.1 ht₁a ht₁b houter.1
  have houterLabel := rectangleChainPoint_label
    D₁ c t₂ k ht₂D ht₂c hk
  have hfirstPosition :
      inner.1 + inner.2 - t₁ = outer.1 := by
    rw [hinner.2.2]
    omega
  change
    firstRectangleLabel a b
        ⟨inner.1, inner.2, outer.2⟩ = t₁ ∧
      secondRectangleLabel a b c
        ⟨inner.1, inner.2, outer.2⟩ = t₂ ∧
      (⟨inner.1, inner.2, outer.2⟩ : BoundaryBoxPoint).rank =
        t₁ + t₂ + k ∧
      (⟨inner.1, inner.2, outer.2⟩ :
        BoundaryBoxPoint).chainPosition a b c = k
  have hfirstLabel :
      firstRectangleLabel a b
        (⟨inner.1, inner.2, outer.2⟩ : BoundaryBoxPoint) = t₁ := by
    simpa [firstRectangleLabel, inner] using hinnerLabel
  have hfirstPosition' :
      firstRectanglePosition a b
        (⟨inner.1, inner.2, outer.2⟩ : BoundaryBoxPoint) = outer.1 := by
    simpa [firstRectanglePosition, hfirstLabel] using hfirstPosition
  have hfirstLength :
      firstRectangleLength a b
        (⟨inner.1, inner.2, outer.2⟩ : BoundaryBoxPoint) = D₁ := by
    simp [firstRectangleLength, hfirstLabel, D₁]
  have hsecondLabel :
      secondRectangleLabel a b c
        (⟨inner.1, inner.2, outer.2⟩ : BoundaryBoxPoint) = t₂ := by
    simpa [secondRectangleLabel, hfirstPosition', hfirstLength, outer] using
      houterLabel
  have hpointRank :
      (⟨inner.1, inner.2, outer.2⟩ :
        BoundaryBoxPoint).rank = t₁ + t₂ + k := by
    change inner.1 + inner.2 + outer.2 = t₁ + t₂ + k
    rw [hinner.2.2]
    have := houter.2.2
    change outer.1 + outer.2 = t₂ + k at this
    omega
  refine ⟨hfirstLabel, hsecondLabel, hpointRank, ?_⟩
  · simp [BoundaryBoxPoint.chainPosition, BoundaryBoxPoint.chainStart,
      hfirstLabel, hsecondLabel, hpointRank]

def BoundaryBoxPoint.successor (a b c : Nat)
    (point : BoundaryBoxPoint) : BoundaryBoxPoint :=
  boundaryBoxChainPoint a b c
    (firstRectangleLabel a b point)
    (secondRectangleLabel a b c point)
    (point.chainPosition a b c + 1)

theorem BoundaryBoxPoint.successor_spec
    (a b c r : Nat) (point : BoundaryBoxPoint)
    (hfirst : point.first ≤ a) (hsecond : point.second ≤ b)
    (hthird : point.third ≤ c) (hrank : point.rank = r)
    (hmiddle : 2 * r + 1 ≤ a + b + c) :
    (point.successor a b c).first ≤ a ∧
      (point.successor a b c).second ≤ b ∧
      (point.successor a b c).third ≤ c ∧
      (point.successor a b c).rank = r + 1 ∧
      (((point.successor a b c).first = point.first + 1 ∧
          (point.successor a b c).second = point.second ∧
          (point.successor a b c).third = point.third) ∨
        ((point.successor a b c).first = point.first ∧
          (point.successor a b c).second = point.second + 1 ∧
          (point.successor a b c).third = point.third) ∨
        ((point.successor a b c).first = point.first ∧
          (point.successor a b c).second = point.second ∧
          (point.successor a b c).third = point.third + 1)) := by
  let t₁ := firstRectangleLabel a b point
  let t₂ := secondRectangleLabel a b c point
  let k := point.chainPosition a b c
  have hdata := boundaryBoxPoint_chain_data a b c point
    hfirst hsecond hthird
  change t₁ ≤ a ∧ t₁ ≤ b ∧
      t₂ ≤ a + b - 2 * t₁ ∧ t₂ ≤ c ∧
      k ≤ (a + b - 2 * t₁) + c - 2 * t₂ ∧
      boundaryBoxChainPoint a b c t₁ t₂ k = point at hdata
  rcases hdata with ⟨ht₁a, ht₁b, ht₂D, ht₂c, hk, hrecover⟩
  have hlabels := boundaryBoxChainPoint_labels_and_position
    a b c t₁ t₂ k ht₁a ht₁b ht₂D ht₂c hk
  have hrankCode : point.rank = t₁ + t₂ + k := by
    rw [← hrecover]
    exact hlabels.2.2.1
  have ht₁Twice : 2 * t₁ ≤ a + b := by omega
  have hfirstCancel :
      a + b - 2 * t₁ + 2 * t₁ = a + b :=
    Nat.sub_add_cancel ht₁Twice
  have ht₂Twice :
      2 * t₂ ≤ (a + b - 2 * t₁) + c := by omega
  have hsecondCancel :
      (a + b - 2 * t₁) + c - 2 * t₂ + 2 * t₂ =
        (a + b - 2 * t₁) + c :=
    Nat.sub_add_cancel ht₂Twice
  have hnext :
      k + 1 ≤ (a + b - 2 * t₁) + c - 2 * t₂ := by
    omega
  have hstep := boundaryBoxChainPoint_bounds_rank_and_successor
    a b c t₁ t₂ k ht₁a ht₁b ht₂D ht₂c hnext
  change
    (boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).first ≤ a ∧
      (boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).second ≤ b ∧
      (boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).third ≤ c ∧
      (boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).rank = r + 1 ∧
      _
  rcases hstep with
    ⟨_, _, _, hnextFirst, hnextSecond, hnextThird,
      hcurrentRank, hnextRank, hcoordinateStep⟩
  refine ⟨hnextFirst, hnextSecond, hnextThird, ?_, ?_⟩
  · omega
  · change
      ((boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).first =
          point.first + 1 ∧
        (boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).second =
          point.second ∧
        (boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).third =
          point.third) ∨
      ((boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).first =
          point.first ∧
        (boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).second =
          point.second + 1 ∧
        (boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).third =
          point.third) ∨
      ((boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).first =
          point.first ∧
        (boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).second =
          point.second ∧
        (boundaryBoxChainPoint a b c t₁ t₂ (k + 1)).third =
          point.third + 1)
    simpa [hrecover] using hcoordinateStep

theorem BoundaryBoxPoint.successor_injective_on_rank
    (a b c r : Nat) (first second : BoundaryBoxPoint)
    (hfirstBounds : first.first ≤ a ∧ first.second ≤ b ∧ first.third ≤ c)
    (hsecondBounds :
      second.first ≤ a ∧ second.second ≤ b ∧ second.third ≤ c)
    (hfirstRank : first.rank = r) (hsecondRank : second.rank = r)
    (hmiddle : 2 * r + 1 ≤ a + b + c)
    (hequal : first.successor a b c = second.successor a b c) :
    first = second := by
  let firstT₁ := firstRectangleLabel a b first
  let firstT₂ := secondRectangleLabel a b c first
  let firstK := first.chainPosition a b c
  let secondT₁ := firstRectangleLabel a b second
  let secondT₂ := secondRectangleLabel a b c second
  let secondK := second.chainPosition a b c
  have hfirstData := boundaryBoxPoint_chain_data a b c first
    hfirstBounds.1 hfirstBounds.2.1 hfirstBounds.2.2
  have hsecondData := boundaryBoxPoint_chain_data a b c second
    hsecondBounds.1 hsecondBounds.2.1 hsecondBounds.2.2
  change firstT₁ ≤ a ∧ firstT₁ ≤ b ∧
      firstT₂ ≤ a + b - 2 * firstT₁ ∧ firstT₂ ≤ c ∧
      firstK ≤ (a + b - 2 * firstT₁) + c - 2 * firstT₂ ∧
      boundaryBoxChainPoint a b c firstT₁ firstT₂ firstK = first
    at hfirstData
  change secondT₁ ≤ a ∧ secondT₁ ≤ b ∧
      secondT₂ ≤ a + b - 2 * secondT₁ ∧ secondT₂ ≤ c ∧
      secondK ≤ (a + b - 2 * secondT₁) + c - 2 * secondT₂ ∧
      boundaryBoxChainPoint a b c secondT₁ secondT₂ secondK = second
    at hsecondData
  have hfirstNext := first.successor_spec a b c r
    hfirstBounds.1 hfirstBounds.2.1 hfirstBounds.2.2 hfirstRank hmiddle
  have hsecondNext := second.successor_spec a b c r
    hsecondBounds.1 hsecondBounds.2.1 hsecondBounds.2.2 hsecondRank hmiddle
  have hfirstLabels := boundaryBoxChainPoint_labels_and_position
    a b c firstT₁ firstT₂ (firstK + 1)
    hfirstData.1 hfirstData.2.1 hfirstData.2.2.1 hfirstData.2.2.2.1
    (by
      have hlabels := boundaryBoxChainPoint_labels_and_position
        a b c firstT₁ firstT₂ firstK
        hfirstData.1 hfirstData.2.1 hfirstData.2.2.1
        hfirstData.2.2.2.1 hfirstData.2.2.2.2.1
      have hrankCode :
          first.rank = firstT₁ + firstT₂ + firstK := by
        rw [← hfirstData.2.2.2.2.2]
        exact hlabels.2.2.1
      have ht₁Twice : 2 * firstT₁ ≤ a + b := by omega
      have hfirstCancel := Nat.sub_add_cancel ht₁Twice
      have ht₂Twice :
          2 * firstT₂ ≤ (a + b - 2 * firstT₁) + c := by omega
      have hsecondCancel := Nat.sub_add_cancel ht₂Twice
      change firstK + 1 ≤
        (a + b - 2 * firstT₁) + c - 2 * firstT₂
      omega)
  have hsecondLabels := boundaryBoxChainPoint_labels_and_position
    a b c secondT₁ secondT₂ (secondK + 1)
    hsecondData.1 hsecondData.2.1 hsecondData.2.2.1
    hsecondData.2.2.2.1
    (by
      have hspec := second.successor_spec a b c r
        hsecondBounds.1 hsecondBounds.2.1 hsecondBounds.2.2
        hsecondRank hmiddle
      have hdata := hsecondData
      have ht₁Twice : 2 * secondT₁ ≤ a + b := by omega
      have hfirstCancel :=
        Nat.sub_add_cancel ht₁Twice
      have ht₂Twice :
          2 * secondT₂ ≤ (a + b - 2 * secondT₁) + c := by omega
      have hsecondCancel := Nat.sub_add_cancel ht₂Twice
      have hrankCode :
          second.rank = secondT₁ + secondT₂ + secondK := by
        have hlabels := boundaryBoxChainPoint_labels_and_position
          a b c secondT₁ secondT₂ secondK
          hsecondData.1 hsecondData.2.1 hsecondData.2.2.1
          hsecondData.2.2.2.1 hsecondData.2.2.2.2.1
        rw [← hsecondData.2.2.2.2.2]
        exact hlabels.2.2.1
      omega)
  have hfirstT₁ : firstT₁ = secondT₁ := by
    have := congrArg (firstRectangleLabel a b) hequal
    simpa [BoundaryBoxPoint.successor, firstT₁, firstT₂, firstK,
      secondT₁, secondT₂, secondK, hfirstLabels.1,
      hsecondLabels.1] using this
  have hfirstT₂ : firstT₂ = secondT₂ := by
    have := congrArg (secondRectangleLabel a b c) hequal
    simpa [BoundaryBoxPoint.successor, firstT₁, firstT₂, firstK,
      secondT₁, secondT₂, secondK, hfirstLabels.2.1,
      hsecondLabels.2.1] using this
  have hK : firstK = secondK := by
    have := congrArg (fun point => point.chainPosition a b c) hequal
    have hpositions :
        firstK + 1 = secondK + 1 := by
      simpa [BoundaryBoxPoint.successor, firstT₁, firstT₂, firstK,
        secondT₁, secondT₂, secondK, hfirstLabels.2.2.2,
        hsecondLabels.2.2.2] using this
    omega
  rw [← hfirstData.2.2.2.2.2, ← hsecondData.2.2.2.2.2,
    hfirstT₁, hfirstT₂, hK]

def BoundaryBoxPoint.toWord (point : BoundaryBoxPoint) : Vertex :=
  [point.first, point.second, point.third]

def boundaryBoxPointOfWord (word : Vertex) : BoundaryBoxPoint :=
  ⟨word.getD 0 0, word.getD 1 0, word.getD 2 0⟩

@[simp] theorem boundaryBoxPointOfWord_toWord (point : BoundaryBoxPoint) :
    boundaryBoxPointOfWord point.toWord = point := by
  cases point
  simp [BoundaryBoxPoint.toWord, boundaryBoxPointOfWord]

theorem BoundaryBoxPoint.toWord_of_boundaryBoxPointOfWord
    (word : Vertex) (hlength : word.length = 3) :
    (boundaryBoxPointOfWord word).toWord = word := by
  rcases List.length_eq_three.mp hlength with ⟨x, y, z, rfl⟩
  simp [boundaryBoxPointOfWord, BoundaryBoxPoint.toWord]

def consecutiveRankLayer (layer : BoundedCompositionLayer) :
    BoundedCompositionLayer :=
  { capacities := layer.capacities, rank := layer.rank + 1 }

theorem boundaryBoxPoint_data_of_isVertex
    (a b c : Nat) (layer : BoundedCompositionLayer)
    (hcapacities : layer.capacities = [a, b, c])
    (word : Vertex) (hword : layer.IsVertex word) :
    let point := boundaryBoxPointOfWord word
    point.first ≤ a ∧ point.second ≤ b ∧ point.third ≤ c ∧
      point.rank = layer.rank ∧ point.toWord = word := by
  rcases (isVertex_iff_of_three_capacities layer word a b c
    hcapacities).1 hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  simp [boundaryBoxPointOfWord, BoundaryBoxPoint.rank,
    BoundaryBoxPoint.toWord, hx, hy, hz, hsum]

theorem isVertex_toWord
    (a b c rank : Nat) (point : BoundaryBoxPoint)
    (hfirst : point.first ≤ a) (hsecond : point.second ≤ b)
    (hthird : point.third ≤ c) (hrank : point.rank = rank) :
    ({ capacities := [a, b, c], rank := rank } :
      BoundedCompositionLayer).IsVertex point.toWord := by
  apply (isVertex_iff_of_three_capacities _ _ a b c rfl).2
  exact ⟨point.first, hfirst, point.second, hsecond, point.third, hthird,
    rfl, by simpa [BoundaryBoxPoint.rank] using hrank⟩

theorem boundaryIncidenceB_toWord_of_successor
    (a b c r : Nat) (point : BoundaryBoxPoint)
    (hfirst : point.first ≤ a) (hsecond : point.second ≤ b)
    (hthird : point.third ≤ c) (hrank : point.rank = r)
    (hmiddle : 2 * r + 1 ≤ a + b + c) :
    boundaryIncidenceB (point.successor a b c).toWord point.toWord = true := by
  have hspec := point.successor_spec a b c r hfirst hsecond hthird
    hrank hmiddle
  rcases hspec.2.2.2.2 with hfirstStep | hsecondStep | hthirdStep
  · simp only [boundaryIncidenceB, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, BoundaryBoxPoint.toWord, hfirstStep.1,
      hfirstStep.2.1, hfirstStep.2.2]
    refine ⟨0, by omega, by simp, ?_⟩
    intro index hindex
    interval_cases index <;> simp
  · simp only [boundaryIncidenceB, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, BoundaryBoxPoint.toWord, hsecondStep.1,
      hsecondStep.2.1, hsecondStep.2.2]
    refine ⟨1, by omega, by simp, ?_⟩
    intro index hindex
    interval_cases index <;> simp
  · simp only [boundaryIncidenceB, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, BoundaryBoxPoint.toWord, hthirdStep.1,
      hthirdStep.2.1, hthirdStep.2.2]
    refine ⟨2, by omega, by simp, ?_⟩
    intro index hindex
    interval_cases index <;> simp

/-- The below-middle half of Lemma 6.3, represented in the relation-level
form consumed by König duality.  It saturates the entire rank-`r` level. -/
theorem exists_saturated_matching_below_middle
    (a b c r : Nat)
    (hmiddle : 2 * r + 1 ≤ a + b + c) :
    let upper : BoundedCompositionLayer :=
      { capacities := [a, b, c], rank := r }
    let lower := upper.consecutiveRankLayer
    ∃ I mate,
      Brualdi.KonigDuality.IsMatchingOn
        (fun upperWord lowerWord =>
          boundaryIncidenceB lowerWord upperWord = true)
        upper.vertices.toFinset lower.vertices.toFinset I mate ∧
      I.card = upper.vertices.length := by
  classical
  let upper : BoundedCompositionLayer :=
    { capacities := [a, b, c], rank := r }
  let lower := upper.consecutiveRankLayer
  let mate : {word // word ∈ upper.vertices.toFinset} → Vertex :=
    fun word =>
      ((boundaryBoxPointOfWord word.1).successor a b c).toWord
  refine ⟨Finset.univ, mate, ?_, ?_⟩
  · constructor
    · intro first _ second _ hequal
      apply Subtype.ext
      have hfirstVertex : upper.IsVertex first.1 := by
        simpa only [IsVertex, List.mem_toFinset] using first.2
      have hsecondVertex : upper.IsVertex second.1 := by
        simpa only [IsVertex, List.mem_toFinset] using second.2
      have hfirstData := boundaryBoxPoint_data_of_isVertex
        a b c upper rfl first.1 hfirstVertex
      have hsecondData := boundaryBoxPoint_data_of_isVertex
        a b c upper rfl second.1 hsecondVertex
      have hpoints :
          boundaryBoxPointOfWord first.1 =
            boundaryBoxPointOfWord second.1 := by
        apply BoundaryBoxPoint.successor_injective_on_rank a b c r
        · exact ⟨hfirstData.1, hfirstData.2.1, hfirstData.2.2.1⟩
        · exact ⟨hsecondData.1, hsecondData.2.1, hsecondData.2.2.1⟩
        · exact hfirstData.2.2.2.1
        · exact hsecondData.2.2.2.1
        · exact hmiddle
        · exact congrArg boundaryBoxPointOfWord hequal
      rw [← hfirstData.2.2.2.2, ← hsecondData.2.2.2.2, hpoints]
    · intro word _
      have hwordVertex : upper.IsVertex word.1 := by
        simpa only [IsVertex, List.mem_toFinset] using word.2
      have hdata := boundaryBoxPoint_data_of_isVertex
        a b c upper rfl word.1 hwordVertex
      have hspec := (boundaryBoxPointOfWord word.1).successor_spec
        a b c r hdata.1 hdata.2.1 hdata.2.2.1 hdata.2.2.2.1 hmiddle
      constructor
      · dsimp only [mate]
        rw [List.mem_toFinset]
        change lower.IsVertex
          ((boundaryBoxPointOfWord word.1).successor a b c).toWord
        change
          ({ capacities := [a, b, c], rank := r + 1 } :
            BoundedCompositionLayer).IsVertex _
        exact isVertex_toWord a b c (r + 1) _ hspec.1 hspec.2.1
          hspec.2.2.1 hspec.2.2.2.1
      · exact boundaryIncidenceB_toWord_of_successor a b c r _
          hdata.1 hdata.2.1 hdata.2.2.1 hdata.2.2.2.1 hmiddle
  · simp [upper, IsVertex, List.toFinset_card_of_nodup
      (vertices_nodup upper)]

/-! ## Rejection covers and the large-interface pigeonhole -/

noncomputable def boundaryPlanarForbidden
    (layer : BoundedCompositionLayer) (terminal : Vertex) : Finset Vertex := by
  classical
  exact if layer.IsSingleton then ∅
    else {terminal} ∪ layer.badStarPartners terminal

noncomputable def boundaryEqualityForbidden
    (layer : BoundedCompositionLayer) (equality : Option Vertex) :
    Finset Vertex := by
  classical
  exact if layer.IsSingleton then ∅ else equality.toFinset

theorem mem_boundaryPlanarForbidden_iff
    (layer : BoundedCompositionLayer) (terminal interface : Vertex)
    (hinterface : layer.IsVertex interface) :
    interface ∈ layer.boundaryPlanarForbidden terminal ↔
      ¬ layer.IsSingleton ∧
        (terminal = interface ∨ layer.BadStar terminal interface) := by
  classical
  by_cases hsingleton : layer.IsSingleton
  · simp [boundaryPlanarForbidden, hsingleton]
  · simp [boundaryPlanarForbidden, hsingleton, badStarPartners_mem,
      hinterface, eq_comm]

theorem boundaryPlanarForbidden_card_le_four
    (layer : BoundedCompositionLayer) (terminal : Vertex)
    (hpositive : layer.PositiveCapacities) (hdimension : layer.dimension = 3)
    (hterminal : layer.IsVertex terminal) :
    (layer.boundaryPlanarForbidden terminal).card ≤ 4 := by
  classical
  by_cases hsingleton : layer.IsSingleton
  · simp [boundaryPlanarForbidden, hsingleton]
  · have hproper := properRank_of_not_isSingleton_of_isVertex
      layer terminal hterminal hsingleton
    have hpartners := badStarPartners_card_le_three layer terminal
      hpositive hproper hdimension hterminal
    rw [boundaryPlanarForbidden, if_neg hsingleton]
    calc
      ({terminal} ∪ layer.badStarPartners terminal).card ≤
          ({terminal} : Finset Vertex).card +
            (layer.badStarPartners terminal).card :=
        Finset.card_union_le _ _
      _ ≤ 4 := by simp; omega

theorem boundaryEqualityForbidden_card_le_one
    (layer : BoundedCompositionLayer) (equality : Option Vertex) :
    (layer.boundaryEqualityForbidden equality).card ≤ 1 := by
  classical
  by_cases hsingleton : layer.IsSingleton <;>
    simp only [boundaryEqualityForbidden, hsingleton, if_true, if_false,
      Finset.card_empty, Nat.zero_le]
  cases equality <;> simp

/-- A cover of every incidence edge must have at least as many vertices as
the chain matching.  This is the exact König weak-duality seam used in the
large-interface part of Proposition 6.4. -/
theorem exists_incidence_avoiding_forbidden_below_middle
    (a b c r threshold : Nat)
    (hmiddle : 2 * r + 1 ≤ a + b + c)
    (lowerForbidden upperForbidden : Finset Vertex)
    (hlowerSubset :
      lowerForbidden ⊆
        ({ capacities := [a, b, c], rank := r + 1 } :
          BoundedCompositionLayer).vertices.toFinset)
    (hupperSubset :
      upperForbidden ⊆
        ({ capacities := [a, b, c], rank := r } :
          BoundedCompositionLayer).vertices.toFinset)
    (hforbiddenCard :
      lowerForbidden.card + upperForbidden.card ≤ threshold)
    (hlarge :
      threshold <
        ({ capacities := [a, b, c], rank := r } :
          BoundedCompositionLayer).vertices.length) :
    ∃ lower upper,
      ({ capacities := [a, b, c], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex lower ∧
      ({ capacities := [a, b, c], rank := r } :
        BoundedCompositionLayer).IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      lower ∉ lowerForbidden ∧ upper ∉ upperForbidden := by
  classical
  let upperLayer : BoundedCompositionLayer :=
    { capacities := [a, b, c], rank := r }
  let lowerLayer := upperLayer.consecutiveRankLayer
  obtain ⟨I, mate, hmatching, hcard⟩ :=
    exists_saturated_matching_below_middle a b c r hmiddle
  by_contra hnone
  push Not at hnone
  have hcover :
      Brualdi.KonigDuality.IsVertexCoverOn
        (fun upper lower => boundaryIncidenceB lower upper = true)
        upperLayer.vertices.toFinset lowerLayer.vertices.toFinset
        upperForbidden lowerForbidden := by
    refine ⟨hupperSubset, hlowerSubset, ?_⟩
    intro upper hupper lower hlower hedge
    by_contra hmiss
    push Not at hmiss
    have hlowerVertex : lowerLayer.IsVertex lower := by
      simpa only [IsVertex, List.mem_toFinset] using hlower
    have hupperVertex : upperLayer.IsVertex upper := by
      simpa only [IsVertex, List.mem_toFinset] using hupper
    exact hmiss.1 (hnone lower upper hlowerVertex hupperVertex hedge hmiss.2)
  have hbound :=
    Brualdi.KonigDuality.matchingBound_of_isVertexCoverOn
      (fun upper lower => boundaryIncidenceB lower upper = true)
      upperLayer.vertices.toFinset lowerLayer.vertices.toFinset
      upperForbidden lowerForbidden hcover
  have hmatchingCard := hbound I mate hmatching
  have : upperLayer.vertices.length ≤
      upperForbidden.card + lowerForbidden.card := by
    omega
  have hsumComm :
      upperForbidden.card + lowerForbidden.card =
        lowerForbidden.card + upperForbidden.card := Nat.add_comm _ _
  rw [hsumComm] at this
  exact (Nat.not_le_of_lt hlarge) (this.trans hforbiddenCard)

/-! ## All-order active-form classification -/

def boundaryNineWitnesses (r : Nat) : List BoundaryBoxPoint := [
  ⟨0, 0, r⟩, ⟨1, 0, r - 1⟩, ⟨2, 0, r - 2⟩,
  ⟨0, 1, r - 1⟩, ⟨1, 1, r - 2⟩, ⟨2, 1, r - 3⟩,
  ⟨0, 2, r - 2⟩, ⟨1, 2, r - 3⟩, ⟨2, 2, r - 4⟩
]

def boundaryTenWitnesses (r : Nat) : List BoundaryBoxPoint := [
  ⟨0, 0, r⟩, ⟨0, 1, r - 1⟩, ⟨0, 2, r - 2⟩,
  ⟨0, 3, r - 3⟩, ⟨0, 4, r - 4⟩,
  ⟨1, 0, r - 1⟩, ⟨1, 1, r - 2⟩, ⟨1, 2, r - 3⟩,
  ⟨1, 3, r - 4⟩, ⟨1, 4, r - 5⟩
]

private theorem boundary_vertices_length_ge_of_point_witnesses
    (a b c r : Nat) (witnesses : List BoundaryBoxPoint)
    (hnodup : witnesses.Nodup)
    (hvertex : ∀ point ∈ witnesses,
      ({ capacities := [a, b, c], rank := r } :
        BoundedCompositionLayer).IsVertex point.toWord) :
    witnesses.length ≤
      ({ capacities := [a, b, c], rank := r } :
        BoundedCompositionLayer).vertices.length := by
  apply boundary_length_le_of_injective_into witnesses
    ({ capacities := [a, b, c], rank := r } :
      BoundedCompositionLayer).vertices BoundaryBoxPoint.toWord hnodup
  · intro first _ second _ hequal
    exact boundaryBoxPointOfWord_toWord first ▸
      boundaryBoxPointOfWord_toWord second ▸
        congrArg boundaryBoxPointOfWord hequal
  · exact hvertex

theorem boundary_vertices_length_ge_nine
    (a b c r : Nat) (hr : 4 ≤ r) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hc : r ≤ c) :
    9 ≤
      ({ capacities := [a, b, c], rank := r } :
        BoundedCompositionLayer).vertices.length := by
  have hn : (boundaryNineWitnesses r).Nodup := by
    simp [boundaryNineWitnesses]
  have hv : ∀ point ∈ boundaryNineWitnesses r,
      ({ capacities := [a, b, c], rank := r } :
        BoundedCompositionLayer).IsVertex point.toWord := by
    intro point hpoint
    simp only [boundaryNineWitnesses, List.mem_cons, List.not_mem_nil,
      or_false]
      at hpoint
    rcases hpoint with hpoint | hpoint | hpoint | hpoint | hpoint |
      hpoint | hpoint | hpoint | hpoint <;> subst point <;>
      apply isVertex_toWord <;> simp [BoundaryBoxPoint.rank] <;> omega
  have := boundary_vertices_length_ge_of_point_witnesses
    a b c r (boundaryNineWitnesses r) hn hv
  simpa [boundaryNineWitnesses] using this

theorem boundary_vertices_length_ge_ten
    (a b c r : Nat) (hr : 5 ≤ r) (ha : 1 ≤ a) (hb : 4 ≤ b)
    (hc : r ≤ c) :
    10 ≤
      ({ capacities := [a, b, c], rank := r } :
        BoundedCompositionLayer).vertices.length := by
  have hn : (boundaryTenWitnesses r).Nodup := by
    simp [boundaryTenWitnesses]
  have hv : ∀ point ∈ boundaryTenWitnesses r,
      ({ capacities := [a, b, c], rank := r } :
        BoundedCompositionLayer).IsVertex point.toWord := by
    intro point hpoint
    simp only [boundaryTenWitnesses, List.mem_cons, List.not_mem_nil,
      or_false]
      at hpoint
    rcases hpoint with hpoint | hpoint | hpoint | hpoint | hpoint |
      hpoint | hpoint | hpoint | hpoint | hpoint <;> subst point <;>
      apply isVertex_toWord <;> simp [BoundaryBoxPoint.rank] <;> omega
  have := boundary_vertices_length_ge_of_point_witnesses
    a b c r (boundaryTenWitnesses r) hn hv
  simpa [boundaryTenWitnesses] using this

theorem consecutive_rank_vertices_length_mono
    (a b c r : Nat) (hmiddle : 2 * r + 1 ≤ a + b + c) :
    ({ capacities := [a, b, c], rank := r } :
      BoundedCompositionLayer).vertices.length ≤
    ({ capacities := [a, b, c], rank := r + 1 } :
      BoundedCompositionLayer).vertices.length := by
  classical
  obtain ⟨I, mate, hmatching, hcard⟩ :=
    exists_saturated_matching_below_middle a b c r hmiddle
  have hle : I.card ≤
      ({ capacities := [a, b, c], rank := r + 1 } :
        BoundedCompositionLayer).vertices.toFinset.card := by
    apply Finset.card_le_card_of_injOn mate
    · intro word hword
      exact (hmatching.2 word hword).1
    · exact hmatching.1
  rw [List.toFinset_card_of_nodup (vertices_nodup _)] at hle
  omega

theorem rank_level_vertices_length_mono
    (a b c small large : Nat) (hlevels : small ≤ large)
    (hmiddle : 2 * large + 1 ≤ a + b + c) :
    ({ capacities := [a, b, c], rank := small } :
      BoundedCompositionLayer).vertices.length ≤
    ({ capacities := [a, b, c], rank := large } :
      BoundedCompositionLayer).vertices.length := by
  induction large, hlevels using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ large hsmall ih =>
      exact (ih (by omega)).trans (consecutive_rank_vertices_length_mono
        a b c large (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem boundary_eight_small_rank_classification :
    ∀ r ∈ List.range 5,
      ∀ a ∈ List.range (r + 2),
        ∀ b ∈ List.range (r + 2),
          ∀ c ∈ List.range (r + 2),
            1 ≤ a → a ≤ b → b ≤ c →
            (c = r + 1 ∨ 2 * r + 1 ≤ a + b + c) →
            ({ capacities := [a, b, c], rank := r } :
              BoundedCompositionLayer).vertices.length ≤ 8 →
            (⟨r, [a, b, c]⟩ : BoundaryActiveForm) ∈
              boundaryActiveFormsEight := by
  native_decide

def boundaryCanonicalEightForm (r a b c : Nat) : BoundaryActiveForm :=
  if 5 ≤ r then ⟨5, [1, b, 6]⟩ else ⟨r, [a, b, c]⟩

/-- The 26-form table is exhaustive in every order.  The stable branch is
proved by nine and ten explicit rank witnesses, not extrapolated from the
bounded certificate. -/
theorem boundaryCanonicalEightForm_mem
    (A B C r : Nat) (hpositive : 1 ≤ A)
    (hsorted₁ : A ≤ B) (hsorted₂ : B ≤ C)
    (hmiddle : 2 * r + 1 ≤ A + B + C)
    (hsmall :
      ({ capacities := [min A (r + 1), min B (r + 1), min C (r + 1)],
          rank := r } : BoundedCompositionLayer).vertices.length ≤ 8) :
    boundaryCanonicalEightForm r (min A (r + 1)) (min B (r + 1))
        (min C (r + 1)) ∈ boundaryActiveFormsEight := by
  let a := min A (r + 1)
  let b := min B (r + 1)
  let c := min C (r + 1)
  have ha : 1 ≤ a := by simp [a]; omega
  have hab : a ≤ b := min_le_min hsorted₁ (le_refl _)
  have hbc : b ≤ c := min_le_min hsorted₂ (le_refl _)
  have hcBound : c ≤ r + 1 := min_le_right _ _
  have hsmall' :
      ({ capacities := [a, b, c], rank := r } :
        BoundedCompositionLayer).vertices.length ≤ 8 := by
    simpa [a, b, c] using hsmall
  have hadmissible : c = r + 1 ∨ 2 * r + 1 ≤ a + b + c := by
    by_cases hc : c = r + 1
    · exact Or.inl hc
    · right
      have hC : C = c := by simp [c, min_def] at hc ⊢; omega
      have hB : B = b := by
        have : b ≤ c := hbc
        simp [b, min_def]
        omega
      have hA : A = a := by
        have : a ≤ c := hab.trans hbc
        simp [a, min_def]
        omega
      simpa [hA, hB, hC] using hmiddle
  by_cases hr : 5 ≤ r
  · have haOne : a = 1 := by
      by_contra hne
      have haTwo : 2 ≤ a := by omega
      have hcFour : 4 ≤ c := by
        rcases hadmissible with htop | htotal <;> omega
      have hge :
          9 ≤ ({ capacities := [a, b, c], rank := r } :
            BoundedCompositionLayer).vertices.length := by
        rcases hadmissible with htop | htotal
        · exact boundary_vertices_length_ge_nine a b c r
            (by omega) haTwo (haTwo.trans hab) (by omega)
        · have hbase := boundary_vertices_length_ge_nine a b c 4
            (by omega) haTwo (haTwo.trans hab) hcFour
          exact hbase.trans (rank_level_vertices_length_mono a b c 4 r
            (by omega) htotal)
      exact (Nat.not_le_of_lt (by omega : 8 < 9)) (hge.trans hsmall')
    have hbThree : b ≤ 3 := by
      by_contra hne
      have hbFour : 4 ≤ b := by omega
      have hcFive : 5 ≤ c := by
        rcases hadmissible with htop | htotal <;> omega
      have hge :
          10 ≤ ({ capacities := [a, b, c], rank := r } :
            BoundedCompositionLayer).vertices.length := by
        rcases hadmissible with htop | htotal
        · exact boundary_vertices_length_ge_ten a b c r hr ha hbFour
            (by omega)
        · have hbase := boundary_vertices_length_ge_ten a b c 5
            (by omega) ha hbFour hcFive
          exact hbase.trans (rank_level_vertices_length_mono a b c 5 r
            (by omega) htotal)
      omega
    have hcTop : c = r + 1 := by
      rcases hadmissible with htop | htotal
      · exact htop
      · omega
    have hbCases : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rw [boundaryCanonicalEightForm, if_pos hr]
    change (⟨5, [1, b, 6]⟩ : BoundaryActiveForm) ∈
      boundaryActiveFormsEight
    simpa [boundaryActiveFormsEight] using hbCases
  · have hrMem : r ∈ List.range 5 := by simp; omega
    have hmem := boundary_eight_small_rank_classification r hrMem a
      (by simp [a]) b (by simp [b]) c (by simp [c]) ha hab hbc
      hadmissible hsmall'
    simpa [boundaryCanonicalEightForm, hr, a, b, c] using hmem

/-! ## Stable-strip and active-clipping transport -/

theorem normalizePlanar_tail_lower_eq
    (h r : Nat) (hh : 1 ≤ h) (hhThree : h ≤ 3) (hr : 5 ≤ r) :
    ({ capacities := [1, h, r + 1], rank := r + 1 } :
      BoundedCompositionLayer).normalizePlanar =
    ({ capacities := [1, h, 6], rank := 6 } :
      BoundedCompositionLayer).normalizePlanar := by
  interval_cases h <;>
    simp only [normalizePlanar] <;>
    rw [
      trimPlanar_three _ _ _ _ (by omega),
      trimPlanar_three _ _ _ _ (by omega),
      clipPlanar_three _ _ _ _ (by omega),
      clipPlanar_three _ _ _ _ (by omega)] <;>
    congr 1 <;> simp <;> omega

theorem normalizePlanar_tail_upper_eq
    (h r : Nat) (hh : 1 ≤ h) (hhThree : h ≤ 3) (hr : 5 ≤ r) :
    ({ capacities := [1, h, r + 1], rank := r } :
      BoundedCompositionLayer).normalizePlanar =
    ({ capacities := [1, h, 6], rank := 5 } :
      BoundedCompositionLayer).normalizePlanar := by
  interval_cases h <;>
    simp only [normalizePlanar] <;>
    rw [
      trimPlanar_three _ _ _ _ (by omega),
      trimPlanar_three _ _ _ _ (by omega),
      clipPlanar_three _ _ _ _ (by omega),
      clipPlanar_three _ _ _ _ (by omega)] <;>
    congr 1 <;> simp <;> omega

def boundaryTailTranslateWord (r : Nat) (word : Vertex) : Vertex :=
  [word.getD 0 0, word.getD 1 0, word.getD 2 0 - (r - 5)]

theorem normalizePlanarWord_tail_lower_eq
    (h r x y z : Nat) (hh : 1 ≤ h) (hhThree : h ≤ 3) (hr : 5 ≤ r)
    (hx : x ≤ 1) (hy : y ≤ h) (hz : z ≤ r + 1)
    (hsum : x + y + z = r + 1) :
    ({ capacities := [1, h, r + 1], rank := r + 1 } :
      BoundedCompositionLayer).normalizePlanarWord [x, y, z] =
    ({ capacities := [1, h, 6], rank := 6 } :
      BoundedCompositionLayer).normalizePlanarWord
        (boundaryTailTranslateWord r [x, y, z]) := by
  rw [normalizePlanarWord_three _ _ _ _ _ _ _ hx hy hz hsum]
  have hoffset : r - 5 ≤ z := by omega
  have hzSplit := Nat.sub_add_cancel hoffset
  have hzTarget : z - (r - 5) ≤ 6 := by omega
  have hsumTarget : x + y + (z - (r - 5)) = 6 := by omega
  rw [show boundaryTailTranslateWord r [x, y, z] =
      [x, y, z - (r - 5)] by simp [boundaryTailTranslateWord]]
  rw [normalizePlanarWord_three _ _ _ _ _ _ _
    hx hy hzTarget hsumTarget]
  simp [Nat.sub_sub]
  omega

theorem normalizePlanarWord_tail_upper_eq
    (h r x y z : Nat) (hh : 1 ≤ h) (hhThree : h ≤ 3) (hr : 5 ≤ r)
    (hx : x ≤ 1) (hy : y ≤ h) (hz : z ≤ r + 1)
    (hsum : x + y + z = r) :
    ({ capacities := [1, h, r + 1], rank := r } :
      BoundedCompositionLayer).normalizePlanarWord [x, y, z] =
    ({ capacities := [1, h, 6], rank := 5 } :
      BoundedCompositionLayer).normalizePlanarWord
        (boundaryTailTranslateWord r [x, y, z]) := by
  rw [normalizePlanarWord_three _ _ _ _ _ _ _ hx hy hz hsum]
  have hoffset : r - 5 ≤ z := by omega
  have hzSplit := Nat.sub_add_cancel hoffset
  have hzTarget : z - (r - 5) ≤ 6 := by omega
  have hsumTarget : x + y + (z - (r - 5)) = 5 := by omega
  rw [show boundaryTailTranslateWord r [x, y, z] =
      [x, y, z - (r - 5)] by simp [boundaryTailTranslateWord]]
  rw [normalizePlanarWord_three _ _ _ _ _ _ _
    hx hy hzTarget hsumTarget]
  simp [Nat.sub_sub]
  omega

theorem BoundaryActiveForm.mem_incidenceEdges_iff
    (form : BoundaryActiveForm) (lower upper : Vertex) :
    (lower, upper) ∈ form.incidenceEdges ↔
      form.lowerLayer.IsVertex lower ∧
      form.upperLayer.IsVertex upper ∧
      boundaryIncidenceB lower upper = true := by
  simp [BoundaryActiveForm.incidenceEdges, IsVertex]

theorem exists_literal_surviving_edge
    (configuration : BoundaryRejectionConfiguration)
    (hconfiguration : configuration ∈ boundaryBothPlanarConfigurations) :
    ∃ lower upper,
      (lower, upper) ∈ configuration.form.incidenceEdges ∧
      configuration.lowerRejectedB lower = false ∧
      configuration.upperRejectedB upper = false := by
  have hcertificate := boundary_finite_decision configuration hconfiguration
  have hempty : configuration.survivingEdges.isEmpty = false := by
    simpa [BoundaryRejectionConfiguration.hasSurvivingEdge] using hcertificate
  cases hsurviving : configuration.survivingEdges with
  | nil =>
      simp [hsurviving] at hempty
  | cons edge rest =>
      rcases edge with ⟨lower, upper⟩
      refine ⟨lower, upper, ?_⟩
      have hmem :
          (lower, upper) ∈ configuration.survivingEdges := by
        rw [hsurviving]
        simp
      rw [BoundaryRejectionConfiguration.survivingEdges,
        List.mem_filter] at hmem
      exact ⟨hmem.1, by
        have := hmem.2
        simp only [Bool.and_eq_true] at this
        exact ⟨by simpa using this.1, by simpa using this.2⟩⟩

def boundaryShiftWord (offset : Nat) (word : Vertex) : Vertex :=
  [word.getD 0 0, word.getD 1 0, word.getD 2 0 - offset]

def boundaryUnshiftWord (offset : Nat) (word : Vertex) : Vertex :=
  [word.getD 0 0, word.getD 1 0, word.getD 2 0 + offset]

theorem boundaryUnshiftWord_shiftWord
    (offset x y z : Nat) (hoffset : offset ≤ z) :
    boundaryUnshiftWord offset (boundaryShiftWord offset [x, y, z]) =
      [x, y, z] := by
  simp [boundaryShiftWord, boundaryUnshiftWord,
    Nat.sub_add_cancel hoffset]

theorem boundaryIncidenceB_shiftWord_iff
    (offset x y z u v w : Nat) (hz : offset ≤ z) (hw : offset ≤ w) :
    boundaryIncidenceB (boundaryShiftWord offset [x, y, z])
        (boundaryShiftWord offset [u, v, w]) = true ↔
      boundaryIncidenceB [x, y, z] [u, v, w] = true := by
  simp only [boundaryIncidenceB, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    boundaryShiftWord]
  constructor <;>
    rintro ⟨changed, hchanged, hstep, hother⟩ <;>
    refine ⟨changed, hchanged, ?_, ?_⟩
  · interval_cases changed <;> simp at hstep ⊢ <;> omega
  · intro current hcurrent
    have := hother current hcurrent
    interval_cases current <;> simp at this ⊢ <;> omega
  · interval_cases changed <;> simp at hstep ⊢ <;> omega
  · intro current hcurrent
    have := hother current hcurrent
    interval_cases current <;> simp at this ⊢ <;> omega

@[simp] theorem boundaryShiftWord_unshiftWord
    (offset x y z : Nat) :
    boundaryShiftWord offset (boundaryUnshiftWord offset [x, y, z]) =
      [x, y, z] := by
  simp [boundaryShiftWord, boundaryUnshiftWord]

theorem boundaryShiftWord_unshiftWord_of_length
    (offset : Nat) (word : Vertex) (hlength : word.length = 3) :
    boundaryShiftWord offset (boundaryUnshiftWord offset word) = word := by
  rcases List.length_eq_three.mp hlength with ⟨x, y, z, rfl⟩
  exact boundaryShiftWord_unshiftWord offset x y z

theorem not_isSingleton_of_positive_proper_dimension_three
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    ¬ layer.IsSingleton := by
  intro hsingleton
  rcases hsingleton with ⟨unique, hvertices⟩
  have hlength := vertices_length_at_least_three layer hpositive hproper
    (by omega)
  rw [hvertices] at hlength
  simp at hlength

theorem isVertex_tail_shift_lower
    (h r base : Nat) (hr : base ≤ r) (hbase : 1 + h ≤ base)
    (word : Vertex)
    (hword :
      ({ capacities := [1, h, r + 1], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex word) :
    ({ capacities := [1, h, base + 1], rank := base + 1 } :
      BoundedCompositionLayer).IsVertex
        (boundaryShiftWord (r - base) word) := by
  rcases (isVertex_iff_of_three_capacities _ word 1 h (r + 1) rfl).1
      hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  change x + y + z = r + 1 at hsum
  have hoffset : r - base ≤ z := by omega
  apply (isVertex_iff_of_three_capacities _
    (boundaryShiftWord (r - base) [x, y, z])
    1 h (base + 1) rfl).2
  exact ⟨x, hx, y, hy, z - (r - base), by omega,
    by simp [boundaryShiftWord],
    show x + y + (z - (r - base)) = base + 1 by omega⟩

theorem isVertex_tail_shift_upper
    (h r base : Nat) (hr : base ≤ r) (hbase : 1 + h ≤ base)
    (word : Vertex)
    (hword :
      ({ capacities := [1, h, r + 1], rank := r } :
        BoundedCompositionLayer).IsVertex word) :
    ({ capacities := [1, h, base + 1], rank := base } :
      BoundedCompositionLayer).IsVertex
        (boundaryShiftWord (r - base) word) := by
  rcases (isVertex_iff_of_three_capacities _ word 1 h (r + 1) rfl).1
      hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  change x + y + z = r at hsum
  have hoffset : r - base ≤ z := by omega
  apply (isVertex_iff_of_three_capacities _
    (boundaryShiftWord (r - base) [x, y, z])
    1 h (base + 1) rfl).2
  exact ⟨x, hx, y, hy, z - (r - base), by omega,
    by simp [boundaryShiftWord],
    show x + y + (z - (r - base)) = base by omega⟩

theorem isVertex_tail_unshift_lower
    (h r base : Nat) (hr : base ≤ r) (word : Vertex)
    (hword :
      ({ capacities := [1, h, base + 1], rank := base + 1 } :
        BoundedCompositionLayer).IsVertex word) :
    ({ capacities := [1, h, r + 1], rank := r + 1 } :
      BoundedCompositionLayer).IsVertex
        (boundaryUnshiftWord (r - base) word) := by
  rcases (isVertex_iff_of_three_capacities _ word 1 h (base + 1) rfl).1
      hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  change x + y + z = base + 1 at hsum
  apply (isVertex_iff_of_three_capacities _
    (boundaryUnshiftWord (r - base) [x, y, z])
    1 h (r + 1) rfl).2
  exact ⟨x, hx, y, hy, z + (r - base), by omega,
    by simp [boundaryUnshiftWord],
    show x + y + (z + (r - base)) = r + 1 by omega⟩

theorem isVertex_tail_unshift_upper
    (h r base : Nat) (hr : base ≤ r) (word : Vertex)
    (hword :
      ({ capacities := [1, h, base + 1], rank := base } :
        BoundedCompositionLayer).IsVertex word) :
    ({ capacities := [1, h, r + 1], rank := r } :
      BoundedCompositionLayer).IsVertex
        (boundaryUnshiftWord (r - base) word) := by
  rcases (isVertex_iff_of_three_capacities _ word 1 h (base + 1) rfl).1
      hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  change x + y + z = base at hsum
  apply (isVertex_iff_of_three_capacities _
    (boundaryUnshiftWord (r - base) [x, y, z])
    1 h (r + 1) rfl).2
  exact ⟨x, hx, y, hy, z + (r - base), by omega,
    by simp [boundaryUnshiftWord],
    show x + y + (z + (r - base)) = r by omega⟩

theorem vertices_length_tail_upper_eq_base
    (h r base : Nat) (hr : base ≤ r) (hbase : 1 + h ≤ base) :
    ({ capacities := [1, h, r + 1], rank := r } :
      BoundedCompositionLayer).vertices.length =
    ({ capacities := [1, h, base + 1], rank := base } :
      BoundedCompositionLayer).vertices.length := by
  classical
  rw [← List.toFinset_card_of_nodup (vertices_nodup _),
    ← List.toFinset_card_of_nodup (vertices_nodup _)]
  apply Finset.card_bij
      (fun word _ => boundaryShiftWord (r - base) word)
  · intro word hword
    rw [List.mem_toFinset] at hword ⊢
    exact isVertex_tail_shift_upper h r base hr hbase word hword
  · intro first hfirst second hsecond hequal
    rw [List.mem_toFinset] at hfirst hsecond
    rcases (isVertex_iff_of_three_capacities _
      first 1 h (r + 1) rfl).1 hfirst with
      ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
    rcases (isVertex_iff_of_three_capacities _
      second 1 h (r + 1) rfl).1 hsecond with
      ⟨u, hu, v, hv, w, hw, rfl, hsum'⟩
    simp [boundaryShiftWord] at hequal ⊢
    omega
  · intro word hword
    rw [List.mem_toFinset] at hword
    refine ⟨boundaryUnshiftWord (r - base) word, ?_, ?_⟩
    · rw [List.mem_toFinset]
      exact isVertex_tail_unshift_upper h r base hr word hword
    · exact boundaryShiftWord_unshiftWord_of_length (r - base) word
        (({ capacities := [1, h, base + 1], rank := base } :
          BoundedCompositionLayer).isVertex_length word hword |>.trans
            (by simp [dimension]))

/-- Equation (6.9) on the stable `1h(r+1)` tails.  The preceding bijection
is the all-order `2 × (h+1)` strip translation, so this is not an
extrapolation from the rank-five representatives. -/
theorem boundary_tail_inclusion_exclusion_count
    (h r : Nat) (hr : 5 ≤ r) (hpositive : 1 ≤ h) (hthree : h ≤ 3) :
    (({ capacities := [1, h, r + 1], rank := r } :
        BoundedCompositionLayer).vertices.length : Rat) =
      boundaryInclusionExclusionCount 1 h (r + 1) r := by
  have hlength := vertices_length_tail_upper_eq_base h r 5 hr (by omega)
  have hmem :
      (⟨5, [1, h, 6]⟩ : BoundaryActiveForm) ∈
        boundaryActiveFormsEight := by
    interval_cases h <;> simp [boundaryActiveFormsEight]
  have hbase :=
    boundary_active_forms_inclusion_exclusion_count
      (⟨5, [1, h, 6]⟩ : BoundaryActiveForm) hmem
  change
    (({ capacities := [1, h, 6], rank := 5 } :
      BoundedCompositionLayer).vertices.length : Rat) =
      boundaryInclusionExclusionCount 1 h 6 5 at hbase
  rw [hlength, hbase]
  interval_cases h
  · have h₁ : r + 1 - 1 = r := by omega
    have h₂ : r + 1 - (r + 1) = 0 := by omega
    have h₃ : r - 1 - 1 = r - 2 := by omega
    have h₄ : r - 1 - (r + 1) = 0 := by omega
    norm_num [boundaryInclusionExclusionCount, h₁, h₂, h₃, h₄,
      Nat.cast_choose_two]
    norm_num [Nat.cast_sub (by omega : 2 ≤ r)]
    field_simp
    ring
  · have h₁ : r + 1 - 1 = r := by omega
    have h₂ : r + 1 - 2 = r - 1 := by omega
    have h₃ : r + 1 - (r + 1) = 0 := by omega
    have h₄ : r - 1 - 2 = r - 3 := by omega
    have h₅ : r - 1 - (r + 1) = 0 := by omega
    have h₆ : r - 2 - (r + 1) = 0 := by omega
    norm_num [boundaryInclusionExclusionCount, h₁, h₂, h₃, h₄, h₅, h₆,
      Nat.cast_choose_two]
    norm_num [Nat.cast_sub (by omega : 1 ≤ r),
      Nat.cast_sub (by omega : 3 ≤ r)]
    field_simp
    ring
  · have h₁ : r + 1 - 1 = r := by omega
    have h₂ : r + 1 - 3 = r - 2 := by omega
    have h₃ : r + 1 - (r + 1) = 0 := by omega
    have h₄ : r - 1 - 3 = r - 4 := by omega
    have h₅ : r - 1 - (r + 1) = 0 := by omega
    have h₆ : r - 3 - (r + 1) = 0 := by omega
    norm_num [boundaryInclusionExclusionCount, h₁, h₂, h₃, h₄, h₅, h₆,
      Nat.cast_choose_two]
    norm_num [Nat.cast_sub (by omega : 2 ≤ r),
      Nat.cast_sub (by omega : 4 ≤ r)]
    field_simp
    ring

theorem boundaryIncidenceB_unshiftWord
    (offset : Nat) (lower upper : Vertex)
    (hlength : lower.length = 3) (hupperLength : upper.length = 3)
    (hedge : boundaryIncidenceB lower upper = true) :
    boundaryIncidenceB (boundaryUnshiftWord offset lower)
      (boundaryUnshiftWord offset upper) = true := by
  rcases List.length_eq_three.mp hlength with ⟨x, y, z, rfl⟩
  rcases List.length_eq_three.mp hupperLength with ⟨u, v, w, rfl⟩
  apply (boundaryIncidenceB_shiftWord_iff offset
    (x) (y) (z + offset) (u) (v) (w + offset)
    (by omega) (by omega)).1
  simpa [boundaryUnshiftWord, boundaryShiftWord] using hedge

theorem boundaryIncidenceB_permuteWord_iff
    (view : OrderedPlanarView) (lower upper : Vertex)
    (hlower : lower.length = 3) (hupper : upper.length = 3) :
    boundaryIncidenceB (view.permuteWord lower) (view.permuteWord upper) =
        true ↔
      boundaryIncidenceB lower upper = true := by
  rcases List.length_eq_three.mp hlower with ⟨x, y, z, rfl⟩
  rcases List.length_eq_three.mp hupper with ⟨u, v, w, rfl⟩
  have incidenceThree :
      ∀ a b c d e f : Nat,
        boundaryIncidenceB [a, b, c] [d, e, f] = true ↔
          (a = d + 1 ∧ b = e ∧ c = f) ∨
          (b = e + 1 ∧ a = d ∧ c = f) ∨
          (c = f + 1 ∧ a = d ∧ b = e) := by
    intro a b c d e f
    simp only [boundaryIncidenceB, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    constructor
    · rintro ⟨changed, hchanged, hstep, hother⟩
      have hzero := hother 0 (by omega)
      have hone := hother 1 (by omega)
      have htwo := hother 2 (by omega)
      interval_cases changed <;>
        simp at hstep hzero hone htwo ⊢ <;>
        omega
    · rintro (hfirst | hsecond | hthird)
      · refine ⟨0, by omega, by simpa using hfirst.1, ?_⟩
        intro current hcurrent
        interval_cases current <;> simp <;> omega
      · refine ⟨1, by omega, by simpa using hsecond.1, ?_⟩
        intro current hcurrent
        interval_cases current <;> simp <;> omega
      · refine ⟨2, by omega, by simpa using hthird.1, ?_⟩
        intro current hcurrent
        interval_cases current <;> simp <;> omega
  cases view <;>
    simp [OrderedPlanarView.permuteWord, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate, incidenceThree, and_assoc,
      and_left_comm, and_comm, or_assoc, or_left_comm, or_comm]

theorem boundaryIncidenceB_three_iff
    (a b c d e f : Nat) :
    boundaryIncidenceB [a, b, c] [d, e, f] = true ↔
      (a = d + 1 ∧ b = e ∧ c = f) ∨
      (b = e + 1 ∧ a = d ∧ c = f) ∨
      (c = f + 1 ∧ a = d ∧ b = e) := by
  simp only [boundaryIncidenceB, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨changed, hchanged, hstep, hother⟩
    have hzero := hother 0 (by omega)
    have hone := hother 1 (by omega)
    have htwo := hother 2 (by omega)
    interval_cases changed <;>
      simp at hstep hzero hone htwo ⊢ <;>
      omega
  · rintro (hfirst | hsecond | hthird)
    · refine ⟨0, by omega, by simpa using hfirst.1, ?_⟩
      intro current hcurrent
      interval_cases current <;> simp <;> omega
    · refine ⟨1, by omega, by simpa using hsecond.1, ?_⟩
      intro current hcurrent
      interval_cases current <;> simp <;> omega
    · refine ⟨2, by omega, by simpa using hthird.1, ?_⟩
      intro current hcurrent
      interval_cases current <;> simp <;> omega

theorem boundaryIncidenceB_complement_reverse_iff
    (A B C lowerRank upperRank : Nat) (lower upper : Vertex)
    (hlower :
      ({ capacities := [A, B, C], rank := lowerRank } :
        BoundedCompositionLayer).IsVertex lower)
    (hupper :
      ({ capacities := [A, B, C], rank := upperRank } :
        BoundedCompositionLayer).IsVertex upper) :
    boundaryIncidenceB
        (({ capacities := [A, B, C], rank := upperRank } :
          BoundedCompositionLayer).complementWord upper)
        (({ capacities := [A, B, C], rank := lowerRank } :
          BoundedCompositionLayer).complementWord lower) = true ↔
      boundaryIncidenceB lower upper = true := by
  rcases (isVertex_iff_of_three_capacities _ lower A B C rfl).1 hlower with
    ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  rcases (isVertex_iff_of_three_capacities _ upper A B C rfl).1 hupper with
    ⟨u, hu, v, hv, w, hw, rfl, hsum'⟩
  simp only [complementWord]
  change boundaryIncidenceB [A - u, B - v, C - w]
      [A - x, B - y, C - z] = true ↔
    boundaryIncidenceB [x, y, z] [u, v, w] = true
  rw [boundaryIncidenceB_three_iff, boundaryIncidenceB_three_iff]
  omega

theorem boundaryFiniteTransport
    (configuration : BoundaryRejectionConfiguration)
    (hconfiguration : configuration ∈ boundaryBothPlanarConfigurations)
    (sourceLower sourceUpper : BoundedCompositionLayer)
    (restoreLower restoreUpper : Vertex → Vertex)
    (lowerRejected upperRejected : Vertex → Prop)
    (hrestoreLower : ∀ word, configuration.form.lowerLayer.IsVertex word →
      sourceLower.IsVertex (restoreLower word))
    (hrestoreUpper : ∀ word, configuration.form.upperLayer.IsVertex word →
      sourceUpper.IsVertex (restoreUpper word))
    (hincidence : ∀ lower upper,
      configuration.form.lowerLayer.IsVertex lower →
      configuration.form.upperLayer.IsVertex upper →
      boundaryIncidenceB lower upper = true →
      boundaryIncidenceB (restoreLower lower) (restoreUpper upper) = true)
    (hlowerSound : ∀ word, configuration.form.lowerLayer.IsVertex word →
      lowerRejected (restoreLower word) →
      configuration.lowerRejectedB word = true)
    (hupperSound : ∀ word, configuration.form.upperLayer.IsVertex word →
      upperRejected (restoreUpper word) →
      configuration.upperRejectedB word = true) :
    ∃ lower upper,
      sourceLower.IsVertex lower ∧ sourceUpper.IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      ¬ lowerRejected lower ∧ ¬ upperRejected upper := by
  obtain ⟨lower, upper, hedge, hlowerB, hupperB⟩ :=
    exists_literal_surviving_edge configuration hconfiguration
  have hedgeData :=
    (configuration.form.mem_incidenceEdges_iff lower upper).1 hedge
  refine ⟨restoreLower lower, restoreUpper upper,
    hrestoreLower lower hedgeData.1,
    hrestoreUpper upper hedgeData.2.1,
    hincidence lower upper hedgeData.1 hedgeData.2.1 hedgeData.2.2,
    ?_, ?_⟩
  · intro hrejected
    have := hlowerSound lower hedgeData.1 hrejected
    rw [hlowerB] at this
    contradiction
  · intro hrejected
    have := hupperSound upper hedgeData.2.1 hrejected
    rw [hupperB] at this
    contradiction

def boundaryResidualLowerRejected
    (mode : BoundaryDecisionMode) (layer : BoundedCompositionLayer)
    (terminal : Option Vertex) (interface : Vertex) : Prop :=
  ¬ layer.IsSingleton ∧
    match mode with
    | .bothPlanar | .lowerPlanar =>
        ∃ value, terminal = some value ∧
          (value = interface ∨ layer.BadStar value interface)
    | .upperPlanar => terminal = some interface

def boundaryResidualUpperRejected
    (mode : BoundaryDecisionMode) (layer : BoundedCompositionLayer)
    (terminal : Option Vertex) (interface : Vertex) : Prop :=
  ¬ layer.IsSingleton ∧
    match mode with
    | .bothPlanar | .upperPlanar =>
        ∃ value, terminal = some value ∧
          (value = interface ∨ layer.BadStar value interface)
    | .lowerPlanar => terminal = some interface

noncomputable def boundaryResidualLowerForbidden
    (mode : BoundaryDecisionMode) (layer : BoundedCompositionLayer)
    (terminal : Option Vertex) : Finset Vertex := by
  classical
  exact match mode with
  | .bothPlanar | .lowerPlanar =>
      match terminal with
      | some value => layer.boundaryPlanarForbidden value
      | none => ∅
  | .upperPlanar => layer.boundaryEqualityForbidden terminal

noncomputable def boundaryResidualUpperForbidden
    (mode : BoundaryDecisionMode) (layer : BoundedCompositionLayer)
    (terminal : Option Vertex) : Finset Vertex := by
  classical
  exact match mode with
  | .bothPlanar | .upperPlanar =>
      match terminal with
      | some value => layer.boundaryPlanarForbidden value
      | none => ∅
  | .lowerPlanar => layer.boundaryEqualityForbidden terminal

theorem mem_boundaryResidualLowerForbidden_iff
    (mode : BoundaryDecisionMode) (layer : BoundedCompositionLayer)
    (terminal : Option Vertex) (interface : Vertex)
    (hinterface : layer.IsVertex interface) :
    interface ∈ boundaryResidualLowerForbidden mode layer terminal ↔
      boundaryResidualLowerRejected mode layer terminal interface := by
  classical
  cases mode <;> cases terminal <;>
    simp [boundaryResidualLowerForbidden, boundaryResidualLowerRejected,
      mem_boundaryPlanarForbidden_iff, hinterface,
      boundaryEqualityForbidden] <;>
    by_cases hsingleton : layer.IsSingleton <;> simp [hsingleton, eq_comm]

theorem mem_boundaryResidualUpperForbidden_iff
    (mode : BoundaryDecisionMode) (layer : BoundedCompositionLayer)
    (terminal : Option Vertex) (interface : Vertex)
    (hinterface : layer.IsVertex interface) :
    interface ∈ boundaryResidualUpperForbidden mode layer terminal ↔
      boundaryResidualUpperRejected mode layer terminal interface := by
  classical
  cases mode <;> cases terminal <;>
    simp [boundaryResidualUpperForbidden, boundaryResidualUpperRejected,
      mem_boundaryPlanarForbidden_iff, hinterface,
      boundaryEqualityForbidden] <;>
    by_cases hsingleton : layer.IsSingleton <;> simp [hsingleton, eq_comm]

theorem boundaryPlanarForbidden_subset_vertices
    (layer : BoundedCompositionLayer) (terminal : Vertex)
    (hterminal : layer.IsVertex terminal) :
    layer.boundaryPlanarForbidden terminal ⊆ layer.vertices.toFinset := by
  classical
  intro word hword
  rw [List.mem_toFinset]
  by_cases hsingleton : layer.IsSingleton
  · simp [boundaryPlanarForbidden, hsingleton] at hword
  · rw [boundaryPlanarForbidden, if_neg hsingleton,
      Finset.mem_union, Finset.mem_singleton] at hword
    rcases hword with rfl | hpartner
    · exact hterminal
    · exact (badStarPartners_mem layer terminal word).1 hpartner |>.1

theorem boundaryEqualityForbidden_subset_vertices
    (layer : BoundedCompositionLayer) (terminal : Option Vertex)
    (hterminal : ∀ value ∈ terminal, layer.IsVertex value) :
    layer.boundaryEqualityForbidden terminal ⊆ layer.vertices.toFinset := by
  classical
  intro word hword
  rw [List.mem_toFinset]
  by_cases hsingleton : layer.IsSingleton
  · simp [boundaryEqualityForbidden, hsingleton] at hword
  · rw [boundaryEqualityForbidden, if_neg hsingleton] at hword
    exact hterminal word (by simpa using hword)

theorem boundaryResidualLowerForbidden_subset_vertices
    (mode : BoundaryDecisionMode) (layer : BoundedCompositionLayer)
    (terminal : Option Vertex)
    (hterminal : ∀ value ∈ terminal, layer.IsVertex value) :
    boundaryResidualLowerForbidden mode layer terminal ⊆
      layer.vertices.toFinset := by
  classical
  cases mode <;> cases terminal
  all_goals simp [boundaryResidualLowerForbidden]
  all_goals first
    | exact boundaryPlanarForbidden_subset_vertices layer _ (hterminal _ (by simp))
    | exact boundaryEqualityForbidden_subset_vertices layer _ hterminal

theorem boundaryResidualUpperForbidden_subset_vertices
    (mode : BoundaryDecisionMode) (layer : BoundedCompositionLayer)
    (terminal : Option Vertex)
    (hterminal : ∀ value ∈ terminal, layer.IsVertex value) :
    boundaryResidualUpperForbidden mode layer terminal ⊆
      layer.vertices.toFinset := by
  classical
  cases mode <;> cases terminal
  all_goals simp [boundaryResidualUpperForbidden]
  all_goals first
    | exact boundaryPlanarForbidden_subset_vertices layer _ (hterminal _ (by simp))
    | exact boundaryEqualityForbidden_subset_vertices layer _ hterminal

theorem boundaryResidualLowerForbidden_card_le
    (mode : BoundaryDecisionMode) (layer : BoundedCompositionLayer)
    (terminal : Option Vertex)
    (hpositive : layer.PositiveCapacities) (hdimension : layer.dimension = 3)
    (hterminal : ∀ value ∈ terminal, layer.IsVertex value) :
    (boundaryResidualLowerForbidden mode layer terminal).card ≤
      if mode = .upperPlanar then 1 else 4 := by
  classical
  cases mode <;> cases terminal
  all_goals simp [boundaryResidualLowerForbidden]
  all_goals first
    | exact boundaryPlanarForbidden_card_le_four layer _
        hpositive hdimension (hterminal _ (by simp))
    | exact boundaryEqualityForbidden_card_le_one layer _

theorem boundaryResidualUpperForbidden_card_le
    (mode : BoundaryDecisionMode) (layer : BoundedCompositionLayer)
    (terminal : Option Vertex)
    (hpositive : layer.PositiveCapacities) (hdimension : layer.dimension = 3)
    (hterminal : ∀ value ∈ terminal, layer.IsVertex value) :
    (boundaryResidualUpperForbidden mode layer terminal).card ≤
      if mode = .lowerPlanar then 1 else 4 := by
  classical
  cases mode <;> cases terminal
  all_goals simp [boundaryResidualUpperForbidden]
  all_goals first
    | exact boundaryPlanarForbidden_card_le_four layer _
        hpositive hdimension (hterminal _ (by simp))
    | exact boundaryEqualityForbidden_card_le_one layer _

theorem exists_residual_edge_large_below_middle
    (A B C r : Nat) (hpositiveA : 1 ≤ A)
    (hpositiveB : 1 ≤ B) (hpositiveC : 1 ≤ C)
    (hmiddle : 2 * r + 1 ≤ A + B + C)
    (mode : BoundaryDecisionMode)
    (lowerTerminal upperTerminal : Option Vertex)
    (hlowerTerminal : ∀ value ∈ lowerTerminal,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex value)
    (hupperTerminal : ∀ value ∈ upperTerminal,
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex value)
    (hlowerPlanarSome :
      mode = .bothPlanar ∨ mode = .lowerPlanar → lowerTerminal.isSome)
    (hupperPlanarSome :
      mode = .bothPlanar ∨ mode = .upperPlanar → upperTerminal.isSome)
    (hlarge : (if mode = .bothPlanar then 8 else 5) <
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).vertices.length) :
    ∃ lower upper,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex lower ∧
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      ¬ boundaryResidualLowerRejected mode
        { capacities := [A, B, C], rank := r + 1 } lowerTerminal lower ∧
      ¬ boundaryResidualUpperRejected mode
        { capacities := [A, B, C], rank := r } upperTerminal upper := by
  classical
  let lowerLayer : BoundedCompositionLayer :=
    { capacities := [A, B, C], rank := r + 1 }
  let upperLayer : BoundedCompositionLayer :=
    { capacities := [A, B, C], rank := r }
  let lowerForbidden :=
    boundaryResidualLowerForbidden mode lowerLayer lowerTerminal
  let upperForbidden :=
    boundaryResidualUpperForbidden mode upperLayer upperTerminal
  have hlowerSubset : lowerForbidden ⊆ lowerLayer.vertices.toFinset :=
    boundaryResidualLowerForbidden_subset_vertices mode lowerLayer
      lowerTerminal (by simpa [lowerLayer] using hlowerTerminal)
  have hupperSubset : upperForbidden ⊆ upperLayer.vertices.toFinset :=
    boundaryResidualUpperForbidden_subset_vertices mode upperLayer
      upperTerminal (by simpa [upperLayer] using hupperTerminal)
  have hlowerPositive : lowerLayer.PositiveCapacities := by
    intro index
    fin_cases index <;> simp [lowerLayer, capacity] <;> omega
  have hupperPositive : upperLayer.PositiveCapacities := by
    intro index
    fin_cases index <;> simp [upperLayer, capacity] <;> omega
  have hlowerCard :
      lowerForbidden.card ≤
        (if mode = .upperPlanar then 1 else 4) := by
    exact boundaryResidualLowerForbidden_card_le mode lowerLayer
      lowerTerminal hlowerPositive (by simp [lowerLayer, dimension])
      (by simpa [lowerLayer] using hlowerTerminal)
  have hupperCard :
      upperForbidden.card ≤
        (if mode = .lowerPlanar then 1 else 4) := by
    exact boundaryResidualUpperForbidden_card_le mode upperLayer
      upperTerminal hupperPositive (by simp [upperLayer, dimension])
      (by simpa [upperLayer] using hupperTerminal)
  have hcard :
      lowerForbidden.card + upperForbidden.card ≤
        (if mode = .bothPlanar then 8 else 5) := by
    rcases mode <;> simp_all <;> omega
  obtain ⟨lower, upper, hlower, hupper, hedge, hlowerAvoid,
      hupperAvoid⟩ :=
    exists_incidence_avoiding_forbidden_below_middle A B C r
      (if mode = .bothPlanar then 8 else 5) hmiddle
      lowerForbidden upperForbidden hlowerSubset hupperSubset hcard hlarge
  exact ⟨lower, upper, hlower, hupper, hedge,
    fun hrejected => hlowerAvoid
      ((mem_boundaryResidualLowerForbidden_iff mode lowerLayer lowerTerminal
        lower hlower).2 hrejected),
    fun hrejected => hupperAvoid
      ((mem_boundaryResidualUpperForbidden_iff mode upperLayer upperTerminal
        upper hupper).2 hrejected)⟩

theorem badStar_active_lower_iff
    (A B C r : Nat) (left right : Vertex)
    (hpositive :
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).PositiveCapacities)
    (hproper :
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).ProperRank)
    (hleft :
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex left)
    (hright :
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex right) :
    ({ capacities := [min A (r + 1), min B (r + 1), min C (r + 1)],
        rank := r + 1 } : BoundedCompositionLayer).BadStar left right ↔
    ({ capacities := [A, B, C], rank := r + 1 } :
      BoundedCompositionLayer).BadStar left right := by
  rcases (isVertex_iff_of_three_capacities _ left A B C rfl).1 hleft with
    ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  rcases (isVertex_iff_of_three_capacities _ right A B C rfl).1 hright with
    ⟨u, hu, v, hv, w, hw, rfl, hsum'⟩
  change x + y + z = r + 1 at hsum
  change u + v + w = r + 1 at hsum'
  have htransport := badStar_clipPlanarWord_iff
    ({ capacities := [A, B, C], rank := r + 1 } :
      BoundedCompositionLayer) [x, y, z] [u, v, w] hpositive hproper
      (by simp [dimension]) hleft hright
  rw [clipPlanar_three A B C (r + 1) (by omega),
    clipPlanarWord_three A B C (r + 1) x y z hx hy hz hsum,
    clipPlanarWord_three A B C (r + 1) u v w hu hv hw hsum'] at htransport
  exact htransport

theorem badStar_active_upper_iff
    (A B C r : Nat) (left right : Vertex)
    (hpositive :
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).PositiveCapacities)
    (hproper :
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).ProperRank)
    (hleft :
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex left)
    (hright :
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex right) :
    ({ capacities := [min A (r + 1), min B (r + 1), min C (r + 1)],
        rank := r } : BoundedCompositionLayer).BadStar left right ↔
    ({ capacities := [A, B, C], rank := r } :
      BoundedCompositionLayer).BadStar left right := by
  rcases (isVertex_iff_of_three_capacities _ left A B C rfl).1 hleft with
    ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  rcases (isVertex_iff_of_three_capacities _ right A B C rfl).1 hright with
    ⟨u, hu, v, hv, w, hw, rfl, hsum'⟩
  change x + y + z = r at hsum
  change u + v + w = r at hsum'
  let source : BoundedCompositionLayer :=
    { capacities := [A, B, C], rank := r }
  let active : BoundedCompositionLayer :=
    { capacities := [min A (r + 1), min B (r + 1), min C (r + 1)],
      rank := r }
  have hactivePositive : active.PositiveCapacities := by
    have hA : 0 < A := by
      simpa [source, capacity] using
        hpositive ⟨0, by simp [source, dimension]⟩
    have hB : 0 < B := by
      simpa [source, capacity] using
        hpositive ⟨1, by simp [source, dimension]⟩
    have hC : 0 < C := by
      simpa [source, capacity] using
        hpositive ⟨2, by simp [source, dimension]⟩
    intro index
    fin_cases index <;> simp [active, capacity] <;> omega
  have hactiveLeft : active.IsVertex [x, y, z] := by
    apply (isVertex_iff_of_three_capacities active [x, y, z]
      (min A (r + 1)) (min B (r + 1)) (min C (r + 1))
      (by simp [active])).2
    exact ⟨x, by simp; omega, y, by simp; omega, z, by simp; omega, rfl, hsum⟩
  have hactiveRight : active.IsVertex [u, v, w] := by
    apply (isVertex_iff_of_three_capacities active [u, v, w]
      (min A (r + 1)) (min B (r + 1)) (min C (r + 1))
      (by simp [active])).2
    exact ⟨u, by simp; omega, v, by simp; omega, w, by simp; omega, rfl, hsum'⟩
  have hproperSum : r < A + B + C := by
    have := hproper.2
    simp [source, totalCapacity] at this
    omega
  have hactiveProper : active.ProperRank := by
    rw [ProperRank]
    constructor
    · exact hproper.1
    · simp only [active, totalCapacity, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      by_cases hA : A ≤ r + 1 <;> by_cases hB : B ≤ r + 1 <;>
        by_cases hC : C ≤ r + 1 <;> simp [min_def, hA, hB, hC] <;>
        omega
  have hsourceTransport := badStar_clipPlanarWord_iff source
    [x, y, z] [u, v, w]
    hpositive hproper (by simp [source, dimension]) hleft hright
  have hactiveTransport := badStar_clipPlanarWord_iff active
    [x, y, z] [u, v, w]
    hactivePositive hactiveProper (by simp [active, dimension])
    hactiveLeft hactiveRight
  have hclipEq : active.clipPlanar = source.clipPlanar := by
    rw [show active.clipPlanar =
        { capacities :=
            [min (min A (r + 1)) r, min (min B (r + 1)) r,
              min (min C (r + 1)) r], rank := r } by
        exact clipPlanar_three _ _ _ _ (by omega),
      show source.clipPlanar =
        { capacities := [min A r, min B r, min C r], rank := r } by
        exact clipPlanar_three _ _ _ _ (by omega)]
    congr 1
    simp [min_assoc, min_comm, min_left_comm]
  rw [hclipEq,
    clipPlanarWord_three _ _ _ _ x y z (by simp; omega) (by simp; omega)
      (by simp; omega) hsum,
    clipPlanarWord_three _ _ _ _ u v w (by simp; omega) (by simp; omega)
      (by simp; omega) hsum'] at hactiveTransport
  rw [clipPlanarWord_three _ _ _ _ x y z hx hy hz hsum,
    clipPlanarWord_three _ _ _ _ u v w hu hv hw hsum'] at hsourceTransport
  exact hactiveTransport.symm.trans hsourceTransport

theorem boundaryPlanarRejectedB_active_lower_of_source
    (A B C r : Nat) (terminal interface : Vertex)
    (hpositive :
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).PositiveCapacities)
    (hterminal :
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex terminal)
    (hinterface :
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex interface)
    (hnonsingleton :
      ¬ ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsSingleton)
    (hrejected :
      terminal = interface ∨
        ({ capacities := [A, B, C], rank := r + 1 } :
          BoundedCompositionLayer).BadStar terminal interface) :
    boundaryPlanarRejectedB
      { capacities := [min A (r + 1), min B (r + 1), min C (r + 1)],
        rank := r + 1 } terminal interface = true := by
  let source : BoundedCompositionLayer :=
    { capacities := [A, B, C], rank := r + 1 }
  let active : BoundedCompositionLayer :=
    { capacities := [min A (r + 1), min B (r + 1), min C (r + 1)],
      rank := r + 1 }
  have hproper := properRank_of_not_isSingleton_of_isVertex source terminal
    hterminal hnonsingleton
  have hactivePositive := clipPlanar_positiveCapacities source hpositive hproper
    (by simp [source, dimension])
  have hactiveProper := clipPlanar_properRank source hpositive hproper
    (by simp [source, dimension])
  have hactiveEq : source.clipPlanar = active := by
    exact clipPlanar_three A B C (r + 1) (by
      rcases (isVertex_iff_of_three_capacities source terminal A B C
        (by simp [source])).1 hterminal with
        ⟨x, hx, y, hy, z, hz, _, hsum⟩
      change x + y + z = r + 1 at hsum
      omega)
  rw [hactiveEq] at hactivePositive hactiveProper
  have hlength : active.vertices.length ≠ 1 := by
    have := vertices_length_at_least_three active hactivePositive hactiveProper
      (by simp [active, dimension])
    omega
  rw [boundaryPlanarRejectedB, if_neg hlength]
  apply ecsCandidateB_eq_true_of_eq_or_badStar
  rcases hrejected with hequal | hbad
  · exact Or.inl hequal
  · exact Or.inr ((badStar_active_lower_iff A B C r terminal interface
      hpositive hproper hterminal hinterface).2 hbad)

theorem boundaryPlanarRejectedB_active_upper_of_source
    (A B C r : Nat) (terminal interface : Vertex)
    (hpositive :
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).PositiveCapacities)
    (hterminal :
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex terminal)
    (hinterface :
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex interface)
    (hnonsingleton :
      ¬ ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsSingleton)
    (hrejected :
      terminal = interface ∨
        ({ capacities := [A, B, C], rank := r } :
          BoundedCompositionLayer).BadStar terminal interface) :
    boundaryPlanarRejectedB
      { capacities := [min A (r + 1), min B (r + 1), min C (r + 1)],
        rank := r } terminal interface = true := by
  let source : BoundedCompositionLayer :=
    { capacities := [A, B, C], rank := r }
  let active : BoundedCompositionLayer :=
    { capacities := [min A (r + 1), min B (r + 1), min C (r + 1)],
      rank := r }
  have hproper := properRank_of_not_isSingleton_of_isVertex source terminal
    hterminal hnonsingleton
  have hactiveTerminal : active.IsVertex terminal := by
    rcases (isVertex_iff_of_three_capacities source terminal A B C
      (by simp [source])).1 hterminal with
      ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
    change x + y + z = r at hsum
    apply (isVertex_iff_of_three_capacities active [x, y, z]
      (min A (r + 1)) (min B (r + 1)) (min C (r + 1))
      (by simp [active])).2
    exact ⟨x, by simp; omega, y, by simp; omega, z, by simp; omega, rfl, hsum⟩
  have hactivePositive : active.PositiveCapacities := by
    have hA := hpositive ⟨0, by simp [source, dimension]⟩
    have hB := hpositive ⟨1, by simp [source, dimension]⟩
    have hC := hpositive ⟨2, by simp [source, dimension]⟩
    intro index
    fin_cases index <;> simp [source, active, capacity] at * <;> omega
  have hproperSum : r < A + B + C := by
    have := hproper.2
    simp [source, totalCapacity] at this
    omega
  have hactiveProper : active.ProperRank := by
    rw [ProperRank]
    constructor
    · exact hproper.1
    · simp only [active, totalCapacity, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      by_cases hA : A ≤ r + 1 <;> by_cases hB : B ≤ r + 1 <;>
        by_cases hC : C ≤ r + 1 <;>
        simp [min_def, hA, hB, hC] <;> omega
  have hlength : active.vertices.length ≠ 1 := by
    have := vertices_length_at_least_three active hactivePositive hactiveProper
      (by simp [active, dimension])
    omega
  rw [boundaryPlanarRejectedB, if_neg hlength]
  apply ecsCandidateB_eq_true_of_eq_or_badStar
  rcases hrejected with hequal | hbad
  · exact Or.inl hequal
  · exact Or.inr ((badStar_active_upper_iff A B C r terminal interface
      hpositive hproper hterminal hinterface).2 hbad)

theorem isVertex_active_lower_iff
    (A B C r : Nat) (word : Vertex) :
    ({ capacities := [A, B, C], rank := r + 1 } :
      BoundedCompositionLayer).IsVertex word ↔
    (BoundedCompositionLayer.mk
      [min A (r + 1), min B (r + 1), min C (r + 1)] (r + 1)).IsVertex word := by
  constructor
  · intro hword
    rcases (isVertex_iff_of_three_capacities _ word A B C rfl).1 hword with
      ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
    change x + y + z = r + 1 at hsum
    apply (isVertex_iff_of_three_capacities _
      [x, y, z] (min A (r + 1)) (min B (r + 1)) (min C (r + 1)) rfl).2
    exact ⟨x, by simp; omega, y, by simp; omega, z, by simp; omega,
      rfl, hsum⟩
  · intro hword
    rcases (isVertex_iff_of_three_capacities _
      word (min A (r + 1)) (min B (r + 1)) (min C (r + 1)) rfl).1 hword with
      ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
    apply (isVertex_iff_of_three_capacities _ [x, y, z] A B C rfl).2
    exact ⟨x, by omega, y, by omega, z, by omega, rfl, hsum⟩

theorem isVertex_active_upper_iff
    (A B C r : Nat) (word : Vertex) :
    ({ capacities := [A, B, C], rank := r } :
      BoundedCompositionLayer).IsVertex word ↔
    (BoundedCompositionLayer.mk
      [min A (r + 1), min B (r + 1), min C (r + 1)] r).IsVertex word := by
  constructor
  · intro hword
    rcases (isVertex_iff_of_three_capacities _ word A B C rfl).1 hword with
      ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
    change x + y + z = r at hsum
    apply (isVertex_iff_of_three_capacities _
      [x, y, z] (min A (r + 1)) (min B (r + 1)) (min C (r + 1)) rfl).2
    exact ⟨x, by simp; omega, y, by simp; omega, z, by simp; omega,
      rfl, hsum⟩
  · intro hword
    rcases (isVertex_iff_of_three_capacities _
      word (min A (r + 1)) (min B (r + 1)) (min C (r + 1)) rfl).1 hword with
      ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
    apply (isVertex_iff_of_three_capacities _ [x, y, z] A B C rfl).2
    exact ⟨x, by omega, y, by omega, z, by omega, rfl, hsum⟩

theorem vertices_length_active_lower_eq (A B C r : Nat) :
    ({ capacities := [A, B, C], rank := r + 1 } :
      BoundedCompositionLayer).vertices.length =
    (BoundedCompositionLayer.mk
      [min A (r + 1), min B (r + 1), min C (r + 1)]
      (r + 1)).vertices.length := by
  rw [← List.toFinset_card_of_nodup (vertices_nodup _),
    ← List.toFinset_card_of_nodup (vertices_nodup _)]
  congr 1
  ext word
  simpa [IsVertex] using isVertex_active_lower_iff A B C r word

theorem vertices_length_active_upper_eq (A B C r : Nat) :
    ({ capacities := [A, B, C], rank := r } :
      BoundedCompositionLayer).vertices.length =
    (BoundedCompositionLayer.mk
      [min A (r + 1), min B (r + 1), min C (r + 1)]
      r).vertices.length := by
  rw [← List.toFinset_card_of_nodup (vertices_nodup _),
    ← List.toFinset_card_of_nodup (vertices_nodup _)]
  congr 1
  ext word
  simpa [IsVertex] using isVertex_active_upper_iff A B C r word

theorem not_isSingleton_of_vertices_length_eq
    (source target : BoundedCompositionLayer)
    (hlength : source.vertices.length = target.vertices.length)
    (hsource : ¬ source.IsSingleton) :
    ¬ target.IsSingleton := by
  intro htarget
  rcases htarget with ⟨unique, hvertices⟩
  have hsourceLength : source.vertices.length = 1 := by
    rw [hlength, hvertices]
    simp
  rcases List.length_eq_one_iff.mp hsourceLength with ⟨only, honly⟩
  exact hsource ⟨only, honly⟩

theorem boundaryPlanarRejectedB_eq_true_of_eq_or_badStar
    (layer : BoundedCompositionLayer) (terminal interface : Vertex)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hrejected : terminal = interface ∨ layer.BadStar terminal interface) :
    boundaryPlanarRejectedB layer terminal interface = true := by
  have hlength : layer.vertices.length ≠ 1 := by
    have := vertices_length_at_least_three layer hpositive hproper
      (by omega)
    omega
  rw [boundaryPlanarRejectedB, if_neg hlength]
  apply ecsCandidateB_eq_true_of_eq_or_badStar
  exact hrejected

theorem badStar_tailEight_lower_of_source
    (h r : Nat) (hh : 1 ≤ h) (hhThree : h ≤ 3) (hr : 5 ≤ r)
    (left right : Vertex)
    (hleft :
      ({ capacities := [1, h, r + 1], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex left)
    (hright :
      ({ capacities := [1, h, r + 1], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex right)
    (hbad :
      ({ capacities := [1, h, r + 1], rank := r + 1 } :
        BoundedCompositionLayer).BadStar left right) :
    ({ capacities := [1, h, 6], rank := 6 } :
      BoundedCompositionLayer).BadStar
        (boundaryShiftWord (r - 5) left)
        (boundaryShiftWord (r - 5) right) := by
  let source : BoundedCompositionLayer :=
    { capacities := [1, h, r + 1], rank := r + 1 }
  let target : BoundedCompositionLayer :=
    { capacities := [1, h, 6], rank := 6 }
  have hsourcePositive : source.PositiveCapacities := by
    intro index
    fin_cases index <;> simp [source, capacity] <;> omega
  have hsourceProper : source.ProperRank := by
    simp [source, ProperRank, totalCapacity]
    omega
  have htargetPositive : target.PositiveCapacities := by
    intro index
    fin_cases index <;> simp [target, capacity] <;> omega
  have htargetProper : target.ProperRank := by
    simp [target, ProperRank, totalCapacity]
    omega
  have hleftTarget := isVertex_tail_shift_lower h r 5 (by omega)
    (by omega) left hleft
  have hrightTarget := isVertex_tail_shift_lower h r 5 (by omega)
    (by omega) right hright
  have hnormalized :=
    (badStar_normalizePlanarWord_iff source left right hsourcePositive
      hsourceProper (by simp [source, dimension]) hleft hright).2 hbad
  rcases (isVertex_iff_of_three_capacities source left 1 h (r + 1)
      (by simp [source])).1 hleft with
    ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  rcases (isVertex_iff_of_three_capacities source right 1 h (r + 1)
      (by simp [source])).1 hright with
    ⟨u, hu, v, hv, w, hw, rfl, hsum'⟩
  change x + y + z = r + 1 at hsum
  change u + v + w = r + 1 at hsum'
  rw [normalizePlanar_tail_lower_eq h r hh hhThree hr,
    normalizePlanarWord_tail_lower_eq h r x y z hh hhThree hr
      hx hy hz hsum,
    normalizePlanarWord_tail_lower_eq h r u v w hh hhThree hr
      hu hv hw hsum'] at hnormalized
  apply (badStar_normalizePlanarWord_iff target
    (boundaryShiftWord (r - 5) [x, y, z])
    (boundaryShiftWord (r - 5) [u, v, w])
    htargetPositive htargetProper (by simp [target, dimension])
    (by simpa [source, target] using hleftTarget)
    (by simpa [source, target] using hrightTarget)).1
  simpa [source, target, boundaryTailTranslateWord, boundaryShiftWord]
    using hnormalized

theorem badStar_tailEight_upper_of_source
    (h r : Nat) (hh : 1 ≤ h) (hhThree : h ≤ 3) (hr : 5 ≤ r)
    (left right : Vertex)
    (hleft :
      ({ capacities := [1, h, r + 1], rank := r } :
        BoundedCompositionLayer).IsVertex left)
    (hright :
      ({ capacities := [1, h, r + 1], rank := r } :
        BoundedCompositionLayer).IsVertex right)
    (hbad :
      ({ capacities := [1, h, r + 1], rank := r } :
        BoundedCompositionLayer).BadStar left right) :
    ({ capacities := [1, h, 6], rank := 5 } :
      BoundedCompositionLayer).BadStar
        (boundaryShiftWord (r - 5) left)
        (boundaryShiftWord (r - 5) right) := by
  let source : BoundedCompositionLayer :=
    { capacities := [1, h, r + 1], rank := r }
  let target : BoundedCompositionLayer :=
    { capacities := [1, h, 6], rank := 5 }
  have hsourcePositive : source.PositiveCapacities := by
    intro index
    fin_cases index <;> simp [source, capacity] <;> omega
  have hsourceProper : source.ProperRank := by
    simp [source, ProperRank, totalCapacity]
    omega
  have htargetPositive : target.PositiveCapacities := by
    intro index
    fin_cases index <;> simp [target, capacity] <;> omega
  have htargetProper : target.ProperRank := by
    simp [target, ProperRank, totalCapacity]
    omega
  have hleftTarget := isVertex_tail_shift_upper h r 5 (by omega)
    (by omega) left hleft
  have hrightTarget := isVertex_tail_shift_upper h r 5 (by omega)
    (by omega) right hright
  have hnormalized :=
    (badStar_normalizePlanarWord_iff source left right hsourcePositive
      hsourceProper (by simp [source, dimension]) hleft hright).2 hbad
  rcases (isVertex_iff_of_three_capacities source left 1 h (r + 1)
      (by simp [source])).1 hleft with
    ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  rcases (isVertex_iff_of_three_capacities source right 1 h (r + 1)
      (by simp [source])).1 hright with
    ⟨u, hu, v, hv, w, hw, rfl, hsum'⟩
  change x + y + z = r at hsum
  change u + v + w = r at hsum'
  rw [normalizePlanar_tail_upper_eq h r hh hhThree hr,
    normalizePlanarWord_tail_upper_eq h r x y z hh hhThree hr
      hx hy hz hsum,
    normalizePlanarWord_tail_upper_eq h r u v w hh hhThree hr
      hu hv hw hsum'] at hnormalized
  apply (badStar_normalizePlanarWord_iff target
    (boundaryShiftWord (r - 5) [x, y, z])
    (boundaryShiftWord (r - 5) [u, v, w])
    htargetPositive htargetProper (by simp [target, dimension])
    (by simpa [source, target] using hleftTarget)
    (by simpa [source, target] using hrightTarget)).1
  simpa [source, target, boundaryTailTranslateWord, boundaryShiftWord]
    using hnormalized

theorem boundaryBoth_configuration_mem
    (form : BoundaryActiveForm) (lower upper : Vertex)
    (hform : form ∈ boundaryActiveFormsEight)
    (hlower : form.lowerLayer.IsVertex lower)
    (hupper : form.upperLayer.IsVertex upper) :
    (⟨form, lower, upper⟩ :
      BoundaryRejectionConfiguration) ∈ boundaryBothPlanarConfigurations := by
  rw [boundaryBothPlanarConfigurations]
  apply List.mem_flatMap.mpr
  refine ⟨form, hform, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨lower, hlower, ?_⟩
  exact List.mem_map.mpr ⟨upper, hupper, rfl⟩

theorem exists_residual_edge_small_exact_sorted
    (A B C r : Nat) (hpositiveA : 1 ≤ A)
    (hpositiveB : 1 ≤ B) (hpositiveC : 1 ≤ C)
    (mode : BoundaryDecisionMode) (hmode : mode = .bothPlanar)
    (lowerTerminal upperTerminal : Option Vertex)
    (hlowerTerminal : ∀ value ∈ lowerTerminal,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex value)
    (hupperTerminal : ∀ value ∈ upperTerminal,
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex value)
    (hlowerPlanarSome :
      mode = .bothPlanar ∨ mode = .lowerPlanar → lowerTerminal.isSome)
    (hupperPlanarSome :
      mode = .bothPlanar ∨ mode = .upperPlanar → upperTerminal.isSome)
    (hformEight :
      (⟨r, [min A (r + 1), min B (r + 1), min C (r + 1)]⟩ :
        BoundaryActiveForm) ∈ boundaryActiveFormsEight) :
    ∃ lower upper,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex lower ∧
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      ¬ boundaryResidualLowerRejected mode
        { capacities := [A, B, C], rank := r + 1 } lowerTerminal lower ∧
      ¬ boundaryResidualUpperRejected mode
        { capacities := [A, B, C], rank := r } upperTerminal upper := by
  classical
  subst hmode
  obtain ⟨lowerValue, rfl⟩ :=
    Option.isSome_iff_exists.mp (hlowerPlanarSome (Or.inl rfl))
  obtain ⟨upperValue, rfl⟩ :=
    Option.isSome_iff_exists.mp (hupperPlanarSome (Or.inl rfl))
  let form : BoundaryActiveForm :=
    ⟨r, [min A (r + 1), min B (r + 1), min C (r + 1)]⟩
  let configuration : BoundaryRejectionConfiguration :=
    ⟨form, lowerValue, upperValue⟩
  have hconfiguration : configuration ∈ boundaryBothPlanarConfigurations := by
    have hlower := hlowerTerminal lowerValue (by simp)
    have hupper := hupperTerminal upperValue (by simp)
    have hlowerActive : form.lowerLayer.IsVertex lowerValue := by
      simpa [form, BoundaryActiveForm.lowerLayer] using
        (isVertex_active_lower_iff A B C r lowerValue).1 hlower
    have hupperActive : form.upperLayer.IsVertex upperValue := by
      simpa [form, BoundaryActiveForm.upperLayer] using
        (isVertex_active_upper_iff A B C r upperValue).1 hupper
    exact boundaryBoth_configuration_mem form lowerValue upperValue
      (by simpa [form] using hformEight) hlowerActive hupperActive
  apply boundaryFiniteTransport configuration hconfiguration
    ({ capacities := [A, B, C], rank := r + 1 } :
      BoundedCompositionLayer)
    ({ capacities := [A, B, C], rank := r } :
      BoundedCompositionLayer)
    id id
    (boundaryResidualLowerRejected .bothPlanar
      { capacities := [A, B, C], rank := r + 1 } (some lowerValue))
    (boundaryResidualUpperRejected .bothPlanar
      { capacities := [A, B, C], rank := r } (some upperValue))
  · intro word hword
    apply (isVertex_active_lower_iff A B C r word).2
    simpa [configuration, form, BoundaryActiveForm.lowerLayer] using hword
  · intro word hword
    apply (isVertex_active_upper_iff A B C r word).2
    simpa [configuration, form, BoundaryActiveForm.upperLayer] using hword
  · intro lower upper _ _ hedge
    exact hedge
  · intro word hword hrejected
    rcases hrejected with ⟨hnonsingleton, terminal, hterminalEq,
      hrejected⟩
    injection hterminalEq with hterminalEq
    subst terminal
    have hwordSource :
        ({ capacities := [A, B, C], rank := r + 1 } :
          BoundedCompositionLayer).IsVertex word :=
      (isVertex_active_lower_iff A B C r word).2
        (by simpa [configuration, form,
          BoundaryActiveForm.lowerLayer] using hword)
    have hresult :=
      boundaryPlanarRejectedB_active_lower_of_source A B C r lowerValue word
        (by
          intro index
          fin_cases index <;> simp [capacity] <;> omega)
        (hlowerTerminal lowerValue (by simp)) hwordSource
        hnonsingleton hrejected
    change boundaryPlanarRejectedB form.lowerLayer lowerValue word = true
    simpa [form, BoundaryActiveForm.lowerLayer] using hresult
  · intro word hword hrejected
    rcases hrejected with ⟨hnonsingleton, terminal, hterminalEq,
      hrejected⟩
    injection hterminalEq with hterminalEq
    subst terminal
    have hwordSource :
        ({ capacities := [A, B, C], rank := r } :
          BoundedCompositionLayer).IsVertex word :=
      (isVertex_active_upper_iff A B C r word).2
        (by simpa [configuration, form,
          BoundaryActiveForm.upperLayer] using hword)
    have hresult :=
      boundaryPlanarRejectedB_active_upper_of_source A B C r upperValue word
        (by
          intro index
          fin_cases index <;> simp [capacity] <;> omega)
        (hupperTerminal upperValue (by simp)) hwordSource
        hnonsingleton hrejected
    change boundaryPlanarRejectedB form.upperLayer upperValue word = true
    simpa [form, BoundaryActiveForm.upperLayer] using hresult

theorem boundaryResidualLowerRejected_active_of_source
    (A B C r : Nat) (hpositiveA : 1 ≤ A)
    (hpositiveB : 1 ≤ B) (hpositiveC : 1 ≤ C)
    (mode : BoundaryDecisionMode) (terminal : Option Vertex)
    (interface : Vertex)
    (hinterface :
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex interface)
    (hrejected : boundaryResidualLowerRejected mode
      { capacities := [A, B, C], rank := r + 1 } terminal interface) :
    boundaryResidualLowerRejected mode
      (BoundedCompositionLayer.mk
        [min A (r + 1), min B (r + 1), min C (r + 1)] (r + 1))
      terminal interface := by
  have hinterfaceActive :=
    (isVertex_active_lower_iff A B C r interface).1 hinterface
  rcases hrejected with ⟨hnonsingleton, hrejected⟩
  have hnonsingletonActive :
      ¬ (BoundedCompositionLayer.mk
          [min A (r + 1), min B (r + 1), min C (r + 1)]
          (r + 1)).IsSingleton :=
    not_isSingleton_of_vertices_length_eq
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer)
      (BoundedCompositionLayer.mk
        [min A (r + 1), min B (r + 1), min C (r + 1)] (r + 1))
      (vertices_length_active_lower_eq A B C r) hnonsingleton
  refine ⟨hnonsingletonActive, ?_⟩
  rcases mode with _ | _ | _
  · rcases hrejected with ⟨value, hterminal, hrejected⟩
    refine ⟨value, hterminal, ?_⟩
    rcases hrejected with hequal | hbad
    · exact Or.inl hequal
    · right
      have hterminalVertex :
          ({ capacities := [A, B, C], rank := r + 1 } :
            BoundedCompositionLayer).IsVertex value :=
        hbad.elim (fun hcorridor => hcorridor.2.1)
          (fun hsmall => hsmall.2.1)
      exact (badStar_active_lower_iff A B C r value interface
        (by
          intro index
          fin_cases index <;> simp [capacity] <;> omega)
        (properRank_of_not_isSingleton_of_isVertex _ interface
          hinterface hnonsingleton)
        hterminalVertex hinterface).2 hbad
  · rcases hrejected with ⟨value, hterminal, hrejected⟩
    refine ⟨value, hterminal, ?_⟩
    rcases hrejected with hequal | hbad
    · exact Or.inl hequal
    · right
      have hterminalVertex :
          ({ capacities := [A, B, C], rank := r + 1 } :
            BoundedCompositionLayer).IsVertex value :=
        hbad.elim (fun hcorridor => hcorridor.2.1)
          (fun hsmall => hsmall.2.1)
      exact (badStar_active_lower_iff A B C r value interface
        (by
          intro index
          fin_cases index <;> simp [capacity] <;> omega)
        (properRank_of_not_isSingleton_of_isVertex _ interface
          hinterface hnonsingleton)
        hterminalVertex hinterface).2 hbad
  · exact hrejected

theorem boundaryResidualUpperRejected_active_of_source
    (A B C r : Nat) (hpositiveA : 1 ≤ A)
    (hpositiveB : 1 ≤ B) (hpositiveC : 1 ≤ C)
    (mode : BoundaryDecisionMode) (terminal : Option Vertex)
    (interface : Vertex)
    (hinterface :
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex interface)
    (hrejected : boundaryResidualUpperRejected mode
      { capacities := [A, B, C], rank := r } terminal interface) :
    boundaryResidualUpperRejected mode
      (BoundedCompositionLayer.mk
        [min A (r + 1), min B (r + 1), min C (r + 1)] r)
      terminal interface := by
  have hinterfaceActive :=
    (isVertex_active_upper_iff A B C r interface).1 hinterface
  rcases hrejected with ⟨hnonsingleton, hrejected⟩
  have hnonsingletonActive :
      ¬ (BoundedCompositionLayer.mk
          [min A (r + 1), min B (r + 1), min C (r + 1)]
          r).IsSingleton :=
    not_isSingleton_of_vertices_length_eq
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer)
      (BoundedCompositionLayer.mk
        [min A (r + 1), min B (r + 1), min C (r + 1)] r)
      (vertices_length_active_upper_eq A B C r) hnonsingleton
  refine ⟨hnonsingletonActive, ?_⟩
  rcases mode with _ | _ | _
  · rcases hrejected with ⟨value, hterminal, hrejected⟩
    refine ⟨value, hterminal, ?_⟩
    rcases hrejected with hequal | hbad
    · exact Or.inl hequal
    · right
      have hterminalVertex :
          ({ capacities := [A, B, C], rank := r } :
            BoundedCompositionLayer).IsVertex value :=
        hbad.elim (fun hcorridor => hcorridor.2.1)
          (fun hsmall => hsmall.2.1)
      exact (badStar_active_upper_iff A B C r value interface
        (by
          intro index
          fin_cases index <;> simp [capacity] <;> omega)
        (properRank_of_not_isSingleton_of_isVertex _ interface
          hinterface hnonsingleton)
        hterminalVertex hinterface).2 hbad
  · exact hrejected
  · rcases hrejected with ⟨value, hterminal, hrejected⟩
    refine ⟨value, hterminal, ?_⟩
    rcases hrejected with hequal | hbad
    · exact Or.inl hequal
    · right
      have hterminalVertex :
          ({ capacities := [A, B, C], rank := r } :
            BoundedCompositionLayer).IsVertex value :=
        hbad.elim (fun hcorridor => hcorridor.2.1)
          (fun hsmall => hsmall.2.1)
      exact (badStar_active_upper_iff A B C r value interface
        (by
          intro index
          fin_cases index <;> simp [capacity] <;> omega)
        (properRank_of_not_isSingleton_of_isVertex _ interface
          hinterface hnonsingleton)
        hterminalVertex hinterface).2 hbad

theorem exists_residual_edge_small_tail_sorted
    (h r base : Nat) (hh : 1 ≤ h) (hr : base ≤ r)
    (hbase : 1 + h ≤ base)
    (mode : BoundaryDecisionMode) (hmode : mode = .bothPlanar)
    (lowerTerminal upperTerminal : Option Vertex)
    (hlowerTerminal : ∀ value ∈ lowerTerminal,
      ({ capacities := [1, h, r + 1], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex value)
    (hupperTerminal : ∀ value ∈ upperTerminal,
      ({ capacities := [1, h, r + 1], rank := r } :
        BoundedCompositionLayer).IsVertex value)
    (hlowerPlanarSome :
      mode = .bothPlanar ∨ mode = .lowerPlanar → lowerTerminal.isSome)
    (hupperPlanarSome :
      mode = .bothPlanar ∨ mode = .upperPlanar → upperTerminal.isSome)
    (hformEight :
      (⟨base, [1, h, base + 1]⟩ : BoundaryActiveForm) ∈
        boundaryActiveFormsEight)
    (hbadLower : ∀ left right,
      ({ capacities := [1, h, r + 1], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex left →
      ({ capacities := [1, h, r + 1], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex right →
      ({ capacities := [1, h, r + 1], rank := r + 1 } :
        BoundedCompositionLayer).BadStar left right →
      ({ capacities := [1, h, base + 1], rank := base + 1 } :
        BoundedCompositionLayer).BadStar
          (boundaryShiftWord (r - base) left)
          (boundaryShiftWord (r - base) right))
    (hbadUpper : ∀ left right,
      ({ capacities := [1, h, r + 1], rank := r } :
        BoundedCompositionLayer).IsVertex left →
      ({ capacities := [1, h, r + 1], rank := r } :
        BoundedCompositionLayer).IsVertex right →
      ({ capacities := [1, h, r + 1], rank := r } :
        BoundedCompositionLayer).BadStar left right →
      ({ capacities := [1, h, base + 1], rank := base } :
        BoundedCompositionLayer).BadStar
          (boundaryShiftWord (r - base) left)
          (boundaryShiftWord (r - base) right)) :
    ∃ lower upper,
      ({ capacities := [1, h, r + 1], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex lower ∧
      ({ capacities := [1, h, r + 1], rank := r } :
        BoundedCompositionLayer).IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      ¬ boundaryResidualLowerRejected mode
        { capacities := [1, h, r + 1], rank := r + 1 }
        lowerTerminal lower ∧
      ¬ boundaryResidualUpperRejected mode
        { capacities := [1, h, r + 1], rank := r }
        upperTerminal upper := by
  classical
  let shift : Vertex → Vertex := boundaryShiftWord (r - base)
  let unshift : Vertex → Vertex := boundaryUnshiftWord (r - base)
  have hlowerTargetTerminal : ∀ value ∈ lowerTerminal.map shift,
      ({ capacities := [1, h, base + 1], rank := base + 1 } :
        BoundedCompositionLayer).IsVertex value := by
    intro value hvalue
    rcases lowerTerminal with _ | source
    · simp at hvalue
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hvalue
      subst value
      exact isVertex_tail_shift_lower h r base hr hbase source
        (hlowerTerminal source (by simp))
  have hupperTargetTerminal : ∀ value ∈ upperTerminal.map shift,
      ({ capacities := [1, h, base + 1], rank := base } :
        BoundedCompositionLayer).IsVertex value := by
    intro value hvalue
    rcases upperTerminal with _ | source
    · simp at hvalue
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hvalue
      subst value
      exact isVertex_tail_shift_upper h r base hr hbase source
        (hupperTerminal source (by simp))
  have hlowerTargetSome :
      mode = .bothPlanar ∨ mode = .lowerPlanar →
        (lowerTerminal.map shift).isSome := by
    intro hmode
    have := hlowerPlanarSome hmode
    rcases lowerTerminal <;> simp_all
  have hupperTargetSome :
      mode = .bothPlanar ∨ mode = .upperPlanar →
        (upperTerminal.map shift).isSome := by
    intro hmode
    have := hupperPlanarSome hmode
    rcases upperTerminal <;> simp_all
  obtain ⟨lower, upper, hlower, hupper, hedge, hlowerAvoid,
      hupperAvoid⟩ :=
    exists_residual_edge_small_exact_sorted 1 h (base + 1) base
      (by omega) hh (by omega) mode hmode
      (lowerTerminal.map shift) (upperTerminal.map shift)
      hlowerTargetTerminal hupperTargetTerminal hlowerTargetSome
      hupperTargetSome
      (by
        simpa [min_eq_left (by omega : 1 ≤ base + 1),
          min_eq_left (by omega : h ≤ base + 1)] using hformEight)
  have hlowerLength :
      lower.length = 3 := by
    exact ({ capacities := [1, h, base + 1], rank := base + 1 } :
      BoundedCompositionLayer).isVertex_length lower hlower
  have hupperLength :
      upper.length = 3 := by
    exact ({ capacities := [1, h, base + 1], rank := base } :
      BoundedCompositionLayer).isVertex_length upper hupper
  have hlowerSource :
      ({ capacities := [1, h, r + 1], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex (unshift lower) :=
    isVertex_tail_unshift_lower h r base hr lower hlower
  have hupperSource :
      ({ capacities := [1, h, r + 1], rank := r } :
        BoundedCompositionLayer).IsVertex (unshift upper) :=
    isVertex_tail_unshift_upper h r base hr upper hupper
  refine ⟨unshift lower, unshift upper, hlowerSource, hupperSource,
    boundaryIncidenceB_unshiftWord (r - base) lower upper
      hlowerLength hupperLength hedge, ?_, ?_⟩
  · intro hrejected
    apply hlowerAvoid
    rcases mode with _ | _ | _
    · rcases hrejected with
        ⟨hnonsingleton, terminal, hterminal, hrejected⟩
      refine ⟨?_, boundaryShiftWord (r - base) terminal, ?_, ?_⟩
      · apply not_isSingleton_of_positive_proper_dimension_three
        · intro index
          fin_cases index <;> simp [capacity] <;> omega
        · simp [ProperRank, totalCapacity]
          omega
        · simp [dimension]
      · simpa [shift, hterminal]
      · rcases hrejected with hequal | hbad
        · left
          rw [hequal, boundaryShiftWord_unshiftWord_of_length
            (r - base) lower hlowerLength]
        · right
          simpa [shift, unshift,
            boundaryShiftWord_unshiftWord_of_length
              (r - base) lower hlowerLength] using
            hbadLower terminal (unshift lower)
              (hlowerTerminal terminal (by simpa [hterminal]))
              hlowerSource hbad
    · cases hmode
    · cases hmode
  · intro hrejected
    apply hupperAvoid
    rcases mode with _ | _ | _
    · rcases hrejected with
        ⟨hnonsingleton, terminal, hterminal, hrejected⟩
      refine ⟨?_, boundaryShiftWord (r - base) terminal, ?_, ?_⟩
      · apply not_isSingleton_of_positive_proper_dimension_three
        · intro index
          fin_cases index <;> simp [capacity] <;> omega
        · simp [ProperRank, totalCapacity]
          omega
        · simp [dimension]
      · simpa [shift, hterminal]
      · rcases hrejected with hequal | hbad
        · left
          rw [hequal, boundaryShiftWord_unshiftWord_of_length
            (r - base) upper hupperLength]
        · right
          simpa [shift, unshift,
            boundaryShiftWord_unshiftWord_of_length
              (r - base) upper hupperLength] using
            hbadUpper terminal (unshift upper)
              (hupperTerminal terminal (by simpa [hterminal]))
              hupperSource hbad
    · cases hmode
    · cases hmode

theorem boundaryEight_stable_shape
    (A B C r : Nat) (hpositive : 1 ≤ A)
    (hsorted₁ : A ≤ B) (hsorted₂ : B ≤ C)
    (hmiddle : 2 * r + 1 ≤ A + B + C) (hr : 5 ≤ r)
    (hsmall :
      (BoundedCompositionLayer.mk
        [min A (r + 1), min B (r + 1), min C (r + 1)]
        r).vertices.length ≤ 8) :
    min A (r + 1) = 1 ∧
      (min B (r + 1) = 1 ∨ min B (r + 1) = 2 ∨
        min B (r + 1) = 3) ∧
      min C (r + 1) = r + 1 := by
  let a := min A (r + 1)
  let b := min B (r + 1)
  let c := min C (r + 1)
  have ha : 1 ≤ a := by simp [a]; omega
  have hab : a ≤ b := min_le_min hsorted₁ (le_refl _)
  have hbc : b ≤ c := min_le_min hsorted₂ (le_refl _)
  have hsmall' :
      ({ capacities := [a, b, c], rank := r } :
        BoundedCompositionLayer).vertices.length ≤ 8 := by
    simpa [a, b, c] using hsmall
  have hadmissible : c = r + 1 ∨ 2 * r + 1 ≤ a + b + c := by
    by_cases hc : c = r + 1
    · exact Or.inl hc
    · right
      have hC : C = c := by simp [c, min_def] at hc ⊢; omega
      have hB : B = b := by
        have : b ≤ c := hbc
        simp [b, min_def]
        omega
      have hA : A = a := by
        have : a ≤ c := hab.trans hbc
        simp [a, min_def]
        omega
      simpa [hA, hB, hC] using hmiddle
  have haOne : a = 1 := by
    by_contra hne
    have haTwo : 2 ≤ a := by omega
    have hcFour : 4 ≤ c := by
      rcases hadmissible with htop | htotal <;> omega
    have hge :
        9 ≤ ({ capacities := [a, b, c], rank := r } :
          BoundedCompositionLayer).vertices.length := by
      rcases hadmissible with htop | htotal
      · exact boundary_vertices_length_ge_nine a b c r
          (by omega) haTwo (haTwo.trans hab) (by omega)
      · have hbase := boundary_vertices_length_ge_nine a b c 4
          (by omega) haTwo (haTwo.trans hab) hcFour
        exact hbase.trans (rank_level_vertices_length_mono a b c 4 r
          (by omega) htotal)
    omega
  have hbThree : b ≤ 3 := by
    by_contra hne
    have hbFour : 4 ≤ b := by omega
    have hcFive : 5 ≤ c := by
      rcases hadmissible with htop | htotal <;> omega
    have hge :
        10 ≤ ({ capacities := [a, b, c], rank := r } :
          BoundedCompositionLayer).vertices.length := by
      rcases hadmissible with htop | htotal
      · exact boundary_vertices_length_ge_ten a b c r hr ha hbFour
          (by omega)
      · have hbase := boundary_vertices_length_ge_ten a b c 5
          (by omega) ha hbFour hcFive
        exact hbase.trans (rank_level_vertices_length_mono a b c 5 r
          (by omega) htotal)
    omega
  have hcTop : c = r + 1 := by
    rcases hadmissible with htop | htotal
    · exact htop
    · omega
  have hbCases : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  exact ⟨by simpa [a] using haOne, by simpa [b] using hbCases,
    by simpa [c] using hcTop⟩

theorem residual_edge_of_active
    (A B C r : Nat) (hpositiveA : 1 ≤ A)
    (hpositiveB : 1 ≤ B) (hpositiveC : 1 ≤ C)
    (mode : BoundaryDecisionMode)
    (lowerTerminal upperTerminal : Option Vertex)
    (hactive :
      ∃ lower upper,
        (BoundedCompositionLayer.mk
          [min A (r + 1), min B (r + 1), min C (r + 1)]
          (r + 1)).IsVertex lower ∧
        (BoundedCompositionLayer.mk
          [min A (r + 1), min B (r + 1), min C (r + 1)]
          r).IsVertex upper ∧
        boundaryIncidenceB lower upper = true ∧
        ¬ boundaryResidualLowerRejected mode
          (BoundedCompositionLayer.mk
            [min A (r + 1), min B (r + 1), min C (r + 1)]
            (r + 1)) lowerTerminal lower ∧
        ¬ boundaryResidualUpperRejected mode
          (BoundedCompositionLayer.mk
            [min A (r + 1), min B (r + 1), min C (r + 1)]
            r) upperTerminal upper) :
    ∃ lower upper,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex lower ∧
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      ¬ boundaryResidualLowerRejected mode
        { capacities := [A, B, C], rank := r + 1 } lowerTerminal lower ∧
      ¬ boundaryResidualUpperRejected mode
        { capacities := [A, B, C], rank := r } upperTerminal upper := by
  rcases hactive with
    ⟨lower, upper, hlower, hupper, hedge, hlowerAvoid, hupperAvoid⟩
  refine ⟨lower, upper, (isVertex_active_lower_iff A B C r lower).2
    hlower, (isVertex_active_upper_iff A B C r upper).2 hupper,
    hedge, ?_, ?_⟩
  · intro hrejected
    exact hlowerAvoid (boundaryResidualLowerRejected_active_of_source
      A B C r hpositiveA hpositiveB hpositiveC mode lowerTerminal lower
      ((isVertex_active_lower_iff A B C r lower).2 hlower) hrejected)
  · intro hrejected
    exact hupperAvoid (boundaryResidualUpperRejected_active_of_source
      A B C r hpositiveA hpositiveB hpositiveC mode upperTerminal upper
      ((isVertex_active_upper_iff A B C r upper).2 hupper) hrejected)

theorem exists_residual_edge_below_middle_sorted
    (A B C r : Nat) (hpositiveA : 1 ≤ A)
    (hpositiveB : 1 ≤ B) (hpositiveC : 1 ≤ C)
    (hsorted₁ : A ≤ B) (hsorted₂ : B ≤ C)
    (hmiddle : 2 * r + 1 ≤ A + B + C)
    (mode : BoundaryDecisionMode) (hmode : mode = .bothPlanar)
    (lowerTerminal upperTerminal : Option Vertex)
    (hlowerTerminal : ∀ value ∈ lowerTerminal,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex value)
    (hupperTerminal : ∀ value ∈ upperTerminal,
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex value)
    (hlowerPlanarSome :
      mode = .bothPlanar ∨ mode = .lowerPlanar → lowerTerminal.isSome)
    (hupperPlanarSome :
      mode = .bothPlanar ∨ mode = .upperPlanar → upperTerminal.isSome) :
    ∃ lower upper,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex lower ∧
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      ¬ boundaryResidualLowerRejected mode
        { capacities := [A, B, C], rank := r + 1 } lowerTerminal lower ∧
      ¬ boundaryResidualUpperRejected mode
        { capacities := [A, B, C], rank := r } upperTerminal upper := by
  classical
  subst hmode
  by_cases hlarge :
      8 < ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).vertices.length
  · exact exists_residual_edge_large_below_middle A B C r hpositiveA
      hpositiveB hpositiveC hmiddle .bothPlanar lowerTerminal upperTerminal
      hlowerTerminal hupperTerminal hlowerPlanarSome hupperPlanarSome
      (by simpa using hlarge)
  have hsmallEight :
      (BoundedCompositionLayer.mk
        [min A (r + 1), min B (r + 1), min C (r + 1)]
        r).vertices.length ≤ 8 := by
    rw [← vertices_length_active_upper_eq A B C r]
    omega
  have hcanonical := boundaryCanonicalEightForm_mem A B C r hpositiveA
    hsorted₁ hsorted₂ hmiddle hsmallEight
  by_cases hr : 5 ≤ r
  · obtain ⟨ha, hb, hc⟩ := boundaryEight_stable_shape A B C r
      hpositiveA hsorted₁ hsorted₂ hmiddle hr hsmallEight
    rcases hb with hb | hb | hb
    all_goals
      have hlowerActive : ∀ value ∈ lowerTerminal,
          (BoundedCompositionLayer.mk
            [min A (r + 1), min B (r + 1), min C (r + 1)]
            (r + 1)).IsVertex value := by
        intro value hvalue
        exact (isVertex_active_lower_iff A B C r value).1
          (hlowerTerminal value hvalue)
      have hupperActive : ∀ value ∈ upperTerminal,
          (BoundedCompositionLayer.mk
            [min A (r + 1), min B (r + 1), min C (r + 1)]
            r).IsVertex value := by
        intro value hvalue
        exact (isVertex_active_upper_iff A B C r value).1
          (hupperTerminal value hvalue)
      have htail := exists_residual_edge_small_tail_sorted
        (min B (r + 1)) r 5 (by omega) (by omega) (by omega)
        .bothPlanar rfl lowerTerminal upperTerminal
        (by simpa [ha, hc] using hlowerActive)
        (by simpa [ha, hc] using hupperActive)
        hlowerPlanarSome hupperPlanarSome
        (by simpa [boundaryCanonicalEightForm, hr] using hcanonical)
        (by
          intro left right hleft hright hbad
          exact badStar_tailEight_lower_of_source
            (min B (r + 1)) r (by omega) (by omega) hr
            left right hleft hright hbad)
        (by
          intro left right hleft hright hbad
          exact badStar_tailEight_upper_of_source
            (min B (r + 1)) r (by omega) (by omega) hr
            left right hleft hright hbad)
      apply residual_edge_of_active A B C r hpositiveA hpositiveB
        hpositiveC .bothPlanar lowerTerminal upperTerminal
      simpa [ha, hb, hc] using htail
  · apply residual_edge_of_active A B C r hpositiveA hpositiveB
      hpositiveC .bothPlanar lowerTerminal upperTerminal
    apply exists_residual_edge_small_exact_sorted
      (min A (r + 1)) (min B (r + 1)) (min C (r + 1)) r
      (by simp; omega) (by simp; omega) (by simp; omega)
      .bothPlanar rfl lowerTerminal upperTerminal
    · intro value hvalue
      exact (isVertex_active_lower_iff A B C r value).1
        (hlowerTerminal value hvalue)
    · intro value hvalue
      exact (isVertex_active_upper_iff A B C r value).1
        (hupperTerminal value hvalue)
    · exact hlowerPlanarSome
    · exact hupperPlanarSome
    · simpa [boundaryCanonicalEightForm, hr] using hcanonical

theorem exists_residual_edge_below_middle_permuted
    (A B C X Y Z r : Nat) (view : OrderedPlanarView)
    (hcapacities : view.permuteWord [A, B, C] = [X, Y, Z])
    (hpositiveA : 1 ≤ A) (hpositiveB : 1 ≤ B) (hpositiveC : 1 ≤ C)
    (hpositiveX : 1 ≤ X) (hpositiveY : 1 ≤ Y) (hpositiveZ : 1 ≤ Z)
    (hsorted₁ : X ≤ Y) (hsorted₂ : Y ≤ Z)
    (hmiddle : 2 * r + 1 ≤ X + Y + Z)
    (mode : BoundaryDecisionMode) (hmode : mode = .bothPlanar)
    (lowerTerminal upperTerminal : Option Vertex)
    (hlowerTerminal : ∀ value ∈ lowerTerminal,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex value)
    (hupperTerminal : ∀ value ∈ upperTerminal,
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex value)
    (hlowerPlanarSome :
      mode = .bothPlanar ∨ mode = .lowerPlanar → lowerTerminal.isSome)
    (hupperPlanarSome :
      mode = .bothPlanar ∨ mode = .upperPlanar → upperTerminal.isSome) :
    ∃ lower upper,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex lower ∧
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      ¬ boundaryResidualLowerRejected mode
        { capacities := [A, B, C], rank := r + 1 } lowerTerminal lower ∧
      ¬ boundaryResidualUpperRejected mode
        { capacities := [A, B, C], rank := r } upperTerminal upper := by
  classical
  let sourceLower : BoundedCompositionLayer :=
    { capacities := [A, B, C], rank := r + 1 }
  let sourceUpper : BoundedCompositionLayer :=
    { capacities := [A, B, C], rank := r }
  let permute : Vertex → Vertex := view.permuteWord
  have hlowerPermutedTerminal : ∀ value ∈ lowerTerminal.map permute,
      ({ capacities := [X, Y, Z], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex value := by
    intro value hvalue
    rcases lowerTerminal with _ | source
    · simp at hvalue
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hvalue
      subst value
      have := isVertex_permuteWord sourceLower view source
        (by simp [sourceLower, dimension])
        (by simpa [sourceLower] using hlowerTerminal source (by simp))
      simpa [sourceLower, BoundedCompositionLayer.permute, hcapacities,
        permute] using this
  have hupperPermutedTerminal : ∀ value ∈ upperTerminal.map permute,
      ({ capacities := [X, Y, Z], rank := r } :
        BoundedCompositionLayer).IsVertex value := by
    intro value hvalue
    rcases upperTerminal with _ | source
    · simp at hvalue
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hvalue
      subst value
      have := isVertex_permuteWord sourceUpper view source
        (by simp [sourceUpper, dimension])
        (by simpa [sourceUpper] using hupperTerminal source (by simp))
      simpa [sourceUpper, BoundedCompositionLayer.permute, hcapacities,
        permute] using this
  have hlowerPermutedSome :
      mode = .bothPlanar ∨ mode = .lowerPlanar →
        (lowerTerminal.map permute).isSome := by
    intro hmode
    have := hlowerPlanarSome hmode
    rcases lowerTerminal <;> simp_all
  have hupperPermutedSome :
      mode = .bothPlanar ∨ mode = .upperPlanar →
        (upperTerminal.map permute).isSome := by
    intro hmode
    have := hupperPlanarSome hmode
    rcases upperTerminal <;> simp_all
  obtain ⟨lower, upper, hlower, hupper, hedge, hlowerAvoid, hupperAvoid⟩ :=
    exists_residual_edge_below_middle_sorted X Y Z r hpositiveX hpositiveY
      hpositiveZ hsorted₁ hsorted₂ hmiddle mode hmode
      (lowerTerminal.map permute) (upperTerminal.map permute)
      hlowerPermutedTerminal hupperPermutedTerminal hlowerPermutedSome
      hupperPermutedSome
  have hlowerPermuted :
      (sourceLower.permute view).IsVertex lower := by
    simpa [sourceLower, BoundedCompositionLayer.permute, hcapacities]
      using hlower
  have hupperPermuted :
      (sourceUpper.permute view).IsVertex upper := by
    simpa [sourceUpper, BoundedCompositionLayer.permute, hcapacities]
      using hupper
  have hlowerSource := isVertex_restoreWord sourceLower view lower
    (by simp [sourceLower, dimension]) hlowerPermuted
  have hupperSource := isVertex_restoreWord sourceUpper view upper
    (by simp [sourceUpper, dimension]) hupperPermuted
  have hlowerLength := (sourceLower.permute view).isVertex_length lower
    hlowerPermuted
  have hupperLength := (sourceUpper.permute view).isVertex_length upper
    hupperPermuted
  refine ⟨view.restoreWord lower, view.restoreWord upper,
    by simpa [sourceLower] using hlowerSource,
    by simpa [sourceUpper] using hupperSource, ?_, ?_, ?_⟩
  · apply (boundaryIncidenceB_permuteWord_iff view
      (view.restoreWord lower) (view.restoreWord upper)
      (by simp) (by simp)).1
    simpa [view.permuteWord_restoreWord lower (by simpa using hlowerLength),
      view.permuteWord_restoreWord upper (by simpa using hupperLength)]
      using hedge
  · intro hrejected
    have hlowerAvoid' :
        ¬ boundaryResidualLowerRejected mode (sourceLower.permute view)
          (lowerTerminal.map permute) lower := by
      simpa [sourceLower, BoundedCompositionLayer.permute, hcapacities]
        using hlowerAvoid
    apply hlowerAvoid'
    rcases hrejected with ⟨hnonsingleton, hrejected⟩
    have hsourceInterface :
        sourceLower.IsVertex (view.restoreWord lower) := hlowerSource
    have hsourcePositive : sourceLower.PositiveCapacities := by
      intro index
      fin_cases index <;> simp [sourceLower, capacity] <;> omega
    have hsourceProper :=
      properRank_of_not_isSingleton_of_isVertex sourceLower
        (view.restoreWord lower) hsourceInterface hnonsingleton
    have htargetNonsingleton :
        ¬ (sourceLower.permute view).IsSingleton :=
      not_isSingleton_of_positive_proper_dimension_three
        (sourceLower.permute view)
        (permute_positiveCapacities sourceLower view
          (by simp [sourceLower, dimension]) hsourcePositive)
        (permute_properRank sourceLower view
          (by simp [sourceLower, dimension]) hsourceProper)
        (by simp)
    refine ⟨htargetNonsingleton, ?_⟩
    rcases mode with _ | _ | _
    · rcases hrejected with ⟨terminal, hterminal, hrejected⟩
      refine ⟨view.permuteWord terminal, ?_, ?_⟩
      · simpa [permute, hterminal]
      · rcases hrejected with hequal | hbad
        · left
          rw [hequal, view.permuteWord_restoreWord lower
            (by simpa using hlowerLength)]
        · right
          have hterminalVertex :
              sourceLower.IsVertex terminal :=
            hbad.elim (fun hc => hc.2.1) (fun hs => hs.2.1)
          simpa [view.permuteWord_restoreWord lower
              (by simpa using hlowerLength)] using
            (badStar_permuteWord_iff sourceLower view terminal
              (view.restoreWord lower) (by simp [sourceLower, dimension])
              hterminalVertex hsourceInterface).2 hbad
    · cases hmode
    · cases hmode
  · intro hrejected
    have hupperAvoid' :
        ¬ boundaryResidualUpperRejected mode (sourceUpper.permute view)
          (upperTerminal.map permute) upper := by
      simpa [sourceUpper, BoundedCompositionLayer.permute, hcapacities]
        using hupperAvoid
    apply hupperAvoid'
    rcases hrejected with ⟨hnonsingleton, hrejected⟩
    have hsourceInterface :
        sourceUpper.IsVertex (view.restoreWord upper) := hupperSource
    have hsourcePositive : sourceUpper.PositiveCapacities := by
      intro index
      fin_cases index <;> simp [sourceUpper, capacity] <;> omega
    have hsourceProper :=
      properRank_of_not_isSingleton_of_isVertex sourceUpper
        (view.restoreWord upper) hsourceInterface hnonsingleton
    have htargetNonsingleton :
        ¬ (sourceUpper.permute view).IsSingleton :=
      not_isSingleton_of_positive_proper_dimension_three
        (sourceUpper.permute view)
        (permute_positiveCapacities sourceUpper view
          (by simp [sourceUpper, dimension]) hsourcePositive)
        (permute_properRank sourceUpper view
          (by simp [sourceUpper, dimension]) hsourceProper)
        (by simp)
    refine ⟨htargetNonsingleton, ?_⟩
    rcases mode with _ | _ | _
    · rcases hrejected with ⟨terminal, hterminal, hrejected⟩
      refine ⟨view.permuteWord terminal, ?_, ?_⟩
      · simpa [permute, hterminal]
      · rcases hrejected with hequal | hbad
        · left
          rw [hequal, view.permuteWord_restoreWord upper
            (by simpa using hupperLength)]
        · right
          have hterminalVertex :
              sourceUpper.IsVertex terminal :=
            hbad.elim (fun hc => hc.2.1) (fun hs => hs.2.1)
          simpa [view.permuteWord_restoreWord upper
              (by simpa using hupperLength)] using
            (badStar_permuteWord_iff sourceUpper view terminal
              (view.restoreWord upper) (by simp [sourceUpper, dimension])
              hterminalVertex hsourceInterface).2 hbad
    · cases hmode
    · cases hmode

theorem exists_residual_edge_below_middle
    (A B C r : Nat) (hpositiveA : 1 ≤ A)
    (hpositiveB : 1 ≤ B) (hpositiveC : 1 ≤ C)
    (hmiddle : 2 * r + 1 ≤ A + B + C)
    (mode : BoundaryDecisionMode) (hmode : mode = .bothPlanar)
    (lowerTerminal upperTerminal : Option Vertex)
    (hlowerTerminal : ∀ value ∈ lowerTerminal,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex value)
    (hupperTerminal : ∀ value ∈ upperTerminal,
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex value)
    (hlowerPlanarSome :
      mode = .bothPlanar ∨ mode = .lowerPlanar → lowerTerminal.isSome)
    (hupperPlanarSome :
      mode = .bothPlanar ∨ mode = .upperPlanar → upperTerminal.isSome) :
    ∃ lower upper,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex lower ∧
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      ¬ boundaryResidualLowerRejected mode
        { capacities := [A, B, C], rank := r + 1 } lowerTerminal lower ∧
      ¬ boundaryResidualUpperRejected mode
        { capacities := [A, B, C], rank := r } upperTerminal upper := by
  by_cases hAB : A ≤ B
  · by_cases hBC : B ≤ C
    · exact exists_residual_edge_below_middle_permuted
        A B C A B C r .view012 (by rfl)
        hpositiveA hpositiveB hpositiveC
        hpositiveA hpositiveB hpositiveC hAB hBC hmiddle mode hmode
        lowerTerminal upperTerminal hlowerTerminal hupperTerminal
        hlowerPlanarSome hupperPlanarSome
    · by_cases hAC : A ≤ C
      · exact exists_residual_edge_below_middle_permuted
          A B C A C B r .view021 (by rfl)
          hpositiveA hpositiveB hpositiveC
          hpositiveA hpositiveC hpositiveB hAC (by omega) (by omega) mode hmode
          lowerTerminal upperTerminal hlowerTerminal hupperTerminal
          hlowerPlanarSome hupperPlanarSome
      · exact exists_residual_edge_below_middle_permuted
          A B C C A B r .view201 (by rfl)
          hpositiveA hpositiveB hpositiveC
          hpositiveC hpositiveA hpositiveB (by omega) hAB (by omega) mode hmode
          lowerTerminal upperTerminal hlowerTerminal hupperTerminal
          hlowerPlanarSome hupperPlanarSome
  · by_cases hAC : A ≤ C
    · exact exists_residual_edge_below_middle_permuted
        A B C B A C r .view102 (by rfl)
        hpositiveA hpositiveB hpositiveC
        hpositiveB hpositiveA hpositiveC (by omega) hAC (by omega) mode hmode
        lowerTerminal upperTerminal hlowerTerminal hupperTerminal
        hlowerPlanarSome hupperPlanarSome
    · by_cases hBC : B ≤ C
      · exact exists_residual_edge_below_middle_permuted
          A B C B C A r .view120 (by rfl)
          hpositiveA hpositiveB hpositiveC
          hpositiveB hpositiveC hpositiveA hBC (by omega) (by omega) mode hmode
          lowerTerminal upperTerminal hlowerTerminal hupperTerminal
          hlowerPlanarSome hupperPlanarSome
      · exact exists_residual_edge_below_middle_permuted
          A B C C B A r .view210 (by rfl)
          hpositiveA hpositiveB hpositiveC
          hpositiveC hpositiveB hpositiveA (by omega) (by omega) (by omega)
          mode hmode lowerTerminal upperTerminal hlowerTerminal
          hupperTerminal hlowerPlanarSome hupperPlanarSome

def BoundaryDecisionMode.complement : BoundaryDecisionMode → BoundaryDecisionMode
  | .bothPlanar => .bothPlanar
  | .lowerPlanar => .upperPlanar
  | .upperPlanar => .lowerPlanar

/-- Global complement exchanges the two consecutive levels and the two
sides of the rejection data.  An edge for the complemented instance gives an
edge for the original one. -/
theorem exists_residual_edge_of_complement
    (A B C r : Nat) (hpositiveA : 1 ≤ A)
    (hpositiveB : 1 ≤ B) (hpositiveC : 1 ≤ C)
    (hrank : r + 1 ≤ A + B + C)
    (mode : BoundaryDecisionMode)
    (lowerTerminal upperTerminal : Option Vertex)
    (hlowerTerminal : ∀ value ∈ lowerTerminal,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex value)
    (hupperTerminal : ∀ value ∈ upperTerminal,
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex value)
    (hlowerPlanarSome :
      mode = .bothPlanar ∨ mode = .lowerPlanar → lowerTerminal.isSome)
    (hupperPlanarSome :
      mode = .bothPlanar ∨ mode = .upperPlanar → upperTerminal.isSome) 
    (hcomplement :
      ∀ complementLowerTerminal complementUpperTerminal : Option Vertex,
        (∀ value ∈ complementLowerTerminal,
          ({ capacities := [A, B, C], rank := A + B + C - r - 1 + 1 } :
            BoundedCompositionLayer).IsVertex value) →
        (∀ value ∈ complementUpperTerminal,
          ({ capacities := [A, B, C], rank := A + B + C - r - 1 } :
            BoundedCompositionLayer).IsVertex value) →
        (mode.complement = .bothPlanar ∨ mode.complement = .lowerPlanar →
          complementLowerTerminal.isSome) →
        (mode.complement = .bothPlanar ∨ mode.complement = .upperPlanar →
          complementUpperTerminal.isSome) →
        ∃ lower upper,
          ({ capacities := [A, B, C], rank := A + B + C - r - 1 + 1 } :
            BoundedCompositionLayer).IsVertex lower ∧
          ({ capacities := [A, B, C], rank := A + B + C - r - 1 } :
            BoundedCompositionLayer).IsVertex upper ∧
          boundaryIncidenceB lower upper = true ∧
          ¬ boundaryResidualLowerRejected mode.complement
            { capacities := [A, B, C], rank := A + B + C - r - 1 + 1 }
            complementLowerTerminal lower ∧
          ¬ boundaryResidualUpperRejected mode.complement
            { capacities := [A, B, C], rank := A + B + C - r - 1 }
            complementUpperTerminal upper) :
    ∃ lower upper,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex lower ∧
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      ¬ boundaryResidualLowerRejected mode
        { capacities := [A, B, C], rank := r + 1 } lowerTerminal lower ∧
      ¬ boundaryResidualUpperRejected mode
        { capacities := [A, B, C], rank := r } upperTerminal upper := by
  classical
  let sourceLower : BoundedCompositionLayer :=
    { capacities := [A, B, C], rank := r + 1 }
  let sourceUpper : BoundedCompositionLayer :=
    { capacities := [A, B, C], rank := r }
  let complementLower : Vertex → Vertex := sourceUpper.complementWord
  let complementUpper : Vertex → Vertex := sourceLower.complementWord
  let s := A + B + C - r - 1
  have hsRank : s + 1 ≤ A + B + C := by
    dsimp [s]
    omega
  have hlowerComplementTerminal :
      ∀ value ∈ upperTerminal.map complementLower,
        ({ capacities := [A, B, C], rank := s + 1 } :
          BoundedCompositionLayer).IsVertex value := by
    intro value hvalue
    rcases upperTerminal with _ | terminal
    · simp at hvalue
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hvalue
      subst value
      have hvertex := isVertex_complementWord sourceUpper terminal
        (by simp [sourceUpper, dimension])
        (by simpa [sourceUpper] using hupperTerminal terminal (by simp))
      convert hvertex using 1 <;>
        simp [sourceUpper, globalComplement, totalCapacity, complementLower, s] <;>
        omega
  have hupperComplementTerminal :
      ∀ value ∈ lowerTerminal.map complementUpper,
        ({ capacities := [A, B, C], rank := s } :
          BoundedCompositionLayer).IsVertex value := by
    intro value hvalue
    rcases lowerTerminal with _ | terminal
    · simp at hvalue
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hvalue
      subst value
      have hvertex := isVertex_complementWord sourceLower terminal
        (by simp [sourceLower, dimension])
        (by simpa [sourceLower] using hlowerTerminal terminal (by simp))
      convert hvertex using 1 <;>
        simp [sourceLower, globalComplement, totalCapacity, complementUpper, s] <;>
        omega
  have hlowerComplementSome :
      mode.complement = .bothPlanar ∨ mode.complement = .lowerPlanar →
        (upperTerminal.map complementLower).isSome := by
    intro hmode
    rcases mode <;> simp [BoundaryDecisionMode.complement] at hmode ⊢
    all_goals first
      | exact hupperPlanarSome (Or.inl rfl)
      | exact hupperPlanarSome (Or.inr rfl)
  have hupperComplementSome :
      mode.complement = .bothPlanar ∨ mode.complement = .upperPlanar →
        (lowerTerminal.map complementUpper).isSome := by
    intro hmode
    rcases mode <;> simp [BoundaryDecisionMode.complement] at hmode ⊢
    all_goals first
      | exact hlowerPlanarSome (Or.inl rfl)
      | exact hlowerPlanarSome (Or.inr rfl)
  obtain ⟨newLower, newUpper, hnewLower, hnewUpper, hnewEdge,
      hnewLowerAvoid, hnewUpperAvoid⟩ :=
    hcomplement
      (upperTerminal.map complementLower)
      (lowerTerminal.map complementUpper)
      hlowerComplementTerminal hupperComplementTerminal
      hlowerComplementSome hupperComplementSome
  have hnewLowerComplement :
      sourceUpper.globalComplement.IsVertex newLower := by
    convert hnewLower using 1 <;>
      simp [sourceUpper, globalComplement, totalCapacity, s] <;>
      omega
  have hnewUpperComplement :
      sourceLower.globalComplement.IsVertex newUpper := by
    convert hnewUpper using 1 <;>
      simp [sourceLower, globalComplement, totalCapacity, s] <;>
      omega
  let restoreLower : Vertex → Vertex :=
    sourceLower.globalComplement.complementWord
  let restoreUpper : Vertex → Vertex :=
    sourceUpper.globalComplement.complementWord
  have hrestoreLower :
      sourceLower.IsVertex (restoreLower newUpper) := by
    have hvertex := isVertex_complementWord sourceLower.globalComplement
      newUpper (by simp [sourceLower, dimension]) hnewUpperComplement
    rw [globalComplement_globalComplement sourceLower (by
      simp [sourceLower, totalCapacity]
      omega)] at hvertex
    exact hvertex
  have hrestoreUpper :
      sourceUpper.IsVertex (restoreUpper newLower) := by
    have hvertex := isVertex_complementWord sourceUpper.globalComplement
      newLower (by simp [sourceUpper, dimension]) hnewLowerComplement
    rw [globalComplement_globalComplement sourceUpper (by
      simp [sourceUpper, totalCapacity]
      omega)] at hvertex
    exact hvertex
  have hcomplementRestoreLower :
      sourceLower.complementWord (restoreLower newUpper) = newUpper := by
    have := complementWord_complementWord sourceLower.globalComplement
      newUpper (by simp [sourceLower, dimension]) hnewUpperComplement
    rw [globalComplement_globalComplement sourceLower (by
      simp [sourceLower, totalCapacity]
      omega)] at this
    exact this
  have hcomplementRestoreUpper :
      sourceUpper.complementWord (restoreUpper newLower) = newLower := by
    have := complementWord_complementWord sourceUpper.globalComplement
      newLower (by simp [sourceUpper, dimension]) hnewLowerComplement
    rw [globalComplement_globalComplement sourceUpper (by
      simp [sourceUpper, totalCapacity]
      omega)] at this
    exact this
  refine ⟨restoreLower newUpper, restoreUpper newLower,
    by simpa [sourceLower] using hrestoreLower,
    by simpa [sourceUpper] using hrestoreUpper, ?_, ?_, ?_⟩
  · apply (boundaryIncidenceB_complement_reverse_iff A B C
      (r + 1) r (restoreLower newUpper) (restoreUpper newLower)
      (by simpa [sourceLower] using hrestoreLower)
      (by simpa [sourceUpper] using hrestoreUpper)).1
    simpa [sourceLower, sourceUpper, hcomplementRestoreLower,
      hcomplementRestoreUpper] using hnewEdge
  · intro hrejected
    have hnewUpperAvoid' :
        ¬ boundaryResidualUpperRejected mode.complement
          sourceLower.globalComplement (lowerTerminal.map complementUpper)
          newUpper := by
      rw [show sourceLower.globalComplement =
          ({ capacities := [A, B, C], rank := s } :
            BoundedCompositionLayer) by
        dsimp [sourceLower, globalComplement]
        congr 1
        simp [totalCapacity, s]
        omega]
      exact hnewUpperAvoid
    apply hnewUpperAvoid'
    rcases hrejected with ⟨hnonsingleton, hrejected⟩
    have hsourcePositive : sourceLower.PositiveCapacities := by
      intro index
      fin_cases index <;> simp [sourceLower, capacity] <;> omega
    have hsourceProper :=
      properRank_of_not_isSingleton_of_isVertex sourceLower
        (restoreLower newUpper) hrestoreLower hnonsingleton
    have htargetNonsingleton :
        ¬ sourceLower.globalComplement.IsSingleton :=
      not_isSingleton_of_positive_proper_dimension_three
        sourceLower.globalComplement
        (globalComplement_positiveCapacities sourceLower hsourcePositive)
        (globalComplement_properRank sourceLower hsourceProper)
        (by simp [sourceLower, dimension])
    refine ⟨htargetNonsingleton, ?_⟩
    rcases mode with _ | _ | _
    · rcases hrejected with ⟨terminal, hterminal, hrejected⟩
      refine ⟨sourceLower.complementWord terminal, ?_, ?_⟩
      · simpa [complementUpper, hterminal]
      · rcases hrejected with hequal | hbad
        · left
          rw [hequal, hcomplementRestoreLower]
        · right
          have hterminalVertex :
              sourceLower.IsVertex terminal :=
            hbad.elim (fun hc => hc.2.1) (fun hs => hs.2.1)
          simpa [hcomplementRestoreLower] using
            (badStar_complementWord_iff sourceLower terminal
              (restoreLower newUpper) (by simp [sourceLower, dimension])
              hterminalVertex hrestoreLower).2 hbad
    · rcases hrejected with ⟨terminal, hterminal, hrejected⟩
      refine ⟨sourceLower.complementWord terminal, ?_, ?_⟩
      · simpa [complementUpper, hterminal]
      · rcases hrejected with hequal | hbad
        · left
          rw [hequal, hcomplementRestoreLower]
        · right
          have hterminalVertex :
              sourceLower.IsVertex terminal :=
            hbad.elim (fun hc => hc.2.1) (fun hs => hs.2.1)
          simpa [hcomplementRestoreLower] using
            (badStar_complementWord_iff sourceLower terminal
              (restoreLower newUpper) (by simp [sourceLower, dimension])
              hterminalVertex hrestoreLower).2 hbad
    · change lowerTerminal = some (restoreLower newUpper) at hrejected
      change lowerTerminal.map complementUpper = some newUpper
      rw [hrejected]
      simp [complementUpper, hcomplementRestoreLower]
  · intro hrejected
    have hnewLowerAvoid' :
        ¬ boundaryResidualLowerRejected mode.complement
          sourceUpper.globalComplement (upperTerminal.map complementLower)
          newLower := by
      rw [show sourceUpper.globalComplement =
          ({ capacities := [A, B, C], rank := s + 1 } :
            BoundedCompositionLayer) by
        dsimp [sourceUpper, globalComplement]
        congr 1
        simp [totalCapacity, s]
        omega]
      exact hnewLowerAvoid
    apply hnewLowerAvoid'
    rcases hrejected with ⟨hnonsingleton, hrejected⟩
    have hsourcePositive : sourceUpper.PositiveCapacities := by
      intro index
      fin_cases index <;> simp [sourceUpper, capacity] <;> omega
    have hsourceProper :=
      properRank_of_not_isSingleton_of_isVertex sourceUpper
        (restoreUpper newLower) hrestoreUpper hnonsingleton
    have htargetNonsingleton :
        ¬ sourceUpper.globalComplement.IsSingleton :=
      not_isSingleton_of_positive_proper_dimension_three
        sourceUpper.globalComplement
        (globalComplement_positiveCapacities sourceUpper hsourcePositive)
        (globalComplement_properRank sourceUpper hsourceProper)
        (by simp [sourceUpper, dimension])
    refine ⟨htargetNonsingleton, ?_⟩
    rcases mode with _ | _ | _
    · rcases hrejected with ⟨terminal, hterminal, hrejected⟩
      refine ⟨sourceUpper.complementWord terminal, ?_, ?_⟩
      · simpa [complementLower, hterminal]
      · rcases hrejected with hequal | hbad
        · left
          rw [hequal, hcomplementRestoreUpper]
        · right
          have hterminalVertex :
              sourceUpper.IsVertex terminal :=
            hbad.elim (fun hc => hc.2.1) (fun hs => hs.2.1)
          simpa [hcomplementRestoreUpper] using
            (badStar_complementWord_iff sourceUpper terminal
              (restoreUpper newLower) (by simp [sourceUpper, dimension])
              hterminalVertex hrestoreUpper).2 hbad
    · change upperTerminal = some (restoreUpper newLower) at hrejected
      change upperTerminal.map complementLower = some newLower
      rw [hrejected]
      simp [complementLower, hcomplementRestoreUpper]
    · rcases hrejected with ⟨terminal, hterminal, hrejected⟩
      refine ⟨sourceUpper.complementWord terminal, ?_, ?_⟩
      · simpa [complementLower, hterminal]
      · rcases hrejected with hequal | hbad
        · left
          rw [hequal, hcomplementRestoreUpper]
        · right
          have hterminalVertex :
              sourceUpper.IsVertex terminal :=
            hbad.elim (fun hc => hc.2.1) (fun hs => hs.2.1)
          simpa [hcomplementRestoreUpper] using
            (badStar_complementWord_iff sourceUpper terminal
              (restoreUpper newLower) (by simp [sourceUpper, dimension])
              hterminalVertex hrestoreUpper).2 hbad

theorem exists_residual_edge
    (A B C r : Nat) (hpositiveA : 1 ≤ A)
    (hpositiveB : 1 ≤ B) (hpositiveC : 1 ≤ C)
    (hrank : r + 1 ≤ A + B + C)
    (mode : BoundaryDecisionMode) (hmode : mode = .bothPlanar)
    (lowerTerminal upperTerminal : Option Vertex)
    (hlowerTerminal : ∀ value ∈ lowerTerminal,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex value)
    (hupperTerminal : ∀ value ∈ upperTerminal,
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex value)
    (hlowerPlanarSome :
      mode = .bothPlanar ∨ mode = .lowerPlanar → lowerTerminal.isSome)
    (hupperPlanarSome :
      mode = .bothPlanar ∨ mode = .upperPlanar → upperTerminal.isSome) :
    ∃ lower upper,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex lower ∧
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      ¬ boundaryResidualLowerRejected mode
        { capacities := [A, B, C], rank := r + 1 } lowerTerminal lower ∧
      ¬ boundaryResidualUpperRejected mode
        { capacities := [A, B, C], rank := r } upperTerminal upper := by
  by_cases hmiddle : 2 * r + 1 ≤ A + B + C
  · exact exists_residual_edge_below_middle A B C r hpositiveA hpositiveB
      hpositiveC hmiddle mode hmode lowerTerminal upperTerminal
      hlowerTerminal hupperTerminal hlowerPlanarSome hupperPlanarSome
  · exact exists_residual_edge_of_complement A B C r hpositiveA hpositiveB
      hpositiveC hrank mode lowerTerminal upperTerminal hlowerTerminal
      hupperTerminal hlowerPlanarSome hupperPlanarSome
      fun complementLowerTerminal complementUpperTerminal hlower hupper
          hlowerSome hupperSome =>
        exists_residual_edge_below_middle A B C (A + B + C - r - 1)
          hpositiveA hpositiveB hpositiveC (by omega) mode.complement
          (by subst hmode; rfl)
          complementLowerTerminal complementUpperTerminal hlower hupper
          hlowerSome hupperSome

/-! ## The one-planar modes: a structural proof

When the cut bin has capacity at least two, exactly one half is planar.  Its
terminal has two unblocked partners (its neighbours on a Hamilton cycle), two
distinct interface words have distinct incidence partners unless the far
level is a single vertex, and the four-bin half rejects only its own
terminal.  No finite decision is used. -/

/-- Removing one unit from a positive coordinate of a three-coordinate
vertex gives an incident vertex one rank lower. -/
theorem residual_lower_cover_spec (A B C r x0 x1 x2 : Nat)
    (h0 : x0 ≤ A) (h1 : x1 ≤ B) (h2 : x2 ≤ C)
    (hsum : x0 + x1 + x2 = r + 1) :
    (0 < x0 →
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex [x0 - 1, x1, x2] ∧
      boundaryIncidenceB [x0, x1, x2] [x0 - 1, x1, x2] = true) ∧
    (0 < x1 →
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex [x0, x1 - 1, x2] ∧
      boundaryIncidenceB [x0, x1, x2] [x0, x1 - 1, x2] = true) ∧
    (0 < x2 →
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex [x0, x1, x2 - 1] ∧
      boundaryIncidenceB [x0, x1, x2] [x0, x1, x2 - 1] = true) := by
  refine ⟨fun hpositive => ⟨?_, ?_⟩, fun hpositive => ⟨?_, ?_⟩,
    fun hpositive => ⟨?_, ?_⟩⟩
  · apply (isVertex_iff_of_three_capacities _ _ A B C rfl).2
    exact ⟨x0 - 1, by omega, x1, h1, x2, h2, rfl, by
      change x0 - 1 + x1 + x2 = r
      omega⟩
  · simp only [boundaryIncidenceB, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨0, by omega, by simp; omega, ?_⟩
    intro index hindex
    interval_cases index <;> simp
  · apply (isVertex_iff_of_three_capacities _ _ A B C rfl).2
    exact ⟨x0, h0, x1 - 1, by omega, x2, h2, rfl, by
      change x0 + (x1 - 1) + x2 = r
      omega⟩
  · simp only [boundaryIncidenceB, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨1, by omega, by simp; omega, ?_⟩
    intro index hindex
    interval_cases index <;> simp
  · apply (isVertex_iff_of_three_capacities _ _ A B C rfl).2
    exact ⟨x0, h0, x1, h1, x2 - 1, by omega, rfl, by
      change x0 + x1 + (x2 - 1) = r
      omega⟩
  · simp only [boundaryIncidenceB, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨2, by omega, by simp; omega, ?_⟩
    intro index hindex
    interval_cases index <;> simp

/-- Two distinct vertices of rank `r + 1` have incidence partners of rank
`r` which are distinct, unless `r = 0` and the lower level is a single
vertex. -/
theorem exists_distinct_residual_incidences (A B C r : Nat) (x y : Vertex)
    (hx : ({ capacities := [A, B, C], rank := r + 1 } :
      BoundedCompositionLayer).IsVertex x)
    (hy : ({ capacities := [A, B, C], rank := r + 1 } :
      BoundedCompositionLayer).IsVertex y)
    (hxy : x ≠ y) :
    ∃ p q,
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex p ∧
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex q ∧
      boundaryIncidenceB x p = true ∧ boundaryIncidenceB y q = true ∧
      (r = 0 ∨ p ≠ q) := by
  obtain ⟨x0, hx0, x1, hx1, x2, hx2, rfl, hxsum⟩ :=
    (isVertex_iff_of_three_capacities _ _ A B C rfl).1 hx
  obtain ⟨y0, hy0, y1, hy1, y2, hy2, rfl, hysum⟩ :=
    (isVertex_iff_of_three_capacities _ _ A B C rfl).1 hy
  change x0 + x1 + x2 = r + 1 at hxsum
  change y0 + y1 + y2 = r + 1 at hysum
  have hX := residual_lower_cover_spec A B C r x0 x1 x2 hx0 hx1 hx2 hxsum
  have hY := residual_lower_cover_spec A B C r y0 y1 y2 hy0 hy1 hy2 hysum
  have hne : ¬ (x0 = y0 ∧ x1 = y1 ∧ x2 = y2) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact hxy rfl
  obtain ⟨hX0, hX1, hX2⟩ := hX
  obtain ⟨hY0, hY1, hY2⟩ := hY
  by_cases a0 : x0 = 0 <;> by_cases a1 : x1 = 0 <;> by_cases a2 : x2 = 0 <;>
    by_cases b0 : y0 = 0 <;> by_cases b1 : y1 = 0 <;> by_cases b2 : y2 = 0 <;>
    first
    | (exfalso; omega)
    | exact ⟨_, _, (hX0 (by omega)).1, (hY0 (by omega)).1,
        (hX0 (by omega)).2, (hY0 (by omega)).2, by
          by_cases hr : r = 0
          · exact Or.inl hr
          · right; intro h; simp only [List.cons.injEq, and_true] at h; omega⟩
    | exact ⟨_, _, (hX1 (by omega)).1, (hY1 (by omega)).1,
        (hX1 (by omega)).2, (hY1 (by omega)).2, by
          by_cases hr : r = 0
          · exact Or.inl hr
          · right; intro h; simp only [List.cons.injEq, and_true] at h; omega⟩
    | exact ⟨_, _, (hX2 (by omega)).1, (hY2 (by omega)).1,
        (hX2 (by omega)).2, (hY2 (by omega)).2, by
          by_cases hr : r = 0
          · exact Or.inl hr
          · right; intro h; simp only [List.cons.injEq, and_true] at h; omega⟩
    | exact ⟨_, _, (hX0 (by omega)).1, (hY1 (by omega)).1,
        (hX0 (by omega)).2, (hY1 (by omega)).2, by
          by_cases hr : r = 0
          · exact Or.inl hr
          · right; intro h; simp only [List.cons.injEq, and_true] at h; omega⟩
    | exact ⟨_, _, (hX0 (by omega)).1, (hY2 (by omega)).1,
        (hX0 (by omega)).2, (hY2 (by omega)).2, by
          by_cases hr : r = 0
          · exact Or.inl hr
          · right; intro h; simp only [List.cons.injEq, and_true] at h; omega⟩
    | exact ⟨_, _, (hX1 (by omega)).1, (hY0 (by omega)).1,
        (hX1 (by omega)).2, (hY0 (by omega)).2, by
          by_cases hr : r = 0
          · exact Or.inl hr
          · right; intro h; simp only [List.cons.injEq, and_true] at h; omega⟩
    | exact ⟨_, _, (hX1 (by omega)).1, (hY2 (by omega)).1,
        (hX1 (by omega)).2, (hY2 (by omega)).2, by
          by_cases hr : r = 0
          · exact Or.inl hr
          · right; intro h; simp only [List.cons.injEq, and_true] at h; omega⟩
    | exact ⟨_, _, (hX2 (by omega)).1, (hY0 (by omega)).1,
        (hX2 (by omega)).2, (hY0 (by omega)).2, by
          by_cases hr : r = 0
          · exact Or.inl hr
          · right; intro h; simp only [List.cons.injEq, and_true] at h; omega⟩
    | exact ⟨_, _, (hX2 (by omega)).1, (hY1 (by omega)).1,
        (hX2 (by omega)).2, (hY1 (by omega)).2, by
          by_cases hr : r = 0
          · exact Or.inl hr
          · right; intro h; simp only [List.cons.injEq, and_true] at h; omega⟩

/-- The lower-planar mode, for every rank: the planar level `r + 1` carries
the terminal and its `BadStar` rejections, the level `r` only an equality. -/
theorem exists_residual_edge_lowerPlanar
    (hplanar : PlanarCharacterizationStatement)
    (A B C r : Nat) (hpositiveA : 1 ≤ A)
    (hpositiveB : 1 ≤ B) (hpositiveC : 1 ≤ C)
    (hrank : r + 1 ≤ A + B + C)
    (lowerTerminal upperTerminal : Option Vertex)
    (hlowerTerminal : ∀ value ∈ lowerTerminal,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex value)
    (hlowerSome : lowerTerminal.isSome) :
    ∃ lower upper,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex lower ∧
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      ¬ boundaryResidualLowerRejected .lowerPlanar
        { capacities := [A, B, C], rank := r + 1 } lowerTerminal lower ∧
      ¬ boundaryResidualUpperRejected .lowerPlanar
        { capacities := [A, B, C], rank := r } upperTerminal upper := by
  obtain ⟨terminal, rfl⟩ := Option.isSome_iff_exists.mp hlowerSome
  have hterminal := hlowerTerminal terminal rfl
  by_cases htop : r + 1 = A + B + C
  · have hsingleton :
        ({ capacities := [A, B, C], rank := r + 1 } :
          BoundedCompositionLayer).IsSingleton := by
      apply isSingleton_of_rank_eq_totalCapacity
      simp [totalCapacity]
      omega
    obtain ⟨hfirstCover, hsecondCover, -⟩ :=
      residual_lower_cover_spec A B C r A B C le_rfl le_rfl le_rfl (by omega)
    have hvertex :
        ({ capacities := [A, B, C], rank := r + 1 } :
          BoundedCompositionLayer).IsVertex [A, B, C] :=
      (isVertex_iff_of_three_capacities _ _ A B C rfl).2
        ⟨A, le_rfl, B, le_rfl, C, le_rfl, rfl, by
          change A + B + C = r + 1
          omega⟩
    by_cases hfirst : upperTerminal = some [A - 1, B, C]
    · refine ⟨[A, B, C], [A, B - 1, C], hvertex,
        (hsecondCover (by omega)).1, (hsecondCover (by omega)).2,
        fun hrejected => hrejected.1 hsingleton, ?_⟩
      rintro ⟨-, hequal⟩
      change upperTerminal = some [A, B - 1, C] at hequal
      rw [hfirst] at hequal
      simp only [Option.some.injEq, List.cons.injEq, and_true] at hequal
      omega
    · exact ⟨[A, B, C], [A - 1, B, C], hvertex,
        (hfirstCover (by omega)).1, (hfirstCover (by omega)).2,
        fun hrejected => hrejected.1 hsingleton,
        fun hrejected => hfirst hrejected.2⟩
  · have hpositive :
        ({ capacities := [A, B, C], rank := r + 1 } :
          BoundedCompositionLayer).PositiveCapacities := by
      intro index
      fin_cases index <;> simp [capacity] <;> omega
    have hproper :
        ({ capacities := [A, B, C], rank := r + 1 } :
          BoundedCompositionLayer).ProperRank := by
      rw [ProperRank]
      constructor
      · simp
      · simp [totalCapacity]
        omega
    obtain ⟨x, y, hx, hy, hxTerminal, hyTerminal, hxy, hxBad, hyBad⟩ :=
      exists_two_unblocked_partners hplanar _ hpositive hproper rfl
        terminal hterminal
    obtain ⟨p, q, hp, hq, hxp, hyq, hpq⟩ :=
      exists_distinct_residual_incidences A B C r x y hx hy hxy
    have hlowerAccepted : ∀ interface : Vertex,
        interface ≠ terminal →
        ¬ ({ capacities := [A, B, C], rank := r + 1 } :
          BoundedCompositionLayer).BadStar terminal interface →
        ¬ boundaryResidualLowerRejected .lowerPlanar
          { capacities := [A, B, C], rank := r + 1 } (some terminal)
          interface := by
      rintro interface hne hnotBad ⟨-, value, hvalue, hrejected⟩
      cases hvalue
      rcases hrejected with hequal | hbad
      · exact hne hequal.symm
      · exact hnotBad hbad
    by_cases hrejected :
        boundaryResidualUpperRejected .lowerPlanar
          { capacities := [A, B, C], rank := r } upperTerminal p
    · refine ⟨y, q, hy, hq, hyq, hlowerAccepted y hyTerminal hyBad, ?_⟩
      rintro ⟨-, hqEqual⟩
      obtain ⟨hnonsingleton, hpEqual⟩ := hrejected
      rcases hpq with hzero | hpq
      · exact hnonsingleton (isSingleton_of_rank_eq_zero _ hzero)
      · change upperTerminal = some p at hpEqual
        change upperTerminal = some q at hqEqual
        rw [hpEqual] at hqEqual
        exact hpq (Option.some.inj hqEqual)
    · exact ⟨x, p, hx, hp, hxp, hlowerAccepted x hxTerminal hxBad, hrejected⟩

/-- The upper-planar mode is the global complement of the lower-planar one. -/
theorem exists_residual_edge_upperPlanar
    (hplanar : PlanarCharacterizationStatement)
    (A B C r : Nat) (hpositiveA : 1 ≤ A)
    (hpositiveB : 1 ≤ B) (hpositiveC : 1 ≤ C)
    (hrank : r + 1 ≤ A + B + C)
    (lowerTerminal upperTerminal : Option Vertex)
    (hlowerTerminal : ∀ value ∈ lowerTerminal,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex value)
    (hupperTerminal : ∀ value ∈ upperTerminal,
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex value)
    (hupperSome : upperTerminal.isSome) :
    ∃ lower upper,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex lower ∧
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex upper ∧
      boundaryIncidenceB lower upper = true ∧
      ¬ boundaryResidualLowerRejected .upperPlanar
        { capacities := [A, B, C], rank := r + 1 } lowerTerminal lower ∧
      ¬ boundaryResidualUpperRejected .upperPlanar
        { capacities := [A, B, C], rank := r } upperTerminal upper :=
  exists_residual_edge_of_complement A B C r hpositiveA hpositiveB
    hpositiveC hrank .upperPlanar lowerTerminal upperTerminal hlowerTerminal
    hupperTerminal (fun hmode => by simp at hmode) (fun _ => hupperSome)
    fun complementLowerTerminal complementUpperTerminal hlower _
        hlowerSome _ =>
      exists_residual_edge_lowerPlanar hplanar A B C (A + B + C - r - 1)
        hpositiveA hpositiveB hpositiveC (by omega)
        complementLowerTerminal complementUpperTerminal hlower
        (hlowerSome (Or.inr rfl))

/-- The residual edge-existence statement consumed by the parent-level
transport, restricted to the modes satisfying `admissible`. -/
def BoundaryResidualEdgeStatement
    (admissible : BoundaryDecisionMode → Prop) : Prop :=
  ∀ A B C r : Nat, 1 ≤ A → 1 ≤ B → 1 ≤ C → r + 1 ≤ A + B + C →
    ∀ mode : BoundaryDecisionMode, admissible mode →
    ∀ lowerTerminal upperTerminal : Option Vertex,
      (∀ value ∈ lowerTerminal,
        ({ capacities := [A, B, C], rank := r + 1 } :
          BoundedCompositionLayer).IsVertex value) →
      (∀ value ∈ upperTerminal,
        ({ capacities := [A, B, C], rank := r } :
          BoundedCompositionLayer).IsVertex value) →
      (mode = .bothPlanar ∨ mode = .lowerPlanar → lowerTerminal.isSome) →
      (mode = .bothPlanar ∨ mode = .upperPlanar → upperTerminal.isSome) →
      ∃ lower upper,
        ({ capacities := [A, B, C], rank := r + 1 } :
          BoundedCompositionLayer).IsVertex lower ∧
        ({ capacities := [A, B, C], rank := r } :
          BoundedCompositionLayer).IsVertex upper ∧
        boundaryIncidenceB lower upper = true ∧
        ¬ boundaryResidualLowerRejected mode
          { capacities := [A, B, C], rank := r + 1 } lowerTerminal lower ∧
        ¬ boundaryResidualUpperRejected mode
          { capacities := [A, B, C], rank := r } upperTerminal upper

/-- The one-planar modes satisfy the residual statement structurally. -/
theorem boundaryResidualEdge_onePlanar
    (hplanar : PlanarCharacterizationStatement) :
    BoundaryResidualEdgeStatement fun mode => mode ≠ .bothPlanar := by
  intro A B C r hpositiveA hpositiveB hpositiveC hrank mode hmode
    lowerTerminal upperTerminal hlowerTerminal hupperTerminal
    hlowerPlanarSome hupperPlanarSome
  rcases mode with _ | _ | _
  · exact (hmode rfl).elim
  · exact exists_residual_edge_lowerPlanar hplanar A B C r hpositiveA
      hpositiveB hpositiveC hrank lowerTerminal upperTerminal hlowerTerminal
      (hlowerPlanarSome (Or.inr rfl))
  · exact exists_residual_edge_upperPlanar hplanar A B C r hpositiveA
      hpositiveB hpositiveC hrank lowerTerminal upperTerminal hlowerTerminal
      hupperTerminal (hupperPlanarSome (Or.inr rfl))

theorem isVertex_deleteCoordinateWord_at_rank
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (word : Vertex) (hword : layer.IsVertex word) (value : Nat)
    (hcoordinate : layer.coordinate word pivot = value) :
    (BoundedCompositionLayer.mk
      (deleteCoordinateLayer layer hdimension pivot).capacities
      (layer.rank - value)).IsVertex
      (deleteCoordinateWord layer hdimension pivot word) := by
  rw [isVertex_iff_forall₂]
  constructor
  · rw [List.forall₂_iff_get]
    constructor
    · simp [deleteCoordinateWord, deleteCoordinateLayer]
    · intro index hwordIndex hcapacityIndex
      let current : Fin n := ⟨index, by
        simpa [deleteCoordinateWord] using hwordIndex⟩
      have hbound := coordinate_le_capacity_of_isVertex layer word
        ⟨(pivot.succAbove current).1, by
          have := (pivot.succAbove current).isLt
          simpa [← hdimension, layer.isVertex_length word hword] using this⟩
        hword
      simpa [deleteCoordinateWord, deleteCoordinateLayer,
        BoundedCompositionLayer.coordinate, capacity] using hbound
  · have hsum := sum_deleteCoordinateWord_add layer hdimension pivot word
      ((layer.isVertex_length word hword).trans hdimension)
    have hwordSum := (layer.isVertex_iff_forall₂ word).mp hword |>.2
    rw [hcoordinate, hwordSum] at hsum
    change (deleteCoordinateWord layer hdimension pivot word).sum =
      layer.rank - value
    omega

theorem crossingEdge_of_residual_incidence
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (cutValue : Nat) (hcut : cutValue < layer.capacity pivot)
    (hcutRank : cutValue < layer.rank)
    (lower upper : Vertex)
    (hlower :
      (BoundedCompositionLayer.mk
        (deleteCoordinateLayer layer hdimension pivot).capacities
        (layer.rank - cutValue)).IsVertex lower)
    (hupper :
      (BoundedCompositionLayer.mk
        (deleteCoordinateLayer layer hdimension pivot).capacities
        (layer.rank - cutValue - 1)).IsVertex upper)
    (hn : n = 3) (hedge : boundaryIncidenceB lower upper = true) :
    let lowerParent :=
      insertCoordinateWord layer hdimension pivot cutValue lower
    let upperParent :=
      insertCoordinateWord layer hdimension pivot (cutValue + 1) upper
    layer.IsVertex lowerParent ∧ layer.IsVertex upperParent ∧
      layer.Adjacent lowerParent upperParent ∧
      layer.coordinate lowerParent pivot = cutValue ∧
      layer.coordinate upperParent pivot = cutValue + 1 := by
  subst n
  have hlowerData :=
    (isVertex_iff_forall₂
      (BoundedCompositionLayer.mk
        (deleteCoordinateLayer layer hdimension pivot).capacities
        (layer.rank - cutValue))
      lower).mp hlower
  have hupperData :=
    (isVertex_iff_forall₂
      (BoundedCompositionLayer.mk
        (deleteCoordinateLayer layer hdimension pivot).capacities
        (layer.rank - cutValue - 1))
      upper).mp hupper
  have hcutLe : cutValue ≤ layer.capacity pivot := by omega
  have hcutSuccLe : cutValue + 1 ≤ layer.capacity pivot := by omega
  have hlowerParent := isVertex_insertCoordinateWord layer hdimension pivot
    cutValue lower hcutLe hlowerData.1 (by
      change cutValue + lower.sum = layer.rank
      have hlowerSum : lower.sum = layer.rank - cutValue := by
        simpa using hlowerData.2
      rw [hlowerSum]
      omega)
  have hupperParent := isVertex_insertCoordinateWord layer hdimension pivot
    (cutValue + 1) upper hcutSuccLe hupperData.1 (by
      change cutValue + 1 + upper.sum = layer.rank
      have hupperSum : upper.sum = layer.rank - cutValue - 1 := by
        simpa using hupperData.2
      rw [hupperSum]
      omega)
  simp only [boundaryIncidenceB, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    at hedge
  rcases hedge with ⟨changed, hchanged, hstep, hother⟩
  let donor : Fin 3 := ⟨changed, hchanged⟩
  have htransfer := unitTransfer_insertCoordinateWord layer hdimension pivot
    cutValue lower upper donor
    (by
      change lower.getD donor.1 0 = upper.getD donor.1 0 + 1
      simpa [donor] using hstep)
    (by
      intro current hne
      have h := hother current (by simpa using current.isLt)
      rcases h with hequal | hequal
      · exact False.elim (hne (Fin.ext hequal))
      · simpa [BoundedCompositionLayer.coordinate] using hequal)
  exact ⟨hlowerParent, hupperParent,
    ⟨hlowerParent, hupperParent, Or.inl htransfer⟩,
    coordinate_insertCoordinateWord_same layer hdimension pivot cutValue lower,
    coordinate_insertCoordinateWord_same layer hdimension pivot
      (cutValue + 1) upper⟩

theorem deleteCoordinateLayer_lowerLayer_eq
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 4)
    (cut : LayerCut layer) :
    let pivot : Fin 4 := ⟨cut.coordinate, by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension⟩
    deleteCoordinateLayer cut.lowerLayer
        (cut.lowerLayer_dimension.trans hdimension) pivot =
      { capacities := (deleteCoordinateLayer layer hdimension pivot).capacities,
        rank := layer.rank } := by
  rcases layer with ⟨capacities, rank⟩
  change capacities.length = 4 at hdimension
  rcases List.length_eq_four.mp hdimension with ⟨a, b, c, d, rfl⟩
  rcases cut with ⟨coordinate, hcoordinate, cutValue, hcut⟩
  norm_num [dimension] at hcoordinate
  interval_cases coordinate <;>
    simp [deleteCoordinateLayer, LayerCut.lowerLayer, replaceAt,
      BoundedCompositionLayer.capacity, dimension, Fin.succAbove]

theorem deleteCoordinateLayer_upperLayer_eq
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 4)
    (cut : LayerCut layer) :
    let pivot : Fin 4 := ⟨cut.coordinate, by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension⟩
    deleteCoordinateLayer cut.upperLayer
        (cut.upperLayer_dimension.trans hdimension) pivot =
      { capacities := (deleteCoordinateLayer layer hdimension pivot).capacities,
        rank := layer.rank - cut.cut - 1 } := by
  rcases layer with ⟨capacities, rank⟩
  change capacities.length = 4 at hdimension
  rcases List.length_eq_four.mp hdimension with ⟨a, b, c, d, rfl⟩
  rcases cut with ⟨coordinate, hcoordinate, cutValue, hcut⟩
  norm_num [dimension] at hcoordinate
  interval_cases coordinate <;>
    simp [deleteCoordinateLayer, LayerCut.upperLayer, replaceAt,
      BoundedCompositionLayer.capacity, dimension, Fin.succAbove]

theorem deleteCoordinateWord_lowerLayer_eq
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 4)
    (cut : LayerCut layer) (word : Vertex) :
    let pivot : Fin 4 := ⟨cut.coordinate, by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension⟩
    deleteCoordinateWord cut.lowerLayer
        (cut.lowerLayer_dimension.trans hdimension) pivot word =
      deleteCoordinateWord layer hdimension pivot word := by
  rfl

theorem deleteCoordinateWord_translateUpper_eq
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 4)
    (cut : LayerCut layer) (word : Vertex) (hlength : word.length = 4) :
    let pivot : Fin 4 := ⟨cut.coordinate, by
      rw [← hdimension]
      exact cut.coordinate_lt_dimension⟩
    deleteCoordinateWord cut.upperLayer
        (cut.upperLayer_dimension.trans hdimension) pivot
        (cut.translateUpper word) =
      deleteCoordinateWord layer hdimension pivot word := by
  rcases List.length_eq_four.mp hlength with ⟨w, x, y, z, rfl⟩
  rcases layer with ⟨capacities, rank⟩
  change capacities.length = 4 at hdimension
  rcases List.length_eq_four.mp hdimension with ⟨a, b, c, d, rfl⟩
  rcases cut with ⟨coordinate, hcoordinate, cutValue, hcut⟩
  norm_num [dimension] at hcoordinate
  interval_cases coordinate <;>
    simp [deleteCoordinateWord, LayerCut.translateUpper, replaceAt,
      BoundedCompositionLayer.coordinate, dimension, Fin.succAbove]

theorem deleteCoordinateWord_insertCoordinateWord
    {n : Nat} (layer : BoundedCompositionLayer)
    (hdimension : layer.dimension = n + 1) (pivot : Fin (n + 1))
    (value : Nat) (word : Vertex) (hlength : word.length = n) :
    deleteCoordinateWord layer hdimension pivot
        (insertCoordinateWord layer hdimension pivot value word) = word := by
  apply List.ext_getElem
  · simpa using hlength.symm
  · intro index hdelete hword
    simp only [deleteCoordinateWord, List.getElem_ofFn]
    let current : Fin n := ⟨index, by simpa [hlength] using hword⟩
    change layer.coordinate
      (insertCoordinateWord layer hdimension pivot value word)
        (pivot.succAbove current) = word[index]
    rw [coordinate_insertCoordinateWord_succAbove]
    exact List.getD_eq_getElem word 0 hword

theorem effectiveDimension_eq_dimension_of_positiveCapacities
    (layer : BoundedCompositionLayer) (hpositive : layer.PositiveCapacities) :
    layer.effectiveDimension = layer.dimension := by
  have hall : ∀ value ∈ layer.capacities, decide (0 < value) = true := by
    intro value hvalue
    rcases List.mem_iff_getElem.mp hvalue with ⟨index, hindex, rfl⟩
    have hpos := hpositive ⟨index, by simpa [dimension] using hindex⟩
    change 0 < layer.capacities.getD index 0 at hpos
    rw [List.getD_eq_getElem layer.capacities 0 hindex] at hpos
    simpa using hpos
  change (layer.capacities.filter fun value => decide (0 < value)).length =
    layer.capacities.length
  rw [List.filter_eq_self.mpr hall]

end BoundedCompositionLayer

open BoundedCompositionLayer

/-- Parent-level transport: a residual incidence edge avoiding the residual
rejections of the instance's mode gives a crossing edge rejected on neither
side.  The seed edge handles every instance in which it is not
`BadStar`-blocked. -/
theorem fourDimensionalBoundaryAvoidance_of_residual_edge
    (admissible : BoundaryDecisionMode → Prop)
    (hresidual : BoundaryResidualEdgeStatement admissible)
    (current : FourDimensionalBoundaryInstance)
    (hadmissible : admissible
      (if current.cut.cut = 0 then
        if current.cut.cut + 1 =
            current.layer.capacity current.cut.coordinate
        then .bothPlanar else .lowerPlanar
      else .upperPlanar)) :
    ∃ lowerInterface : BoundedCompositionLayer.Vertex,
      ∃ upperInterface : BoundedCompositionLayer.Vertex,
        current.cut.CrossingEdge lowerInterface upperInterface ∧
        ¬ current.RejectedLower lowerInterface ∧
        ¬ current.RejectedUpper upperInterface := by
  obtain ⟨seedLower, seedUpper, hseedCrossing,
      hseedLowerEquality, hseedUpperEquality⟩ :=
    exists_crossingEdge_avoiding_equalities current.layer
      current.dimension_four current.positive current.cut (by omega)
      current.lowerTerminal current.upperTerminal current.separates
  let pivot : Fin 4 := ⟨current.cut.coordinate, by
    rw [← current.dimension_four]
    exact current.cut.coordinate_lt_dimension⟩
  let residualBase :=
    deleteCoordinateLayer current.layer current.dimension_four pivot
  have hresidualDimension : residualBase.dimension = 3 := by
    simp [residualBase]
  rcases List.length_eq_three.mp hresidualDimension with
    ⟨A, B, C, hcapacities⟩
  have haway : ∀ index : Fin 3,
      0 < current.layer.capacity (pivot.succAbove index) := by
    intro index
    exact current.positive ⟨(pivot.succAbove index).1, by
      rw [current.dimension_four]
      exact (pivot.succAbove index).isLt⟩
  have hresidualPositive : residualBase.PositiveCapacities :=
    deleteCoordinateLayer_positiveCapacities current.layer
      current.dimension_four pivot haway
  have hpositiveA : 1 ≤ A := by
    have := hresidualPositive ⟨0, by simpa [hcapacities, dimension]⟩
    simp [residualBase, hcapacities, capacity] at this
    omega
  have hpositiveB : 1 ≤ B := by
    have := hresidualPositive ⟨1, by simpa [hcapacities, dimension]⟩
    simp [residualBase, hcapacities, capacity] at this
    omega
  have hpositiveC : 1 ≤ C := by
    have := hresidualPositive ⟨2, by simpa [hcapacities, dimension]⟩
    simp [residualBase, hcapacities, capacity] at this
    omega
  let q := current.layer.rank - current.cut.cut
  let r := q - 1
  have hcutRank :
      current.cut.cut < current.layer.rank :=
    current.cut.cut_lt_rank_of_separates current.lowerTerminal
      current.upperTerminal current.separates
  have hqPositive : 1 ≤ q := by
    dsimp [q]
    omega
  have hrSucc : r + 1 = q := by
    dsimp [r]
    omega
  have hqUpper : q ≤ residualBase.totalCapacity := by
    exact rank_sub_cut_le_residual_totalCapacity current.layer
      current.dimension_four current.cut current.lowerTerminal
      current.separates.1
  have hrank : r + 1 ≤ A + B + C := by
    rw [hrSucc]
    have htotal :
        residualBase.totalCapacity = A + (B + C) := by
      simp [residualBase, hcapacities, totalCapacity]
    rw [htotal] at hqUpper
    omega
  let lowerResidualTerminal :=
    deleteCoordinateWord current.layer current.dimension_four pivot
      current.lowerTerminal
  let upperResidualTerminal :=
    deleteCoordinateWord current.layer current.dimension_four pivot
      current.upperTerminal
  let lowerTerminal : Option Vertex :=
    if current.layer.coordinate current.lowerTerminal current.cut.coordinate =
        current.cut.cut
    then some lowerResidualTerminal else none
  let upperTerminal : Option Vertex :=
    if current.layer.coordinate current.upperTerminal current.cut.coordinate =
        current.cut.cut + 1
    then some upperResidualTerminal else none
  let mode : BoundaryDecisionMode :=
    if current.cut.cut = 0 then
      if current.cut.cut + 1 =
          current.layer.capacity current.cut.coordinate
      then .bothPlanar else .lowerPlanar
    else .upperPlanar
  have hlowerTerminal : ∀ value ∈ lowerTerminal,
      ({ capacities := [A, B, C], rank := r + 1 } :
        BoundedCompositionLayer).IsVertex value := by
    intro value hvalue
    dsimp [lowerTerminal] at hvalue
    split at hvalue
    next hequal =>
      simp only [Option.mem_def, Option.some.injEq] at hvalue
      subst value
      have hvertex := isVertex_deleteCoordinateWord_at_rank current.layer
        current.dimension_four pivot current.lowerTerminal
        current.separates.1.1 current.cut.cut (by simpa [pivot] using hequal)
      convert hvertex using 1 <;>
        simp [residualBase, hcapacities, r, q, lowerResidualTerminal] <;>
        omega
    next =>
      simp at hvalue
  have hupperTerminal : ∀ value ∈ upperTerminal,
      ({ capacities := [A, B, C], rank := r } :
        BoundedCompositionLayer).IsVertex value := by
    intro value hvalue
    dsimp [upperTerminal] at hvalue
    split at hvalue
    next hequal =>
      simp only [Option.mem_def, Option.some.injEq] at hvalue
      subst value
      have hvertex := isVertex_deleteCoordinateWord_at_rank current.layer
        current.dimension_four pivot current.upperTerminal
        current.separates.2.1 (current.cut.cut + 1)
        (by simpa [pivot] using hequal)
      convert hvertex using 1 <;>
        simp [residualBase, hcapacities, r, q, upperResidualTerminal] <;>
        omega
    next =>
      simp at hvalue
  have hlowerPlanarSome :
      mode = .bothPlanar ∨ mode = .lowerPlanar → lowerTerminal.isSome := by
    intro hmode
    by_cases hzero : current.cut.cut = 0
    · have hcoordinate :
          current.layer.coordinate current.lowerTerminal
              current.cut.coordinate = current.cut.cut := by
        have := current.separates.1.2
        omega
      simp [lowerTerminal, hcoordinate]
    · simp [mode, hzero] at hmode
  have hupperPlanarSome :
      mode = .bothPlanar ∨ mode = .upperPlanar → upperTerminal.isSome := by
    intro hmode
    have htop :
        current.cut.cut + 1 =
          current.layer.capacity current.cut.coordinate := by
      by_cases hzero : current.cut.cut = 0
      · by_cases htop :
          current.cut.cut + 1 =
            current.layer.capacity current.cut.coordinate
        · exact htop
        · exfalso
          have hmodeValue : mode = .lowerPlanar := by
            dsimp [mode]
            rw [if_pos hzero, if_neg htop]
          rw [hmodeValue] at hmode
          exact hmode.elim (by simp) (by simp)
      · exact current.boundary.resolve_left hzero
    have hcoordinateLe :=
      coordinate_le_capacity_of_isVertex current.layer current.upperTerminal
        ⟨current.cut.coordinate, by
          simpa [current.dimension_four] using
            current.cut.coordinate_lt_dimension⟩ current.separates.2.1
    have hcoordinate :
        current.layer.coordinate current.upperTerminal current.cut.coordinate =
          current.cut.cut + 1 := by
      have := current.separates.2.2
      change current.layer.coordinate current.upperTerminal
        current.cut.coordinate ≤
          current.layer.capacity current.cut.coordinate at hcoordinateLe
      omega
    simp [upperTerminal, hcoordinate]
  obtain ⟨lower, upper, hlower, hupper, hedge, hlowerAvoid, hupperAvoid⟩ :=
    hresidual A B C r hpositiveA hpositiveB hpositiveC hrank
      mode hadmissible lowerTerminal upperTerminal hlowerTerminal
      hupperTerminal hlowerPlanarSome hupperPlanarSome
  have hlowerResidual :
      (BoundedCompositionLayer.mk residualBase.capacities
        (current.layer.rank - current.cut.cut)).IsVertex lower := by
    convert hlower using 1 <;>
      simp [residualBase, hcapacities, r, q] <;>
      omega
  have hupperResidual :
      (BoundedCompositionLayer.mk residualBase.capacities
        (current.layer.rank - current.cut.cut - 1)).IsVertex upper := by
    convert hupper using 1 <;>
      simp [residualBase, hcapacities, r, q] <;>
      omega
  have hparent := crossingEdge_of_residual_incidence current.layer
    current.dimension_four pivot current.cut.cut current.cut.cut_lt_capacity
    hcutRank lower upper hlowerResidual hupperResidual rfl hedge
  let lowerInterface :=
    insertCoordinateWord current.layer current.dimension_four pivot
      current.cut.cut lower
  let upperInterface :=
    insertCoordinateWord current.layer current.dimension_four pivot
      (current.cut.cut + 1) upper
  have hlowerLength : lower.length = 3 := by
    exact ({ capacities := [A, B, C], rank := r + 1 } :
      BoundedCompositionLayer).isVertex_length lower hlower
  have hupperLength : upper.length = 3 := by
    exact ({ capacities := [A, B, C], rank := r } :
      BoundedCompositionLayer).isVertex_length upper hupper
  have hcrossing : current.cut.CrossingEdge lowerInterface upperInterface := by
    exact ⟨by simpa [lowerInterface, upperInterface] using hparent.2.2.1,
      by simpa [lowerInterface, pivot] using hparent.2.2.2.1,
      by simpa [upperInterface, pivot] using hparent.2.2.2.2⟩
  have hlowerNotRejected : ¬ current.RejectedLower lowerInterface := by
    intro hrejected
    apply hlowerAvoid
    rcases hrejected with
      ⟨hlowerTerminalHalf, hlowerInterfaceHalf, hnonsingleton, hrejected⟩
    have hresidualNonsingleton :
        ¬ ({ capacities := [A, B, C], rank := r + 1 } :
          BoundedCompositionLayer).IsSingleton := by
      by_cases hzero : current.cut.cut = 0
      · let half := current.cut.lowerLayer
        have hhalfDimension : half.dimension = 4 := by
          simpa [half] using
            current.cut.lowerLayer_dimension.trans current.dimension_four
        have hpivotZero : half.capacity pivot = 0 := by
          change current.cut.lowerLayer.capacity current.cut.coordinate = 0
          simpa [hzero] using current.cut.lowerLayer_capacity_self
        have hawayHalf : ∀ index : Fin 3,
            0 < half.capacity (pivot.succAbove index) := by
          intro index
          rw [current.cut.lowerLayer_capacity_of_ne]
          · exact haway index
          · exact fun hequal =>
              Fin.succAbove_ne pivot index (Fin.ext hequal)
        intro hsingleton
        apply hnonsingleton
        apply half.isSingleton_of_effectiveLayer_isSingleton
          current.lowerTerminal hlowerTerminalHalf
        rw [effectiveLayer_eq_deleteCoordinateLayer_of_dimension_four half
          hhalfDimension pivot hpivotZero hawayHalf,
          deleteCoordinateLayer_lowerLayer_eq current.layer
            current.dimension_four current.cut]
        change
          ({ capacities := residualBase.capacities,
              rank := current.layer.rank } :
            BoundedCompositionLayer).IsSingleton
        rw [hcapacities]
        have hrankEq : r + 1 = current.layer.rank := by
          dsimp [r, q]
          omega
        rw [hrankEq] at hsingleton
        exact hsingleton
      · have htop := current.boundary.resolve_left hzero
        have hqStrict : q < residualBase.totalCapacity := by
          by_contra hnot
          have hqEq : q = residualBase.totalCapacity := by omega
          apply hnonsingleton
          apply current.cut.lowerLayer.isSingleton_of_rank_eq_totalCapacity
          rw [current.cut.lowerLayer_totalCapacity]
          have htotalAdd := deleteCoordinateLayer_totalCapacity_add
            current.layer current.dimension_four pivot
          change residualBase.totalCapacity +
              current.layer.capacity current.cut.coordinate =
            current.layer.totalCapacity at htotalAdd
          dsimp [q] at hqEq
          change current.layer.rank =
            current.layer.totalCapacity -
              current.layer.capacity current.cut.coordinate +
                current.cut.cut
          omega
        exact not_isSingleton_of_positive_proper_dimension_three
          ({ capacities := [A, B, C], rank := r + 1 } :
            BoundedCompositionLayer)
          (by
            intro index
            fin_cases index <;> simp [capacity] <;> omega)
          (by
            rw [ProperRank]
            constructor
            · rw [hrSucc]
              exact hqPositive
            · change r + 1 < A + (B + C)
              rw [hrSucc]
              change q < A + (B + C)
              simpa [residualBase, hcapacities, totalCapacity] using hqStrict)
          (by simp [dimension])
    refine ⟨hresidualNonsingleton, ?_⟩
    rcases hrejected with hequal | ⟨heffective, hbad⟩
    · have hdelete :
          lowerResidualTerminal = lower := by
        dsimp [lowerResidualTerminal]
        rw [show current.lowerTerminal = lowerInterface from hequal]
        simp [lowerResidualTerminal, lowerInterface,
          deleteCoordinateWord_insertCoordinateWord current.layer
            current.dimension_four pivot current.cut.cut lower hlowerLength]
      have hterminalCoordinate :
          current.layer.coordinate current.lowerTerminal
              current.cut.coordinate = current.cut.cut := by
        rw [hequal]
        exact hcrossing.2.1
      have hoption : lowerTerminal = some lower := by
        simp [lowerTerminal, hterminalCoordinate, hdelete]
      by_cases hzero : current.cut.cut = 0
      · by_cases htop :
          current.cut.cut + 1 =
            current.layer.capacity current.cut.coordinate
        · have hmodeEq : mode = .bothPlanar := by
            dsimp [mode]
            rw [if_pos hzero, if_pos htop]
          rw [hmodeEq]
          exact ⟨lower, hoption, Or.inl rfl⟩
        · have hmodeEq : mode = .lowerPlanar := by
            dsimp [mode]
            rw [if_pos hzero, if_neg htop]
          rw [hmodeEq]
          exact ⟨lower, hoption, Or.inl rfl⟩
      · have hmodeEq : mode = .upperPlanar := by
          dsimp [mode]
          rw [if_neg hzero]
        rw [hmodeEq]
        exact hoption
    · have hzero : current.cut.cut = 0 := by
        by_contra hnot
        have hpositiveHalf :=
          lowerLayer_positiveCapacities_of_cut_pos current.layer current.cut
            current.positive (by omega)
        have heffectiveFour :=
          effectiveDimension_eq_dimension_of_positiveCapacities
            current.cut.lowerLayer hpositiveHalf
        rw [current.cut.lowerLayer_dimension, current.dimension_four] at heffectiveFour
        omega
      let half := current.cut.lowerLayer
      have hhalfDimension : half.dimension = 4 := by
        simpa [half] using
          current.cut.lowerLayer_dimension.trans current.dimension_four
      have hpivotZero : half.capacity pivot = 0 := by
        change current.cut.lowerLayer.capacity current.cut.coordinate = 0
        simpa [hzero] using current.cut.lowerLayer_capacity_self
      have hawayHalf : ∀ index : Fin 3,
          0 < half.capacity (pivot.succAbove index) := by
        intro index
        rw [current.cut.lowerLayer_capacity_of_ne]
        · exact haway index
        · exact fun hequal =>
            Fin.succAbove_ne pivot index (Fin.ext hequal)
      have heffectiveLayer :
          half.effectiveLayer =
            ({ capacities := [A, B, C], rank := r + 1 } :
              BoundedCompositionLayer) := by
        rw [effectiveLayer_eq_deleteCoordinateLayer_of_dimension_four half
          hhalfDimension pivot hpivotZero hawayHalf,
          deleteCoordinateLayer_lowerLayer_eq current.layer
            current.dimension_four current.cut]
        congr 1
        · dsimp [r, q]
          omega
      have hterminalWord :
          half.effectiveWord current.lowerTerminal =
            lowerResidualTerminal := by
        rw [effectiveWord_eq_deleteCoordinateWord_of_dimension_four half
          hhalfDimension pivot hpivotZero hawayHalf current.lowerTerminal
          (half.isVertex_length current.lowerTerminal
            hlowerTerminalHalf |>.trans hhalfDimension),
          deleteCoordinateWord_lowerLayer_eq current.layer
            current.dimension_four current.cut]
      have hinterfaceWord :
          half.effectiveWord lowerInterface = lower := by
        rw [effectiveWord_eq_deleteCoordinateWord_of_dimension_four half
          hhalfDimension pivot hpivotZero hawayHalf lowerInterface
          (half.isVertex_length lowerInterface
            hlowerInterfaceHalf |>.trans hhalfDimension),
          deleteCoordinateWord_lowerLayer_eq current.layer
            current.dimension_four current.cut]
        exact deleteCoordinateWord_insertCoordinateWord current.layer
          current.dimension_four pivot current.cut.cut lower hlowerLength
      have hterminalCoordinate :
          current.layer.coordinate current.lowerTerminal
              current.cut.coordinate = current.cut.cut := by
        have := current.separates.1.2
        omega
      have hoption :
          lowerTerminal = some lowerResidualTerminal := by
        simp [lowerTerminal, hterminalCoordinate]
      have hbadResidual :
          ({ capacities := [A, B, C], rank := r + 1 } :
            BoundedCompositionLayer).BadStar lowerResidualTerminal lower := by
        simpa [half, heffectiveLayer, hterminalWord, hinterfaceWord] using hbad
      by_cases htop :
          current.cut.cut + 1 =
            current.layer.capacity current.cut.coordinate
      · have hmodeEq : mode = .bothPlanar := by
          dsimp [mode]
          rw [if_pos hzero, if_pos htop]
        rw [hmodeEq]
        exact ⟨lowerResidualTerminal, hoption, Or.inr hbadResidual⟩
      · have hmodeEq : mode = .lowerPlanar := by
          dsimp [mode]
          rw [if_pos hzero, if_neg htop]
        rw [hmodeEq]
        exact ⟨lowerResidualTerminal, hoption, Or.inr hbadResidual⟩
  have hupperNotRejected : ¬ current.RejectedUpper upperInterface := by
    intro hrejected
    apply hupperAvoid
    rcases hrejected with
      ⟨hupperTerminalHalf, hupperInterfaceHalf, hnonsingleton, hrejected⟩
    have hresidualNonsingleton :
        ¬ ({ capacities := [A, B, C], rank := r } :
          BoundedCompositionLayer).IsSingleton := by
      by_cases htop :
          current.cut.cut + 1 =
            current.layer.capacity current.cut.coordinate
      · let half := current.cut.upperLayer
        have hhalfDimension : half.dimension = 4 := by
          simpa [half] using
            current.cut.upperLayer_dimension.trans current.dimension_four
        have hpivotZero : half.capacity pivot = 0 := by
          change current.cut.upperLayer.capacity current.cut.coordinate = 0
          rw [current.cut.upperLayer_capacity_self]
          omega
        have hawayHalf : ∀ index : Fin 3,
            0 < half.capacity (pivot.succAbove index) := by
          intro index
          rw [current.cut.upperLayer_capacity_of_ne]
          · exact haway index
          · exact fun hequal =>
              Fin.succAbove_ne pivot index (Fin.ext hequal)
        intro hsingleton
        apply hnonsingleton
        apply half.isSingleton_of_effectiveLayer_isSingleton
          (current.cut.translateUpper current.upperTerminal)
          hupperTerminalHalf
        rw [effectiveLayer_eq_deleteCoordinateLayer_of_dimension_four half
          hhalfDimension pivot hpivotZero hawayHalf,
          deleteCoordinateLayer_upperLayer_eq current.layer
            current.dimension_four current.cut]
        change
          ({ capacities := residualBase.capacities,
              rank := current.layer.rank - current.cut.cut - 1 } :
            BoundedCompositionLayer).IsSingleton
        rw [hcapacities]
        simpa only [r, q] using hsingleton
      · have hzero := current.boundary.resolve_right htop
        have hqLower : 2 ≤ q := by
          by_contra hnot
          have hqOne : q = 1 := by omega
          apply hnonsingleton
          apply current.cut.upperLayer.isSingleton_of_rank_eq_zero
          change current.layer.rank - current.cut.cut - 1 = 0
          dsimp [q] at hqOne
          omega
        exact not_isSingleton_of_positive_proper_dimension_three
          ({ capacities := [A, B, C], rank := r } :
            BoundedCompositionLayer)
          (by
            intro index
            fin_cases index <;> simp [capacity] <;> omega)
          (by
            rw [ProperRank]
            constructor
            · dsimp [r]
              omega
            · have := hqUpper
              simpa [residualBase, hcapacities, totalCapacity, r] using
                (show q - 1 < residualBase.totalCapacity by omega))
          (by simp [dimension])
    refine ⟨hresidualNonsingleton, ?_⟩
    rcases hrejected with hequal | ⟨heffective, hbad⟩
    · have hequalParent :
          current.upperTerminal = upperInterface := by
        calc
          current.upperTerminal =
              current.cut.liftUpper
                (current.cut.translateUpper current.upperTerminal) :=
            (current.cut.liftUpper_translateUpper current.upperTerminal
              (current.layer.isVertex_length current.upperTerminal
                current.separates.2.1)
              current.separates.2.2).symm
          _ = current.cut.liftUpper
              (current.cut.translateUpper upperInterface) :=
            congrArg current.cut.liftUpper hequal
          _ = upperInterface :=
            current.cut.liftUpper_translateUpper upperInterface
              (current.layer.isVertex_length upperInterface
                hcrossing.1.2.1)
              (by rw [hcrossing.2.2]; omega)
      have hdelete :
          upperResidualTerminal = upper := by
        dsimp [upperResidualTerminal]
        rw [hequalParent]
        simp [upperInterface,
          deleteCoordinateWord_insertCoordinateWord current.layer
            current.dimension_four pivot (current.cut.cut + 1) upper
            hupperLength]
      have hterminalCoordinate :
          current.layer.coordinate current.upperTerminal
              current.cut.coordinate = current.cut.cut + 1 := by
        rw [hequalParent]
        exact hcrossing.2.2
      have hoption : upperTerminal = some upper := by
        simp [upperTerminal, hterminalCoordinate, hdelete]
      by_cases hzero : current.cut.cut = 0
      · by_cases htop :
          current.cut.cut + 1 =
            current.layer.capacity current.cut.coordinate
        · have hmodeEq : mode = .bothPlanar := by
            dsimp [mode]
            rw [if_pos hzero, if_pos htop]
          rw [hmodeEq]
          exact ⟨upper, hoption, Or.inl rfl⟩
        · have hmodeEq : mode = .lowerPlanar := by
            dsimp [mode]
            rw [if_pos hzero, if_neg htop]
          rw [hmodeEq]
          exact hoption
      · have hmodeEq : mode = .upperPlanar := by
          dsimp [mode]
          rw [if_neg hzero]
        rw [hmodeEq]
        exact ⟨upper, hoption, Or.inl rfl⟩
    · have htop :
          current.cut.cut + 1 =
            current.layer.capacity current.cut.coordinate := by
        by_contra hnot
        have hpositiveHalf :=
          upperLayer_positiveCapacities_of_cut_not_boundary current.layer
            current.cut current.positive (by
              have hcutCapacity := current.cut.cut_lt_capacity
              omega)
        have heffectiveFour :=
          effectiveDimension_eq_dimension_of_positiveCapacities
            current.cut.upperLayer hpositiveHalf
        rw [current.cut.upperLayer_dimension, current.dimension_four] at heffectiveFour
        omega
      let half := current.cut.upperLayer
      have hhalfDimension : half.dimension = 4 := by
        simpa [half] using
          current.cut.upperLayer_dimension.trans current.dimension_four
      have hpivotZero : half.capacity pivot = 0 := by
        change current.cut.upperLayer.capacity current.cut.coordinate = 0
        rw [current.cut.upperLayer_capacity_self]
        omega
      have hawayHalf : ∀ index : Fin 3,
          0 < half.capacity (pivot.succAbove index) := by
        intro index
        rw [current.cut.upperLayer_capacity_of_ne]
        · exact haway index
        · exact fun hequal =>
            Fin.succAbove_ne pivot index (Fin.ext hequal)
      have heffectiveLayer :
          half.effectiveLayer =
            ({ capacities := [A, B, C], rank := r } :
              BoundedCompositionLayer) := by
        rw [effectiveLayer_eq_deleteCoordinateLayer_of_dimension_four half
          hhalfDimension pivot hpivotZero hawayHalf,
          deleteCoordinateLayer_upperLayer_eq current.layer
            current.dimension_four current.cut]
        congr 1
      have hterminalWord :
          half.effectiveWord
              (current.cut.translateUpper current.upperTerminal) =
            upperResidualTerminal := by
        rw [effectiveWord_eq_deleteCoordinateWord_of_dimension_four half
          hhalfDimension pivot hpivotZero hawayHalf
          (current.cut.translateUpper current.upperTerminal)
          (half.isVertex_length
            (current.cut.translateUpper current.upperTerminal)
            hupperTerminalHalf |>.trans hhalfDimension),
          deleteCoordinateWord_translateUpper_eq current.layer
            current.dimension_four current.cut current.upperTerminal
            (current.layer.isVertex_length current.upperTerminal
              current.separates.2.1 |>.trans current.dimension_four)]
      have hinterfaceWord :
          half.effectiveWord
              (current.cut.translateUpper upperInterface) = upper := by
        rw [effectiveWord_eq_deleteCoordinateWord_of_dimension_four half
          hhalfDimension pivot hpivotZero hawayHalf
          (current.cut.translateUpper upperInterface)
          (half.isVertex_length (current.cut.translateUpper upperInterface)
            hupperInterfaceHalf |>.trans hhalfDimension),
          deleteCoordinateWord_translateUpper_eq current.layer
            current.dimension_four current.cut upperInterface
            (current.layer.isVertex_length upperInterface
              hcrossing.1.2.1 |>.trans current.dimension_four)]
        exact deleteCoordinateWord_insertCoordinateWord current.layer
          current.dimension_four pivot (current.cut.cut + 1) upper
          hupperLength
      have hterminalCoordinate :
          current.layer.coordinate current.upperTerminal
              current.cut.coordinate = current.cut.cut + 1 := by
        have hbound := coordinate_le_capacity_of_isVertex current.layer
          current.upperTerminal
          ⟨current.cut.coordinate, by
            simpa [current.dimension_four] using
              current.cut.coordinate_lt_dimension⟩ current.separates.2.1
        have := current.separates.2.2
        change current.layer.coordinate current.upperTerminal
            current.cut.coordinate ≤
          current.layer.capacity current.cut.coordinate at hbound
        omega
      have hoption :
          upperTerminal = some upperResidualTerminal := by
        simp [upperTerminal, hterminalCoordinate]
      have hbadResidual :
          ({ capacities := [A, B, C], rank := r } :
            BoundedCompositionLayer).BadStar upperResidualTerminal upper := by
        simpa [half, heffectiveLayer, hterminalWord, hinterfaceWord] using hbad
      by_cases hzero : current.cut.cut = 0
      · by_cases htop' :
          current.cut.cut + 1 =
            current.layer.capacity current.cut.coordinate
        · have hmodeEq : mode = .bothPlanar := by
            dsimp [mode]
            rw [if_pos hzero, if_pos htop']
          rw [hmodeEq]
          exact ⟨upperResidualTerminal, hoption, Or.inr hbadResidual⟩
        · contradiction
      · have hmodeEq : mode = .upperPlanar := by
          dsimp [mode]
          rw [if_neg hzero]
        rw [hmodeEq]
        exact ⟨upperResidualTerminal, hoption, Or.inr hbadResidual⟩
  by_cases hseedBlocked :
      (current.cut.lowerLayer.effectiveDimension = 3 ∧
        current.cut.lowerLayer.effectiveLayer.BadStar
          (current.cut.lowerLayer.effectiveWord current.lowerTerminal)
          (current.cut.lowerLayer.effectiveWord seedLower)) ∨
      (current.cut.upperLayer.effectiveDimension = 3 ∧
        current.cut.upperLayer.effectiveLayer.BadStar
          (current.cut.upperLayer.effectiveWord
            (current.cut.translateUpper current.upperTerminal))
          (current.cut.upperLayer.effectiveWord
            (current.cut.translateUpper seedUpper)))
  · exact ⟨lowerInterface, upperInterface, hcrossing,
      hlowerNotRejected, hupperNotRejected⟩
  · refine ⟨seedLower, seedUpper, hseedCrossing, ?_, ?_⟩
    · intro hrejected
      rcases hrejected with
        ⟨_, _, hnonsingleton, hequal | hbad⟩
      · have hne : seedLower ≠ current.lowerTerminal :=
          hseedLowerEquality.resolve_left hnonsingleton
        exact hne hequal.symm
      · exact hseedBlocked (Or.inl hbad)
    · intro hrejected
      rcases hrejected with
        ⟨_, _, hnonsingleton, hequal | hbad⟩
      · have hne :
            current.cut.translateUpper seedUpper ≠
              current.cut.translateUpper current.upperTerminal :=
          hseedUpperEquality.resolve_left hnonsingleton
        exact hne hequal.symm
      · exact hseedBlocked (Or.inr hbad)

/-- **The one-planar boundary cases, structurally.**  When the cut bin has
capacity at least two, so that exactly one half is planar, a crossing edge
rejected on neither side exists by the Hamilton-cycle argument; no finite
decision is used. -/
theorem fourDimensionalBoundaryAvoidance_onePlanar
    (hplanar : PlanarCharacterizationStatement)
    (current : FourDimensionalBoundaryInstance)
    (honePlanar : ¬ (current.cut.cut = 0 ∧
      current.cut.cut + 1 = current.layer.capacity current.cut.coordinate)) :
    ∃ lowerInterface : BoundedCompositionLayer.Vertex,
      ∃ upperInterface : BoundedCompositionLayer.Vertex,
        current.cut.CrossingEdge lowerInterface upperInterface ∧
        ¬ current.RejectedLower lowerInterface ∧
        ¬ current.RejectedUpper upperInterface := by
  apply fourDimensionalBoundaryAvoidance_of_residual_edge
    (fun mode => mode ≠ .bothPlanar)
    (boundaryResidualEdge_onePlanar hplanar) current
  by_cases hzero : current.cut.cut = 0
  · have htop : ¬ current.cut.cut + 1 =
        current.layer.capacity current.cut.coordinate :=
      fun htop => honePlanar ⟨hzero, htop⟩
    rw [if_pos hzero, if_neg htop]
    decide
  · rw [if_neg hzero]
    decide

/-- **Proposition 6.4 (four-dimensional boundary avoidance).**  A boundary
cut whose bin has capacity one makes both halves planar and is settled by
the counting argument and the bounded decision; every other boundary cut
makes exactly one half planar and is settled structurally.  The planar
endpoint characterization is the only hypothesis. -/
theorem fourDimensionalBoundaryAvoidance :
    PlanarCharacterizationStatement →
      FourDimensionalBoundaryAvoidanceStatement := by
  intro hplanar current
  by_cases hboth : current.cut.cut = 0 ∧
      current.cut.cut + 1 = current.layer.capacity current.cut.coordinate
  · apply fourDimensionalBoundaryAvoidance_of_residual_edge
      (fun mode => mode = .bothPlanar) ?_ current
      (by rw [if_pos hboth.1, if_pos hboth.2])
    intro A B C r hpositiveA hpositiveB hpositiveC hrank mode hmode
      lowerTerminal upperTerminal hlowerTerminal hupperTerminal
      hlowerPlanarSome hupperPlanarSome
    exact exists_residual_edge A B C r hpositiveA hpositiveB hpositiveC hrank
      mode hmode lowerTerminal upperTerminal hlowerTerminal hupperTerminal
      hlowerPlanarSome hupperPlanarSome
  · exact fourDimensionalBoundaryAvoidance_onePlanar hplanar current hboth

end BrualdiInterchange.TraversalT2
