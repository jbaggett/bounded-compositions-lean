/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PeelRoute.Final
import BrualdiLean.RealizationGraph.TraversalT2.PlanarRowEndpoints
import BrualdiLean.RealizationGraph.TraversalT2.PlanarObstructionTransport
import Mathlib.Tactic

/-!
# Corollary 7.1 (row lengths)

The proof first excludes exceptional pairs and internal rows of length two.
The row condition alone then suffices because every exceptional pair forces
an internal row of length two in some view. Both `corollary_2_3_of` and
`corollary_2_3_sharp_of` take Theorem 1.3 as a hypothesis. `ShortSectionSeven`
supplies its proof by rows.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

/-! ## The sharp form: the exceptional clause of `corollary_2_3` is redundant

An earlier draft of the paper observed that all four exceptional graphs themselves violate
condition (7.1), so that condition alone ought to decide Hamilton-connectedness.  It kept the
clause anyway, because dropping it looked to require that the row profile be a complete
invariant -- asserted there, not proved.

It does not.  The redundancy follows by arithmetic on the profile itself.  Twelve of the eighteen
literal rows carry an interior entry equal to two, so their own view already exhibits an internal
length-two row.  The other six -- profiles `[3,3,3]`, `[4,3,2]` and `[2,3,4]` -- do not, because
the table records one view per rooted pair while the redundancy is cross-view; for those, the
profile pins the capacities tightly enough (`omega` does the tent reasoning over `Nat` with `min`
and truncated subtraction) that a re-displayed view can be exhibited explicitly. -/

set_option maxHeartbeats 1000000


/-- Re-display a view with its row and column coordinates exchanged. -/
def OrderedPlanarView.swapRowColumn : OrderedPlanarView → OrderedPlanarView
  | .view012 => .view102 | .view102 => .view012
  | .view021 => .view201 | .view201 => .view021
  | .view120 => .view210 | .view210 => .view120

/-- Re-display a view with its row and residual coordinates exchanged. -/
def OrderedPlanarView.swapRowResidual : OrderedPlanarView → OrderedPlanarView
  | .view012 => .view210 | .view210 => .view012
  | .view021 => .view120 | .view120 => .view021
  | .view102 => .view201 | .view201 => .view102

@[simp] theorem OrderedPlanarView.swapRowColumn_row (v : OrderedPlanarView) :
    v.swapRowColumn.rowCoordinate = v.columnCoordinate := by cases v <;> rfl
@[simp] theorem OrderedPlanarView.swapRowColumn_column (v : OrderedPlanarView) :
    v.swapRowColumn.columnCoordinate = v.rowCoordinate := by cases v <;> rfl
@[simp] theorem OrderedPlanarView.swapRowColumn_residual (v : OrderedPlanarView) :
    v.swapRowColumn.residualCoordinate = v.residualCoordinate := by cases v <;> rfl
@[simp] theorem OrderedPlanarView.swapRowResidual_row (v : OrderedPlanarView) :
    v.swapRowResidual.rowCoordinate = v.residualCoordinate := by cases v <;> rfl
@[simp] theorem OrderedPlanarView.swapRowResidual_column (v : OrderedPlanarView) :
    v.swapRowResidual.columnCoordinate = v.columnCoordinate := by cases v <;> rfl
@[simp] theorem OrderedPlanarView.swapRowResidual_residual (v : OrderedPlanarView) :
    v.swapRowResidual.residualCoordinate = v.rowCoordinate := by cases v <;> rfl


namespace BoundedCompositionLayer

/-- **Condition (7.1).**  No view has an internal row of exactly two words.  Both quantifiers
range over data computed from the capacity vector and the rank, so this is the decidable side of
Corollary 7.1. -/
def NoInternalTwoRow (layer : BoundedCompositionLayer) : Prop :=
  ∀ view : OrderedPlanarView, view ∈ orderedPlanarViews →
    ∀ row : Nat, layer.rowLower view < row → row < layer.rowUpper view →
      layer.rowLength view row ≠ 2

/-- An internal row of exactly two words produces a corridor pair, in any view.  The canonical
view is `PlanarRowEndpoints`; the others follow by the displayed-coordinate permutation. -/
theorem exists_corridor_of_internal_two
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 3)
    (view : OrderedPlanarView) (row : Nat)
    (hlower : layer.rowLower view < row) (hupper : row < layer.rowUpper view)
    (hlength : layer.rowLength view row = 2) :
    ∃ left right : Vertex, layer.Corridor left right := by
  -- Display the layer in `view`, where the row data becomes the canonical view's row data.
  set moved : BoundedCompositionLayer := layer.permute view with hmoved
  have hmovedDimension : moved.dimension = 3 := permute_dimension layer view
  have hmovedLower : moved.rowLower .view012 < row := by
    simpa [hmoved] using hlower
  have hmovedUpper : row < moved.rowUpper .view012 := by
    simpa [hmoved] using hupper
  have hmovedLength : moved.rowLength .view012 row = 2 := by
    simpa [hmoved] using hlength
  have hmovedCorridor :
      moved.Corridor (moved.rowLowerEndpoint row) (moved.rowUpperEndpoint row) :=
    corridor_rowEndpoints_of_internal_length_two moved row hmovedDimension
      hmovedLower hmovedUpper hmovedLength
  -- Pull the corridor back along the inverse permutation.
  refine ⟨view.inverse.permuteWord (moved.rowLowerEndpoint row),
    view.inverse.permuteWord (moved.rowUpperEndpoint row), ?_⟩
  have hlowerVertex : moved.IsVertex (moved.rowLowerEndpoint row) :=
    hmovedCorridor.2.1
  have hupperVertex : moved.IsVertex (moved.rowUpperEndpoint row) :=
    hmovedCorridor.2.2.1
  have hback : moved.permute view.inverse = layer :=
    permute_inverse layer view hdimension
  have hleftVertex :
      layer.IsVertex (view.inverse.permuteWord (moved.rowLowerEndpoint row)) := by
    have := isVertex_permuteWord moved view.inverse (moved.rowLowerEndpoint row)
      hmovedDimension hlowerVertex
    rwa [hback] at this
  have hrightVertex :
      layer.IsVertex (view.inverse.permuteWord (moved.rowUpperEndpoint row)) := by
    have := isVertex_permuteWord moved view.inverse (moved.rowUpperEndpoint row)
      hmovedDimension hupperVertex
    rwa [hback] at this
  refine (corridor_permuteWord_iff layer view
    (view.inverse.permuteWord (moved.rowLowerEndpoint row))
    (view.inverse.permuteWord (moved.rowUpperEndpoint row))
    hdimension hleftVertex hrightVertex).1 ?_
  have hlowerLength : (moved.rowLowerEndpoint row).length = 3 :=
    (moved.isVertex_length _ hlowerVertex).trans hmovedDimension
  have hupperLength : (moved.rowUpperEndpoint row).length = 3 :=
    (moved.isVertex_length _ hupperVertex).trans hmovedDimension
  have hroundLower :
      view.permuteWord (view.inverse.permuteWord (moved.rowLowerEndpoint row)) =
        moved.rowLowerEndpoint row := by
    have := view.inverse.permuteWord_inverse_permuteWord
      (moved.rowLowerEndpoint row) hlowerLength
    rwa [OrderedPlanarView.inverse_inverse] at this
  have hroundUpper :
      view.permuteWord (view.inverse.permuteWord (moved.rowUpperEndpoint row)) =
        moved.rowUpperEndpoint row := by
    have := view.inverse.permuteWord_inverse_permuteWord
      (moved.rowUpperEndpoint row) hupperLength
    rwa [OrderedPlanarView.inverse_inverse] at this
  rw [hroundLower, hroundUpper]
  exact hmovedCorridor

/-- Conversely a corridor pair exhibits an internal row of exactly two words. -/
theorem internal_two_of_corridor
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hcorridor : layer.Corridor left right) :
    ∃ view : OrderedPlanarView, view ∈ orderedPlanarViews ∧ ∃ row : Nat,
      layer.rowLower view < row ∧ row < layer.rowUpper view ∧
        layer.rowLength view row = 2 := by
  obtain ⟨_, _, _, _, view, hview, _, hlower, hupper, hlength, _⟩ := hcorridor
  exact ⟨view, hview, layer.coordinate left view.rowCoordinate, hlower, hupper, hlength⟩

/-- **Condition (7.1) holds exactly when there is no corridor pair.** -/
theorem noInternalTwoRow_iff_no_corridor
    (layer : BoundedCompositionLayer) (hdimension : layer.dimension = 3) :
    layer.NoInternalTwoRow ↔ ¬ ∃ left right : Vertex, layer.Corridor left right := by
  constructor
  · rintro hno ⟨left, right, hcorridor⟩
    obtain ⟨view, hview, row, hlower, hupper, hlength⟩ :=
      internal_two_of_corridor layer left right hcorridor
    exact hno view hview row hlower hupper hlength
  · intro hno view hview row hlower hupper hlength
    exact hno (exists_corridor_of_internal_two layer hdimension view row
      hlower hupper hlength)

/-- Theorem 1.3 first gives the criterion of Corollary 7.1 with an additional
condition excluding exceptional pairs. -/
theorem corollary_2_3_of (h : PlanarCharacterizationStatement)
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    layer.HamiltonConnected ↔
      (¬ ∃ left right : Vertex, layer.SmallFactorStar left right) ∧
        layer.NoInternalTwoRow := by
  constructor
  · intro hconnected
    constructor
    · rintro ⟨left, right, hstar⟩
      have hne : left ≠ right := hstar.2.2.2.1
      have hpath := hconnected left right hstar.2.1 hstar.2.2.1 hne
      exact (h layer left right hpositive hproper hdimension
        hstar.2.1 hstar.2.2.1 hne).2 (Or.inr hstar) hpath
    · rw [noInternalTwoRow_iff_no_corridor layer hdimension]
      rintro ⟨left, right, hcorridor⟩
      have hne : left ≠ right := hcorridor.2.2.2.1
      have hpath := hconnected left right hcorridor.2.1 hcorridor.2.2.1 hne
      exact (h layer left right hpositive hproper hdimension
        hcorridor.2.1 hcorridor.2.2.1 hne).2 (Or.inl hcorridor) hpath
  · rintro ⟨hstar, hrows⟩ left right hleft hright hne
    by_contra hpath
    have hbad := (h layer left right hpositive hproper hdimension
      hleft hright hne).1 hpath
    rcases hbad with hcorridor | hsmall
    · exact ((noInternalTwoRow_iff_no_corridor layer hdimension).1 hrows)
        ⟨left, right, hcorridor⟩
    · exact hstar ⟨left, right, hsmall⟩

/-- The intermediate criterion for Corollary 7.1 with the earlier proof of Theorem 1.3. -/
theorem corollary_2_3
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    layer.HamiltonConnected ↔
      (¬ ∃ left right : Vertex, layer.SmallFactorStar left right) ∧
        layer.NoInternalTwoRow :=
  corollary_2_3_of PeelRoute.theorem_6_8 layer hpositive hproper hdimension

/-! ## The decision procedure

`NoInternalTwoRow` quantifies over `Nat` in its row argument, so it is *not* decidable merely by
inspection: the bound lives in the hypotheses rather than in the type.  This section supplies the
executable form and proves it equivalent, which is what makes Corollary 7.1 a decision procedure on
the capacity vector and the rank rather than only a characterization. -/

/-- The Boolean form of (7.1).  Every quantifier here really does range over a `List`:
`orderedPlanarViews`, and the row range `rowValues`. -/
def noInternalTwoRowB (layer : BoundedCompositionLayer) : Bool :=
  orderedPlanarViews.all fun view =>
    (layer.rowValues view).all fun row =>
      !(decide (layer.rowLower view < row) &&
        decide (row < layer.rowUpper view) &&
        decide (layer.rowLength view row = 2))

/-- The row range really does contain every row index between its endpoints. -/
theorem mem_rowValues_of_bounds (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (row : Nat)
    (hlower : layer.rowLower view ≤ row) (hupper : row ≤ layer.rowUpper view) :
    row ∈ layer.rowValues view := by
  simp only [rowValues, List.mem_map, List.mem_range]
  exact ⟨row - layer.rowLower view, by omega, by omega⟩

theorem noInternalTwoRowB_iff (layer : BoundedCompositionLayer) :
    layer.noInternalTwoRowB = true ↔ layer.NoInternalTwoRow := by
  constructor
  · intro hbool view hview row hlower hupper hlength
    have hview' := (List.all_eq_true.1 hbool) view hview
    have hmem := mem_rowValues_of_bounds layer view row (by omega) (by omega)
    have hrow := (List.all_eq_true.1 hview') row hmem
    simp [hlower, hupper, hlength] at hrow
  · intro hprop
    refine List.all_eq_true.2 fun view hview => List.all_eq_true.2 fun row _ => ?_
    by_cases hlower : layer.rowLower view < row
    · by_cases hupper : row < layer.rowUpper view
      · simp [hlower, hupper, hprop view hview row hlower hupper]
      · simp [hupper]
    · simp [hlower]

instance decidableNoInternalTwoRow (layer : BoundedCompositionLayer) :
    Decidable layer.NoInternalTwoRow :=
  decidable_of_iff _ (noInternalTwoRowB_iff layer)

theorem rowProfile_length' (layer : BoundedCompositionLayer) (view : OrderedPlanarView) :
    (layer.rowProfile view).length = layer.rowUpper view + 1 - layer.rowLower view := by
  simp [rowProfile, rowValues]

theorem rowProfile_getElem' (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (i : Nat) (h : i < (layer.rowProfile view).length) :
    (layer.rowProfile view)[i] = layer.rowLength view (layer.rowLower view + i) := by
  simp [rowProfile, rowValues] at h ⊢

theorem rowLength_eq' (layer : BoundedCompositionLayer) (view : OrderedPlanarView) (t : Nat)
    (h1 : layer.rowLower view ≤ t) (h2 : t ≤ layer.rowUpper view) :
    layer.rowLength view t =
      min (layer.capacity view.columnCoordinate) (layer.rank - t)
        - (layer.rank - t - layer.capacity view.residualCoordinate) + 1 := by
  simp [rowLength, columnUpper, columnLower, h1, h2]

theorem rowLower_eq' (layer : BoundedCompositionLayer) (view : OrderedPlanarView) :
    layer.rowLower view = layer.rank -
      (layer.capacity view.columnCoordinate + layer.capacity view.residualCoordinate) := rfl

theorem rowUpper_eq' (layer : BoundedCompositionLayer) (view : OrderedPlanarView) :
    layer.rowUpper view = min (layer.capacity view.rowCoordinate) layer.rank := rfl

theorem not_noInternalTwoRow_of (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (t : Nat)
    (hlo : layer.rowLower view < t) (hhi : t < layer.rowUpper view)
    (hlen : layer.rowLength view t = 2) : ¬ layer.NoInternalTwoRow := fun h =>
  h view (by cases view <;> decide) t hlo hhi hlen

theorem rowProfile_three' (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (a b c : Nat) (h : layer.rowProfile view = [a, b, c]) :
    layer.rowUpper view + 1 - layer.rowLower view = 3 ∧
      layer.rowLength view (layer.rowLower view) = a ∧
      layer.rowLength view (layer.rowLower view + 1) = b ∧
      layer.rowLength view (layer.rowLower view + 2) = c := by
  have hl := rowProfile_length' layer view
  have e0 := rowProfile_getElem' layer view 0 (by rw [h]; simp)
  have e1 := rowProfile_getElem' layer view 1 (by rw [h]; simp)
  have e2 := rowProfile_getElem' layer view 2 (by rw [h]; simp)
  simp only [h] at hl e0 e1 e2
  simp at hl e0 e1 e2
  exact ⟨hl.symm, e0.symm, e1.symm, e2.symm⟩

theorem rowProfile_four' (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (a b c d : Nat) (h : layer.rowProfile view = [a, b, c, d]) :
    layer.rowUpper view + 1 - layer.rowLower view = 4 ∧
      layer.rowLength view (layer.rowLower view + 1) = b ∧
      layer.rowLength view (layer.rowLower view + 2) = c := by
  have hl := rowProfile_length' layer view
  have e1 := rowProfile_getElem' layer view 1 (by rw [h]; simp)
  have e2 := rowProfile_getElem' layer view 2 (by rw [h]; simp)
  simp only [h] at hl e1 e2
  simp at hl e1 e2
  exact ⟨hl.symm, e1.symm, e2.symm⟩

/-! ### The four profiles whose own view already exhibits an internal length-two row -/

theorem internal_two_of_middle_two_three (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (a c : Nat) (h : layer.rowProfile view = [a, 2, c]) :
    ¬ layer.NoInternalTwoRow := by
  obtain ⟨hlen, -, h1, -⟩ := rowProfile_three' layer view a 2 c h
  exact not_noInternalTwoRow_of layer view (layer.rowLower view + 1) (by omega) (by omega) h1

theorem internal_two_of_four_second (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (a c d : Nat) (h : layer.rowProfile view = [a, 2, c, d]) :
    ¬ layer.NoInternalTwoRow := by
  obtain ⟨hlen, h1, -⟩ := rowProfile_four' layer view a 2 c d h
  exact not_noInternalTwoRow_of layer view (layer.rowLower view + 1) (by omega) (by omega) h1

theorem internal_two_of_four_third (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (a b d : Nat) (h : layer.rowProfile view = [a, b, 2, d]) :
    ¬ layer.NoInternalTwoRow := by
  obtain ⟨hlen, -, h2⟩ := rowProfile_four' layer view a b 2 d h
  exact not_noInternalTwoRow_of layer view (layer.rowLower view + 2) (by omega) (by omega) h2



/-! ### The three profiles that need a different view -/

private theorem arith_333 (A B C s : Nat) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hlen : min A s = (s - (B + C)) + 2)
    (h0 : min B (s - (s - (B+C))) - ((s - (s - (B+C))) - C) + 1 = 3)
    (h1 : min B (s - ((s - (B+C)) + 1)) - ((s - ((s - (B+C)) + 1)) - C) + 1 = 3)
    (h2 : min B (s - ((s - (B+C)) + 2)) - ((s - ((s - (B+C)) + 2)) - C) + 1 = 3) :
    A = 2 ∧ 4 ≤ s ∧ ((B = 2 ∧ 4 ≤ C ∧ s ≤ C) ∨ (C = 2 ∧ 4 ≤ B ∧ s ≤ B)) := by omega

theorem internal_two_of_333 (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hp0 : 0 < layer.capacity 0) (hp1 : 0 < layer.capacity 1) (hp2 : 0 < layer.capacity 2)
    (hr0 : view.rowCoordinate < 3) (hc0 : view.columnCoordinate < 3)
    (hs0 : view.residualCoordinate < 3)
    (h : layer.rowProfile view = [3, 3, 3]) : ¬ layer.NoInternalTwoRow := by
  obtain ⟨hlen, e0, e1, e2⟩ := rowProfile_three' layer view 3 3 3 h
  rw [rowLength_eq' layer view _ (le_refl _) (by omega)] at e0
  rw [rowLength_eq' layer view _ (by omega) (by omega)] at e1
  rw [rowLength_eq' layer view _ (by omega) (by omega)] at e2
  simp only [rowLower_eq', rowUpper_eq'] at hlen e0 e1 e2
  have hposR : 0 < layer.capacity view.rowCoordinate := by interval_cases h' : view.rowCoordinate <;> simpa [h'] using ‹_›
  have hposC : 0 < layer.capacity view.columnCoordinate := by interval_cases h' : view.columnCoordinate <;> simpa [h'] using ‹_›
  have hposS : 0 < layer.capacity view.residualCoordinate := by interval_cases h' : view.residualCoordinate <;> simpa [h'] using ‹_›
  obtain ⟨hA, hs, hcase⟩ := arith_333 _ _ _ _ hposR hposC hposS (by omega) e0 e1 e2
  rcases hcase with ⟨hB, hC4, hsC⟩ | ⟨hC, hB4, hsB⟩
  · refine not_noInternalTwoRow_of layer view.swapRowResidual (layer.rank - 3) ?_ ?_ ?_
    · simp only [rowLower_eq', OrderedPlanarView.swapRowResidual_column,
        OrderedPlanarView.swapRowResidual_residual]; omega
    · simp only [rowUpper_eq', OrderedPlanarView.swapRowResidual_row]; omega
    · rw [rowLength_eq' _ _ _
        (by simp only [rowLower_eq', OrderedPlanarView.swapRowResidual_column,
              OrderedPlanarView.swapRowResidual_residual]; omega)
        (by simp only [rowUpper_eq', OrderedPlanarView.swapRowResidual_row]; omega)]
      simp only [OrderedPlanarView.swapRowResidual_column,
        OrderedPlanarView.swapRowResidual_residual]; omega
  · refine not_noInternalTwoRow_of layer view.swapRowColumn (layer.rank - 3) ?_ ?_ ?_
    · simp only [rowLower_eq', OrderedPlanarView.swapRowColumn_column,
        OrderedPlanarView.swapRowColumn_residual]; omega
    · simp only [rowUpper_eq', OrderedPlanarView.swapRowColumn_row]; omega
    · rw [rowLength_eq' _ _ _
        (by simp only [rowLower_eq', OrderedPlanarView.swapRowColumn_column,
              OrderedPlanarView.swapRowColumn_residual]; omega)
        (by simp only [rowUpper_eq', OrderedPlanarView.swapRowColumn_row]; omega)]
      simp only [OrderedPlanarView.swapRowColumn_column,
        OrderedPlanarView.swapRowColumn_residual]; omega



private theorem arith_432 (A B C s : Nat) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hlen : min A s = (s - (B + C)) + 2)
    (h0 : min B (s - (s - (B+C))) - ((s - (s - (B+C))) - C) + 1 = 4)
    (h1 : min B (s - ((s - (B+C)) + 1)) - ((s - ((s - (B+C)) + 1)) - C) + 1 = 3)
    (h2 : min B (s - ((s - (B+C)) + 2)) - ((s - ((s - (B+C)) + 2)) - C) + 1 = 2) :
    A = 2 ∧ s = 3 ∧ 3 ≤ B ∧ 3 ≤ C := by omega

private theorem arith_234 (A B C s : Nat) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hlen : min A s = (s - (B + C)) + 2)
    (h0 : min B (s - (s - (B+C))) - ((s - (s - (B+C))) - C) + 1 = 2)
    (h1 : min B (s - ((s - (B+C)) + 1)) - ((s - ((s - (B+C)) + 1)) - C) + 1 = 3)
    (h2 : min B (s - ((s - (B+C)) + 2)) - ((s - ((s - (B+C)) + 2)) - C) + 1 = 4) :
    A = 2 ∧ s = B + C - 1 ∧ 3 ≤ B ∧ 3 ≤ C := by omega

theorem internal_two_of_432 (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hp0 : 0 < layer.capacity 0) (hp1 : 0 < layer.capacity 1) (hp2 : 0 < layer.capacity 2)
    (hr0 : view.rowCoordinate < 3) (hc0 : view.columnCoordinate < 3)
    (hs0 : view.residualCoordinate < 3)
    (h : layer.rowProfile view = [4, 3, 2]) : ¬ layer.NoInternalTwoRow := by
  obtain ⟨hlen, e0, e1, e2⟩ := rowProfile_three' layer view 4 3 2 h
  rw [rowLength_eq' layer view _ (le_refl _) (by omega)] at e0
  rw [rowLength_eq' layer view _ (by omega) (by omega)] at e1
  rw [rowLength_eq' layer view _ (by omega) (by omega)] at e2
  simp only [rowLower_eq', rowUpper_eq'] at hlen e0 e1 e2
  have hposR : 0 < layer.capacity view.rowCoordinate := by interval_cases h' : view.rowCoordinate <;> simpa [h'] using ‹_›
  have hposC : 0 < layer.capacity view.columnCoordinate := by interval_cases h' : view.columnCoordinate <;> simpa [h'] using ‹_›
  have hposS : 0 < layer.capacity view.residualCoordinate := by interval_cases h' : view.residualCoordinate <;> simpa [h'] using ‹_›
  obtain ⟨hA, hs, hB3, hC3⟩ := arith_432 _ _ _ _ hposR hposC hposS (by omega) e0 e1 e2
  refine not_noInternalTwoRow_of layer view.swapRowColumn 2 ?_ ?_ ?_
  · simp only [rowLower_eq', OrderedPlanarView.swapRowColumn_column,
      OrderedPlanarView.swapRowColumn_residual]; omega
  · simp only [rowUpper_eq', OrderedPlanarView.swapRowColumn_row]; omega
  · rw [rowLength_eq' _ _ _
      (by simp only [rowLower_eq', OrderedPlanarView.swapRowColumn_column,
            OrderedPlanarView.swapRowColumn_residual]; omega)
      (by simp only [rowUpper_eq', OrderedPlanarView.swapRowColumn_row]; omega)]
    simp only [OrderedPlanarView.swapRowColumn_column,
      OrderedPlanarView.swapRowColumn_residual]; omega

theorem internal_two_of_234 (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hp0 : 0 < layer.capacity 0) (hp1 : 0 < layer.capacity 1) (hp2 : 0 < layer.capacity 2)
    (hr0 : view.rowCoordinate < 3) (hc0 : view.columnCoordinate < 3)
    (hs0 : view.residualCoordinate < 3)
    (h : layer.rowProfile view = [2, 3, 4]) : ¬ layer.NoInternalTwoRow := by
  obtain ⟨hlen, e0, e1, e2⟩ := rowProfile_three' layer view 2 3 4 h
  rw [rowLength_eq' layer view _ (le_refl _) (by omega)] at e0
  rw [rowLength_eq' layer view _ (by omega) (by omega)] at e1
  rw [rowLength_eq' layer view _ (by omega) (by omega)] at e2
  simp only [rowLower_eq', rowUpper_eq'] at hlen e0 e1 e2
  have hposR : 0 < layer.capacity view.rowCoordinate := by interval_cases h' : view.rowCoordinate <;> simpa [h'] using ‹_›
  have hposC : 0 < layer.capacity view.columnCoordinate := by interval_cases h' : view.columnCoordinate <;> simpa [h'] using ‹_›
  have hposS : 0 < layer.capacity view.residualCoordinate := by interval_cases h' : view.residualCoordinate <;> simpa [h'] using ‹_›
  obtain ⟨hA, hs, hB3, hC3⟩ := arith_234 _ _ _ _ hposR hposC hposS (by omega) e0 e1 e2
  refine not_noInternalTwoRow_of layer view.swapRowColumn
    (layer.capacity view.columnCoordinate - 2) ?_ ?_ ?_
  · simp only [rowLower_eq', OrderedPlanarView.swapRowColumn_column,
      OrderedPlanarView.swapRowColumn_residual]; omega
  · simp only [rowUpper_eq', OrderedPlanarView.swapRowColumn_row]; omega
  · rw [rowLength_eq' _ _ _
      (by simp only [rowLower_eq', OrderedPlanarView.swapRowColumn_column,
            OrderedPlanarView.swapRowColumn_residual]; omega)
      (by simp only [rowUpper_eq', OrderedPlanarView.swapRowColumn_row]; omega)]
    simp only [OrderedPlanarView.swapRowColumn_column,
      OrderedPlanarView.swapRowColumn_residual]; omega



theorem smallFactorStar_implies_internal_two (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hdim : layer.dimension = 3)
    (left right : Vertex) (h : layer.SmallFactorStar left right) :
    ¬ layer.NoInternalTwoRow := by
  obtain ⟨-, -, -, -, -, view, -, lit, hlit, hmatch⟩ := h
  have hprof : layer.rowProfile view = lit.profile := hmatch.1
  have hp0 : 0 < layer.capacity 0 := hpositive ⟨0, by omega⟩
  have hp1 : 0 < layer.capacity 1 := hpositive ⟨1, by omega⟩
  have hp2 : 0 < layer.capacity 2 := hpositive ⟨2, by omega⟩
  have hr : view.rowCoordinate < 3 := by cases view <;> decide
  have hc : view.columnCoordinate < 3 := by cases view <;> decide
  have hs : view.residualCoordinate < 3 := by cases view <;> decide
  fin_cases hlit <;>
    simp only [] at hprof <;>
    first
      | exact internal_two_of_middle_two_three layer view _ _ hprof
      | exact internal_two_of_four_second layer view _ _ _ hprof
      | exact internal_two_of_four_third layer view _ _ _ hprof
      | exact internal_two_of_333 layer view hp0 hp1 hp2 hr hc hs hprof
      | exact internal_two_of_432 layer view hp0 hp1 hp2 hr hc hs hprof
      | exact internal_two_of_234 layer view hp0 hp1 hp2 hr hc hs hprof

/-- Corollary 7.1 follows from Theorem 1.3 by ruling out exceptional pairs using (7.1). -/
theorem corollary_2_3_sharp_of (h : PlanarCharacterizationStatement)
    (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    layer.HamiltonConnected ↔ layer.NoInternalTwoRow := by
  rw [corollary_2_3_of h layer hpositive hproper hdimension]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨fun ⟨l, r, hstar⟩ =>
      smallFactorStar_implies_internal_two layer hpositive hdimension l r hstar h, h⟩

/-- **Corollary 7.1** (the sharp form of `corollary_2_3`).  The exceptional clause is redundant. -/
theorem corollary_2_3_sharp (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3) :
    layer.HamiltonConnected ↔ layer.NoInternalTwoRow :=
  corollary_2_3_sharp_of PeelRoute.theorem_6_8 layer hpositive hproper hdimension

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
