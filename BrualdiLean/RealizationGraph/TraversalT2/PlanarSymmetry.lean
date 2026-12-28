/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarCuts
import Mathlib.Tactic

/-! # Traversal T2: coordinate symmetries of planar layers -/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace OrderedPlanarView

/-- Read a three-coordinate word in the row/column/residual order of a view. -/
def permuteWord (view : OrderedPlanarView) (word : List Nat) : List Nat :=
  [word.getD view.rowCoordinate 0,
    word.getD view.columnCoordinate 0,
    word.getD view.residualCoordinate 0]

/-- Return a word written in view order to displayed coordinate order. -/
def restoreWord (view : OrderedPlanarView) (word : List Nat) : List Nat :=
  match view with
  | .view012 => [word.getD 0 0, word.getD 1 0, word.getD 2 0]
  | .view021 => [word.getD 0 0, word.getD 2 0, word.getD 1 0]
  | .view102 => [word.getD 1 0, word.getD 0 0, word.getD 2 0]
  | .view120 => [word.getD 2 0, word.getD 0 0, word.getD 1 0]
  | .view201 => [word.getD 1 0, word.getD 2 0, word.getD 0 0]
  | .view210 => [word.getD 2 0, word.getD 1 0, word.getD 0 0]

/-- The inverse coordinate ordering. -/
def inverse : OrderedPlanarView → OrderedPlanarView
  | .view012 => .view012
  | .view021 => .view021
  | .view102 => .view102
  | .view120 => .view201
  | .view201 => .view120
  | .view210 => .view210

/-- The displayed coordinate read at a coordinate of the permuted word. -/
def toDisplayedIndex (view : OrderedPlanarView) (index : Nat) : Nat :=
  if index = 0 then view.rowCoordinate
  else if index = 1 then view.columnCoordinate
  else if index = 2 then view.residualCoordinate
  else index

/-- The position occupied by a displayed coordinate in the permuted word. -/
def fromDisplayedIndex (view : OrderedPlanarView) (index : Nat) : Nat :=
  view.inverse.toDisplayedIndex index

@[simp] theorem length_permuteWord (view : OrderedPlanarView) (word : List Nat) :
    (view.permuteWord word).length = 3 := by
  rfl

@[simp] theorem length_restoreWord (view : OrderedPlanarView) (word : List Nat) :
    (view.restoreWord word).length = 3 := by
  cases view <;> rfl

@[simp] theorem getD_permuteWord_zero (view : OrderedPlanarView) (word : List Nat) :
    (view.permuteWord word).getD 0 0 = word.getD view.rowCoordinate 0 := by
  rfl

@[simp] theorem getD_permuteWord_one (view : OrderedPlanarView) (word : List Nat) :
    (view.permuteWord word).getD 1 0 = word.getD view.columnCoordinate 0 := by
  rfl

@[simp] theorem getD_permuteWord_two (view : OrderedPlanarView) (word : List Nat) :
    (view.permuteWord word).getD 2 0 = word.getD view.residualCoordinate 0 := by
  rfl

theorem restoreWord_permuteWord (view : OrderedPlanarView) (word : List Nat)
    (hlength : word.length = 3) :
    view.restoreWord (view.permuteWord word) = word := by
  rcases List.length_eq_three.mp hlength with ⟨first, second, third, rfl⟩
  cases view <;> rfl

theorem permuteWord_restoreWord (view : OrderedPlanarView) (word : List Nat)
    (hlength : word.length = 3) :
    view.permuteWord (view.restoreWord word) = word := by
  rcases List.length_eq_three.mp hlength with ⟨first, second, third, rfl⟩
  cases view <;> rfl

@[simp] theorem inverse_inverse (view : OrderedPlanarView) :
    view.inverse.inverse = view := by
  cases view <;> rfl

theorem toDisplayedIndex_lt_three (view : OrderedPlanarView) (index : Nat)
    (hindex : index < 3) :
    view.toDisplayedIndex index < 3 := by
  interval_cases index <;> cases view <;>
    simp [toDisplayedIndex, rowCoordinate, columnCoordinate, residualCoordinate]

theorem fromDisplayedIndex_lt_three (view : OrderedPlanarView) (index : Nat)
    (hindex : index < 3) :
    view.fromDisplayedIndex index < 3 := by
  exact view.inverse.toDisplayedIndex_lt_three index hindex

theorem fromDisplayedIndex_toDisplayedIndex (view : OrderedPlanarView)
    (index : Nat) (hindex : index < 3) :
    view.fromDisplayedIndex (view.toDisplayedIndex index) = index := by
  interval_cases index <;> cases view <;>
    simp [fromDisplayedIndex, inverse, toDisplayedIndex, rowCoordinate,
      columnCoordinate, residualCoordinate]

theorem toDisplayedIndex_fromDisplayedIndex (view : OrderedPlanarView)
    (index : Nat) (hindex : index < 3) :
    view.toDisplayedIndex (view.fromDisplayedIndex index) = index := by
  interval_cases index <;> cases view <;>
    simp [fromDisplayedIndex, inverse, toDisplayedIndex, rowCoordinate,
      columnCoordinate, residualCoordinate]

theorem permuteWord_inverse_permuteWord (view : OrderedPlanarView)
    (word : List Nat) (hlength : word.length = 3) :
    view.inverse.permuteWord (view.permuteWord word) = word := by
  rcases List.length_eq_three.mp hlength with ⟨first, second, third, rfl⟩
  cases view <;> rfl

end OrderedPlanarView

namespace BoundedCompositionLayer

/-- The same planar box and rank, displayed in a chosen view order. -/
def permute (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) : BoundedCompositionLayer where
  capacities := view.permuteWord layer.capacities
  rank := layer.rank

@[simp] theorem permute_dimension (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) :
    (layer.permute view).dimension = 3 := by
  rfl

@[simp] theorem permute_rank (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) :
    (layer.permute view).rank = layer.rank := by
  rfl

@[simp] theorem permute_capacity_zero (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) :
    (layer.permute view).capacity 0 = layer.capacity view.rowCoordinate := by
  rfl

@[simp] theorem permute_capacity_one (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) :
    (layer.permute view).capacity 1 = layer.capacity view.columnCoordinate := by
  rfl

@[simp] theorem permute_capacity_two (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) :
    (layer.permute view).capacity 2 = layer.capacity view.residualCoordinate := by
  rfl

theorem isVertex_permuteWord (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    (layer.permute view).IsVertex (view.permuteWord word) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rw [isVertex_iff_of_three_capacities layer word a b c hcapacities] at hword
  rcases hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  cases view <;>
    simp [permute, OrderedPlanarView.permuteWord, IsVertex, vertices, boundedWords,
      hcapacities, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate] <;>
    omega

theorem isVertex_restoreWord (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (word : Vertex)
    (hdimension : layer.dimension = 3)
    (hword : (layer.permute view).IsVertex word) :
    layer.IsVertex (view.restoreWord word) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  have hlength : word.length = 3 :=
    (layer.permute view).isVertex_length word hword
  rcases List.length_eq_three.mp hlength with ⟨x, y, z, rfl⟩
  cases view <;>
    simp [IsVertex, vertices, boundedWords, permute,
      OrderedPlanarView.permuteWord, OrderedPlanarView.restoreWord,
      hcapacities, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate, OrderedPlanarView.residualCoordinate]
      at hword ⊢ <;>
    omega

theorem permute_totalCapacity (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (hdimension : layer.dimension = 3) :
    (layer.permute view).totalCapacity = layer.totalCapacity := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  cases view <;>
    simp [permute, OrderedPlanarView.permuteWord, totalCapacity, hcapacities,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] <;>
    omega

theorem permute_positiveCapacities (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (hdimension : layer.dimension = 3)
    (hpositive : layer.PositiveCapacities) :
    (layer.permute view).PositiveCapacities := by
  intro index
  have hindex : index.1 < 3 := by simpa using index.2
  interval_cases index.1 <;>
    simp only [permute_capacity_zero, permute_capacity_one, permute_capacity_two] <;>
    first
    | exact hpositive ⟨view.rowCoordinate, by
        cases view <;> simp [hdimension, OrderedPlanarView.rowCoordinate]⟩
    | exact hpositive ⟨view.columnCoordinate, by
        cases view <;> simp [hdimension, OrderedPlanarView.columnCoordinate]⟩
    | exact hpositive ⟨view.residualCoordinate, by
        cases view <;> simp [hdimension, OrderedPlanarView.residualCoordinate]⟩

theorem permute_properRank (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (hdimension : layer.dimension = 3)
    (hproper : layer.ProperRank) :
    (layer.permute view).ProperRank := by
  simpa [ProperRank, permute_totalCapacity layer view hdimension] using hproper

theorem permute_inverse (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (hdimension : layer.dimension = 3) :
    (layer.permute view).permute view.inverse = layer := by
  rcases layer with ⟨capacities, rank⟩
  change capacities.length = 3 at hdimension
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, rfl⟩
  cases view <;> rfl

theorem coordinate_permuteWord (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (word : Vertex) (index : Nat)
    (hindex : index < 3) :
    (layer.permute view).coordinate (view.permuteWord word) index =
      layer.coordinate word (view.toDisplayedIndex index) := by
  interval_cases index <;> cases view <;>
    rfl

theorem unitTransfer_permuteWord (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (source target : Vertex)
    (hdimension : layer.dimension = 3) :
    layer.UnitTransfer source target →
      (layer.permute view).UnitTransfer (view.permuteWord source)
        (view.permuteWord target) := by
  intro htransfer
  simp only [UnitTransfer, unitTransferB, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at htransfer ⊢
  obtain ⟨gain, hgain, loss, hloss,
    ⟨⟨hne, hgainEq⟩, hlossEq⟩, hother⟩ := htransfer
  have hgainLt : gain < 3 := by
    simpa [hdimension] using (List.mem_range.mp hgain)
  have hlossLt : loss < 3 := by
    simpa [hdimension] using (List.mem_range.mp hloss)
  let newGain := view.fromDisplayedIndex gain
  let newLoss := view.fromDisplayedIndex loss
  have hnewGainLt : newGain < 3 := view.fromDisplayedIndex_lt_three gain hgainLt
  have hnewLossLt : newLoss < 3 := view.fromDisplayedIndex_lt_three loss hlossLt
  refine ⟨newGain, by simpa using hnewGainLt, newLoss, by simpa using hnewLossLt,
    ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro hequal
    apply hne
    have := congrArg view.toDisplayedIndex hequal
    simpa [newGain, newLoss,
      view.toDisplayedIndex_fromDisplayedIndex gain hgainLt,
      view.toDisplayedIndex_fromDisplayedIndex loss hlossLt] using this
  · rw [coordinate_permuteWord layer view target newGain hnewGainLt,
      coordinate_permuteWord layer view source newGain hnewGainLt,
      show view.toDisplayedIndex newGain = gain by
        simpa [newGain] using view.toDisplayedIndex_fromDisplayedIndex gain hgainLt]
    exact hgainEq
  · rw [coordinate_permuteWord layer view source newLoss hnewLossLt,
      coordinate_permuteWord layer view target newLoss hnewLossLt,
      show view.toDisplayedIndex newLoss = loss by
        simpa [newLoss] using view.toDisplayedIndex_fromDisplayedIndex loss hlossLt]
    exact hlossEq
  · intro current hcurrent
    have hcurrentLt : current < 3 := by
      simpa using (List.mem_range.mp hcurrent)
    let oldCurrent := view.toDisplayedIndex current
    have holdCurrentLt : oldCurrent < 3 :=
      view.toDisplayedIndex_lt_three current hcurrentLt
    have holdCurrentMem : oldCurrent ∈ List.range layer.dimension := by
      rw [List.mem_range, hdimension]
      exact holdCurrentLt
    have hold := hother oldCurrent holdCurrentMem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hold
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases hold with hspecial | hequal
    · left
      rcases hspecial with hgainCurrent | hlossCurrent
      · left
        have := congrArg view.fromDisplayedIndex hgainCurrent
        simpa [oldCurrent, newGain,
          view.fromDisplayedIndex_toDisplayedIndex current hcurrentLt] using this
      · right
        have := congrArg view.fromDisplayedIndex hlossCurrent
        simpa [oldCurrent, newLoss,
          view.fromDisplayedIndex_toDisplayedIndex current hcurrentLt] using this
    · right
      rw [coordinate_permuteWord layer view source current hcurrentLt,
        coordinate_permuteWord layer view target current hcurrentLt]
      exact hequal

theorem unitTransfer_permuteWord_iff (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (source target : Vertex)
    (hdimension : layer.dimension = 3)
    (hsourceLength : source.length = 3) (htargetLength : target.length = 3) :
    (layer.permute view).UnitTransfer (view.permuteWord source)
        (view.permuteWord target) ↔
      layer.UnitTransfer source target := by
  constructor
  · intro htransfer
    have hinverse := unitTransfer_permuteWord (layer.permute view) view.inverse
      (view.permuteWord source) (view.permuteWord target) (by simp) htransfer
    rw [permute_inverse layer view hdimension,
      view.permuteWord_inverse_permuteWord source hsourceLength,
      view.permuteWord_inverse_permuteWord target htargetLength] at hinverse
    exact hinverse
  · exact unitTransfer_permuteWord layer view source target hdimension

theorem adjacent_permuteWord_iff (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (source target : Vertex)
    (hdimension : layer.dimension = 3)
    (hsourceLength : source.length = 3) (htargetLength : target.length = 3) :
    (layer.permute view).Adjacent (view.permuteWord source)
        (view.permuteWord target) ↔
      layer.Adjacent source target := by
  constructor
  · intro hadjacent
    refine ⟨?_, ?_, ?_⟩
    · have hsource := isVertex_restoreWord layer view (view.permuteWord source)
        hdimension hadjacent.1
      simpa only [view.restoreWord_permuteWord source hsourceLength] using hsource
    · have htarget := isVertex_restoreWord layer view (view.permuteWord target)
        hdimension hadjacent.2.1
      simpa only [view.restoreWord_permuteWord target htargetLength] using htarget
    · rcases hadjacent.2.2 with hforward | hbackward
      · exact Or.inl ((unitTransfer_permuteWord_iff layer view source target
          hdimension hsourceLength htargetLength).1 hforward)
      · exact Or.inr ((unitTransfer_permuteWord_iff layer view target source
          hdimension htargetLength hsourceLength).1 hbackward)
  · intro hadjacent
    exact ⟨isVertex_permuteWord layer view source hdimension hadjacent.1,
      isVertex_permuteWord layer view target hdimension hadjacent.2.1,
      hadjacent.2.2.imp
        ((unitTransfer_permuteWord_iff layer view source target
          hdimension hsourceLength htargetLength).2)
        ((unitTransfer_permuteWord_iff layer view target source
          hdimension htargetLength hsourceLength).2)⟩

/-- Coordinate permutation is a bijection of the actual finite vertex sets. -/
def planarVertexEquiv (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (hdimension : layer.dimension = 3) :
    {word : Vertex // layer.IsVertex word} ≃
      {word : Vertex // (layer.permute view).IsVertex word} where
  toFun word :=
    ⟨view.permuteWord word.1,
      isVertex_permuteWord layer view word.1 hdimension word.2⟩
  invFun word :=
    ⟨view.restoreWord word.1,
      isVertex_restoreWord layer view word.1 hdimension word.2⟩
  left_inv word := by
    apply Subtype.ext
    exact view.restoreWord_permuteWord word.1
      ((layer.isVertex_length word.1 word.2).trans hdimension)
  right_inv word := by
    apply Subtype.ext
    exact view.permuteWord_restoreWord word.1
      ((layer.permute view).isVertex_length word.1 word.2)

theorem planarVertexEquiv_preserves_adjacency
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (hdimension : layer.dimension = 3)
    (source target : {word : Vertex // layer.IsVertex word}) :
    (layer.permute view).Adjacent
        (planarVertexEquiv layer view hdimension source).1
        (planarVertexEquiv layer view hdimension target).1 ↔
      layer.Adjacent source.1 target.1 := by
  exact adjacent_permuteWord_iff layer view source.1 target.1 hdimension
    ((layer.isVertex_length source.1 source.2).trans hdimension)
    ((layer.isVertex_length target.1 target.2).trans hdimension)

@[simp] theorem permute_rowLower_view012 (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) :
    (layer.permute view).rowLower .view012 = layer.rowLower view := by
  rfl

@[simp] theorem permute_rowUpper_view012 (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) :
    (layer.permute view).rowUpper .view012 = layer.rowUpper view := by
  rfl

@[simp] theorem permute_columnLower_view012 (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (row : Nat) :
    (layer.permute view).columnLower .view012 row =
      layer.columnLower view row := by
  rfl

@[simp] theorem permute_columnUpper_view012 (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (row : Nat) :
    (layer.permute view).columnUpper .view012 row =
      layer.columnUpper view row := by
  rfl

@[simp] theorem permute_rowLength_view012 (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (row : Nat) :
    (layer.permute view).rowLength .view012 row = layer.rowLength view row := by
  rfl

@[simp] theorem permute_rowValues_view012 (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) :
    (layer.permute view).rowValues .view012 = layer.rowValues view := by
  rfl

@[simp] theorem permute_rowProfile_view012 (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) :
    (layer.permute view).rowProfile .view012 = layer.rowProfile view := by
  rfl

@[simp] theorem permute_rowPosition_view012 (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (word : Vertex) :
    (layer.permute view).rowPosition .view012 (view.permuteWord word) =
      layer.rowPosition view word := by
  rfl

/-- The complementary-rank layer in the same displayed capacity box. -/
def globalComplement (layer : BoundedCompositionLayer) :
    BoundedCompositionLayer where
  capacities := layer.capacities
  rank := layer.totalCapacity - layer.rank

/-- Complement every displayed coordinate inside its capacity interval. -/
def complementWord (layer : BoundedCompositionLayer) (word : Vertex) : Vertex :=
  layer.capacities.zipWith (fun capacity entry => capacity - entry) word

@[simp] theorem globalComplement_capacities (layer : BoundedCompositionLayer) :
    layer.globalComplement.capacities = layer.capacities := by
  rfl

@[simp] theorem globalComplement_dimension (layer : BoundedCompositionLayer) :
    layer.globalComplement.dimension = layer.dimension := by
  rfl

@[simp] theorem globalComplement_totalCapacity (layer : BoundedCompositionLayer) :
    layer.globalComplement.totalCapacity = layer.totalCapacity := by
  rfl

@[simp] theorem globalComplement_rank (layer : BoundedCompositionLayer) :
    layer.globalComplement.rank = layer.totalCapacity - layer.rank := by
  rfl

theorem globalComplement_positiveCapacities (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) :
    layer.globalComplement.PositiveCapacities := by
  exact hpositive

theorem globalComplement_properRank (layer : BoundedCompositionLayer)
    (hproper : layer.ProperRank) :
    layer.globalComplement.ProperRank := by
  rw [ProperRank] at hproper ⊢
  simp only [globalComplement_rank, globalComplement_totalCapacity]
  omega

theorem coordinate_le_capacity_of_isVertex_of_dimension_three
    (layer : BoundedCompositionLayer) (word : Vertex) (index : Nat)
    (hdimension : layer.dimension = 3) (hindex : index < 3)
    (hword : layer.IsVertex word) :
    layer.coordinate word index ≤ layer.capacity index := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rw [isVertex_iff_of_three_capacities layer word a b c hcapacities] at hword
  rcases hword with ⟨x, hx, y, hy, z, hz, rfl, _⟩
  interval_cases index <;>
    simpa [coordinate, capacity, hcapacities]

theorem coordinate_complementWord (layer : BoundedCompositionLayer)
    (word : Vertex) (index : Nat) (hdimension : layer.dimension = 3)
    (hwordLength : word.length = 3) (hindex : index < 3) :
    layer.globalComplement.coordinate (layer.complementWord word) index =
      layer.capacity index - layer.coordinate word index := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rcases List.length_eq_three.mp hwordLength with ⟨x, y, z, rfl⟩
  interval_cases index <;>
    simp [complementWord, coordinate, capacity, hcapacities]

theorem isVertex_complementWord (layer : BoundedCompositionLayer)
    (word : Vertex) (hdimension : layer.dimension = 3)
    (hword : layer.IsVertex word) :
    layer.globalComplement.IsVertex (layer.complementWord word) := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rw [isVertex_iff_of_three_capacities layer word a b c hcapacities] at hword
  rcases hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  rw [isVertex_iff_of_three_capacities layer.globalComplement
    (layer.complementWord [x, y, z]) a b c (by exact hcapacities)]
  refine ⟨a - x, Nat.sub_le _ _, b - y, Nat.sub_le _ _, c - z,
    Nat.sub_le _ _, ?_, ?_⟩
  · simp [complementWord, hcapacities]
  · simp [globalComplement, totalCapacity, hcapacities]
    omega

theorem complementWord_complementWord (layer : BoundedCompositionLayer)
    (word : Vertex) (hdimension : layer.dimension = 3)
    (hword : layer.IsVertex word) :
    layer.globalComplement.complementWord (layer.complementWord word) = word := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rw [isVertex_iff_of_three_capacities layer word a b c hcapacities] at hword
  rcases hword with ⟨x, hx, y, hy, z, hz, rfl, _⟩
  simp [globalComplement, complementWord, hcapacities]
  omega

theorem globalComplement_globalComplement (layer : BoundedCompositionLayer)
    (hrank : layer.rank ≤ layer.totalCapacity) :
    layer.globalComplement.globalComplement = layer := by
  cases layer with
  | mk capacities rank =>
      simp [globalComplement, totalCapacity] at hrank ⊢
      omega

theorem unitTransfer_complementWord_reverse
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (htransfer : layer.UnitTransfer source target) :
    layer.globalComplement.UnitTransfer
      (layer.complementWord target) (layer.complementWord source) := by
  have hsourceLength := (layer.isVertex_length source hsource).trans hdimension
  have htargetLength := (layer.isVertex_length target htarget).trans hdimension
  simp only [UnitTransfer, unitTransferB, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at htransfer ⊢
  obtain ⟨gain, hgain, loss, hloss,
    ⟨⟨hne, hgainEq⟩, hlossEq⟩, hother⟩ := htransfer
  have hgainLt : gain < 3 := by
    simpa [hdimension] using (List.mem_range.mp hgain)
  have hlossLt : loss < 3 := by
    simpa [hdimension] using (List.mem_range.mp hloss)
  refine ⟨gain, by simpa [hdimension] using hgain, loss,
    by simpa [hdimension] using hloss, ⟨⟨hne, ?_⟩, ?_⟩, ?_⟩
  · rw [coordinate_complementWord layer source gain hdimension hsourceLength hgainLt,
      coordinate_complementWord layer target gain hdimension htargetLength hgainLt]
    have htargetBound := coordinate_le_capacity_of_isVertex_of_dimension_three
      layer target gain hdimension hgainLt htarget
    omega
  · rw [coordinate_complementWord layer target loss hdimension htargetLength hlossLt,
      coordinate_complementWord layer source loss hdimension hsourceLength hlossLt]
    have hsourceBound := coordinate_le_capacity_of_isVertex_of_dimension_three
      layer source loss hdimension hlossLt hsource
    omega
  · intro current hcurrent
    have hcurrentLt : current < 3 := by
      simpa [hdimension] using (List.mem_range.mp hcurrent)
    have hold := hother current (by simpa [hdimension] using hcurrent)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hold ⊢
    rcases hold with hspecial | hequal
    · exact Or.inl hspecial
    · right
      rw [coordinate_complementWord layer target current hdimension
          htargetLength hcurrentLt,
        coordinate_complementWord layer source current hdimension
          hsourceLength hcurrentLt,
        hequal]

theorem adjacent_complementWord (layer : BoundedCompositionLayer)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hadjacent : layer.Adjacent source target) :
    layer.globalComplement.Adjacent
      (layer.complementWord source) (layer.complementWord target) := by
  refine ⟨isVertex_complementWord layer source hdimension hadjacent.1,
    isVertex_complementWord layer target hdimension hadjacent.2.1, ?_⟩
  rcases hadjacent.2.2 with hforward | hbackward
  · exact Or.inr (unitTransfer_complementWord_reverse layer source target
      hdimension hadjacent.1 hadjacent.2.1 hforward)
  · exact Or.inl (unitTransfer_complementWord_reverse layer target source
      hdimension hadjacent.2.1 hadjacent.1 hbackward)

theorem adjacent_complementWord_iff (layer : BoundedCompositionLayer)
    (source target : Vertex) (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hrank : layer.rank ≤ layer.totalCapacity) :
    layer.globalComplement.Adjacent
        (layer.complementWord source) (layer.complementWord target) ↔
      layer.Adjacent source target := by
  constructor
  · intro hadjacent
    have hback := adjacent_complementWord layer.globalComplement
      (layer.complementWord source) (layer.complementWord target)
      (by simpa using hdimension) hadjacent
    rw [globalComplement_globalComplement layer hrank,
      complementWord_complementWord layer source hdimension hsource,
      complementWord_complementWord layer target hdimension htarget] at hback
    exact hback
  · exact adjacent_complementWord layer source target hdimension

theorem rowPosition_complementWord_row (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    (layer.globalComplement.rowPosition view
        (layer.complementWord word)).row =
      (layer.rowUpper view - layer.rowLower view) -
        (layer.rowPosition view word).row := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rw [isVertex_iff_of_three_capacities layer word a b c hcapacities] at hword
  rcases hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  cases view <;>
    simp [rowPosition, rowLower, rowUpper, globalComplement, totalCapacity,
      complementWord, coordinate, capacity, hcapacities,
      OrderedPlanarView.rowCoordinate, OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] <;>
    omega

theorem rowPosition_complementWord_column (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (word : Vertex)
    (hdimension : layer.dimension = 3) (hword : layer.IsVertex word) :
    (layer.globalComplement.rowPosition view
        (layer.complementWord word)).column =
      (layer.rowLength view (layer.coordinate word view.rowCoordinate) - 1) -
        (layer.rowPosition view word).column := by
  rcases List.length_eq_three.mp hdimension with ⟨a, b, c, hcapacities⟩
  rw [isVertex_iff_of_three_capacities layer word a b c hcapacities] at hword
  rcases hword with ⟨x, hx, y, hy, z, hz, rfl, hsum⟩
  cases view <;>
    simp [rowPosition, rowLength, rowLower, rowUpper, columnLower, columnUpper,
      globalComplement, totalCapacity, complementWord, coordinate, capacity,
      hcapacities, OrderedPlanarView.rowCoordinate,
      OrderedPlanarView.columnCoordinate,
      OrderedPlanarView.residualCoordinate] <;>
    split_ifs <;>
    omega

end BoundedCompositionLayer

def LiteralOrientation.complement : LiteralOrientation → LiteralOrientation
  | .original => .reversed
  | .reversed => .original
  | .palindromic => .palindromic

/-- The row/column reversal induced by global complement on one profile. -/
def complementPosition (profile : List Nat) (position : RowPosition) : RowPosition where
  row := profile.length - 1 - position.row
  column := profile.getD position.row 0 - 1 - position.column

/-- A table row and its unordered endpoint-pair image under global complement. -/
def BadStarLiteralRow.IsComplementPartner
    (literal partner : BadStarLiteralRow) : Prop :=
  partner.template = literal.template ∧
  partner.orientation = literal.orientation.complement ∧
  partner.profile = literal.profile.reverse ∧
  ((partner.first = complementPosition literal.profile literal.first ∧
      partner.second = complementPosition literal.profile literal.second) ∨
    (partner.first = complementPosition literal.profile literal.second ∧
      partner.second = complementPosition literal.profile literal.first))

instance (literal partner : BadStarLiteralRow) :
    Decidable (literal.IsComplementPartner partner) := by
  unfold BadStarLiteralRow.IsComplementPartner
  infer_instance

/-- Executable exact-closure check: every stored row has exactly one stored
complement partner after forgetting endpoint order. -/
def badStarLiteralTableExactlyComplementClosedB : Bool :=
  badStarLiteralRows.all fun literal =>
    decide ((badStarLiteralRows.filter fun partner =>
      decide (literal.IsComplementPartner partner)).length = 1)

theorem badStarLiteralRows_length : badStarLiteralRows.length = 18 := by
  decide

theorem badStarLiteralRows_nodup : badStarLiteralRows.Nodup := by
  decide

theorem badStarLiteralTableExactlyComplementClosedB_eq_true :
    badStarLiteralTableExactlyComplementClosedB = true := by
  decide

theorem badStarLiteralRows_complement_closed :
    ∀ literal : BadStarLiteralRow,
      literal ∈ badStarLiteralRows →
      ∃ partner : BadStarLiteralRow,
        partner ∈ badStarLiteralRows ∧ literal.IsComplementPartner partner := by
  intro literal hliteral
  have hcertificate := badStarLiteralTableExactlyComplementClosedB_eq_true
  simp only [badStarLiteralTableExactlyComplementClosedB, List.all_eq_true,
    decide_eq_true_eq] at hcertificate
  have hone := hcertificate literal hliteral
  have hnonempty :
      (badStarLiteralRows.filter fun partner =>
        decide (literal.IsComplementPartner partner)).length ≠ 0 := by
    omega
  have hneNil :
      (badStarLiteralRows.filter fun partner =>
        decide (literal.IsComplementPartner partner)) ≠ [] := by
    intro hequal
    rw [hequal] at hnonempty
    exact hnonempty rfl
  obtain ⟨partner, hpartner⟩ :=
    (badStarLiteralRows.filter fun partner =>
      decide (literal.IsComplementPartner partner)).exists_mem_of_ne_nil hneNil
  refine ⟨partner, ?_, ?_⟩
  · exact List.mem_of_mem_filter hpartner
  · simpa only [decide_eq_true_eq] using (List.mem_filter.mp hpartner).2

theorem mem_orderedPlanarViews (view : OrderedPlanarView) :
    view ∈ orderedPlanarViews := by
  cases view <;> simp [orderedPlanarViews]

end BrualdiInterchange.TraversalT2
