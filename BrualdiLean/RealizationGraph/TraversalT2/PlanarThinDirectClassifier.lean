/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarThinSelectionRepair
import BrualdiLean.RealizationGraph.TraversalT2.PlanarSelection

/-! # Traversal T2: bounded direct thin-rail source classifier

This build-hygiene module isolates the finite direct certificates and their
computational carriers from the semantic rescue proofs.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

inductive AppendixAReason where
  | clear
  | equality
  | corridor
  | smallFactor
deriving DecidableEq, Repr, Inhabited

def decodeAppendixAReason : Char → AppendixAReason
  | 'E' => .equality
  | 'C' => .corridor
  | 'S' => .smallFactor
  | _ => .clear

def decodeAppendixAWord (text : String) : List AppendixAReason :=
  text.toList.map decodeAppendixAReason

/-- The six row profiles of one concrete half, cached once before terminal
pairs are examined. -/
structure ValueFiveViewProfile where
  view : OrderedPlanarView
  profile : List Nat

def valueFiveProfiles (layer : BoundedCompositionLayer) :
    Array ValueFiveViewProfile :=
  (orderedPlanarViews.map fun view =>
    ({ view, profile := layer.rowProfile view } :
      ValueFiveViewProfile)).toArray

/-- Adjacency without repeating vertex-list membership checks.  Every caller
supplies entries of a cached concrete vertex array. -/
def valueFiveAdjacentB (layer : BoundedCompositionLayer)
    (left right : Vertex) : Bool :=
  layer.unitTransferB left right || layer.unitTransferB right left

/-- The computational core of `Corridor`; the dimension and vertex facts are
shared by the cached carrier and are restored by the reflection lemma. -/
def valueFiveCorridorCoreB (layer : BoundedCompositionLayer)
    (left right : Vertex) : Bool :=
  decide (left ≠ right) &&
  orderedPlanarViews.any fun view =>
    decide (layer.coordinate left view.rowCoordinate =
      layer.coordinate right view.rowCoordinate) &&
    decide (layer.rowLower view <
      layer.coordinate left view.rowCoordinate) &&
    decide (layer.coordinate left view.rowCoordinate < layer.rowUpper view) &&
    decide (layer.rowLength view
      (layer.coordinate left view.rowCoordinate) = 2)

/-- The computational core of `SmallFactorStar`, using the six cached
profiles and the literal eighteen-row table. -/
def valueFiveSmallFactorCoreB (layer : BoundedCompositionLayer)
    (profiles : Array ValueFiveViewProfile) (left right : Vertex) : Bool :=
  decide (left ≠ right) &&
  !valueFiveAdjacentB layer left right &&
  profiles.any fun cached =>
    badStarLiteralRows.any fun literal =>
      decide (cached.profile = literal.profile) &&
      ((decide (layer.rowPosition cached.view left = literal.first) &&
          decide (layer.rowPosition cached.view right = literal.second)) ||
        (decide (layer.rowPosition cached.view left = literal.second) &&
          decide (layer.rowPosition cached.view right = literal.first)))

/-- Executable first-applicable E/C/S reason on cached concrete vertices. -/
def valueFiveReasonAt (layer : BoundedCompositionLayer)
    (profiles : Array ValueFiveViewProfile) (first second : Vertex) :
    AppendixAReason :=
  if first = second then .equality
  else if valueFiveCorridorCoreB layer first second then .corridor
  else if valueFiveSmallFactorCoreB layer profiles first second then
    .smallFactor
  else .clear

structure DirectExtremeWordRecord where
  minimumSide : Bool
  length : Nat
  depth : Nat
  column : Int
  capacity0 : Nat
  capacity1 : Nat
  capacity2 : Nat
  rank : Nat
  reasons : List AppendixAReason
deriving DecidableEq, Repr

def directExtremeWordRecord
    (presentation : SmallActivePresentation) (minimumSide : Bool)
    (terminal : Vertex) : DirectExtremeWordRecord :=
  let half := presentation.layer
  let row := if minimumSide then 0 else half.capacity 0
  let length := half.rowLength .view012 row
  let interface (index : Fin length) := half.canonicalRowVertex row index
  let reasons := (List.finRange length).map fun index =>
    if minimumSide then
      valueFiveReasonAt half (valueFiveProfiles half)
        (interface index) terminal
    else
      valueFiveReasonAt half (valueFiveProfiles half)
        terminal (interface index)
  { minimumSide
    length
    depth := if minimumSide then half.coordinate terminal 0
      else half.capacity 0 - half.coordinate terminal 0
    column := (half.coordinate terminal 1 : Int) -
      (half.columnLower .view012 row : Int)
    capacity0 := half.capacity 0
    capacity1 := half.capacity 1
    capacity2 := half.capacity 2
    rank := half.rank
    reasons }

def directExtremeWordRecords : List DirectExtremeWordRecord :=
  (eligibleSmallActivePresentations.flatMap fun presentation =>
    presentation.layer.vertices.flatMap fun terminal =>
      [directExtremeWordRecord presentation false terminal,
        directExtremeWordRecord presentation true terminal]).filter fun record =>
          decide (2 ≤ record.length ∧ record.length ≤ 4) &&
            decide (.smallFactor ∈ record.reasons)

inductive DirectSaturationCell where
  | zeroZeroA | zeroZeroB | zeroZeroC | zeroZeroD
  | oneOneA | oneOneB | oneOneC | oneOneD
  | oneZeroA | oneZeroB | oneZeroC | oneZeroD
  | zeroOneA | zeroOneB | zeroOneC | zeroOneD
deriving DecidableEq, Repr, Fintype

def DirectSaturationCell.lowerText :
    DirectSaturationCell → String
  | .zeroZeroA => ".EE"
  | .zeroZeroB => "...EE"
  | .zeroZeroC | .zeroZeroD => "CCC.."
  | .oneOneA => "EE."
  | .oneOneB | .oneOneC => "..CCC"
  | .oneOneD => "EE..."
  | .oneZeroA | .oneZeroB => "..EE"
  | .oneZeroC | .oneZeroD => "EE.."
  | .zeroOneA => ".CCC"
  | .zeroOneB => "CCC."
  | .zeroOneC => "...CCC"
  | .zeroOneD => "CCC..."

def DirectSaturationCell.upperText :
    DirectSaturationCell → String
  | .zeroZeroA => "EE."
  | .zeroZeroB => "SSCC."
  | .zeroZeroC => "..CCC"
  | .zeroZeroD => "..CCS"
  | .oneOneA => ".EE"
  | .oneOneB => "CCC.."
  | .oneOneC => "SCC.."
  | .oneOneD => ".CCSS"
  | .oneZeroA => "CCC."
  | .oneZeroB => "SCC."
  | .oneZeroC => ".CCC"
  | .oneZeroD => ".CCS"
  | .zeroOneA => "EE.."
  | .zeroOneB => "..EE"
  | .zeroOneC => "SSCC.."
  | .zeroOneD => "..CCSS"

def DirectSaturationCell.lowerLength :
    DirectSaturationCell → Nat
  | .zeroZeroA | .oneOneA | .oneZeroA | .oneZeroB
  | .oneZeroC | .oneZeroD => 2
  | .zeroZeroB | .zeroZeroC | .zeroZeroD
  | .oneOneB | .oneOneC | .oneOneD
  | .zeroOneA | .zeroOneB => 3
  | .zeroOneC | .zeroOneD => 4

def DirectSaturationCell.upperLength :
    DirectSaturationCell → Nat
  | .zeroZeroA | .oneOneA | .zeroOneA | .zeroOneB => 2
  | .zeroZeroB | .zeroZeroC | .zeroZeroD
  | .oneOneB | .oneOneC | .oneOneD
  | .oneZeroA | .oneZeroB | .oneZeroC | .oneZeroD
  | .zeroOneC | .zeroOneD => 3

def DirectSaturationCell.lowerShift :
    DirectSaturationCell → Bool
  | .oneOneA | .oneOneB | .oneOneC | .oneOneD
  | .oneZeroA | .oneZeroB | .oneZeroC | .oneZeroD => true
  | _ => false

def DirectSaturationCell.upperShift :
    DirectSaturationCell → Bool
  | .oneOneA | .oneOneB | .oneOneC | .oneOneD
  | .zeroOneA | .zeroOneB | .zeroOneC | .zeroOneD => true
  | _ => false

def DirectSaturationCell.wholeBad : DirectSaturationCell → Bool
  | .zeroZeroA | .oneOneA
  | .oneZeroA | .oneZeroB | .oneZeroC | .oneZeroD
  | .zeroOneA | .zeroOneB => true
  | _ => false

def DirectSaturationCell.sole : DirectSaturationCell → Bool
  | .zeroZeroA | .zeroZeroC | .oneOneA | .oneOneB
  | .oneZeroA | .oneZeroC | .zeroOneA | .zeroOneB => true
  | _ => false

def DirectSaturationCell.adjacent : DirectSaturationCell → Bool
  | .zeroZeroB | .zeroZeroD | .oneOneC | .oneOneD
  | .zeroOneC | .zeroOneD => true
  | _ => false

def DirectSaturationCell.diagonal : DirectSaturationCell → Bool
  | .zeroZeroC | .oneOneB => true
  | _ => false

def directSaturationCells : List DirectSaturationCell :=
  [.zeroZeroA, .zeroZeroB, .zeroZeroC, .zeroZeroD,
    .oneOneA, .oneOneB, .oneOneC, .oneOneD,
    .oneZeroA, .oneZeroB, .oneZeroC, .oneZeroD,
    .zeroOneA, .zeroOneB, .zeroOneC, .zeroOneD]

/-! ## Bounded source-state classification

The carrier below is deliberately not a box of raw parents.  Its unbounded
parameters have already been reflected to the three comparison classes
`0`, `1`, and `≥ 2`; the two split capacities are clipped at three, the
largest split capacity occurring in an eligible extreme-word presentation.
The only layers retained by the carrier are the already committed eligible
active SmallFactor presentations, through `DirectExtremeWordRecord`.

The word stored here is indexed by interface vertices, rather than rail
edges.  `directBoundedLowerEdgeWord` and `directBoundedUpperEdgeWord` expand
it in canonical rail order when it is compared with a saturation cell. -/

inductive DirectBoundedMagnitude where
  | zero
  | one
  | many
deriving DecidableEq, Repr

def DirectBoundedMagnitude.value : DirectBoundedMagnitude → Nat
  | .zero => 0
  | .one => 1
  | .many => 2

def directBoundedMagnitudes : List DirectBoundedMagnitude :=
  [.zero, .one, .many]

def directBoundedMagnitude (value : Nat) : DirectBoundedMagnitude :=
  if value = 0 then .zero else if value = 1 then .one else .many

@[simp] theorem directBoundedMagnitude_value (value : Nat) :
    (directBoundedMagnitude value).value = min value 2 := by
  simp only [directBoundedMagnitude]
  split_ifs <;> simp_all [DirectBoundedMagnitude.value, Nat.min_def] <;>
    omega

@[simp] theorem directBoundedMagnitude_mem (value : Nat) :
    directBoundedMagnitude value ∈ directBoundedMagnitudes := by
  by_cases hzero : value = 0
  · simp [directBoundedMagnitude, directBoundedMagnitudes, hzero]
  · by_cases hone : value = 1 <;>
      simp [directBoundedMagnitude, directBoundedMagnitudes, hzero, hone]

structure DirectBoundedRegime where
  ell : Fin 2
  rho : Fin 2
deriving DecidableEq, Repr

def directBoundedRegimes : List DirectBoundedRegime :=
  [⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩]

structure DirectBoundedReflectedWord where
  reasons : List AppendixAReason
  presentation : Option DirectExtremeWordRecord
deriving DecidableEq, Repr

structure DirectBoundedSourceState where
  regime : DirectBoundedRegime
  lowerLength : Nat
  upperLength : Nat
  c : Nat
  delta : Nat
  firstSlack : DirectBoundedMagnitude
  secondSlack : DirectBoundedMagnitude
  alpha : Nat
  lowerColumn : Nat
  beta : Nat
  upperColumn : Int
  lowerWord : DirectBoundedReflectedWord
  upperWord : DirectBoundedReflectedWord
deriving DecidableEq, Repr

def DirectBoundedSourceState.m₁
    (state : DirectBoundedSourceState) : Nat :=
  let L := state.lowerLength
  let first := state.firstSlack.value
  if state.regime.ell.val = 0 ∧ state.regime.rho.val = 0 then
    L - 1
  else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 1 then
    (L - 1) + first + state.secondSlack.value
  else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 0 then
    L + first
  else
    (L - 1) + first

def DirectBoundedSourceState.m₂
    (state : DirectBoundedSourceState) : Nat :=
  let L := state.lowerLength
  let first := state.firstSlack.value
  if state.regime.ell.val = 0 ∧ state.regime.rho.val = 0 then
    (L - 1) + first + state.secondSlack.value
  else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 1 then
    L - 1
  else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 0 then
    L + state.secondSlack.value
  else
    (L - 1) + state.secondSlack.value

def DirectBoundedSourceState.residualRank
    (state : DirectBoundedSourceState) : Nat :=
  let L := state.lowerLength
  let first := state.firstSlack.value
  if state.regime.ell.val = 0 ∧ state.regime.rho.val = 0 then
    (L - 1) + first
  else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 1 then
    (L - 1) + first
  else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 0 then
    L + first + state.secondSlack.value + 1
  else
    L - 1

def DirectBoundedSourceState.lowerBase
    (state : DirectBoundedSourceState) : Nat :=
  state.residualRank - state.m₂

def DirectBoundedSourceState.upperBase
    (state : DirectBoundedSourceState) : Nat :=
  (state.residualRank - 1) - state.m₂

def directBoundedLowerCorridorAllowed
    (state : DirectBoundedSourceState) (index : Nat) : Bool :=
  let L := state.lowerLength
  let first := state.firstSlack.value
  let second := state.secondSlack.value
  let branchA :=
    if state.regime.ell.val = 0 ∧ state.regime.rho.val = 0 then
      1 ≤ index ∧ index ≤ L - 2 ∧
        (state.c = 1 ∨ index = 1 ∧ second = 0)
    else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 1 then
      1 ≤ index ∧ index ≤ L - 1 ∧ index < L - 1 + second ∧
        (state.c = 1 ∨ index = 1)
    else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 0 then
      1 ≤ index ∧ index ≤ L - 2 ∧
        (state.c = 1 ∨ index = 1)
    else
      1 ≤ index ∧ index ≤ L - 1 ∧
        (state.c = 1 ∨ second = 0 ∧ index = 1)
  let branchB :=
    if state.regime.ell.val = 0 ∧ state.regime.rho.val = 0 then
      index ≤ L - 2 ∧ 1 ≤ second + index ∧
        (state.c = 1 ∨ index = L - 2)
    else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 1 then
      1 ≤ index ∧ index ≤ L - 2 ∧
        (state.c = 1 ∨ second = 0 ∧ index = L - 2)
    else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 0 then
      1 ≤ index ∧ index ≤ L - 2 ∧
        (state.c = 1 ∨ index = L - 2)
    else
      index ≤ L - 2 ∧ 1 ≤ second + index ∧
        (state.c = 1 ∨ first = 0 ∧ index = L - 2)
  decide
    (state.alpha = 1 ∧
      (state.lowerColumn = index ∧ branchA ∨
        state.lowerColumn = index + 1 ∧ branchB))

def directBoundedUpperCorridorAllowed
    (state : DirectBoundedSourceState) (index : Nat) : Bool :=
  let L := state.lowerLength
  let first := state.firstSlack.value
  let second := state.secondSlack.value
  let branchA :=
    if state.regime.ell.val = 0 ∧ state.regime.rho.val = 0 then
      1 ≤ index ∧ index ≤ L - 2 ∧
        (state.delta = 1 ∨ first = 1 ∧ index = L - 2)
    else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 1 then
      index ≤ L - 2 ∧ 2 ≤ first + index ∧
        (state.delta = 1 ∨ index = L - 2)
    else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 0 then
      index ≤ L - 1 ∧ 0 < first + index ∧
        (state.delta = 1 ∨ second = 0 ∧ index = L - 1)
    else
      1 ≤ index ∧ index ≤ L - 3 ∧
        (state.delta = 1 ∨ index = L - 3)
  let branchB :=
    if state.regime.ell.val = 0 ∧ state.regime.rho.val = 0 then
      1 ≤ index ∧ index ≤ L - 1 ∧ index < L + first - 2 ∧
        (state.delta = 1 ∨ index = 1)
    else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 1 then
      1 ≤ index ∧ index ≤ L - 2 ∧
        (state.delta = 1 ∨ first = 1 ∧ index = 1)
    else if state.regime.ell.val = 1 ∧ state.regime.rho.val = 0 then
      1 ≤ index ∧ index ≤ L ∧ index < L + second ∧
        (state.delta = 1 ∨ first = 0 ∧ index = 1)
    else
      1 ≤ index ∧ index ≤ L - 3 ∧
        (state.delta = 1 ∨ index = 1)
  decide
    (state.beta = 1 ∧
      (state.upperColumn = (index : Int) ∧ branchA ∨
        state.upperColumn = (index : Int) - 1 ∧ branchB))

def directBoundedPlainReasonChoices
    (state : DirectBoundedSourceState) (upper : Bool)
    (index : Nat) : List AppendixAReason :=
  if upper then
    if state.beta = 0 ∧ state.upperColumn = (index : Int) then
      [.equality]
    else if directBoundedUpperCorridorAllowed state index then
      [.clear, .corridor]
    else
      [.clear]
  else
    if state.alpha = 0 ∧ state.lowerColumn = index then
      [.equality]
    else if directBoundedLowerCorridorAllowed state index then
      [.clear, .corridor]
    else
      [.clear]

def directBoundedPlainWordCandidates
    (state : DirectBoundedSourceState) (upper : Bool) :
    List DirectBoundedReflectedWord :=
  let length := if upper then state.upperLength else state.lowerLength
  let words :=
    (List.range length).foldr
      (fun index suffixes =>
        (directBoundedPlainReasonChoices state upper index).flatMap fun reason =>
          suffixes.map fun suffix => reason :: suffix)
      [[]]
  words.map fun reasons => ⟨reasons, none⟩

/-- Pointwise membership in the plain reason choices constructs one of the
finite plain reflected words. -/
theorem directBoundedPlainWordCandidate_of_map
    (state : DirectBoundedSourceState) (upper : Bool)
    (reason : Nat → AppendixAReason)
    (hreason : ∀ index,
      index < (if upper then state.upperLength else state.lowerLength) →
      reason index ∈ directBoundedPlainReasonChoices state upper index) :
    ({ reasons :=
        (List.range
          (if upper then state.upperLength else state.lowerLength)).map reason
       presentation := none } : DirectBoundedReflectedWord) ∈
      directBoundedPlainWordCandidates state upper := by
  let length := if upper then state.upperLength else state.lowerLength
  have haux :
      ∀ indices : List Nat,
        (∀ index ∈ indices, index < length) →
        indices.map reason ∈
          indices.foldr
            (fun index suffixes =>
              (directBoundedPlainReasonChoices state upper index).flatMap
                fun current =>
                  suffixes.map fun suffix => current :: suffix)
            [[]] := by
    intro indices
    induction indices with
    | nil =>
        intro _
        simp
    | cons index indices ih =>
        intro hindices
        simp only [List.map_cons, List.foldr_cons, List.mem_flatMap,
          List.mem_map]
        refine ⟨reason index, hreason index (hindices index (by simp)),
          indices.map reason, ?_, rfl⟩
        exact ih (fun current hcurrent =>
          hindices current (by simp [hcurrent]))
  simp only [directBoundedPlainWordCandidates, List.mem_map]
  refine ⟨List.range length |>.map reason, ?_, rfl⟩
  exact haux (List.range length) (by simp)

def directBoundedPresentationWordCandidates
    (state : DirectBoundedSourceState) (upper : Bool) :
    List DirectBoundedReflectedWord :=
  let minimumSide := upper
  let length := if upper then state.upperLength else state.lowerLength
  let depth := if upper then state.beta else state.alpha
  let column := if upper then state.upperColumn else (state.lowerColumn : Int)
  let splitCapacity := if upper then state.delta else state.c
  (directExtremeWordRecords.filter fun record =>
    decide (record.minimumSide = minimumSide) &&
      decide (record.length = length) &&
      decide (record.depth = depth) &&
      decide (record.column = column) &&
      decide (record.capacity0 ≤ splitCapacity)).map fun record =>
        ⟨record.reasons, some record⟩

def directBoundedWordCandidates
    (state : DirectBoundedSourceState) (upper : Bool) :
    List DirectBoundedReflectedWord :=
  directBoundedPlainWordCandidates state upper ++
    directBoundedPresentationWordCandidates state upper

theorem directBoundedWordCandidate_of_plainMap
    (state : DirectBoundedSourceState) (upper : Bool)
    (reason : Nat → AppendixAReason)
    (hreason : ∀ index,
      index < (if upper then state.upperLength else state.lowerLength) →
      reason index ∈ directBoundedPlainReasonChoices state upper index) :
    ({ reasons :=
        (List.range
          (if upper then state.upperLength else state.lowerLength)).map reason
       presentation := none } : DirectBoundedReflectedWord) ∈
      directBoundedWordCandidates state upper :=
  List.mem_append_left _
    (directBoundedPlainWordCandidate_of_map state upper reason hreason)

theorem directBoundedWordCandidate_of_plainFinMap
    (state : DirectBoundedSourceState) (upper : Bool)
    (reason : Fin
      (if upper then state.upperLength else state.lowerLength) →
        AppendixAReason)
    (hreason : ∀ index,
      reason index ∈
        directBoundedPlainReasonChoices state upper index.val) :
    ({ reasons :=
        (List.finRange
          (if upper then state.upperLength else state.lowerLength)).map reason
       presentation := none } : DirectBoundedReflectedWord) ∈
      directBoundedWordCandidates state upper := by
  let length := if upper then state.upperLength else state.lowerLength
  let reasonNat (index : Nat) : AppendixAReason :=
    if hindex : index < length then reason ⟨index, hindex⟩ else .clear
  have hcandidate :=
    directBoundedWordCandidate_of_plainMap state upper reasonNat
      (fun index hindex => by
        simpa [reasonNat, length, hindex] using
          hreason ⟨index, hindex⟩)
  have hreasons :
      (List.range length).map reasonNat =
        (List.finRange length).map reason := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    apply List.map_congr_left
    intro index hindex
    simp [reasonNat, length]
  simpa [length, hreasons] using hcandidate

theorem directBoundedWordCandidate_of_record
    (state : DirectBoundedSourceState) (upper : Bool)
    (record : DirectExtremeWordRecord)
    (hrecord : record ∈ directExtremeWordRecords)
    (hminimum : record.minimumSide = upper)
    (hlength :
      record.length =
        if upper then state.upperLength else state.lowerLength)
    (hdepth : record.depth = if upper then state.beta else state.alpha)
    (hcolumn : record.column =
      if upper then state.upperColumn else (state.lowerColumn : Int))
    (hcapacity :
      record.capacity0 ≤ if upper then state.delta else state.c) :
    ({ reasons := record.reasons, presentation := some record } :
      DirectBoundedReflectedWord) ∈
      directBoundedWordCandidates state upper := by
  apply List.mem_append_right
  simp only [directBoundedPresentationWordCandidates, List.mem_map]
  refine ⟨record, ?_, rfl⟩
  simp [hrecord, hminimum, hlength, hdepth, hcolumn, hcapacity]

def directBoundedGeometryValid
    (state : DirectBoundedSourceState) : Bool :=
  let a := state.lowerBase
  let aPlus := state.upperBase
  let lowerY := a + state.lowerColumn
  let lowerZ : Int :=
    (state.residualRank + state.alpha : Int) - (lowerY : Int)
  let upperY : Int := (aPlus : Int) + state.upperColumn
  let upperZ : Int :=
    (state.residualRank : Int) - 1 - state.beta - upperY
  decide (2 ≤ state.lowerLength ∧ state.lowerLength ≤ 4) &&
  decide (2 ≤ state.upperLength ∧ state.upperLength ≤ 4) &&
  decide (state.upperLength + state.regime.rho.val =
    state.lowerLength + state.regime.ell.val) &&
  decide (1 ≤ state.c ∧ state.c ≤ 3) &&
  decide (1 ≤ state.delta ∧ state.delta ≤ 3) &&
  decide (state.alpha ≤ 1) &&
  decide (state.lowerColumn ≤ state.lowerLength) &&
  decide (state.beta ≤ 9) &&
  decide (-(state.beta : Int) ≤ state.upperColumn) &&
  decide (state.upperColumn ≤ (state.upperLength : Int) - 1) &&
  decide (state.alpha ≤ state.c) &&
  decide (lowerY ≤ state.m₁) &&
  decide (0 ≤ lowerZ ∧ lowerZ ≤ (state.m₂ : Int)) &&
  decide ((state.beta : Nat) ≤ state.delta) &&
  decide (0 ≤ upperY ∧ upperY ≤ (state.m₁ : Int)) &&
  decide (0 ≤ upperZ ∧ upperZ ≤ (state.m₂ : Int)) &&
  if state.regime.ell.val = state.regime.rho.val then
    decide (state.firstSlack ≠ .zero)
  else
    true

def directBoundedLowerExtremal
    (state : DirectBoundedSourceState) : Bool :=
  decide (state.alpha = 0 ∨ state.c = 1 ∨
    state.m₁ + state.m₂ - state.residualRank = 1)

def directBoundedUpperSideHit
    (state : DirectBoundedSourceState) : Bool :=
  state.upperWord.reasons.any fun reason => decide (reason ≠ .clear)

def directBoundedCovered
    (state : DirectBoundedSourceState) : Bool :=
  (List.range state.lowerLength).all fun lower =>
    (List.range state.upperLength).all fun upper =>
      let adjacent :=
        upper = lower + state.regime.ell.val ∨
          upper + 1 = lower + state.regime.ell.val
      !decide adjacent ||
        decide (state.lowerWord.reasons[lower]?.getD .clear ≠ .clear) ||
        decide (state.upperWord.reasons[upper]?.getD .clear ≠ .clear)

def directBoundedSourceSeedCarrier :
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
                      if directBoundedGeometryValid seed &&
                          directBoundedLowerExtremal seed then
                        (directBoundedWordCandidates seed false).flatMap
                          fun lowerWord =>
                            (directBoundedWordCandidates seed true).map
                              fun upperWord =>
                                { seed with lowerWord, upperWord }
                      else
                        []

def directBoundedSourceCarrier :
    List DirectBoundedSourceState :=
  directBoundedSourceSeedCarrier.filter fun state =>
    directBoundedUpperSideHit state && directBoundedCovered state

/-- Constructor-facing membership rule for the bounded carrier.  The
premises are exactly the bounded loops and filters used by
`directBoundedSourceSeedCarrier`; this keeps source reflection proofs from
depending on the syntactic nesting of those loops. -/
theorem directBoundedSourceState_mem_carrier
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
    (hgeometry :
      directBoundedGeometryValid
        { regime, lowerLength, upperLength, c, delta,
          firstSlack, secondSlack, alpha, lowerColumn, beta, upperColumn,
          lowerWord := ⟨[], none⟩, upperWord := ⟨[], none⟩ } = true)
    (hlowerExtremal :
      directBoundedLowerExtremal
        { regime, lowerLength, upperLength, c, delta,
          firstSlack, secondSlack, alpha, lowerColumn, beta, upperColumn,
          lowerWord := ⟨[], none⟩, upperWord := ⟨[], none⟩ } = true)
    (hlowerWord :
      lowerWord ∈ directBoundedWordCandidates
        { regime, lowerLength, upperLength, c, delta,
          firstSlack, secondSlack, alpha, lowerColumn, beta, upperColumn,
          lowerWord := ⟨[], none⟩, upperWord := ⟨[], none⟩ } false)
    (hupperWord :
      upperWord ∈ directBoundedWordCandidates
        { regime, lowerLength, upperLength, c, delta,
          firstSlack, secondSlack, alpha, lowerColumn, beta, upperColumn,
          lowerWord := ⟨[], none⟩, upperWord := ⟨[], none⟩ } true)
    (hupperHit :
      directBoundedUpperSideHit
        { regime, lowerLength, upperLength, c, delta,
          firstSlack, secondSlack, alpha, lowerColumn, beta, upperColumn,
          lowerWord, upperWord } = true)
    (hcovered :
      directBoundedCovered
        { regime, lowerLength, upperLength, c, delta,
          firstSlack, secondSlack, alpha, lowerColumn, beta, upperColumn,
          lowerWord, upperWord } = true) :
    ({ regime, lowerLength, upperLength, c, delta,
        firstSlack, secondSlack, alpha, lowerColumn, beta, upperColumn,
        lowerWord, upperWord } : DirectBoundedSourceState) ∈
      directBoundedSourceCarrier := by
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
  simp only [directBoundedSourceCarrier, List.mem_filter]
  constructor
  · simp only [directBoundedSourceSeedCarrier, List.mem_flatMap]
    refine ⟨regime, hregime, lowerLength, hlowerLength, c, hc, delta,
      hdelta, firstSlack, hfirstSlack, secondSlack, hsecondSlack, alpha,
      halpha, lowerColumn, List.mem_range.mpr hlowerColumn, beta,
      List.mem_range.mpr hbeta, (offset : Int), hoffsetMem, ?_⟩
    rw [if_pos (by simp [hgeometry, hlowerExtremal])]
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨lowerWord, hlowerWord, upperWord, hupperWord, rfl⟩
  · simp [hupperHit, hcovered]

def directBoundedRailPairs
    (state : DirectBoundedSourceState) : List (Nat × Nat) :=
  (List.range state.lowerLength).flatMap fun lower =>
    (List.range state.upperLength).filterMap fun upper =>
      if upper = lower + state.regime.ell.val ∨
          upper + 1 = lower + state.regime.ell.val then
        some (lower, upper)
      else
        none

def directBoundedLowerEdgeWord
    (state : DirectBoundedSourceState) : List AppendixAReason :=
  (directBoundedRailPairs state).map fun pair =>
    state.lowerWord.reasons[pair.1]?.getD .clear

def directBoundedUpperEdgeWord
    (state : DirectBoundedSourceState) : List AppendixAReason :=
  (directBoundedRailPairs state).map fun pair =>
    state.upperWord.reasons[pair.2]?.getD .clear

def DirectSaturationCell.alpha : DirectSaturationCell → Nat
  | .zeroZeroA | .zeroZeroB | .oneOneA | .oneOneD
  | .oneZeroA | .oneZeroB | .oneZeroC | .oneZeroD => 0
  | _ => 1

def DirectSaturationCell.lowerColumn : DirectSaturationCell → Nat
  | .zeroZeroA => 1
  | .zeroZeroB => 2
  | .zeroZeroC | .zeroZeroD => 1
  | .oneOneA => 0
  | .oneOneB | .oneOneC => 2
  | .oneOneD => 0
  | .oneZeroA | .oneZeroB => 1
  | .oneZeroC | .oneZeroD => 0
  | .zeroOneA => 2
  | .zeroOneB => 1
  | .zeroOneC => 3
  | .zeroOneD => 1

def DirectSaturationCell.beta : DirectSaturationCell → Nat
  | .zeroZeroA | .oneOneA | .zeroOneA | .zeroOneB => 0
  | _ => 1

def DirectSaturationCell.upperColumn : DirectSaturationCell → Int
  | .zeroZeroA => 0
  | .zeroZeroB | .zeroZeroC => 1
  | .zeroZeroD => 0
  | .oneOneA => 1
  | .oneOneB => 0
  | .oneOneC => 1
  | .oneOneD => 0
  | .oneZeroA => 0
  | .oneZeroB | .oneZeroC => 1
  | .oneZeroD => 0
  | .zeroOneA => 0
  | .zeroOneB | .zeroOneC => 1
  | .zeroOneD => 0

/-- The interface-indexed lower word underlying the rail-edge word stored
on each saturation cell. -/
def DirectSaturationCell.lowerInterfaceReasons :
    DirectSaturationCell → List AppendixAReason
  | .zeroZeroA => [.clear, .equality]
  | .zeroZeroB => [.clear, .clear, .equality]
  | .zeroZeroC | .zeroZeroD => [.corridor, .corridor, .clear]
  | .oneOneA => [.equality, .clear]
  | .oneOneB | .oneOneC => [.clear, .corridor, .corridor]
  | .oneOneD => [.equality, .clear, .clear]
  | .oneZeroA | .oneZeroB => [.clear, .equality]
  | .oneZeroC | .oneZeroD => [.equality, .clear]
  | .zeroOneA => [.clear, .corridor, .corridor]
  | .zeroOneB => [.corridor, .corridor, .clear]
  | .zeroOneC => [.clear, .clear, .corridor, .corridor]
  | .zeroOneD => [.corridor, .corridor, .clear, .clear]

/-- The interface-indexed upper word underlying the rail-edge word stored
on each saturation cell. -/
def DirectSaturationCell.upperInterfaceReasons :
    DirectSaturationCell → List AppendixAReason
  | .zeroZeroA => [.equality, .clear]
  | .zeroZeroB => [.smallFactor, .corridor, .clear]
  | .zeroZeroC => [.clear, .corridor, .corridor]
  | .zeroZeroD => [.clear, .corridor, .smallFactor]
  | .oneOneA => [.clear, .equality]
  | .oneOneB => [.corridor, .corridor, .clear]
  | .oneOneC => [.smallFactor, .corridor, .clear]
  | .oneOneD => [.clear, .corridor, .smallFactor]
  | .oneZeroA => [.corridor, .corridor, .clear]
  | .oneZeroB => [.smallFactor, .corridor, .clear]
  | .oneZeroC => [.clear, .corridor, .corridor]
  | .oneZeroD => [.clear, .corridor, .smallFactor]
  | .zeroOneA => [.equality, .clear]
  | .zeroOneB => [.clear, .equality]
  | .zeroOneC => [.smallFactor, .corridor, .clear]
  | .zeroOneD => [.clear, .corridor, .smallFactor]

/-- The split-capacity comparisons retained by saturation.  These are the
only parameter tests independent of the free regime slacks; all remaining
lower bounds are recovered from actual Corridor/SmallFactor sources. -/
def DirectSaturationCell.sourceCapacityB
    (cell : DirectSaturationCell) (state : DirectBoundedSourceState) : Bool :=
  match cell with
  | .zeroZeroA | .oneOneA => true
  | .zeroZeroB | .oneOneD =>
      decide (2 ≤ state.delta)
  | .zeroZeroC | .oneOneB =>
      decide (state.c = 1) && decide (state.delta = 1)
  | .zeroZeroD | .oneOneC =>
      decide (state.c = 1) && decide (2 ≤ state.delta)
  | .oneZeroA | .oneZeroC =>
      decide (state.delta = 1)
  | .oneZeroB | .oneZeroD =>
      decide (2 ≤ state.delta)
  | .zeroOneA | .zeroOneB =>
      decide (state.c = 1)
  | .zeroOneC | .zeroOneD =>
      decide (state.c = 1) && decide (2 ≤ state.delta)

def DirectBoundedSourceState.matchesCell
    (state : DirectBoundedSourceState)
    (cell : DirectSaturationCell) : Bool :=
  decide (state.lowerLength = cell.lowerLength) &&
  decide (state.upperLength = cell.upperLength) &&
  decide ((state.regime.ell.val = 1) = cell.lowerShift) &&
  decide ((state.regime.rho.val = 1) = cell.upperShift) &&
  decide (state.alpha = cell.alpha) &&
  decide (state.lowerColumn = cell.lowerColumn) &&
  decide (state.beta = cell.beta) &&
  decide (state.upperColumn = cell.upperColumn) &&
  decide (directBoundedLowerEdgeWord state =
    decodeAppendixAWord cell.lowerText) &&
  decide (directBoundedUpperEdgeWord state =
    decodeAppendixAWord cell.upperText)

structure DirectBoundedSourceCellMatchData
    (state : DirectBoundedSourceState)
    (cell : DirectSaturationCell) : Prop where
  lower_length : state.lowerLength = cell.lowerLength
  upper_length : state.upperLength = cell.upperLength
  lower_shift : (state.regime.ell.val = 1) = cell.lowerShift
  upper_shift : (state.regime.rho.val = 1) = cell.upperShift
  alpha : state.alpha = cell.alpha
  lower_column : state.lowerColumn = cell.lowerColumn
  beta : state.beta = cell.beta
  upper_column : state.upperColumn = cell.upperColumn
  lower_word :
    directBoundedLowerEdgeWord state =
      decodeAppendixAWord cell.lowerText
  upper_word :
    directBoundedUpperEdgeWord state =
      decodeAppendixAWord cell.upperText

/-- Export the position and whole-word data carried by a successful
classifier lookup. -/
theorem DirectBoundedSourceState.cellMatchData
    (state : DirectBoundedSourceState)
    (cell : DirectSaturationCell)
    (hmatch : state.matchesCell cell = true) :
    DirectBoundedSourceCellMatchData state cell := by
  simp only [DirectBoundedSourceState.matchesCell, Bool.and_eq_true,
    decide_eq_true_eq] at hmatch
  rcases hmatch with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlowerLength, hupperLength⟩, hlowerShift⟩,
      hupperShift⟩, halpha⟩, hlowerColumn⟩, hbeta⟩, hupperColumn⟩,
      hlowerWord⟩, hupperWord⟩
  exact {
    lower_length := hlowerLength
    upper_length := hupperLength
    lower_shift := hlowerShift
    upper_shift := hupperShift
    alpha := halpha
    lower_column := hlowerColumn
    beta := hbeta
    upper_column := hupperColumn
    lower_word := hlowerWord
    upper_word := hupperWord
  }

private def directBoundedSemanticSignature
    (cell : DirectSaturationCell) : Bool × Bool × Bool × Bool ×
      Nat × Nat × Bool × Bool :=
  (cell.wholeBad, cell.sole, cell.adjacent, cell.diagonal,
    cell.lowerLength, cell.upperLength, cell.lowerShift, cell.upperShift)

private def directBoundedSemanticSignatures :
    List (Bool × Bool × Bool × Bool × Nat × Nat × Bool × Bool) :=
  (directSaturationCells.map directBoundedSemanticSignature).eraseDups

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Native evaluation exhausts the disclosed bounded source-state carrier.
/-- The source classifier's only finite calculation.  It ranges over clipped
regime slacks, bounded terminal positions, and eligible active-presentation
word records.  It never constructs or enumerates a raw parent layer. -/
theorem directBoundedSourceClassification_checked :
    (directBoundedSourceCarrier.all fun state =>
      (directSaturationCells.filter fun cell =>
        state.matchesCell cell).length = 1) = true ∧
    directBoundedSemanticSignatures.length = 10 ∧
    (directSaturationCells.all fun cell =>
      directBoundedSourceCarrier.any fun state =>
        state.matchesCell cell) = true ∧
    (directExtremeWordRecords.all fun record =>
      decide (record.capacity0 ≤ 3)) = true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Native evaluation is over the same disclosed bounded source carrier.
/-- A matching rail-edge key determines both interface-indexed reason words.
This small finite projection prevents the all-order saturation proof from
re-expanding the alternating rail separately in every regime. -/
theorem directBoundedSourceInterfaceWords_checked :
    (directBoundedSourceCarrier.all fun state =>
      directSaturationCells.all fun cell =>
        !state.matchesCell cell ||
          (decide
              (state.lowerWord.reasons = cell.lowerInterfaceReasons) &&
            decide
              (state.upperWord.reasons =
                cell.upperInterfaceReasons))) = true := by
  native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- Native evaluation is over the same disclosed bounded source carrier.
/-- A matching cell preserves the exact clipped split-capacity comparisons
used by its all-order semantic position theorem. -/
theorem directBoundedSourceCapacity_checked :
    (directBoundedSourceCarrier.all fun state =>
      directSaturationCells.all fun cell =>
        !state.matchesCell cell || cell.sourceCapacityB state) = true := by
  native_decide

/-- Every active extreme-word record used by the source carrier has split
capacity at most three. -/
theorem directExtremeWordRecord_capacity0_le_three
    (record : DirectExtremeWordRecord)
    (hrecord : record ∈ directExtremeWordRecords) :
    record.capacity0 ≤ 3 := by
  have hchecked :=
    (List.all_eq_true.mp
      directBoundedSourceClassification_checked.2.2.2)
      record hrecord
  simpa only [decide_eq_true_eq] using hchecked

/-- Proof-level elimination of the bounded classifier.  A reflected state
already proved to lie in the disclosed carrier has one matching saturation
cell, and no second cell in the checked sixteen-cell list can match it. -/
theorem directBoundedSourceClassification_of_mem
    (state : DirectBoundedSourceState)
    (hstate : state ∈ directBoundedSourceCarrier) :
    ∃ cell : DirectSaturationCell,
      cell ∈ directSaturationCells ∧
      state.matchesCell cell = true ∧
      ∀ other : DirectSaturationCell,
        other ∈ directSaturationCells →
        state.matchesCell other = true →
        other = cell := by
  have hlength :=
    (List.all_eq_true.mp directBoundedSourceClassification_checked.1)
      state hstate
  simp only [decide_eq_true_eq] at hlength
  obtain ⟨cell, hfilter⟩ :=
    List.length_eq_one_iff.mp hlength
  have hcell :
      cell ∈ directSaturationCells ∧
        state.matchesCell cell = true := by
    have :
        cell ∈
          directSaturationCells.filter fun candidate =>
            state.matchesCell candidate := by
      rw [hfilter]
      simp
    simpa only [List.mem_filter] using this
  refine ⟨cell, hcell.1, hcell.2, ?_⟩
  intro other hother hmatches
  have :
      other ∈
        directSaturationCells.filter fun candidate =>
          state.matchesCell candidate := by
    simpa only [List.mem_filter] using And.intro hother hmatches
  rw [hfilter] at this
  simpa using this

/-- Proof-level projection of the checked interface words for one classified
source state. -/
theorem directBoundedSourceInterfaceWords_of_mem
    (state : DirectBoundedSourceState)
    (cell : DirectSaturationCell)
    (hstate : state ∈ directBoundedSourceCarrier)
    (hcell : cell ∈ directSaturationCells)
    (hmatch : state.matchesCell cell = true) :
    state.lowerWord.reasons = cell.lowerInterfaceReasons ∧
      state.upperWord.reasons = cell.upperInterfaceReasons := by
  have hstateChecked :=
    (List.all_eq_true.mp directBoundedSourceInterfaceWords_checked)
      state hstate
  have hcellChecked := (List.all_eq_true.mp hstateChecked) cell hcell
  simp [hmatch] at hcellChecked
  exact hcellChecked

/-- Proof-level projection of the checked split-capacity comparisons. -/
theorem directBoundedSourceCapacity_of_mem
    (state : DirectBoundedSourceState)
    (cell : DirectSaturationCell)
    (hstate : state ∈ directBoundedSourceCarrier)
    (hcell : cell ∈ directSaturationCells)
    (hmatch : state.matchesCell cell = true) :
    cell.sourceCapacityB state = true := by
  have hstateChecked :=
    (List.all_eq_true.mp directBoundedSourceCapacity_checked) state hstate
  have hcellChecked := (List.all_eq_true.mp hstateChecked) cell hcell
  simpa [hmatch] using hcellChecked

/-- The concrete regime-`01` source that exposed the old last-index
Corridor omission.  Its lower interface word is `.CC`, so the corrected
last-index letter is load-bearing for the `01a` edge word `.CCC`. -/
def directBoundedZeroOneALastCorridorWitness :
    DirectBoundedSourceState :=
  { regime := ⟨0, 1⟩
    lowerLength := 3
    upperLength := 2
    c := 1
    delta := 1
    firstSlack := .zero
    secondSlack := .zero
    alpha := 1
    lowerColumn := 2
    beta := 0
    upperColumn := 0
    lowerWord := ⟨[.clear, .corridor, .corridor], none⟩
    upperWord := ⟨[.equality, .clear], none⟩ }

/-- Executable regression check for the exact state from the Corridor
counterexample: the state is retained, its last lower position admits a
Corridor, and its unique literal key is `01a`. -/
def directBoundedZeroOneALastCorridorWitnessCheck : Bool :=
  decide
      (directBoundedZeroOneALastCorridorWitness ∈
        directBoundedSourceCarrier) &&
    directBoundedLowerCorridorAllowed
      directBoundedZeroOneALastCorridorWitness 2 &&
    directBoundedZeroOneALastCorridorWitness.matchesCell
      .zeroOneA

#eval directBoundedZeroOneALastCorridorWitnessCheck

/-! ## Imported finite-certificate support -/

/-- The representative parent formula, separated from the high-risk proof
that chooses source-preserving saturated values. -/
def directValueFiveRepresentative
    (c delta b d residualRank : Nat) : BoundedCompositionLayer :=
  { capacities := [c + 1 + delta, b, d],
    rank := c + residualRank }

/-- Its displayed coordinate-zero cut.  The cut is valid independently of
the later value-five bounds. -/
def directValueFiveRepresentativeCut
    (c delta b d residualRank : Nat) :
    LayerCut (directValueFiveRepresentative c delta b d residualRank) :=
  { coordinate := 0
    coordinate_lt_dimension := by
      change 0 < 3
      omega
    cut := c
    cut_lt_capacity := by
      simp [directValueFiveRepresentative, capacity]
      omega }

/-! ### Bounded SmallFactor displacement carrier -/

/-- The twelve signed displacement vectors occurring among all marked pairs
in the eligible active SmallFactor presentations. -/
def directSmallFactorDisplacementAllowed
    (layer : BoundedCompositionLayer) (left right : Vertex) : Bool :=
  let difference (coordinate : Nat) : Int :=
    (layer.coordinate left coordinate : Int) -
      (layer.coordinate right coordinate : Int)
  let x := difference 0
  let y := difference 1
  let z := difference 2
  (x == -1 && y == -1 && z == 2) ||
  (x == -2 && y == 1 && z == 1) ||
  (x == -1 && y == 2 && z == -1) ||
  (x == 1 && y == -2 && z == 1) ||
  (x == 1 && y == 1 && z == -2) ||
  (x == 2 && y == -1 && z == -1) ||
  (x == 0 && y == -2 && z == 2) ||
  (x == 0 && y == 2 && z == -2) ||
  (x == -2 && y == 0 && z == 2) ||
  (x == 2 && y == 0 && z == -2) ||
  (x == -2 && y == 2 && z == 0) ||
  (x == 2 && y == -2 && z == 0)

/-- This certificate ranges only over the 64 eligible active presentations
and their stored vertices.  It does not enumerate a parent, cut, or raw
terminal. -/
private def directSmallFactorDisplacementCheck : Bool :=
  eligibleSmallActivePresentations.all fun presentation =>
    presentation.layer.vertices.all fun left =>
      presentation.layer.vertices.all fun right =>
        !smallFactorStarB presentation.layer left right ||
          directSmallFactorDisplacementAllowed presentation.layer left right

theorem directSmallFactorDisplacement_checked :
    directSmallFactorDisplacementCheck = true := by
  native_decide

/-! ### Extreme length-two SmallFactor exclusion -/

/-- No marked endpoint in an eligible active SmallFactor presentation lies
on a coordinate-zero extreme row of length two. -/
private def directSmallFactorExtremeLengthTwoCheck : Bool :=
  eligibleSmallActivePresentations.all fun presentation =>
    presentation.layer.vertices.all fun terminal =>
      presentation.layer.vertices.all fun interface =>
        !smallFactorStarB presentation.layer terminal interface ||
          !((decide (presentation.layer.coordinate interface 0 = 0) ||
              decide (presentation.layer.coordinate interface 0 =
                presentation.layer.capacity 0)) &&
            decide (presentation.layer.rowLength .view012
              (presentation.layer.coordinate interface 0) = 2))

theorem directSmallFactorExtremeLengthTwo_checked :
    directSmallFactorExtremeLengthTwoCheck = true := by
  native_decide

/-- Two length-three boundary exclusions used by the regime-00 whole word:
a SmallFactor pair cannot stay on one extreme row, and the minimum-to-depth
one pair does not occur when the active split capacity is one. -/
private def directSmallFactorLengthThreeBoundaryCheck : Bool :=
  eligibleSmallActivePresentations.all fun presentation =>
    presentation.layer.vertices.all fun left =>
      presentation.layer.vertices.all fun right =>
        !smallFactorStarB presentation.layer left right ||
          (!(decide (presentation.layer.coordinate left 0 =
                presentation.layer.coordinate right 0) &&
              (decide (presentation.layer.coordinate right 0 = 0) ||
                decide (presentation.layer.coordinate right 0 =
                  presentation.layer.capacity 0)) &&
              decide (presentation.layer.rowLength .view012
                (presentation.layer.coordinate right 0) = 3)) &&
            !(decide (presentation.layer.capacity 0 = 1) &&
              decide (presentation.layer.coordinate left 0 = 0) &&
              decide (presentation.layer.coordinate right 0 = 1) &&
              decide (presentation.layer.rowLength .view012 0 = 3)))

theorem directSmallFactorLengthThreeBoundary_checked :
    directSmallFactorLengthThreeBoundaryCheck = true := by
  native_decide

inductive AppendixAOutcome where
  | blocked
  | next
  | previous
  | both
  | diagonal
deriving DecidableEq, Repr

structure AppendixARow where
  lowerLength : Nat
  upperLength : Nat
  lowerShift : Bool
  upperShift : Bool
  lowerText : String
  upperText : String
  outcome : AppendixAOutcome
deriving DecidableEq, Repr

def appendixARow (lowerLength upperLength : Nat)
    (lowerShift upperShift : Bool) (lowerText upperText : String)
    (outcome : AppendixAOutcome) : AppendixARow :=
  { lowerLength, upperLength, lowerShift, upperShift, lowerText, upperText,
    outcome }

/-- The 28 rows are literal and in the order disclosed in Appendix A. -/
def appendixARows : List AppendixARow :=
  [ appendixARow 2 2 false false ".EE" "EE." .blocked
  , appendixARow 2 2 true true "EE." ".EE" .blocked
  , appendixARow 2 3 true false "..EE" "CCC." .blocked
  , appendixARow 2 3 true false "..EE" "SCC." .blocked
  , appendixARow 2 3 true false "EE.." ".CCC" .blocked
  , appendixARow 2 3 true false "EE.." ".CCS" .blocked
  , appendixARow 3 2 false true ".CCC" "EE.." .blocked
  , appendixARow 3 2 false true ".CCS" "EE.." .blocked
  , appendixARow 3 2 false true "CCC." "..EE" .blocked
  , appendixARow 3 2 false true "SCC." "..EE" .blocked
  , appendixARow 3 3 false false "...EE" "SSCC." .next
  , appendixARow 3 3 false false ".CCSS" "EE..." .previous
  , appendixARow 3 3 false false ".CCSS" "SSCC." .both
  , appendixARow 3 3 false false "CCC.." "..CCC" .diagonal
  , appendixARow 3 3 false false "CCC.." "..CCS" .next
  , appendixARow 3 3 false false "SCC.." "..CCC" .previous
  , appendixARow 3 3 false false "SCC.." "..CCS" .both
  , appendixARow 3 3 true true "..CCC" "CCC.." .diagonal
  , appendixARow 3 3 true true "..CCC" "SCC.." .next
  , appendixARow 3 3 true true "..CCS" "CCC.." .previous
  , appendixARow 3 3 true true "..CCS" "SCC.." .both
  , appendixARow 3 3 true true "EE..." ".CCSS" .next
  , appendixARow 3 3 true true "SSCC." "...EE" .previous
  , appendixARow 3 3 true true "SSCC." ".CCSS" .both
  , appendixARow 3 4 true false "..CCSS" "CCC..." .previous
  , appendixARow 3 4 true false "SSCC.." "...CCC" .previous
  , appendixARow 4 3 false true "...CCC" "SSCC.." .next
  , appendixARow 4 3 false true "CCC..." "..CCSS" .next
  ]

def appendixAWordCovered
    (lower upper : List AppendixAReason) : Bool :=
  (lower.zip upper).all fun pair =>
    decide (pair.1 ≠ .clear) || decide (pair.2 ≠ .clear)

/-- Coverage of the regime-00 three-by-three rail when the lower word has
one equality letter.  This is a five-edge calculation, not an enumeration
of the 180 locally covered masks. -/
def directZeroZeroLengthThreeCovered
    (reasons : List AppendixAReason) (lowerIndex : Nat) : Bool :=
  let rejected (upperIndex : Nat) :=
    decide (reasons[upperIndex]! ≠ .clear)
  ((lowerIndex == 0) || rejected 0) &&
    ((lowerIndex == 1) || rejected 0) &&
    ((lowerIndex == 1) || rejected 1) &&
    ((lowerIndex == 2) || rejected 1) &&
    ((lowerIndex == 2) || rejected 2)

/-- The single reflected whole-word calculation for `00b`.  Its carrier is
the eligible active SmallFactor presentations and their stored vertices.
The four vertex loops are still a bounded carrier (at most ten vertices per
presentation); no parent, cut, or untranslated terminal is present. -/
def directZeroZeroLengthThreeWordCheck : Bool :=
  eligibleSmallActivePresentations.all fun presentation =>
    let half := presentation.layer
    let profiles := valueFiveProfiles half
    half.vertices.all fun terminal =>
      half.vertices.all fun q0 =>
        half.vertices.all fun q1 =>
          half.vertices.all fun q2 =>
            [0, 1, 2].all fun lowerIndex =>
              let reasons :=
                [valueFiveReasonAt half profiles q0 terminal,
                  valueFiveReasonAt half profiles q1 terminal,
                  valueFiveReasonAt half profiles q2 terminal]
              !(
                  decide (half.rowLength .view012 0 = 3) &&
                  decide (half.coordinate q0 0 = 0) &&
                  decide (half.coordinate q1 0 = 0) &&
                  decide (half.coordinate q2 0 = 0) &&
                  decide ((half.rowPosition .view012 q0).column = 0) &&
                  decide ((half.rowPosition .view012 q1).column = 1) &&
                  decide ((half.rowPosition .view012 q2).column = 2) &&
                  decide (.smallFactor ∈ reasons) &&
                  directZeroZeroLengthThreeCovered reasons lowerIndex) ||
                (decide (lowerIndex = 2) &&
                  decide (half = {
                    capacities := [2, 2, 2], rank := 2 }) &&
                  decide (terminal = [1, 1, 0]) &&
                  decide (reasons =
                    [.smallFactor, .corridor, .clear]))

theorem directZeroZeroLengthThreeWord_checked :
    directZeroZeroLengthThreeWordCheck = true := by
  native_decide

def valueFiveBadStarB (layer : BoundedCompositionLayer)
    (profiles : Array ValueFiveViewProfile) (left right : Vertex) : Bool :=
  valueFiveCorridorCoreB layer left right ||
    valueFiveSmallFactorCoreB layer profiles left right

/-! The following certificate ranges only over the 64 eligible active
SmallFactor presentations and their stored vertices.  It is the first
bounded-position check used by the position-first route; no parent capacity,
rank, or untranslated terminal is enumerated. -/

def directNoCompleteExtremeTwoRejectionsB : Bool :=
  eligibleSmallActivePresentations.all fun presentation =>
    let half := presentation.layer
    let profiles := valueFiveProfiles half
    half.vertices.all fun terminal =>
      half.vertices.all fun first =>
        half.vertices.all fun second =>
          !(
            decide (first ≠ second) &&
            (decide (half.coordinate terminal 0 + 1 =
                half.coordinate first 0) ||
              decide (half.coordinate terminal 0 =
                half.coordinate first 0)) &&
            decide (half.coordinate first 0 = half.capacity 0) &&
            decide (half.coordinate second 0 = half.capacity 0) &&
            decide (half.rowLength .view012
              (half.coordinate first 0) = 2) &&
            decide (valueFiveReasonAt half profiles terminal first ≠ .clear) &&
            decide (valueFiveReasonAt half profiles terminal second ≠ .clear) &&
            (smallFactorStarB half terminal first ||
              smallFactorStarB half terminal second))

theorem directNoCompleteExtremeTwoRejections_checked :
    directNoCompleteExtremeTwoRejectionsB = true := by
  native_decide

/-- One theorem-derived parameter record in the value-five box. -/
structure ValueFiveParameters where
  c : Nat
  delta : Nat
  b : Nat
  d : Nat
  residualRank : Nat
deriving DecidableEq, Repr

def ValueFiveParameters.parent (parameters : ValueFiveParameters) :
    BoundedCompositionLayer :=
  directValueFiveRepresentative parameters.c parameters.delta parameters.b
    parameters.d parameters.residualRank

def ValueFiveParameters.cut (parameters : ValueFiveParameters) :
    LayerCut parameters.parent :=
  directValueFiveRepresentativeCut parameters.c parameters.delta
    parameters.b parameters.d parameters.residualRank

def ValueFiveParameters.cutAt (parameters : ValueFiveParameters)
    (cutValue : Nat) (hcut : cutValue < parameters.parent.capacity 0) :
    LayerCut parameters.parent :=
  { coordinate := 0
    coordinate_lt_dimension := by
      simp [ValueFiveParameters.parent, directValueFiveRepresentative,
        dimension]
    cut := cutValue
    cut_lt_capacity := hcut }

/-- Lift a cached local upper-half vertex into its concrete parent. -/
def ValueFiveParameters.liftUpper
    (parameters : ValueFiveParameters) (word : Vertex) : Vertex :=
  replaceAt word 0
    (parameters.parent.coordinate word 0 + parameters.c + 1)

/-- Only raw theorem data is retained in a context; the parent cache is
reconstructed by the Boolean evaluator, so reflection cannot depend on an
unverified stored flag. -/
structure ValueFiveConcreteContext where
  parameters : ValueFiveParameters
  lowerTerminal : Vertex
  upperTerminal : Vertex
deriving DecidableEq, Repr

/-! ## The sixteen slack-saturated representatives

The constructors are the cells in Sections 3--4 of the verified saturation
derivation.  Upper terminals are stored in translated upper-half coordinates;
`ValueFiveParameters.liftUpper` rebuilds the parent terminal. -/

def DirectSaturationCell.parameters :
    DirectSaturationCell → ValueFiveParameters
  | .zeroZeroA => ⟨1, 1, 1, 2, 2⟩
  | .zeroZeroB => ⟨1, 2, 2, 3, 3⟩
  | .zeroZeroC => ⟨1, 1, 2, 5, 4⟩
  | .zeroZeroD => ⟨1, 2, 2, 4, 3⟩
  | .oneOneA => ⟨1, 1, 2, 1, 2⟩
  | .oneOneB => ⟨1, 1, 5, 2, 4⟩
  | .oneOneC => ⟨1, 2, 4, 2, 3⟩
  | .oneOneD => ⟨1, 2, 3, 2, 3⟩
  | .oneZeroA => ⟨1, 1, 3, 2, 4⟩
  | .oneZeroB => ⟨1, 2, 2, 2, 3⟩
  | .oneZeroC => ⟨1, 1, 2, 3, 4⟩
  | .oneZeroD => ⟨1, 2, 2, 2, 3⟩
  | .zeroOneA => ⟨1, 1, 3, 2, 2⟩
  | .zeroOneB => ⟨1, 1, 2, 3, 2⟩
  | .zeroOneC => ⟨1, 2, 4, 3, 3⟩
  | .zeroOneD => ⟨1, 2, 3, 4, 3⟩

def DirectSaturationCell.lowerTerminal :
    DirectSaturationCell → Vertex
  | .zeroZeroA => [1, 1, 1]
  | .zeroZeroB => [1, 2, 1]
  | .zeroZeroC => [0, 1, 4]
  | .zeroZeroD => [0, 1, 3]
  | .oneOneA => [1, 1, 1]
  | .oneOneB => [0, 4, 1]
  | .oneOneC => [0, 3, 1]
  | .oneOneD => [1, 1, 2]
  | .oneZeroA => [1, 3, 1]
  | .oneZeroB => [1, 2, 1]
  | .oneZeroC => [1, 1, 3]
  | .oneZeroD => [1, 1, 2]
  | .zeroOneA => [0, 2, 1]
  | .zeroOneB => [0, 1, 2]
  | .zeroOneC => [0, 3, 1]
  | .zeroOneD => [0, 1, 3]

def DirectSaturationCell.upperTerminal :
    DirectSaturationCell → Vertex
  | .zeroZeroA => [0, 0, 1]
  | .zeroZeroB => [1, 1, 0]
  | .zeroZeroC => [1, 1, 1]
  | .zeroZeroD => [1, 0, 1]
  | .oneOneA => [0, 1, 0]
  | .oneOneB => [1, 1, 1]
  | .oneOneC => [1, 1, 0]
  | .oneOneD => [1, 0, 1]
  | .oneZeroA => [1, 1, 1]
  | .oneZeroB => [1, 1, 0]
  | .oneZeroC => [1, 1, 1]
  | .oneZeroD => [1, 0, 1]
  | .zeroOneA => [0, 0, 1]
  | .zeroOneB => [0, 1, 0]
  | .zeroOneC => [1, 1, 0]
  | .zeroOneD => [1, 0, 1]

def DirectSaturationCell.context
    (cell : DirectSaturationCell) : ValueFiveConcreteContext :=
  { parameters := cell.parameters
    lowerTerminal := cell.lowerTerminal
    upperTerminal := cell.upperTerminal }

structure ValueFiveCachedWord where
  terminal : Vertex
  word : Array AppendixAReason
deriving Inhabited

structure ValueFiveParentCache where
  parameters : ValueFiveParameters
  lowerLength : Nat
  upperLength : Nat
  lowerShift : Bool
  upperShift : Bool
  lowerWords : Array ValueFiveCachedWord
  upperWords : Array ValueFiveCachedWord

def valueFiveInterface (layer : BoundedCompositionLayer)
    (coordinateValue : Nat) : Array Vertex :=
  (layer.vertices.filter fun vertex =>
    decide (layer.coordinate vertex 0 = coordinateValue)).toArray

/-- Indexed actual crossing edges, computed once per concrete parent. -/
def valueFiveCrossingIndexPairs
    (parameters : ValueFiveParameters)
    (lowerInterface upperInterface : Array Vertex) : Array (Nat × Nat) :=
  ((List.range lowerInterface.size).flatMap fun lowerIndex =>
    (List.range upperInterface.size).filterMap fun upperIndex =>
      let lower := lowerInterface[lowerIndex]!
      let upper := parameters.liftUpper upperInterface[upperIndex]!
      if valueFiveAdjacentB parameters.parent lower upper then
        some (lowerIndex, upperIndex)
      else none).toArray

/-- Each vertex list, profile list, interface, edge array, and terminal
reason word is evaluated once for this parent. -/
def valueFiveBuildCache (parameters : ValueFiveParameters) :
    ValueFiveParentCache :=
  let cut := parameters.cut
  let lower := cut.lowerLayer
  let upper := cut.upperLayer
  let lowerVertices := lower.vertices.toArray
  let upperVertices := upper.vertices.toArray
  let lowerInterface := valueFiveInterface lower parameters.c
  let upperInterface := valueFiveInterface upper 0
  let edges := valueFiveCrossingIndexPairs parameters
    lowerInterface upperInterface
  let lowerProfiles := valueFiveProfiles lower
  let upperProfiles := valueFiveProfiles upper
  let lowerWords := lowerVertices.map fun terminal =>
    { terminal
      word := edges.map fun edge =>
        valueFiveReasonAt lower lowerProfiles terminal
          lowerInterface[edge.1]! }
  let upperWords := upperVertices.map fun terminal =>
    { terminal
      word := edges.map fun edge =>
        valueFiveReasonAt upper upperProfiles
          upperInterface[edge.2]! terminal }
  let lowerFirst := lowerInterface[0]!
  let upperFirst := upperInterface[0]!
  let lowerLast := lowerInterface[lowerInterface.size - 1]!
  let upperLast := upperInterface[upperInterface.size - 1]!
  { parameters
    lowerLength := lowerInterface.size
    upperLength := upperInterface.size
    lowerShift := decide
      (lower.coordinate lowerFirst 1 - upper.coordinate upperFirst 1 = 1)
    upperShift := decide
      (lower.coordinate lowerLast 1 - upper.coordinate upperLast 1 = 1)
    lowerWords
    upperWords }

def valueFiveCovered
    (lower upper : Array AppendixAReason) : Bool :=
  (List.range lower.size).all fun index =>
    decide (lower[index]! ≠ .clear) ||
      decide (upper[index]! ≠ .clear)

/-- The decisive carrier reduction: discard every oriented pair whose
current rail is not covered before evaluating any outcome. -/
def ValueFiveParentCache.coveredContexts
    (cache : ValueFiveParentCache) : Array ValueFiveConcreteContext :=
  ((List.range cache.lowerWords.size).flatMap fun lowerIndex =>
    (List.range cache.upperWords.size).filterMap fun upperIndex =>
      let lower := cache.lowerWords[lowerIndex]!
      let upper := cache.upperWords[upperIndex]!
      if valueFiveCovered lower.word upper.word then
        some
          { parameters := cache.parameters
            lowerTerminal := lower.terminal
            upperTerminal := upper.terminal }
      else none).toArray

def valueFiveParameterValues : List Nat := [1, 2, 3, 4, 5]

def valueFiveParameters : List ValueFiveParameters :=
  (valueFiveParameterValues.flatMap fun c =>
    valueFiveParameterValues.flatMap fun delta =>
      valueFiveParameterValues.flatMap fun b =>
        valueFiveParameterValues.flatMap fun d =>
          (List.range (b + d - 2)).map fun offset =>
            { c, delta, b, d, residualRank := offset + 2 })

/-- The filtered carrier has 1,254 contexts rather than all 156,538
lower/upper-oriented pairs. -/
def valueFiveConcreteContexts : Array ValueFiveConcreteContext :=
  (valueFiveParameters.flatMap fun parameters =>
    let cache := valueFiveBuildCache parameters
    cache.coveredContexts.toList).toArray

set_option maxRecDepth 10000 in
theorem valueFiveParameters_complete
    (parameters : ValueFiveParameters)
    (hc : 1 ≤ parameters.c ∧ parameters.c ≤ 5)
    (hdelta : 1 ≤ parameters.delta ∧ parameters.delta ≤ 5)
    (hb : 1 ≤ parameters.b ∧ parameters.b ≤ 5)
    (hd : 1 ≤ parameters.d ∧ parameters.d ≤ 5)
    (hresidual : 2 ≤ parameters.residualRank ∧
      parameters.residualRank < parameters.b + parameters.d) :
    parameters ∈ valueFiveParameters := by
  rcases parameters with ⟨c, delta, b, d, residualRank⟩
  simp at hc hdelta hb hd hresidual
  simp only [valueFiveParameters, List.mem_flatMap]
  refine ⟨c, by simp [valueFiveParameterValues]; omega, delta,
    by simp [valueFiveParameterValues]; omega, b,
    by simp [valueFiveParameterValues]; omega, d,
    by simp [valueFiveParameterValues]; omega, ?_⟩
  rw [List.mem_map]
  refine ⟨residualRank - 2, by simp; omega, ?_⟩
  simp
  omega

theorem valueFiveBuildCache_lower_terminal
    (parameters : ValueFiveParameters) (index : Nat)
    (hindex : index < parameters.cut.lowerLayer.vertices.length) :
    (valueFiveBuildCache parameters).lowerWords[index]!.terminal =
      parameters.cut.lowerLayer.vertices[index] := by
  simp [valueFiveBuildCache, hindex]

theorem valueFiveBuildCache_upper_terminal
    (parameters : ValueFiveParameters) (index : Nat)
    (hindex : index < parameters.cut.upperLayer.vertices.length) :
    (valueFiveBuildCache parameters).upperWords[index]!.terminal =
      parameters.cut.upperLayer.vertices[index] := by
  simp [valueFiveBuildCache, hindex]

/-- Bounded executable array lookup agrees with proof-carrying lookup. -/
theorem array_getElem!_eq_getElem
    {α : Type} [Inhabited α] (items : Array α) (index : Nat)
    (hindex : index < items.size) :
    items[index]! = items[index] := by
  exact getElem!_pos items index hindex

/-- Every indexed pair retained by the executable cache denotes an actual
crossing edge.  The proof explicitly bridges each `getElem!` lookup to its
bounded `getElem` value before using array-to-list membership. -/
theorem valueFiveCrossingIndexPairs_sound
    (parameters : ValueFiveParameters)
    (hresidual : 2 ≤ parameters.residualRank)
    (lowerInterface upperInterface : Array Vertex)
    (hlowerInterface :
      lowerInterface = valueFiveInterface parameters.cut.lowerLayer
        parameters.c)
    (hupperInterface :
      upperInterface = valueFiveInterface parameters.cut.upperLayer 0)
    (index : Nat)
    (hindex : index <
      (valueFiveCrossingIndexPairs parameters lowerInterface
        upperInterface).size) :
    let edge :=
      (valueFiveCrossingIndexPairs parameters lowerInterface
        upperInterface)[index]!
    parameters.cut.CrossingEdge lowerInterface[edge.1]!
        (parameters.liftUpper upperInterface[edge.2]!) ∧
      parameters.cut.lowerLayer.IsVertex lowerInterface[edge.1]! ∧
      parameters.cut.upperLayer.IsVertex upperInterface[edge.2]! := by
  subst lowerInterface
  subst upperInterface
  let lowerInterface :=
    valueFiveInterface parameters.cut.lowerLayer parameters.c
  let upperInterface :=
    valueFiveInterface parameters.cut.upperLayer 0
  have hedgeMem :
      (valueFiveCrossingIndexPairs parameters
        (valueFiveInterface parameters.cut.lowerLayer parameters.c)
        (valueFiveInterface parameters.cut.upperLayer 0))[index] ∈
        (valueFiveCrossingIndexPairs parameters
          (valueFiveInterface parameters.cut.lowerLayer parameters.c)
          (valueFiveInterface parameters.cut.upperLayer 0)).toList :=
    Array.getElem_mem_toList hindex
  simp only [valueFiveCrossingIndexPairs, List.mem_toArray,
    List.mem_flatMap, List.mem_filterMap, List.mem_range] at hedgeMem
  rcases hedgeMem with
    ⟨lowerIndex, hlowerIndex, upperIndex, hupperIndex, hedge⟩
  split at hedge
  next hadjacent =>
    simp only [Option.some.injEq] at hedge
    have hlowerMem :
        (valueFiveInterface parameters.cut.lowerLayer
            parameters.c)[lowerIndex] ∈
          (valueFiveInterface parameters.cut.lowerLayer
            parameters.c).toList :=
      Array.getElem_mem_toList hlowerIndex
    have hupperMem :
        (valueFiveInterface parameters.cut.upperLayer 0)[upperIndex] ∈
          (valueFiveInterface parameters.cut.upperLayer 0).toList :=
      Array.getElem_mem_toList hupperIndex
    have hlowerData :
        parameters.cut.lowerLayer.IsVertex
            (valueFiveInterface parameters.cut.lowerLayer
              parameters.c)[lowerIndex] ∧
          parameters.cut.lowerLayer.coordinate
              (valueFiveInterface parameters.cut.lowerLayer
                parameters.c)[lowerIndex] 0 = parameters.c := by
      have hmem :
          (valueFiveInterface parameters.cut.lowerLayer
              parameters.c)[lowerIndex] ∈
            parameters.cut.lowerLayer.vertices.filter fun vertex =>
              decide
                (parameters.cut.lowerLayer.coordinate vertex 0 =
                  parameters.c) := by
        simpa only [valueFiveInterface, List.toList_toArray] using hlowerMem
      change
        ((valueFiveInterface parameters.cut.lowerLayer
              parameters.c)[lowerIndex] ∈
            parameters.cut.lowerLayer.vertices) ∧
          parameters.cut.lowerLayer.coordinate
              (valueFiveInterface parameters.cut.lowerLayer
                parameters.c)[lowerIndex] 0 = parameters.c
      simpa only [List.mem_filter, decide_eq_true_eq] using hmem
    have hupperData :
        parameters.cut.upperLayer.IsVertex
            (valueFiveInterface parameters.cut.upperLayer 0)[upperIndex] ∧
          parameters.cut.upperLayer.coordinate
              (valueFiveInterface parameters.cut.upperLayer 0)[upperIndex] 0 =
            0 := by
      have hmem :
          (valueFiveInterface parameters.cut.upperLayer 0)[upperIndex] ∈
            parameters.cut.upperLayer.vertices.filter fun vertex =>
              decide (parameters.cut.upperLayer.coordinate vertex 0 = 0) := by
        simpa only [valueFiveInterface, List.toList_toArray] using hupperMem
      change
        ((valueFiveInterface parameters.cut.upperLayer 0)[upperIndex] ∈
            parameters.cut.upperLayer.vertices) ∧
          parameters.cut.upperLayer.coordinate
              (valueFiveInterface parameters.cut.upperLayer 0)[upperIndex] 0 =
            0
      simpa only [List.mem_filter, decide_eq_true_eq] using hmem
    have hlowerHalf :
        parameters.cut.lowerLayer.IsVertex lowerInterface[lowerIndex] := by
      exact hlowerData.1
    have hupperHalf :
        parameters.cut.upperLayer.IsVertex upperInterface[upperIndex] := by
      exact hupperData.1
    have hlowerParent :
        parameters.parent.IsVertex lowerInterface[lowerIndex] :=
      parameters.cut.parent_isVertex_of_lowerLayer_isVertex _
        hlowerHalf
    have hcutRank : parameters.cut.cut < parameters.parent.rank := by
      simp [ValueFiveParameters.cut, ValueFiveParameters.parent,
        directValueFiveRepresentative,
        directValueFiveRepresentativeCut]
      omega
    have hupperParent :
        parameters.parent.IsVertex
          (parameters.liftUpper upperInterface[upperIndex]) := by
      have hside := parameters.cut.onUpperSide_liftUpper
        upperInterface[upperIndex] hcutRank hupperHalf
      simpa [ValueFiveParameters.liftUpper, ValueFiveParameters.cut,
        directValueFiveRepresentativeCut, LayerCut.liftUpper] using hside.1
    have hadjacent' :
        parameters.parent.Adjacent lowerInterface[lowerIndex]
          (parameters.liftUpper upperInterface[upperIndex]) := by
      have hadjacentBounded := hadjacent
      rw [array_getElem!_eq_getElem _ _ hlowerIndex,
        array_getElem!_eq_getElem _ _ hupperIndex] at hadjacentBounded
      simpa [valueFiveAdjacentB, Adjacent, UnitTransfer, hlowerParent,
        hupperParent] using hadjacentBounded
    have hlowerCoordinate :
        parameters.parent.coordinate lowerInterface[lowerIndex] 0 =
          parameters.c := by
      exact hlowerData.2
    have hupperLength :
        upperInterface[upperIndex].length =
          parameters.parent.dimension := by
      rw [parameters.cut.upperLayer.isVertex_length _ hupperHalf,
        parameters.cut.upperLayer_dimension]
    have hupperCoordinate :
        parameters.parent.coordinate
            (parameters.liftUpper upperInterface[upperIndex]) 0 =
          parameters.c + 1 := by
      have hupperZero :
          parameters.parent.coordinate upperInterface[upperIndex] 0 = 0 := by
        simpa [BoundedCompositionLayer.coordinate] using hupperData.2
      have hcoordinate := parameters.cut.liftUpper_coordinate_self
        upperInterface[upperIndex] hupperLength
      simpa [ValueFiveParameters.liftUpper, ValueFiveParameters.cut,
        directValueFiveRepresentativeCut, LayerCut.liftUpper,
        hupperZero] using hcoordinate
    have hcrossing :
        parameters.cut.CrossingEdge lowerInterface[lowerIndex]
          (parameters.liftUpper upperInterface[upperIndex]) := by
      exact ⟨hadjacent', by
        simpa [ValueFiveParameters.cut,
          directValueFiveRepresentativeCut] using hlowerCoordinate, by
        simpa [ValueFiveParameters.cut,
          directValueFiveRepresentativeCut] using hupperCoordinate⟩
    have hedgeBounded :
        (valueFiveCrossingIndexPairs parameters lowerInterface
          upperInterface)[index]! = (lowerIndex, upperIndex) := by
      rw [array_getElem!_eq_getElem _ _ hindex]
      exact hedge.symm
    rw [hedgeBounded]
    simpa [array_getElem!_eq_getElem _ _ hlowerIndex,
      array_getElem!_eq_getElem _ _ hupperIndex] using
      (show
        parameters.cut.CrossingEdge lowerInterface[lowerIndex]
              (parameters.liftUpper upperInterface[upperIndex]) ∧
            parameters.cut.lowerLayer.IsVertex lowerInterface[lowerIndex] ∧
            parameters.cut.upperLayer.IsVertex upperInterface[upperIndex]
          from ⟨hcrossing, hlowerHalf, hupperHalf⟩)
  next hadjacent =>
    simp at hedge

def valueFiveSeparatingProperAtB
    (parameters : ValueFiveParameters)
    (lowerTerminal upperTerminal : Vertex) (cutValue : Nat) : Bool :=
  decide (cutValue < parameters.parent.capacity 0) &&
  decide (parameters.parent.coordinate lowerTerminal 0 ≤ cutValue) &&
  decide (cutValue < parameters.parent.coordinate upperTerminal 0) &&
  decide (parameters.parent.t0 0 < cutValue) &&
  decide (cutValue + 1 < parameters.parent.t1 0)

def valueFiveLowerExtremalB
    (context : ValueFiveConcreteContext) : Bool :=
  let parameters := context.parameters
  let upperTerminal := parameters.liftUpper context.upperTerminal
  (List.range (parameters.parent.capacity 0)).all fun cutValue =>
    !valueFiveSeparatingProperAtB parameters context.lowerTerminal
      upperTerminal cutValue ||
    decide (parameters.c ≤ cutValue)

def valueFiveSoleB (context : ValueFiveConcreteContext) : Bool :=
  let parameters := context.parameters
  let upperTerminal := parameters.liftUpper context.upperTerminal
  (List.range (parameters.parent.capacity 0)).all fun cutValue =>
    !valueFiveSeparatingProperAtB parameters context.lowerTerminal
      upperTerminal cutValue ||
    decide (cutValue = parameters.c)

/-- Check an actual good edge at a specified cut.  Its actual crossing-edge
list and the two profile arrays are shared locally. -/
def valueFiveGoodAtB (context : ValueFiveConcreteContext)
    (cutValue : Nat) : Bool :=
  let parameters := context.parameters
  let parent := parameters.parent
  let upperTerminal := parameters.liftUpper context.upperTerminal
  if hcut : cutValue < parent.capacity 0 then
    let cut := parameters.cutAt cutValue hcut
    let lower := cut.lowerLayer
    let upper := cut.upperLayer
    let lowerProfiles := valueFiveProfiles lower
    let upperProfiles := valueFiveProfiles upper
    valueFiveSeparatingProperAtB parameters context.lowerTerminal
      upperTerminal cutValue &&
    (parent.crossingEdges cut).any fun edge =>
      valueFiveReasonAt lower lowerProfiles context.lowerTerminal
          edge.1 = .clear &&
        valueFiveReasonAt upper upperProfiles (cut.translateUpper edge.2)
          (cut.translateUpper upperTerminal) = .clear
  else false

def valueFiveNormalizedDiagonalB
    (context : ValueFiveConcreteContext) : Bool :=
  let parameters := context.parameters
  let layer := parameters.parent
  let left := context.lowerTerminal
  let right := parameters.liftUpper context.upperTerminal
  let normalized := layer.normalizePlanar
  let normalizedLeft := layer.normalizePlanarWord left
  let normalizedRight := layer.normalizePlanarWord right
  orderedPlanarViews.any fun view =>
    decide (5 ≤ normalized.rank) &&
    decide (normalized.permute view =
      ({ capacities := [normalized.rank, 2, 3],
          rank := normalized.rank } : BoundedCompositionLayer)) &&
    (decide (view.permuteWord normalizedLeft =
        [normalized.rank - 4, 1, 3]) &&
      decide (view.permuteWord normalizedRight =
        [normalized.rank - 1, 1, 0]) ||
    decide (view.permuteWord normalizedLeft =
        [normalized.rank - 1, 1, 0]) &&
      decide (view.permuteWord normalizedRight =
        [normalized.rank - 4, 1, 3]))

def valueFiveContextWords (context : ValueFiveConcreteContext) :
    Nat × Nat × Bool × Bool ×
      List AppendixAReason × List AppendixAReason :=
  let cache := valueFiveBuildCache context.parameters
  let lower := cache.lowerWords.find? fun word =>
    word.terminal = context.lowerTerminal
  let upper := cache.upperWords.find? fun word =>
    word.terminal = context.upperTerminal
  (cache.lowerLength, cache.upperLength, cache.lowerShift, cache.upperShift,
    (lower.map fun word => word.word.toList).getD [],
    (upper.map fun word => word.word.toList).getD [])

def valueFiveMatchingRow
    (context : ValueFiveConcreteContext) : Option AppendixARow :=
  let data := valueFiveContextWords context
  appendixARows.find? fun row =>
    row.lowerLength = data.1 &&
    row.upperLength = data.2.1 &&
    row.lowerShift = data.2.2.1 &&
    row.upperShift = data.2.2.2.1 &&
    decodeAppendixAWord row.lowerText = data.2.2.2.2.1 &&
    decodeAppendixAWord row.upperText = data.2.2.2.2.2

/-- Appendix-A membership plus the intrinsic outcome at the current
lower-extremal position. -/
def valueFiveConcreteOutcomeB
    (context : ValueFiveConcreteContext) : Bool :=
  match valueFiveMatchingRow context with
  | none => false
  | some row =>
      let parameters := context.parameters
      let upperTerminal := parameters.liftUpper context.upperTerminal
      let bad := valueFiveBadStarB parameters.parent
        (valueFiveProfiles parameters.parent) context.lowerTerminal
        upperTerminal
      if row.outcome = .blocked then
        bad
      else if bad then
        false
      else if !valueFiveLowerExtremalB context then
        true
      else if valueFiveSoleB context then
        valueFiveNormalizedDiagonalB context
      else
        valueFiveGoodAtB context (parameters.c + 1)

/-- The Section-4 representative checker, independent of the all-order
source-to-cell reduction. -/
def directSaturationCellCheck
    (cell : DirectSaturationCell) : Bool :=
  let context := cell.context
  let data := valueFiveContextWords context
  decide (1 ≤ context.parameters.c) &&
  decide (context.parameters.c ≤ 5) &&
  decide (1 ≤ context.parameters.delta) &&
  decide (context.parameters.delta ≤ 5) &&
  decide (1 ≤ context.parameters.b) &&
  decide (context.parameters.b ≤ 5) &&
  decide (1 ≤ context.parameters.d) &&
  decide (context.parameters.d ≤ 5) &&
  decide (2 ≤ context.parameters.residualRank) &&
  decide (context.parameters.residualRank <
    context.parameters.b + context.parameters.d) &&
  decide (context.lowerTerminal ∈ context.parameters.parent.vertices) &&
  decide (context.parameters.liftUpper context.upperTerminal ∈
    context.parameters.parent.vertices) &&
  valueFiveSeparatingProperAtB context.parameters context.lowerTerminal
    (context.parameters.liftUpper context.upperTerminal)
    context.parameters.c &&
  decide (context.parameters.parent.rowLength .view012
    context.parameters.c = cell.lowerLength) &&
  decide (context.parameters.parent.rowLength .view012
    (context.parameters.c + 1) = cell.upperLength) &&
  decide (decide (context.parameters.parent.columnLower .view012
    context.parameters.c =
      context.parameters.parent.columnLower .view012
        (context.parameters.c + 1)) = !cell.lowerShift) &&
  decide (decide (context.parameters.parent.columnUpper .view012
    context.parameters.c =
      context.parameters.parent.columnUpper .view012
        (context.parameters.c + 1)) = !cell.upperShift) &&
  decide (data.1 = cell.lowerLength) &&
  decide (data.2.1 = cell.upperLength) &&
  decide (data.2.2.1 = cell.lowerShift) &&
  decide (data.2.2.2.1 = cell.upperShift) &&
  decide (data.2.2.2.2.1 = decodeAppendixAWord cell.lowerText) &&
  decide (data.2.2.2.2.2 = decodeAppendixAWord cell.upperText) &&
  decide (valueFiveBadStarB context.parameters.parent
    (valueFiveProfiles context.parameters.parent) context.lowerTerminal
    (context.parameters.liftUpper context.upperTerminal) = cell.wholeBad) &&
  decide (valueFiveLowerExtremalB context = true) &&
  decide (valueFiveSoleB context = cell.sole) &&
  decide (valueFiveGoodAtB context context.parameters.c = false) &&
  decide (valueFiveGoodAtB context (context.parameters.c + 1) =
    cell.adjacent) &&
  decide (valueFiveNormalizedDiagonalB context = cell.diagonal)

def DirectSaturationCell.IsChecked
    (cell : DirectSaturationCell) : Prop :=
  directSaturationCellCheck cell = true

set_option maxRecDepth 10000 in
/-- The single efficient finite certificate.  It checks both the complete
value-five outcome table and the sixteen saturation representatives.  In the
first conjunct 2,500 parents are cached once and only 1,254 covered contexts
reach the outcome evaluator. -/
theorem valueFiveConcreteOutcome_checked :
    valueFiveConcreteContexts.all valueFiveConcreteOutcomeB = true ∧
      directSaturationCells.all directSaturationCellCheck = true := by
  native_decide

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
