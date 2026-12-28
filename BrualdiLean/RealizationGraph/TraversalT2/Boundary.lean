/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/

set_option autoImplicit false


/-!
# Concrete boundary for the promoted traversal characterization (T2)

Everything below is derived from `capacities` and `rank`.  In particular,
`vertices`, `edges`, all six planar views, row profiles, `Corridor`, and
`SmallFactorStar` are definitions, not parameters of a public proposition.
The declarations remain assertion-free: this namespace contains data and
definitions of propositions, but no theorem, axiom, example, or executable
claim that any campaign statement is true.
-/

namespace BrualdiInterchange.TraversalT2

/-- All bounded words for a displayed capacity vector, before fixing rank. -/
def boundedWords : List Nat → List (List Nat)
  | [] => [[]]
  | capacity :: capacities =>
      (List.range (capacity + 1)).flatMap fun entry =>
        (boundedWords capacities).map fun word => entry :: word

/-- Replace the entry at a zero-based coordinate. -/
def replaceAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: tail, 0, value => value :: tail
  | head :: tail, coordinate + 1, value =>
      head :: replaceAt tail coordinate value

/-- Delete every word coordinate whose displayed capacity is zero. -/
def eraseZeroCoordinates : List Nat → List Nat → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | capacity :: capacities, entry :: word =>
      if capacity = 0 then
        eraseZeroCoordinates capacities word
      else
        entry :: eraseZeroCoordinates capacities word

/-- A bounded-composition layer in arbitrary displayed dimension. -/
structure BoundedCompositionLayer where
  capacities : List Nat
  rank : Nat
deriving DecidableEq, Repr

namespace BoundedCompositionLayer

/-- Vertices are concrete coordinate words. -/
abbrev Vertex := List Nat

/-- The displayed number of coordinates. -/
def dimension (layer : BoundedCompositionLayer) : Nat :=
  layer.capacities.length

/-- The sum of the displayed capacities. -/
def totalCapacity (layer : BoundedCompositionLayer) : Nat :=
  layer.capacities.sum

/-- Coordinate lookup, totalized only to keep helper definitions executable. -/
def coordinate (_layer : BoundedCompositionLayer) (word : Vertex) (index : Nat) : Nat :=
  word.getD index 0

/-- Capacity lookup at a zero-based coordinate. -/
def capacity (layer : BoundedCompositionLayer) (index : Nat) : Nat :=
  layer.capacities.getD index 0

/-- The actual finite vertex list computed from capacities and rank. -/
def vertices (layer : BoundedCompositionLayer) : List Vertex :=
  (boundedWords layer.capacities).filter fun word =>
    decide (word.sum = layer.rank)

/-- Literal membership in the computed layer. -/
def IsVertex (layer : BoundedCompositionLayer) (word : Vertex) : Prop :=
  word ∈ layer.vertices

/-- Executable one-directed-unit-transfer test. -/
def unitTransferB (layer : BoundedCompositionLayer)
    (source target : Vertex) : Bool :=
  (List.range layer.dimension).any fun gain =>
    (List.range layer.dimension).any fun loss =>
      decide (gain ≠ loss) &&
      decide (layer.coordinate target gain = layer.coordinate source gain + 1) &&
      decide (layer.coordinate source loss = layer.coordinate target loss + 1) &&
      (List.range layer.dimension).all fun current =>
        decide (current = gain ∨ current = loss) ||
          decide (layer.coordinate source current = layer.coordinate target current)

/-- One directed transfer reflected by the executable test. -/
def UnitTransfer (layer : BoundedCompositionLayer)
    (source target : Vertex) : Prop :=
  layer.unitTransferB source target = true

/-- Undirected unit-transfer adjacency on the actual layer. -/
def Adjacent (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  layer.IsVertex left ∧
  layer.IsVertex right ∧
  (layer.UnitTransfer left right ∨ layer.UnitTransfer right left)

/-- Boolean reflection of actual adjacency, used only to enumerate edges. -/
def adjacentB (layer : BoundedCompositionLayer)
    (left right : Vertex) : Bool :=
  decide (left ∈ layer.vertices) &&
  decide (right ∈ layer.vertices) &&
  (layer.unitTransferB left right || layer.unitTransferB right left)

/-- The actual undirected edge list, represented once using vertex-list order. -/
def edges (layer : BoundedCompositionLayer) : List (Vertex × Vertex) :=
  layer.vertices.zipIdx.flatMap fun left =>
    (layer.vertices.zipIdx.filter fun right =>
      decide (left.2 < right.2) && layer.adjacentB left.1 right.1).map fun right =>
        (left.1, right.1)

/-- Every displayed capacity is positive. -/
def PositiveCapacities (layer : BoundedCompositionLayer) : Prop :=
  ∀ coordinate : Fin layer.dimension, 0 < layer.capacity coordinate.1

/-- The rank is strictly between zero and total capacity. -/
def ProperRank (layer : BoundedCompositionLayer) : Prop :=
  0 < layer.rank ∧ layer.rank < layer.totalCapacity

/-- Remove zero-capacity coordinates from a recursive half presentation. -/
def effectiveLayer (layer : BoundedCompositionLayer) : BoundedCompositionLayer where
  capacities := layer.capacities.filter fun capacity => decide (0 < capacity)
  rank := layer.rank

/-- Normalize a word in parallel with `effectiveLayer`. -/
def effectiveWord (layer : BoundedCompositionLayer) (word : Vertex) : Vertex :=
  eraseZeroCoordinates layer.capacities word

/-- Effective dimension after zero-capacity deletion. -/
def effectiveDimension (layer : BoundedCompositionLayer) : Nat :=
  layer.effectiveLayer.dimension

end BoundedCompositionLayer

/-! ## Concrete paths, planar views, rows, and Bad* -/

def ListConsecutive {α : Type} (relation : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | first :: second :: tail =>
      relation first second ∧ ListConsecutive relation (second :: tail)

namespace BoundedCompositionLayer

def SpanningPathOrder (layer : BoundedCompositionLayer)
    (start finish : Vertex) (order : List Vertex) : Prop :=
  layer.IsVertex start ∧
  layer.IsVertex finish ∧
  order.head? = some start ∧
  order.getLast? = some finish ∧
  order.Nodup ∧
  ListConsecutive layer.Adjacent order ∧
  ∀ vertex : Vertex, vertex ∈ order ↔ vertex ∈ layer.vertices

def HasSpanningPath (layer : BoundedCompositionLayer)
    (start finish : Vertex) : Prop :=
  ∃ order : List Vertex, layer.SpanningPathOrder start finish order

def HamiltonConnected (layer : BoundedCompositionLayer) : Prop :=
  ∀ start : Vertex,
    ∀ finish : Vertex,
      layer.IsVertex start →
      layer.IsVertex finish →
      start ≠ finish →
      layer.HasSpanningPath start finish

end BoundedCompositionLayer

inductive OrderedPlanarView where
  | view012 | view021 | view102 | view120 | view201 | view210
deriving DecidableEq, Repr

def OrderedPlanarView.rowCoordinate : OrderedPlanarView → Nat
  | .view012 | .view021 => 0
  | .view102 | .view120 => 1
  | .view201 | .view210 => 2

def OrderedPlanarView.columnCoordinate : OrderedPlanarView → Nat
  | .view012 => 1
  | .view021 => 2
  | .view102 => 0
  | .view120 => 2
  | .view201 => 0
  | .view210 => 1

def OrderedPlanarView.residualCoordinate : OrderedPlanarView → Nat
  | .view012 => 2
  | .view021 => 1
  | .view102 => 2
  | .view120 => 0
  | .view201 => 1
  | .view210 => 0

def orderedPlanarViews : List OrderedPlanarView :=
  [.view012, .view021, .view102, .view120, .view201, .view210]

structure RowPosition where
  row : Nat
  column : Nat
deriving DecidableEq, Repr

namespace BoundedCompositionLayer

def rowLower (layer : BoundedCompositionLayer) (view : OrderedPlanarView) : Nat :=
  layer.rank -
    (layer.capacity view.columnCoordinate +
      layer.capacity view.residualCoordinate)

def rowUpper (layer : BoundedCompositionLayer) (view : OrderedPlanarView) : Nat :=
  min (layer.capacity view.rowCoordinate) layer.rank

def columnLower (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (rowValue : Nat) : Nat :=
  layer.rank - rowValue - layer.capacity view.residualCoordinate

def columnUpper (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (rowValue : Nat) : Nat :=
  min (layer.capacity view.columnCoordinate) (layer.rank - rowValue)

def rowLength (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (rowValue : Nat) : Nat :=
  if layer.rowLower view ≤ rowValue ∧ rowValue ≤ layer.rowUpper view then
    layer.columnUpper view rowValue - layer.columnLower view rowValue + 1
  else
    0

def rowValues (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) : List Nat :=
  (List.range (layer.rowUpper view + 1 - layer.rowLower view)).map fun offset =>
    layer.rowLower view + offset

def rowProfile (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) : List Nat :=
  (layer.rowValues view).map fun rowValue => layer.rowLength view rowValue

def rowVertices (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (rowValue : Nat) : List Vertex :=
  layer.vertices.filter fun vertex =>
    decide (layer.coordinate vertex view.rowCoordinate = rowValue)

def rowPosition (layer : BoundedCompositionLayer)
    (view : OrderedPlanarView) (vertex : Vertex) : RowPosition where
  row := layer.coordinate vertex view.rowCoordinate - layer.rowLower view
  column :=
    layer.coordinate vertex view.columnCoordinate -
      layer.columnLower view (layer.coordinate vertex view.rowCoordinate)

end BoundedCompositionLayer

inductive SmallFactorTemplate where
  | triangle6 | parallelogram9 | trapezoid9 | triangle10
deriving DecidableEq, Repr

inductive LiteralOrientation where
  | original | reversed | palindromic
deriving DecidableEq, Repr

structure BadStarLiteralRow where
  template : SmallFactorTemplate
  orientation : LiteralOrientation
  profile : List Nat
  first : RowPosition
  second : RowPosition
deriving DecidableEq, Repr

/-- The literal 18-row complement-closed table from Round 64, Section 1. -/
def badStarLiteralRows : List BadStarLiteralRow := [
  { template := .triangle6, orientation := .original,
    profile := [3, 2, 1], first := ⟨0, 0⟩, second := ⟨1, 1⟩ },
  { template := .triangle6, orientation := .original,
    profile := [3, 2, 1], first := ⟨0, 1⟩, second := ⟨2, 0⟩ },
  { template := .triangle6, orientation := .original,
    profile := [3, 2, 1], first := ⟨0, 2⟩, second := ⟨1, 0⟩ },
  { template := .triangle6, orientation := .reversed,
    profile := [1, 2, 3], first := ⟨0, 0⟩, second := ⟨2, 1⟩ },
  { template := .triangle6, orientation := .reversed,
    profile := [1, 2, 3], first := ⟨1, 0⟩, second := ⟨2, 2⟩ },
  { template := .triangle6, orientation := .reversed,
    profile := [1, 2, 3], first := ⟨1, 1⟩, second := ⟨2, 0⟩ },
  { template := .parallelogram9, orientation := .palindromic,
    profile := [3, 3, 3], first := ⟨0, 1⟩, second := ⟨1, 0⟩ },
  { template := .parallelogram9, orientation := .palindromic,
    profile := [3, 3, 3], first := ⟨0, 1⟩, second := ⟨1, 2⟩ },
  { template := .parallelogram9, orientation := .palindromic,
    profile := [3, 3, 3], first := ⟨1, 0⟩, second := ⟨2, 1⟩ },
  { template := .parallelogram9, orientation := .palindromic,
    profile := [3, 3, 3], first := ⟨1, 2⟩, second := ⟨2, 1⟩ },
  { template := .trapezoid9, orientation := .original,
    profile := [4, 3, 2], first := ⟨1, 0⟩, second := ⟨1, 2⟩ },
  { template := .trapezoid9, orientation := .reversed,
    profile := [2, 3, 4], first := ⟨1, 0⟩, second := ⟨1, 2⟩ },
  { template := .triangle10, orientation := .original,
    profile := [4, 3, 2, 1], first := ⟨0, 1⟩, second := ⟨2, 1⟩ },
  { template := .triangle10, orientation := .original,
    profile := [4, 3, 2, 1], first := ⟨0, 2⟩, second := ⟨2, 0⟩ },
  { template := .triangle10, orientation := .original,
    profile := [4, 3, 2, 1], first := ⟨1, 0⟩, second := ⟨1, 2⟩ },
  { template := .triangle10, orientation := .reversed,
    profile := [1, 2, 3, 4], first := ⟨1, 0⟩, second := ⟨3, 2⟩ },
  { template := .triangle10, orientation := .reversed,
    profile := [1, 2, 3, 4], first := ⟨1, 1⟩, second := ⟨3, 1⟩ },
  { template := .triangle10, orientation := .reversed,
    profile := [1, 2, 3, 4], first := ⟨2, 0⟩, second := ⟨2, 2⟩ }
]

namespace BoundedCompositionLayer

def Corridor (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  layer.dimension = 3 ∧
  layer.IsVertex left ∧
  layer.IsVertex right ∧
  left ≠ right ∧
  ∃ view : OrderedPlanarView,
    view ∈ orderedPlanarViews ∧
    layer.coordinate left view.rowCoordinate =
      layer.coordinate right view.rowCoordinate ∧
    layer.rowLower view < layer.coordinate left view.rowCoordinate ∧
    layer.coordinate left view.rowCoordinate < layer.rowUpper view ∧
    layer.rowLength view (layer.coordinate left view.rowCoordinate) = 2 ∧
    ∀ vertex : Vertex,
      vertex ∈ layer.rowVertices view
        (layer.coordinate left view.rowCoordinate) ↔
        vertex = left ∨ vertex = right

def MatchesBadStarLiteralRow (layer : BoundedCompositionLayer)
    (left right : Vertex) (view : OrderedPlanarView)
    (literal : BadStarLiteralRow) : Prop :=
  layer.rowProfile view = literal.profile ∧
  ((layer.rowPosition view left = literal.first ∧
      layer.rowPosition view right = literal.second) ∨
    (layer.rowPosition view left = literal.second ∧
      layer.rowPosition view right = literal.first))

def SmallFactorStar (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  layer.dimension = 3 ∧
  layer.IsVertex left ∧
  layer.IsVertex right ∧
  left ≠ right ∧
  ¬ layer.Adjacent left right ∧
  ∃ view : OrderedPlanarView,
    view ∈ orderedPlanarViews ∧
    ∃ literal : BadStarLiteralRow,
      literal ∈ badStarLiteralRows ∧
      layer.MatchesBadStarLiteralRow left right view literal

def BadStar (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  layer.Corridor left right ∨ layer.SmallFactorStar left right

end BoundedCompositionLayer

/-! ## Concrete cut halves and one-crossing interfaces -/

/-- A real row cut in one displayed coordinate. -/
structure LayerCut (layer : BoundedCompositionLayer) where
  coordinate : Nat
  coordinate_lt_dimension : coordinate < layer.dimension
  cut : Nat
  cut_lt_capacity : cut < layer.capacity coordinate

namespace LayerCut

/-- The lower induced half, in the untranslated parent coordinates. -/
def lowerLayer {layer : BoundedCompositionLayer}
    (current : LayerCut layer) : BoundedCompositionLayer where
  capacities := replaceAt layer.capacities current.coordinate current.cut
  rank := layer.rank

/-- The translated upper induced half. -/
def upperLayer {layer : BoundedCompositionLayer}
    (current : LayerCut layer) : BoundedCompositionLayer where
  capacities := replaceAt layer.capacities current.coordinate
    (layer.capacity current.coordinate - current.cut - 1)
  rank := layer.rank - current.cut - 1

/-- Translate a parent upper-half word down by `cut+1`. -/
def translateUpper {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex) :
    BoundedCompositionLayer.Vertex :=
  replaceAt word current.coordinate
    (layer.coordinate word current.coordinate - current.cut - 1)

/-- Translate an upper-half word back into the parent layer. -/
def liftUpper {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex) :
    BoundedCompositionLayer.Vertex :=
  replaceAt word current.coordinate
    (layer.coordinate word current.coordinate + current.cut + 1)

/-- A word lies on the lower side of the cut. -/
def OnLowerSide {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex) : Prop :=
  layer.IsVertex word ∧
  layer.coordinate word current.coordinate ≤ current.cut

/-- A word lies on the upper side of the cut. -/
def OnUpperSide {layer : BoundedCompositionLayer}
    (current : LayerCut layer) (word : BoundedCompositionLayer.Vertex) : Prop :=
  layer.IsVertex word ∧
  current.cut < layer.coordinate word current.coordinate

/-- The endpoints occupy opposite sides in the displayed orientation. -/
def Separates {layer : BoundedCompositionLayer}
    (current : LayerCut layer)
    (lowerTerminal upperTerminal : BoundedCompositionLayer.Vertex) : Prop :=
  current.OnLowerSide lowerTerminal ∧ current.OnUpperSide upperTerminal

/-- One actual parent edge crossing this cut. -/
def CrossingEdge {layer : BoundedCompositionLayer}
    (current : LayerCut layer)
    (lowerInterface upperInterface : BoundedCompositionLayer.Vertex) : Prop :=
  layer.Adjacent lowerInterface upperInterface ∧
  layer.coordinate lowerInterface current.coordinate = current.cut ∧
  layer.coordinate upperInterface current.coordinate = current.cut + 1

/-- A boundary cut deletes the split coordinate from at least one half. -/
def IsBoundary {layer : BoundedCompositionLayer}
    (current : LayerCut layer) : Prop :=
  current.cut = 0 ∨ current.cut + 1 = layer.capacity current.coordinate

end LayerCut

namespace BoundedCompositionLayer

/-- Actual neighbors of a vertex in the computed layer. -/
def neighbors (layer : BoundedCompositionLayer) (vertex : Vertex) : List Vertex :=
  layer.vertices.filter fun candidate => layer.adjacentB vertex candidate

/-- A computed singleton layer. -/
def IsSingleton (layer : BoundedCompositionLayer) : Prop :=
  ∃ unique : Vertex, layer.vertices = [unique]

/-- A nontrivial computed path graph, stated via a spanning ordering whose
only graph edges are consecutive ordering pairs. -/
def IsNontrivialPathLayer (layer : BoundedCompositionLayer) : Prop :=
  ∃ order : List Vertex,
    2 ≤ order.length ∧
    order.Nodup ∧
    (∀ vertex : Vertex, vertex ∈ order ↔ vertex ∈ layer.vertices) ∧
    ListConsecutive layer.Adjacent order ∧
    ∀ left : Vertex,
      ∀ right : Vertex,
        layer.Adjacent left right →
        ∃ before : List Vertex,
          ∃ after : List Vertex,
            order = before ++ left :: right :: after ∨
            order = before ++ right :: left :: after

/-- The two degree-one endpoints of a nontrivial computed path layer. -/
def ArePathExtremes (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  layer.IsVertex left ∧
  layer.IsVertex right ∧
  left ≠ right ∧
  (layer.neighbors left).length = 1 ∧
  (layer.neighbors right).length = 1

/-- The exact recursive pair convention.  Singleton equality is admitted;
nontrivial path halves admit only their two extremes; a positive proper
three-dimensional effective half admits exactly a distinct Bad*-negative
pair; effective dimension at least four admits a distinct pair. -/
def DegenerateAwarePair (layer : BoundedCompositionLayer)
    (left right : Vertex) : Prop :=
  layer.IsVertex left ∧
  layer.IsVertex right ∧
  ((layer.IsSingleton ∧ left = right) ∨
    (layer.IsNontrivialPathLayer ∧ layer.ArePathExtremes left right) ∨
    (layer.effectiveLayer.PositiveCapacities ∧
      layer.effectiveLayer.ProperRank ∧
      layer.effectiveDimension = 3 ∧
      left ≠ right ∧
      ¬ layer.effectiveLayer.BadStar
        (layer.effectiveWord left) (layer.effectiveWord right)) ∨
    (4 ≤ layer.effectiveDimension ∧ left ≠ right))

end BoundedCompositionLayer

/-- A parent-compatible boundary instance for the four-dimensional first
lift.  Its terminals and interface carriers are actual words of one parent
layer; rejection below is computed by forming and normalizing its two halves. -/
structure FourDimensionalBoundaryInstance where
  layer : BoundedCompositionLayer
  positive : layer.PositiveCapacities
  proper : layer.ProperRank
  dimension_four : layer.dimension = 4
  cut : LayerCut layer
  boundary : cut.IsBoundary
  lowerTerminal : BoundedCompositionLayer.Vertex
  upperTerminal : BoundedCompositionLayer.Vertex
  separates : cut.Separates lowerTerminal upperTerminal
  terminals_distinct : lowerTerminal ≠ upperTerminal

namespace FourDimensionalBoundaryInstance

/-- Equality-or-planar-Bad* rejection on the lower half, with singleton
equality deliberately removed. -/
def RejectedLower (current : FourDimensionalBoundaryInstance)
    (interface : BoundedCompositionLayer.Vertex) : Prop :=
  current.cut.lowerLayer.IsVertex current.lowerTerminal ∧
  current.cut.lowerLayer.IsVertex interface ∧
  ¬ current.cut.lowerLayer.IsSingleton ∧
  (current.lowerTerminal = interface ∨
    (current.cut.lowerLayer.effectiveDimension = 3 ∧
      current.cut.lowerLayer.effectiveLayer.BadStar
        (current.cut.lowerLayer.effectiveWord current.lowerTerminal)
        (current.cut.lowerLayer.effectiveWord interface)))

/-- Equality-or-planar-Bad* rejection on the translated upper half, again
with the singleton convention explicit. -/
def RejectedUpper (current : FourDimensionalBoundaryInstance)
    (interface : BoundedCompositionLayer.Vertex) : Prop :=
  current.cut.upperLayer.IsVertex
      (current.cut.translateUpper current.upperTerminal) ∧
  current.cut.upperLayer.IsVertex
      (current.cut.translateUpper interface) ∧
  ¬ current.cut.upperLayer.IsSingleton ∧
  (current.cut.translateUpper current.upperTerminal =
      current.cut.translateUpper interface ∨
    (current.cut.upperLayer.effectiveDimension = 3 ∧
      current.cut.upperLayer.effectiveLayer.BadStar
        (current.cut.upperLayer.effectiveWord
          (current.cut.translateUpper current.upperTerminal))
        (current.cut.upperLayer.effectiveWord
          (current.cut.translateUpper interface))))

end FourDimensionalBoundaryInstance

/-! ## Public proposition boundary -/

/-- Necessity for the complete internal-row obstruction. -/
def CorridorNecessityStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ left : BoundedCompositionLayer.Vertex,
      ∀ right : BoundedCompositionLayer.Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 3 →
        left ≠ right →
        layer.Corridor left right →
        ¬ layer.HasSpanningPath left right

/-- Necessity for all eighteen literal views of the four small graphs. -/
def SmallFactorNecessityStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ left : BoundedCompositionLayer.Vertex,
      ∀ right : BoundedCompositionLayer.Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 3 →
        left ≠ right →
        layer.SmallFactorStar left right →
        ¬ layer.HasSpanningPath left right

/-- The complete obstruction direction. -/
def BadStarNecessityStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ left : BoundedCompositionLayer.Vertex,
      ∀ right : BoundedCompositionLayer.Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 3 →
        left ≠ right →
        layer.BadStar left right →
        ¬ layer.HasSpanningPath left right

/-- Round-64 SELECTION on actual cut halves and actual crossing edges.
Endpoint orientation is part of the witness, as required by the repaired
pair-existential statement. -/
def PlanarSelectionStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ left : BoundedCompositionLayer.Vertex,
      ∀ right : BoundedCompositionLayer.Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 3 →
        layer.IsVertex left →
        layer.IsVertex right →
        left ≠ right →
        ¬ layer.BadStar left right →
        ∃ lowerTerminal : BoundedCompositionLayer.Vertex,
          ∃ upperTerminal : BoundedCompositionLayer.Vertex,
            ∃ cut : LayerCut layer,
              ∃ lowerInterface : BoundedCompositionLayer.Vertex,
                ∃ upperInterface : BoundedCompositionLayer.Vertex,
                  ((lowerTerminal = left ∧ upperTerminal = right) ∨
                    (lowerTerminal = right ∧ upperTerminal = left)) ∧
                  cut.Separates lowerTerminal upperTerminal ∧
                  cut.CrossingEdge lowerInterface upperInterface ∧
                  cut.lowerLayer.DegenerateAwarePair
                    lowerTerminal lowerInterface ∧
                  cut.upperLayer.DegenerateAwarePair
                    (cut.translateUpper upperInterface)
                    (cut.translateUpper upperTerminal)

/-- Concrete concatenation across one selected crossing edge.  The upper
ordering is translated back to parent coordinates before concatenation. -/
def PlanarHalfPathGlueStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ cut : LayerCut layer,
      ∀ lowerTerminal : BoundedCompositionLayer.Vertex,
        ∀ upperTerminal : BoundedCompositionLayer.Vertex,
          ∀ lowerInterface : BoundedCompositionLayer.Vertex,
            ∀ upperInterface : BoundedCompositionLayer.Vertex,
              ∀ lowerOrder : List BoundedCompositionLayer.Vertex,
                ∀ upperOrder : List BoundedCompositionLayer.Vertex,
                  cut.Separates lowerTerminal upperTerminal →
                  cut.CrossingEdge lowerInterface upperInterface →
                  cut.lowerLayer.SpanningPathOrder
                    lowerTerminal lowerInterface lowerOrder →
                  cut.upperLayer.SpanningPathOrder
                    (cut.translateUpper upperInterface)
                    (cut.translateUpper upperTerminal) upperOrder →
                  layer.SpanningPathOrder lowerTerminal upperTerminal
                    (lowerOrder ++ upperOrder.map cut.liftUpper)

/-- The Round-64 strong-induction step, with the induction hypothesis exposed
only for strictly smaller concrete positive proper planar layers. -/
def PlanarStrongInductionStepStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ left : BoundedCompositionLayer.Vertex,
      ∀ right : BoundedCompositionLayer.Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 3 →
        layer.IsVertex left →
        layer.IsVertex right →
        left ≠ right →
        ¬ layer.BadStar left right →
        (∀ smaller : BoundedCompositionLayer,
          ∀ smallerLeft : BoundedCompositionLayer.Vertex,
            ∀ smallerRight : BoundedCompositionLayer.Vertex,
              smaller.PositiveCapacities →
              smaller.ProperRank →
              smaller.dimension = 3 →
              smaller.vertices.length < layer.vertices.length →
              smaller.IsVertex smallerLeft →
              smaller.IsVertex smallerRight →
              smallerLeft ≠ smallerRight →
              ¬ smaller.BadStar smallerLeft smallerRight →
              smaller.HasSpanningPath smallerLeft smallerRight) →
        layer.HasSpanningPath left right

/-- Planar sufficiency separated from the final iff. -/
def PlanarSufficiencyStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ left : BoundedCompositionLayer.Vertex,
      ∀ right : BoundedCompositionLayer.Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 3 →
        layer.IsVertex left →
        layer.IsVertex right →
        left ≠ right →
        ¬ layer.BadStar left right →
        layer.HasSpanningPath left right

/-- The promoted planar characterization. -/
def PlanarCharacterizationStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ left : BoundedCompositionLayer.Vertex,
      ∀ right : BoundedCompositionLayer.Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 3 →
        layer.IsVertex left →
        layer.IsVertex right →
        left ≠ right →
        ((¬ layer.HasSpanningPath left right) ↔ layer.BadStar left right)

/-- The named Round-64 implication from the concrete selector, elementary
half-path glue, and strong-induction step to planar sufficiency. -/
def PlanarGlueInductionAssemblyStatement : Prop :=
  PlanarSelectionStatement →
  PlanarHalfPathGlueStatement →
  PlanarStrongInductionStepStatement →
  PlanarSufficiencyStatement

/-- Round-71 dimension reduction: the four-dimensional theorem supplies all
higher displayed dimensions under the same positive/proper hypotheses. -/
def HigherDimensionalReductionStatement : Prop :=
  (∀ layer : BoundedCompositionLayer,
    ∀ left : BoundedCompositionLayer.Vertex,
      ∀ right : BoundedCompositionLayer.Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 4 →
        layer.IsVertex left →
        layer.IsVertex right →
        left ≠ right →
        layer.HasSpanningPath left right) →
  ∀ layer : BoundedCompositionLayer,
    ∀ left : BoundedCompositionLayer.Vertex,
      ∀ right : BoundedCompositionLayer.Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        4 ≤ layer.dimension →
        layer.IsVertex left →
        layer.IsVertex right →
        left ≠ right →
        layer.HasSpanningPath left right

/-- Round-72 boundary avoidance on an actual four-dimensional parent, actual
computed cut halves, and the complete equality-or-planar-Bad* rejection sets. -/
def FourDimensionalBoundaryAvoidanceStatement : Prop :=
  ∀ current : FourDimensionalBoundaryInstance,
    ∃ lowerInterface : BoundedCompositionLayer.Vertex,
      ∃ upperInterface : BoundedCompositionLayer.Vertex,
        current.cut.CrossingEdge lowerInterface upperInterface ∧
        ¬ current.RejectedLower lowerInterface ∧
        ¬ current.RejectedUpper upperInterface

/-- Four-dimensional FEAS, kept separate so boundary avoidance cannot be
silently folded into the higher-dimensional induction hypothesis. -/
def FourDimensionalFEASStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ left : BoundedCompositionLayer.Vertex,
      ∀ right : BoundedCompositionLayer.Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        layer.dimension = 4 →
        layer.IsVertex left →
        layer.IsVertex right →
        left ≠ right →
        layer.HasSpanningPath left right

/-- The four-dimensional induction assembly.  This is the load-bearing bridge
from the promoted planar base and Round-72 boundary avoidance to 4D FEAS. -/
def FourDimensionalBoundaryInductionStatement : Prop :=
  PlanarCharacterizationStatement →
  PlanarHalfPathGlueStatement →
  FourDimensionalBoundaryAvoidanceStatement →
  FourDimensionalFEASStatement

/-- T2: the exact unified characterization.  The displayed-dimension `k=3`
clause is sound because every quantified capacity is positive. -/
def UnifiedCharacterizationStatement : Prop :=
  ∀ layer : BoundedCompositionLayer,
    ∀ left : BoundedCompositionLayer.Vertex,
      ∀ right : BoundedCompositionLayer.Vertex,
        layer.PositiveCapacities →
        layer.ProperRank →
        3 ≤ layer.dimension →
        layer.IsVertex left →
        layer.IsVertex right →
        left ≠ right →
        ((¬ layer.HasSpanningPath left right) ↔
          layer.dimension = 3 ∧ layer.BadStar left right)

/-- Final glue of the named campaign dependencies. -/
def UnifiedAssemblyStatement : Prop :=
  PlanarCharacterizationStatement →
  PlanarHalfPathGlueStatement →
  FourDimensionalBoundaryAvoidanceStatement →
  FourDimensionalBoundaryInductionStatement →
  HigherDimensionalReductionStatement →
  UnifiedCharacterizationStatement

end BrualdiInterchange.TraversalT2
