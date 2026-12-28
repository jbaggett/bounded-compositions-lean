/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.Pancyclic

/-! # Vertex-pancyclicity: statements, transport, and the split through a vertex

`HasCycleOfLengthThrough` and `VertexPancyclic` fix the statement boundary.
Three tools follow: transport along a layer graph isomorphism, the global
complement `x ↦ a - x` as a layer graph isomorphism in every dimension, and
the split of `PancyclicSplit` with a prescribed vertex of the upper half
tracked through every cycle.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- A cycle on exactly `k` distinct vertices of the layer, listed in order,
that passes through the vertex `v`. -/
def HasCycleOfLengthThrough (layer : BoundedCompositionLayer) (v : Vertex)
    (k : Nat) : Prop :=
  ∃ order : List Vertex, ∃ first last : Vertex,
    order.length = k ∧ order.Nodup ∧ v ∈ order ∧
    (∀ w ∈ order, layer.IsVertex w) ∧
    ListConsecutive layer.Adjacent order ∧
    order.head? = some first ∧ order.getLast? = some last ∧
    layer.Adjacent last first

/-- Every vertex lies on a cycle of every length from three to the number
of vertices. -/
def VertexPancyclic (layer : BoundedCompositionLayer) : Prop :=
  ∀ v : Vertex, layer.IsVertex v → ∀ k : Nat, 3 ≤ k →
    k ≤ layer.vertices.length → layer.HasCycleOfLengthThrough v k

theorem HasCycleOfLengthThrough.hasCycleOfLength
    {layer : BoundedCompositionLayer} {v : Vertex} {k : Nat}
    (hcycle : layer.HasCycleOfLengthThrough v k) : layer.HasCycleOfLength k := by
  rcases hcycle with
    ⟨order, first, last, hlength, hnodup, _, hvertices, hconsecutive,
      hhead, hlast, hclose⟩
  exact ⟨order, first, last, hlength, hnodup, hvertices, hconsecutive,
    hhead, hlast, hclose⟩

/-- Vertex-pancyclicity implies pancyclicity.  When the layer has no vertex
the range of lengths is empty. -/
theorem VertexPancyclic.pancyclic {layer : BoundedCompositionLayer}
    (hvertex : layer.VertexPancyclic) : layer.Pancyclic := by
  intro k hthree hk
  have hne : layer.vertices ≠ [] := by
    intro hempty
    rw [hempty] at hk
    simp at hk
    omega
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  exact (hvertex v hv k hthree hk).hasCycleOfLength

/-! ## Transport along a layer graph isomorphism -/

theorem LayerGraphIso.hasCycleOfLengthThrough
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target) {v : Vertex} {k : Nat}
    (hcycle : source.HasCycleOfLengthThrough v k) :
    target.HasCycleOfLengthThrough (iso.map v) k := by
  rcases hcycle with
    ⟨order, first, last, hlength, hnodup, hmem, hvertices, hconsecutive,
      hhead, hlast, hclose⟩
  refine ⟨order.map iso.map, iso.map first, iso.map last, by simpa using hlength,
    ?_, List.mem_map.mpr ⟨v, hmem, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · apply hnodup.map_on
    intro left hleft right hright hequal
    have := congrArg iso.inv hequal
    simpa [iso.left_inv left (hvertices left hleft),
      iso.left_inv right (hvertices right hright)] using this
  · intro w hw
    rcases List.mem_map.mp hw with ⟨original, horiginal, rfl⟩
    exact iso.map_vertex original (hvertices original horiginal)
  · apply listConsecutive_map_t2
    · intro left right hadjacent
      exact (iso.adjacent_iff left right hadjacent.1 hadjacent.2.1).mpr hadjacent
    · exact hconsecutive
  · simpa using congrArg (Option.map iso.map) hhead
  · simpa using congrArg (Option.map iso.map) hlast
  · exact (iso.adjacent_iff last first hclose.1 hclose.2.1).mpr hclose

theorem LayerGraphIso.vertexPancyclic
    {source target : BoundedCompositionLayer}
    (iso : LayerGraphIso source target)
    (hvertex : source.VertexPancyclic) : target.VertexPancyclic := by
  intro w hw k hthree hk
  have hcycle := iso.hasCycleOfLengthThrough
    (hvertex (iso.inv w) (iso.inv_vertex w hw) k hthree (by
      rw [iso.vertices_length]
      exact hk))
  rwa [iso.right_inv w hw] at hcycle

/-! ## Lifting and splicing with a tracked vertex -/

/-- Cycles of the upper half through `w` lift to cycles of the parent
through the lift of `w`. -/
theorem hasCycleOfLengthThrough_of_upperLayer {layer : BoundedCompositionLayer}
    (c : LayerCut layer) (hcutRank : c.cut < layer.rank) {w : Vertex} {k : Nat}
    (hcycle : c.upperLayer.HasCycleOfLengthThrough w k) :
    layer.HasCycleOfLengthThrough (c.liftUpper w) k := by
  rcases hcycle with
    ⟨order, first, last, hlength, hnodup, hmem, hvertices, hconsecutive,
      hhead, hlast, hclose⟩
  refine ⟨order.map c.liftUpper, c.liftUpper first, c.liftUpper last,
    by simpa using hlength, ?_, List.mem_map.mpr ⟨w, hmem, rfl⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply hnodup.map_on
    intro left hleft right hright hequal
    exact c.liftUpper_injOn left right (hvertices left hleft)
      (hvertices right hright) hequal
  · intro u hu
    rcases List.mem_map.mp hu with ⟨original, horiginal, rfl⟩
    exact (c.onUpperSide_liftUpper original hcutRank
      (hvertices original horiginal)).1
  · exact listConsecutive_map_t2 c.liftUpper
      (fun hadjacent => adjacent_liftUpper c _ _ hcutRank hadjacent)
      hconsecutive
  · simpa using congrArg (Option.map c.liftUpper) hhead
  · simpa using congrArg (Option.map c.liftUpper) hlast
  · exact adjacent_liftUpper c _ _ hcutRank hclose

/-- The splice of `PancyclicSplit`, recording that the cycle passes through
every lifted vertex of the upper half. -/
theorem hasCycleOfLengthThrough_of_splice {layer : BoundedCompositionLayer}
    (c : LayerCut layer) (hcutRank : c.cut < layer.rank)
    (lowerOrder upperOrder : List Vertex) (x y p q w : Vertex)
    (hnodup : lowerOrder.Nodup)
    (hlower : ∀ v ∈ lowerOrder, c.lowerLayer.IsVertex v)
    (hconsecutive : ListConsecutive layer.Adjacent lowerOrder)
    (hhead : lowerOrder.head? = some x)
    (hlast : lowerOrder.getLast? = some y)
    (hupper : c.upperLayer.SpanningPathOrder q p upperOrder)
    (hseam : layer.Adjacent y (c.liftUpper q))
    (hclose : layer.Adjacent (c.liftUpper p) x)
    (hw : c.upperLayer.IsVertex w) :
    layer.HasCycleOfLengthThrough (c.liftUpper w)
      (lowerOrder.length + c.upperLayer.vertices.length) := by
  rcases hupper with
    ⟨_, _, hupperHead, hupperLast, hupperNodup, hupperConsecutive, hupperSpans⟩
  have hupperLength : upperOrder.length = c.upperLayer.vertices.length :=
    ((List.perm_ext_iff_of_nodup hupperNodup
      c.upperLayer.vertices_nodup).2 hupperSpans).length_eq
  have hlowerNe : lowerOrder ≠ [] := by
    intro hequal
    simp [hequal] at hhead
  have hupperMapNe : upperOrder.map c.liftUpper ≠ [] := by
    intro hequal
    simp only [List.map_eq_nil_iff] at hequal
    simp [hequal] at hupperHead
  refine ⟨lowerOrder ++ upperOrder.map c.liftUpper, x, c.liftUpper p,
    by simp [hupperLength], ?_, ?_, ?_, ?_, ?_, ?_, hclose⟩
  · exact c.nodup_append_lift hcutRank lowerOrder upperOrder hnodup hlower
      hupperNodup (fun v hv => (hupperSpans v).1 hv)
  · exact List.mem_append_right _
      (List.mem_map.mpr ⟨w, (hupperSpans w).2 hw, rfl⟩)
  · intro v hv
    rcases List.mem_append.mp hv with hlowerMem | hupperMem
    · exact c.parent_isVertex_of_lowerLayer_isVertex v (hlower v hlowerMem)
    · rcases List.mem_map.mp hupperMem with ⟨upperWord, hupperWord, rfl⟩
      exact (c.onUpperSide_liftUpper upperWord hcutRank
        ((hupperSpans upperWord).1 hupperWord)).1
  · apply listConsecutive_append_t2 hconsecutive
    · exact listConsecutive_map_t2 c.liftUpper
        (fun hadjacent => adjacent_liftUpper c _ _ hcutRank hadjacent)
        hupperConsecutive
    · exact hlast
    · simpa using congrArg (Option.map c.liftUpper) hupperHead
    · exact hseam
  · rw [List.head?_append_of_ne_nil lowerOrder hlowerNe, hhead]
  · rw [List.getLast?_append_of_ne_nil lowerOrder hupperMapNe,
      List.getLast?_map, hupperLast]
    rfl

/-- **The split through a vertex.**  Cut at `x_i = 0 | x_i ≥ 1` and let `v`
lie in the upper half.  If the upper half has cycles of every length through
the translate of `v`, any two distinct words of its bottom row are joined by
a spanning path, and the lower half has paths on every number of vertices,
then the parent has cycles of every length through `v`. -/
theorem cyclesThrough_of_split (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hdimension : 3 ≤ layer.dimension)
    (hrank : 1 ≤ layer.rank) (c : LayerCut layer) (hcut : c.cut = 0)
    (v : Vertex) (hv : layer.IsVertex v)
    (hvi : 1 ≤ layer.coordinate v c.coordinate)
    (hupper : 2 ≤ layer.rank →
      (∀ k : Nat, 3 ≤ k → k ≤ c.upperLayer.vertices.length →
        c.upperLayer.HasCycleOfLengthThrough (c.translateUpper v) k) ∧
      ∀ p q : Vertex, c.upperLayer.IsVertex p → c.upperLayer.IsVertex q →
        p ≠ q → layer.coordinate p c.coordinate = 0 →
        layer.coordinate q c.coordinate = 0 →
        c.upperLayer.HasSpanningPath q p)
    (hlower : c.lowerLayer.HasAllPathLengths) :
    ∀ k : Nat, 3 ≤ k → k ≤ layer.vertices.length →
      layer.HasCycleOfLengthThrough v k := by
  intro k hkThree hkLength
  have hcutRank : c.cut < layer.rank := by omega
  have hcount := c.vertices_length_eq_add hcutRank
  have hi := c.coordinate_lt_dimension
  have hcapacity : 0 < layer.capacity c.coordinate := by
    have := c.cut_lt_capacity
    omega
  have hvUpper : c.upperLayer.IsVertex (c.translateUpper v) :=
    c.upperLayer_isVertex_translateUpper v ⟨hv, by omega⟩
  have hvLift : c.liftUpper (c.translateUpper v) = v :=
    c.liftUpper_translateUpper v (layer.isVertex_length v hv) (by omega)
  have hlowerFacts : ∀ u, c.lowerLayer.IsVertex u →
      layer.IsVertex u ∧ layer.coordinate u c.coordinate = 0 := by
    intro u hu
    have hside := (c.lowerLayer_isVertex_iff u).mp hu
    exact ⟨hside.1, by have := hside.2; omega⟩
  have hupperFacts : ∀ p, layer.IsVertex p →
      layer.coordinate p c.coordinate = 1 →
      c.upperLayer.IsVertex (c.translateUpper p) ∧
      c.liftUpper (c.translateUpper p) = p ∧
      layer.coordinate (c.translateUpper p) c.coordinate = 0 := by
    intro p hp hpi
    refine ⟨c.upperLayer_isVertex_translateUpper p ⟨hp, by omega⟩,
      c.liftUpper_translateUpper p (layer.isVertex_length p hp) (by omega), ?_⟩
    rw [c.translateUpper_coordinate_self p (layer.isVertex_length p hp)]
    omega
  by_cases htwo : 2 ≤ layer.rank
  · obtain ⟨hcycles, hpath⟩ := hupper htwo
    by_cases hsmall : k ≤ c.upperLayer.vertices.length
    · have hlifted := hasCycleOfLengthThrough_of_upperLayer c hcutRank
        (hcycles k hkThree hsmall)
      rwa [hvLift] at hlifted
    · have key : ∀ (lowerOrder : List Vertex) (x y p q : Vertex),
          lowerOrder.Nodup →
          (∀ u ∈ lowerOrder, c.lowerLayer.IsVertex u) →
          ListConsecutive layer.Adjacent lowerOrder →
          lowerOrder.head? = some x → lowerOrder.getLast? = some y →
          layer.Adjacent x p → layer.Adjacent y q →
          layer.coordinate p c.coordinate = 1 →
          layer.coordinate q c.coordinate = 1 → p ≠ q →
          layer.HasCycleOfLengthThrough v
            (lowerOrder.length + c.upperLayer.vertices.length) := by
        intro lowerOrder x y p q hnodup hvertices hconsecutive hhead hlast
          hxp hyq hpi hqi hpq
        obtain ⟨hpUpper, hpLift, hpZero⟩ := hupperFacts p hxp.2.1 hpi
        obtain ⟨hqUpper, hqLift, hqZero⟩ := hupperFacts q hyq.2.1 hqi
        obtain ⟨upperOrder, hupperOrder⟩ :=
          hpath (c.translateUpper p) (c.translateUpper q) hpUpper hqUpper
            (by
              intro hequal
              apply hpq
              rw [← hpLift, ← hqLift, hequal])
            hpZero hqZero
        have hcycle := hasCycleOfLengthThrough_of_splice c hcutRank lowerOrder
          upperOrder x y (c.translateUpper p) (c.translateUpper q)
          (c.translateUpper v) hnodup hvertices
          hconsecutive hhead hlast hupperOrder
          (by rw [hqLift]; exact hyq)
          (by rw [hpLift]; exact adjacent_symm_t2 hxp) hvUpper
        rwa [hvLift] at hcycle
      obtain ⟨lowerOrder, hlength, hnodup, hvertices, hconsecutive⟩ :=
        hlower (k - c.upperLayer.vertices.length) (by omega) (by omega)
      have hparentConsecutive : ListConsecutive layer.Adjacent lowerOrder :=
        listConsecutive_imp_t2 (fun hadjacent =>
          parent_adjacent_of_lowerLayer_adjacent c hadjacent) hconsecutive
      have hk : k = lowerOrder.length + c.upperLayer.vertices.length := by
        omega
      rw [hk]
      match lowerOrder, hnodup, hvertices, hparentConsecutive with
      | [], _, _, _ => simp at hlength; omega
      | [x], _, hvertices, _ =>
          obtain ⟨hx, hxi⟩ := hlowerFacts x (hvertices x (by simp))
          obtain ⟨z, p, q, hz, hzi, hzp, hzq, hpi, hqi, hpq⟩ :=
            exists_two_upper_neighbors layer hpositive hdimension htwo
              c.coordinate hi x hx hxi
          exact key [z] z z p q (by simp)
            (by
              intro u hu
              rw [List.mem_singleton] at hu
              rw [hu]
              exact c.lowerLayer_isVertex_of_onLowerSide z ⟨hz, by omega⟩)
            (by simp [ListConsecutive]) rfl rfl hzp hzq hpi hqi hpq
      | x :: second :: rest, hnodup, hvertices, hparentConsecutive =>
          have hne : (second :: rest) ≠ [] := by simp
          have hlastMem : (second :: rest).getLast hne ∈ second :: rest :=
            List.getLast_mem hne
          have hxy : x ≠ (second :: rest).getLast hne := by
            intro hequal
            exact (List.nodup_cons.mp hnodup).1 (hequal ▸ hlastMem)
          obtain ⟨hx, hxi⟩ := hlowerFacts x (hvertices x (by simp))
          obtain ⟨hy, hyi⟩ := hlowerFacts _
            (hvertices _ (List.mem_cons_of_mem x hlastMem))
          obtain ⟨p, q, hxp, hyq, hpi, hqi, hpq⟩ :=
            exists_distinct_upper_neighbors layer htwo c.coordinate hi
              hcapacity x _ hx hy hxi hyi hxy
          exact key (x :: second :: rest) x _ p q hnodup hvertices
            hparentConsecutive rfl
            (by rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne])
            hxp hyq hpi hqi hpq
  · have hrankOne : layer.rank = 1 := by omega
    have hupperRank : c.upperLayer.rank = 0 := by
      change layer.rank - c.cut - 1 = 0
      omega
    have hsingleton : c.upperLayer.IsSingleton := by
      by_contra hnot
      have hproper :=
        properRank_of_not_isSingleton_of_isVertex c.upperLayer _ hvUpper hnot
      have := hproper.1
      omega
    have hupperOne : c.upperLayer.vertices.length = 1 := by
      obtain ⟨unique, hunique⟩ := hsingleton
      rw [hunique]
      rfl
    obtain ⟨lowerOrder, hlength, hnodup, hvertices, hconsecutive⟩ :=
      hlower (k - 1) (by omega) (by omega)
    have hparentConsecutive : ListConsecutive layer.Adjacent lowerOrder :=
      listConsecutive_imp_t2 (fun hadjacent =>
        parent_adjacent_of_lowerLayer_adjacent c hadjacent) hconsecutive
    match lowerOrder, hnodup, hvertices, hparentConsecutive with
    | [], _, _, _ => simp at hlength; omega
    | [x], _, _, _ => simp at hlength; omega
    | x :: second :: rest, hnodup, hvertices, hparentConsecutive =>
        have hne : (second :: rest) ≠ [] := by simp
        have hlastMem : (second :: rest).getLast hne ∈ second :: rest :=
          List.getLast_mem hne
        obtain ⟨hx, hxi⟩ := hlowerFacts x (hvertices x (by simp))
        obtain ⟨hy, hyi⟩ := hlowerFacts _
          (hvertices _ (List.mem_cons_of_mem x hlastMem))
        obtain ⟨p, hxp, hpi⟩ := exists_upper_neighbor layer c.coordinate hi
          hcapacity hrank x hx hxi
        obtain ⟨q, hyq, hqi⟩ := exists_upper_neighbor layer c.coordinate hi
          hcapacity hrank _ hy hyi
        obtain ⟨hpUpper, hpLift, _⟩ := hupperFacts p hxp.2.1 hpi
        obtain ⟨hqUpper, hqLift, _⟩ := hupperFacts q hyq.2.1 hqi
        have hequal := eq_of_isSingleton_of_isVertex c.upperLayer
          (c.translateUpper q) (c.translateUpper p) hsingleton hqUpper hpUpper
        have hcycle := hasCycleOfLengthThrough_of_splice c hcutRank
          (x :: second :: rest) [c.translateUpper q] x _
          (c.translateUpper p) (c.translateUpper q) (c.translateUpper v)
          hnodup hvertices hparentConsecutive rfl
          (by rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne])
          (spanningPathOrder_of_singleton c.upperLayer _ _ hqUpper hpUpper
            hsingleton hequal)
          (by rw [hqLift]; exact hyq)
          (by rw [hpLift]; exact adjacent_symm_t2 hxp) hvUpper
        have hk : k = (x :: second :: rest).length +
            c.upperLayer.vertices.length := by
          omega
        rw [hk, ← hvLift]
        exact hcycle

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
