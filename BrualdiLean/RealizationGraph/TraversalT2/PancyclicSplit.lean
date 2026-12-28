/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PancyclicDefs
import BrualdiLean.RealizationGraph.TraversalT2.LayerMoves

/-! # Pancyclicity: the split at an empty bin

Cut a layer at bin `i` into `L = {x_i = 0}` and `H = {x_i ≥ 1}`.  Cycles of
`H` lift to the parent, and a path of `L` on `ℓ` vertices is closed through a
spanning path of `H` to a cycle of length `|H| + ℓ`.  The only facts about
words used are that a unit can be moved between two bins, and that the two
ends of a path of `L` have distinct neighbours in the bottom row of `H`.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

/-! ## The two halves of a cut inside the parent -/

namespace LayerCut

open BoundedCompositionLayer

theorem liftUpper_injOn {layer : BoundedCompositionLayer} (c : LayerCut layer)
    (first second : Vertex)
    (hfirst : c.upperLayer.IsVertex first)
    (hsecond : c.upperLayer.IsVertex second)
    (hequal : c.liftUpper first = c.liftUpper second) : first = second := by
  have hfirstLength : first.length = layer.dimension := by
    rw [c.upperLayer.isVertex_length first hfirst, c.upperLayer_dimension]
  have hsecondLength : second.length = layer.dimension := by
    rw [c.upperLayer.isVertex_length second hsecond, c.upperLayer_dimension]
  calc
    first = c.translateUpper (c.liftUpper first) :=
      (c.translateUpper_liftUpper first hfirstLength).symm
    _ = c.translateUpper (c.liftUpper second) := by rw [hequal]
    _ = second := c.translateUpper_liftUpper second hsecondLength

/-- A duplicate-free list in the lower half followed by the lift of a
duplicate-free list in the upper half is duplicate-free. -/
theorem nodup_append_lift {layer : BoundedCompositionLayer} (c : LayerCut layer)
    (hcutRank : c.cut < layer.rank) (lowerOrder upperOrder : List Vertex)
    (hlowerNodup : lowerOrder.Nodup)
    (hlower : ∀ v ∈ lowerOrder, c.lowerLayer.IsVertex v)
    (hupperNodup : upperOrder.Nodup)
    (hupper : ∀ v ∈ upperOrder, c.upperLayer.IsVertex v) :
    (lowerOrder ++ upperOrder.map c.liftUpper).Nodup := by
  apply hlowerNodup.append
  · apply hupperNodup.map_on
    intro first hfirst second hsecond hequal
    exact c.liftUpper_injOn first second (hupper first hfirst)
      (hupper second hsecond) hequal
  · rw [List.disjoint_left]
    intro word hlowerMem hupperMem
    rcases List.mem_map.mp hupperMem with ⟨upperWord, hupperWord, rfl⟩
    have hlowerSide := (c.lowerLayer_isVertex_iff (c.liftUpper upperWord)).mp
      (hlower _ hlowerMem)
    have hupperSide := c.onUpperSide_liftUpper upperWord hcutRank
      (hupper upperWord hupperWord)
    exact (Nat.not_lt_of_ge hlowerSide.2) hupperSide.2

/-- The parent's vertices are those of the lower half together with the
lifts of those of the upper half. -/
theorem vertices_length_eq_add {layer : BoundedCompositionLayer}
    (c : LayerCut layer) (hcutRank : c.cut < layer.rank) :
    layer.vertices.length =
      c.lowerLayer.vertices.length + c.upperLayer.vertices.length := by
  have hnodup := c.nodup_append_lift hcutRank c.lowerLayer.vertices
    c.upperLayer.vertices c.lowerLayer.vertices_nodup (fun _ h => h)
    c.upperLayer.vertices_nodup (fun _ h => h)
  have hperm : layer.vertices.Perm
      (c.lowerLayer.vertices ++ c.upperLayer.vertices.map c.liftUpper) := by
    apply (List.perm_ext_iff_of_nodup layer.vertices_nodup hnodup).2
    intro vertex
    constructor
    · intro hvertex
      by_cases hlowerSide : layer.coordinate vertex c.coordinate ≤ c.cut
      · exact List.mem_append_left _
          (c.lowerLayer_isVertex_of_onLowerSide vertex ⟨hvertex, hlowerSide⟩)
      · apply List.mem_append_right
        have hupperSide : c.cut < layer.coordinate vertex c.coordinate := by
          omega
        exact List.mem_map.mpr ⟨c.translateUpper vertex,
          c.upperLayer_isVertex_translateUpper vertex ⟨hvertex, hupperSide⟩,
          c.liftUpper_translateUpper vertex
            (layer.isVertex_length vertex hvertex) hupperSide⟩
    · intro hvertex
      rcases List.mem_append.mp hvertex with hlowerMem | hupperMem
      · exact c.parent_isVertex_of_lowerLayer_isVertex vertex hlowerMem
      · rcases List.mem_map.mp hupperMem with ⟨upperWord, hupperWord, rfl⟩
        exact (c.onUpperSide_liftUpper upperWord hcutRank hupperWord).1
  rw [hperm.length_eq]
  simp

/-- Cycles of the upper half lift to the parent. -/
theorem hasCycleOfLength_of_upperLayer {layer : BoundedCompositionLayer}
    (c : LayerCut layer) (hcutRank : c.cut < layer.rank) {k : Nat}
    (hcycle : c.upperLayer.HasCycleOfLength k) : layer.HasCycleOfLength k := by
  rcases hcycle with
    ⟨order, first, last, hlength, hnodup, hvertices, hconsecutive,
      hhead, hlast, hclose⟩
  refine ⟨order.map c.liftUpper, c.liftUpper first, c.liftUpper last,
    by simpa using hlength, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hnodup.map_on
    intro left hleft right hright hequal
    exact c.liftUpper_injOn left right (hvertices left hleft)
      (hvertices right hright) hequal
  · intro v hv
    rcases List.mem_map.mp hv with ⟨original, horiginal, rfl⟩
    exact (c.onUpperSide_liftUpper original hcutRank
      (hvertices original horiginal)).1
  · exact listConsecutive_map_t2 c.liftUpper
      (fun hadjacent => adjacent_liftUpper c _ _ hcutRank hadjacent)
      hconsecutive
  · simpa using congrArg (Option.map c.liftUpper) hhead
  · simpa using congrArg (Option.map c.liftUpper) hlast
  · exact adjacent_liftUpper c _ _ hcutRank hclose

end LayerCut

namespace BoundedCompositionLayer

/-! ## The splice -/

/-- A path of the lower half, closed through a spanning path of the upper
half, is a cycle of the parent. -/
theorem hasCycleOfLength_of_splice {layer : BoundedCompositionLayer}
    (c : LayerCut layer) (hcutRank : c.cut < layer.rank)
    (lowerOrder upperOrder : List Vertex) (x y p q : Vertex)
    (hnodup : lowerOrder.Nodup)
    (hlower : ∀ v ∈ lowerOrder, c.lowerLayer.IsVertex v)
    (hconsecutive : ListConsecutive layer.Adjacent lowerOrder)
    (hhead : lowerOrder.head? = some x)
    (hlast : lowerOrder.getLast? = some y)
    (hupper : c.upperLayer.SpanningPathOrder q p upperOrder)
    (hseam : layer.Adjacent y (c.liftUpper q))
    (hclose : layer.Adjacent (c.liftUpper p) x) :
    layer.HasCycleOfLength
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
    by simp [hupperLength], ?_, ?_, ?_, ?_, ?_, hclose⟩
  · exact c.nodup_append_lift hcutRank lowerOrder upperOrder hnodup hlower
      hupperNodup (fun v hv => (hupperSpans v).1 hv)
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

/-- **The split.**  Cut at `x_i = 0 | x_i ≥ 1`.  If the upper half is
pancyclic and any two distinct words of its bottom row `x_i = 0` are joined
by a spanning path, and the lower half has paths on every number of
vertices, then the parent is pancyclic.  At rank one the upper half is a
single word and only the lower paths are used. -/
theorem pancyclic_of_split (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hdimension : 3 ≤ layer.dimension)
    (hrank : 1 ≤ layer.rank) (c : LayerCut layer) (hcut : c.cut = 0)
    (hupper : 2 ≤ layer.rank →
      c.upperLayer.Pancyclic ∧
      ∀ p q : Vertex, c.upperLayer.IsVertex p → c.upperLayer.IsVertex q →
        p ≠ q → layer.coordinate p c.coordinate = 0 →
        layer.coordinate q c.coordinate = 0 →
        c.upperLayer.HasSpanningPath q p)
    (hlower : c.lowerLayer.HasAllPathLengths) :
    layer.Pancyclic := by
  intro k hkThree hkLength
  have hcutRank : c.cut < layer.rank := by omega
  have hcount := c.vertices_length_eq_add hcutRank
  have hi := c.coordinate_lt_dimension
  have hcapacity : 0 < layer.capacity c.coordinate := by
    have := c.cut_lt_capacity
    omega
  have hlowerFacts : ∀ v, c.lowerLayer.IsVertex v →
      layer.IsVertex v ∧ layer.coordinate v c.coordinate = 0 := by
    intro v hv
    have hside := (c.lowerLayer_isVertex_iff v).mp hv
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
  · obtain ⟨hpancyclic, hpath⟩ := hupper htwo
    by_cases hsmall : k ≤ c.upperLayer.vertices.length
    · exact c.hasCycleOfLength_of_upperLayer hcutRank
        (hpancyclic k hkThree hsmall)
    · have key : ∀ (lowerOrder : List Vertex) (x y p q : Vertex),
          lowerOrder.Nodup →
          (∀ v ∈ lowerOrder, c.lowerLayer.IsVertex v) →
          ListConsecutive layer.Adjacent lowerOrder →
          lowerOrder.head? = some x → lowerOrder.getLast? = some y →
          layer.Adjacent x p → layer.Adjacent y q →
          layer.coordinate p c.coordinate = 1 →
          layer.coordinate q c.coordinate = 1 → p ≠ q →
          layer.HasCycleOfLength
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
        exact hasCycleOfLength_of_splice c hcutRank lowerOrder upperOrder
          x y (c.translateUpper p) (c.translateUpper q) hnodup hvertices
          hconsecutive hhead hlast hupperOrder
          (by rw [hqLift]; exact hyq)
          (by rw [hpLift]; exact adjacent_symm_t2 hxp)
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
              intro v hv
              rw [List.mem_singleton] at hv
              rw [hv]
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
    have hsingletonOf : ∀ w, c.upperLayer.IsVertex w →
        c.upperLayer.IsSingleton := by
      intro w hw
      by_contra hnot
      have hproper :=
        properRank_of_not_isSingleton_of_isVertex c.upperLayer w hw hnot
      have := hproper.1
      omega
    have hupperLength : c.upperLayer.vertices.length ≤ 1 := by
      cases hlist : c.upperLayer.vertices with
      | nil => simp
      | cons w tail =>
          obtain ⟨unique, hunique⟩ := hsingletonOf w (by
            change w ∈ c.upperLayer.vertices
            rw [hlist]
            simp)
          rw [← hlist, hunique]
          simp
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
        have hsingleton := hsingletonOf _ hpUpper
        have hequal := eq_of_isSingleton_of_isVertex c.upperLayer
          (c.translateUpper q) (c.translateUpper p) hsingleton hqUpper hpUpper
        have hupperOne : c.upperLayer.vertices.length = 1 := by
          obtain ⟨unique, hunique⟩ := hsingleton
          rw [hunique]
          rfl
        have hcycle := hasCycleOfLength_of_splice c hcutRank
          (x :: second :: rest) [c.translateUpper q] x _
          (c.translateUpper p) (c.translateUpper q) hnodup hvertices
          hparentConsecutive rfl
          (by rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne])
          (spanningPathOrder_of_singleton c.upperLayer _ _ hqUpper hpUpper
            hsingleton hequal)
          (by rw [hqLift]; exact hyq)
          (by rw [hpLift]; exact adjacent_symm_t2 hxp)
        have hk : k = (x :: second :: rest).length +
            c.upperLayer.vertices.length := by
          omega
        rw [hk]
        exact hcycle

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
