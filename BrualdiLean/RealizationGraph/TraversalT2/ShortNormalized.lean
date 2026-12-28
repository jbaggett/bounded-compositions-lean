/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.ShortRows

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

/-- The normalized four-bin layer. -/
def shortLayer (a b s : Nat) : BoundedCompositionLayer := ⟨[1, 1, a, b], s⟩

theorem shortLayer_vertex (a b s i j y z : Nat) :
    (shortLayer a b s).IsVertex [i, j, y, z] ↔
      i ≤ 1 ∧ j ≤ 1 ∧ y ≤ a ∧ z ≤ b ∧ i + j + y + z = s := by
  rw [isVertex_iff_forall₂]
  simp [shortLayer, List.forall₂_cons, Nat.add_assoc]
  tauto

/-- A row with the first two coordinates fixed. -/
def shortWord (s i j y : Nat) : Vertex := [i, j, y, s - i - j - y]

theorem shortWord_injective (s i j : Nat) : Function.Injective (shortWord s i j) := by
  intro y z h
  exact (by simpa [shortWord] using h : y = z ∧
    s - i - j - y = s - i - j - z).1

theorem shortWord_vertex (a b s i j y : Nat) (hi : i ≤ 1) (hj : j ≤ 1)
    (hs : i + j ≤ s) (hlo : s - i - j - b ≤ y) (hhi : y ≤ min a (s - i - j)) :
    (shortLayer a b s).IsVertex (shortWord s i j y) := by
  rw [shortWord, shortLayer_vertex]
  omega

theorem shortWord_step (a b s i j y : Nat)
    (h1 : (shortLayer a b s).IsVertex (shortWord s i j y))
    (h2 : (shortLayer a b s).IsVertex (shortWord s i j (y + 1))) :
    (shortLayer a b s).Adjacent (shortWord s i j y) (shortWord s i j (y + 1)) := by
  refine ⟨h1, h2, Or.inl ?_⟩
  rw [shortWord, shortLayer_vertex] at h2
  apply (unitTransfer_iff_fin _ (show (shortLayer a b s).dimension = 4 from rfl) _ _).mpr
  refine ⟨2, 3, by decide, ?_, ?_, ?_⟩
  · simp [shortWord, coordinate]
  · simp [shortWord, coordinate]
    omega
  · intro k
    fin_cases k <;> simp [shortWord, coordinate]

theorem shortWord_join (a b s i y z : Nat)
    (h0 : (shortLayer a b s).IsVertex (shortWord s i 0 y))
    (h1 : (shortLayer a b s).IsVertex (shortWord s i 1 z))
    (hyz : y = z ∨ y = z + 1) :
    (shortLayer a b s).Adjacent (shortWord s i 0 y) (shortWord s i 1 z) := by
  refine ⟨h0, h1, Or.inl ?_⟩
  rw [shortWord, shortLayer_vertex] at h0 h1
  apply (unitTransfer_iff_fin _ (show (shortLayer a b s).dimension = 4 from rfl) _ _).mpr
  rcases hyz with rfl | rfl
  · refine ⟨1, 3, by decide, ?_, ?_, ?_⟩
    · simp [shortWord, coordinate]
    · simp [shortWord, coordinate]; omega
    · intro k; fin_cases k <;> simp [shortWord, coordinate]
  · refine ⟨1, 2, by decide, ?_, ?_, ?_⟩
    · simp [shortWord, coordinate]
    · simp [shortWord, coordinate]
    · intro k; fin_cases k <;> simp [shortWord, coordinate] <;> omega

theorem shortWord_rung (a b s y : Nat)
    (h0 : (shortLayer a b s).IsVertex (shortWord s 1 0 y))
    (h1 : (shortLayer a b s).IsVertex (shortWord s 0 1 y)) :
    (shortLayer a b s).Adjacent (shortWord s 1 0 y) (shortWord s 0 1 y) := by
  refine ⟨h0, h1, Or.inl ?_⟩
  apply (unitTransfer_iff_fin _ (show (shortLayer a b s).dimension = 4 from rfl) _ _).mpr
  refine ⟨1, 0, by decide, ?_, ?_, ?_⟩
  · simp [shortWord, coordinate]
  · simp [shortWord, coordinate]
  · intro k; fin_cases k <;> simp [shortWord, coordinate]

/-- The unbounded middle-rank case of the four-row construction. -/
theorem short_unit_pair_middle (a b s y : Nat) (ha : 0 < a) (hb : 0 < b)
    (hs : 2 ≤ s) (hsab : s ≤ a + b)
    (hyL : s - 1 - b ≤ y) (hyU : y ≤ min a (s - 1)) :
    (shortLayer a b s).HasSpanningPath (shortWord s 1 0 y) (shortWord s 0 1 y) := by
  let L := s - 1 - b
  let U := min a (s - 1)
  let A := s - 2 - b
  let B := min a (s - 2)
  let C := s - b
  let D := min a s
  have hLU : L < U := by dsimp [L, U]; omega
  have hAB : A ≤ B := by dsimp [A, B]; omega
  have hCD : C ≤ D := by dsimp [C, D]; omega
  have vm : ∀ i, L ≤ i → i ≤ U →
      (shortLayer a b s).IsVertex (shortWord s 1 0 i) := by
    intro i hi hi'
    apply shortWord_vertex <;> omega
  have vn : ∀ i, L ≤ i → i ≤ U →
      (shortLayer a b s).IsVertex (shortWord s 0 1 i) := by
    intro i hi hi'
    apply shortWord_vertex <;> omega
  have vo : ∀ i, A ≤ i → i ≤ B →
      (shortLayer a b s).IsVertex (shortWord s 1 1 i) := by
    intro i hi hi'
    apply shortWord_vertex <;> dsimp [A, B] at * <;> omega
  have vp : ∀ i, C ≤ i → i ≤ D →
      (shortLayer a b s).IsVertex (shortWord s 0 0 i) := by
    intro i hi hi'
    apply shortWord_vertex <;> dsimp [C, D] at * <;> omega
  have symm : Symmetric (shortLayer a b s).Adjacent := fun _ _ => adjacent_symm_t2
  obtain ⟨p, hp, hpmem⟩ := short_two_rows symm (shortWord s 1 0) (shortWord s 1 1)
    L U A B y hLU hAB hyL hyU
    (shortWord_injective s 1 0) (shortWord_injective s 1 1)
    (by intro i j; simp [shortWord])
    (fun i hi hi' => shortWord_step a b s 1 0 i (vm i hi (by omega))
      (vm (i + 1) (by omega) (by omega)))
    (fun i hi hi' => shortWord_step a b s 1 1 i (vo i hi (by omega))
      (vo (i + 1) (by omega) (by omega)))
    (shortWord_join a b s 1 L A (vm L le_rfl (by omega)) (vo A le_rfl hAB)
      (by dsimp [L, A]; omega))
    (shortWord_join a b s 1 U B (vm U (by omega) le_rfl) (vo B hAB le_rfl)
      (by dsimp [U, B]; omega))
  obtain ⟨q, hq, hqmem⟩ := short_two_rows symm (shortWord s 0 1) (shortWord s 0 0)
    L U C D y hLU hCD hyL hyU
    (shortWord_injective s 0 1) (shortWord_injective s 0 0)
    (by intro i j; simp [shortWord])
    (fun i hi hi' => shortWord_step a b s 0 1 i (vn i hi (by omega))
      (vn (i + 1) (by omega) (by omega)))
    (fun i hi hi' => shortWord_step a b s 0 0 i (vp i hi (by omega))
      (vp (i + 1) (by omega) (by omega)))
    (symm (shortWord_join a b s 0 C L (vp C le_rfl hCD) (vn L le_rfl (by omega))
      (by dsimp [C, L]; omega)))
    (symm (shortWord_join a b s 0 D U (vp D hCD le_rfl) (vn U (by omega) le_rfl)
      (by dsimp [D, U]; omega)))
  let z := if L < y then y - 1 else y + 1
  have hzL : L ≤ z := by dsimp [z]; split <;> omega
  have hzU : z ≤ U := by dsimp [z]; split <;> omega
  have hdis : List.Disjoint p q.reverse := by
    intro x hx hx'
    rcases (hpmem x).mp hx with ⟨i, _, _, rfl⟩ | ⟨i, _, _, rfl⟩ <;>
      rcases (hqmem _).mp (List.mem_reverse.mp hx') with ⟨j, _, _, he⟩ | ⟨j, _, _, he⟩ <;>
      simp [shortWord] at he
  have hpath := hp.append (hq.reverse symm) hdis
    (shortWord_rung a b s z (vm z hzL hzU) (vn z hzL hzU))
  refine ⟨p ++ q.reverse, vm y hyL hyU, vn y hyL hyU,
    hpath.1, hpath.2.1, hpath.2.2.1,
    (listConsecutive_iff_isChain_t2 _ _).mpr hpath.2.2.2, ?_⟩
  intro x
  change x ∈ p ++ q.reverse ↔ (shortLayer a b s).IsVertex x
  rw [List.mem_append, List.mem_reverse, hpmem, hqmem]
  constructor
  · rintro ((⟨i, hi, hi', rfl⟩ | ⟨i, hi, hi', rfl⟩) |
      (⟨i, hi, hi', rfl⟩ | ⟨i, hi, hi', rfl⟩))
    · exact vm i hi hi'
    · exact vo i hi hi'
    · exact vn i hi hi'
    · exact vp i hi hi'
  · intro hx
    obtain ⟨i, j, k, l, rfl⟩ := List.length_eq_four.mp
      ((isVertex_length _ _ hx).trans (show (shortLayer a b s).dimension = 4 from rfl))
    rw [shortLayer_vertex] at hx
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · right; right; refine ⟨k, ?_, ?_, ?_⟩
      · dsimp [C]; omega
      · dsimp [D]; omega
      · simp [shortWord]; omega
    · right; left; refine ⟨k, ?_, ?_, ?_⟩
      · dsimp [L]; omega
      · dsimp [U]; omega
      · simp [shortWord]; omega
    · left; left; refine ⟨k, ?_, ?_, ?_⟩
      · dsimp [L]; omega
      · dsimp [U]; omega
      · simp [shortWord]; omega
    · left; right; refine ⟨k, ?_, ?_, ?_⟩
      · dsimp [A]; omega
      · dsimp [B]; omega
      · simp [shortWord]; omega

theorem short_adjacent_four (a b s : Nat) (v w : Vertex)
    (hv : (shortLayer a b s).IsVertex v) (hw : (shortLayer a b s).IsVertex w)
    (i j : Fin 4) (hij : i ≠ j)
    (hi : w.getD i 0 = v.getD i 0 + 1) (hj : v.getD j 0 = w.getD j 0 + 1)
    (he : ∀ k : Fin 4, k = i ∨ k = j ∨ v.getD k 0 = w.getD k 0) :
    (shortLayer a b s).Adjacent v w := by
  exact ⟨hv, hw, Or.inl ((unitTransfer_iff_fin _ rfl _ _).mpr ⟨i, j, hij, hi, hj, he⟩)⟩

theorem short_unit_pair_bottom (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (shortLayer a b 1).HasSpanningPath [1, 0, 0, 0] [0, 1, 0, 0] := by
  have v1 : (shortLayer a b 1).IsVertex [1, 0, 0, 0] := by rw [shortLayer_vertex]; omega
  have v2 : (shortLayer a b 1).IsVertex [0, 0, 1, 0] := by rw [shortLayer_vertex]; omega
  have v3 : (shortLayer a b 1).IsVertex [0, 0, 0, 1] := by rw [shortLayer_vertex]; omega
  have v4 : (shortLayer a b 1).IsVertex [0, 1, 0, 0] := by rw [shortLayer_vertex]; omega
  refine ⟨[[1,0,0,0], [0,0,1,0], [0,0,0,1], [0,1,0,0]], v1, v4,
    rfl, rfl, by decide, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, trivial⟩
    · exact short_adjacent_four a b 1 _ _ v1 v2 2 0 (by decide) rfl rfl (by decide)
    · exact short_adjacent_four a b 1 _ _ v2 v3 3 2 (by decide) rfl rfl (by decide)
    · exact short_adjacent_four a b 1 _ _ v3 v4 1 3 (by decide) rfl rfl (by decide)
  · intro x
    change x ∈ _ ↔ (shortLayer a b 1).IsVertex x
    constructor
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl) <;> assumption
    · intro hx
      obtain ⟨i, j, k, l, rfl⟩ := List.length_eq_four.mp
        ((isVertex_length _ _ hx).trans (show (shortLayer a b 1).dimension = 4 from rfl))
      rw [shortLayer_vertex] at hx
      simp only [List.mem_cons, List.mem_singleton, List.cons.injEq, and_true]
      omega

theorem short_unit_pair_top (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    (shortLayer a b (a + b + 1)).HasSpanningPath [1, 0, a, b] [0, 1, a, b] := by
  have v1 : (shortLayer a b (a + b + 1)).IsVertex [1, 0, a, b] := by
    rw [shortLayer_vertex]; omega
  have v2 : (shortLayer a b (a + b + 1)).IsVertex [1, 1, a - 1, b] := by
    rw [shortLayer_vertex]; omega
  have v3 : (shortLayer a b (a + b + 1)).IsVertex [1, 1, a, b - 1] := by
    rw [shortLayer_vertex]; omega
  have v4 : (shortLayer a b (a + b + 1)).IsVertex [0, 1, a, b] := by
    rw [shortLayer_vertex]; omega
  refine ⟨[[1,0,a,b], [1,1,a-1,b], [1,1,a,b-1], [0,1,a,b]], v1, v4,
    rfl, rfl, ?_, ?_, ?_⟩
  · simp [List.nodup_cons, List.mem_cons, List.mem_singleton]; omega
  · refine ⟨?_, ?_, ?_, trivial⟩
    · exact short_adjacent_four a b _ _ _ v1 v2 1 2 (by decide) rfl
        (by simp; omega) (by intro k; fin_cases k <;> simp)
    · exact short_adjacent_four a b _ _ _ v2 v3 2 3 (by decide)
        (by simp; omega) (by simp; omega) (by intro k; fin_cases k <;> simp)
    · exact short_adjacent_four a b _ _ _ v3 v4 3 0 (by decide)
        (by simp; omega) rfl (by intro k; fin_cases k <;> simp)
  · intro x
    change x ∈ _ ↔ (shortLayer a b (a + b + 1)).IsVertex x
    constructor
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl) <;> assumption
    · intro hx
      obtain ⟨i, j, k, l, rfl⟩ := List.length_eq_four.mp
        ((isVertex_length _ _ hx).trans
          (show (shortLayer a b (a + b + 1)).dimension = 4 from rfl))
      rw [shortLayer_vertex] at hx
      simp only [List.mem_cons, List.mem_singleton, List.cons.injEq, and_true]
      omega

/-- The normalized unit-transfer pair, with no bound on the other capacities. -/
theorem short_unit_pair (a b s y z : Nat) (ha : 0 < a) (hb : 0 < b)
    (hv : (shortLayer a b s).IsVertex [1, 0, y, z]) :
    (shortLayer a b s).HasSpanningPath [1, 0, y, z] [0, 1, y, z] := by
  rw [shortLayer_vertex] at hv
  by_cases hs : s = 1
  · have hy : y = 0 := by omega
    have hz : z = 0 := by omega
    simpa [hs, hy, hz] using short_unit_pair_bottom a b ha hb
  by_cases ht : s = a + b + 1
  · have hy : y = a := by omega
    have hz : z = b := by omega
    simpa [ht, hy, hz] using short_unit_pair_top a b ha hb
  have hp := short_unit_pair_middle a b s y ha hb (by omega) (by omega)
    (by omega) (by omega)
  have hz : s - 1 - y = z := by omega
  simpa [shortWord, hz] using hp

theorem short_octahedron_pair_one :
    (shortLayer 1 1 2).HasSpanningPath [1, 0, 1, 0] [0, 1, 0, 1] := by
  refine ⟨[[1,0,1,0], [1,1,0,0], [1,0,0,1], [0,0,1,1], [0,1,1,0], [0,1,0,1]],
    by unfold IsVertex; decide, by unfold IsVertex; decide, rfl, rfl, by decide,
    by simp only [ListConsecutive, Adjacent, IsVertex, UnitTransfer]; decide, ?_⟩
  intro v
  change v ∈ _ ↔ v ∈ [[0,0,1,1], [0,1,0,1], [0,1,1,0],
    [1,0,0,1], [1,0,1,0], [1,1,0,0]]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem short_octahedron_pair_two :
    (shortLayer 1 1 2).HasSpanningPath [1, 0, 0, 1] [0, 1, 1, 0] := by
  refine ⟨[[1,0,0,1], [1,1,0,0], [1,0,1,0], [0,0,1,1], [0,1,0,1], [0,1,1,0]],
    by unfold IsVertex; decide, by unfold IsVertex; decide, rfl, rfl, by decide,
    by simp only [ListConsecutive, Adjacent, IsVertex, UnitTransfer]; decide, ?_⟩
  intro v
  change v ∈ _ ↔ v ∈ [[0,0,1,1], [0,1,0,1], [0,1,1,0],
    [1,0,0,1], [1,0,1,0], [1,1,0,0]]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem short_normalized_unit_difference (a b s y z p q : Nat)
    (ha : 0 < a) (hb : 0 < b)
    (hv : (shortLayer a b s).IsVertex [1, 0, y, z])
    (hw : (shortLayer a b s).IsVertex [0, 1, p, q])
    (hya : y ≠ p → a = 1) (hzb : z ≠ q → b = 1) :
    (shortLayer a b s).HasSpanningPath [1, 0, y, z] [0, 1, p, q] := by
  have hv' := (shortLayer_vertex a b s 1 0 y z).mp hv
  have hw' := (shortLayer_vertex a b s 0 1 p q).mp hw
  by_cases hyp : y = p
  · have hzq : z = q := by omega
    simpa [hyp, hzq] using short_unit_pair a b s y z ha hb hv
  · have ha1 := hya hyp
    have hb1 := hzb (by omega)
    subst a; subst b
    have hcases :
        (y = 1 ∧ z = 0 ∧ p = 0 ∧ q = 1 ∧ s = 2) ∨
        (y = 0 ∧ z = 1 ∧ p = 1 ∧ q = 0 ∧ s = 2) := by omega
    rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact short_octahedron_pair_one
    · exact short_octahedron_pair_two

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
