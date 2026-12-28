/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.Shared.KonigDuality
import Mathlib.Tactic

/-! # Traversal T2: the covered-rail length bound

This module isolates the combinatorial core of the thin source normal form.
It is independent of bounded-composition layers: a bipartite rail covered by
two consecutive windows has at most four vertices on either side.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

/-- A finite set containing at most two consecutive indices. -/
def TwoWindow {n : Nat} (window : Finset (Fin n)) : Prop :=
  window.card ≤ 2 ∧
    ∀ first ∈ window, ∀ second ∈ window,
      first.val ≤ second.val + 1 ∧ second.val ≤ first.val + 1

/-- The normalized adjacency relation on a shifted alternating rail. -/
def RailAdj (ell : Fin 2) {L U : Nat} (lower : Fin L) (upper : Fin U) : Prop :=
  upper.val = lower.val + ell.val ∨
    upper.val + 1 = lower.val + ell.val

/-- Pairwise distance at most one already forces a finite set of natural
indices to have cardinality at most two. -/
theorem twoWindow_of_pairwise_close
    {n : Nat} (window : Finset (Fin n))
    (hclose : ∀ first ∈ window, ∀ second ∈ window,
      first.val ≤ second.val + 1 ∧ second.val ≤ first.val + 1) :
    TwoWindow window := by
  classical
  refine ⟨?_, hclose⟩
  by_cases hempty : window = ∅
  · simp [hempty]
  have hnonempty : window.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  let first := window.min' hnonempty
  by_cases hnext : first.val + 1 < n
  · let second : Fin n := ⟨first.val + 1, hnext⟩
    have hsubset : window ⊆ {first, second} := by
      intro current hcurrent
      have hminimum := Finset.min'_le window current hcurrent
      have hnear := (hclose current hcurrent first
        (Finset.min'_mem window hnonempty)).1
      change (window.min' hnonempty).val ≤ current.val at hminimum
      simp only [first] at hnear
      have hvalue : current.val = (window.min' hnonempty).val ∨
          current.val = (window.min' hnonempty).val + 1 := by
        omega
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hvalue with hvalue | hvalue
      · exact Or.inl (Fin.ext hvalue)
      · exact Or.inr (Fin.ext hvalue)
    exact (Finset.card_le_card hsubset).trans Finset.card_le_two
  · have hsubset : window ⊆ {first} := by
      intro current hcurrent
      have hminimum := Finset.min'_le window current hcurrent
      have hbound : current.val < n := current.isLt
      simp only [first, Finset.mem_singleton]
      apply Fin.ext
      simp only [first] at hnext
      omega
    exact (Finset.card_le_card hsubset).trans (by simp)

private theorem lower_eq_of_rescued_ell_zero
    {L U : Nat} (ell : Fin 2) (hell : ell.val = 0)
    (Wl : Finset (Fin L)) (Wu : Finset (Fin U))
    (hWu : TwoWindow Wu)
    (hcover : Brualdi.KonigDuality.IsVertexCoverOn
      (RailAdj ell) Finset.univ Finset.univ Wl Wu)
    (first second : Fin L) (hfirstWl : first ∉ Wl) (hsecondWl : second ∉ Wl)
    (hfirstPositive : 0 < first.val) (hsecondPositive : 0 < second.val)
    (hfirstUpper : first.val < U) (hsecondUpper : second.val < U) :
    first = second := by
  let firstCurrent : Fin U := ⟨first.val, hfirstUpper⟩
  let firstPrevious : Fin U := ⟨first.val - 1, by omega⟩
  let secondCurrent : Fin U := ⟨second.val, hsecondUpper⟩
  let secondPrevious : Fin U := ⟨second.val - 1, by omega⟩
  have hfirstCurrent : firstCurrent ∈ Wu := by
    have h := hcover.2.2 first (by simp) firstCurrent (by simp)
      (by simp [RailAdj, hell, firstCurrent])
    exact h.resolve_left hfirstWl
  have hfirstPrevious : firstPrevious ∈ Wu := by
    have h := hcover.2.2 first (by simp) firstPrevious (by simp)
      (by simp [RailAdj, hell, firstPrevious]; omega)
    exact h.resolve_left hfirstWl
  have hsecondCurrent : secondCurrent ∈ Wu := by
    have h := hcover.2.2 second (by simp) secondCurrent (by simp)
      (by simp [RailAdj, hell, secondCurrent])
    exact h.resolve_left hsecondWl
  have hsecondPrevious : secondPrevious ∈ Wu := by
    have h := hcover.2.2 second (by simp) secondPrevious (by simp)
      (by simp [RailAdj, hell, secondPrevious]; omega)
    exact h.resolve_left hsecondWl
  have hfirstSecond :=
    (hWu.2 firstCurrent hfirstCurrent secondPrevious hsecondPrevious).1
  have hsecondFirst :=
    (hWu.2 secondCurrent hsecondCurrent firstPrevious hfirstPrevious).1
  apply Fin.ext
  simp only [firstCurrent, firstPrevious, secondCurrent, secondPrevious]
    at hfirstSecond hsecondFirst
  omega

private theorem lower_eq_of_rescued_ell_one
    {L U : Nat} (ell : Fin 2) (hell : ell.val = 1)
    (Wl : Finset (Fin L)) (Wu : Finset (Fin U))
    (hWu : TwoWindow Wu)
    (hcover : Brualdi.KonigDuality.IsVertexCoverOn
      (RailAdj ell) Finset.univ Finset.univ Wl Wu)
    (first second : Fin L) (hfirstWl : first ∉ Wl) (hsecondWl : second ∉ Wl)
    (hfirstNext : first.val + 1 < U) (hsecondNext : second.val + 1 < U) :
    first = second := by
  let firstCurrent : Fin U := ⟨first.val, by omega⟩
  let firstNext : Fin U := ⟨first.val + 1, hfirstNext⟩
  let secondCurrent : Fin U := ⟨second.val, by omega⟩
  let secondNext : Fin U := ⟨second.val + 1, hsecondNext⟩
  have hfirstCurrent : firstCurrent ∈ Wu := by
    have h := hcover.2.2 first (by simp) firstCurrent (by simp)
      (by simp [RailAdj, hell, firstCurrent])
    exact h.resolve_left hfirstWl
  have hfirstNextMember : firstNext ∈ Wu := by
    have h := hcover.2.2 first (by simp) firstNext (by simp)
      (by simp [RailAdj, hell, firstNext])
    exact h.resolve_left hfirstWl
  have hsecondCurrent : secondCurrent ∈ Wu := by
    have h := hcover.2.2 second (by simp) secondCurrent (by simp)
      (by simp [RailAdj, hell, secondCurrent])
    exact h.resolve_left hsecondWl
  have hsecondNextMember : secondNext ∈ Wu := by
    have h := hcover.2.2 second (by simp) secondNext (by simp)
      (by simp [RailAdj, hell, secondNext])
    exact h.resolve_left hsecondWl
  have hfirstSecond :=
    (hWu.2 firstNext hfirstNextMember secondCurrent hsecondCurrent).1
  have hsecondFirst :=
    (hWu.2 secondNext hsecondNextMember firstCurrent hfirstCurrent).1
  apply Fin.ext
  simp only [firstCurrent, firstNext, secondCurrent, secondNext]
    at hfirstSecond hsecondFirst
  omega

private theorem four_probe_not_rescued
    {n : Nat} (probe window : Finset (Fin n))
    (hprobe : probe.card = 4) (hwindow : window.card ≤ 2)
    (hequal : ∀ first ∈ probe, first ∉ window →
      ∀ second ∈ probe, second ∉ window → first = second) :
    False := by
  have hsdiff : (probe \ window).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro first hfirst second hsecond
    rw [Finset.mem_sdiff] at hfirst hsecond
    exact hequal first hfirst.1 hfirst.2 second hsecond.1 hsecond.2
  have hintersection : (probe ∩ window).card ≤ window.card :=
    Finset.card_le_card Finset.inter_subset_right
  have hpartition := Finset.card_sdiff_add_card_inter probe window
  omega

/-- If two consecutive windows cover every edge of a shifted rail whose side
lengths differ according to the two endpoint bits, both side lengths are at
most four. -/
theorem railCover_twoWindows_le_four
    (L U : Nat) (ell rho : Fin 2)
    (hlen : U + rho.val = L + ell.val)
    (Wl : Finset (Fin L)) (Wu : Finset (Fin U))
    (hWl : TwoWindow Wl) (hWu : TwoWindow Wu)
    (hcover : Brualdi.KonigDuality.IsVertexCoverOn
      (RailAdj ell) Finset.univ Finset.univ Wl Wu) :
    L ≤ 4 ∧ U ≤ 4 := by
  classical
  have hellBound := ell.isLt
  have hrhoBound := rho.isLt
  interval_cases hellCase : ell.val <;> interval_cases hrhoCase : rho.val
  · have hell : ell.val = 0 := by omega
    have hrho : rho.val = 0 := by omega
    have hUL : U = L := by omega
    have hL : L ≤ 4 := by
      by_contra hnot
      have hfive : 5 ≤ L := by omega
      let p1 : Fin L := ⟨1, by omega⟩
      let p2 : Fin L := ⟨2, by omega⟩
      let p3 : Fin L := ⟨3, by omega⟩
      let p4 : Fin L := ⟨4, by omega⟩
      let probe : Finset (Fin L) := {p1, p2, p3, p4}
      have hprobe : probe.card = 4 := by
        simp [probe, p1, p2, p3, p4]
      apply four_probe_not_rescued probe Wl hprobe hWl.1
      intro first hfirstProbe hfirstWl second hsecondProbe hsecondWl
      apply lower_eq_of_rescued_ell_zero ell hell Wl Wu hWu hcover
      · exact hfirstWl
      · exact hsecondWl
      · simp only [probe, Finset.mem_insert, Finset.mem_singleton] at hfirstProbe
        rcases hfirstProbe with rfl | rfl | rfl | rfl <;> simp [p1, p2, p3, p4]
      · simp only [probe, Finset.mem_insert, Finset.mem_singleton] at hsecondProbe
        rcases hsecondProbe with rfl | rfl | rfl | rfl <;> simp [p1, p2, p3, p4]
      · simp only [probe, Finset.mem_insert, Finset.mem_singleton] at hfirstProbe
        rcases hfirstProbe with rfl | rfl | rfl | rfl <;>
          simp [p1, p2, p3, p4, hUL] <;> omega
      · simp only [probe, Finset.mem_insert, Finset.mem_singleton] at hsecondProbe
        rcases hsecondProbe with rfl | rfl | rfl | rfl <;>
          simp [p1, p2, p3, p4, hUL] <;> omega
    exact ⟨hL, by omega⟩
  · have hell : ell.val = 0 := by omega
    have hrho : rho.val = 1 := by omega
    have hUL : U + 1 = L := by omega
    have hLfive : L ≤ 5 := by
      by_contra hnot
      have hsix : 6 ≤ L := by omega
      let p1 : Fin L := ⟨1, by omega⟩
      let p2 : Fin L := ⟨2, by omega⟩
      let p3 : Fin L := ⟨3, by omega⟩
      let p4 : Fin L := ⟨4, by omega⟩
      let probe : Finset (Fin L) := {p1, p2, p3, p4}
      have hprobe : probe.card = 4 := by
        simp [probe, p1, p2, p3, p4]
      apply four_probe_not_rescued probe Wl hprobe hWl.1
      intro first hfirstProbe hfirstWl second hsecondProbe hsecondWl
      apply lower_eq_of_rescued_ell_zero ell hell Wl Wu hWu hcover
      · exact hfirstWl
      · exact hsecondWl
      · simp only [probe, Finset.mem_insert, Finset.mem_singleton] at hfirstProbe
        rcases hfirstProbe with rfl | rfl | rfl | rfl <;> simp [p1, p2, p3, p4]
      · simp only [probe, Finset.mem_insert, Finset.mem_singleton] at hsecondProbe
        rcases hsecondProbe with rfl | rfl | rfl | rfl <;> simp [p1, p2, p3, p4]
      · simp only [probe, Finset.mem_insert, Finset.mem_singleton] at hfirstProbe
        rcases hfirstProbe with rfl | rfl | rfl | rfl <;>
          simp [p1, p2, p3, p4] <;> omega
      · simp only [probe, Finset.mem_insert, Finset.mem_singleton] at hsecondProbe
        rcases hsecondProbe with rfl | rfl | rfl | rfl <;>
          simp [p1, p2, p3, p4] <;> omega
    have hL : L ≤ 4 := by
      by_contra hnot
      have hLeq : L = 5 := by omega
      have hUeq : U = 4 := by omega
      let lower0 : Fin L := ⟨0, by omega⟩
      let lower1 : Fin L := ⟨1, by omega⟩
      let lower2 : Fin L := ⟨2, by omega⟩
      let lower3 : Fin L := ⟨3, by omega⟩
      let lower4 : Fin L := ⟨4, by omega⟩
      have hlower0 : lower0 ∉ Wl := by
        intro hzero
        have htwo : lower2 ∉ Wl := by
          intro htwo
          have hfar := (hWl.2 lower2 htwo lower0 hzero).1
          simp [lower0, lower2] at hfar
        have hthree : lower3 ∉ Wl := by
          intro hthree
          have hfar := (hWl.2 lower3 hthree lower0 hzero).1
          simp [lower0, lower3] at hfar
        have heq := lower_eq_of_rescued_ell_zero ell hell Wl Wu hWu hcover
          lower2 lower3 htwo hthree (by simp [lower2]) (by simp [lower3])
          (by simp [lower2, hUeq]) (by simp [lower3, hUeq])
        have hvalues := congrArg Fin.val heq
        simp [lower2, lower3] at hvalues
      have hlower4 : lower4 ∉ Wl := by
        intro hfour
        have hone : lower1 ∉ Wl := by
          intro hone
          have hfar := (hWl.2 lower4 hfour lower1 hone).1
          simp [lower1, lower4] at hfar
        have htwo : lower2 ∉ Wl := by
          intro htwo
          have hfar := (hWl.2 lower4 hfour lower2 htwo).1
          simp [lower2, lower4] at hfar
        have heq := lower_eq_of_rescued_ell_zero ell hell Wl Wu hWu hcover
          lower1 lower2 hone htwo (by simp [lower1]) (by simp [lower2])
          (by simp [lower1, hUeq]) (by simp [lower2, hUeq])
        have hvalues := congrArg Fin.val heq
        simp [lower1, lower2] at hvalues
      let upper0 : Fin U := ⟨0, by omega⟩
      let upper3 : Fin U := ⟨3, by omega⟩
      have hupper0 : upper0 ∈ Wu := by
        have h := hcover.2.2 lower0 (by simp) upper0 (by simp)
          (by simp [RailAdj, hell, lower0, upper0])
        exact h.resolve_left hlower0
      have hupper3 : upper3 ∈ Wu := by
        have h := hcover.2.2 lower4 (by simp) upper3 (by simp)
          (by simp [RailAdj, hell, lower4, upper3])
        exact h.resolve_left hlower4
      have hfar := (hWu.2 upper3 hupper3 upper0 hupper0).1
      simp [upper0, upper3] at hfar
    exact ⟨hL, by omega⟩
  · have hell : ell.val = 1 := by omega
    have hrho : rho.val = 0 := by omega
    have hUL : U = L + 1 := by omega
    have hL : L ≤ 3 := by
      by_contra hnot
      have hfour : 4 ≤ L := by omega
      let p0 : Fin L := ⟨0, by omega⟩
      let p1 : Fin L := ⟨1, by omega⟩
      let p2 : Fin L := ⟨2, by omega⟩
      let p3 : Fin L := ⟨3, by omega⟩
      let probe : Finset (Fin L) := {p0, p1, p2, p3}
      have hprobe : probe.card = 4 := by
        simp [probe, p0, p1, p2, p3]
      apply four_probe_not_rescued probe Wl hprobe hWl.1
      intro first hfirstProbe hfirstWl second hsecondProbe hsecondWl
      apply lower_eq_of_rescued_ell_one ell hell Wl Wu hWu hcover
      · exact hfirstWl
      · exact hsecondWl
      · simp only [probe, Finset.mem_insert, Finset.mem_singleton] at hfirstProbe
        rcases hfirstProbe with rfl | rfl | rfl | rfl <;>
          simp [p0, p1, p2, p3, hUL] <;> omega
      · simp only [probe, Finset.mem_insert, Finset.mem_singleton] at hsecondProbe
        rcases hsecondProbe with rfl | rfl | rfl | rfl <;>
          simp [p0, p1, p2, p3, hUL] <;> omega
    exact ⟨by omega, by omega⟩
  · have hell : ell.val = 1 := by omega
    have hrho : rho.val = 1 := by omega
    have hUL : U = L := by omega
    have hL : L ≤ 4 := by
      by_contra hnot
      have hfive : 5 ≤ L := by omega
      let p0 : Fin L := ⟨0, by omega⟩
      let p1 : Fin L := ⟨1, by omega⟩
      let p2 : Fin L := ⟨2, by omega⟩
      let p3 : Fin L := ⟨3, by omega⟩
      let probe : Finset (Fin L) := {p0, p1, p2, p3}
      have hprobe : probe.card = 4 := by
        simp [probe, p0, p1, p2, p3]
      apply four_probe_not_rescued probe Wl hprobe hWl.1
      intro first hfirstProbe hfirstWl second hsecondProbe hsecondWl
      apply lower_eq_of_rescued_ell_one ell hell Wl Wu hWu hcover
      · exact hfirstWl
      · exact hsecondWl
      · simp only [probe, Finset.mem_insert, Finset.mem_singleton] at hfirstProbe
        rcases hfirstProbe with rfl | rfl | rfl | rfl <;>
          simp [p0, p1, p2, p3, hUL] <;> omega
      · simp only [probe, Finset.mem_insert, Finset.mem_singleton] at hsecondProbe
        rcases hsecondProbe with rfl | rfl | rfl | rfl <;>
          simp [p0, p1, p2, p3, hUL] <;> omega
    exact ⟨hL, by omega⟩

end BrualdiInterchange.TraversalT2
