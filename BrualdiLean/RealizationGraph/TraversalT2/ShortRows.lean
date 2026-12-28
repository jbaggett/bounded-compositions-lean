/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.HigherDimAssembly

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

/-- A nonempty simple path, with its two ends specified. -/
def ShortPath {α : Type} (R : α → α → Prop) (s t : α) (p : List α) : Prop :=
  p.head? = some s ∧ p.getLast? = some t ∧ p.Nodup ∧ p.IsChain R

theorem ShortPath.reverse {α : Type} {R : α → α → Prop}
    (hR : Symmetric R) {s t : α} {p : List α} (hp : ShortPath R s t p) :
    ShortPath R t s p.reverse := by
  refine ⟨by simpa using hp.2.1, by simpa using hp.1,
    List.nodup_reverse.mpr hp.2.2.1, ?_⟩
  rw [List.isChain_reverse]
  exact hp.2.2.2.imp (fun _ _ h => hR h)

theorem ShortPath.append {α : Type} {R : α → α → Prop}
    {s t u v : α} {p q : List α}
    (hp : ShortPath R s t p) (hq : ShortPath R u v q)
    (hdis : List.Disjoint p q) (hjoin : R t u) :
    ShortPath R s v (p ++ q) := by
  refine ⟨?_, ?_, List.nodup_append.mpr ⟨hp.2.2.1, hq.2.2.1, ?_⟩, ?_⟩
  · simp [List.head?_append, hp.1]
  · simp [List.getLast?_append, hq.2.1]
  · intro a ha b hb he
    exact hdis ha (he ▸ hb)
  · apply hp.2.2.2.append hq.2.2.2
    intro a ha b hb
    have ha' : t = a := by simpa [hp.2.1] using ha
    have hb' : u = b := by simpa [hq.1] using hb
    simpa [ha', hb'] using hjoin

/-- An increasing closed interval, mapped into a row. -/
def shortRow {α : Type} (f : Nat → α) (lo hi : Nat) : List α :=
  (List.range (hi + 1 - lo)).map fun offset => f (lo + offset)

theorem mem_shortRow {α : Type} (f : Nat → α) (lo hi : Nat) (x : α) :
    x ∈ shortRow f lo hi ↔ ∃ y, lo ≤ y ∧ y ≤ hi ∧ f y = x := by
  simp only [shortRow, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi', rfl⟩
    exact ⟨lo + i, by omega, by omega, rfl⟩
  · rintro ⟨y, hly, hyh, rfl⟩
    exact ⟨y - lo, by omega, by congr 1; omega⟩

theorem shortRow_path {α : Type} {R : α → α → Prop} (f : Nat → α)
    (lo hi : Nat) (hle : lo ≤ hi) (hinj : Function.Injective f)
    (hstep : ∀ y, lo ≤ y → y < hi → R (f y) (f (y + 1))) :
    ShortPath R (f lo) (f hi) (shortRow f lo hi) := by
  have hn : hi + 1 - lo = (hi - lo) + 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [shortRow, hn, List.range_succ_eq_map]
  · simp [shortRow, hn, List.range_succ, show lo + (hi - lo) = hi by omega]
  · apply List.nodup_range.map
    intro x y h
    have := hinj h
    omega
  · rw [shortRow, List.isChain_map, List.isChain_range]
    intro y hy
    simpa [Nat.add_assoc] using hstep (lo + y) (by omega) (by omega)

/-- The rim of two rows, cut at an edge in the first row. Both rows are visited
exactly once, even when the second row consists of a single vertex. -/
theorem short_two_rows {α : Type} {R : α → α → Prop}
    (hR : Symmetric R) (f g : Nat → α) (L U A B y : Nat)
    (hLU : L < U) (hAB : A ≤ B) (hyL : L ≤ y) (hyU : y ≤ U)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ i j, f i ≠ g j)
    (hfstep : ∀ i, L ≤ i → i < U → R (f i) (f (i + 1)))
    (hgstep : ∀ i, A ≤ i → i < B → R (g i) (g (i + 1)))
    (hleft : R (f L) (g A)) (hright : R (f U) (g B)) :
    ∃ p, ShortPath R (f y) (f (if L < y then y - 1 else y + 1)) p ∧
      ∀ x, x ∈ p ↔ (∃ i, L ≤ i ∧ i ≤ U ∧ f i = x) ∨
        (∃ i, A ≤ i ∧ i ≤ B ∧ g i = x) := by
  have fgdis : ∀ l u a b, List.Disjoint (shortRow f l u) (shortRow g a b) := by
    intro l u a b x hx hx'
    obtain ⟨i, _, _, rfl⟩ := (mem_shortRow f l u x).mp hx
    obtain ⟨j, _, _, he⟩ := (mem_shortRow g a b (f i)).mp hx'
    exact hfg i j he.symm
  by_cases hLy : L < y
  · let p := shortRow f y U
    let q := (shortRow g A B).reverse
    let r := shortRow f L (y - 1)
    have hp : ShortPath R (f y) (f U) p :=
      shortRow_path f y U hyU hf (fun i hi hi' => hfstep i (by omega) hi')
    have hq : ShortPath R (g B) (g A) q :=
      (shortRow_path g A B hAB hg hgstep).reverse hR
    have hr : ShortPath R (f L) (f (y - 1)) r :=
      shortRow_path f L (y - 1) (by omega) hf
        (fun i hi hi' => hfstep i hi (by omega))
    have hpq : List.Disjoint p q := by
      simpa [p, q] using fgdis y U A B
    have hpr : List.Disjoint p r := by
      intro x hx hx'
      obtain ⟨i, hi, _, rfl⟩ := (mem_shortRow f y U x).mp hx
      obtain ⟨j, _, hj, he⟩ := (mem_shortRow f L (y - 1) (f i)).mp hx'
      have := hf he
      omega
    have hqr : List.Disjoint q r := by
      simpa [q, r] using (fgdis L (y - 1) A B).symm
    refine ⟨(p ++ q) ++ r, ?_, ?_⟩
    · simpa [hLy] using (hp.append hq hpq hright).append hr
        (List.disjoint_append_left.mpr ⟨hpr, hqr⟩) (hR hleft)
    · intro x
      simp only [List.mem_append, p, q, r, List.mem_reverse, mem_shortRow]
      constructor
      · rintro ((⟨i, hi, hi', he⟩ | ⟨i, hi, hi', he⟩) | ⟨i, hi, hi', he⟩)
        · exact Or.inl ⟨i, by omega, hi', he⟩
        · exact Or.inr ⟨i, hi, hi', he⟩
        · exact Or.inl ⟨i, hi, by omega, he⟩
      · rintro (⟨i, hi, hi', he⟩ | hg')
        · by_cases hyi : y ≤ i
          · exact Or.inl (Or.inl ⟨i, hyi, hi', he⟩)
          · exact Or.inr ⟨i, hi, by omega, he⟩
        · exact Or.inl (Or.inr hg')
  · have hyeq : y = L := by omega
    have hyU' : y + 1 ≤ U := by omega
    let p := shortRow f y y
    let q := shortRow g A B
    let r := (shortRow f (y + 1) U).reverse
    have hp : ShortPath R (f y) (f y) p :=
      shortRow_path f y y le_rfl hf (by intro i hi hi'; omega)
    have hq : ShortPath R (g A) (g B) q := shortRow_path g A B hAB hg hgstep
    have hr : ShortPath R (f U) (f (y + 1)) r :=
      (shortRow_path f (y + 1) U hyU' hf
        (fun i hi hi' => hfstep i (by omega) hi')).reverse hR
    have hpq : List.Disjoint p q := fgdis y y A B
    have hpr : List.Disjoint p r := by
      intro x hx hx'
      obtain ⟨i, hi, hi', rfl⟩ := (mem_shortRow f y y x).mp hx
      obtain ⟨j, hj, _, he⟩ := (mem_shortRow f (y + 1) U (f i)).mp
        (List.mem_reverse.mp hx')
      have := hf he
      omega
    have hqr : List.Disjoint q r := by
      simpa [q, r] using (fgdis (y + 1) U A B).symm
    refine ⟨(p ++ q) ++ r, ?_, ?_⟩
    · simpa [hLy] using (hp.append hq hpq (by simpa [hyeq] using hleft)).append
        hr (List.disjoint_append_left.mpr ⟨hpr, hqr⟩) (hR hright)
    · intro x
      simp only [List.mem_append, p, q, r, List.mem_reverse, mem_shortRow]
      constructor
      · rintro ((⟨i, hi, hi', he⟩ | ⟨i, hi, hi', he⟩) | ⟨i, hi, hi', he⟩)
        · exact Or.inl ⟨i, by omega, by omega, he⟩
        · exact Or.inr ⟨i, hi, hi', he⟩
        · exact Or.inl ⟨i, by omega, hi', he⟩
      · rintro (⟨i, hi, hi', he⟩ | hg')
        · by_cases hyi : i = y
          · exact Or.inl (Or.inl ⟨i, by omega, by omega, he⟩)
          · exact Or.inr ⟨i, by omega, hi', he⟩
        · exact Or.inl (Or.inr hg')

end BrualdiInterchange.TraversalT2
