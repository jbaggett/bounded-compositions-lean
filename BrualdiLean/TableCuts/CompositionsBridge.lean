/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.TableCuts.Blocked
import BrualdiLean.RealizationGraph.TraversalT2.BadStarNecessity
import BrualdiLean.RealizationGraph.TraversalT2.PlanarCuts

/-!
# The theorem on three bins with the definitions of Paper-compositions

`theorem_1_3` has the statement of the theorem of this name in `RealizationGraph/TraversalT2/PaperNumbering.lean`.  Here it follows from
`ThreeBins.three_bins`, the proof by rows without computation, and from `badStarNecessity` of that development.  No `native_decide`.

* `lay c s`: the layer with the capacities `c`, as a `BoundedCompositionLayer`; every layer of dimension three is one (`lay_all`).
* `lay_path`: the two notions of a Hamilton path agree.
* `corridor_bad`, `table_bad`: a blocked pair in the sense of `ThreeBins.Blocked` is a `BadStar` pair.
-/

namespace ThreeBins

open Finset Function NaturalCut TableCuts BrualdiInterchange.TraversalT2

/-! ### Layers -/

/-- the layer in the words of Paper-compositions -/
def lay {n : ℕ} (c : Fin n → ℕ) (s : ℕ) : BoundedCompositionLayer := ⟨List.ofFn c, s⟩

variable {n : ℕ} {c : Fin n → ℕ} {s : ℕ}

theorem lay_mem {y : Fin n → ℕ} : (lay c s).IsVertex (List.ofFn y) ↔ y ∈ Ly c s := by
  rw [BoundedCompositionLayer.isVertex_iff_forall₂, List.forall₂_iff_get]
  simp only [lay, List.length_ofFn, List.get_eq_getElem, List.getElem_ofFn, List.sum_ofFn, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun i => ⟨Nat.zero_le _, h1 i i.2 i.2⟩, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun i hi _ => (h1 ⟨i, hi⟩).2, h2⟩

theorem lay_word {w : List ℕ} (h : (lay c s).IsVertex w) : ∃ y ∈ Ly c s, List.ofFn y = w := by
  have hl := (lay c s).isVertex_length w h
  simp only [BoundedCompositionLayer.dimension, lay, List.length_ofFn] at hl
  have e : List.ofFn (fun i : Fin n => w[(i : ℕ)]'(by rw [hl]; exact i.2)) = w :=
    List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp
  exact ⟨_, lay_mem.1 (by rw [e]; exact h), e⟩

theorem lay_coord (y : Fin n → ℕ) (i : Fin n) : (lay c s).coordinate (List.ofFn y) i = y i := by
  simp [BoundedCompositionLayer.coordinate, List.getD_eq_getElem?_getD]

theorem lay_cap (i : Fin n) : (lay c s).capacity i = c i := by
  simp [BoundedCompositionLayer.capacity, lay, List.getD_eq_getElem?_getD]

theorem lay_transfer {y y' : Fin n → ℕ} : (lay c s).UnitTransfer (List.ofFn y) (List.ofFn y') ↔ St y y' := by
  have dm : (lay c s).dimension = n := by simp [lay, BoundedCompositionLayer.dimension]
  unfold BoundedCompositionLayer.UnitTransfer BoundedCompositionLayer.unitTransferB
  simp only [dm, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, hb, ⟨⟨hab, h1⟩, h2⟩, h3⟩
    have g1 := lay_coord (c := c) (s := s) y ⟨a, ha⟩; have g2 := lay_coord (c := c) (s := s) y' ⟨a, ha⟩
    have g3 := lay_coord (c := c) (s := s) y ⟨b, hb⟩; have g4 := lay_coord (c := c) (s := s) y' ⟨b, hb⟩
    simp only at g1 g2 g3 g4
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun k => hab (congrArg Fin.val k), by omega, funext fun x => ?_⟩
    have g5 := lay_coord (c := c) (s := s) y x; have g6 := lay_coord (c := c) (s := s) y' x
    unfold mv; split_ifs with e1 e2
    · subst e1; omega
    · subst e2; omega
    · rcases h3 x x.2 with (k | k) | k
      · exact absurd (Fin.ext k) e1
      · exact absurd (Fin.ext k) e2
      · omega
  · rintro ⟨a, b, hab, hb, rfl⟩
    refine ⟨a, a.2, b, b.2, ⟨⟨fun k => hab (Fin.ext k), ?_⟩, ?_⟩, fun x hx => ?_⟩
    · rw [lay_coord, lay_coord]; simp [mv]
    · rw [lay_coord, lay_coord]; simp [mv, hab.symm]; omega
    · have g5 := lay_coord (c := c) (s := s) y ⟨x, hx⟩; have g6 := lay_coord (c := c) (s := s) (mv y a b) ⟨x, hx⟩
      simp only at g5 g6
      by_cases e1 : x = a
      · exact Or.inl (Or.inl e1)
      by_cases e2 : x = b
      · exact Or.inl (Or.inr e2)
      · refine Or.inr ?_
        rw [g5, g6]; simp [mv, Fin.ext_iff, e1, e2]

theorem consecutive_iff {α : Type} {r : α → α → Prop} : ∀ L : List α, ListConsecutive r L ↔ L.IsChain r
  | [] => by simp [ListConsecutive]
  | [_] => by simp [ListConsecutive]
  | a :: b :: L => by
    rw [List.isChain_cons_cons, ← consecutive_iff (b :: L)]; rfl

/-- the two notions of a Hamilton path of a layer agree -/
theorem lay_path {y y' : Fin n → ℕ} (hy : y ∈ Ly c s) (hy' : y' ∈ Ly c s) :
    (lay c s).HasSpanningPath (List.ofFn y) (List.ofFn y') ↔ Trav St (Ly c s) y y' := by
  have inj : Injective (List.ofFn : (Fin n → ℕ) → List ℕ) := List.ofFn_injective
  constructor
  · rintro ⟨L, -, -, h1, h2, h3, h4, h5⟩
    rw [consecutive_iff] at h4
    have : ∀ w ∈ L, ∃ y, List.ofFn y = w := fun w hw => by
      obtain ⟨y, -, e⟩ := lay_word (c := c) (s := s) ((h5 w).1 hw); exact ⟨y, e⟩
    obtain ⟨L, rfl⟩ : ∃ L' : List (Fin n → ℕ), L'.map List.ofFn = L := by
      clear h1 h2 h3 h4 h5
      induction L with
      | nil => exact ⟨[], rfl⟩
      | cons w L ih =>
        obtain ⟨L', e⟩ := ih fun w hw => this w (List.mem_cons_of_mem _ hw)
        obtain ⟨y, e'⟩ := this w (by simp)
        exact ⟨y :: L', by simp [e, e']⟩
    rw [List.head?_map, Option.map_eq_some_iff] at h1; rw [List.getLast?_map, Option.map_eq_some_iff] at h2
    obtain ⟨a, a1, a2⟩ := h1; obtain ⟨b, b1, b2⟩ := h2
    rw [inj a2] at a1; rw [inj b2] at b1
    refine ⟨L, a1, b1, List.Nodup.of_map _ h3, ?_, fun z => ?_⟩
    · rw [List.isChain_map] at h4
      refine h4.imp fun u v h => ?_
      rcases h.2.2 with k | k
      · exact lay_transfer.1 k
      · exact (lay_transfer.1 k).symm
    · rw [← lay_mem, ← List.mem_map_of_injective inj]; exact h5 _
  · rintro ⟨L, h1, h2, h3, h4, h5⟩
    refine ⟨L.map List.ofFn, lay_mem.2 hy, lay_mem.2 hy', by simp [h1], by simp [h2], h3.map inj, ?_, fun w => ?_⟩
    · rw [consecutive_iff, List.isChain_map]
      exact h4.imp_of_mem_imp fun u v hu hv h => ⟨lay_mem.2 ((h5 u).1 hu), lay_mem.2 ((h5 v).1 hv), Or.inl (lay_transfer.2 h)⟩
    · rw [List.mem_map]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact lay_mem.2 ((h5 z).1 hz)
      · intro hw
        obtain ⟨z, hz, rfl⟩ := lay_word (c := c) (s := s) hw; exact ⟨z, (h5 z).2 hz, rfl⟩

/-- every layer has this form -/
theorem lay_all (L : BoundedCompositionLayer) (hd : L.dimension = n) : ∃ c : Fin n → ℕ, L = lay c L.rank := by
  obtain ⟨l, r⟩ := L
  simp only [BoundedCompositionLayer.dimension] at hd
  subst hd
  exact ⟨l.get, by simp [lay, List.ofFn_get]⟩

/-! ### Blocked pairs -/

variable {a b e : Fin 3} {c : Fin 3 → ℕ}

/-- the view with row coordinate `a` and column coordinate `b` -/
theorem view_ex : ∀ a b e : Fin 3, Dist a b e → ∃ w ∈ orderedPlanarViews, w.rowCoordinate = a ∧ w.columnCoordinate = b ∧ w.residualCoordinate = e := by
  have : ∀ a b e : Fin 3, a ≠ b → a ≠ e → b ≠ e → ∃ w ∈ orderedPlanarViews, w.rowCoordinate = a ∧ w.columnCoordinate = b ∧ w.residualCoordinate = e := by
    decide
  exact fun a b e h => this a b e h.jl h.jk h.lk

/-- the numbers of a view -/
theorem view_n (h : Dist a b e) {w : OrderedPlanarView} (h1 : w.rowCoordinate = a) (h2 : w.columnCoordinate = b) (h3 : w.residualCoordinate = e) :
    (lay c s).rowLower w = s - (c b + c e) ∧ (lay c s).rowUpper w = min (c a) s ∧ (∀ t, (lay c s).columnLower w t = s - t - c e) ∧
      (∀ t, (lay c s).columnUpper w t = min (c b) (s - t)) := by
  unfold BoundedCompositionLayer.rowLower BoundedCompositionLayer.rowUpper BoundedCompositionLayer.columnLower BoundedCompositionLayer.columnUpper
  rw [h1, h2, h3, lay_cap, lay_cap, lay_cap]
  exact ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- the profile of a view with `m + 1` rows -/
theorem profile (h : Dist a b e) {w : OrderedPlanarView} (h1 : w.rowCoordinate = a) (h2 : w.columnCoordinate = b) (h3 : w.residualCoordinate = e)
    {m : ℕ} (hm : min (c a) s = s - (c b + c e) + m) :
    (lay c s).rowProfile w = (List.range (m + 1)).map fun o => min (c b) (s - (s - (c b + c e) + o)) - (s - (s - (c b + c e) + o) - c e) + 1 := by
  obtain ⟨k1, k2, k3, k4⟩ := view_n (c := c) (s := s) h h1 h2 h3
  unfold BoundedCompositionLayer.rowProfile BoundedCompositionLayer.rowValues
  rw [k1, k2, List.map_map, show min (c a) s + 1 - (s - (c b + c e)) = m + 1 by omega]
  refine List.map_congr_left fun o ho => ?_
  rw [List.mem_range] at ho
  simp only [comp_apply]
  unfold BoundedCompositionLayer.rowLength
  rw [k1, k2, if_pos (by omega), k3, k4]

theorem position (h : Dist a b e) {w : OrderedPlanarView} (h1 : w.rowCoordinate = a) (h2 : w.columnCoordinate = b) (h3 : w.residualCoordinate = e)
    (x : Fin 3 → ℕ) : (lay c s).rowPosition w (List.ofFn x) = ⟨x a - (s - (c b + c e)), x b - (s - x a - c e)⟩ := by
  obtain ⟨k1, k2, k3, k4⟩ := view_n (c := c) (s := s) h h1 h2 h3
  unfold BoundedCompositionLayer.rowPosition
  rw [h1, h2, lay_coord, lay_coord, k1, k3]

/-- **Corridor pairs** -/
theorem corridor_bad {u v : Fin 3 → ℕ} (hu : u ∈ Ly c s) (hv : v ∈ Ly c s) (hne : u ≠ v) (k : Corridor (Ly c s) u v) :
    (lay c s).Corridor (List.ofFn u) (List.ofFn v) := by
  obtain ⟨a, k1, ⟨z1, m1, l1⟩, ⟨z2, m2, l2⟩, k4⟩ := k
  obtain ⟨b, e, h⟩ : ∃ p q, Dist a p q := by
    have : ∀ i : Fin 3, ∃ p q, i ≠ p ∧ i ≠ q ∧ p ≠ q := by decide
    obtain ⟨p, q, x, y, z⟩ := this a; exact ⟨p, q, x, y, z⟩
  obtain ⟨w, hw, w1, w2, w3⟩ := view_ex a b e h
  obtain ⟨n1, n2, n3, n4⟩ := view_n (c := c) (s := s) h w1 w2 w3
  have hu' := hu; have hv' := hv
  rw [Ly_Q h, mem_Q h] at hu' hv' m1 m2
  refine ⟨by simp [lay, BoundedCompositionLayer.dimension], lay_mem.2 hu, lay_mem.2 hv, fun k => hne (List.ofFn_injective k), w, hw, ?_, ?_, ?_, ?_, fun y => ?_⟩
  · rw [w1, lay_coord, lay_coord]; exact k1
  · rw [n1, w1, lay_coord]; omega
  · rw [n2, w1, lay_coord]; omega
  · -- the row has two vertices
    unfold BoundedCompositionLayer.rowLength
    rw [w1, lay_coord, n1, n2, n3, n4, if_pos (by omega)]
    have hd : u b ≠ v b := fun k => hne ((eq3 h).2 (by omega))
    by_contra k
    have q : ∀ y, s - u a - c e ≤ y → y ≤ min (c b) (s - u a) → y = u b ∨ y = v b := fun y y1 y2 => by
      obtain ⟨p1, p2, p3⟩ := P_n (s := s) h (u a) y
      rcases k4 (P a b s (u a) y) (by rw [Ly_Q h, mem_Q h]; omega) p1 with r | r
      · exact Or.inl (by rw [← p2, r])
      · exact Or.inr (by rw [← p2, r])
    have r1 := q (s - u a - c e) (by omega) (by omega); have r2 := q (s - u a - c e + 1) (by omega) (by omega)
    have r3 := q (s - u a - c e + 2) (by omega) (by omega)
    omega
  · unfold BoundedCompositionLayer.rowVertices
    rw [List.mem_filter, decide_eq_true_eq, w1, lay_coord]
    constructor
    · rintro ⟨y1, y2⟩
      obtain ⟨z, hz, rfl⟩ := lay_word (c := c) (s := s) y1
      rw [lay_coord] at y2
      rcases k4 z hz y2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨lay_mem.2 hu, lay_coord _ _⟩
      · exact ⟨lay_mem.2 hv, by rw [lay_coord]; exact k1.symm⟩

theorem small_symm {L : BoundedCompositionLayer} {x y : List ℕ} (k : L.SmallFactorStar x y) : L.SmallFactorStar y x := by
  obtain ⟨k1, k2, k3, k4, k5, w, hw, l, hl, k6, k7⟩ := k
  exact ⟨k1, k3, k2, k4.symm, fun r => k5 ⟨r.2.1, r.1, r.2.2.symm⟩, w, hw, l, hl, k6, k7.symm.imp And.symm And.symm⟩

/-- a pair of the table that is given in a view is an exceptional pair of Paper-compositions -/
theorem small_of {u v : Fin 3 → ℕ} (h : Dist a b e) (hu : u ∈ Ly c s) (hv : v ∈ Ly c s) (hne : u ≠ v) (hst : ¬ St u v) {m : ℕ}
    (hm : min (c a) s = s - (c b + c e) + m) {l : BadStarLiteralRow} (hl : l ∈ badStarLiteralRows)
    (h1 : ((List.range (m + 1)).map fun o => min (c b) (s - (s - (c b + c e) + o)) - (s - (s - (c b + c e) + o) - c e) + 1) = l.profile)
    (h2 : ((⟨u a - (s - (c b + c e)), u b - (s - u a - c e)⟩ : RowPosition) = l.first ∧ (⟨v a - (s - (c b + c e)), v b - (s - v a - c e)⟩ : RowPosition) = l.second) ∨
      ((⟨u a - (s - (c b + c e)), u b - (s - u a - c e)⟩ : RowPosition) = l.second ∧ (⟨v a - (s - (c b + c e)), v b - (s - v a - c e)⟩ : RowPosition) = l.first)) :
    (lay c s).SmallFactorStar (List.ofFn u) (List.ofFn v) := by
  obtain ⟨w, hw, w1, w2, w3⟩ := view_ex a b e h
  refine ⟨by simp [lay, BoundedCompositionLayer.dimension], lay_mem.2 hu, lay_mem.2 hv, fun k => hne (List.ofFn_injective k), fun k => ?_, w, hw, l, hl, ?_, ?_⟩
  · rcases k.2.2 with k | k
    · exact hst (lay_transfer.1 k)
    · exact hst (lay_transfer.1 k).symm
  · rw [profile h w1 w2 w3 hm, h1]
  · rw [position h w1 w2 w3, position h w1 w2 w3]; exact h2

/-- the rows of the table, as members of the list of Paper-compositions -/
theorem lit (l : BadStarLiteralRow) (h : badStarLiteralRows.contains l = true) : l ∈ badStarLiteralRows := by simpa using h

set_option maxHeartbeats 3200000 in
/-- the length of a row in the normalized presentation -/
theorem len_norm {A B E s o : ℕ} (hA : 0 < A) (hB : 0 < B) (hE : 0 < E) (h0 : 0 < s) (h1 : s < A + B + E) (ho : o ≤ min A s - (s - (B + E))) :
    min B (s - (s - (B + E) + o)) - (s - (s - (B + E) + o) - E) + 1 =
      min (min B s - (s - (A + E))) (s - ((s - (B + E)) + (s - (A + E)) + (s - (A + B))) - o) -
        (s - ((s - (B + E)) + (s - (A + E)) + (s - (A + B))) - o - (min E s - (s - (A + B)))) + 1 := by
  have ho' : o + (s - (B + E)) ≤ A ∧ o + (s - (B + E)) ≤ s := by omega
  clear ho
  -- all differences and minima by names
  have key : ∀ l1 l2 l3 m1 m2 m3 : ℕ, (l1 = 0 ∧ s ≤ B + E ∨ l1 + (B + E) = s) → (l2 = 0 ∧ s ≤ A + E ∨ l2 + (A + E) = s) → (l3 = 0 ∧ s ≤ A + B ∨ l3 + (A + B) = s) →
      o + l1 ≤ A → o + l1 ≤ s → m1 = min B (s - (l1 + o)) → m2 = min B s → m3 = min E s →
      m1 - (s - (l1 + o) - E) + 1 = min (m2 - l2) (s - (l1 + l2 + l3) - o) - (s - (l1 + l2 + l3) - o - (m3 - l3)) + 1 := by
    intro l1 l2 l3 m1 m2 m3 k1 k2 k3 k4 k5 e1 e2 e3
    have f1 : m1 = B ∧ B + (l1 + o) ≤ s ∨ m1 + (l1 + o) = s ∧ s ≤ B + (l1 + o) := by omega
    have f2 : m2 = B ∧ B ≤ s ∨ m2 = s ∧ s ≤ B := by omega
    have f3 : m3 = E ∧ E ≤ s ∨ m3 = s ∧ s ≤ E := by omega
    clear e1 e2 e3
    rcases k1 with ⟨rfl, k1⟩ | k1 <;> rcases k2 with ⟨rfl, k2⟩ | k2 <;> rcases k3 with ⟨rfl, k3⟩ | k3 <;> rcases f1 with ⟨rfl, f1⟩ | ⟨f1, f1'⟩ <;>
      rcases f2 with ⟨rfl, f2⟩ | ⟨rfl, f2⟩ <;> rcases f3 with ⟨rfl, f3⟩ | ⟨rfl, f3⟩ <;> omega
  exact key _ _ _ _ _ _ (by omega) (by omega) (by omega) ho'.1 ho'.2 rfl rfl rfl

/-- the column of a vertex in its row, in the normalized presentation -/
theorem col_norm {A B E s x y z : ℕ} (hA : 0 < A) (hB : 0 < B) (hE : 0 < E) (h0 : 0 < s) (h1 : s < A + B + E) (hx : x ≤ A) (hy : y ≤ B) (hz : z ≤ E)
    (hs : x + y + z = s) : y - (s - x - E) =
      (y - (s - (A + E))) - (s - ((s - (B + E)) + (s - (A + E)) + (s - (A + B))) - (x - (s - (B + E))) - (min E s - (s - (A + B)))) := by
  by_cases c1 : s ≤ B + E <;> by_cases c2 : s ≤ A + E <;> by_cases c3 : s ≤ A + B <;> omega

/-- the entries of the normalized presentation, in the order `a, b, e` -/
theorem lo_n (h : Dist a b e) : lo c s a = s - (c b + c e) ∧ lo c s b = s - (c a + c e) ∧ lo c s e = s - (c a + c b) ∧
    cap c s a = min (c a) s - (s - (c b + c e)) ∧ cap c s b = min (c b) s - (s - (c a + c e)) ∧ cap c s e = min (c e) s - (s - (c a + c b)) ∧
    rk c s = s - ((s - (c b + c e)) + (s - (c a + c e)) + (s - (c a + c b))) := by
  have l1 : lo c s a = s - (c b + c e) := by unfold lo; rw [h.sum]; congr 1; omega
  have l2 : lo c s b = s - (c a + c e) := by unfold lo; rw [h.sum]; congr 1; omega
  have l3 : lo c s e = s - (c a + c b) := by unfold lo; rw [h.sum]; congr 1; omega
  refine ⟨l1, l2, l3, by unfold cap; rw [l1], by unfold cap; rw [l2], by unfold cap; rw [l3], by unfold rk; rw [h.sum, l1, l2, l3]⟩

/-- `small_of` with the numbers of the normalized presentation -/
theorem small_norm {u v : Fin 3 → ℕ} (h : Dist a b e) (hc : ∀ i, 0 < c i) (h0 : 0 < s) (h1 : s < ∑ i, c i) (hu : u ∈ Ly c s) (hv : v ∈ Ly c s)
    (hne : u ≠ v) (hst : ¬ St u v) {A B E r : ℕ} (hA : cap c s a = A) (hB : cap c s b = B) (hE : cap c s e = E) (hr : rk c s = r)
    {ua ub va vb : ℕ} (u1 : u a - lo c s a = ua) (u2 : u b - lo c s b = ub) (v1 : v a - lo c s a = va) (v2 : v b - lo c s b = vb)
    {l : BadStarLiteralRow} (hl : l ∈ badStarLiteralRows) (p1 : ((List.range (A + 1)).map fun o => min B (r - o) - (r - o - E) + 1) = l.profile)
    (p2 : ((⟨ua, ub - (r - ua - E)⟩ : RowPosition) = l.first ∧ (⟨va, vb - (r - va - E)⟩ : RowPosition) = l.second) ∨
      ((⟨ua, ub - (r - ua - E)⟩ : RowPosition) = l.second ∧ (⟨va, vb - (r - va - E)⟩ : RowPosition) = l.first)) :
    (lay c s).SmallFactorStar (List.ofFn u) (List.ofFn v) := by
  have ca := hc a; have cb := hc b; have ce := hc e
  rw [h.sum] at h1
  have hu' := hu; have hv' := hv
  rw [Ly_Q h, mem_Q h] at hu' hv'
  obtain ⟨l1, l2, l3, k1, k2, k3, k4⟩ := lo_n (c := c) (s := s) h
  rw [l1] at u1 v1; rw [l2] at u2 v2; rw [k1] at hA; rw [k2] at hB; rw [k3] at hE; rw [k4] at hr
  have le : s - (c b + c e) ≤ min (c a) s := by omega
  refine small_of h hu hv hne hst (m := A) (by omega) hl ?_ ?_
  · rw [← p1]
    refine List.map_congr_left fun o ho => ?_
    rw [List.mem_range] at ho
    have := len_norm ca cb ce h0 h1 (o := o) (by omega)
    rw [hB, hr, hE] at this; exact this
  · have q1 := col_norm ca cb ce h0 h1 hu'.1.2 hu'.2.1.2 hu'.2.2.1.2 hu'.2.2.2
    have q2 := col_norm ca cb ce h0 h1 hv'.1.2 hv'.2.1.2 hv'.2.2.1.2 hv'.2.2.2
    rw [hr, hE, u1, u2] at q1; rw [hr, hE, v1, v2] at q2
    rw [q1, q2, u1, v1]; exact p2

/-- **Exceptional pairs** -/
theorem table_bad (h : Dist a b e) (hc : ∀ i, 0 < c i) (h0 : 0 < s) (h1 : s < ∑ i, c i) {u v : Fin 3 → ℕ} (hu : u ∈ Ly c s) (hv : v ∈ Ly c s)
    (k : Table a b e (cap c s) (rk c s) (fun i => u i - lo c s i) (fun i => v i - lo c s i)) :
    (lay c s).SmallFactorStar (List.ofFn u) (List.ofFn v) := by
  have h' : Dist b a e := ⟨h.jl.symm, h.lk, h.jk⟩
  have ne_of : u b - lo c s b ≠ v b - lo c s b → u ≠ v := fun q q' => q (by rw [q'])
  have st_of : ((u a - lo c s a + 2 ≤ v a - lo c s a ∨ v a - lo c s a + 2 ≤ u a - lo c s a) ∨
      (u b - lo c s b + 2 ≤ v b - lo c s b ∨ v b - lo c s b + 2 ≤ u b - lo c s b) ∨
      (u e - lo c s e + 2 ≤ v e - lo c s e ∨ v e - lo c s e + 2 ≤ u e - lo c s e)) → ¬ St u v := fun q q' => by
    have := st_num h q'; omega
  unfold Table Is at k
  simp only at k
  rcases k with ⟨⟨c1, c2, c3⟩, ⟨k0, ⟨u1, u2, u3⟩, v1, v2, v3⟩ | ⟨k0, ⟨u1, u2, u3⟩, v1, v2, v3⟩⟩ | ⟨⟨c1, c2, c3⟩, k0, ⟨u1, u2, u3⟩, v1, v2, v3⟩ |
    ⟨⟨c1, c2, c3⟩, ⟨k0, ⟨u1, u2, u3⟩, v1, v2, v3⟩ | ⟨k0, ⟨u1, u2, u3⟩, v1, v2, v3⟩⟩ | ⟨⟨c1, c2, c3⟩, ⟨k0, ⟨u1, u2, u3⟩, v1, v2, v3⟩ | ⟨k0, ⟨u1, u2, u3⟩, v1, v2, v3⟩⟩
  · exact small_norm h hc h0 h1 hu hv (ne_of (by omega)) (st_of (by omega)) c1 c2 c3 k0 u1 u2 v1 v2
      (lit { template := .triangle6, orientation := .original, profile := [3, 2, 1], first := ⟨0, 0⟩, second := ⟨1, 1⟩ } (by decide)) (by decide) (by decide)
  · exact small_norm h hc h0 h1 hu hv (ne_of (by omega)) (st_of (by omega)) c1 c2 c3 k0 u1 u2 v1 v2
      (lit { template := .triangle6, orientation := .reversed, profile := [1, 2, 3], first := ⟨1, 0⟩, second := ⟨2, 2⟩ } (by decide)) (by decide) (by decide)
  · exact small_norm h' hc h0 h1 hu hv (ne_of (by omega)) (st_of (by omega)) c2 c1 c3 k0 u2 u1 v2 v1
      (lit { template := .parallelogram9, orientation := .palindromic, profile := [3, 3, 3], first := ⟨0, 1⟩, second := ⟨1, 0⟩ } (by decide)) (by decide) (by decide)
  · exact small_norm h hc h0 h1 hu hv (ne_of (by omega)) (st_of (by omega)) c1 c2 c3 k0 u1 u2 v1 v2
      (lit { template := .trapezoid9, orientation := .original, profile := [4, 3, 2], first := ⟨1, 0⟩, second := ⟨1, 2⟩ } (by decide)) (by decide) (by decide)
  · exact small_norm h hc h0 h1 hu hv (ne_of (by omega)) (st_of (by omega)) c1 c2 c3 k0 u1 u2 v1 v2
      (lit { template := .trapezoid9, orientation := .reversed, profile := [2, 3, 4], first := ⟨1, 0⟩, second := ⟨1, 2⟩ } (by decide)) (by decide) (by decide)
  · exact small_norm h hc h0 h1 hu hv (ne_of (by omega)) (st_of (by omega)) c1 c2 c3 k0 u1 u2 v1 v2
      (lit { template := .triangle10, orientation := .original, profile := [4, 3, 2, 1], first := ⟨1, 0⟩, second := ⟨1, 2⟩ } (by decide)) (by decide) (by decide)
  · exact small_norm h hc h0 h1 hu hv (ne_of (by omega)) (st_of (by omega)) c1 c2 c3 k0 u1 u2 v1 v2
      (lit { template := .triangle10, orientation := .reversed, profile := [1, 2, 3, 4], first := ⟨2, 0⟩, second := ⟨2, 2⟩ } (by decide)) (by decide) (by decide)

/-- **Theorem 1.3 of Paper-compositions (three bins)**, with the definitions and the statement of `PaperNumbering.lean`: if `d = 3` and `s` is
proper, two different vertices are the ends of a Hamilton path if and only if they do not form a blocked pair. -/
theorem theorem_1_3 (layer : BoundedCompositionLayer) (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hthree : layer.dimension = 3) (left right : BoundedCompositionLayer.Vertex) (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) : layer.HasSpanningPath left right ↔ ¬ layer.BadStar left right := by
  constructor
  · exact fun hp hb => badStarNecessity layer left right hpositive hproper hthree hne hb hp
  intro hb
  obtain ⟨c, e⟩ := lay_all layer hthree
  generalize layer.rank = s at e
  subst e
  obtain ⟨u, hu, rfl⟩ := lay_word hleft; obtain ⟨v, hv, rfl⟩ := lay_word hright
  have hc : ∀ i, 0 < c i := fun i => by
    have := hpositive ⟨i, by simp [lay, BoundedCompositionLayer.dimension]⟩; rwa [lay_cap] at this
  have h0 : 0 < s := hproper.1
  have h1 : s < ∑ i, c i := by have : s < (List.ofFn c).sum := hproper.2; rwa [List.sum_ofFn] at this
  have huv : u ≠ v := fun k => hne (by rw [k])
  rw [lay_path hu hv, three_bins hc h0 h1 hu hv huv]
  rintro (k | ⟨a, b, e, h, k | k⟩)
  · exact hb (Or.inl (corridor_bad hu hv huv k))
  · exact hb (Or.inr (table_bad h hc h0 h1 hu hv k))
  · exact hb (Or.inr (small_symm (table_bad h hc h0 h1 hv hu k)))

/-- info: 'ThreeBins.theorem_1_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms theorem_1_3

end ThreeBins
