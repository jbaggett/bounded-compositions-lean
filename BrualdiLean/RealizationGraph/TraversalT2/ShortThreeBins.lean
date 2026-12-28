import BrualdiLean.TableCuts.CompositionsBridge
import BrualdiLean.RealizationGraph.TraversalT2.CycleTheorem

/-!
# Extreme rows and Hamilton cycles with three bins

In a layer the first and last rows need not have indices zero and the capacity.
Restricting the row bounds to the values attained lets us apply `ThreeBins.bot`
and `ThreeBins.top` without changing any vertex.
-/

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

open NaturalCut ThreeBins

/-- **Lemma 3.2 (extreme rows).** Two distinct vertices in the first or last row
of any view of a proper three-bin graph are the ends of a Hamilton path. -/
theorem extremeRow_spanningPath (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hthree : layer.dimension = 3)
    {u v : Vertex} (hu : layer.IsVertex u) (hv : layer.IsVertex v) (hne : u ≠ v)
    (hrow : ∃ i < layer.dimension, layer.coordinate u i = layer.coordinate v i ∧
      ((∀ w, layer.IsVertex w → layer.coordinate u i ≤ layer.coordinate w i) ∨
       (∀ w, layer.IsVertex w → layer.coordinate w i ≤ layer.coordinate u i))) :
    layer.HasSpanningPath u v := by
  obtain ⟨c, he⟩ := lay_all layer hthree
  generalize layer.rank = s at he
  subst he
  obtain ⟨x, hx, rfl⟩ := lay_word hu
  obtain ⟨y, hy, rfl⟩ := lay_word hv
  rw [hthree] at hrow
  obtain ⟨i, hi, hxy, hext⟩ := hrow
  let a : Fin 3 := ⟨i, hi⟩
  obtain ⟨b, e, h⟩ : ∃ b e, Dist a b e :=
    ⟨a.succAbove 0, a.succAbove 1, Fin.ne_succAbove _ _, Fin.ne_succAbove _ _,
      Fin.succAbove_right_injective.ne zero_ne_one⟩
  have hc (j : Fin 3) : 0 < c j := by
    rw [← lay_cap (s := s) j (c := c)]
    exact hpositive ⟨j, by rw [hthree]; exact j.isLt⟩
  have hs : s < (List.ofFn c).sum := hproper.2
  rw [List.sum_ofFn, h.sum] at hs
  let t₀ := s - (c b + c e)
  let t₁ := min (c a) s
  have hlt : t₀ < t₁ := by
    have hs₀ : 0 < s := hproper.1
    have ha := hc a
    have hb := hc b
    omega
  have hbox : Ly c s = Q a b t₀ t₁ 0 (c b) 0 (c e) s := by
    ext z
    rw [Ly_Q h, mem_Q h, mem_Q h]
    omega
  -- The first column witnesses that every row in this interval occurs.
  have row (t : ℕ) (hl : t₀ ≤ t) (hr : t ≤ t₁) : ∃ z ∈ Ly c s, z a = t := by
    refine ⟨P a b s t (s - t - c e), ?_, (P_n h _ _).1⟩
    rw [hbox]
    exact P_mem h (by omega) (by omega)
  obtain ⟨p, hp, hpa⟩ := row t₀ le_rfl hlt.le
  obtain ⟨q, hq, hqa⟩ := row t₁ hlt.le le_rfl
  have coord (z : Fin 3 → ℕ) : (lay c s).coordinate (List.ofFn z) i = z a := lay_coord z a
  rw [coord, coord] at hxy
  have hne' : x ≠ y := fun heq => hne (congrArg List.ofFn heq)
  have hp' := lay_mem.mpr hp
  have hq' := lay_mem.mpr hq
  rw [lay_path hx hy, hbox]
  rw [hbox] at hx hy hp hq
  have bounds := ((mem_Q h).mp hx).1
  rcases hext with hmin | hmax
  · have hfirst := hmin _ hp'
    rw [coord, coord, hpa] at hfirst
    exact ThreeBins.bot h hx hy (le_antisymm hfirst bounds.1) (by omega) hne' ⟨q, hq, by omega⟩
  · have hlast := hmax _ hq'
    rw [coord, coord, hqa] at hlast
    exact ThreeBins.top h hx hy (le_antisymm bounds.2 hlast) (by omega) hne' ⟨p, hp, by omega⟩

/-- **Corollary 3.3.** Every proper three-bin graph has a Hamilton cycle.
Choose consecutive vertices of an extreme row and close the path of Lemma 3.2. -/
theorem threeBin_hamiltonCycle_short (layer : BoundedCompositionLayer)
    (hpositive : layer.PositiveCapacities) (hproper : layer.ProperRank)
    (hthree : layer.dimension = 3) : layer.HasHamiltonCycle := by
  obtain ⟨c, he⟩ := lay_all layer hthree
  generalize layer.rank = s at he
  subst he
  obtain ⟨a, _, hleast⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  obtain ⟨b, e, h⟩ : ∃ b e, Dist a b e :=
    ⟨a.succAbove 0, a.succAbove 1, Fin.ne_succAbove _ _, Fin.ne_succAbove _ _,
      Fin.succAbove_right_injective.ne zero_ne_one⟩
  have hc (j : Fin 3) : 0 < c j := by
    rw [← lay_cap (s := s) j (c := c)]
    exact hpositive ⟨j, by rw [hthree]; exact j.isLt⟩
  have hb := hc b
  have he' := hc e
  have hs₀ : 0 < s := hproper.1
  have hs : s < (List.ofFn c).sum := hproper.2
  rw [List.sum_ofFn, h.sum] at hs
  -- The first row has room for two columns if s < c b + c e.
  -- Otherwise c a < s, so the last row has room for two.
  have hsmall : c a < c b + c e := by
    have := hleast b (Finset.mem_univ b)
    omega
  obtain ⟨t, ht, hlow, hhigh⟩ :
      ∃ t, (t = 0 ∨ t = c a) ∧ t < s ∧ s < t + c b + c e := by
    by_cases hfirst : s < c b + c e
    · exact ⟨0, Or.inl rfl, hs₀, by omega⟩
    · exact ⟨c a, Or.inr rfl, by omega, hs⟩
  let l := s - t - c e
  let x := P a b s t l
  let y := P a b s t (l + 1)
  have hx : x ∈ Ly c s := by
    rw [Ly_Q h]
    exact P_mem h (by omega) (by omega)
  have hy : y ∈ Ly c s := by
    rw [Ly_Q h]
    exact P_mem h (by omega) (by omega)
  have hedge : (lay c s).Adjacent (List.ofFn x) (List.ofFn y) :=
    ⟨lay_mem.mpr hx, lay_mem.mpr hy, Or.inl (lay_transfer.mpr
      (P_st h (by omega) (by omega) (Or.inl ⟨rfl, Or.inl rfl⟩)))⟩
  have hxa : x a = t := (P_n h _ _).1
  have hya : y a = t := (P_n h _ _).1
  have hne : List.ofFn x ≠ List.ofFn y := by
    intro heq
    have heq' := congrFun (List.ofFn_injective heq) b
    change P a b s t l b = P a b s t (l + 1) b at heq'
    rw [(P_n h _ _).2.1, (P_n h _ _).2.1] at heq'
    omega
  have hpath : (lay c s).HasSpanningPath (List.ofFn x) (List.ofFn y) := by
    apply extremeRow_spanningPath _ hpositive hproper hthree hedge.1 hedge.2.1 hne
    refine ⟨a, by rw [hthree]; exact a.isLt, ?_, ?_⟩
    · rw [lay_coord, lay_coord, hxa, hya]
    · rcases ht with ht | ht
      · left
        intro w _
        rw [lay_coord, hxa, ht]
        exact Nat.zero_le _
      · right
        intro w hw
        obtain ⟨z, hz, rfl⟩ := lay_word hw
        rw [lay_coord, lay_coord, hxa, ht]
        exact (hz.1 a).2
  obtain ⟨order, horder⟩ := hpath
  refine ⟨_, _, order, hedge, horder, ?_⟩
  have hperm : order.Perm (lay c s).vertices :=
    (List.perm_ext_iff_of_nodup horder.2.2.2.2.1 (lay c s).vertices_nodup).mpr horder.2.2.2.2.2.2
  rw [hperm.length_eq]
  exact vertices_length_at_least_three _ hpositive hproper hthree.ge

/-- **Theorem 1.3** in the form used in Section 7. A pair is blocked if and
only if there is no Hamilton path between its vertices. -/
theorem planarCharacterization_short : PlanarCharacterizationStatement := by
  intro layer u v hpositive hproper hthree hu hv hne
  rw [ThreeBins.theorem_1_3 layer hpositive hproper hthree u v hu hv hne, not_not]

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
