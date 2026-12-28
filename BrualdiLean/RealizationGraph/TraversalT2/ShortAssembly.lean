/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.ShortFourDimensional
import BrualdiLean.RealizationGraph.TraversalT2.LayerMoves

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2.BoundedCompositionLayer

theorem short_singleton_path (layer : BoundedCompositionLayer) (u v : Vertex)
    (hu : layer.IsVertex u) (hv : layer.IsVertex v) (hs : layer.IsSingleton) :
    layer.HasSpanningPath u v :=
  ⟨[u], spanningPathOrder_of_singleton layer u v hu hv hs
    (eq_of_isSingleton_of_isVertex layer u v hs hu hv)⟩

theorem short_smaller_path (parent : BoundedCompositionLayer)
    (ih : SmallerFourDimensionalFEAS parent) (half : BoundedCompositionLayer)
    (hpos : half.PositiveCapacities) (hdim : half.dimension = 4)
    (hlen : half.vertices.length < parent.vertices.length) (u v : Vertex)
    (hu : half.IsVertex u) (hv : half.IsVertex v) (hchoice : half.IsSingleton ∨ u ≠ v) :
    half.HasSpanningPath u v := by
  rcases hchoice with hs | hne
  · exact short_singleton_path half u v hu hv hs
  · have hproper := properRank_of_not_isSingleton_of_isVertex half u hu
      (fun hs => hne (eq_of_isSingleton_of_isVertex half u v hs hu hv))
    exact ih half u v hpos hproper hdim hlen hu hv hne

theorem short_translate_ne {layer : BoundedCompositionLayer} (cut : LayerCut layer)
    (u v : Vertex) (hu : cut.OnUpperSide u) (hv : cut.OnUpperSide v) (hne : u ≠ v) :
    cut.translateUpper u ≠ cut.translateUpper v := by
  intro he
  apply hne
  have h := congrArg cut.liftUpper he
  simpa only [cut.liftUpper_translateUpper u (layer.isVertex_length u hu.1) hu.2,
    cut.liftUpper_translateUpper v (layer.isVertex_length v hv.1) hv.2] using h

theorem short_two_ends_zero (hthree : ThreeBinTwoEndsStatement)
    (layer : BoundedCompositionLayer) (hdim : layer.dimension = 4) (i : Fin 4)
    (hzero : layer.capacity i = 0)
    (hpos : ∀ j : Fin 3, 0 < layer.capacity (i.succAbove j))
    (hproper : layer.ProperRank) (u : Vertex) (hu : layer.IsVertex u) :
    ∃ p q, p ≠ q ∧ p ≠ u ∧ q ≠ u ∧
      layer.HasSpanningPath u p ∧ layer.HasSpanningPath u q := by
  let iso := deleteZeroCoordinateGraphIso layer hdim i hzero
  obtain ⟨p, q, hpq, hpu, hqu, hp, hq⟩ := hthree _ (iso.map u)
    (deleteCoordinateLayer_positiveCapacities layer hdim i hpos)
    (deleteCoordinateLayer_properRank layer hdim i hzero hproper)
    (deleteCoordinateLayer_dimension layer hdim i) (iso.map_vertex u hu)
  have hpv : (deleteCoordinateLayer layer hdim i).IsVertex p := hp.choose_spec.2.1
  have hqv : (deleteCoordinateLayer layer hdim i).IsVertex q := hq.choose_spec.2.1
  refine ⟨iso.inv p, iso.inv q, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have he' := congrArg iso.map he
    exact hpq (by simpa only [iso.right_inv p hpv, iso.right_inv q hqv] using he')
  · intro he
    apply hpu
    have he' := congrArg iso.map he
    simpa only [iso.right_inv p hpv] using he'
  · intro he
    apply hqu
    have he' := congrArg iso.map he
    simpa only [iso.right_inv q hqv] using he'
  · simpa only [LayerGraphIso.symm, iso.left_inv u hu] using iso.symm.hasSpanningPath _ _ hp
  · simpa only [LayerGraphIso.symm, iso.left_inv u hu] using iso.symm.hasSpanningPath _ _ hq

/-- Interior cuts use only the four-dimensional induction hypothesis. -/
theorem short_interior_assembly (layer : BoundedCompositionLayer)
    (hpos : layer.PositiveCapacities) (hdim : layer.dimension = 4)
    (ih : SmallerFourDimensionalFEAS layer) (cut : LayerCut layer)
    (hlo : 0 < cut.cut) (hhi : cut.cut + 1 < layer.capacity cut.coordinate)
    (u v : Vertex) (hsep : cut.Separates u v) : layer.HasSpanningPath u v := by
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_crossingEdge_avoiding_equalities layer hdim
    hpos cut (by omega) u v hsep
  have hlen := cut.half_vertices_length_lt_of_separates u v hsep
  have hpu : cut.lowerLayer.IsVertex u := cut.lowerLayer_isVertex_of_onLowerSide u hsep.1
  have hpp : cut.lowerLayer.IsVertex p :=
    cut.lowerLayer_isVertex_of_onLowerSide p ⟨hpq.1.1, by rw [hpq.2.1]⟩
  have hpq' : cut.upperLayer.IsVertex (cut.translateUpper q) :=
    cut.upperLayer_isVertex_translateUpper q ⟨hpq.1.2.1, by rw [hpq.2.2]; omega⟩
  have hpv : cut.upperLayer.IsVertex (cut.translateUpper v) :=
    cut.upperLayer_isVertex_translateUpper v hsep.2
  obtain ⟨lower, hlower⟩ := short_smaller_path layer ih cut.lowerLayer
    (lowerLayer_positiveCapacities_of_cut_pos layer cut hpos hlo)
    (cut.lowerLayer_dimension.trans hdim) hlen.1 u p hpu hpp (hp.imp id Ne.symm)
  obtain ⟨upper, hupper⟩ := short_smaller_path layer ih cut.upperLayer
    (upperLayer_positiveCapacities_of_cut_not_boundary layer cut hpos hhi)
    (cut.upperLayer_dimension.trans hdim) hlen.2 _ _ hpq' hpv hq
  exact ⟨_, planarHalfPathGlue layer cut u v p q lower upper hsep hpq hlower hupper⟩

/-- A bottom cut of capacity at least two has just one three-dimensional half. -/
theorem short_bottom_assembly (hthree : ThreeBinTwoEndsStatement)
    (layer : BoundedCompositionLayer) (hpos : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdim : layer.dimension = 4)
    (ih : SmallerFourDimensionalFEAS layer) (cut : LayerCut layer)
    (hzero : cut.cut = 0) (hcap : 2 ≤ layer.capacity cut.coordinate)
    (u v : Vertex) (hsep : cut.Separates u v) : layer.HasSpanningPath u v := by
  have hlen := cut.half_vertices_length_lt_of_separates u v hsep
  have hu : cut.lowerLayer.IsVertex u := cut.lowerLayer_isVertex_of_onLowerSide u hsep.1
  have hv : cut.upperLayer.IsVertex (cut.translateUpper v) :=
    cut.upperLayer_isVertex_translateUpper v hsep.2
  have hupperPos := upperLayer_positiveCapacities_of_cut_not_boundary layer cut hpos (by omega)
  have witness : ∃ p q, cut.CrossingEdge p q ∧ cut.lowerLayer.HasSpanningPath u p ∧
      (cut.upperLayer.IsSingleton ∨ cut.translateUpper q ≠ cut.translateUpper v) := by
    by_cases hs : cut.lowerLayer.IsSingleton
    · obtain ⟨p, q, hpq, _, hq⟩ := exists_crossingEdge_avoiding_equalities layer hdim
        hpos cut (by omega) u v hsep
      have hp := cut.lowerLayer_isVertex_of_onLowerSide p ⟨hpq.1.1, by rw [hpq.2.1]⟩
      exact ⟨p, q, hpq, short_singleton_path _ _ _ hu hp hs, hq⟩
    · let i : Fin 4 := ⟨cut.coordinate, by rw [← hdim]; exact cut.coordinate_lt_dimension⟩
      have hhalfDim := cut.lowerLayer_dimension.trans hdim
      have hhalfZero : cut.lowerLayer.capacity i = 0 := by
        change cut.lowerLayer.capacity cut.coordinate = 0
        rw [cut.lowerLayer_capacity_self, hzero]
      have haway : ∀ j : Fin 3, 0 < cut.lowerLayer.capacity (i.succAbove j) := by
        intro j
        rw [cut.lowerLayer_capacity_of_ne]
        · exact hpos ⟨(i.succAbove j).val, by rw [hdim]; exact (i.succAbove j).isLt⟩
        · exact fun he => Fin.succAbove_ne i j (Fin.ext he)
      obtain ⟨p1, p2, hpne, _, _, hp1, hp2⟩ := short_two_ends_zero hthree
        cut.lowerLayer hhalfDim i hhalfZero haway
        (properRank_of_not_isSingleton_of_isVertex _ u hu hs) u hu
      have vp1 : cut.lowerLayer.IsVertex p1 := hp1.choose_spec.2.1
      have vp2 : cut.lowerLayer.IsVertex p2 := hp2.choose_spec.2.1
      have pp1 := (cut.lowerLayer_isVertex_iff p1).mp vp1
      have pp2 := (cut.lowerLayer_isVertex_iff p2).mp vp2
      have zp1 : layer.coordinate p1 cut.coordinate = 0 := by have := pp1.2; omega
      have zp2 : layer.coordinate p2 cut.coordinate = 0 := by have := pp2.2; omega
      by_cases hrank : layer.rank = 1
      · obtain ⟨q, hq, hqi⟩ := exists_upper_neighbor layer cut.coordinate
          cut.coordinate_lt_dimension (by omega) (by omega) p1 pp1.1 zp1
        have hsingleton : cut.upperLayer.IsSingleton := by
          apply cut.upperLayer.isSingleton_of_rank_eq_zero
          change layer.rank - cut.cut - 1 = 0
          omega
        exact ⟨p1, q, ⟨hq, by omega, by omega⟩, hp1, Or.inl hsingleton⟩
      · obtain ⟨q1, q2, he1, he2, hq1, hq2, hqne⟩ := exists_distinct_upper_neighbors
          layer (by have := hproper.1; omega) cut.coordinate cut.coordinate_lt_dimension
          (by omega) p1 p2 pp1.1 pp2.1 zp1 zp2 hpne
        by_cases hq1v : q1 = v
        · have hq2v : q2 ≠ v := fun he => hqne (hq1v.trans he.symm)
          exact ⟨p2, q2, ⟨he2, by omega, by omega⟩, hp2,
            Or.inr (short_translate_ne cut q2 v ⟨he2.2.1, by omega⟩ hsep.2 hq2v)⟩
        · exact ⟨p1, q1, ⟨he1, by omega, by omega⟩, hp1,
            Or.inr (short_translate_ne cut q1 v ⟨he1.2.1, by omega⟩ hsep.2 hq1v)⟩
  obtain ⟨p, q, hpq, ⟨lower, hlower⟩, hchoice⟩ := witness
  have hqv := cut.upperLayer_isVertex_translateUpper q
    ⟨hpq.1.2.1, by rw [hpq.2.2]; omega⟩
  obtain ⟨upper, hupper⟩ := short_smaller_path layer ih cut.upperLayer hupperPos
    (cut.upperLayer_dimension.trans hdim) hlen.2 _ _ hqv hv hchoice
  exact ⟨_, planarHalfPathGlue layer cut u v p q lower upper hsep hpq hlower hupper⟩

/-- Prefer an interior separating cut; reflect a remaining top boundary to the bottom. -/
theorem short_oriented_assembly (hthree : ThreeBinTwoEndsStatement)
    (layer : BoundedCompositionLayer) (hpos : layer.PositiveCapacities)
    (hproper : layer.ProperRank) (hdim : layer.dimension = 4)
    (ih : SmallerFourDimensionalFEAS layer) (i : Nat) (hi : i < layer.dimension)
    (hcap : 2 ≤ layer.capacity i) (u v : Vertex) (hu : layer.IsVertex u)
    (hv : layer.IsVertex v) (huv : layer.coordinate u i < layer.coordinate v i) :
    layer.HasSpanningPath u v := by
  have hvbound := layer.coordinate_le_capacity_of_isVertex v ⟨i, hi⟩ hv
  simp only [Fin.val_mk] at hvbound
  by_cases hinterior : ∃ c : Nat, layer.coordinate u i ≤ c ∧
      c < layer.coordinate v i ∧ 0 < c ∧ c + 1 < layer.capacity i
  · obtain ⟨c, huc, hcv, hc0, hca⟩ := hinterior
    let cut : LayerCut layer := ⟨i, hi, c, by omega⟩
    exact short_interior_assembly layer hpos hdim ih cut hc0 hca u v ⟨⟨hu, huc⟩, hv, hcv⟩
  · by_cases hzero : layer.coordinate u i = 0
    · let cut : LayerCut layer := ⟨i, hi, 0, by omega⟩
      exact short_bottom_assembly hthree layer hpos hproper hdim ih cut rfl hcap u v
        ⟨⟨hu, by change layer.coordinate u i ≤ 0; omega⟩, hv,
          by change 0 < layer.coordinate v i; omega⟩
    · have htop : layer.coordinate u i + 1 = layer.capacity i := by
        by_contra hne
        apply hinterior
        exact ⟨layer.coordinate u i, le_rfl, huv, by omega, by omega⟩
      have hvtop : layer.coordinate v i = layer.capacity i := by omega
      let iso := complementGraphIso layer hproper.2.le
      have ih' : SmallerFourDimensionalFEAS layer.globalComplement := by
        intro smaller l r hsp hsr hsd hlen hsl hsr' hsne
        apply ih smaller l r hsp hsr hsd _ hsl hsr' hsne
        rw [iso.vertices_length]
        exact hlen
      let cut : LayerCut layer.globalComplement := ⟨i, hi, 0, by exact lt_of_lt_of_le (by decide) hcap⟩
      have hcv : layer.globalComplement.coordinate (layer.complementWord v) i = 0 := by
        rw [coordinate_complementWord_anyDim layer v i (layer.isVertex_length v hv), hvtop]
        omega
      have hcu : layer.globalComplement.coordinate (layer.complementWord u) i = 1 := by
        rw [coordinate_complementWord_anyDim layer u i (layer.isVertex_length u hu)]
        omega
      have hp := short_bottom_assembly hthree layer.globalComplement
        (layer.globalComplement_positiveCapacities hpos)
        (layer.globalComplement_properRank hproper) hdim ih' cut rfl hcap
        (iso.map v) (iso.map u)
        ⟨⟨iso.map_vertex v hv, by exact le_of_eq hcv⟩, iso.map_vertex u hu,
          by change 0 < layer.globalComplement.coordinate (layer.complementWord u) i; omega⟩
      have hp' := iso.symm.hasSpanningPath _ _ hp
      have hp'' : layer.HasSpanningPath v u := by
        simpa only [LayerGraphIso.symm, iso.left_inv v hv, iso.left_inv u hu] using hp'
      obtain ⟨order, horder⟩ := hp''
      exact ⟨order.reverse, spanningPathOrder_reverse horder⟩

/-- Strong induction on the number of vertices, using only the two stated short inputs. -/
theorem shortFourDimensionalAssembly : ShortFourDimensionalAssemblyStatement := by
  intro hthree hunit layer
  generalize hlength : layer.vertices.length = length
  induction length using Nat.strong_induction_on generalizing layer with
  | h length lengthIH =>
      intro left right hpositive hproper hdimension hleft hright hne
      have ih : SmallerFourDimensionalFEAS layer := by
        intro smaller l r hpos hrank hdim hlen hl hr hneq
        exact lengthIH smaller.vertices.length (by omega) smaller rfl
          l r hpos hrank hdim hl hr hneq
      by_cases hall : ∀ k : Nat, k < layer.dimension →
          layer.coordinate left k ≠ layer.coordinate right k → layer.capacity k = 1
      · exact hunit layer left right hpositive hproper hdimension hleft hright hne hall
      · push Not at hall
        obtain ⟨k, hk, hdiff, hnotone⟩ := hall
        have hcap : 2 ≤ layer.capacity k := by
          have := hpositive ⟨k, hk⟩
          change 0 < layer.capacity k at this
          omega
        by_cases hlt : layer.coordinate left k < layer.coordinate right k
        · exact short_oriented_assembly hthree layer hpositive hproper hdimension ih
            k hk hcap left right hleft hright hlt
        · obtain ⟨order, horder⟩ := short_oriented_assembly hthree layer hpositive hproper
            hdimension ih k hk hcap right left hright hleft (by omega)
          exact ⟨order.reverse, spanningPathOrder_reverse horder⟩

end BrualdiInterchange.TraversalT2.BoundedCompositionLayer
