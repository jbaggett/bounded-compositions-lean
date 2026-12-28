/-
Copyright (c) 2026 Jeffrey S. Baggett. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeffrey S. Baggett
-/
import BrualdiLean.RealizationGraph.TraversalT2.PlanarE211WitnessCore

set_option autoImplicit false

namespace BrualdiInterchange.TraversalT2

namespace BoundedCompositionLayer

/-- The full canonical E211 witness, dispatching LL/LH/HL and eliminating
the Bad* HH case. -/
theorem witness_E211_view012
    (layer : BoundedCompositionLayer) (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hne : source ≠ target) (hbad : ¬ layer.BadStar source target)
    (htemplate : IsE211CornerTemplate layer .view012 source target) :
    layer.SelectedCutWitness source target := by
  have hlayerView012 : layer.permute .view012 = layer := by
    rcases layer with ⟨capacities, rank⟩
    change capacities.length = 3 at hdimension
    rcases List.length_eq_three.mp hdimension with ⟨a, b, c, rfl⟩
    rfl
  have hsourceView012 : OrderedPlanarView.view012.permuteWord source = source := by
    have hlength := (layer.isVertex_length source hsource).trans hdimension
    rcases List.length_eq_three.mp hlength with ⟨x, y, z, rfl⟩
    rfl
  have htargetView012 : OrderedPlanarView.view012.permuteWord target = target := by
    have hlength := (layer.isVertex_length target htarget).trans hdimension
    rcases List.length_eq_three.mp hlength with ⟨x, y, z, rfl⟩
    rfl
  have hsecondExtremes :
      layer.coordinate target 1 = layer.t0 1 ∨
        layer.coordinate source 1 = layer.t1 1 := by
    simpa [hlayerView012, hsourceView012, htargetView012] using
      htemplate.2.2.2.1
  have hthirdExtremes :
      layer.coordinate target 2 = layer.t0 2 ∨
        layer.coordinate source 2 = layer.t1 2 := by
    simpa [hlayerView012, hsourceView012, htargetView012] using
      htemplate.2.2.2.2
  by_cases hsecondLower : layer.coordinate target 1 = layer.t0 1
  · by_cases hthirdLower : layer.coordinate target 2 = layer.t0 2
    · exact witness_E211_view012_lower_lower layer source target hpositive
        hproper hdimension hsource htarget hne hbad htemplate hsecondLower
        hthirdLower
    · have hthirdUpper : layer.coordinate source 2 = layer.t1 2 :=
        hthirdExtremes.resolve_left hthirdLower
      exact witness_E211_view012_lower_upper layer source target hpositive
        hproper hdimension hsource htarget hne hbad htemplate hsecondLower
        hthirdUpper hthirdLower
  · have hsecondUpper : layer.coordinate source 1 = layer.t1 1 :=
      hsecondExtremes.resolve_left hsecondLower
    by_cases hthirdLower : layer.coordinate target 2 = layer.t0 2
    · let displayed := layer.permute .view021
      let displayedSource := OrderedPlanarView.view021.permuteWord source
      let displayedTarget := OrderedPlanarView.view021.permuteWord target
      have hsourceDisplayed : displayed.IsVertex displayedSource :=
        isVertex_permuteWord layer .view021 source hdimension hsource
      have htargetDisplayed : displayed.IsVertex displayedTarget :=
        isVertex_permuteWord layer .view021 target hdimension htarget
      have hneDisplayed : displayedSource ≠ displayedTarget := by
        intro hequal
        apply hne
        have := congrArg OrderedPlanarView.view021.restoreWord hequal
        simpa [displayedSource, displayedTarget,
          OrderedPlanarView.view021.restoreWord_permuteWord source
            ((layer.isVertex_length source hsource).trans hdimension),
          OrderedPlanarView.view021.restoreWord_permuteWord target
            ((layer.isVertex_length target htarget).trans hdimension)] using this
      have hbadDisplayed : ¬ displayed.BadStar displayedSource displayedTarget := by
        intro hstar
        apply hbad
        exact (badStar_permuteWord_iff layer .view021 source target hdimension
          hsource htarget).1 hstar
      have htemplateView021 : IsE211CornerTemplate layer .view021
          source target :=
        (isE211CornerTemplate_view021_iff_view012 layer source target hdimension
          hsource htarget).2 htemplate
      have htemplateDisplayed : IsE211CornerTemplate displayed .view012
          displayedSource displayedTarget :=
        (isE211CornerTemplate_permute_to_view012 layer .view021 source target
          hdimension hsource htarget).1 htemplateView021
      have hside := e211_view021_side_transport layer source target hdimension
        hsource htarget
      have hsecondLowerDisplayed : displayed.coordinate displayedTarget 1 =
          displayed.t0 1 := hside.1.2 hthirdLower
      have hthirdUpperDisplayed : displayed.coordinate displayedSource 2 =
          displayed.t1 2 := hside.2.1.2 hsecondUpper
      have hthirdNotLowerDisplayed : displayed.coordinate displayedTarget 2 ≠
          displayed.t0 2 := by
        intro hdisplayedLower
        exact hsecondLower (hside.2.2.1 hdisplayedLower)
      have hwitness := witness_E211_view012_lower_upper displayed
        displayedSource displayedTarget
        (permute_positiveCapacities layer .view021 hdimension hpositive)
        (permute_properRank layer .view021 hdimension hproper)
        (by simp [displayed]) hsourceDisplayed htargetDisplayed hneDisplayed
        hbadDisplayed htemplateDisplayed hsecondLowerDisplayed
        hthirdUpperDisplayed hthirdNotLowerDisplayed
      exact selectedCutWitness_of_permute layer .view021 source target hdimension
        hsource htarget hwitness
    · have hthirdUpper : layer.coordinate source 2 = layer.t1 2 :=
        hthirdExtremes.resolve_left hthirdLower
      exfalso
      exact hbad (e211_badStar_of_view012_strict_upper_upper layer source target
        hpositive hproper hdimension hsource htarget htemplate hsecondUpper
        hsecondLower hthirdUpper hthirdLower)

/-- The full E211 witness in an arbitrary displayed coordinate view. -/
theorem witness_E211
    (layer : BoundedCompositionLayer) (view : OrderedPlanarView)
    (source target : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hsource : layer.IsVertex source) (htarget : layer.IsVertex target)
    (hne : source ≠ target) (hbad : ¬ layer.BadStar source target)
    (htemplate : IsE211CornerTemplate layer view source target) :
    layer.SelectedCutWitness source target := by
  let displayed := layer.permute view
  let displayedSource := view.permuteWord source
  let displayedTarget := view.permuteWord target
  have hsourceDisplayed : displayed.IsVertex displayedSource :=
    isVertex_permuteWord layer view source hdimension hsource
  have htargetDisplayed : displayed.IsVertex displayedTarget :=
    isVertex_permuteWord layer view target hdimension htarget
  have hneDisplayed : displayedSource ≠ displayedTarget := by
    intro hequal
    apply hne
    have := congrArg view.restoreWord hequal
    simpa [displayedSource, displayedTarget,
      view.restoreWord_permuteWord source
        ((layer.isVertex_length source hsource).trans hdimension),
      view.restoreWord_permuteWord target
        ((layer.isVertex_length target htarget).trans hdimension)] using this
  have hbadDisplayed : ¬ displayed.BadStar displayedSource displayedTarget := by
    intro hstar
    apply hbad
    exact (badStar_permuteWord_iff layer view source target hdimension
      hsource htarget).1 hstar
  have htemplateDisplayed : IsE211CornerTemplate displayed .view012
      displayedSource displayedTarget :=
    (isE211CornerTemplate_permute_to_view012 layer view source target
      hdimension hsource htarget).1 htemplate
  have hwitness := witness_E211_view012 displayed displayedSource displayedTarget
    (permute_positiveCapacities layer view hdimension hpositive)
    (permute_properRank layer view hdimension hproper) (by simp [displayed])
    hsourceDisplayed htargetDisplayed hneDisplayed hbadDisplayed
    htemplateDisplayed
  exact selectedCutWitness_of_permute layer view source target hdimension
    hsource htarget hwitness

/-- The corner branch of planar selection.  The extremal-template
classification supplies one of the three named witnesses, possibly with the
terminal orientation reversed. -/
theorem selection_corner
    (layer : BoundedCompositionLayer) (left right : Vertex)
    (hpositive : layer.PositiveCapacities)
    (hproper : layer.ProperRank)
    (hdimension : layer.dimension = 3)
    (hleft : layer.IsVertex left) (hright : layer.IsVertex right)
    (hne : left ≠ right) (hbad : ¬ layer.BadStar left right)
    (hcorner : ¬ layer.HasBothProperCut) :
    layer.SelectedCutWitness left right := by
  rcases corner_extremal_template_classification layer left right hpositive
      hproper hdimension hleft hright hne hbad hcorner with
    ⟨view, hE11 | hE11rev | hE22 | hE22rev | hE211 | hE211rev⟩
  · exact witness_E11 layer view left right hpositive hproper hdimension
      hleft hright hne hbad hE11
  · exact selectedCutWitness_swap layer right left
      (witness_E11 layer view right left hpositive hproper hdimension hright
        hleft hne.symm (e11_not_badStar_swap layer left right hbad) hE11rev)
  · exact witness_E22 layer view left right hpositive hproper hdimension
      hleft hright hne hbad hE22
  · exact selectedCutWitness_swap layer right left
      (witness_E22 layer view right left hpositive hproper hdimension hright
        hleft hne.symm (e11_not_badStar_swap layer left right hbad) hE22rev)
  · exact witness_E211 layer view left right hpositive hproper hdimension
      hleft hright hne hbad hE211
  · exact selectedCutWitness_swap layer right left
      (witness_E211 layer view right left hpositive hproper hdimension hright
        hleft hne.symm (e11_not_badStar_swap layer left right hbad) hE211rev)

end BoundedCompositionLayer

end BrualdiInterchange.TraversalT2
