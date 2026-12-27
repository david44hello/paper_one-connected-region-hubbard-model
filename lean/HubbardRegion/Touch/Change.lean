-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Glue

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

open Variation
variable {i : Fin j} {y : Spinor} {τ b : X → ℝ} {dτ db : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

structure Change (D : Geometry d X) (r : ℝ) (F G : Field d X j) : Prop where
  sobolev : SobolevTuple D G
  rank : RankOne D G
  outside : ∀ z ∉ localBall D 0 r, Matches G F z z

lemma Change.finite [TopologicalSpace X] [OpensMeasurableSpace X]
    (hd : Atlas D R) (hf : Competitor D F) (h : Change D r F G) : D.vol (phase G) ≠ ⊤ := by
  obtain ⟨_,hu,_⟩ := hd.around 0
  have hs : phase G ⊆ phase F ∪ localBall D 0 r := by
    intro x hx
    by_cases hz : x ∈ localBall D 0 r
    · exact Or.inr hz
    · exact Or.inl (by simpa only [phase,Set.mem_ofPred_eq,density,(h.outside x hz).1] using hx)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.2.1,(hu.locallyFinite 0 r).ne⟩)
    ((measure_mono hs).trans (measure_union_le _ _))

lemma make_change [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
    [IsLocallyFiniteMeasure D.vol] (hd : Atlas D R) (hr : 0 < r) (hr' : r ≤ R)
    (hf : Admissible D F) (hp : InteriorTest (unitBall d) φ)
    (hφ : ∀ x, bump x = 0 ∨ φ x = 1) (hy : Along χ y) (i : Fin j) :
    ∃ G, Change D r F G ∧ ∀ x ∈ unitBall d,
      Matches (blowUp D G 0 r) (edit (blowUp D F 0 r) χ i y φ) x x := by
  obtain ⟨τ,dτ,hτ⟩ := patch_of_test hd hr hr' hp
  have hh := bump_test d
  have hb' : InteriorTest (unitBall d) bump :=
    ⟨hh.1,hh.2.1,hh.2.2.trans (Metric.ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1))⟩
  obtain ⟨b,db,hb⟩ := patch_of_test hd hr hr' hb'
  refine ⟨modify F χ i (r • y) τ dτ b db,⟨?_,?_,fun _ hx => patch_away hτ hb hx⟩,
    patch_at hτ hb hr F χ i y⟩
  · exact plus_h1 (plus_h1 hf.1 (hτ.toMultiplier.mul hd (transform_h1 _ hf.1)))
      (spike_h1 hd hb.toMultiplier _ _)
  · exact hf.2.2.mono fun z hz => line_modify hz (hy.smul r) (patch_inside hτ hb hr hφ z)

end Touch

end HubbardRegion
