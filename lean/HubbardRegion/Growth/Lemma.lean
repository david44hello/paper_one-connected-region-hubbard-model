-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Growth.Linear
public import HubbardRegion.Growth.Trim
public import HubbardRegion.Growth.Bump
public import HubbardRegion.Variation.Lemma

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Growth
open Ortho Closure Variation
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {x : X}

variable [TopologicalSpace X] [OpensMeasurableSpace X] [T2Space X]
  {R r : ℝ} {p : Space d}

lemma Atlas.cutoffs (h : Atlas D R) (j : ℕ) : Cutoffs D j R := by
  obtain ⟨K,hK,hb⟩ := ball_bump d
  refine ⟨volume.real (Metric.ball (0 : Space d) 1),2*K,?_,by positivity,fun p r hr hr' =>
    ⟨(h.ball_volume p hr hr').le,fun F hf => ?_⟩⟩
  · exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
      measure_ball_lt_top.ne
  obtain ⟨f,hs,hc,ht,hf₀,hin,hd⟩ := hb p r hr
  obtain ⟨σ,hσ,hmem,hs',hd'⟩ := h.descend hr' hs hc ht
  rw [mul_div_assoc]
  refine trim_of_bump (a := f ∘ σ)
    (da := fun k y => fderiv ℝ f (σ y) (axis (d := d) k)) h
    (fun x => hf₀ _) hs' ?_ (fun k x => hd _ _) ?_ ?_ hf
  · intro k x
    exact congrArg (fun A : Space d →L[ℝ] ℝ => A (axis (d := d) k)) (hd' x).symm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨U,hU,hsub⟩ := h.around p
    have hx' : x ∈ Metric.ball p r := Metric.ball_subset_ball (half_le_self hr.le) hx
    have hB := (Metric.ball_subset_ball hr').trans hsub
    have he := hU.inj (hB (hmem _ (Set.mem_image_of_mem _ hx'))) (hB hx') (hσ _)
    simp only [Function.comp_apply,he,hin x hx]
  · intro y hy
    exact image_eq_zero_of_notMem_tsupport (f := f) (x := σ y) (fun hx => hy ⟨_,ht hx,hσ _⟩)

end Growth

open Variation Growth

/-- Lemma 2.3 for all domains, as a consequence of the preceding mean estimate. -/
theorem lemma_2_3_of_2_2 (d : Dim) (j : ℕ) (hj : 1 ≤ j)
    (hw : SubharmonicEstimate (whole d) j (wholeOrBox d j) (boxCost d j 1) 1)
    (ht : ∀ l, SubharmonicEstimate (periodic d l) j (Minimizes (periodic d l))
      (cost (periodic d l) j) (min 1 (l.val/4))) :
    RegularityEstimates d j := by
  let : NeZero j := ⟨by omega⟩
  refine ⟨⟨hw,linear_growth (Density.euclidean d) one_pos (fun _ => inside_whole)
    ((whole_atlas d).cutoffs j) hw⟩,fun l => ⟨ht l,?_⟩⟩
  exact linear_growth (Density.flat d l) (lt_min one_pos (div_pos l.property (by norm_num)))
    (fun _ h => inside_of_min h le_rfl) ((torus_atlas d l).cutoffs j) (ht l)

/-- Combining Lemmas 2.2, 2.3, 2.4 and 2.5, with scalar calculus inputs visible. -/
theorem existence_of_calculus (d : Dim) (j : ℕ) (hj : 1 ≤ j)
    (hn : NormRule (whole d) j) (hp : ProductRule (whole d))
    (hm : WeakMean (whole d) j (boxCost d j 1) 1)
    (ht : ∀ l, NormRule (periodic d l) j ∧ ProductRule (periodic d l) ∧
      WeakMean (periodic d l) j (cost (periodic d l) j) (min 1 (l.val/4))) :
    Existence (whole d) j ∧ ∀ l, Existence (periodic d l) j := by
  obtain ⟨hw,ht'⟩ := lemma_2_2_of_calculus d j hj hn hp hm ht
  exact lemma_2_5_of_regularity d j hj (lemma_2_3_of_2_2 d j hj hw ht')

end HubbardRegion
