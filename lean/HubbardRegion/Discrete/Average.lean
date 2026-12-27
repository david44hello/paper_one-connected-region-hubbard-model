-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Weak

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → Spinor}
  {f g : ℕ → X → Spinor} {B : Set X} {C : ℝ}

variable [AddCommGroup X] [MeasurableAdd₂ X] [μ.IsAddRightInvariant] {K : Set X}

def shift (u : X → Spinor) (y : X) (x : X) := u (x+y)
def shiftSize (μ : Measure X) (u : X → Spinor) (y : X) := lpNorm (shift u y - u) 2 μ

lemma shift_mem (hu : MemLp u 2 μ) (y : X) : MemLp (shift u y) 2 μ :=
  hu.comp_measurePreserving (measurePreserving_add_right μ y)

lemma shift_norm (hu : MemLp u 2 μ) (y : X) : lpNorm (shift u y) 2 μ = lpNorm u 2 μ := by
  simp only [← toReal_eLpNorm]
  exact congrArg ENNReal.toReal
    (eLpNorm_comp_measurePreserving hu.aestronglyMeasurable (measurePreserving_add_right μ y))

lemma shift_neg (hu : MemLp u 2 μ) (y : X) : shiftSize μ u (-y) = shiftSize μ u y := by
  have he : shift (shift u (-y) - u) y = u - shift u y := by
    funext x
    simp [shift]
  rw [shiftSize,← shift_norm ((shift_mem hu (-y)).sub hu) y,he,lpNorm_sub_comm]
  rfl

lemma shift_add (hu : MemLp u 2 μ) (x y : X) :
    shiftSize μ u (x+y) ≤ shiftSize μ u x + shiftSize μ u y := by
  have he : shift (shift u x - u) y = shift u (x+y) - shift u y := by
    funext z
    simp [shift,add_assoc,add_comm x y]
  unfold shiftSize
  rw [← shift_norm ((shift_mem hu x).sub hu) y,he]
  exact lp_triangle (shift_mem hu _) (shift_mem hu _) hu

def avg (μ : Measure X) (B : Set X) (u : X → Spinor) (x : X) :=
  ∫ y in B, u (y+x) ∂μ

lemma avg_weak (hf : ∀ n, MemLp (f n) 2 μ) (hw : WeakL2 μ f 0)
    (hb : MeasurableSet B) (ht : μ B ≠ ⊤) (x : X) :
    Tendsto (fun n => avg μ B (f n) x) atTop (𝓝 0) := by
  have : IsFiniteMeasure (μ.restrict B) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact ht.lt_top
  have hi (z : Spinor) : Tendsto (fun n => ⟪z, avg μ B (f n) x⟫_ℂ) atTop (𝓝 0) := by
    let g := B.indicator (fun _ => z)
    have hg : MemLp g 2 μ := memLp_indicator_const _ hb.nullMeasurableSet _ (.inr ht)
    have hl := hw _ (shift_mem hg (-x))
    simp only [Pi.zero_apply,inner_zero_right,integral_zero] at hl
    refine hl.congr (fun n => ?_)
    rw [← integral_add_right_eq_self _ x, avg,← integral_inner
      (show Integrable (fun y => f n (y+x)) (μ.restrict B) from
        ((shift_mem (hf n) x).restrict B |>.integrable (by norm_num))) z,← integral_indicator hb]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ B <;> simp [shift,g,hy]
  have ht' : Tendsto (fun n => (avg μ B (f n) x).ofLp) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa [EuclideanSpace.inner_single_left] using hi (EuclideanSpace.single i 1)
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).tendsto _).comp ht'

lemma avg_bound (hu : MemLp u 2 μ) (ht : μ B ≠ ⊤) (x : X) :
    ‖avg μ B u x‖ ≤ μ.real B + lpNorm u 2 μ ^ 2 := by
  have : IsFiniteMeasure (μ.restrict B) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact ht.lt_top
  have hh := shift_mem hu x
  have hs := hh.integrable_norm_pow (p := 2) (by decide)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ y in B, (1:ℝ) + ‖shift u x y‖^2 ∂μ := by
      refine integral_mono ((hh.restrict B).integrable (by norm_num)).norm
        ((integrable_const _).add hs.integrableOn) ?_
      intro y
      change ‖shift u x y‖ ≤ (1:ℝ) + ‖shift u x y‖^2
      nlinarith [sq_nonneg (‖shift u x y‖ - 1)]
    _ ≤ _ := by
      rw [integral_add (integrable_const _) hs.integrableOn,setIntegral_const,smul_eq_mul,mul_one,
        ← shift_norm hu x,lp_square hh]
      exact add_le_add_right (setIntegral_le_integral hs (Eventually.of_forall fun _ => sq_nonneg _)) _

end Discrete

end HubbardRegion
