-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Endpoint
public import HubbardRegion.Variation.Periodic

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → Spinor}
  {f g : ℕ → X → Spinor} {B : Set X} {C : ℝ}

def square (u : X → Spinor) (x : X) := ‖u x‖^2

lemma square_le (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    eLpNorm (square u - square v) 1 μ ≤
      eLpNorm (u-v) 2 μ * (eLpNorm (u-v) 2 μ + (eLpNorm v 2 μ + eLpNorm v 2 μ)) := by
  let A := fun x => ‖(u-v) x‖
  let G := fun x => ‖v x‖
  have ha : eLpNorm A 2 μ = eLpNorm (u-v) 2 μ :=
    eLpNorm_norm _ (hu.sub hv).aestronglyMeasurable
  have hg : eLpNorm G 2 μ = eLpNorm v 2 μ := eLpNorm_norm _ hv.aestronglyMeasurable
  have hm : AEStronglyMeasurable (square u - square v) μ :=
    ((hu.integrable_norm_pow (p := 2) (by decide)).sub
      (hv.integrable_norm_pow (p := 2) (by decide))).aestronglyMeasurable
  refine le_trans (b := eLpNorm (A • (A + (G+G))) 1 μ) (eLpNorm_mono hm (fun x => ?_)) ?_
  · change |‖u x‖^2 - ‖v x‖^2| ≤ |‖u x-v x‖ * (‖u x-v x‖ + (‖v x‖+‖v x‖))|
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [mul_comm (‖u x‖ + ‖v x‖)]
    apply le_trans _ (le_abs_self _)
    refine mul_le_mul (abs_norm_sub_norm_le _ _) ?_ (by positivity) (norm_nonneg _)
    linarith only [norm_le_norm_sub_add (u x) (v x)]
  · refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) (by norm_num)).trans ?_
    rw [ha]
    apply mul_le_mul_right
    rw [← ha, ← hg]
    exact (eLpNorm_add_le (by norm_num)).trans
      (add_le_add_right (eLpNorm_add_le (by norm_num)) _)

lemma strong_square (hf : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ)
    (hs : StrongL2 μ f u) :
    Tendsto (fun n => eLpNorm (square (f n) - square u) 1 μ) atTop (𝓝 0) := by
  have ht := hs.add_const (eLpNorm u 2 μ + eLpNorm u 2 μ)
  rw [zero_add] at ht
  have hn := ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top,hu.eLpNorm_ne_top⟩
  have he := ENNReal.Tendsto.mul hs (.inr hn) ht (.inr ENNReal.zero_ne_top)
  rw [zero_mul] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => zero_le) (fun n => square_le (hf n) hu)

variable {d : Dim} {D : Geometry d X} {du : Fin d.toNat → X → Spinor}

lemma sobolev_norm (hr : Variation.NormRule D 1) (hu : H1 D u du) :
    ∃ dv, RealSobolev D (fun x => Real.sqrt (square u x)) dv ∧
      (∫ x, gradientSq d dv x ∂D.vol) ≤ ∑ a, ∫ x, ‖du a x‖^2 ∂D.vol := by
  let F : Field d X 1 := ⟨fun _ => u,fun _ => du⟩
  obtain ⟨dv,hv,hc,hz⟩ := hr F fun _ => hu
  have he : magnitude F = fun x => Real.sqrt (square u x) := by
    funext x
    simp [magnitude,density,F,square]
  refine ⟨dv,he ▸ hv,?_⟩
  have hi (a) : Integrable (fun x => (dv a x)^2) D.vol := by
    simpa using (hv.2 a).1.integrable_norm_pow (p := 2) (by decide)
  unfold gradientSq
  rw [integral_finsetSum _ (fun a _ => hi a)]
  refine Finset.sum_le_sum fun a _ => integral_mono_ae (hi a)
    ((hu.2 a).1.integrable_norm_pow (p := 2) (by decide)) ?_
  filter_upwards [hc,hz] with x hx hx'
  by_cases hp : x ∈ phase F
  · have hp' : 0 < ‖u x‖ := by simpa [F,phase,density] using (Real.sqrt_pos.mpr (show 0 < density F x from hp))
    have he : ‖u x‖ * dv a x = ⟪u x,du a x⟫_ℝ := by simpa [magnitude,density,F] using hx a
    have hh := abs_real_inner_le_norm (u x) (du a x)
    rw [← he,abs_mul,abs_norm] at hh
    simpa using pow_le_pow_left₀ (abs_nonneg _) (le_of_mul_le_mul_left hh hp') 2
  simp [hx' hp]

end Discrete

end HubbardRegion
