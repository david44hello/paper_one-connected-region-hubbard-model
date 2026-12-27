-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Pointwise
public import HubbardRegion.Smooth.Identification
public import HubbardRegion.Gram.Transform

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

variable {S : ℕ → Field d X j} {b : X → ℝ} {x : X}

open Closure
open scoped Matrix.Norms.L2Operator
variable {U : Set (Space d)}

lemma vanishes (hc : Chart D U) (hf : SobolevTuple D F) : Vanish D.vol F :=
  vanish_of_components fun i a => chart_zero hc (hf i).1 ((hf i).2 a).1
    (interior_zero hc.1 (lift_interior hc hf) i a)

lemma aligned_limits (hc : Chart D U) (hf : Admissible D F)
    (hfast : ∀ᵐ x ∂D.vol, Fast S F b x) (hb : MemLp b 2 D.vol)
    (hg : ∀ n, SobolevTuple D (aligned S n)) :
    ∀ᵐ x ∂D.vol, ∀ i, Tendsto (fun n => (aligned S n).value i x) atTop (𝓝 (F.value i x)) ∧
      ∀ a, Tendsto (fun n => (aligned S n).grad i a x) atTop (𝓝 (F.grad i a x)) := by
  obtain ⟨M,hM,hm⟩ := retract_bound j
  refine ae_all_iff.mpr fun i => ?_
  have hl := (hfast.and ((show RankOne D F from hf.2.2).and
    (vanishes hc hf.1))).mono (fun _ h => h.1.limits h.2.1 h.2.2 i)
  have hv : Dominated D.vol (fun n => (aligned S n).value i) (F.value i) :=
    ⟨fun n => (hg n i).1,hl.mono (fun _ h => h.1), b,hb,
      hfast.mono (fun _ h n => aligned_norm (n := n) h i)⟩
  refine hv.limit.and (ae_all_iff.mpr (fun a => ?_))
  have hd : Dominated D.vol (fun n => (aligned S n).grad i a) (slope F i a) :=
    ⟨fun n => ((hg n i).2 a).1,hl.mono (fun _ h => h.2 a),fun x => M*b x,
      hb.const_mul M,hfast.mono (fun _ h n => aligned_grad_norm hM hm h n i a)⟩
  filter_upwards [hd.limit,identify_gradient hc hf.1 hg i a hv hd] with x hx he
  rwa [← he]

lemma gram_limit (hc : Chart D U) (hf : Admissible D F)
    (hfast : ∀ᵐ x ∂D.vol, Fast S F b x) (hb : MemLp b 2 D.vol)
    (hg : ∀ n, SobolevTuple D (aligned S n)) :
    Tendsto (fun n => gram D (aligned S n)) atTop (𝓝 1) := by
  rw [← hf.2.1]
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
  change Tendsto (fun n => ∫ x, ⟪(aligned S n).value i x,(aligned S n).value k x⟫_ℂ ∂D.vol)
    atTop (𝓝 (∫ x, ⟪F.value i x,F.value k x⟫_ℂ ∂D.vol))
  refine tendsto_integral_of_dominated_convergence (fun x => b x * b x)
    (fun n => (pairing (hg n i).1 (hg n k).1).aestronglyMeasurable)
    (hb.integrable_mul hb) ?_ ?_
  · intro n
    filter_upwards [hfast] with x hx
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (aligned_norm hx i)
      (aligned_norm hx k) (norm_nonneg _) hx.nonneg)
  · filter_upwards [aligned_limits hc hf hfast hb hg] with x hx
    exact (hx i).1.inner (𝕜 := ℂ) (hx k).1

end Smooth

end HubbardRegion
