-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Strong

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u v : X → Spinor}
  {f g : ℕ → X → Spinor} {B : Set X} {C : ℝ}

lemma lp_square (hu : MemLp u 2 μ) :
    lpNorm u 2 μ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hi : 0 ≤ ∫ x, ‖u x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [← toReal_eLpNorm, hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hi]

lemma lp_dist (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    dist (hu.toLp u) (hv.toLp v) = lpNorm (u-v) 2 μ := by
  rw [Lp.dist_edist,Lp.edist_toLp_toLp,toReal_eLpNorm]

lemma lp_triangle {w : X → Spinor} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    lpNorm (u-w) 2 μ ≤ lpNorm (u-v) 2 μ + lpNorm (v-w) 2 μ := by
  rw [← lp_dist hu hw,← lp_dist hu hv,← lp_dist hv hw]
  exact dist_triangle _ _ _

lemma lp_pair (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, ⟪u x,v x⟫_ℝ ∂μ) ≤ lpNorm u 2 μ * lpNorm v 2 μ := by
  have he : ⟪hu.toLp u,hv.toLp v⟫_ℝ = ∫ x, ⟪u x,v x⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
    simp [hx,hy]
  rw [← he]
  simpa only [Lp.norm_toLp,toReal_eLpNorm] using real_inner_le_norm (hu.toLp u) (hv.toLp v)

lemma weak_subseq [SecondCountableTopology (Lp Spinor 2 μ)] {G : ℕ → X → Spinor} {C : ℝ}
    (hG : ∀ n, MemLp (G n) 2 μ) (hb : ∀ n, (∫ x, ‖G n x‖ ^ 2 ∂μ) ≤ C) :
    ∃ (k : ℕ → ℕ) (v : X → Spinor), StrictMono k ∧ MemLp v 2 μ ∧
      WeakL2 μ (G ∘ k) v := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let φ : ℕ → WeakDual ℂ (Lp Spinor 2 μ) := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℂ (Lp Spinor 2 μ) ((hG n).toLp (G n)))
  have hball (n : ℕ) :
      φ n ∈ WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℂ (Lp Spinor 2 μ)) (Real.sqrt C) := by
    change WeakDual.toStrongDual (φ n) ∈ Metric.closedBall 0 (Real.sqrt C)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖WeakDual.toStrongDual (φ n)‖ = lpNorm (G n) 2 μ := by
      change ‖InnerProductSpace.toDual ℂ (Lp Spinor 2 μ) ((hG n).toLp (G n))‖ = _
      rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp, toReal_eLpNorm]
    rw [hnorm]
    rw [← Real.sqrt_sq (lpNorm_nonneg (f := G n) (p := 2) (μ := μ)),lp_square (hG n)]
    exact Real.sqrt_le_sqrt (hb n)
  obtain ⟨ψ, -, k, hk, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℂ (Lp Spinor 2 μ)
      (0 : StrongDual ℂ (Lp Spinor 2 μ)) (Real.sqrt C)) hball
  let vLp : Lp Spinor 2 μ := (InnerProductSpace.toDual ℂ (Lp Spinor 2 μ)).symm (WeakDual.toStrongDual ψ)
  let v : X → Spinor := vLp
  have hv : MemLp v 2 μ := Lp.memLp vLp
  refine ⟨k, v, hk, hv, fun g hg => ?_⟩
  let y : Lp Spinor 2 μ := hg.toLp g
  have heval : Tendsto (fun n => φ (k n) y) atTop (𝓝 (ψ y)) :=
    ((WeakDual.eval_continuous y).tendsto ψ).comp hlim
  have hstar := (continuous_star.tendsto (ψ y)).comp heval
  have hlhs (n : ℕ) : star (φ (k n) y) = ∫ x, ⟪g x, G (k n) x⟫_ℂ ∂μ := by
    change (starRingEnd ℂ) ⟪(hG (k n)).toLp (G (k n)), y⟫_ℂ = _
    rw [inner_conj_symm, Direct.gram_pair hg (hG (k n))]
  have hrhs : star (ψ y) = ∫ x, ⟪g x, v x⟫_ℂ ∂μ := by
    change (starRingEnd ℂ) ((WeakDual.toStrongDual ψ) y) = _
    rw [← InnerProductSpace.toDual_symm_apply, inner_conj_symm]
    have hvEq : hv.toLp v = vLp := by
      apply Lp.ext
      exact hv.coeFn_toLp
    change ⟪y, vLp⟫_ℂ = _
    rw [← hvEq, Direct.gram_pair hg hv]
  simpa only [Function.comp_def, hlhs, hrhs] using hstar

end Discrete

end HubbardRegion
