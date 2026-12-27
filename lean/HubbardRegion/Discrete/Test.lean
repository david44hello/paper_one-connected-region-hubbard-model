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

open scoped ComplexConjugate

lemma pair_moving (hf : ∀ n, MemLp (f n) 2 μ)
    (hw : WeakL2 μ f u) (hC : ∀ n, lpNorm (f n) 2 μ ≤ C)
    (hg : ∀ n, MemLp (g n) 2 μ) (hv : MemLp v 2 μ) (hl : StrongL2 μ g v) :
    Tendsto (fun n => ∫ x, ⟪g n x,f n x⟫_ℂ ∂μ) atTop (𝓝 (∫ x, ⟪v x,u x⟫_ℂ ∂μ)) := by
  have ht : Tendsto (fun n => lpNorm (g n - v) 2 μ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,toReal_eLpNorm] using
      ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hl
  have hs : Tendsto (fun n => ∫ x, ⟪g n x-v x,f n x⟫_ℂ ∂μ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht' := ht.mul_const C
    rw [zero_mul] at ht'
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht'
    have hi := norm_inner_le_norm (𝕜 := ℂ) (((hg n).sub hv).toLp (g n-v)) ((hf n).toLp (f n))
    simp only [Direct.gram_pair,Lp.norm_toLp,toReal_eLpNorm] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (hC n) lpNorm_nonneg)
  have hh := hs.add (hw _ hv)
  rw [zero_add] at hh
  refine hh.congr fun n => ?_
  simp only [inner_sub_left,integral_sub (intInner (hg n) (hf n)) (intInner hv (hf n)),
    sub_add_cancel]

def tester (z : ℂ) (i : Fin 2) : Spinor := conj z • EuclideanSpace.single i 1

lemma test_coordinate (z : ℂ) (i : Fin 2) (w : Spinor) :
    ⟪tester z i,w⟫_ℂ = z * w i := by
  simp [tester,EuclideanSpace.inner_single_left,mul_comm]

lemma test_mem {φ : X → ℂ} (h : MemLp φ 2 μ) (i : Fin 2) :
    MemLp (fun x => tester (φ x) i) 2 μ := by
  refine h.mono ((Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable).smul
    aestronglyMeasurable_const) ?_
  filter_upwards with x
  simp [tester,norm_smul]

lemma moving_test {φ : ℕ → X → ℂ} {ψ : X → ℂ} {M : ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hw : WeakL2 μ f u) (hC : ∀ n, lpNorm (f n) 2 μ ≤ C)
    (hφ : ∀ n, MemLp (φ n) 2 μ) (hψ : MemLp ψ 2 μ)
    (hb : MeasurableSet B) (ht : μ B ≠ ⊤)
    (hm : ∀ n x, ‖φ n x‖ ≤ B.indicator (fun _ => M) x)
    (hl : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (ψ x))) (i : Fin 2) :
    Tendsto (fun n => ∫ x, φ n x * f n x i ∂μ) atTop (𝓝 (∫ x, ψ x * u x i ∂μ)) := by
  let b := B.indicator (fun _ => M)
  have hmb : MemLp b 2 μ := memLp_indicator_const _ hb.nullMeasurableSet _ (.inr ht)
  have hd : StrongL2 μ (fun n x => tester (φ n x) i) (fun x => tester (ψ x) i) := by
    refine integral_to_strong (fun n => test_mem (hφ n) i) (test_mem hψ i) ?_
    have he : (0:ℝ) = ∫ _ : X, (0:ℝ) ∂μ := by simp
    rw [he]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖b x + b x‖^2)
      (fun n => (((test_mem (hφ n) i).sub (test_mem hψ i)).integrable_norm_pow
        (p := 2) (by decide)).aestronglyMeasurable)
      ((hmb.add hmb).integrable_norm_pow (p := 2) (by decide)) ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      simp only [tester,norm_smul,Complex.norm_conj]
      have hh := le_of_tendsto ((hl x).norm) (Eventually.of_forall fun n => hm n x)
      simpa [b] using (add_le_add (hm n x) hh).trans (le_abs_self _)
    · filter_upwards with x
      have hv : Tendsto (fun n => tester (φ n x) i) atTop (𝓝 (tester (ψ x) i)) :=
        (Complex.continuous_conj.continuousAt.tendsto.comp (hl x)).smul tendsto_const_nhds
      simpa using (hv.sub_const (tester (ψ x) i)).norm.pow 2
  simpa only [test_coordinate] using pair_moving hf hw hC
    (fun n => test_mem (hφ n) i) (test_mem hψ i) hd

end Discrete

end HubbardRegion
