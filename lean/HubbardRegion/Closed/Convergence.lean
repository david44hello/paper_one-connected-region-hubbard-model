-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Closed.Integral
public import HubbardRegion.Closed.Phase

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Closure
open Ortho

variable {d : Dim} {j : ℕ} {X : Type}
variable [MeasurableSpace X] {μ : Measure X} {F G : Field d X j}
  {u v : X → Spinor}

variable {S : ℕ → Field d X j} {D : Geometry d X} {B : Set X}

omit [MeasurableSpace X] in
lemma project_limit {x : X} (hx : x ∈ phase G)
    (hs : ∀ i, Tendsto (fun n => (S n).value i x) atTop (𝓝 (G.value i x))) (w : Spinor) :
    Tendsto (fun n => project (S n) x w) atTop (𝓝 (project G x w)) := by
  have hd : Tendsto (fun n => density (S n) x) atTop (𝓝 (density G x)) :=
    tendsto_finsetSum _ fun i _ => (hs i).norm.pow 2
  have hp : 0 < density G x := hx
  have ht : Tendsto (fun n => (density (S n) x : ℂ)) atTop (𝓝 (density G x : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hd
  unfold project
  apply (ht.inv₀ (Complex.ofReal_ne_zero.mpr hp.ne')).smul
  exact tendsto_finsetSum _ fun i _ =>
    ((hs i).inner (𝕜 := ℂ) tendsto_const_nhds).smul (hs i)

omit [MeasurableSpace X] in
lemma penalty_limit {x : X} (hx : x ∈ phase G)
    (hs : ∀ i, Tendsto (fun n => (S n).value i x) atTop (𝓝 (G.value i x))) (w : Spinor) :
    Tendsto (fun n => penalty (S n) G x w) atTop (𝓝 0) := by
  have hw : Tendsto (fun n => shift (S n) G x w) atTop (𝓝 0) := by
    simpa [shift] using
      (tendsto_const_nhds (x := project G x (Z G x w))).sub (project_limit hx hs (Z G x w))
  simpa [penalty] using ((hw.norm.pow 2).div_const (alpha d / 4)).add
    ((hw.norm.const_mul 2).mul_const ‖w‖)

lemma penalty_integral_limit (hf : ∀ n, Square D.vol (S n)) (hg : Square D.vol G)
    (hs : weakSequence D.vol S G) (hu : MemLp u 2 D.vol)
    (hb : NullMeasurableSet B D.vol) (hsub : B ⊆ phase G) :
    Tendsto (fun n => ∫ x in B, penalty (S n) G x (u x) ∂D.vol) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨k, _, he⟩ := values_subseq (D := D) (F := S ∘ r) (G := G)
    (fun i => Tendsto.comp (hs i).1 hr)
  refine ⟨k, ?_⟩
  rw [← integral_zero X ℝ (μ := D.vol.restrict B)]
  refine tendsto_integral_of_dominated_convergence (fun x => majorant G x (u x))
    (fun n => ((hf (r (k n))).error hg hu).aestronglyMeasurable.restrict)
    (hg.major hu).integrableOn (fun n => Eventually.of_forall fun x => penalty_le _ _ x _) ?_
  filter_upwards [ae_restrict_mem₀ hb, ae_restrict_of_ae he] with x hx hx'
  exact penalty_limit (S := S ∘ r ∘ k) (hsub hx) hx' (u x)

def lower (μ : Measure X) (F G : Field d X j) (u v : X → Spinor) : ℝ :=
  2 * (∫ x, ⟪testVec G x (u x), v x⟫_ℝ ∂μ) -
    (∫ x, Q G x (u x) ∂μ) - (∫ x, penalty F G x (u x) ∂μ)

lemma lower_limit (hf : ∀ n, Square D.vol (S n)) (hg : Square D.vol G)
    (hs : weakSequence D.vol S G) (hb : NullMeasurableSet B D.vol) (hsub : B ⊆ phase G)
    (i : Fin j) (a : Fin d.toNat) :
    Tendsto (fun n => lower (D.vol.restrict B) (S n) G (G.grad i a) ((S n).grad i a))
      atTop (𝓝 (∫ x in B, Q G x (G.grad i a x) ∂D.vol)) := by
  have hw := weak_real (fun n => (hf n).grad i a) (hg.grad i a)
    ((hs i).2 a) (hg.test (hg.grad i a)) hb
  have ht := ((hw.const_mul 2).sub_const (∫ x in B, Q G x (G.grad i a x) ∂D.vol)).sub
    (penalty_integral_limit hf hg hs (hg.grad i a) hb hsub)
  simp only [test_eq, sub_zero, two_mul, add_sub_cancel_right] at ht
  simpa only [lower, two_mul] using ht

lemma lower_bound (hf : Square μ F) (hg : Square μ G) (hu : MemLp u 2 μ)
    (hv : MemLp v 2 μ) (B : Set X) :
    alpha d / 4 * (∫ x in B, ‖v x - u x‖ ^ 2 ∂μ) + lower (μ.restrict B) F G u v ≤
      ∫ x in B, Q F x (v x) ∂μ := by
  have hi := ((hv.sub hu).integrable_norm_pow (p := 2) (by decide)).const_mul (alpha d / 4)
  have ht := (intReal (hg.test hu) hv).const_mul 2
  have hq := hg.integrableQ hu
  have he := hf.error hg hu
  have hh := integral_mono (μ := μ.restrict B) (hi.add ((ht.sub hq).sub he)).integrableOn
    (hf.integrableQ hv).integrableOn (fun x => quadratic_estimate F G x (u x) (v x))
  rw [integral_add' hi.integrableOn ((ht.sub hq).sub he).integrableOn,
    integral_sub' (ht.sub hq).integrableOn he.integrableOn,
    integral_sub' ht.integrableOn hq.integrableOn, integral_const_mul, integral_const_mul] at hh
  exact hh

end Closure

end HubbardRegion
