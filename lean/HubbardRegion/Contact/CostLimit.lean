-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Weighted
public import HubbardRegion.Contact.Zoom
public import HubbardRegion.Contact.BlowUp

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Growth Variation
variable {R r : ℝ} {U : Set (Space d)} {u : X → ℝ}
  {du : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

variable {ν : Space d} {β : ℝ} {s : ℕ → ℝ}

lemma scalarLp (ν : Space d) (β : ℝ) :
    MemLp (fun x => β * negativePart ν x) 2 (volume.restrict (Metric.ball 0 2)) := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space d) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hc : Continuous (fun x => β * negativePart ν x) := by unfold negativePart; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Space d) 2).exists_bound_of_continuousOn hc.continuousOn
  exact MemLp.of_bound hc.aestronglyMeasurable C
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx =>
      hC x (Metric.ball_subset_closedBall hx))

lemma weighted_integrals {v : ℕ → Space d → ℝ}
    (h : Tendsto (fun n => eLpNorm (fun x => v n x - β * negativePart ν x)
      2 (volume.restrict (Metric.ball 0 2))) atTop (𝓝 0))
    (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hz : ∀ x ∉ Metric.ball 0 2, φ x = 0) :
    Tendsto (fun n => ∫ x, φ x ^ 2 * v n x ^ 2) atTop
      (𝓝 (∫ x, φ x ^ 2 * (β * negativePart ν x)^2)) := by
  have ht := weighted_tendsto (f := v) (scalarLp ν β) (hc.memLp_top_of_hasCompactSupport hs _) h
  have he (g : Space d → ℝ) : (∫ x in Metric.ball 0 2, φ x^2 * g x^2) = ∫ x, φ x^2 * g x^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx])
  simpa only [he] using ht

def scalarBound (D : Geometry d X) (F : Field d X j) (φ : Space d → ℝ) (Λ r : ℝ) :=
  Λ * r^2 * (∫ x, φ x^2 * height D F r x ^ 2) + ∫ x, weightSq φ x * height D F r x ^ 2

lemma focus_limits (hφ : InteriorTest (Metric.ball 0 2) φ) (hn : ∀ x, 0 ≤ φ x)
    (hβ : 0 < β) (hs : Tendsto s atTop (𝓝[>] 0)) (hpos : ∀ n, 0 < s n)
    (hprof : ScalarProfile D F 0 ν β) (Λ : ℝ) :
    Tendsto (fun n => ∫ x, density (focus D F φ (s n)) x) atTop
      (𝓝 (∫ x, (ramp φ ν β x)^2)) ∧
    Tendsto (fun n => scalarBound D F φ Λ (s n)) atTop
      (𝓝 (∫ x, gradientSq (d := d) (rampGrad φ ν β) x)) := by
  have hl : Tendsto (fun n => eLpNorm
      (fun x => height D F (s n) x - β * negativePart ν x)
      2 (volume.restrict (Metric.ball 0 2))) atTop (𝓝 0) := by
    unfold ScalarProfile at hprof
    simpa only [Function.comp_def,height,zero_add] using hprof.comp hs
  have hw := weighted_integrals hl hφ.1.continuous hφ.2.1 (fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hy => hx (hφ.2.2 hy))
  constructor
  · simpa only [ramp,mul_pow,fun n => focus_density (D := D) (F := F) (hpos n) φ] using hw
  · let w := fun x => Real.sqrt (weightSq φ x)
    have hc : Continuous w := by
      unfold w weightSq gradientSq partialχ
      exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
        (((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2))
    have hz (x) (hx : x ∉ tsupport φ) : w x = 0 := by
      simp [w,weightSq,gradientSq,partialχ,fderiv_of_notMem_tsupport ℝ hx]
    have hsup : HasCompactSupport w := HasCompactSupport.intro hφ.2.1.isCompact hz
    have hsq (x) : w x ^ 2 = weightSq φ x :=
      Real.sq_sqrt (by unfold weightSq gradientSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have ht := weighted_integrals hl hc hsup (fun x hx => hz x fun hy => hx (hφ.2.2 hy))
    have hs0 := tendsto_nhdsWithin_iff.mp hs |>.1
    have he := (((hs0.pow 2).const_mul Λ).mul hw).add ht
    rw [ramp_energy hφ.1 hφ.2.1 hn hβ ν]
    simpa only [scalarBound,hsq,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,zero_add] using he

end Contact

end HubbardRegion
