-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Change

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

abbrev blown (D : Geometry d X) (F : Field d X j) (r : ℝ) := blowUp D F 0 r
def localGeometry (d : Dim) : Geometry d (Space d) := ⟨ballVol d,id⟩

lemma blow_kinetic (hr : 0 < r) (F : Field d X j) (D : Geometry d X) (x : Space d) :
    kineticDensity (blown D F r) x = kineticDensity F (D.cover (r • x)) := by
  let H := (⟨fun i _ => F.value i (D.cover (r • x)),fun i a _ => F.grad i a (D.cover (r • x))⟩ :
    Field d (Space d) j)
  have hv (i) : (blown D F r).value i x = r⁻¹ • H.value i x := by simp [blown,blowUp,H]
  have hp := scaled_project (F := H) _ (inv_ne_zero hr.ne') (blown D F r) hv
  have hgrad (i a) : (blown D F r).grad i a x = F.grad i a (D.cover (r • x)) := by
    simp [blown,blowUp]
  simp only [kineticDensity,hp,hgrad]
  rfl

lemma blow_pair (hr : 0 < r) (F : Field d X j) (D : Geometry d X) (i k : Fin j) (x : Space d) :
    pair F i k (D.cover (r • x)) = r^2 • pair (blown D F r) i k x := by
  have he (i) : F.value i (D.cover (r • x)) = r • (blown D F r).value i x := by
    simp only [blown,blowUp,zero_add,smul_inv_smul₀ hr.ne']
  rw [pair,he i,he k,RCLike.real_smul_eq_coe_smul (K := ℂ) r ((blown D F r).value i x),
    RCLike.real_smul_eq_coe_smul (K := ℂ) r ((blown D F r).value k x),
    inner_smul_real_left,inner_smul_real_right,pow_two,mul_smul]
  rfl

lemma blow_phase (hr : 0 < r) (F : Field d X j) (D : Geometry d X) (x : Space d) :
    D.cover (r • x) ∈ phase F ↔ x ∈ phase (blown D F r) := by
  have he : density (blown D F r) x = r⁻¹ ^ 2 * density F (D.cover (r • x)) := by
    simp [density,blown,blowUp,norm_smul,mul_pow,Finset.mul_sum]
  simp only [phase,Set.mem_ofPred_eq,he,mul_pos_iff_of_pos_left (by positivity : 0 < r⁻¹ ^ 2)]

variable [TopologicalSpace X]

lemma local_integral {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hd : Atlas D R) (hr : 0 < r) (hr' : r ≤ R) {f : X → Y} (hf : AEStronglyMeasurable f D.vol)
    (hz : ∀ z ∉ localBall D 0 r, f z = 0) :
    (∫ x, f x ∂D.vol) = r^d.toNat • ∫ x, f (D.cover (r • x)) ∂ballVol d := by
  obtain ⟨U,hu,hs⟩ := hd.around 0
  have sub := (Metric.ball_subset_ball hr').trans hs
  let g := (Metric.ball 0 r).indicator (f ∘ D.cover)
  have he (x) (hx : x ∈ U) : f (D.cover x) = g x := by
    by_cases hm : x ∈ Metric.ball 0 r
    · exact (Set.indicator_of_mem hm (f ∘ D.cover)).symm
    rw [show g x = 0 from Set.indicator_of_notMem hm _]
    apply hz
    rintro ⟨y,hy,he⟩
    exact hm (hu.inj (sub hy) hx he ▸ hy)
  have ho (x) (hx : x ∉ U) : g x = 0 := Set.indicator_of_notMem (fun h => hx (sub h)) _
  have hsc (x) : g (r • x) = (unitBall d).indicator (fun x => f (D.cover (r • x))) x := by
    by_cases hx : x ∈ unitBall d
    · simp [g,hx,(scaled_mem hr x).mpr hx]
    simp [g,hx,mt (scaled_mem hr x).mp hx]
  have h := scale_integral hr g
  simp_rw [hsc] at h
  rw [integral_indicator (show MeasurableSet (unitBall d) from Metric.isOpen_ball.measurableSet)] at h
  rw [transport hu.chart hf he ho,ballVol,h,smul_inv_smul₀ (pow_ne_zero _ hr.ne')]

end Touch

end HubbardRegion
