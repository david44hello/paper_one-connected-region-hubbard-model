-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Estimate

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boundary
open Contact
variable {d : Dim} {ν x : Space d} {κ m b C R r A L : ℝ} {f g v : Space d → ℝ}

variable {U : Set (Space d)} {M K c : ℝ} {dv : Space d → Space d}

variable {a t α : ℝ}


variable {β δ ε : ℝ}


abbrev ball2 (d : Dim) := Metric.ball (0 : Space d) 2
abbrev measure2 (d : Dim) := (volume : Measure (Space d)).restrict (ball2 d)
instance measure2_finite (d : Dim) : IsFiniteMeasure (measure2 d) :=
  ⟨by rw [measure2,Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

def errorAt (ν : Space d) (β : ℝ) (v : Space d → ℝ) (r : ℝ) (x : Space d) :=
  v (r • x) / r - β * negativePart ν x

lemma error_mem (ho : IsOpen U) (hi : Metric.closedBall 0 R ⊆ U)
    (hv : MemLp v 2 (volume.restrict U)) (hr : 0 < r) (ht : 2*r ≤ R)
    (ν : Space d) (β : ℝ) : MemLp (errorAt ν β v r) 2 (measure2 d) := by
  have hh (x : Space d) (hx : x ∈ ball2 d) : r • x ∈ U := by
    apply hi
    have hn : ‖x‖ < 2 := by simpa [ball2] using hx
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_comm]
    exact (mul_le_mul_of_nonneg_right hn.le hr.le).trans ht
  have hm := scale_mem hr hv ho (show MeasurableSet (ball2 d) from Metric.isOpen_ball.measurableSet) hh
  have hh' : MemLp (fun x => v (r • x) / r) 2 (measure2 d) := by
    simpa only [div_eq_inv_mul] using! hm.const_mul r⁻¹
  exact hh'.sub (scalarLp ν β)

lemma integrate_error (hm : MemLp v 2 (measure2 d)) (hg : Integrable g volume) (hn : ∀ x, 0 ≤ g x)
    (hβ : 0 < β) {e : ℝ} (h : ∀ x ∈ ball2 d, ‖v x‖^2 ≤ 4*(β+1) * (e + g x)) :
    (∫ x, ‖v x‖^2 ∂measure2 d) ≤ 4*(β+1) * ((measure2 d).real Set.univ * e + ∫ x, g x) := by
  have hi : Integrable g (measure2 d) := hg.integrableOn
  have he : Integrable (fun _ : Space d => e) (measure2 d) := integrable_const _
  have ha : Integrable (fun x => e + g x) (measure2 d) := he.add hi
  have hl : (∫ x, ‖v x‖^2 ∂measure2 d) ≤ ∫ x, 4*(β+1) * (e+g x) ∂measure2 d :=
    integral_mono_ae (hm.integrable_norm_pow (p := 2) (by decide)) (ha.const_mul _)
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono h)
  rw [integral_const_mul,integral_add he hi,integral_const,smul_eq_mul] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (setIntegral_le_integral hg (Eventually.of_forall hn)) _) (by positivity))

lemma choose_tolerance {q c : ℝ} (hq : 0 < q) (hc : 0 < c) (L : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ c ∧ L * ε < q := by
  have ht : Tendsto (fun x => L*x) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    have hc' : Continuous (fun x : ℝ => L*x) := by fun_prop
    simpa using hc'.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ≤ c ∧ L*x < q := by
    filter_upwards [Ioo_mem_nhdsGT hc,ht.eventually_lt_const hq] with x hx hx'
    exact ⟨hx.1,hx.2.le,hx'⟩
  exact he.exists

end Boundary

end HubbardRegion
