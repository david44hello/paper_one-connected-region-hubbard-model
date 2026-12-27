-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mean.Distribution

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mean
open Contact
variable {d : Dim} {U : Set (Space d)} {v q : Space d → ℝ} {dv : Space d → Space d}
  {s r C M : ℝ} {z : Space d}

open Boundary
lemma below_smooth (ho : IsOpen U) (hv : WeakLower U v dv C) (hq : ContDiff ℝ ∞ q)
    {W : Set (Space d)} (hw : W ⊆ U) (hd : ∀ x ∈ W, Boundary.lap q x ≤ -C) :
    Sub W (U.indicator v - q) := by
  intro φ hφ hn
  have hh : InteriorTest U φ := ⟨hφ.1,hφ.2.1,hφ.2.2.trans hw⟩
  have hl := weak_lap hv hh hn
  have hf := (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hv.1.1
  have hi := Radial.prod_integrable (hf.locallyIntegrable (by norm_num)) (lap_cont hφ.1)
    (lap_compact hφ)
  have hj : Integrable (fun x => Boundary.lap φ x * q x) volume :=
    ((lap_cont hφ.1).mul hq.continuous).integrable_of_hasCompactSupport
    (lap_compact hφ).mul_right
  have hk : (∫ x, φ x * Boundary.lap q x) ≤ ∫ x, -C * φ x := by
    have hi' : Integrable (fun x => φ x * Boundary.lap q x) volume :=
      (hφ.1.continuous.mul (lap_cont hq)).integrable_of_hasCompactSupport hφ.2.1.mul_right
    apply integral_mono hi' ((hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).const_mul _)
    intro x
    by_cases hx : x ∈ W
    · change φ x * Boundary.lap q x ≤ -C * φ x
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hd x hx) (hn x)
    simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from fun hy => hx (hφ.2.2 hy))]
  rw [integral_const_mul,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from
      fun hy => hx (hh.2.2 hy)))] at hk
  simp only [Pi.sub_apply,mul_sub]
  rw [integral_sub hi hj,lap_transfer hφ hq,sub_nonneg]
  refine hk.trans ?_
  have he (x : Space d) : Boundary.lap φ x * U.indicator v x =
      U.indicator (fun y => Boundary.lap φ y * v y) x := by
    by_cases hx : x ∈ U <;> simp [hx]
  simp_rw [he]
  rw [integral_indicator ho.measurableSet]
  linarith

lemma test_lap (n : ℕ) (z : Space d) (s : ℝ) :
    Boundary.lap (tst n z s) = lap n z s := by
  have he (a : Fin d.toNat) : partialχ (tst n z s) a = dtst n z s a :=
    funext (fderiv_tst n z s a)
  funext x
  simp only [Boundary.lap,he]
  simp only [partialχ,fderiv_dtst,sum_ddtst]

lemma derivative_nonnegative (h : Sub U v) (n : ℕ) (hs : 0 < s)
    (hU : Metric.closedBall z s ⊆ U) :
    0 ≤ ∫ x, dker n z s x * v x := by
  have ht : InteriorTest U (tst n z s) := by
    refine ⟨tst_smooth _ _ _,tst_compact _ _ hs,?_⟩
    apply Set.Subset.trans _ hU
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact le_of_not_gt fun h => hx (primitive_zero n (Radial.arg_nonpos hs h.le))
  have hl := h _ ht (fun _ => primitive_nonneg _ _)
  rw [test_lap] at hl
  simp only [dker,mul_assoc,integral_const_mul]
  exact mul_nonneg (by positivity) hl

end Mean

end HubbardRegion
