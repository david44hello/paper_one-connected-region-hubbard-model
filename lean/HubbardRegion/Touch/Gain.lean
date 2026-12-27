-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Cross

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

variable {i : Fin j}
lemma add_spike (H : Field d (Space d) j) (i : Fin j) (y : Spinor) (t : ℝ) (x : Space d) :
    flatCost (plus H (testField d i (t • y))) x = flatCost H x +
      2*t*pairingGrad H (testField d i y) x + t^2 * flatCost (testField d i y) x := by
  have he (k a) : (testField d i (t • y)).grad k a x = t • (testField d i y).grad k a x := by
    by_cases h : k = i <;> simp [testField,spike,h,smul_comm t]
  unfold flatCost pairingGrad
  simp only [plus,he,norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma Aligned.improve (h : Aligned χ u w i) (hν : ‖ν‖ = 1) :
    ∃ y : Spinor, Along χ y ∧
      dirichlet (ballVol d) (plus (ridge ν u w) (testField d i y)) <
      dirichlet (ballVol d) (ridge ν u w) := by
  let H := ridge ν u w
  let W := testField d i (u i)
  let a := ∫ x, pairingGrad H W x ∂ballVol d
  let b := dirichlet (ballVol d) W
  have ha : a < 0 := h.negative hν
  have ht : Tendsto (fun t => 2*a+t*b) (𝓝[>] (0:ℝ)) (𝓝 (2*a)) := by
    have hc : Continuous (fun t => 2*a+t*b) := by fun_prop
    simpa only [zero_mul,add_zero] using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  obtain ⟨t,ht₁,ht₂⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (ht.eventually_lt_const (by linarith : 2*a < 0))).exists
  change 0 < t at ht₁
  refine ⟨t • u i,(show Along χ (u i) from h.left i).smul t,?_⟩
  have hh : Square (ballVol d) H := ridge_square _ _ _
  have hw : Square (ballVol d) W := test_square _ _ _
  have he : dirichlet (ballVol d) (plus H (testField d i (t • u i))) =
      dirichlet (ballVol d) H + 2*t*a + t^2*b := by
    simp only [dirichlet,add_spike]
    have hi : Integrable (fun x => flatCost H x + 2*t*pairingGrad H W x) (ballVol d) :=
      (flat_integrable hh).add ((pairing_integrable hh hw).const_mul (2*t))
    rw [integral_add hi ((flat_integrable hw).const_mul (t^2)),integral_add (flat_integrable hh)
      ((pairing_integrable hh hw).const_mul (2*t)),integral_const_mul,integral_const_mul]
    rfl
  change dirichlet (ballVol d) (plus H (testField d i (t • u i))) < _
  rw [he]
  change _ < dirichlet (ballVol d) H
  linarith only [mul_neg_of_pos_of_neg ht₁ ht₂]

end Touch

end HubbardRegion
