-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Project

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

def step (n : ℕ) := 1 / ((n:ℝ)+1)
def active (S : ℕ → Field d X j) (n : ℕ) := patch (S n) (step n)
def aligned (S : ℕ → Field d X j) (n : ℕ) := projected (S n) (step n)

lemma step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

omit [MeasurableSpace X] in
lemma Fast.val_limit (h : Fast S F b x) : Tendsto (fun n => values (S n) x) atTop
    (𝓝 (values F x)) := tendsto_pi_nhds.mpr fun i => h.pointwise (i,none)

omit [MeasurableSpace X] in
lemma Fast.cone_limit (h : Fast S F b x) :
    Tendsto (fun n => (step n,values (S n) x)) atTop (𝓝 (0,values F x)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds h.val_limit

omit [MeasurableSpace X] in
lemma Fast.dir_limit (h : Fast S F b x) (a : Fin d.toNat) :
    Tendsto (fun n => ((0:ℝ),direction (S n) a x)) atTop (𝓝 (0,direction F a x)) :=
  tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i => h.pointwise (i,some a))

omit [MeasurableSpace X] in
lemma active_scale {n : ℕ} (hx : x ∈ active S n) :
    1 < ∑ i, (((n:ℝ)+1) * ‖(S n).value i x‖)^2 := by
  have hm := good_mass (p := (step n, values (S n) x)) hx
  change (1/((n:ℝ)+1))^2 < ∑ i, ‖(S n).value i x‖^2 at hm
  simp_rw [mul_pow,← Finset.mul_sum]
  rw [div_pow,one_pow,div_lt_iff₀ (by positivity),mul_comm] at hm
  exact hm

omit [MeasurableSpace X] in
lemma Fast.active_bound (h : Fast S F b x) (hx : x ∉ phase F) {n : ℕ}
    (ha : x ∈ active S n) : 1 ≤ (j:ℝ) * b x ^ 2 := by
  have hu (i : Fin j) : ((n:ℝ)+1) * ‖(S n).value i x‖ ≤ b x := by
    simpa [component,zero_off_phase F hx] using h.speed (i,none) n
  refine (active_scale ha).le.trans ((Finset.sum_le_sum (fun i _ =>
    pow_le_pow_left₀ (by positivity) (hu i) 2)).trans_eq ?_)
  simp

omit [MeasurableSpace X] in
lemma Fast.outside (h : Fast S F b x) (hx : x ∉ phase F) :
    ∀ᶠ n in atTop, x ∉ active S n := by
  have hu (i : Fin j) :
      Tendsto (fun n : ℕ => (((n:ℝ)+1) * ‖(S n).value i x‖)^2) atTop (𝓝 0) := by
    simpa [component,zero_off_phase F hx] using (h.limit (i,none)).pow 2
  have ht := tendsto_finsetSum Finset.univ (fun i _ => hu i)
  simp only [Finset.sum_const_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn ha
  exact (active_scale ha).not_ge hn.le

omit [MeasurableSpace X] in
lemma not_zero_of_phase (hx : x ∈ phase F) : ((0:ℝ),values F x) ≠ (0 : Cone j) := by
  intro hz
  have he : values F x = 0 := congrArg Prod.snd hz
  exact (show 0 < mass (values F x) from hx).ne' ((mass_eq_zero _).mpr he)

omit [MeasurableSpace X] in
lemma Fast.inside (h : Fast S F b x) (hx : x ∈ phase F) (hr : ∃ w, LineAt F x w) :
    ∀ᶠ n in atTop, x ∈ active S n := by
  obtain ⟨w,hw⟩ := hr
  obtain ⟨w,hw,hline⟩ := line_unit hx hw
  have hm : 0 < mass (values F x) := hx
  have hn : score (0,values F x) = 1 := by
    unfold score radiusSq
    simp only [moment_line (v := values F x) hw hline,norm_smul, Real.norm_eq_abs,
      abs_of_pos hm,bloch_norm w hw,mul_one,zero_pow (by decide : 2 ≠ 0),zero_add]
    exact div_self (pow_ne_zero 2 hm.ne')
  have ht := ((score_smooth (not_zero_of_phase hx)).continuousAt.tendsto.comp h.cone_limit)
  rw [hn] at ht
  exact ht.eventually_const_lt (by norm_num : (1:ℝ)/4 < 1)

end Smooth

end HubbardRegion
