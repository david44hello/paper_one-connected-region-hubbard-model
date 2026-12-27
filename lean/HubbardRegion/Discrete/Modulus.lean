-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Translate

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
variable {d : Dim} {j : ℕ} {V X : Type} [AddCommGroup V] [AddCommGroup X]
  [MeasurableSpace X] {D : Geometry d X} {R : ℝ} {loc : X → V}
  {e : Fin d.toNat → V} {K : Kernel V}
variable [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant]
  {u : X → Spinor} {C : ℝ} {N S : ℕ}

def delta (D : Geometry d X) (u : X → Spinor) (t : ℝ) (a : Fin d.toNat) (x : X) :=
  t⁻¹ • (u (x + D.cover (t • axis a)) - u x)

def increment (D : Geometry d X) (u : X → Spinor) (t : ℝ) (a : Fin d.toNat) :=
  ∫ x, ‖delta D u t a x‖^2 ∂D.vol

def averaged (D : Geometry d X) (R : ℝ) (N S : ℕ) (u : X → Spinor) :=
  ∑ a, blockAverage N S (fun s => increment D u ((s:ℝ)/R) a)

lemma delta_mem (hu : MemLp u 2 D.vol) (t : ℝ) (a : Fin d.toNat) :
    MemLp (delta D u t a) 2 D.vol :=
  ((shift_mem hu (D.cover (t • axis a))).sub hu).const_smul t⁻¹

lemma increment_eq (hu : MemLp u 2 D.vol) (R : ℝ) (a : Fin d.toNat) (s : ℕ) :
    increment D u ((s:ℝ)/R) a = scaledStep D R u a s ^ 2 / (s:ℝ)^2 := by
  simp only [increment,delta,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]
  rw [scaledStep,mul_pow,shiftSize,lp_square ((shift_mem hu _).sub hu)]
  simp only [shift,Pi.sub_apply,inv_div,div_pow]
  ring

omit [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant] in
lemma averaged_nonneg (D : Geometry d X) (R : ℝ) (N S : ℕ) (u : X → Spinor) :
    0 ≤ averaged D R N S u :=
  Finset.sum_nonneg fun _ _ => block_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

lemma controlled_of_average (hu : MemLp u 2 D.vol) (hb : averaged D R N S u ≤ C) :
    Controlled D R N S (Real.sqrt C) u := by
  intro a
  rw [Real.sq_sqrt ((averaged_nonneg _ _ _ _ _).trans hb)]
  simp_rw [← increment_eq hu]
  exact (Finset.single_le_sum
    (f := fun i => blockAverage N S fun s => increment D u ((s:ℝ)/R) i)
    (fun _ _ => block_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (Finset.mem_univ a)).trans hb

def Modulus (D : Geometry d X) (M t : ℝ) (u : X → Spinor) :=
  ∀ v : Space d, shiftSize D.vol u (D.cover v) ≤ M * (‖v‖ + 3 * t)

lemma modulus_scaled (h : Mesh D R loc e) {g : V → Spinor} {T : Finset V} (hg : Off T g)
    (hN : 1 ≤ N) (hS : 1 ≤ S) (hb : averaged D R N S (scaled d R loc g) ≤ C) :
    Modulus D (d.toNat * (100 * Real.sqrt C)) (2^N*S/R) (scaled d R loc g) :=
  shift_bound h (scaled_mem h hg) hN hS (Real.sqrt_nonneg _)
    (controlled_of_average (scaled_mem h hg) hb)

omit [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant] in
lemma scaled_meas (h : Mesh D R loc e) {g : V → Spinor} {T : Finset V} (hg : Off T g) :
    Measurable (scaled d R loc g) := by
  have hm : Measurable (fun x => g (loc x)) := by
    rw [sum_cells loc hg]
    exact Finset.measurable_fun_sum _ fun z _ => measurable_const.indicator (h.meas z)
  exact (measurable_const (a := Real.sqrt (R^d.toNat))).smul hm

variable [TopologicalSpace X] [OpensMeasurableSpace X] {f : ℕ → X → Spinor} {M : ℝ} {t : ℕ → ℝ}

omit [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant] in
theorem small_shifts (ha : Growth.Atlas D R) (hr : 0 < R) (hm : 0 ≤ M)
    (ht : Tendsto t atTop (𝓝 0)) (hf : ∀ n, Modulus D M (t n) (f n)) :
    SmallShifts D.vol f := by
  intro ε hε
  let r := min R (ε/(4*(M+1)))
  have hp : 0 < r := lt_min hr (by positivity)
  obtain ⟨_,hd,_⟩ := ha.around 0
  refine ⟨localBall D 0 r,hd.measurable _ _,(hd.locallyFinite _ _).ne,?_,?_⟩
  · rw [ha.ball_volume _ hp (min_le_left _ _)]
    exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
      measure_ball_lt_top.ne) (by positivity)
  filter_upwards [ht.eventually_lt_const hp] with n hn
  rintro _ ⟨v,hv,rfl⟩
  have hv' : ‖v‖ < r := by simpa using hv
  refine (hf n v).trans ((mul_le_mul_of_nonneg_left
    (show ‖v‖ + 3*t n ≤ 4*r by linarith only [hn,hv']) hm).trans ?_)
  have hh := (le_div_iff₀ (by positivity : 0 < 4*(M+1))).mp
    (show r ≤ ε/(4*(M+1)) from min_le_right _ _)
  linarith only [hh,hp]

end Discrete

end HubbardRegion
