-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Grid

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Resistor Discrete
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

variable {X : Type} [MeasurableSpace X] {D : Geometry d X} {O K : Set X}

lemma coord_size {x : Space d} {r : ℝ} (hr : 0 ≤ r) (hx : ∀ a, |x a| ≤ r) :
    ‖x‖ ≤ Real.sqrt d.toNat * r := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt d.toNat * r),
    EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt (by positivity)]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sq_abs] using
    Finset.sum_le_sum (s := Finset.univ) (fun a _ => pow_le_pow_left₀ (abs_nonneg _) (hx a) 2)

def anchor (r : ℝ) (x : Space d) := r⁻¹ • vec (locate d r x)

lemma anchor_near {r : ℝ} (hr : 0 < r) (x : Space d) :
    dist x (anchor r x) ≤ Real.sqrt d.toNat * r⁻¹ := by
  rw [dist_eq_norm]
  apply coord_size (inv_nonneg.mpr hr.le)
  intro a
  simp only [anchor,vec,locate,PiLp.sub_apply,PiLp.smul_apply,PiLp.toLp_apply,smul_eq_mul]
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ hr).mp <;>
    simp only [mul_sub,mul_neg,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] <;>
    linarith only [Int.floor_le (r*x a),Int.lt_floor_add_one (r*x a)]

lemma anchor_limit (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop) (x : Space d) :
    Tendsto (fun n => anchor (k n) x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (show Tendsto (fun n => Real.sqrt d.toNat * (k n)⁻¹) atTop (𝓝 0) by
      simpa using hk.inv_tendsto_atTop.const_mul (Real.sqrt d.toNat))
  rw [dist_comm]
  exact anchor_near (hp n) x

lemma anchor_bounded (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (c : X → Space d) (hb : Bornology.IsBounded (c '' O)) :
    ∃ W : Set (Space d), IsCompact W ∧ ∀ᶠ n in atTop, ∀ x ∈ O, anchor (k n) (c x) ∈ W := by
  obtain ⟨M,hM⟩ := hb.subset_closedBall 0
  refine ⟨_,isCompact_closedBall (0 : Space d) (M+Real.sqrt d.toNat),?_⟩
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with n hn
  intro x hx
  apply Metric.mem_closedBall.mpr
  rw [dist_comm]
  exact (dist_triangle _ (c x) _).trans (add_le_add (by
    rw [dist_comm]; exact Metric.mem_closedBall.mp (hM ⟨x,hx,rfl⟩))
    ((anchor_near (hp n) _).trans (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hn))))

lemma shifted_small (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop) (w : Lattice d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x : Space d, dist x (anchor (k n) x + (k n)⁻¹ • vec w) < δ := by
  have ht : Tendsto (fun n => Real.sqrt d.toNat * (k n)⁻¹ + ‖(k n)⁻¹ • vec w‖) atTop (𝓝 0) := by
    simpa using (hk.inv_tendsto_atTop.const_mul (Real.sqrt d.toNat)).add
      (hk.inv_tendsto_atTop.smul_const (vec w)).norm
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  intro x
  exact lt_of_le_of_lt ((dist_triangle _ (anchor (k n) x) _).trans
    (add_le_add (anchor_near (hp n) x) (by simp))) hn

lemma vec_add (x y : Lattice d) : vec (x+y) = vec x + vec y := by
  ext
  simp [vec]

end Trial

end HubbardRegion
