-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.Capture

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large
open HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec5
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {W R M E ε : ℝ}

variable {Q : Box d.toNat} {σ : State Q}
open HubbardSurface.CellMeas

open Mixture Readout Orbital Relocate Discrete
variable {B : ℕ} {p : Space d}

def innerCube (p : Space d) (W : ℝ) := {x : Space d | ∀ a, |x a - p a| ≤ W/6}

lemma innerCube_meas (p : Space d) (W : ℝ) : MeasurableSet (innerCube p W) := by
  simp only [innerCube,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => isClosed_le
    (((PiLp.continuous_apply 2 _ i).sub continuous_const).abs) continuous_const |>.measurableSet

lemma locate_inside (hr : 0 < R) (hw : 30 ≤ W*R) {x : Space d} (hx : x ∈ innerCube p W) :
    withinCube p W R (locate d R x) := by
  intro i
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hx i)
  unfold locate
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hr,sub_le_iff_le_add,div_le_iff₀ hr]
  constructor <;> linarith only [hw,Int.floor_le (R*x i),Int.lt_floor_add_one (R*x i),
    mul_le_mul_of_nonneg_right h₁ hr.le,mul_le_mul_of_nonneg_right h₂ hr.le]

lemma den_int {K : Kernel (Lattice d)} (hK : AdmissibleKernel K) (hr : 0 < R) :
    Integrable (dens d K R (locate d R)) volume :=
  (memLp_one_iff_integrable.mp ((mesh_whole d hr).mem (diag_off hK) 1)).const_mul _

lemma captured_ge {K : Kernel (Lattice d)} (hK : AdmissibleKernel K) (hr : 0 < R) (hw : 30 ≤ W*R)
    (p : Space d) :
    (∫ x in innerCube p W, dens d K R (locate d R) x) ≤ captured p W R K := by
  classical
  let f := fun z => if withinCube p W R z then (K.Γ z z).trace.re else 0
  have hf : Off K.sites f := fun z hz => by simp [f,diag_off hK z hz]
  have hm := mesh_whole d hr
  have hi : Integrable (fun x => R^d.toNat • f (locate d R x)) volume :=
    (memLp_one_iff_integrable.mp (hm.mem hf 1)).const_mul (R^d.toNat)
  have hn (x : Space d) : 0 ≤ R^d.toNat • f (locate d R x) := by
    rw [smul_eq_mul]
    refine mul_nonneg (by positivity) ?_
    unfold f
    split
    · obtain ⟨_,_,_,h⟩ := resolve hK
      rw [h.diagonal]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (h.weights i).1.le (sq_nonneg _)
    exact le_rfl
  have he : (∫ x, R^d.toNat • f (locate d R x)) = captured p W R K := by
    rw [captured,Finset.sum_filter]
    exact hm.scaled_integral hf
  rw [← he]
  refine le_trans ?_ (setIntegral_le_integral hi (s := innerCube p W) (Eventually.of_forall hn))
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (innerCube_meas p W)] with x hx
  simp [dens,f,locate_inside hr hw hx]

lemma captured_limit {R : ℕ → ℝ} {K : ℕ → Kernel (Lattice d)} {v : Space d → ℝ}
    {b : ℕ → ℝ} {a : ℝ} (hr : ∀ n, 0 < R n) (ht : Tendsto R atTop atTop)
    (hK : ∀ n, AdmissibleKernel (K n))
    (hl : Tendsto (fun n => eLpNorm (dens d (K n) (R n) (locate d (R n)) - v) 1 volume)
      atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 a)) (hW : 0 < W)
    (hc : ∀ n p, b n + captured p W (R n) (K n) ≤ j) (p : Space d) :
    a + (∫ x in innerCube p W, v x) ≤ j := by
  have he : Tendsto (fun n => ∫ x in innerCube p W, dens d (K n) (R n) (locate d (R n)) x)
      atTop (𝓝 (∫ x in innerCube p W, v x)) := by
    refine tendsto_integral_of_L1' _ (Eventually.of_forall fun n => (den_int (hK n) (hr n)).integrableOn) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self)
  apply le_of_tendsto (hb.add he)
  filter_upwards [ht.eventually (eventually_ge_atTop (30/W))] with n hn
  exact le_trans (add_le_add le_rfl (captured_ge (hK n) (hr n) ((div_le_iff₀' hW).mp hn) p))
    (hc n p)

end Large

end HubbardRegion
