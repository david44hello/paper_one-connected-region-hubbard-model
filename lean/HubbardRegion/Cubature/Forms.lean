-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Raw
public import HubbardRegion.Cubic.Body.TorQ
public import HubbardRegion.Plane.Body.TorForm

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture Readout Orbital Discrete HubbardDoping.Body
variable {d : Dim} {s : Sample} {j k : ℕ}
  {sg : Sites d s → Sites d s → ℝ} {f : Finset (Sites d s) → ℂ} {χ : Sites d s → Spinor}

open HubbardDoping.Spin

def vec (u : Fin 2 → ℂ) : Spinor := WithLp.toLp 2 u

lemma ip_eq (u v : Fin 2 → ℂ) : ⟪vec u,vec v⟫_ℂ = ip u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

lemma unit_vec {u : Fin 2 → ℂ} (h : ip u u = 1) : ‖vec u‖ = 1 := by
  rw [← ip_eq,inner_self_eq_norm_sq_to_K] at h
  have hh := congrArg Complex.re h
  simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re,
    Complex.one_re] at hh
  nlinarith [norm_nonneg (vec u)]

lemma vec_norm (u : Fin 2 → ℂ) : ‖vec u‖^2 = ∑ i, ‖u i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma vec_shift (a b : ℂ) (u v : Fin 2 → ℂ) :
    b • vec v - a • vec u = vec ((fun i => v i * b) - fun i => u i * a) := by
  ext i
  simp [vec,mul_comm]

lemma vec_act (u v : Fin 2 → ℂ) : act (outer (vec u)) (vec v) =
    vec (Matrix.mulVec (Matrix.vecMulVec u (star u)) v) := rfl

section
open HubbardTexture
variable [HubbardTexture.Tuning]

lemma local_cubic {u : Fin 2 → ℂ} (hu : ip u u = 1) (v : Fin 2 → ℂ) :
    endpoint (outer (vec u)) slopeA (vec v) = sharp_formA u v := by
  rw [endpoint,act_outer,ip_eq,norm_smul,unit_vec hu,mul_one,vec_norm]
  rfl

omit [HubbardTexture.Tuning] in
lemma scale_cubic (n t : ℕ) (g : ℕ → ℝ) :
    blockAverage n t g = HubbardTexture.scaleAvg n t g := by
  simp only [HubbardTexture.scaleAvg,blockAverage,pow_succ',mul_assoc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    one_div,inv_mul_eq_div]

end

section
open HubbardPlane
variable [HubbardPlane.Tuning]

lemma local_plane (δ : ℝ) {u w : Fin 2 → ℂ} (hu : ip u u = 1) (hw : ip w w = 1)
    (v : Fin 2 → ℂ) :
    edge (outer (vec u)) (outer (vec w)) slopeA (vec v) ≤
      sharp_formXY δ (chiP u) (chiP w) v := by
  unfold sharp_formXY
  split
  · simp only [edge,endpoint,vec_act,vec_norm,chiP,sq2,slopeT]
    exact le_of_eq (by ring)
  · have ha (z : Fin 2 → ℂ) (hz : ip z z = 1) :
        endpoint (outer (vec z)) slopeA (vec v) ≤ ‖vec v‖^2 := by
      have h := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (outer_contract (unit_vec hz) (vec v)) 2)
        (sub_nonneg.mpr slope_one)
      unfold endpoint
      linarith only [h]
    rw [edge,← show ‖vec v‖^2 = sq2 v from vec_norm _]
    linarith only [ha u hu,ha w hw]
end

end Cubature

end HubbardRegion
