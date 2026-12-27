-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Observables

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ} {l : Period}

def spinBound (s : Sample) (g : C(Torus d l, ℝ)) :=
  28 * (d.toNat : ℝ) * ‖g‖ * s.ratio d ^ d.toNat

lemma exchange_norm (s : Sample) (g : C(Torus d l, ℝ)) (ψ : Fock (Sites d s × Fin 2)) :
    ‖exchangeTest s g ψ‖ ≤ spinBound s g * ‖ψ‖ := by
  classical
  have hr := s.R_pos d
  let val := fun x : Sites d s => g (embed (d := d) (s := s) l x)
  let w := fun x y => (val x + val y) / (4 * s.R d ^ d.toNat)
  let C := (2 * ‖g‖) / (4 * s.R d ^ d.toNat) * (28 * ‖ψ‖)
  have hw (x y : Sites d s) : ‖(w x y : ℂ)‖ ≤ (2 * ‖g‖) / (4 * s.R d ^ d.toNat) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold w
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * s.R d ^ d.toNat)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))
  have hw' (x y : Sites d s) : ‖((w x y : ℂ) • singletOp x y) ψ‖ ≤ C := by
    rw [LinearMap.smul_apply, norm_smul]
    exact mul_le_mul (hw x y) (norm_singletOp_le x y ψ) (norm_nonneg _) (by positivity)
  let nb := fun x : Sites d s => Finset.univ.filter fun y => (torusGraph d.toNat s.L).Adj x y
  have hx (x : Sites d s) :
      ‖(∑ y ∈ nb x, (w x y : ℂ) • singletOp x y) ψ‖ ≤ (2 * d.toNat : ℕ) * C := by
    rw [LinearMap.sum_apply]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun y _ => hw' x y)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, show (nb x).card = 2 * d.toNat from
      HubbardCoexistence.Phys.torus_degree d.toNat s.L (by have := s.valid.1; omega) x]
  unfold exchangeTest
  simp_rw [← Finset.sum_filter]
  rw [LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun x _ => hx x)).trans ?_)
  have hcard : Fintype.card (Sites d s) = s.L ^ d.toNat := by
    simp [Sites, Site]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  unfold spinBound Sample.ratio C
  push_cast
  rw [div_pow]
  apply le_of_eq
  field_simp
  ring

lemma joint_norm (s : Sample) (G : C(Points d l j, ℝ)) (g : C(Torus d l, ℝ))
    (ψ : Fock (Sites d s × Fin 2)) :
    ‖jointOp s G g ψ‖ ≤ (‖G‖ * spinBound s g) * ‖ψ‖ := by
  have h : 0 ≤ spinBound s g := by
    have hr := s.R_pos d
    unfold spinBound Sample.ratio
    positivity
  unfold jointOp
  rw [Module.End.mul_apply, Module.End.mul_apply, mul_assoc]
  refine (position_norm _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (exchange_norm _ _ _).trans (mul_le_mul_of_nonneg_left (projection_le _ _) h)

end HubbardRegion
