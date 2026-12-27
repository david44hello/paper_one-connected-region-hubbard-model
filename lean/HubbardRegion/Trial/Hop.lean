-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Dressed
public import HubbardRegion.Pieces.Overlap

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} {J : ℝ}

open Pieces.ProductState Pieces.Overlap

def common (x y : V) := (Finset.univ.erase x).erase y

variable {U : Finset V → V → Spinor} {x y : V}

lemma overlap (hxy : x ≠ y) {Y : Finset V} (hx : x ∉ Y) (hy : y ∉ Y) :
    (∏ z, ⟪assigned U (insert y Y) z, assigned U (insert x Y) (Equiv.swap x y z)⟫_ℂ) =
    ⟪U (insert x Y) y,U (insert y Y) x⟫_ℂ *
    ∏ z ∈ common x y, ⟪assigned U (insert y Y) z, assigned U (insert x Y) z⟫_ℂ := by
  have hy' : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxy.symm,Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),← Finset.mul_prod_erase _ _ hy',
    Equiv.swap_apply_left,Equiv.swap_apply_right]
  have hx1 : x ∉ insert y Y := by simp [hxy,hx]
  have hy1 : y ∉ insert x Y := by simp [hxy.symm,hy]
  have hh : ⟪assigned U (insert y Y) x, assigned U (insert x Y) y⟫_ℂ =
      ⟪U (insert x Y) y,U (insert y Y) x⟫_ℂ := by
    simp only [assigned,ite_eq_right hx1,ite_eq_right hy1,prod_conj]
  have hz : ⟪assigned U (insert y Y) y, assigned U (insert x Y) x⟫_ℂ = 1 := by
    simp [assigned,inner_self_eq_norm_sq_to_K,up_norm]
  rw [hh,hz,one_mul]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun z h => ?_)
  obtain ⟨h1,h2⟩ := Finset.mem_erase.mp h
  rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp h2).1 h1]

def remote (U : Finset V → V → Spinor) (Y : Finset V) (x y : V) :=
  ∏ z ∈ common x y, ⟪assigned U (insert y Y) z, assigned U (insert x Y) z⟫_ℂ

def diffSpin (U : Finset V → V → Spinor) (Y : Finset V) (x y : V) :=
  ∑ z ∈ common x y, ‖assigned U (insert y Y) z - assigned U (insert x Y) z‖^2

def diffInner (U : Finset V → V → Spinor) (Y : Finset V) (x y : V) :=
  ∑ z ∈ common x y, ‖1-⟪assigned U (insert y Y) z, assigned U (insert x Y) z⟫_ℂ‖

def hop (sg : V → V → ℝ) (F : Finset V → ℂ) (U : Finset V → V → Spinor)
    (Y : Finset V) (x y : V) :=
  sqn (fun σ => amp sg (trialSpin F U) Y y σ -
    amp sg (trialSpin F U) Y x (swapCfg x y σ))

lemma hop_main (sg : V → V → ℝ) (F : Finset V → ℂ) (hu : ∀ X z, ‖U X z‖ = 1)
    (Y : Finset V) (hxy : x ≠ y) {δ : ℝ} (hd : 0 < δ) :
    let p := amp sg F Y x • U (insert y Y) x
    let q := amp sg F Y y • U (insert x Y) y
    hop sg F U Y x y ≤ (1+δ)*‖q-p‖^2 +
      ‖amp sg F Y x‖^2 * (diffSpin U Y x y + (1+δ⁻¹) * diffInner U Y x y ^ 2) := by
  intro p q
  have he : hop sg F U Y x y =
      ‖p‖^2 + ‖q‖^2 - 2 * (⟪q,p⟫_ℂ * remote U Y x y).re := by
    rw [hop,hop_value _ _ hu]
    simp only [p,q,norm_smul,hu,mul_one,inner_smul_left,inner_smul_right]
    by_cases hx : x ∈ Y
    · have hz : amp sg F Y x = 0 := by simp [amp,hx]
      simp [hz]
    by_cases hy : y ∈ Y
    · have hz : amp sg F Y y = 0 := by simp [amp,hy]
      simp [hz]
    rw [overlap hxy hx hy]
    unfold remote
    congr 3
    ring
  refine he.trans_le ((main_error p q (remote U Y x y) δ hd).trans ?_)
  have hp : ‖p‖ = ‖amp sg F Y x‖ := by simp [p,hu,norm_smul]
  rw [hp]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  obtain ⟨h1,h2⟩ := product_control _ _ (assigned_unit hu (insert y Y))
    (assigned_unit hu (insert x Y)) (common x y)
  have h3 : ‖1-remote U Y x y‖ ≤ diffInner U Y x y := h1
  have h4 : 2*(1-(remote U Y x y).re) ≤ diffSpin U Y x y + diffInner U Y x y ^ 2 := h2
  linarith only [h4,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2)
    (inv_pos.mpr hd).le]

end Trial

end HubbardRegion
