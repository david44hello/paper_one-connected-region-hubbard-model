-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Crowd

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} {J : ℝ}

namespace Rotation

variable (U : Rotation V) {r δ : ℝ} {m : ℕ}

def leakage (j : ℕ) (r : ℝ) (Y : Finset V) (x : V) (A : ℂ) :=
  ‖A‖^2 * (r^4 + j*U.crowd Y x)

lemma norm_shift (p q p' q' : Spinor) (hd : 0 < δ) :
    ‖q-p‖^2 ≤ (1+δ)*‖q'-p'‖^2 + (1+δ⁻¹) * (2*(‖p-p'‖^2 + ‖q-q'‖^2)) := by
  have h := Orbital.weighted (q'-p') ((q-q')-(p-p')) hd
  rw [show (q'-p')+((q-q')-(p-p')) = q-p by abel] at h
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖q-q'‖-‖p-p'‖)]

lemma endpoint_shift {y : V} {Y : Finset V} (hy : y ∉ Y)
    (hY : Y.card+1 = j) (hs : U.small j m r) (x : V) (A : ℂ) :
    ‖A • U.spin (insert y Y) x - A • U.first y x‖^2 ≤ 2 * U.leakage j r Y x A := by
  rw [← smul_sub,norm_smul,mul_pow,leakage,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (U.endpoint_error hy hY hs x) (sq_nonneg _)

def moving (x y : V) (A B : ℂ) := ‖B • U.first x y - A • U.first y x‖^2

def tail (x y : V) := ∑ z ∈ common x y, ‖U.turn y z - U.turn x z‖^2

def remainder (m : ℕ) (δ r : ℝ) := (1+δ⁻¹)*(8*m*r^2)^2

def ampCost (j m : ℕ) (δ r : ℝ) (Y : Finset V) (x y : V) (A B : ℂ) :=
  (1+δ)^2 * U.moving x y A B +
    4*(1+δ)*(1+δ⁻¹)*(U.leakage j r Y x A + U.leakage j r Y y B) +
    ‖A‖^2 * (U.tail x y + remainder m δ r)

lemma ampCost_base (j m : ℕ) (hd : 0 < δ) (r : ℝ)
    (Y : Finset V) (x y : V) (A B : ℂ) :
    U.moving x y A B ≤ U.ampCost j m δ r Y x y A B := by
  have hl (x : V) (A : ℂ) : 0 ≤ U.leakage j r Y x A :=
    mul_nonneg (sq_nonneg _) (add_nonneg (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) (U.crowd_nonneg _ _)))
  have ht : 0 ≤ U.tail x y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr : 0 ≤ remainder m δ r := by unfold remainder; positivity
  have ht' : 0 ≤ U.moving x y A B := sq_nonneg _
  have := hl x A
  have := hl y B
  exact ((le_mul_of_one_le_left ht' (one_le_pow₀ (by linarith : 1 ≤ 1+δ))).trans
    (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))

lemma zero_case (x y : V) (A B : ℂ) (hz : A = 0 ∨ B = 0) :
    ‖A‖^2 + ‖B‖^2 ≤ U.moving x y A B := by
  have hn (x y) : 1 ≤ ‖U.first x y‖ := tilt_lb (U.unit y) (U.perp x y)
  rcases hz with rfl|rfl
  · simp only [moving,zero_smul,sub_zero,norm_zero,zero_pow two_ne_zero,zero_add,norm_smul]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (le_mul_of_one_le_right (norm_nonneg _) (hn x y)) 2
  simp only [moving,zero_smul,zero_sub,norm_neg,norm_zero,zero_pow two_ne_zero,add_zero,norm_smul]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_right (norm_nonneg _) (hn y x)) 2

lemma pointwise (sg : V → V → ℝ) (F : Finset V → ℂ)
    (hf : ∀ X, X.card ≠ j → F X = 0) (hs : U.small j m r)
    (Y : Finset V) {x y : V} (hxy : x ≠ y) (hd : 0 < δ) :
    hop sg F U.spin Y x y ≤ U.ampCost j m δ r Y x y (amp sg F Y x) (amp sg F Y y) := by
  by_cases hz : amp sg F Y x = 0 ∨ amp sg F Y y = 0
  · refine le_trans ?_ ((U.zero_case x y _ _ hz).trans (U.ampCost_base j m hd r Y x y _ _))
    rw [hop,hop_value _ _ U.spin_unit]
    rcases hz with h|h <;> simp [h]
  obtain ⟨ha,hb⟩ := not_or.mp hz
  have hx : x ∉ Y := fun h => ha (by simp [amp,h])
  have hy : y ∉ Y := fun h => hb (by simp [amp,h])
  have hY : Y.card+1 = j := by
    by_contra h
    exact ha (by simp [amp,hx,hf _ (show (insert x Y).card ≠ j by
      rwa [Finset.card_insert_of_notMem hx])])
  let A := amp sg F Y x
  let B := amp sg F Y y
  refine (hop_main _ _ U.spin_unit Y hxy hd).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left (add_le_add (U.delta_spin hx hy)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ => norm_nonneg _) (U.delta_inner hx hy hY hs) 2)
        (by positivity))) (sq_nonneg _)))
  have h := (norm_shift (A • U.spin (insert y Y) x) (B • U.spin (insert x Y) y)
    (A • U.first y x) (B • U.first x y) hd).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add (U.endpoint_shift hy hY hs x A)
        (U.endpoint_shift hx hY hs y B)) (by norm_num)) (by positivity)))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+δ)).trans_eq ?_
  unfold moving
  dsimp only [A,B]
  ring

end Rotation
end Trial

end HubbardRegion
