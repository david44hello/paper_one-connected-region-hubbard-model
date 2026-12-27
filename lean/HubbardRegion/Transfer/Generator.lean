-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.States
public import HubbardCoexistence.Phys.HubLocal.Energy
public import HubbardCoexistence.Phys.Bridge

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Block
open HubbardCoexistence.Phys HubbardCoexistence.Phys.Rot
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} {U : ℝ}

/-- Compression to the subspace with no double occupancy. -/
def cut (V : Type) [Fintype V] [DecidableEq V] : Matrix (TagConf V) (TagConf V) ℝ :=
  Matrix.diagonal fun c => if NoDouble c.2 then 1 else 0

lemma cut_adj : (cut V)ᴴ = cut V := by
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, cut, Matrix.diagonal_transpose]

lemma cut_le : ‖cut V‖ ≤ 1 := by
  rw [cut, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro c
  split_ifs <;> simp

variable (s : SignRule (V × Fin 2))

lemma lowering_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    Vop s G (-1) * cut V = 0 := by
  rw [Vop, neg_mul, Finset.sum_mul, Finset.sum_eq_zero, neg_zero]
  intro b _
  ext c' c
  rw [cut, Matrix.mul_diagonal, hopM_apply, Matrix.zero_apply]
  by_cases hc : NoDouble c.2
  · have ht : ¬ HopCond (-1) b c := by
      rintro ⟨h1, _, _, h2⟩
      simp only [show (-1 : SignType) ≠ 1 by decide, show (-1 : SignType) ≠ 0 by decide,
        false_and, false_or, or_false, true_and] at h2
      exact not_noDouble_of_mem ((by decide : ∀ i : Fin 2, i ≠ 1 - i) _) h1 h2.2.1 hc
    simp [ht]
  · simp [hc]

lemma comm_bound (hG : DegLe G Δ) :
    ‖cm (Vop s G (-1)) (Vop s G 1)‖ ≤ 32 * Δ ^ 2 * Fintype.card V := by
  rw [cm_vop, cm_sum_sum _ Touch _ _ (cm_hopM s _ _)]
  have hrow (b : Bond V) :
      ‖∑ b' ∈ bonds G with Touch b b', cm (hopM s (-1) b) (hopM s 1 b')‖ ≤ 16 * Δ := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ b' ∈ bonds G with Touch b b', (2 : ℝ) := by
        refine Finset.sum_le_sum fun b' _ => ?_
        rw [cm]
        refine (norm_sub_le _ _).trans ?_
        linarith only [hopM_mul_norm_le s (-1) 1 b b', hopM_mul_norm_le s 1 (-1) b' b]
      _ ≤ 16 * Δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc : (((bonds G).filter fun b' => Touch b b').card : ℝ) ≤ 8 * Δ :=
          by exact_mod_cast card_touch_le hG b
        linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => hrow b).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (card_bonds_le hG) (by positivity)).trans (le_of_eq ?_)
  ring

lemma gen_cut (hG : DegLe G Δ) : ‖genM s G * cut V‖ ≤ 6 * Δ * Real.sqrt (Fintype.card V) := by
  have hid : (genM s G * cut V)ᴴ * (genM s G * cut V) =
      cut V * cm (Vop s G (-1)) (Vop s G 1) * cut V := by
    rw [genM, sub_mul, lowering_zero, sub_zero, Matrix.conjTranspose_mul, cut_adj,
      Matrix.conjTranspose_eq_transpose_of_trivial, vop_transpose, cm, mul_sub, sub_mul]
    simp only [mul_assoc, lowering_zero, mul_zero, sub_zero]
  have h := norm_mul_le (cut V * cm (Vop s G (-1)) (Vop s G 1)) (cut V)
  rw [← hid, Matrix.l2_opNorm_conjTranspose_mul_self] at h
  have h' := h.trans (mul_le_mul (norm_mul_le _ _) cut_le (norm_nonneg _) (by positivity))
  have h'' := h'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul cut_le (comm_bound s hG) (norm_nonneg _) zero_le_one) zero_le_one)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [h'', show 0 ≤ (Δ : ℝ) ^ 2 * Fintype.card V by positivity]

lemma cut_gen (hG : DegLe G Δ) : ‖cut V * genM s G‖ ≤ 6 * Δ * Real.sqrt (Fintype.card V) := by
  rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, cut_adj,
    Matrix.conjTranspose_eq_transpose_of_trivial, genM_transpose, neg_mul, norm_neg]
  exact gen_cut s hG

end Block

end HubbardRegion
