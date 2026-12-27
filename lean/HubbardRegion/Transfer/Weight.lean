-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Transfer.Register
public import HubbardRegion.Transfer.Flow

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

open HubLocal Compare
variable {X : TagConf V → ℂ} {ψ : Fock (V × Fin 2)} {g : TJConf V → ℝ} {j : ℕ} {err : ℝ}

lemma cost_kept (hg : IsLocalGauge G g) (hX : IsPull g G Δ U j err ψ X) (hG : DegLe G Δ)
    (hU : 0 < U) :
    expect (tJOp G (4 / U)) (kept X) ≤ eTJ G (4 / U) j * ‖kept X‖ ^ 2 + err := by
  let E := eTJ G (4 / U) j
  let Q := tjMat (stdSign V) G (4 / U)
  let gap := fun T : Conf V => qf Q (ens g X T) + Δ * T.card * nsq (ens g X T) -
    E * nsq (ens g X T)
  have he (T : Conf V) : 0 ≤ gap T := by
    by_cases h0 : ens g X T = 0
    · simp [gap, h0, qf, nsq]
    obtain ⟨η, hη⟩ := Function.ne_iff.mp h0
    have hc : (holes η).card = j + T.card := by
      by_contra hc
      exact hη (hX.supp T η hc)
    have hfill := tj_fill_many (stdSign V) hG (J := 4 / U) (by positivity) j T.card
      (hc ▸ Finset.card_le_univ (holes η))
    have hl := mul_le_mul_of_nonneg_right hfill (nsq_nonneg (ens g X T))
    have hb := bot_mul_nsq_le Q _ (hX.supp T)
    unfold gap E eTJ
    dsimp only [Q] at *
    linarith only [hl, hb]
  have hs : ∑ T, gap T ≤ err := by
    unfold gap
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hX.total, mul_one]
    exact sub_le_iff_le_add'.mpr hX.high
  have hx := (Finset.single_le_sum (f := gap) (fun T _ => he T) (Finset.mem_univ ∅)).trans hs
  rw [Pinned.expect_tJ hg.toIsVacancyGauge (kept_proj _), kept_gauge hX.marks,
    ← kept_weight hg hX]
  simpa only [gap, E, Q, Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, add_zero,
    sub_le_iff_le_add'] using hx

lemma norm_close (hX : IsPull g G Δ U j err ψ X) (hG : DegLe G Δ) (hU : 0 < U) :
    ‖projectionOp V ψ - kept X‖ ≤ 6 * Δ * Real.sqrt (Fintype.card V) / U := by
  have hr := rotation_complex _ hG hU X (HubLocal.lift ψ) hX.re_eq hX.im_eq
  rw [hX.norm, mul_one] at hr
  apply le_of_sq_le_sq _ (by positivity)
  refine le_trans ?_ hr
  rw [nsq, Fintype.sum_prod_type, Finset.sum_eq_single (∅ : Finset V)]
  · rw [EuclideanSpace.norm_sq_eq]
    apply le_of_eq
    refine Finset.sum_congr rfl fun S _ => ?_
    change ‖(if NoDouble S then ψ S else 0) - kept X S‖ ^ 2 =
      ‖if NoDouble S then HubLocal.lift ψ (∅, S) - X (∅, S) else 0‖ ^ 2
    by_cases hS : NoDouble S <;> simp [kept_coord, hS, HubLocal.lift]
  · intro T _ hT
    refine Finset.sum_eq_zero fun S _ => ?_
    simp [HubLocal.lift, hT, hX.marks (T,S) hT]
  · simp

end Block

end HubbardRegion
