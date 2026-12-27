-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Shape
public import HubbardSurface.Energy

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

lemma dilute {t : ℕ → Sample} (ht : Scaling d t atTop) (j : ℕ) (M B : ℝ) :
    ∀ᶠ n in atTop, M ≤ (t n).U ∧ B * (t n).R d ≤ (t n).L ∧ j ≤ torusSites d (t n).L ∧
      (j:ℝ) < rhoStarConst d * (t n).R d ^ (-d.toReal) * (torusSites d (t n).L : ℝ) := by
  have hrho := rhoStarConst_pos d
  filter_upwards [ht.1.eventually (eventually_ge_atTop (max 1 M)),
    ht.2.eventually (eventually_ge_atTop B),enough_sites ht one_pos (eventually_ge_atTop 1) j,
    ht.2.eventually (eventually_gt_atTop ((j:ℝ)/rhoStarConst d)),ht.2.eventually
      (eventually_ge_atTop 1)] with n hR hL hj hb hh
  obtain ⟨hr,hm⟩ := max_le_iff.mp hR
  have hp := (t n).R_pos d
  refine ⟨hm.trans ((le_self_pow₀ hr (by decide : (3:ℕ) ≠ 0)).trans (sample_U_large hr)),
    (le_div_iff₀ hp).mp hL,hj,?_⟩
  have hdim : d.toReal = (d.toNat:ℝ) := by cases d <;> norm_num [Dim.toReal,Dim.toNat]
  rw [hdim,Real.rpow_neg hp.le,Real.rpow_natCast,torusSites,Nat.cast_pow,mul_assoc,
    inv_mul_eq_div,← div_pow,← div_lt_iff₀' hrho]
  exact hb.trans_le (le_self_pow₀ hh (show d.toNat ≠ 0 by cases d <;> decide))

theorem energy_bounds (d : Dim) : ∃ c C : ℝ, Bounds d c C := by
  obtain ⟨c,C,hc,hC,h⟩ := Sec5Main.theorem_1_1_proved d
  obtain ⟨t,ht⟩ := expanding_family d
  refine ⟨c,C,hc,hC,fun j hj => ?_,fun j hj => ?_⟩
  · have hl := (((theorem_1_1 d j hj).1.2 t ht).2)
    have hu (ζ : ℝ) (hζ : 0 < ζ) : bulk d j + c * skin d j - ζ*j ≤ cost (whole d) j := by
      obtain ⟨M,B,_,_,ha⟩ := h ζ hζ
      refine ge_of_tendsto hl ?_
      filter_upwards [dilute ht j M B] with n hn
      exact (ha _ _ (t n).valid hn.1 hn.2.1).1 j hj hn.2.2.1 _ (Or.inr rfl)
    have hv : Continuous (fun ζ : ℝ => bulk d j + c * skin d j - ζ*j) := by fun_prop
    simpa using le_of_tendsto ((hv.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _)) (eventually_mem_nhdsWithin.mono hu)
  obtain ⟨M,B,_,_,ha⟩ := h 1 one_pos
  refine le_of_tendsto (((theorem_1_1 d j hj).1.2 t ht).2) ?_
  filter_upwards [dilute ht j M B] with n hn
  exact ((ha _ _ (t n).valid hn.1 hn.2.1).2 j hj hn.2.2.2).2

end Size

end HubbardRegion
