-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Spin

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature

variable {C D δ K R X Y Z η : ℝ} {j : ℕ}

def total (C D δ : ℝ) := (1+C*δ)*(1+D*δ) - 1 + C*D*δ + D*δ + C*δ

lemma small (C D : ℝ) (j : ℕ) (hc : 1 ≤ C) (hd : 1 ≤ D) (he : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < 1/C ∧ δ < 1/D ∧ total C D δ ≤ η ∧ total C D δ * j ≤ η := by
  have cp : 0 < C := by linarith
  have dp : 0 < D := by linarith
  have h : Continuous (total C D) := by unfold total; fun_prop
  have ht := h.tendsto 0
  rw [show total C D 0 = 0 by simp [total]] at ht
  have hu := ht.mul_const (j:ℝ)
  rw [zero_mul] at hu
  have hh := (eventually_lt_nhds (show 0 < 1/C by positivity)).and
    ((eventually_lt_nhds (show 0 < 1/D by positivity)).and
      ((ht.eventually_lt_const he).and (hu.eventually_lt_const he)))
  obtain ⟨x,hx,h1,h2,h3,h4⟩ :=
    (eventually_mem_nhdsWithin.and (hh.filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _))).exists
  exact ⟨x,hx,h1,h2,h3.le,h4.le⟩

lemma absorb (hc : 1 ≤ C) (hd : 1 ≤ D) (hδ : 0 < δ) (hr : 0 < R) (hk : 0 ≤ K)
    (he : total C D δ ≤ η) (he' : total C D δ * j ≤ η)
    (hx : X ≤ (1+D*δ)*K + D*δ*(R⁻¹)^2*j)
    (hy : δ*Y ≤ D*δ*(K+(R⁻¹)^2*j))
    (hz : Z ≤ D*δ*(K+(R⁻¹)^2*j)) :
    R^2 * ((1+C*δ)*X + C*δ*(Y + (R⁻¹)^2*j) + Z) ≤ (1+η)*(R^2*K) + η := by
  have hc' : 0 < C := by linarith
  have hd' : 0 < D := by linarith
  let m := (R⁻¹)^2*(j:ℝ)
  have h1 : (1+C*δ)*X + C*δ*(Y + (R⁻¹)^2*j) + Z ≤ (1+total C D δ)*K + total C D δ * m := by
    unfold total m
    linarith only [hz,mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1+C*δ),
      mul_le_mul_of_nonneg_left hy hc'.le,show 0 ≤ C*δ*K by positivity,
      show 0 ≤ C*δ*(R⁻¹)^2*j by positivity]
  refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
  have hm : R^2*m = j := by unfold m; field_simp
  rw [mul_add,mul_left_comm _ _ K,mul_left_comm _ _ m,hm]
  exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl he) (by positivity)) he'

end Cubature
end HubbardRegion
