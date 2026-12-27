-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.Window
public import HubbardRegion.Mixture.Mean

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large
open HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec5
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {W R M E ε : ℝ}


variable {τ γ g C δ : ℝ}

open Mixture

/-- Combine the localization errors in the observation, particle count and energy. -/
lemma expected {m : ℕ} {y loss P I : ℝ}
    (hj : 1 ≤ j) (hτ : 0 < τ) (hg : 0 < g) (hδ : 0 < δ)
    (p T B E H : Fin m → ℝ) (hw : Weights p)
    (h : ∀ a, cost (whole d) j + τ / j * ((j:ℝ) - T a - B a) ≤
      R^2 * E a + 2*γ*j + τ*ε + (cost (whole d) 1 + g) * H a)
    (hE : mean p E - loss ≤ y) (hL : R^2 * loss ≤ δ / 2)
    (hH : mean p H ≤ δ) (hB : mean p B ≤ δ * j)
    (hT : |I - (j:ℝ)⁻¹ * mean p T| ≤ δ) (hP : I ≤ P) :
    cost (whole d) j + τ * (1-P) ≤ R^2 * y + 2*γ*j + τ*ε +
      (1 + cost (whole d) 1 + g + 2*τ) * δ := by
  have ha := hw.mono h
  simp only [mean_add,mean_sub,mean_scale,hw.const] at ha
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hT' : τ / j * mean p T ≤ τ * (P + δ) := by
    rw [div_eq_mul_inv,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hT).1,hP]) hτ.le
  have hB' := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ τ / j)
  rw [← mul_assoc,mul_right_comm _ _ (j:ℝ),div_mul_cancel₀ _ hj'.ne'] at hB'
  have hc := cost_nonnegative (whole d) 1
  have hl := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ cost (whole d) 1 + g)
  have he := mul_le_mul_of_nonneg_left hE (sq_nonneg R)
  rw [mul_sub,mul_sub,div_mul_cancel₀ _ hj'.ne'] at ha
  linarith only [ha,hT',hB',hl,he,hL,hδ]

lemma long_cut (_hj : 1 ≤ j) (hW : 0 < W) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ 2*C*j ≤ δ*M ∧ ∀ R : ℝ, 1 ≤ R →
      let t := ⌈R⌉₊ + ⌈W*R⌉₊
      let q := ⌈M*R⌉₊
      t ≤ q ∧ C * ((t:ℝ) / q) ≤ δ := by
  let M := max (max (3+W) (2*C*j / δ)) (C*(3+W)/δ)
  have hw : 3+W ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hm : 1 ≤ M := by linarith
  have h₁ : 2*C*j ≤ δ*M := (div_le_iff₀' hδ).mp
    ((le_max_right _ _).trans (le_max_left _ _))
  have h₂ : C*(3+W) ≤ δ*M := (div_le_iff₀' hδ).mp (le_max_right _ _)
  refine ⟨M,hm,h₁,?_⟩
  intro R hR t q
  have hr : 0 < R := by linarith
  have ht : (t:ℝ) ≤ (3+W)*R := by
    unfold t
    push_cast
    linarith [Nat.ceil_lt_add_one hr.le,Nat.ceil_lt_add_one (mul_pos hW hr).le]
  have hq : M*R ≤ q := Nat.le_ceil _
  have hqp : (0:ℝ) < q := (mul_pos (by linarith) hr).trans_le hq
  have htq := ht.trans ((mul_le_mul_of_nonneg_right hw hr.le).trans hq)
  refine ⟨by exact_mod_cast htq,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hqp]
  exact (mul_le_mul_of_nonneg_left ht hC.le).trans (by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h₂ hr.le).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq hδ.le))

end Large

end HubbardRegion
