-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Growth.Compare
public import HubbardRegion.Existence.Maximum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Growth
open Ortho Variation Closure
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {x : X}

/-- Uniform control on the volume and the derivative of the cutoff. -/
def Cutoffs (D : Geometry d X) (j : ℕ) (R : ℝ) : Prop :=
  ∃ V K : ℝ, 0 < V ∧ 0 < K ∧ ∀ (p : Space d) (r : ℝ), 0 < r → r ≤ R →
    D.vol.real (localBall D p r) ≤ V*r^d.toNat ∧
    ∀ F : Field d X j, SobolevTuple D F →
      ∃ G, Trims D F G (localBall D p (r/2)) (localBall D p r) (K/r)

lemma mass_small {T : Set X} {V c r : ℝ} (hf : SobolevTuple D F)
    (ht : D.vol T < ⊤) (hv : D.vol.real T ≤ V*r^d.toNat)
    (hm : ∀ᵐ x ∂D.vol.restrict T, magnitude F x ≤ c*r) :
    (∫ x in T, density F x ∂D.vol) ≤ (c*r)^2 * (V*r^d.toNat) := by
  have hle : density F ≤ᵐ[D.vol.restrict T] (fun _ => (c*r)^2) := by
    filter_upwards [hm] with x hx
    rw [← sq_magnitude]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  refine (integral_mono_ae (density_integrable hf).integrableOn (integrableOn_const ht.ne)
    hle).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

lemma choose_c (d : Dim) {V K C A : ℝ} (hA : 0 < A) (hC : 0 < C) (Λ : ℝ) :
    ∃ c : ℝ, c ∈ Set.Ioo 0 1 ∧ c^2*V ≤ 1/2 ∧
      2*((d.toNat:ℝ)*K^2 + |Λ|)*c^2*V ≤ A / (4*C*4^d.toNat) := by
  have h₁ : Continuous (fun c : ℝ => c^2*V) := by fun_prop
  have h₂ : Continuous (fun c : ℝ => 2*((d.toNat:ℝ)*K^2 + |Λ|)*c^2*V) := by fun_prop
  have he : ∀ᶠ c : ℝ in 𝓝[>] 0, c ∈ Set.Ioo 0 1 ∧ c^2*V ≤ 1/2 ∧
      2*((d.toNat:ℝ)*K^2 + |Λ|)*c^2*V ≤ A / (4*C*4^d.toNat) := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),
      (h₁.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.eventually_lt_const
        (show (0:ℝ)^2*V < 1/2 by norm_num),
      (h₂.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto.eventually_lt_const
        (show 2*((d.toNat:ℝ)*K^2 + |Λ|)*0^2*V < A / (4*C*4^d.toNat) by
          simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul]
          positivity)] with c hc hc' h₁' h₂'
    exact ⟨⟨hc,hc'⟩,h₁'.le,h₂'.le⟩
  exact he.exists

lemma scale_compare (n : ℕ) {r V K C A c Λ m s : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hV : 0 < V) (hC : 0 < C) (hA : 0 < A)
    (hc : 2*((n:ℝ)*K^2+|Λ|)*c^2*V ≤ A / (4*C*4^n))
    (hm : m ≤ (c*r)^2 * (V*r^n)) (hm0 : 0 ≤ m)
    (hs : A*s ≤ 2*((n:ℝ)*(K/r)^2+Λ)*m) :
    C / (r/4)^n * s ≤ 1/4 := by
  have ht : A*s ≤ A / (4*C*4^n) * r^n := by
    refine hs.trans ((mul_le_mul_of_nonneg_right (show 2*((n:ℝ)*(K/r)^2+Λ) ≤
      2*((n:ℝ)*(K/r)^2+|Λ|) by linarith [le_abs_self Λ]) hm0).trans ?_)
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
    calc
      _ = 2*((n:ℝ)*K^2+|Λ| * r^2)*c^2*V*r^n := by field_simp
      _ ≤ 2*((n:ℝ)*K^2+|Λ|)*c^2*V*r^n := by
        have := mul_le_of_le_one_right (abs_nonneg Λ) (show r^2 ≤ 1 by nlinarith)
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
  rw [div_pow]
  field_simp at ht ⊢
  linarith only [ht]

end Growth

end HubbardRegion
