-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Volume

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

variable {l : Period} {s : Sample} {ρ : Operators d s} {C W : ℝ}

variable {δ A : ℝ}

def Concentrated (d : Dim) (δ A : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (∀ F : Field d (Space d) j, Minimizes (whole d) F →
      LowerDensity (whole d) F (fun _ => True) δ) ∧
    ∀ (l : Period) (F : Field d (Torus d l) j), Minimizes (periodic d l) F →
      A*j ≤ l.val^d.toNat → LowerDensity (periodic d l) F (fun r => r ≤ l.val/8) δ

lemma concentrate (h : GeometricEstimates d) : ∃ δ A, 0 < δ ∧ 0 < A ∧ Concentrated d δ A := by
  obtain ⟨c,c',C,B,δ,A,_,_,_,_,hd,ha,h⟩ := h
  exact ⟨δ,A,hd,ha,fun j hj => ⟨fun F hf => ((h j hj).1 F hf).2.2,
    fun l F hf => ((h j hj).2 l F hf).2⟩⟩

lemma span_pow (d : Dim) (C : ℝ) (j : ℕ) : spanScale d C j ^ d.toNat = C^d.toNat * j := by
  have h : d.toReal = (d.toNat:ℝ) := by cases d <;> norm_num [Dim.toReal,Dim.toNat]
  rw [spanScale,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),← h,
    one_div,inv_mul_cancel₀ (dim_toReal_pos d).ne',Real.rpow_one]

structure Radius (d : Dim) (δ A B : ℝ) : Prop where
  big : 32 ≤ B
  fits : A ≤ B^d.toNat
  enough : cost (whole d) 1 < exchangeDensity d.toNat * (δ * (B/32)^d.toNat)

lemma choose_radius (d : Dim) (hd : 0 < δ) (A : ℝ) : ∃ B, Radius d δ A B := by
  have ha := exchangeDensity_pos d
  let m := cost (whole d) 1 / (exchangeDensity d.toNat * δ)
  let B := 32 * max 1 (max A (m+1))
  have hB : B/32 = max 1 (max A (m+1)) := by unfold B; ring
  have hs : 1 ≤ B/32 := hB.symm ▸ le_max_left _ _
  have hdn : d.toNat ≠ 0 := by cases d <;> decide
  have hh := le_self_pow₀ hs hdn
  have hA : A ≤ B/32 := hB.symm ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hm : m+1 ≤ B/32 := hB.symm ▸ (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,by linarith,le_trans (by linarith : A ≤ B) (le_self_pow₀ (by linarith) hdn),?_⟩
  rw [← mul_assoc,← div_lt_iff₀' (by positivity)]
  exact ((lt_add_one m).trans_le hm).trans_le hh

variable {B : ℝ}

lemma Radius.pos (h : Radius d δ A B) : 0 < B := lt_of_lt_of_le (by norm_num) h.big
lemma Radius.rsize (h : Radius d δ A B) (hj : 1 ≤ j) :
    1 ≤ spanScale d B j / 32 := by
  have hp := Real.one_le_rpow (show 1 ≤ (j:ℝ) by exact_mod_cast hj)
    (by have := dim_toReal_pos d; positivity : 0 ≤ 1 / d.toReal)
  have hh := le_mul_of_one_le_right h.pos.le hp
  unfold spanScale
  linarith [h.big]

lemma Radius.small (h : Radius d δ A B) (hj : 1 ≤ j)
    {X : Type} [MeasurableSpace X] [TopologicalSpace X] {D : Geometry d X} {G : Field d X j}
    {R : ℝ → Prop} (hg : Minimizes D G) (hc : cost D j ≤ cost (whole d) j)
    (hd : LowerDensity D G R δ) (hr : R (spanScale d B j / 32)) :
    ¬ DiameterExceeds D (support D G) (2 * (spanScale d B j / 32)) := by
  intro he
  have he' := he
  obtain ⟨p,hp,_⟩ := he'
  have h1 := hd p hp _ (h.rsize hj) he hr
  have h2 := h1.trans (ENNReal.toReal_mono hg.1.2.1 (measure_mono Set.inter_subset_left))
  have h3 := mul_le_mul_of_nonneg_left h2 (exchangeDensity_pos d).le
  have h4 : exchangeDensity d.toNat * (D.vol (phase G)).toReal ≤ cost D j :=
    le_trans (le_add_of_nonneg_left (integral_nonneg (kineticDensity_nonneg G))) hg.2.le
  have h5 := h3.trans (h4.trans (hc.trans (cost_le_singletons (theorem_1_2 d).2 j)))
  rw [div_pow,span_pow] at h5
  have hx := mul_lt_mul_of_pos_right h.enough (by exact_mod_cast hj : 0 < (j:ℝ))
  rw [div_pow] at hx
  simp only [div_eq_mul_inv] at h5 hx
  linarith only [h5,hx]

end Size

end HubbardRegion
