-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Sparse

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth HubbardSurface.Sec1
variable {d : Dim} {j K N : ℕ} {c C B e M : ℝ}
  {F : Field d (Space d) j} {l : Period} {T : Field d (Torus d l) j}

/-- The two inputs needed from the orbital and cutting estimates. The
one-ball estimate applies before any choice of eigenbasis. -/
def Prepared {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    (D : Geometry d X) (G : Field d X j) (ok : ℝ → Prop) (c B C : ℝ) : Prop :=
  Seed D G c ∧ Pieces D G ok c B C

def CutBounds (d : Dim) (c₀ c B C : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (∀ F : Field d (Space d) j, Minimizes (whole d) F →
      Prepared (whole d) F (fun _ => True) c B C) ∧
    ∀ (l : Period) (T : Field d (Torus d l) j), Minimizes (periodic d l) T →
      (j:ℝ) ≤ c₀*l.val^d.toNat →
      Prepared (periodic d l) T (fun r => r ≤ l.val/4) c B C

variable {c₀ Y : ℝ}

lemma whole_density (h : Scales d c C B K N e) (hj : 1 ≤ j)
    (hf : Minimizes (whole d) F) (hp : Prepared (whole d) F (fun _ => True) c B C) :
    LowerDensity (whole d) F (fun _ => True) ((2*e)^d.toNat) :=
  iterate_density h (whole_atlas d) hf.1 (((theorem_1_2 d).1 j hj).1 F hf).2.1 hp.1 hp.2
    (fun _ _ _ _ _ => ⟨trivial,trivial⟩) (empty_far hj hf h.he)

lemma fits_whole {δ : ℝ} (hy : Radius d δ 0 Y) (hj : 1 ≤ j)
    (hf : Minimizes (whole d) F) (hd : LowerDensity (whole d) F (fun _ => True) δ)
    (hl : Y^d.toNat * (j:ℝ) ≤ l.val^d.toNat) :
    cost (periodic d l) j ≤ cost (whole d) j := by
  have hs := hy.small hj hf le_rfl hd trivial
  have hsize : spanScale d Y j ≤ l.val := by
    rw [← span_pow] at hl
    exact le_of_pow_le_pow_left₀ (by cases d <;> decide : d.toNat ≠ 0) l.property.le hl
  obtain ⟨p,hp⟩ := (((theorem_1_2 d).1 j hj).1 F hf).2.1.nonempty
  refine torus_below hj hf (p := p) hsize ?_
  intro x hx a
  have hx' : x ∈ (whole d).cover '' Metric.closedBall p (2*(spanScale d Y j / 32)) :=
    Classical.byContradiction fun he => hs ⟨p,hp,x,hx,he⟩
  change x ∈ id '' _ at hx'
  rw [Set.image_id,Metric.mem_closedBall,dist_eq_norm] at hx'
  have ha := PiLp.norm_apply_le (x-p) a
  rw [PiLp.sub_apply,Real.norm_eq_abs] at ha
  linarith [abs_nonneg (x a-p a)]

lemma density_threshold (d : Dim) (h₀ : 0 < c₀) (he : 0 < e) (Y : ℝ) :
    ∃ M : ℝ, 0 < M ∧ 1/c₀ ≤ M ∧ Y^d.toNat ≤ M ∧
      unitBall d * cost (whole d) 1 < exchangeDensity d.toNat * e^d.toNat * M := by
  have ha := exchangeDensity_pos d
  let r := unitBall d * cost (whole d) 1 / (exchangeDensity d.toNat * e^d.toNat)
  let M := max (1/c₀) (max (Y^d.toNat) (r+1))
  have hm : 1/c₀ ≤ M := le_max_left _ _
  refine ⟨M,lt_of_lt_of_le (by positivity) hm,hm,(le_max_left _ _).trans (le_max_right _ _),?_⟩
  rw [← div_lt_iff₀' (by positivity)]
  exact (lt_add_one r).trans_le ((le_max_right _ _).trans (le_max_right _ _))

/-- Lemma 3.5 from the seed in 3.2 and the estimate in 3.4. -/
theorem density_of_cut (h₀ : 0 < c₀) (hc : 0 < c) (hB : 0 < B) (hC : 0 < C)
    (hcut : CutBounds d c₀ c B C) :
    ∃ δ M, 0 < δ ∧ 0 < M ∧ Concentrated d δ M := by
  obtain ⟨K,N,e,h⟩ := scales_exist d hc hC hB
  have hd := pow_pos (mul_pos (by norm_num : (0:ℝ)<2) h.he) d.toNat
  obtain ⟨Y,hy⟩ := choose_radius d hd 0
  obtain ⟨M,hm,hm₁,hm₂,hm₃⟩ := density_threshold d h₀ h.he Y
  refine ⟨_,M,hd,hm,?_⟩
  intro j hj
  obtain ⟨hw,ht⟩ := hcut j hj
  refine ⟨fun F hf => whole_density h hj hf (hw F hf),?_⟩
  intro l T hT hl
  obtain ⟨F,hf⟩ := (theorem_1_1 d j hj).1.1
  have hn := Nat.cast_nonneg (α := ℝ) j
  have hle := fits_whole hy hj hf (whole_density h hj hf (hw F hf))
    (l := l) ((mul_le_mul_of_nonneg_right hm₂ hn).trans hl)
  have hsmall := (mul_le_mul_of_nonneg_right hm₁ hn).trans hl
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ h₀,mul_comm] at hsmall
  obtain ⟨hseed,hpieces⟩ := ht l T hT hsmall
  exact iterate_density h (torus_atlas d l) hT.1 (((theorem_1_2 d).1 j hj).2 l T hT).2.1
    hseed hpieces (fun r hr u hu _ => ⟨hu.trans hr,by linarith [l.property]⟩)
    (sparse_if h.he hj hT hm₃ hl hle)

end Size

end HubbardRegion
