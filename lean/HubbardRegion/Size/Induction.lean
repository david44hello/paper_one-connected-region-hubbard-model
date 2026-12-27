-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Density

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth HubbardSurface.Sec1
variable {d : Dim} {j K N : ℕ} {c C B e M : ℝ}
  {F : Field d (Space d) j} {l : Period} {T : Field d (Torus d l) j}

/-- The saving from removing any number of orbitals is bounded by
their combined one-particle costs. -/
def Increment {X : Type} [MeasurableSpace X] (D : Geometry d X) (j : ℕ) :=
  ∀ n : ℕ, n ≤ j → cost D j ≤ cost D n + ((j:ℝ) - n) * cost (whole d) 1

def Refill {X : Type} [MeasurableSpace X] (D : Geometry d X) (j : ℕ) :=
  ∀ n : ℕ, n ≤ j → cost D j ≤ cost D n + cost (whole d) (j-n)

lemma whole_refill (d : Dim) (j : ℕ) : Refill (whole d) j := by
  intro n hn
  have hh := subadditive_of_strict (theorem_1_2 d).2 n (j-n)
  rwa [Nat.add_sub_of_le hn] at hh

lemma Refill.increment {X : Type} [MeasurableSpace X] {D : Geometry d X} (h : Refill D j) :
    Increment D j := by
  intro n hn
  have ht := cost_le_singletons (theorem_1_2 d).2 (j-n)
  rw [Nat.cast_sub hn] at ht
  exact (h n hn).trans (add_le_add le_rfl ht)

lemma whole_increment (d : Dim) (j : ℕ) : Increment (whole d) j :=
  (whole_refill d j).increment

/-- No uniform estimate on successive differences of torus energies
is assumed here. We obtain it by induction, with the smaller minimizer
already known to fit in the torus. -/
def LocalCut (d : Dim) (c B C : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (∀ F : Field d (Space d) j, Minimizes (whole d) F →
      Prepared (whole d) F (fun _ => True) c B C) ∧
    ∀ l : Period, 4 ≤ l.val → Refill (periodic d l) j →
      ∀ T : Field d (Torus d l) j, Minimizes (periodic d l) T →
        Prepared (periodic d l) T (fun r => r ≤ l.val/4) c B C

variable {Y : ℝ}

lemma period_bound (hj : 1 ≤ j) (hY : 32 ≤ Y) (h : Y^d.toNat ≤ M)
    (hl : M*j ≤ l.val^d.toNat) : 4 ≤ l.val ∧ spanScale d Y j ≤ l.val := by
  have hh := (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg j)).trans hl
  rw [← span_pow] at hh
  have he := le_of_pow_le_pow_left₀ (by cases d <;> decide : d.toNat ≠ 0) l.property.le hh
  have hd := dim_toReal_pos d
  have hu := Real.one_le_rpow (show 1 ≤ (j:ℝ) by exact_mod_cast hj)
    (by positivity : 0 ≤ 1/d.toReal)
  refine ⟨le_trans ?_ he,he⟩
  unfold spanScale
  exact le_trans (by linarith : 4 ≤ Y) (le_mul_of_one_le_right (by linarith) hu)

lemma unroll_density (hj : 1 ≤ j) (ht : Minimizes (periodic d l) T)
    (hy : Radius d ((2*e)^d.toNat) 0 Y) (hY : spanScale d Y j ≤ l.val)
    (hc : cost (periodic d l) j ≤ cost (whole d) j)
    (hd : LowerDensity (periodic d l) T (fun r => r ≤ l.val/8) ((2*e)^d.toNat)) :
    cost (periodic d l) j = cost (whole d) j := by
  have hs := hy.small hj ht hc hd (by linarith [l.property])
  obtain ⟨x,hx⟩ := (((theorem_1_2 d).1 j hj).2 l T ht).2.1.nonempty
  obtain ⟨p,rfl⟩ := (torus_atlas d l).onto x
  rw [show 2 * (spanScale d Y j / 32) = spanScale d Y j / 16 by ring] at hs
  exact (unroll hj hY ht (p := p)
    (fun y hy => Classical.byContradiction fun he => hs ⟨p,hx,y,hy,he⟩) hc).1

lemma improve_increment (h : Scales d c C B K N e) (hcut : LocalCut d c B C)
    (hy : Radius d ((2*e)^d.toNat) 0 Y) (hm : 0 < M) (hY : Y^d.toNat ≤ M)
    (hm' : unitBall d * cost (whole d) 1 < exchangeDensity d.toNat * e^d.toNat * M)
    (l : Period) (j : ℕ) (hl : M*j ≤ l.val^d.toNat) :
    cost (periodic d l) j = cost (whole d) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : 1 ≤ j
    case neg => simp [show j = 0 by omega,cost_zero]
    obtain ⟨hw,ht⟩ := hcut _ hj
    obtain ⟨F,hf⟩ := (theorem_1_1 d _ hj).1.1
    have hc := fits_whole hy hj hf (whole_density h hj hf (hw F hf))
      (l := l) ((mul_le_mul_of_nonneg_right hY (Nat.cast_nonneg _)).trans hl)
    have hi : Refill (periodic d l) j := by
      intro n hn
      rcases hn.eq_or_lt with rfl|hn'
      · simp [cost_zero]
      rw [ih n hn' ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hm.le).trans hl)]
      exact hc.trans (whole_refill d j n hn)
    obtain ⟨h₁,h₂⟩ := period_bound hj hy.big hY hl
    obtain ⟨T,hT⟩ := ((theorem_1_1 d _ hj).2 l).1
    obtain ⟨hseed,hpieces⟩ := ht l h₁ hi T hT
    exact unroll_density hj hT hy h₂ hc (iterate_density h (torus_atlas d l) hT.1
      (((theorem_1_2 d).1 _ hj).2 l T hT).2.1 hseed hpieces
      (fun r hr u hu _ => ⟨hu.trans hr,by linarith [l.property]⟩)
      (sparse_if h.he hj hT hm' hl hc))

theorem uniform_increment (hc : 0 < c) (hB : 0 < B) (hC : 0 < C) (hcut : LocalCut d c B C) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ CutBounds d c₀ c B C ∧
      ∀ (j : ℕ), 1 ≤ j → ∀ l : Period, (j:ℝ) ≤ c₀*l.val^d.toNat →
        4 ≤ l.val ∧ Refill (periodic d l) j ∧ cost (periodic d l) j = cost (whole d) j := by
  obtain ⟨K,N,e,h⟩ := scales_exist d hc hC hB
  have hd := pow_pos (mul_pos (by norm_num : (0:ℝ)<2) h.he) d.toNat
  obtain ⟨Y,hy⟩ := choose_radius d hd 0
  obtain ⟨M,hm,_,hm₂,hm₃⟩ := density_threshold d one_pos h.he Y
  have heq := improve_increment h hcut hy hm hm₂ hm₃
  have aux (j : ℕ) (hj : 1 ≤ j) (l : Period) (hl : (j:ℝ) ≤ M⁻¹*l.val^d.toNat) :
      4 ≤ l.val ∧ Refill (periodic d l) j ∧ cost (periodic d l) j = cost (whole d) j := by
    have hh := (le_inv_mul_iff₀ hm).mp hl
    have hp := heq l j hh
    refine ⟨(period_bound hj hy.big hm₂ hh).1,?_,hp⟩
    intro n hn
    have ht := heq l n ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hm.le).trans hh)
    rw [hp,ht]
    exact whole_refill d j n hn
  refine ⟨M⁻¹,by positivity,?_,aux⟩
  intro j hj
  refine ⟨(hcut _ hj).1,fun l T ht hl => ?_⟩
  obtain ⟨hl₁,hi,_⟩ := aux j hj l hl
  exact (hcut _ hj).2 l hl₁ hi T ht

end Size

end HubbardRegion
