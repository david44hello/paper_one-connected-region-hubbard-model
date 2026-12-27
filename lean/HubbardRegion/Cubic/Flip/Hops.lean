-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Flip.Hops
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardTexture.Flip.Hops
import all HubbardTexture.Flip.Hops
public import HubbardRegion.Cubic.Exact
import all HubbardDoping.Body.Bonds

/-! The coefficient-dependent estimates of HubbardTexture.Flip.Hops with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body

open MeasureTheory

open Finset (sum_congr mem_insert_self mem_insert_of_mem sum_add_distrib mul_sum mem_map_equiv mem_insert mem_filter map_insert mem_univ sum_eq_zero)

section Bond

variable {L : ℕ} [NeZero L] (b l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ)

local notation "ℳ" => allMeasure (T3 L) (T3 L)

local notation "AA" => amplAt l v Y g

local notation "FF" => Flipped l v

local notation "AF" => addFlip l v

local notation "CI" => cellIdx l v

local notation "II" => Isolated b l v Y

local notation "UU" => hU l v Y g

local notation "VV" => hV l v Y g

local notation "QQ" => hhQ l v Y g

local notation "DD" => hhD b l v Y g

local notation "GG" => hhG b l v Y g

private lemma sharp_hh_real (p q r t : ℝ) : limitA * ((r + p) / 2 - (q + t) / 2) ^ 2 ≤
  (p - q) ^ 2 + sharpK * (((q - t) ^ 2 + (r - p) ^ 2) / 2) := by
 have hk := sharpK_pos
 rw [limitA,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 have h1 := sq_nonneg ((p - q) - sharpK * ((r - p) + (q - t)) / 2)
 have h2 := mul_nonneg (by positivity : 0 ≤ sharpK * (1+sharpK) / 4)
   (sq_nonneg ((r - p) - (q - t)))
 linarith only [h1,h2]

private lemma sharp_hh_cplx (p q r t : ℂ) : limitA * ‖(r + p) / 2 - (q + t) / 2‖ ^ 2 ≤
  ‖p - q‖ ^ 2 + sharpK * ((‖q - t‖ ^ 2 + ‖r - p‖ ^ 2) / 2) := by
 have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring
 have h1 := sharp_hh_real p.re q.re r.re t.re
 have h2 := sharp_hh_real p.im q.im r.im t.im
 have e1 : ((r + p) / 2 - (q + t) / 2 : ℂ).re = (r.re + p.re) / 2 - (q.re + t.re) / 2 := by simp
 have e2 : ((r + p) / 2 - (q + t) / 2 : ℂ).im = (r.im + p.im) / 2 - (q.im + t.im) / 2 := by simp
 rw [hn, hn, hn, hn, e1, e2]
 simp only [Complex.sub_re, Complex.sub_im]
 linarith

private lemma sharp_hh_arith {F S D G J δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hS : 0 ≤ S) (h : limitA * G ≤ S + sharpK * D)
  (hJ : J = F - (1 - δ) * sharpK * D) : J + (1 - δ) * limitA * G ≤ F + S := by
 have h1 := mul_le_mul_of_nonneg_left h (sub_nonneg.2 hδ1)
 have h2 := mul_nonneg hδ hS
 rw [hJ]
 nlinarith [h1, h2]

private lemma sharp_hh_pos {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 ≤ p + sharpK * ((q + r) / 2) := by
 have : 0 < sharpK := sharpK_pos
 positivity

private lemma sharp_hh_Gle (hb : 1 ≤ b) (a : Fin 3) (y : T3 L) (ω : LL L) : limitA * GG a y ω ≤
  QQ a y ω + sharpK * ((DD a y ω + DD a (y + ee a) ω) / 2) := by
 by_cases h : ¬FF ω y ∧ ¬FF ω (y + ee a) ∧ II ω y ∧ II ω (y + ee a)
 ·have hcell : CI y = CI (y + ee a) := (h.2.2.1 _ (hh_near b hb y a)).1.symm
  have c1 : ¬FF ω y ∧ ¬FF ω (y + ee a) := ⟨h.1, h.2.1⟩
  have c2 : ¬FF ω y ∧ II ω y := ⟨h.1, h.2.2.1⟩
  have c3 : ¬FF ω (y + ee a) ∧ II ω (y + ee a) := ⟨h.2.1, h.2.2.2⟩
  have hy : y + ee a - ee a = y := add_sub_cancel_right y (ee a)
  unfold hhG hhQ hV hhD meanM
  rw [if_pos h, if_pos hcell, if_pos c1, if_pos c2, if_pos c3, hy]
  exact sharp_hh_cplx _ _ _ _
 ·have h0 : GG a y ω = 0 := by
   unfold hhG
   rw [if_neg h]
  rw [h0, mul_zero]
  exact sharp_hh_pos (hhQ_nonneg l v Y g a y ω) (hhD_nonneg b l v Y g a y ω) (hhD_nonneg b l v Y g a (y + ee a) ω)

private lemma sharp_hh_all (hb : 1 ≤ b) (ω : LL L) : limitA * ∑ a, ∑ y, GG a y ω ≤
   ∑ a, ∑ y, QQ a y ω + sharpK * ∑ a, ∑ y, DD a y ω := by
 rw [mul_sum, mul_sum, ← sum_add_distrib]
 refine Finset.sum_le_sum fun a _ => ?_
 have hs : ∑ y, DD a (y + ee a) ω = ∑ y, DD a y ω :=
  Equiv.sum_comp (Equiv.addRight (ee a : T3 L)) fun y => DD a y ω
 have h := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => sharp_hh_Gle b l v Y g hb a y ω
 rw [← mul_sum, sum_add_distrib, ← mul_sum, ← Finset.sum_div, sum_add_distrib, hs,
  add_self_div_two] at h
 exact h

end Bond

variable {L : ℕ} [NeZero L]

open Classical in
theorem sharp_prop_4_4 (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L) (Y : Finset (T3 L))
    (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Integrable (fun ω => freeE l v ω (amplAt l v Y g ω)) (allMeasure _ _) ∧
    Integrable (fun ω => dipE b l v Y ω (amplAt l v Y g ω)) (allMeasure _ _) ∧
    Integrable (fun ω => gradM b l v Y g ω) (allMeasure _ _) ∧
    ∫ ω, (freeE l v ω (amplAt l v Y g ω) - (1 - δ) * sharpK * dipE b l v Y ω (amplAt l v Y g ω)) ∂allMeasure _ _ +
        (1 - δ) * limitA * ∫ ω, gradM b l v Y g ω ∂allMeasure _ _ ≤
      ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0 := by
 have key : ∀ a x, Integrable (fun ω => hhP1 l v Y g a x ω) (allMeasure (T3 L) (T3 L)) ∧
   Integrable (fun ω => hhQ l v Y g a x ω) (allMeasure (T3 L) (T3 L)) ∧
   (if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0) =
    ∫ ω, hhP1 l v Y g a x ω ∂allMeasure (T3 L) (T3 L) + ∫ ω, hhQ l v Y g a x ω ∂allMeasure (T3 L) (T3 L) := by
  intro a x
  by_cases hx : cellIdx l v x = cellIdx l v (x + ee a)
  ·have e : (fun ω => hhQ l v Y g a x ω) = fun ω => hV l v Y g x (x + ee a) ω := funext fun ω => if_pos hx
   rw [e, if_pos hx]
   exact in_cell_identity l hl (by omega) v Y g hg a x hx
  ·have e : (fun ω => hhQ l v Y g a x ω) = fun _ => 0 := funext fun ω => if_neg hx
   have e' : (fun ω => hhP1 l v Y g a x ω) = fun _ => 0 := funext fun ω => if_neg fun h => hx h.1
   rw [e, e', if_neg hx, integral_zero, add_zero]
   exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, rfl⟩
 have hsum : ∀ F : Fin 3 → T3 L → LL L → ℝ, (∀ a x, Integrable (fun ω => F a x ω) (allMeasure (T3 L) (T3 L))) →
   Integrable (fun ω => ∑ a, ∑ x, F a x ω) (allMeasure (T3 L) (T3 L)) ∧
   ∫ ω, ∑ a, ∑ x, F a x ω ∂allMeasure (T3 L) (T3 L) = ∑ a, ∑ x, ∫ ω, F a x ω ∂allMeasure (T3 L) (T3 L) := by
  intro F h
  have h' := fun a => integrable_finsetSum Finset.univ fun x _ => h a x
  refine ⟨integrable_finsetSum _ fun a _ => h' a, ?_⟩
  rw [integral_finsetSum _ fun a _ => h' a]
  exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun x _ => h a x
 obtain ⟨hF, f1⟩ := hsum (hhP1 l v Y g) fun a x => (key a x).1
 obtain ⟨hQ, f2⟩ := hsum (hhQ l v Y g) fun a x => (key a x).2.1
 obtain ⟨hG, -⟩ := hsum (hhG b l v Y g) (hhG_int b l v Y g hg)
 obtain ⟨hDD, -⟩ := hsum (hhD b l v Y g) (hhD_int b l v Y g hg)
 obtain ⟨hD, hDe⟩ := hh_dip b l v Y g hg
 refine ⟨hF, hD, hG, ?_⟩
 have hR : (∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec g a x) else 0) =
   ∫ ω, freeE l v ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L) +
    ∫ ω, ∑ a, ∑ x, hhQ l v Y g a x ω ∂allMeasure (T3 L) (T3 L) := by
  refine Eq.trans ?_ (congrArg₂ (· + ·) f1 f2).symm
  beta_reduce
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => (key a x).2.2
 rw [hR]
 refine sharp_hh_arith hδ hδ1 (integral_nonneg fun ω => Finset.sum_nonneg fun a _ =>
  Finset.sum_nonneg fun x _ => hhQ_nonneg l v Y g a x ω)
  (D := ∫ ω, dipE b l v Y ω (amplAt l v Y g ω) ∂allMeasure (T3 L) (T3 L)) ?_ ?_
 ·rw [hDe, ← integral_const_mul, ← integral_const_mul, ← integral_add hQ (hDD.const_mul sharpK)]
  exact integral_mono (hG.const_mul limitA) (hQ.add (hDD.const_mul sharpK)) fun ω => sharp_hh_all b l v Y g hb ω
 ·exact (integral_sub hF (hD.const_mul ((1 - δ) * sharpK))).trans (congrArg _ (integral_const_mul _ _))

end HubbardTexture
