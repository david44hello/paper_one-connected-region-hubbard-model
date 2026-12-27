-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Slice
public import HubbardRegion.Trial.Window
public import HubbardRegion.Trial.Circle

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

open Discrete
variable {t : ℕ → Sample} {σ : ∀ n, Operators d (t n)} {a E : ℝ}
lemma ensembles (hj : 1 ≤ j) (h : OneBody d j) (ht : Scaling d t (𝓝 l.val))
    (hσ : ∀ n, Projected d j (t n) (σ n))
    (hE : 0 ≤ E) (he : ∀ n, scaledState d j (t n) (σ n) ≤ E) (k : ℕ) :
    ∀ᶠ n in atTop, Nonempty (Ensemble d j (t n) (σ n) l k) := by
  have hl := l.property
  have ha : 0 < l.val/2 := by positivity
  have hA : 0 < l.val+1 := by positivity
  obtain ⟨ε,he',hb⟩ := choose_budget d k E
  obtain ⟨C,R₁,hc,ho⟩ := h k _ ε ha he'
  obtain ⟨r,hr,hr',hcst⟩ := hb C
  obtain ⟨R₂,hm⟩ := provide d j hj ha hA hE hr
  filter_upwards [ht.1.eventually (eventually_ge_atTop R₁),
    ht.1.eventually (eventually_ge_atTop R₂),
    ht.2.eventually_const_lt (half_lt_self hl),
    ht.2.eventually_lt_const (show l.val < l.val+1 by linarith)] with n hn hn' ha' hA'
  have h₁ := (le_div_iff₀ ((t n).R_pos d)).mp ha'.le
  have h₂ := (div_le_iff₀ ((t n).R_pos d)).mp hA'.le
  obtain ⟨p⟩ := hm (t n) _ hn' h₁ h₂ (hσ n) (he n)
  obtain ⟨c,hs,href⟩ := ho (t n) hn h₁
  exact assemble p (fun i => Classical.choice (href _ (p.result.proj i))) l he' hc hs (he n) hr' hcst


open Trial

lemma same_cell {b : ℕ} (hb : 1 ≤ b) (hl : b ≤ s.L)
    {x y : Sites d s} (hc : torCell b x = torCell b y) :
    ∃ u v : Space d, embed (s := s) (d := d) l x = (periodic d l).cover u ∧
      embed (s := s) (d := d) l y = (periodic d l).cover v ∧
      dist u v ≤ (rate l s)⁻¹ * (Real.sqrt d.toNat * (2*b)) := by
  obtain ⟨w,hw,he⟩ := PhaseMeasure.near_of_cell hb hl hc.symm
  have hy : y = wrap d s.L (unwrap s x + w) := by
    rw [map_add,rewrap]
    exact he
  refine ⟨_,_,(congrArg (embed (d := d) (s := s) l) (rewrap x).symm).trans
    (embed_wrap l s (unwrap s x)),(congrArg (embed (d := d) (s := s) l) hy).trans
    (embed_wrap l s (unwrap s x+w)),?_⟩
  rw [vec_add,smul_add,dist_self_add_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (rate_pos l s)]
  refine mul_le_mul_of_nonneg_left (coord_size (by positivity) fun a => ?_) (inv_nonneg.mpr (rate_pos l s).le)
  change |(w a:ℝ)| ≤ _
  exact_mod_cast hw a

variable (P : ∀ n, Ensemble d j (t n) (σ n) l n)
include P

lemma oscillates (ht : Scaling d t (𝓝 l.val)) (g : C(Torus d l,ℝ)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x y, torCell (P n).width x = torCell (P n).width y →
      |val (t n) g x - val (t n) g y| ≤ δ := by
  obtain ⟨ε,he,hh⟩ := Metric.uniformContinuous_iff.mp
    ((CompactSpace.uniformContinuous_of_continuous g.continuous).comp (torus_uniform d l)) δ hd
  have hq : Tendsto (fun m => rate l (t m) / (t m).R d) atTop (𝓝 1) := by
    simp_rw [rate,div_right_comm _ l.val]
    simpa only [div_self l.property.ne',Sample.ratio] using ht.2.div_const l.val
  have hlim := ((tol_zero.div hq one_ne_zero).const_mul (Real.sqrt d.toNat * 2))
  rw [zero_div,mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const he] with n hn
  intro x y hxy
  obtain ⟨u,v,hu,hv,hdist⟩ := same_cell (d := d) (l := l) (s := t n)
    (P n).pos (P n).fit hxy
  rw [val,val,hu,hv,← Real.dist_eq]
  apply le_of_lt
  apply hh
  refine lt_of_le_of_lt (hdist.trans ?_) hn
  have hr := (t n).R_pos d
  have hp := rate_pos l (t n)
  rw [Pi.div_apply,div_div_eq_mul_div,div_eq_mul_inv]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (P n).small (by norm_num)) (Real.sqrt_nonneg _))
    (inv_nonneg.mpr hp.le)) ?_
  exact le_of_eq (by ring)

end Joint

end HubbardRegion
