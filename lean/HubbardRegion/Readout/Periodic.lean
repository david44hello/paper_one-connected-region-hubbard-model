-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Box

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Readout
open HubbardSurface HubbardSurface.CellMeas Mixture Orbital Discrete
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {ε : ℝ}


variable {l : Period} {b E : ℝ}

def factor (d : Dim) (l : Period) (s : Sample) :=
  max 1 (max (((s.L:ℝ)/l.val/s.R d)^2) ((s.R d / ((s.L:ℝ)/l.val))^d.toNat))

lemma scaled_up (d : Dim) (s : Sample) (l : Period)
    {K : Kernel (Sites d s)} (hK : AdmissibleKernel K) (c : Cut d (s.R d) k) :
    let H := fun R => scaledFunctional d K c.coeff R c.blocks c.step (fun i => Pi.single i 1)
    H (s.L/l.val) ≤ factor d l s * H (s.R d) := by
  intro H
  have hr := s.R_pos d
  have hq : 0 < (s.L:ℝ)/l.val := div_pos (Nat.cast_pos.mpr (NeZero.pos _)) l.property
  obtain ⟨_,_,_,h⟩ := resolve hK
  have ha : c.coeff ∈ Set.Icc (0:ℝ) 1 :=
    ⟨c.valid.1.1.le,c.valid.1.2.le.trans (alpha_le_one d)⟩
  have hn := h.lower (d := d) hK ha c.blocks c.step (fun i => Pi.single i 1)
  unfold H scaledFunctional factor
  rw [mul_add]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (mul_nonneg (sq_nonneg _) hn))
    rw [div_pow _ (s.R d),← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (volume_nonneg d s K.sites))
    rw [div_pow (s.R d)]
    exact le_of_eq (by field_simp)

variable {t : ℕ → Sample} {σ : ∀ n, Operators d (t n)}

lemma factors (ht : Scaling d t (𝓝 l.val)) :
    Tendsto (fun n => factor d l (t n)) atTop (𝓝 1) := by
  have hp := l.property
  have hf : Tendsto (fun n => ((t n).L:ℝ)/l.val/(t n).R d) atTop (𝓝 1) := by
    simp_rw [div_right_comm _ l.val]
    simpa only [div_self hp.ne', Sample.ratio] using ht.2.div_const l.val
  have hg : Tendsto (fun n => (t n).R d / ((t n).L/l.val)) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using hf.inv₀ one_ne_zero
  simpa only [factor,one_pow,max_self] using (tendsto_const_nhds (x := (1:ℝ))).max
    ((hf.pow 2).max (hg.pow d.toNat))

abbrev TorSlice (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s) (k : ℕ) :=
  Slice d j (Sites d s) (fun i => Pi.single i 1) (s.R d) (scaledState d j s ρ) k

lemma lower (ht : Scaling d t (𝓝 l.val))
    (hb : Tendsto (fun n => scaledState d j (t n) (σ n)) atTop (𝓝 b))
    (p : ∀ n, TorSlice d j (t n) (σ n) n) :
    HubbardRegion.cost (periodic d l) j ≤ b := by
  have hr := fun n => (t n).R_pos d
  have hs := cut_scales hr (fun n => (p n).cut)
  have hd : Scales d (fun n => (t n).L/l.val) (fun n => (p n).cut.coeff)
      (fun n => (p n).cut.blocks) (fun n => (p n).cut.step) := by
    refine ⟨hs.valid,hs.coefficient,hs.least,?_⟩
    have hh := (ht.2.div_const l.val)
    rw [div_self l.property.ne'] at hh
    have hlim := hs.diameter.div hh one_ne_zero
    rw [zero_div] at hlim
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [Sample.ratio,Pi.div_apply]
    have := hr n
    have := l.property
    have := NeZero.pos (t n).L
    field_simp
  have hf := torus_floor (j := j) (K := fun n => (p n).kernel) ht hd (fun n => (p n).admissible)
  have hu := brackets hr hb p
  refine Brackets.lower (L := fun n => (p n).loss) (p := fun n => (p n).mass) ?_ hf
  refine ⟨hu.weights,?_,hu.miss,hu.loss,?_,hu.small⟩
  · intro n i
    obtain ⟨_,_,_,h⟩ := resolve ((p n).admissible i)
    have ha := (p n).cut.valid.1
    refine add_nonneg (mul_nonneg (sq_nonneg _)
      (h.lower ((p n).admissible i) ⟨ha.1.le,ha.2.le.trans (alpha_le_one d)⟩ _ _ _)) ?_
    have := exchange_pos d
    have := l.property
    positivity
  obtain ⟨u,hlim,hup⟩ := hu.upper
  have hh := (factors ht).mul hlim
  rw [one_mul] at hh
  refine ⟨_,hh,fun n => ?_⟩
  have hge : 1 ≤ factor d l (t n) := le_max_left _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hup n) (zero_le_one.trans hge))
  rw [mul_add,← mean_scale]
  exact add_le_add ((p n).weights.mono fun i =>
    scaled_up d (t n) l ((p n).admissible i) (p n).cut)
    (le_mul_of_one_le_left ((p n).weights.le_mean (hu.loss n)) hge)


lemma available (hj : 1 ≤ j) (h : OneBody d j) (ht : Scaling d t (𝓝 l.val))
    (hσ : ∀ n, Projected d j (t n) (σ n))
    (hE : 0 ≤ E) (he : ∀ n, scaledState d j (t n) (σ n) ≤ E) (k : ℕ) :
    ∀ᶠ n in atTop, Nonempty (TorSlice d j (t n) (σ n) k) := by
  have hl := l.property
  have ha : 0 < l.val/2 := by positivity
  have hA : 0 < l.val+1 := by positivity
  obtain ⟨ε,he',hb⟩ := choose_budget d k E
  obtain ⟨C,R₁,hc,ho⟩ := h k _ ε ha he'
  obtain ⟨r,hr,hr',hcst⟩ := hb C
  obtain ⟨R₂,hm⟩ := measurement d j hj ha hA hE hr
  filter_upwards [ht.1.eventually (eventually_ge_atTop R₁),
    ht.1.eventually (eventually_ge_atTop R₂),
    ht.2.eventually_const_lt (half_lt_self hl),
    ht.2.eventually_lt_const (show l.val < l.val+1 by linarith)] with n hn hn' ha' hA'
  have h₁ := (le_div_iff₀ ((t n).R_pos d)).mp ha'.le
  have h₂ := (div_le_iff₀ ((t n).R_pos d)).mp hA'.le
  obtain ⟨p⟩ := hm (t n) _ hn' h₁ h₂ (hσ n) (he n)
  obtain ⟨c,hs,href⟩ := ho (t n) hn h₁
  exact ⟨samples p (fun i => Classical.choice (href _ (p.proj i))) he' hc hs (he n) hr' hcst⟩

theorem limit_floor (hj : 1 ≤ j) (h : OneBody d j) (ht : Scaling d t (𝓝 l.val))
    (hσ : ∀ n, Projected d j (t n) (σ n))
    (hb : Tendsto (fun n => scaledState d j (t n) (σ n)) atTop (𝓝 b)) :
    HubbardRegion.cost (periodic d l) j ≤ b := by
  obtain ⟨E,hE⟩ := hb.bddAbove_range
  obtain ⟨f,hf,hp⟩ := choose_increasing _ (available hj h ht hσ (le_max_left 0 E)
    (fun n => (hE ⟨n,rfl⟩).trans (le_max_right _ _)))
  exact lower (t := t ∘ f) (σ := fun n => σ (f n))
    ⟨ht.1.comp hf.tendsto_atTop,ht.2.comp hf.tendsto_atTop⟩ (hb.comp hf.tendsto_atTop)
    (fun n => Classical.choice (hp n))

end Readout

end HubbardRegion
