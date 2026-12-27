-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Plan

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

theorem provide (d : Dim) (j : ℕ) (hj : 1 ≤ j) {a A E r : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hE : 0 ≤ E) (hr : 0 < r) :
    ∃ R₀ : ℝ, ∀ (s : Sample) (ρ : Operators d s),
      R₀ ≤ s.R d → a*s.R d ≤ s.L → (s.L:ℝ) ≤ A*s.R d →
      Projected d j s ρ → scaledState d j s ρ ≤ E → Nonempty (Plan d j s ρ r) := by
  obtain ⟨C,hc,hh⟩ := mixed_caps d
  obtain ⟨U,hu,hF⟩ := torusF_zero_upper d
  obtain ⟨t,ht,htx,htu,htr,ht1,hte⟩ := choose_precision d j A E C U ha hr
  obtain ⟨R₀,hR⟩ := choose_params d j ht hc
  refine ⟨R₀,fun s ρ hR' hl hu' hρ hb => ?_⟩
  have hr' := s.R_pos d
  obtain ⟨p⟩ := hR (s.R d) s.L hR' ((mul_le_mul_of_nonneg_right htu hr'.le).trans hl)
  obtain ⟨hk,m,w,σ,Ω,hw,hs,hσ,hlaw,hkin,_,hspill,hcap⟩ :=
    hh s.L p.l p.q j t ρ s.valid p.positive p.fit p.read hj hρ.1 ht htx
      hρ.2.1 hρ.2.2.1 hρ.2.2.2
  let e := t + C * (1/(p.l:ℝ) + 1/(p.q:ℝ))
  have hfit : p.l ≤ s.L := by have := p.fit; omega
  have he : e ∈ Set.Icc (0:ℝ) 1 := ⟨by unfold e; positivity,
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add p.cell p.precision) hc.le)).trans ht1⟩
  have hread : Reading d j s ρ w σ Ω p.l e :=
    ⟨hρ,fun i => ⟨hρ.1,hσ i⟩,⟨hw,hs⟩,hlaw,p.positive,hfit,he,hcap⟩
  have hg := charge_cost hread hA hu' (by unfold charge; positivity : 0 ≤ charge d C U t)
    (hF s.L s.U s.valid s.positive) (allow_le hc hu p rfl)
  have ht' := (scaledK_le hρ).trans hb
  have hlk := leakage hc ht p hk ht' hspill
  have hke := kin_error hr' hk (by positivity) p.kinetic ht' hkin
  have h₁ : mean w (fun i => spill (d := d) (s := s) (Ω i) (σ i)) ≤ r := by
    refine hlk.trans (le_trans ?_ hte)
    unfold error charge
    exact le_add_of_nonneg_left (by positivity)
  have h₂ : mean w (fun i => scaledK d j s (σ i)) + mean w (fun i => volumeCharge d s (Ω i)) +
      gap d s ρ w Ω p.l e / (s.R d)^d.toNat ≤ scaledState d j s ρ + r := by
    unfold scaledK at *
    rw [mean_scale]
    unfold error at hte
    unfold mean
    unfold mean at hg
    linarith only [hke,hg,hte,show 0 ≤ 2*C*t*(E+j) by positivity]
  have hloss := div_nonneg hread.nonneg (pow_nonneg hr'.le d.toNat)
  exact ⟨⟨⟨m,w,hread.weights,σ,hread.projs,Ω,hlaw,h₁,
    (le_add_of_nonneg_right hloss).trans h₂⟩,p.l,e,hread,
      p.fraction.trans (mul_le_mul_of_nonneg_right htr hr'.le),h₂⟩⟩

end Joint

end HubbardRegion
