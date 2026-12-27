-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Allowance

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

def error (d : Dim) (j : ℕ) (A E C U t : ℝ) :=
  (2*Real.sqrt E*t + t^2) + charge d C U t * A^d.toNat + 2*C*t*(E+j)

lemma choose_precision (d : Dim) (j : ℕ) (A E C U : ℝ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t < exchangeDensity d.toNat ∧ 100*t ≤ a ∧ t ≤ r ∧
      t+C*(t^2+t^2) ≤ 1 ∧ error d j A E C U t ≤ r := by
  have hc : Continuous (error d j A E C U) := by unfold error charge; fun_prop
  have hc' : Continuous (fun t : ℝ => t+C*(t^2+t^2)) := by fun_prop
  have h0 : error d j A E C U 0 < r := by simpa [error,charge] using hr
  have h1 : 0+(C:ℝ)*(0^2+0^2) < 1 := by norm_num
  have hh := ((hc.tendsto 0).eventually_lt_const h0).and
    (((hc'.tendsto 0).eventually_lt_const h1).and ((eventually_lt_nhds hr).and
      ((eventually_lt_nhds (Discrete.exchange_pos d)).and
        (eventually_lt_nhds (show (0:ℝ) < a/100 by positivity)))))
  obtain ⟨t,ht,hb,he,hm,hu,hp⟩ :=
    (eventually_mem_nhdsWithin.and (hh.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _))).exists
  exact ⟨t,ht,hu,by linarith,hm.le,he.le,hb.le⟩

structure Plan (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s) (r : ℝ) where
  result : Result d j s ρ r
  width : ℕ
  noise : ℝ
  read : Reading d j s ρ result.p result.state result.cells width noise
  small : (width:ℝ) ≤ r * s.R d
  budget : mean result.p (fun i => scaledK d j s (result.state i)) +
      mean result.p (fun i => volumeCharge d s (result.cells i)) +
        gap d s ρ result.p result.cells width noise / (s.R d)^d.toNat ≤ scaledState d j s ρ + r

namespace Plan
variable {r : ℝ} (p : Plan d j s ρ r)

def loss := gap d s ρ p.result.p p.result.cells p.width p.noise / (s.R d)^d.toNat

lemma loss_pos : 0 ≤ p.loss := div_nonneg p.read.nonneg (pow_nonneg (s.R_pos d).le _)

end Plan

end Joint

end HubbardRegion
