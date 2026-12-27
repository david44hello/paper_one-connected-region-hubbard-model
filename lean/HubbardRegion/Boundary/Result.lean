-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Convergence
public import HubbardRegion.Variation.Complete

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boundary
open Contact
variable {d : Dim} {ν x : Space d} {κ m b C R r A L : ℝ} {f g v : Space d → ℝ}

variable {U : Set (Space d)} {M K c : ℝ} {dv : Space d → Space d}

variable {a t α : ℝ}


variable {β δ ε : ℝ}


lemma agree_scaled (ho : IsOpen U) (hi : Metric.closedBall 0 R ⊆ U)
    (h : v =ᵐ[volume.restrict U] f) (hr : 0 < r) (hs : 2*r ≤ R) (ν : Space d) (β : ℝ) :
    errorAt ν β v r =ᵐ[measure2 d] errorAt ν β f r := by
  have ha := (ae_restrict_iff' ho.measurableSet).mp h
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) hr.ne'
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,ae_restrict_of_ae (hm.ae ha)]
    with x hx he
  have hh : r • x ∈ U := by
    apply hi
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_comm]
    exact (mul_le_mul_of_nonneg_right (by simpa using Metric.ball_subset_closedBall hx) hr.le).trans hs
  simp only [errorAt,he hh]

theorem half_of_mean (d : Dim) (h : WeakSubmean d) : HalfSpaceLimit d := by
  intro ν r c C hν hr hc hC U v dv hv hm hl hg hz
  obtain ⟨M,hM⟩ := hm
  obtain ⟨w,K,he,hK,hw⟩ := h U Metric.isOpen_ball v dv C M hC ⟨hv,hl⟩ hM
  have hz' : (∀ᵐ x ∂volume.restrict U, 0 ≤ ⟪x,ν⟫_ℝ → w x = 0) ∨
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ᵐ x ∂volume.restrict (U ∩ Metric.ball (ρ • ν) ρ), w x = 0 := by
    rcases hz with hz|⟨ρ,hρ,hz⟩
    · exact Or.inl ((he.and hz).mono fun _ hx hn => hx.1.symm.trans (hx.2 hn))
    · refine Or.inr ⟨ρ,hρ,?_⟩
      filter_upwards [hz,ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left he] with x hx hy
      exact hy.symm.trans hx
  obtain ⟨κ,hκ⟩ := exterior hw Metric.isOpen_ball hν hz'
  obtain ⟨m,R,hsmall,hR⟩ := pick_small d hκ.positive hc hC hr
  have hi : Metric.closedBall 0 R ⊆ U := Metric.closedBall_subset_ball hR
  have hs : Setup ν κ m R c C M K U w := by
    refine ⟨Metric.isOpen_ball,hi,hsmall,hκ,hw,hC,hK,?_⟩
    intro t ht ht' a ha
    have hb := ht'.trans hR.le
    have hh := ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hb) he
    have hx := (hg t ht hb a ha).and_eventually (hh.and
      (ae_restrict_mem Metric.isOpen_ball.measurableSet))
    obtain ⟨x,hx,hx',hx''⟩ := hx.exists
    exact ⟨x,hx'',hx.trans_eq hx'⟩
  obtain ⟨β,hβ,ht⟩ := hs.limit (hv.1.ae_eq he)
  refine ⟨β,hβ,ht.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hsmall.pos)] with t ht'
  exact eLpNorm_congr_ae (agree_scaled Metric.isOpen_ball hi he.symm ht'.1
    (by linarith [ht'.2]) ν β)

end Boundary

theorem connected_of_submean (d : Dim) (h : Boundary.WeakSubmean d) :
    ConnectedTheorem d :=
  theorem_1_2_of_half_space d (Boundary.half_of_mean d h)

theorem section_two_of_submean (d : Dim) (h : Boundary.WeakSubmean d) :
    SectionTwo d :=
  section_two_from_mean_and_half_space d (mean_estimates d) (Boundary.half_of_mean d h)

end HubbardRegion
