-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Split
public import HubbardRegion.Cubature.Physical

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexConjugate
variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ} {J : ℝ}

open HubbardSurface

variable {d : Dim} {s : Sample}

def exterior (d : Dim) (s : Sample) (Ω : Finset (Sites d s)) :=
  let G := torusGraph d.toNat s.L
  s.R d ^ 2 * (eTJ (subGraph G (fun x => x ∉ Ω)) (exchangeJ s.U) 0 - eTJ G (exchangeJ s.U) 0)

lemma upper {F : Finset (Sites d s) → Cfg (Sites d s) → ℂ}
    {Ω : Finset (Sites d s)} (hF : Cubature.SpinNormal d j s F)
    (hΩ : ∀ X, F X ≠ 0 → X ⊆ Ω) :
    s.scaledY d j ≤ s.R d ^ 2 * kinSum (stdSign _).sgn F + exterior d s Ω := by
  let ψ := confOf F
  have hn : nsq ψ = 1 := by
    rw [← sum_sqn_holeVec,holeVec_confOf F hF.dummy]
    exact hF.unit
  have hs : ∀ η, ψ η ≠ 0 → (holes η).card = j ∧ ∀ x ∈ holes η, x ∈ Ω := by
    intro η hh
    have ht : F (holes η) ≠ 0 := fun h => hh (by simp [ψ,confOf,h])
    exact ⟨Classical.byContradiction (fun h => ht (hF.holes _ h)),fun _ hx => hΩ _ ht hx⟩
  have hj : j ≤ torusSites d s.L := by
    obtain ⟨η,hη⟩ : ∃ η, ψ η ≠ 0 := by
      by_contra! hh
      simp [nsq,hh] at hn
    rw [← (hs _ hη).1,← card_site_dim]
    exact Finset.card_le_univ _
  have hL : 3 ≤ s.L := by have := s.valid.1; omega
  have hj' : 0 ≤ exchangeJ s.U := (div_pos (by norm_num) s.positive).le
  have hi := insert_trial (torusGraph d.toNat s.L) hj' (fun x => x ∈ Ω) ψ hs hn
  have hh : SuppOn (fun η => (holes η).card = j) ψ :=
    fun η h => Classical.byContradiction fun hx => h (hs η hx).1
  rw [Split.qf_tj hL _ 0 j hh,hn,kin_eq_kinSum hL,holeVec_confOf F hF.dummy] at hi
  rw [Sample.scaledY,HubbardDoping.torusY_eq d s.L s.valid s.U _ hj]
  unfold exterior
  dsimp only
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [show d.toReal = (d.toNat:ℝ) by cases d <;> norm_num [Dim.toReal,Dim.toNat]]
  linarith only [hi]

end Trial

end HubbardRegion
