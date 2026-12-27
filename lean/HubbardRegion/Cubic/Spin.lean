-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Bill
public import HubbardDoping.Main.Loops
public import HubbardRegion.Cubic.Body.OneBody
public import HubbardRegion.Cubic.Average
import all HubbardTexture.Body.General

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Cubature
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin Mixture HubbardTexture


set_option maxHeartbeats 1200000 in
theorem cubic_spin (j : ℕ) : SpinBound .d3 j := by
  intro k a η ha hη
  obtain ⟨u,hu⟩ := tuning_close (tol_pos k)
  let _ : Tuning := u
  have hu' : alpha .d3 - slopeA ≤ tol k := by rw [← limitA_eq]; exact hu
  have hv : slopeA ∈ Set.Ioo 0 (alpha .d3) := ⟨slope_pos,by rw [← limitA_eq]; exact slope_lt⟩
  obtain ⟨C,hC,hpt⟩ := sharp_one_body
  obtain ⟨D,hD,hav⟩ := averaged_sharp (loopBound 3 (by decide)) (twoHoleBound 3 (by decide))
  obtain ⟨δ,hδ,hδc,hδd,he,he'⟩ := small C D j hC hD hη
  obtain ⟨N,hN,hpoint⟩ := hpt δ hδ hδc
  obtain ⟨m⟩ := mesh_size hN ha hv hu'
  have hp := m.positive
  have hβ : 1 ≤ (m.β⁻¹)^2 := one_le_pow₀ (one_le_inv₀ hp |>.mpr m.small)

  obtain ⟨b,Cw,hb,hw,κ₀,hκ₀,hpoint'⟩ := hpoint _ hβ
  obtain ⟨κ,hκ,hκ',havg⟩ := hav δ hδ hδd b Cw hb hw κ₀ hκ₀
  obtain ⟨ε₁,H,hε₁,hH,hop⟩ := hpoint' κ hκ hκ'
  obtain ⟨ε₂,hε₂,havg'⟩ := havg H a hH ha
  refine ⟨(m.β⁻¹)^2,max (((k:ℝ)+1)/m.β) (max ε₁⁻¹ ε₂⁻¹),by positivity,fun s hr hl => ?_⟩
  have hR := s.R_pos .d3
  have hε := inv_pos.mpr hR
  obtain ⟨hr',hr''⟩ := max_le_iff.mp hr
  have h1 : (s.R .d3)⁻¹ ≤ ε₁ := (inv_le_comm₀ hR hε₁).mpr (max_le_iff.mp hr'').1
  have h2 : (s.R .d3)⁻¹ ≤ ε₂ := (inv_le_comm₀ hR hε₂).mpr (max_le_iff.mp hr'').2
  obtain ⟨c,hc,hn,_,ht,hcut,hh⟩ := m.choose hR hr' hl
  have hside : 2^(N+2) * c.step ≤ s.L :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : N+2 ≤ N+3))).trans ht
  refine ⟨c,hcut,fun sg F hsg hF => ?_⟩
  obtain ⟨l,v,w,r,hl1,hl2,hw1,hw2,hw3,hsize,hscale,iA,hA⟩ :=
    havg' _ s.L sg F hε h2 (by simpa using hl) hsg hF.dummy
  obtain ⟨iM,hM⟩ := integral_mass_general l v sg F hF.dummy
  have hm : holeSum (d := 3) (L := s.L) sg F = (j:ℝ) := hole_mass hF hsg
  rw [hm] at hA hM
  have hzero : 0 ≤ D*δ*(kinSum sg F + ((s.R .d3)⁻¹)^2*j) := by
    have := kin_nonneg (d := .d3) (s := s) sg F
    have : 0 < D := by linarith
    positivity
  obtain ⟨hi,hb'⟩ := integrated (Y := fun _ => 0) (Z := fun _ => 0)
    hC hD hδ hR (kin_nonneg (d := .d3) (s := s) sg F) he he' iA (integrable_zero _ _ _)
    (integrable_zero _ _ _) iM hA (by simpa using hzero) (by simpa using hzero) hM
  refine test_labels hF (cellIdx l v) _ hi hb' fun ξ => ?_
  have hu := cbar_unit l v ξ
  refine ⟨fun x => vec (cbar l v ξ x),fun x => unit_vec (hu x),?_⟩
  refine (cubic_form s c hc sg _ _ hu).trans_le ?_
  simp only [hn,bill]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [sharp_labelBracket,zero_add,add_zero,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hh' := (hop _ w r c.step l s.L v Y ξ (amplAt l v Y (amp sg F Y) ξ)
    hε h1 c.valid.2.1 hh hside hl1 hl2 hw1 hw2 hw3 hsize hscale
    (amplAt_zero_of_flipped_general l v Y (amp sg F Y) ξ)).2
  have heq : (fun x i => cbar l v ξ x i * amp sg
      (fun X => ampl (cellIdx l v) X ξ (F X)) Y x) =
      fun x i => cbar l v ξ x i * amplAt l v Y (amp sg F Y) ξ x := by
    funext x i
    exact congrArg (cbar l v ξ x i * ·) (amplAt_eq_amp_general l v sg F Y ξ x).symm
  refine (congrArg (sharp_torQbar N c.step (cbar l v ξ)) heq).trans_le ?_
  simpa only [sharp_bracket,Finset.mul_sum,mul_assoc] using hh'

end Cubature
end HubbardRegion
