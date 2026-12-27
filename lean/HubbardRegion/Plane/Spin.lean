-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Bill
public import HubbardDoping.Main.Loops
public import HubbardRegion.Plane.Body.OneBody
public import HubbardRegion.Plane.Body.Bracket
import all HubbardPlane.Body.General
import all HubbardPlane.Body.OneBody

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Cubature
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin Mixture HubbardPlane


set_option maxHeartbeats 1200000 in
theorem plane_spin (j : ℕ) : SpinBound .d2 j := by
  intro k a η ha hη
  obtain ⟨u,hu⟩ := tuning_close (tol_pos k)
  let _ : Tuning := u
  have hu' : alpha .d2 - slopeA ≤ tol k := by rw [← limitA_eq]; exact hu
  have hv : slopeA ∈ Set.Ioo 0 (alpha .d2) := ⟨slope_pos,by rw [← limitA_eq]; exact slope_lt⟩
  obtain ⟨C,hC,hpt⟩ := sharp_one_body
  obtain ⟨D,hD,hav⟩ := sharp_bracket_average (loopBound 2 (by decide)) (twoHoleBound 2 (by decide))
  obtain ⟨δ,hδ,hδc,hδd,he,he'⟩ := small C D j hC hD hη
  obtain ⟨N,hN,hpoint⟩ := hpt δ hδ hδc
  obtain ⟨m⟩ := mesh_size hN ha hv hu'
  have hp := m.positive
  have hβ : 1 ≤ (m.β⁻¹)^2 := one_le_pow₀ (one_le_inv₀ hp |>.mpr m.small)

  obtain ⟨b,H,hb,hH,hop⟩ := hpoint _ hβ
  obtain ⟨κ,ε₀,hκ,hκ',hε₀,havg⟩ := hav δ hδ hδd b H m.β a hb hH hp ha
  refine ⟨(m.β⁻¹)^2,max (((k:ℝ)+1)/m.β) (max H ε₀⁻¹),by positivity,fun s hr hl => ?_⟩
  have hR := s.R_pos .d2
  have hε := inv_pos.mpr hR
  obtain ⟨hr',hr''⟩ := max_le_iff.mp hr
  have h1 : H * ((s.R .d2)⁻¹)^2 ≤ 1 := by
    have hh := (max_le_iff.mp hr'').1
    have hR' := hH.trans hh
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact hh.trans (le_self_pow₀ hR' two_ne_zero)
  have h2 : (s.R .d2)⁻¹ ≤ ε₀ := (inv_le_comm₀ hR hε₀).mpr (max_le_iff.mp hr'').2
  obtain ⟨c,hc,hn,hs,ht,hcut,hh⟩ := m.choose hR hr' hl
  refine ⟨c,hcut,fun sg F hsg hF => ?_⟩
  obtain ⟨l,v,w,r,hl1,hl2,hsize,hw1,hw2,hr1,hr2,iA,iB,iZ,hA,hB,hZ⟩ :=
    havg _ s.L sg F c.step hε h2 (by simpa using hl) hs hsg hF.dummy
  obtain ⟨iM,hM⟩ := integral_mass_general l v sg F hF.dummy
  have hm : holeSum (d := 2) (L := s.L) sg F = (j:ℝ) := hole_mass hF hsg
  rw [hm] at hA hB hZ hM
  rw [← integral_const_mul] at hZ
  obtain ⟨hi,hb'⟩ := integrated hC hD hδ hR (kin_nonneg (d := .d2) (s := s) sg F)
    he he' iA iB (iZ.const_mul H) iM hA hB hZ hM
  refine test_labels hF (cellIdx l v) _ hi hb' fun ξ => ?_
  have hu := cbar_unit l v ξ
  refine ⟨fun x => vec (cbar l v ξ x),fun x => unit_vec (hu x),?_⟩
  refine (plane_form s c hc δ sg _ _ hu).trans ?_
  simp only [hn,bill]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  unfold sharp_energyA energyB energyC
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun Y _ => ?_
  have hh' := (hop _ κ w r c.step l s.L v Y ξ (amplAt l v Y (amp sg F Y) ξ)
    (nAmp l v Y (amp sg F Y) ξ) hε h1 c.valid.2.1 hh ht hκ hκ' hl1 hl2 hsize hw1 hw2 hr1 hr2
    (amplAt_zero_of_flipped_general l v Y (amp sg F Y) ξ)
    (nAmp_flipped l v Y (amp sg F Y) ξ)).2
  have heq : (fun x i => cbar l v ξ x i * amp sg
      (fun X => ampl (cellIdx l v) X ξ (F X)) Y x) =
      fun x i => cbar l v ξ x i * amplAt l v Y (amp sg F Y) ξ x := by
    funext x i
    exact congrArg (cbar l v ξ x i * ·) (amplAt_eq_amp_general l v sg F Y ξ x).symm
  refine (congrArg (sharp_torQbar δ N c.step (cbar l v ξ)) heq).trans_le ?_
  simpa only [Finset.mul_sum] using hh'

end Cubature
end HubbardRegion
