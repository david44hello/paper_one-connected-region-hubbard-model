-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardSurface.CellMeas
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardRegion.Cubature.Bound
public import HubbardDoping.Main.Bridge
import all HubbardSurface.CellMeas
import HubbardCoexistence.Phys.PhaseMeasure.Hopping

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Cubature
open Mixture Readout Orbital Discrete HubbardDoping.Body
variable {d : Dim} {s : Sample} {j k : ℕ}
  {sg : Sites d s → Sites d s → ℝ} {f : Finset (Sites d s) → ℂ} {χ : Sites d s → Spinor}

open HubbardDoping HubbardDoping.Spin HubbardCoexistence.Phys HubbardSurface HubbardSurface.CellMeas

abbrev SpinState (d : Dim) (s : Sample) := Finset (Sites d s) → Cfg (Sites d s) → ℂ

structure SpinNormal (d : Dim) (j : ℕ) (s : Sample) (F : SpinState d s) : Prop where
  dummy : ∀ X, Dummy X (F X)
  holes : ∀ X, X.card ≠ j → F X = 0
  unit : ∑ X, sqn (F X) = 1

def SpinEstimate (d : Dim) (j : ℕ) (s : Sample) (c : Cut d (s.R d) k) (ε : ℝ) : Prop :=
  ∀ (sg : Sites d s → Sites d s → ℝ) (F : SpinState d s), IsSignRule sg →
    SpinNormal d j s F → Bound d j s c sg (fun X => sqn (F X))
      ((1+ε) * (s.R d ^ 2 * kinSum sg F) + ε)

def SpinBound (d : Dim) (j : ℕ) : Prop :=
  ∀ k : ℕ, ∀ a ε : ℝ, 0 < a → 0 < ε → ∃ C R₀ : ℝ, 0 < C ∧
    ∀ s : Sample, R₀ ≤ s.R d → a*s.R d ≤ s.L →
      ∃ c : Cut d (s.R d) k, (s.R d)^2 ≤ C * (c.step:ℝ)^2 ∧ SpinEstimate d j s c ε

/-- The vacancy gauge preserves every hole-set probability. This is the gauge
calculation from CellMeas.pure_torus_measurement before the cell measurement. -/
theorem pure_represent (h : ℕ) (hhN : h ≤ torusSites d s.L)
    (ψ : Fock (Sites d s × Fin 2)) (hψ1 : ‖ψ‖ = 1)
    (hψ : ψ ∈ projectedSpace (Sites d s) ⊓
      electronSector (Sites d s × Fin 2) (torusSites d s.L - h)) :
    ∃ F : SpinState d s, SpinNormal d h s F ∧
      (∀ X, holeSetProb (pureOp ψ) X = sqn (F X)) ∧
      stateExpect (torusKOp d s.L h) (pureOp ψ) = kinSum (stdSign _).sgn F := by
  have hL := s.valid
  have hL3 : 3 ≤ s.L := by have := hL.1; omega
  have hdreal := dim_toReal_eq d
  have hcard_sites : Fintype.card (Site d.toNat s.L) = torusSites d s.L := by
    unfold Site torusSites
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hproj : ψ ∈ projectedSpace (Site d.toNat s.L) := (Submodule.mem_inf.mp hψ).1
  have hsec : ψ ∈ electronSector (Site d.toNat s.L × Fin 2) (torusSites d s.L - h) :=
    (Submodule.mem_inf.mp hψ).2
  obtain ⟨g, hg, hg_ex⟩ := exists_global_vacancyGauge (torusGraph d.toNat s.L)
    (HubbardCoexistence.Phys.torus_bipartite d.toNat s.L hL.2)
  set Φ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat s.L) := toAmp g ψ with hΦdef
  have hfrom_Φ : fromAmp g Φ = ψ := fromAmp_toAmp hg.sq_one hproj
  have hΦnorm_sq : ‖Φ‖ ^ 2 = 1 := by
    have h1 := norm_fromAmp_sq hg.sq_one Φ
    rw [hfrom_Φ, hψ1, one_pow] at h1
    exact h1.symm
  have hΦnsq : HubbardCoexistence.Phys.nsq (fun η => Φ η) = 1 := by
    unfold HubbardCoexistence.Phys.nsq
    rw [← HubbardCoexistence.Phys.Measurement.norm_sq_eq Φ, hΦnorm_sq]
  have hΦsupp : HubbardCoexistence.Phys.SuppOn
      (fun η => (HubbardCoexistence.Phys.holes η).card = h) (fun η => Φ η) := by
    intro η hη
    have hcard := HubbardCoexistence.Phys.card_emb η
    have hne : (HubbardCoexistence.Phys.emb η).card ≠ torusSites d s.L - h := by omega
    change (g η : ℂ) * ψ (HubbardCoexistence.Phys.emb η) = 0
    rw [hsec _ hne, mul_zero]
  -- Identities relating Fock expectations of `fromAmp g χ` to `Amp` quantities.
  have hK_fromAmp : ∀ χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat s.L),
      HubbardCoexistence.Phys.SuppOn (fun η => (HubbardCoexistence.Phys.holes η).card = h)
        (fun η => χ η) →
      stateExpect (torusKOp d s.L h) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
        HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat s.L)
          (fun η => χ η) := by
    intro χ hχ
    have htJ0 := tJOp_pureOp_fromAmp hg 0 χ
    have hqf0 := HubbardCoexistence.Phys.Split.qf_tj hL3 (HubbardCoexistence.Phys.stdSign _) 0 h hχ
    rw [zero_mul, sub_zero] at hqf0
    have hKsub : torusKOp d s.L h =
        tJOp (torusGraph d.toNat s.L) 0 + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _) := by
      unfold torusKOp tJOp
      simp
    have h1 : stateExpect (torusKOp d s.L h) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
        stateExpect (tJOp (torusGraph d.toNat s.L) 0) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) +
          2 * d.toReal * (h : ℝ) * ‖fromAmp g χ‖ ^ 2 := by
      have hinner_self : ⟪fromAmp g χ, fromAmp g χ⟫_ℂ = ((‖fromAmp g χ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [hKsub, stateExpect_pureOp, LinearMap.add_apply, inner_add_right, Complex.add_re,
          ← stateExpect_pureOp, LinearMap.smul_apply, Module.End.one_apply, inner_smul_right,
          hinner_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h1, htJ0, hqf0, norm_fromAmp_sq hg.sq_one χ,
        HubbardCoexistence.Phys.Measurement.norm_sq_eq χ, hdreal]
    unfold HubbardCoexistence.Phys.nsq
    ring

  let F := holeVec (fun η => Φ η)
  refine ⟨F,⟨holeVec_dummy _,?_,(sum_sqn_holeVec _).trans hΦnsq⟩,?_,?_⟩
  · intro X hx
    funext σ
    unfold F
    rw [holeVec_eq]
    have he : Φ (mkConf X σ) = 0 :=
      hΦsupp (mkConf X σ) (by simpa only [holes_mkConf] using hx)
    simp [he]
  · intro X
    rw [← hfrom_Φ,holeSetProb_pureOp_fromAmp hg.sq_one,PhaseMeasure.norm_dia_sq]
    have h := sum_sets (fun η => Φ η) (fun Y => Y = X)
    simpa [F,ite_mul,ite_pow] using h.symm
  rw [← hfrom_Φ,hK_fromAmp Φ hΦsupp,kin_eq_kinSum hL3]

end Cubature
end HubbardRegion
