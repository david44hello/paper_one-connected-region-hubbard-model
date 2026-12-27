-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardSurface.CellMeas
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardRegion.Readout.Measurement
public import HubbardCoexistence.Phys.PhaseMeasure.Cells
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
public import HubbardCoexistence.Phys.PhaseMeasure.Hopping
import HubbardCoexistence.Phys.PhaseMeasure.Window
import all HubbardSurface.CellMeas
public import HubbardRegion.Joint.Conditional
import all HubbardRegion.Joint.Conditional

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys HubbardDoping HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexOrder
/-! The commuting measurement of HubbardSurface.CellMeas, retaining a bound
on the singlet number separately for each hole configuration and each cell.
The unchanged kinetic and leakage arguments are from pure_torus_measurement. -/
set_option maxHeartbeats 2000000 in
theorem pure_caps (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L l q h : ℕ) [NeZero L] (η₁ : ℝ)
        (ψ : Fock (Site d.toNat L × Fin 2)),
        IsEvenTorusSize L → 1 ≤ l → 100 * l ≤ L → 1 ≤ q →
        1 ≤ h → h ≤ torusSites d L →
        0 < η₁ → η₁ < exchangeDensity d.toNat →
        ‖ψ‖ = 1 →
        ψ ∈ projectedSpace (Site d.toNat L) ⊓
          electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) →
        0 ≤ stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) ∧
        ∃ (M : ℕ) (w : Fin M → ℝ)
          (ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)))
          (Ωs : Fin M → Finset (Site d.toNat L)),
          (∀ s, 0 ≤ w s) ∧ (∑ s, w s = 1) ∧
          (∀ s, (ρs s).IsPositive ∧ LinearMap.trace ℂ _ (ρs s) = 1 ∧
            LinearMap.range (ρs s) ≤ projectedSpace (Site d.toNat L) ⊓
              electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ∧
          (∀ X : Finset (Site d.toNat L),
            holeSetProb (HubbardCoexistence.Phys.pureOp ψ) X = ∑ s, w s * holeSetProb (ρs s) X) ∧
          (∑ s, w s * stateExpect (torusKOp d L h) (ρs s) ≤
            (Real.sqrt (stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ)) +
              C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ)) ^ 2) ∧
          (∀ s x, 0 ≤ stateExpect (emptyOp x) (ρs s)) ∧
          (∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
            (2 / η₁) * (C * (l : ℝ) ^ 2 *
              stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) +
              C / (q : ℝ) * (h : ℝ))) ∧
          Caps l (η₁+C*(1/(l:ℝ)+1/(q:ℝ))) (pureOp ψ) w ρs Ωs := by
  have hd2 : 2 ≤ d.toNat := by cases d <;> decide
  have hd1 : 1 ≤ d.toNat := by omega
  have hd0 : (0 : ℝ) < (d.toNat : ℝ) := by exact_mod_cast hd1
  have hd1' : (1 : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast hd1
  have hdreal : d.toReal = (d.toNat : ℝ) := dim_toReal_eq d
  obtain ⟨C₁, hC₁, hleak⟩ := HubbardCoexistence.Phys.PhaseMeasure.sum_vac_torOp_le d.toNat hd2
  obtain ⟨C_cell, hCcell, Hcell⟩ := HubbardCoexistence.Phys.cellSinglets_le d.toNat hd1
  obtain ⟨C_sum, hCsum, Hsum⟩ := HubbardCoexistence.Phys.sum_cellSinglets d.toNat
  set C : ℝ := 16 * (d.toNat : ℝ) + C₁ + C_cell + C_sum + 16 with hCdef
  refine ⟨C, by positivity, ?_⟩
  intro L l q h _ η₁ ψ hL hl h100l hq hh1 hhN hη₁ hη₁a hψ1 hψ
  have hL3 : 3 ≤ L := by have := hL.1; omega
  have hlL : l ≤ L := by omega
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hN2 : 2 ≤ q + 1 := by omega
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hNq : ((q + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by push_cast; linarith
  have hcard_sites : Fintype.card (Site d.toNat L) = torusSites d L := by
    unfold Site torusSites
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hN_eq : (torusSites d L : ℝ) = (L : ℝ) ^ d.toNat := by
    unfold torusSites; push_cast; rfl
  have hproj : ψ ∈ projectedSpace (Site d.toNat L) := (Submodule.mem_inf.mp hψ).1
  have hsec : ψ ∈ electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) :=
    (Submodule.mem_inf.mp hψ).2
  obtain ⟨g, hg, hg_ex⟩ := exists_global_vacancyGauge (torusGraph d.toNat L)
    (HubbardCoexistence.Phys.torus_bipartite d.toNat L hL.2)
  set Φ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L) := toAmp g ψ with hΦdef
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
    have hne : (HubbardCoexistence.Phys.emb η).card ≠ torusSites d L - h := by omega
    change (g η : ℂ) * ψ (HubbardCoexistence.Phys.emb η) = 0
    rw [hsec _ hne, mul_zero]
  -- Identities relating Fock expectations of `fromAmp g χ` to `Amp` quantities.
  have hK_fromAmp : ∀ χ : HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L),
      HubbardCoexistence.Phys.SuppOn (fun η => (HubbardCoexistence.Phys.holes η).card = h)
        (fun η => χ η) →
      stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
        HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L)
          (fun η => χ η) := by
    intro χ hχ
    have htJ0 := tJOp_pureOp_fromAmp hg 0 χ
    have hqf0 := HubbardCoexistence.Phys.Split.qf_tj hL3 (HubbardCoexistence.Phys.stdSign _) 0 h hχ
    rw [zero_mul, sub_zero] at hqf0
    have hKsub : torusKOp d L h =
        tJOp (torusGraph d.toNat L) 0 + ((2 * d.toReal * (h : ℝ) : ℝ) : ℂ) • (1 : Module.End ℂ _) := by
      unfold torusKOp tJOp
      simp
    have h1 : stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) =
        stateExpect (tJOp (torusGraph d.toNat L) 0) (HubbardCoexistence.Phys.pureOp (fromAmp g χ)) +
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
  have hKψ_eq : stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) =
      HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L)
        (fun η => Φ η) := by
    rw [← hfrom_Φ]; exact hK_fromAmp Φ hΦsupp
  have hKψ_nn : 0 ≤ stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) := by
    rw [hKψ_eq]
    exact HubbardCoexistence.Phys.Split.kin_nonneg _ _
  refine ⟨hKψ_nn, ?_⟩
  -- Build the measurement ensemble using `meas A ω Φ`.
  set A := HubbardCoexistence.Phys.PhaseMeasure.torOp d.toNat L l with hA
  have hsa : ∀ i, IsSelfAdjoint (A i) := HubbardCoexistence.Phys.PhaseMeasure.torOp_selfAdjoint
  have hcm : ∀ i j, Commute (A i) (A j) := HubbardCoexistence.Phys.PhaseMeasure.torOp_comm
  have hvA : ∀ (x : Site d.toNat L) i, Commute (HubbardCoexistence.Phys.Measurement.vac x) (A i) :=
    fun x i => HubbardCoexistence.Phys.Measurement.vac_comm_exOp x _
  let ι := (Fin d.toNat → Fin (L + 1)) → ZMod (q + 1)
  let M := Fintype.card ι
  let e : Fin M ≃ ι := (Fintype.equivFin ι).symm
  have hre : ∀ {N' : Type} [AddCommMonoid N'] (F : ι → N'), ∑ s : Fin M, F (e s) = ∑ ω : ι, F ω :=
    fun F => e.sum_comp F
  let Φs : Fin M → HubbardCoexistence.Phys.Measurement.Amp (Site d.toNat L) :=
    fun s => HubbardCoexistence.Phys.Measurement.meas A (e s) Φ
  let w : Fin M → ℝ := fun s => ‖Φs s‖ ^ 2
  let ψs : Fin M → Fock (Site d.toNat L × Fin 2) := fun s =>
    if 0 < w s then (((Real.sqrt (w s))⁻¹ : ℝ) : ℂ) • fromAmp g (Φs s) else ψ
  let ρs : Fin M → Module.End ℂ (Fock (Site d.toNat L × Fin 2)) :=
    fun s => HubbardCoexistence.Phys.pureOp (ψs s)
  let r : Fin M → (Fin d.toNat → Fin (L + 1)) → ℝ :=
    fun s i => (d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle (e s i)
  let Ωs : Fin M → Finset (Site d.toNat L) :=
    fun s => Finset.univ.filter fun x : Site d.toNat L =>
      r s (HubbardCoexistence.Phys.torCell l x) < η₁ / 2
  have hΦs_supp : ∀ s, HubbardCoexistence.Phys.SuppOn
      (fun η => (HubbardCoexistence.Phys.holes η).card = h) (fun η => Φs s η) :=
    fun s => HubbardCoexistence.Phys.PhaseMeasure.suppOn_meas
      (HubbardCoexistence.Phys.PhaseMeasure.torWt d.toNat L l) (e s) hΦsupp
  have hw0 : ∀ s, 0 ≤ w s := fun s => sq_nonneg _
  have hw1 : ∑ s, w s = 1 := by
    change ∑ s, ‖HubbardCoexistence.Phys.Measurement.meas A (e s) Φ‖ ^ 2 = 1
    rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω Φ‖ ^ 2,
        HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa Φ, hΦnorm_sq]
  have hψs_spec : ∀ s, ‖ψs s‖ = 1 ∧
      ψs s ∈ projectedSpace (Site d.toNat L) ⊓
        electronSector (Site d.toNat L × Fin 2) (torusSites d L - h) := by
    intro s
    dsimp only [ψs]
    split_ifs with hws
    · have hnorm_f : ‖fromAmp g (Φs s)‖ = Real.sqrt (w s) := by
        have hsq : ‖fromAmp g (Φs s)‖ ^ 2 = w s := norm_fromAmp_sq hg.sq_one (Φs s)
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hsqrt_pos : 0 < Real.sqrt (w s) := Real.sqrt_pos.mpr hws
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos),
            hnorm_f, inv_mul_cancel₀ hsqrt_pos.ne']
      · rw [Submodule.mem_inf]
        refine ⟨Submodule.smul_mem _ _ (fromAmp_mem_projected g (Φs s)), ?_⟩
        rw [← hcard_sites]
        exact Submodule.smul_mem _ _ (fromAmp_mem_sector g (by omega) (hΦs_supp s))
    · exact ⟨hψ1, hψ⟩
  have hw_stateExpect : ∀ (B : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) (s : Fin M),
      w s * stateExpect B (ρs s) =
        stateExpect B (HubbardCoexistence.Phys.pureOp (fromAmp g (Φs s))) := by
    intro B s
    dsimp only [ρs, ψs]
    split_ifs with hws
    · rw [stateExpect_pureOp, stateExpect_pureOp, map_smul, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hsq : (Real.sqrt (w s))⁻¹ * (Real.sqrt (w s))⁻¹ = (w s)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hws.le]
      rw [hsq, ← mul_assoc, mul_inv_cancel₀ hws.ne', one_mul]
    · have hws0 : w s = 0 := le_antisymm (not_lt.mp hws) (hw0 s)
      have hΦ0 : Φs s = 0 := by
        have : ‖Φs s‖ ^ 2 = 0 := hws0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
      have hfrom0 : fromAmp g (Φs s) = 0 := by
        have hsq : ‖fromAmp g (Φs s)‖ ^ 2 = 0 := by
          rw [norm_fromAmp_sq hg.sq_one, hΦ0, norm_zero, zero_pow two_ne_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hws0, zero_mul, hfrom0, stateExpect_pureOp, map_zero, inner_zero_left, Complex.zero_re]
  have hw_holeSetProb : ∀ (X : Finset (Site d.toNat L)) (s : Fin M),
      w s * holeSetProb (ρs s) X =
        holeSetProb (HubbardCoexistence.Phys.pureOp (fromAmp g (Φs s))) X := by
    intro X s
    dsimp only [ρs, ψs]
    split_ifs with hws
    · unfold holeSetProb
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs
      · rw [basisProb_pureOp, basisProb_pureOp, fock_smul_apply, norm_mul, mul_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hws)),
            inv_pow, Real.sq_sqrt hws.le, ← mul_assoc, mul_inv_cancel₀ hws.ne', one_mul]
      · simp
    · have hws0 : w s = 0 := le_antisymm (not_lt.mp hws) (hw0 s)
      have hΦ0 : Φs s = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hws0)
      have hfrom0 : fromAmp g (Φs s) = 0 := by
        have hsq : ‖fromAmp g (Φs s)‖ ^ 2 = 0 := by
          rw [norm_fromAmp_sq hg.sq_one, hΦ0, norm_zero, zero_pow two_ne_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [hws0, zero_mul, hfrom0]
      unfold holeSetProb
      symm
      refine Finset.sum_eq_zero fun S _ => ?_
      split_ifs
      · rw [basisProb_pureOp, PiLp.zero_apply, norm_zero, zero_pow two_ne_zero]
      · rfl
  have h13 : (d.toNat : ℝ) * (13 / ((q + 1 : ℕ) : ℝ)) ≤ C / (q : ℝ) := by
    have h1 : 13 / ((q + 1 : ℕ) : ℝ) ≤ 13 / (q : ℝ) := by
      push_cast
      exact div_le_div_of_nonneg_left (by norm_num) hq0 (by linarith)
    calc (d.toNat : ℝ) * (13 / ((q + 1 : ℕ) : ℝ))
        ≤ (d.toNat : ℝ) * (13 / (q : ℝ)) := mul_le_mul_of_nonneg_left h1 hd0.le
      _ = 13 * (d.toNat : ℝ) / (q : ℝ) := by ring
      _ ≤ C / (q : ℝ) := by gcongr; linarith
  refine ⟨M, w, ρs, Ωs, hw0, hw1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Valid density operators in `projectedSpace ⊓ electronSector (N - h)`.
  · intro s
    exact ⟨pureOp_isPositive (ψs s), pureOp_trace (hψs_spec s).1, pureOp_range_le (hψs_spec s).2⟩
  -- 2. Exact preservation of `holeSetProb`.
  · intro X
    simp_rw [hw_holeSetProb X, holeSetProb_pureOp_fromAmp hg.sq_one]
    rw [← hfrom_Φ, holeSetProb_pureOp_fromAmp hg.sq_one]
    have hcX : HubbardCoexistence.Phys.PhaseMeasure.HoleFun
        (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
          if HubbardCoexistence.Phys.holes η = X then 1 else 0) :=
      HubbardCoexistence.Phys.PhaseMeasure.holeFun_comp fun Y => if Y = X then 1 else 0
    have hcomm : ∀ i, Commute (HubbardCoexistence.Phys.PhaseMeasure.dia
        (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
          if HubbardCoexistence.Phys.holes η = X then 1 else 0)) (A i) :=
      fun i => HubbardCoexistence.Phys.PhaseMeasure.dia_comm_exOp hcX _
    have hstep : ∀ s : Fin M,
        ‖HubbardCoexistence.Phys.PhaseMeasure.dia
          (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
            if HubbardCoexistence.Phys.holes η = X then 1 else 0) (Φs s)‖ ^ 2 =
        ‖HubbardCoexistence.Phys.Measurement.meas A (e s)
          (HubbardCoexistence.Phys.PhaseMeasure.dia
            (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
              if HubbardCoexistence.Phys.holes η = X then 1 else 0) Φ)‖ ^ 2 := fun s => by
      dsimp only [Φs]
      rw [HubbardCoexistence.Phys.Measurement.commute_meas hcomm]
    simp_rw [hstep]
    rw [hre fun ω => ‖HubbardCoexistence.Phys.Measurement.meas A ω
          (HubbardCoexistence.Phys.PhaseMeasure.dia
            (fun η : HubbardCoexistence.Phys.TJConf (Site d.toNat L) =>
              if HubbardCoexistence.Phys.holes η = X then 1 else 0) Φ)‖ ^ 2,
        HubbardCoexistence.Phys.Measurement.sum_norm_meas (N := q + 1) hN2 hsa]
  -- 4. Kinetic energy upper bound.
  · simp_rw [hw_stateExpect (torusKOp d L h)]
    have hK_eq_s : ∀ s, stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp (fromAmp g (Φs s))) =
        HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _) (torusGraph d.toNat L)
          (fun η => Φs s η) := fun s => hK_fromAmp (Φs s) (hΦs_supp s)
    simp_rw [hK_eq_s, hKψ_eq]
    rw [hre fun ω => HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _)
          (torusGraph d.toNat L) (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η)]
    refine (HubbardCoexistence.Phys.PhaseMeasure.sum_kin_meas (s := HubbardCoexistence.Phys.stdSign _)
      (HubbardCoexistence.Phys.torus_degLe d.toNat L) hN2
      (HubbardCoexistence.Phys.PhaseMeasure.torWt d.toNat L l)
      (δ := 8 * ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d.toNat) (by positivity)
      (fun a x y => HubbardCoexistence.Phys.PhaseMeasure.gen_transport_le hd1 hl hlL a x y)
      hΦsupp).trans ?_
    refine pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ?_) 2
    have he : (((2 * d.toNat : ℕ) : ℝ) / 2 * ((h : ℝ) * ‖Φ‖ ^ 2)) = (d.toNat : ℝ) * (h : ℝ) := by
      rw [hΦnorm_sq]; push_cast; ring
    have hsq : Real.sqrt (d.toNat : ℝ) ≤ (d.toNat : ℝ) := by
      rw [Real.sqrt_le_left hd0.le]; nlinarith
    rw [he, Real.sqrt_mul hd0.le]
    calc 8 * ((q + 1 : ℕ) : ℝ) / (l : ℝ) ^ d.toNat * (Real.sqrt (d.toNat : ℝ) * Real.sqrt (h : ℝ))
        ≤ 8 * (2 * (q : ℝ)) / (l : ℝ) ^ d.toNat * ((d.toNat : ℝ) * Real.sqrt (h : ℝ)) := by gcongr
      _ = 16 * (d.toNat : ℝ) * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ) := by ring
      _ ≤ C * (q : ℝ) / (l : ℝ) ^ d.toNat * Real.sqrt (h : ℝ) := by gcongr; linarith
  -- 5. Nonnegativity of `emptyOp` expectations.
  · intro s x
    exact stateExpect_emptyOp_pureOp_nonneg x (ψs s)
  -- 6. Leakage of vacancies outside `Ωs s`.
  · have hleak_tot :
        ∑ s, ∑ x : Site d.toNat L,
          HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) *
            r s (HubbardCoexistence.Phys.torCell l x) ≤
        C * (l : ℝ) ^ 2 * stateExpect (torusKOp d L h) (HubbardCoexistence.Phys.pureOp ψ) +
          C / (q : ℝ) * (h : ℝ) := by
      rw [hKψ_eq, hre fun ω => ∑ x : Site d.toNat L,
            HubbardCoexistence.Phys.vacProb x
              (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) *
              ((d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle
                (ω (HubbardCoexistence.Phys.torCell l x))),
          Finset.sum_comm]
      have h1 : ∀ x : Site d.toNat L,
          ∑ ω : ι, HubbardCoexistence.Phys.vacProb x
              (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) *
              ((d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle
                (ω (HubbardCoexistence.Phys.torCell l x))) ≤
          (d.toNat : ℝ) * (⟪HubbardCoexistence.Phys.Measurement.vac x Φ,
              A (HubbardCoexistence.Phys.torCell l x)
                (HubbardCoexistence.Phys.Measurement.vac x Φ)⟫_ℂ).re +
            C / (q : ℝ) * ‖HubbardCoexistence.Phys.Measurement.vac x Φ‖ ^ 2 := by
        intro x
        have he : ∀ ω : ι,
            HubbardCoexistence.Phys.vacProb x
              (fun η => HubbardCoexistence.Phys.Measurement.meas A ω Φ η) *
              ((d.toNat : ℝ) * HubbardCoexistence.Phys.Measurement.readAngle
                (ω (HubbardCoexistence.Phys.torCell l x))) =
            (d.toNat : ℝ) * (HubbardCoexistence.Phys.Measurement.readAngle
                (ω (HubbardCoexistence.Phys.torCell l x)) *
              ‖HubbardCoexistence.Phys.Measurement.meas A ω
                (HubbardCoexistence.Phys.Measurement.vac x Φ)‖ ^ 2) := by
          intro ω
          rw [HubbardCoexistence.Phys.PhaseMeasure.vacProb_eq,
              HubbardCoexistence.Phys.Measurement.commute_meas (hvA x)]; ring
        simp_rw [he]
        rw [← Finset.mul_sum]
        have h2 := (abs_le.mp (HubbardCoexistence.Phys.Measurement.reading_mean (N := q + 1) hN2
          hsa hcm (HubbardCoexistence.Phys.torCell l x)
          (HubbardCoexistence.Phys.PhaseMeasure.torOp_nonneg _)
          (HubbardCoexistence.Phys.PhaseMeasure.torOp_le_one _)
          (HubbardCoexistence.Phys.Measurement.vac x Φ))).2
        have h3 := mul_le_mul_of_nonneg_left h2 hd0.le
        have h4 := mul_le_mul_of_nonneg_right h13 (sq_nonneg ‖HubbardCoexistence.Phys.Measurement.vac x Φ‖)
        linarith
      refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum (s := Finset.univ) (a := C / (q : ℝ)),
          HubbardCoexistence.Phys.PhaseMeasure.sum_vac_card hΦsupp, hΦnorm_sq, mul_one]
      refine add_le_add ((hleak L l (HubbardCoexistence.Phys.stdSign _) Φ hl h100l).trans ?_) le_rfl
      have hk : 0 ≤ HubbardCoexistence.Phys.kin (HubbardCoexistence.Phys.stdSign _)
          (torusGraph d.toNat L) (fun η => Φ η) :=
        HubbardCoexistence.Phys.Split.kin_nonneg _ _
      gcongr
      linarith
    have hmarkov :
        ∑ s, w s * ∑ x ∈ (Ωs s)ᶜ, stateExpect (emptyOp x) (ρs s) ≤
        (2 / η₁) * ∑ s, ∑ x : Site d.toNat L,
          HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) *
            r s (HubbardCoexistence.Phys.torCell l x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ x ∈ (Ωs s)ᶜ, w s * stateExpect (emptyOp x) (ρs s)
          = ∑ x ∈ (Ωs s)ᶜ, HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hw_stateExpect (emptyOp x) s, emptyOp_pureOp_fromAmp hg.sq_one]
        _ ≤ ∑ x ∈ (Ωs s)ᶜ,
              (2 / η₁) * (HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) *
                r s (HubbardCoexistence.Phys.torCell l x)) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hge : η₁ / 2 ≤ r s (HubbardCoexistence.Phys.torCell l x) := by
              have hnot : ¬(r s (HubbardCoexistence.Phys.torCell l x) < η₁ / 2) := by
                simpa [Ωs] using hx
              exact not_lt.mp hnot
            have h1le : 1 ≤ (2 / η₁) * r s (HubbardCoexistence.Phys.torCell l x) := by
              have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 2 / η₁)
              have heq : (2 / η₁) * (η₁ / 2) = 1 := by field_simp [hη₁.ne']
              linarith
            have hvp : 0 ≤ HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) :=
              HubbardCoexistence.Phys.Split.vacProb_nonneg _ _
            have hmul := mul_le_mul_of_nonneg_left h1le hvp
            linarith
        _ ≤ ∑ x : Site d.toNat L,
              (2 / η₁) * (HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) *
                r s (HubbardCoexistence.Phys.torCell l x)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => ?_
            have hvp : 0 ≤ HubbardCoexistence.Phys.vacProb x (fun η => Φs s η) :=
              HubbardCoexistence.Phys.Split.vacProb_nonneg _ _
            have hr0 : 0 ≤ r s (HubbardCoexistence.Phys.torCell l x) :=
              mul_nonneg hd0.le (HubbardCoexistence.Phys.Measurement.readAngle_nonneg _)
            positivity
    exact hmarkov.trans (mul_le_mul_of_nonneg_left hleak_tot (by positivity))
  · rw [← hfrom_Φ]
    exact caps_pure hd1 hq hCcell (by unfold C; linarith) hη₁ h13 hl0
      (fun i χ => (Hcell L l i (fun η => χ η) hL3 hl hlL).2)
      hg Φ e w ρs hw_holeSetProb
end Joint
end HubbardRegion
