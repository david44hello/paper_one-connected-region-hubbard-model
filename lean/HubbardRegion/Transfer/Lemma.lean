-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Transfer.Weight
public import HubbardRegion.Transfer.Complete
public import HubbardRegion.Transfer.Mixture
public import HubbardRegion.Transfer.Constants
public import HubbardCoexistence.Phys.Compare

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Block

open HubbardCoexistence.Phys HubLocal
variable {d : Dim} {s : Sample} {j : ℕ} {a : ℝ}

lemma transfer_pull (hj : j ≤ torusSites d s.L) (ha : 0 < a)
    (hn : (torusSites d s.L : ℝ) ≤ s.U^2)
    {ψ : Fock (Sites d s × Fin 2)} (hψ : HubVector d j s ψ)
    {g : TJConf (Sites d s) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat s.L) g)
    {X : TagConf (Sites d s) → ℂ}
    (hX : IsPull g (torusGraph d.toNat s.L) (2 * d.toNat) s.U j
      (a * ((torusSites d s.L : ℝ) / s.U^2 + j / s.U)) ψ X) :
    let C := scaleC a (2 * d.toNat) j
    ∃ σ : Operators d s,
      IsNearTJGround d s.L s.U j (C * ((torusSites d s.L : ℝ) / s.U^2 + 1 / s.U)) σ ∧
      CloseProjected d s (pureOp ψ) σ (C * Real.sqrt (torusSites d s.L) / s.U) := by
  have hcard : Fintype.card (Site d.toNat s.L) = torusSites d s.L := card_site _ _
  have hd := torus_degLe d.toNat s.L
  obtain ⟨h1,hw⟩ := kept_mass hg hX
  have he := cost_kept hg hX hd s.positive
  rw [← torusF_eq d _ s.valid _ j hj] at he
  have hm := kept_sector hg hX
  have hK := unit_projected (V := Site d.toNat s.L) (j := j) (by rw [hcard]; exact hj)
  rw [hcard] at hm hK
  obtain ⟨σ,hp,ht,hr,hq,hs⟩ := complete_state (A := tJOp (torusGraph d.toNat s.L) (exchangeJ s.U))
    hK hψ.2.1 hm h1 hw he
  have hn1 : (1 : ℝ) ≤ torusSites d s.L := by
    exact_mod_cast (show 1 ≤ s.L by have := s.valid.1; omega).trans (s.side_le_sites d)
  obtain ⟨hE,htr⟩ := scale_bounds (2 * d.toNat) j ha hn1 s.positive hn
  refine ⟨σ, ⟨hp,ht,hr,hq.trans (add_le_add_right hE _)⟩, ?_⟩
  intro O hO
  have hc := norm_close hX hd s.positive
  rw [hcard] at hc
  exact (hs O hO).trans ((add_le_add_left (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
    _).trans htr)

end Block

open HubbardCoexistence.Phys in
/-- Lemma 6.2 for pure or mixed Hubbard ground states with N−j electrons,
j ≤ N, N ≤ U² and sufficiently large U. The estimate holds uniformly over
projected contractions. -/
theorem lemma_6_2 (d : Dim) (j : ℕ) : Transfer d j := by
  obtain ⟨U₁, C₁, hU₁, hC₁, hdens⟩ := density_hub (2 * d.toNat)
  let Δ := 2 * d.toNat
  let C := Rot.rotC Δ
  have hC : 0 < C := by unfold C Rot.rotC; positivity
  refine ⟨U₁ + 1 + 2 * (3 * Δ + 1 + 2 * C), Block.scaleC (C + C₁) Δ j,
    by positivity, by unfold Block.scaleC; positivity, ?_⟩
  intro s hU hn ρ hρ
  refine Block.mixed_transfer ?_ ρ hρ
  intro ψ hψ
  have hj := hρ.1
  have hΔ : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hU1 : U₁ ≤ s.U := by linarith
  have hU2 : 1 ≤ s.U := by linarith
  have hUC : 3 * Δ + 1 + 2 * (C / s.U) ≤ 7 * s.U / 8 := by
    linarith [div_le_self hC.le hU2]
  have hcard : Fintype.card (Site d.toNat s.L) = torusSites d s.L := card_site _ _
  have hb := torus_bipartite d.toNat s.L s.valid.2
  have hd := torus_degLe d.toNat s.L
  obtain ⟨g, hg⟩ := exists_localGauge _ hb
  have hE : expect (hubbardOp (torusGraph d.toNat s.L) s.U) ψ =
      eHub (torusGraph d.toNat s.L) s.U (torusSites d s.L - j) :=
    hψ.2.2.trans (hubbardEnergy_eq _ _ _)
  have hup := (abs_le.mp (hdens _ _ s.U j hd hb hU1 (by rw [hcard]; exact hj))).2
  rw [hcard, ← hE] at hup
  have hs := hψ.1
  rw [← hcard] at hs
  obtain ⟨X,hX⟩ := HubLocal.exists_pull hg hd hU2 hUC (h := j) (by rw [hcard]; exact hj)
    (B := C₁ * ((torusSites d s.L : ℝ) / s.U^2 + j / s.U)) hs hψ.2.1 (by linarith)
  apply Block.transfer_pull hj (add_pos hC hC₁) hn hψ hg (X := X)
  rw [show (C + C₁) * ((torusSites d s.L : ℝ) / s.U^2 + j / s.U) =
    Rot.rotC Δ / s.U * j + Rot.rotC Δ * Fintype.card (Site d.toNat s.L) / s.U^2 +
      C₁ * ((torusSites d s.L : ℝ) / s.U^2 + j / s.U) by rw [hcard]; unfold C; ring]
  exact hX

end HubbardRegion
