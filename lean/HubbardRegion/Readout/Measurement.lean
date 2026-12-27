-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Errors

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Readout
open HubbardSurface HubbardSurface.CellMeas Mixture
variable {d : Dim} {j : ℕ} {s : Sample} {ρ : Operators d s}

variable {a A E ε : ℝ}

lemma card_sites (d : Dim) (s : Sample) (Ω : Finset (Sites d s)) :
    (Ω.card:ℝ) ≤ torusSites d s.L := by
  have he : Fintype.card (Sites d s) = torusSites d s.L := by
    unfold Sites Site torusSites
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact_mod_cast Ω.card_le_univ.trans_eq he

lemma mean_charge {n : ℕ} (w : Fin n → ℝ) (cells : Fin n → Finset (Sites d s)) :
    mean w (fun i => volumeCharge d s (cells i)) =
      exchangeDensity d.toNat * (∑ i, w i * ((cells i).card:ℝ)) / s.R d ^ d.toNat := by
  simp only [mean,volumeCharge,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The commuting exchange measurement gives a decomposition with prescribed accuracy
at any aspect ratio in a compact subinterval of the positive reals. -/
theorem measurement (d : Dim) (j : ℕ) (hj : 1 ≤ j) (ha : 0 < a) (hA : 0 < A)
    (hE : 0 ≤ E) (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ (s : Sample) (ρ : Operators d s),
      R₀ ≤ s.R d → a*s.R d ≤ s.L → (s.L:ℝ) ≤ A*s.R d →
      Projected d j s ρ → scaledState d j s ρ ≤ E → Nonempty (Result d j s ρ ε) := by
  obtain ⟨C,hc,hh⟩ := tJ_doping_lower_of_cell_meas d
  obtain ⟨t,ht,htx,htu,hte⟩ := small_parameter d j A E C ha hε
  obtain ⟨R₀,hR⟩ := choose_params d j ht hc
  refine ⟨R₀,fun s ρ hr hl hu hρ hE' => ?_⟩
  have hr' := s.R_pos d
  obtain ⟨p⟩ := hR (s.R d) s.L hr ((mul_le_mul_of_nonneg_right htu hr'.le).trans hl)
  obtain ⟨hk,n,w,σ,Ω,hw,hs,hσ,hlaw,_,hkin,_,hspill,hcharge⟩ :=
    hh s.L p.l p.q j s.U t ρ s.valid s.positive p.positive p.fit p.read hj hρ.1 ht htx
      hρ.2.1 hρ.2.2.1 hρ.2.2.2
  have hp : Weights w := ⟨hw,hs⟩
  have hb := (scaledK_le hρ).trans hE'
  have hsum := charge_error hc ht p hu (hp.mean_le fun i => card_sites d s (Ω i)) hcharge
  have hlk := leakage hc ht p hk hb hspill
  have hke := kin_error hr' hk (by positivity) p.kinetic hb hkin
  refine ⟨⟨n,w,hp,σ,fun i => ⟨hρ.1,hσ i⟩,Ω,hlaw,?_,?_⟩⟩
  · refine hlk.trans (le_trans ?_ hte)
    unfold readingError
    exact le_add_of_nonneg_left (by positivity)
  · unfold scaledK scaledState
    rw [mean_scale,mean_charge]
    change (s.R d)^2 * (∑ i, w i * stateExpect (torusKOp d s.L j) (σ i)) + _ ≤ _
    unfold readingError at hte
    unfold mean at hsum
    linarith only [hke,hsum,hte,show 0 ≤ 2*C*t*(E+j) by positivity]


lemma spill_inter (Ω D : Finset (Sites d s)) (h : ∀ x, 0 ≤ stateExpect (emptyOp x) ρ) :
    spill (d := d) (s := s) (Ω ∩ D) ρ ≤
      spill (d := d) (s := s) Ω ρ + spill (d := d) (s := s) D ρ := by
  unfold spill
  rw [show (Ω ∩ D)ᶜ = Ωᶜ ∪ Dᶜ by ext x; simp, ← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => h x)

lemma vacancy_nonneg (hρ : Projected d j s ρ) (x : Sites d s) :
    0 ≤ stateExpect (emptyOp x) ρ := by
  rw [vacancy hρ,hole_sum (d := d) (s := s)]
  exact Finset.sum_nonneg fun S _ => mul_nonneg (by split <;> norm_num) (basisProb_nonneg hρ.2.1 _)

lemma Result.mean_spill {ε : ℝ} (p : Result d j s ρ ε) (hρ : Projected d j s ρ)
    (Ω : Finset (Sites d s)) :
    mean p.p (fun i => spill (d := d) (s := s) Ω (p.state i)) = spill (d := d) (s := s) Ω ρ := by
  unfold mean spill
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => (mix_vacancy hρ p.proj p.law x).symm

lemma Result.confined {ε : ℝ} (p : Result d j s ρ ε) (hρ : Projected d j s ρ)
    {Q : Box d.toNat} (hb : InBox d s ρ Q) :
    ∃ p' : Result d j s ρ ε, ∀ i, p'.cells i ⊆ Relocate.boxImage d s Q := by
  let D := Relocate.boxImage d s Q
  have hz : spill (d := d) (s := s) D ρ = 0 :=
    Finset.sum_eq_zero fun x hx => no_vacancy hρ hb x (Finset.mem_compl.mp hx)
  refine ⟨⟨p.n,p.p,p.hp,p.state,p.proj,fun i => p.cells i ∩ D,p.law,?_,?_⟩,
    fun _ => Finset.inter_subset_right⟩
  · refine (p.hp.mono fun i => spill_inter (p.cells i) D (vacancy_nonneg (p.proj i))).trans ?_
    rw [mean_add,p.mean_spill hρ,hz,add_zero]
    exact p.omitted
  refine le_trans (add_le_add le_rfl (p.hp.mono fun i => ?_)) p.expense
  unfold volumeCharge
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left))
    (Discrete.exchange_pos d).le) (pow_nonneg (s.R_pos d).le _)

end Readout

end HubbardRegion
