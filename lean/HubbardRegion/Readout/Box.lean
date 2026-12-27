-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Budget

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Readout
open HubbardSurface HubbardSurface.CellMeas Mixture Orbital Discrete
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {ε : ℝ}


lemma weaken {M : ℝ} (b : BoxSlice d j M s ρ (k+1)) :
    Nonempty (BoxSlice d j M s ρ k) := by
  let A := b.data
  have ht : tol (k+1) ≤ tol k :=
    one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  let c : Cut d (s.R d) k :=
    ⟨A.cut.coeff,A.cut.blocks,A.cut.step,A.cut.valid,A.cut.close.trans ht,
      (Nat.le_succ k).trans A.cut.least,A.cut.diameter.trans ht⟩
  exact ⟨⟨⟨c,A.count,A.mass,A.weights,A.kernel,A.admissible,A.loss,A.nonneg,A.trace,
    A.short.trans ht,A.expense.trans (add_le_add le_rfl ht)⟩,b.confine⟩⟩

theorem box_of_one_body (hj : 1 ≤ j) (h : OneBody d j) : BoxReduction d j := by
  intro M E hM hE k
  have ha : 0 < 4*M := by linarith
  have hA : 0 < 4*M+1 := by linarith
  obtain ⟨ε,he,hb⟩ := choose_budget d (k+1) E
  obtain ⟨C,R₁,hc,ho⟩ := h (k+1) _ ε ha he
  obtain ⟨r,hr,hr',hcst⟩ := hb C
  obtain ⟨R₂,hm⟩ := measurement d j hj ha hA (by linarith : 0 ≤ E) hr
  refine ⟨max 2 (max R₁ R₂),fun s ρ hs hL hQ hρ he' => ?_⟩
  obtain ⟨h2,h1,h0⟩ := (max_le_iff.trans (and_congr_right fun _ => max_le_iff)).mp hs
  obtain ⟨Q,hq,hbox⟩ := hQ
  obtain ⟨p⟩ := hm s ρ h0 hL.1 (by linarith [hL.2]) hρ he'
  obtain ⟨p',hp'⟩ := p.confined hρ hbox
  obtain ⟨c,hs',href⟩ := ho s h1 hL.1
  let q := fun i => Classical.choice (href _ (p'.proj i))
  let u := samples p' q he hc hs' he' hr' hcst
  have hu (i) : (u.kernel i).sites ⊆ Relocate.boxImage d s Q :=
    hp' ((Fintype.equivFin (Index p' q)).symm i).1
  obtain ⟨b⟩ := Relocate.on_lattice (σ := ρ) u (Nat.succ_pos _) hM h2 hq hL.1 hu
  exact weaken b

theorem box_states_of_one_body (hj : 1 ≤ j) (h : OneBody d j) : BoxStates d j :=
  box_states (box_of_one_body hj h)

end Readout

end HubbardRegion
