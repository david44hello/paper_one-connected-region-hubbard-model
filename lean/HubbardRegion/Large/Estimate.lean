-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.LocalCost
public import HubbardRegion.Large.Expectation
public import HubbardRegion.Pieces.TotalObservation

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large
open HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec5
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {W R M E ε : ℝ}

variable {Q : Box d.toNat} {σ : State Q}
open HubbardSurface.CellMeas

variable {τ γ g C δ : ℝ}

def Gap (d : Dim) (j : ℕ) (g : ℝ) :=
  ∀ (r : ℕ) (n : Fin r → ℕ), ∑ i, n i ≤ j →
    g / j * dispersed j n + cost (whole d) j ≤
      (∑ i, cost (whole d) (n i)) + (cost (whole d) 1 + g) * shortfall j n

set_option maxHeartbeats 800000 in
/-- The observable used in localization counts all other holes in the window
at a typical hole. Its success forces the cluster event on the torus. -/
theorem estimate (hj : 1 ≤ j) (hW : 0 < W) (hτ : 0 < τ) (hg : τ ≤ g)
    (hgap : Gap d j g) (hε : 0 < ε) (hc : Controls d j W τ (ε/2))
    (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ A B : ℝ, ∀ (s : Sample), A ≤ s.R d → B ≤ s.ratio d →
      ∀ ρ : Operators d s, Projected d j s ρ →
      cost (whole d) j + τ * (1 - clusterProbability d s (2*W*s.R d) ρ) ≤
        scaledState d j s ρ + 2*γ*j + τ*ε + (1 + cost (whole d) 1 + g + 2*τ)*δ := by
  obtain ⟨C,hC,hloc⟩ := Sec5Main.proposition_5_1_core d
  obtain ⟨M,hM,hm,hw⟩ := long_cut hj hW hC hδ
  obtain ⟨A,hA⟩ := all_counts hj hM hW hτ hε hc hγ hC
  refine ⟨max 1 A,4*(M+1),fun s hr hl ρ hρ => ?_⟩
  obtain ⟨hR,ha⟩ := max_le_iff.mp hr
  let R := s.R d
  let q := ⌈M*R⌉₊
  let w := ⌈R⌉₊
  let t := w + ⌈W*R⌉₊
  have hL := (le_div_iff₀ (s.R_pos d)).mp hl
  obtain ⟨hw₁,_,hqL,_,hlost,hgrad⟩ := Boxes.choose_cut hR hM hC hδ hm hL
  obtain ⟨htq,herr⟩ := hw R hR
  obtain ⟨r,m,Q,p,n,σ,hside,hp,hs,hcnt,hfit,hσ,hloss,_,henergy,hobs⟩ :=
    hloc s.L q w t j s.U s.valid s.positive hw₁ (Nat.le_add_right _ _) htq hqL hj hρ.1 ρ
      hρ.2.1 hρ.2.2.1 hρ.2.2.2
  obtain ⟨hB,hT,_⟩ := hobs W hW le_rfl
  have ho := hT (allOthers j) (continuous_test _ _ _) (test_le j)
  let T := fun a b => boxTypicalHoleAvg (Q b) R W (s.R_pos d) (n a b) (allOthers j) (σ a b)
  let B := fun a b => boxBoundaryHoleFrac (Q b) R W (n a b) (σ a b)
  let E := fun a b => localCost (d := d) s C q (Q b) (n a b) (σ a b)
  refine expected (ε := ε) (γ := γ) hj hτ (hτ.trans_le hg) hδ p
    (fun a => ∑ b with 1 ≤ n a b, (n a b:ℝ) * T a b)
    (fun a => ∑ b with 1 ≤ n a b, (n a b:ℝ) * B a b)
    (fun a => ∑ b with 1 ≤ n a b, E a b) (fun a => shortfall j (n a))
    ⟨hp,hs⟩ ?_ henergy hgrad (hloss.trans hlost)
    (hB.trans (mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg _))) (ho.trans herr)
    (window_le hj hρ hW)
  intro a
  refine Pieces.total_observation hj hτ hg hε hγ (n a) (hcnt a) (T a) (B a) (E a)
    (hgap r (n a) (hcnt a)) ?_
  intro b hb
  have hnj := (Finset.single_le_sum (f := n a) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ b)).trans (hcnt a)
  exact hA s ha (Q b) (hside b) _ hb hnj (σ a b) ⟨hfit a b,hσ a b hb⟩

end Large

end HubbardRegion
