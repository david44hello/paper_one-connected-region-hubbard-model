-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Label

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Readout
open HubbardSurface HubbardSurface.CellMeas Mixture Orbital Discrete
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {ε : ℝ}


variable {c : Cut d (s.R d) k} {r : ℝ} (p : Result d j s ρ r)
  (q : ∀ i, Refine d j s (p.state i) c ε)

abbrev Index := Σ i, Fin (q i).m

def combine (f : ∀ i, Fin (q i).m → ℝ) : Fin (Fintype.card (Index p q)) → ℝ :=
  (fun a : Index p q => f a.1 a.2) ∘ (Fintype.equivFin _).symm

def prob := combine p q (fun i y => p.p i * (q i).w y)

lemma total (f : ∀ i, Fin (q i).m → ℝ) :
    mean (prob p q) (combine p q f) = mean p.p (fun i => mean (q i).w (f i)) := by
  let u := fun a : Index p q => p.p a.1 * (q a.1).w a.2 * f a.1 a.2
  refine (Equiv.sum_comp (Fintype.equivFin _).symm u).trans ?_
  rw [Fintype.sum_sigma]
  simp only [mean,u,Finset.mul_sum,mul_assoc]

lemma prob_weights : Weights (prob p q) := by
  refine ⟨fun x => mul_nonneg (p.hp.pos _) ((q _).hw.pos _),?_⟩
  have hh := total p q (fun _ _ => 1)
  have he (i) := (q i).hw.const 1
  simp only [he,p.hp.const] at hh
  simpa only [mean,combine,Function.comp_apply,mul_one] using hh

def selected (i : Fin (Fintype.card (Index p q))) : Label d j s :=
  let a := (Fintype.equivFin (Index p q)).symm i
  (q a.1).data a.2

def domain (i : Fin (Fintype.card (Index p q))) : Finset (Sites d s) :=
  p.cells ((Fintype.equivFin (Index p q)).symm i).1

def sampleKernel (i : Fin (Fintype.card (Index p q))) : Kernel (Sites d s) :=
  (selected p q i).kernel (domain p q i)

lemma sample_loss :
    mean (prob p q) (fun i => j - particleCount (sampleKernel p q i)) ≤ r := by
  refine (total p q (fun i y => ((q i).data y).lost (p.cells i))).trans_le ?_
  simp only [fun i => (q i).spill (p.proj i)]
  exact p.omitted

lemma sample_charge :
    mean (prob p q) (fun i => volumeCharge d s (domain p q i)) =
      mean p.p (fun i => volumeCharge d s (p.cells i)) := by
  refine (total p q (fun i _ => volumeCharge d s (p.cells i))).trans ?_
  simp only [fun i => (q i).hw.const]

lemma sample_cost :
    mean (prob p q) (fun i => (selected p q i).cost c) ≤
      (1+ε) * mean p.p (fun i => scaledK d j s (p.state i)) + ε := by
  refine (total p q (fun i y => ((q i).data y).cost c)).trans_le ?_
  refine (p.hp.mono fun i => (q i).cost).trans_eq ?_
  rw [mean_add,mean_scale,p.hp.const]

end Readout

end HubbardRegion
