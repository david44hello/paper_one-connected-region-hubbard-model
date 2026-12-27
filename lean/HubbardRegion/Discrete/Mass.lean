-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Integral
public import HubbardRegion.Discrete.Steps

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
variable {d : Dim} {j : ℕ} {V X : Type} [AddCommGroup V] [AddCommGroup X]
  [MeasurableSpace X] {D : Geometry d X} {R : ℝ} {loc : X → V}
  {e : Fin d.toNat → V} {K : Kernel V}

def dens (d : Dim) (K : Kernel V) (R : ℝ) (loc : X → V) (x : X) :=
  R^d.toNat * (K.Γ (loc x) (loc x)).trace.re

omit [AddCommGroup V] in
lemma diag_off (hk : AdmissibleKernel K) :
    Off K.sites (fun z => (K.Γ z z).trace.re) := by
  intro z hz
  simp [(hk.2.1 z hz).2 z |>.1]

lemma Mesh.mass (h : Mesh D R loc e) (hk : AdmissibleKernel K) :
    (∫ x, dens d K R loc x ∂D.vol) = particleCount K :=
  h.scaled_integral (diag_off hk)

def charge (D : Geometry d X) (R : ℝ) (loc : X → V) (B : Set X) (t : ℝ) (z : V) :=
  t * (R^d.toNat * (D.vol.restrict B).real {x | loc x = z})

lemma Mesh.charge_integral (h : Mesh D R loc e) {g : V → ℝ} (hg : Off K.sites g)
    (B : Set X) (t : ℝ) :
    (∑ z ∈ K.sites, charge D R loc B t z * g z) =
      t * ∫ x in B, R^d.toNat * g (loc x) ∂D.vol := by
  rw [integral_const_mul,h.integral_le hg Measure.restrict_le_self,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [charge,smul_eq_mul]
  ring

lemma Mesh.total_charge (h : Mesh D R loc e) (hk : AdmissibleKernel K)
    (B : Set X) (t : ℝ) :
    totalPenalty K (charge D R loc B t) = t * ∫ x in B, dens d K R loc x ∂D.vol :=
  h.charge_integral (diag_off hk) B t

def outside (D : Geometry d X) (B : Set X) (f : Fin j → X → Spinor) :=
  ∑ i, ∫ x in B, ‖f i x‖^2 ∂D.vol

lemma Mesh.family_charge (h : Mesh D R loc e) {f : Fin j → V → Spinor} (hf : Family K f)
    (B : Set X) (t : ℝ) :
    penaltySum K (charge D R loc B t) f = t * outside D B (fun i => scaled d R loc (f i)) := by
  simp only [penaltySum,penalty,outside,Finset.mul_sum,scaled_norm h]
  refine Finset.sum_congr rfl fun i _ => h.charge_integral (g := fun z => ‖f i z‖^2) ?_ B t
  intro z hz
  simp [hf.off i z hz]

theorem Mesh.select (h : Mesh D R loc e) (hk : AdmissibleKernel K)
    {a t δ : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t)
    (hδ : δ ∈ Set.Ico (0:ℝ) 1) (hj : (j:ℝ) - δ ≤ particleCount K)
    (B : Set X) (N S : ℕ) :
    ∃ f : Fin j → V → Spinor, Family K f ∧
      (1-δ) * (orbitSum (d := d) K a f R N S e + t * outside D B (fun i => scaled d R loc (f i))) ≤
        R^2 * differenceForm d K a N S e + t * ∫ x in B, dens d K R loc x ∂D.vol := by
  obtain ⟨_,_,_,hr⟩ := resolve hk
  have hn (z : V) : 0 ≤ charge D R loc B t z := by
    have hh := h.pos
    unfold charge
    positivity
  obtain ⟨f,hf,hb⟩ := hr.choose_family (d := d) (R := R) (e := e) (N := N) (S := S)
    hk ha hn hδ hj
  rw [h.total_charge hk,h.family_charge hf] at hb
  exact ⟨f,hf,hb⟩

end Discrete

end HubbardRegion
