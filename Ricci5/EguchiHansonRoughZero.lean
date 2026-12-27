import Ricci5.EguchiHansonRoughAffine
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2, line 567. An orthonormal frame can change from one affine chart
to the other. Only the squared norm needs to agree in the overlap. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum.Rough
open CanonicalForm CapMetric

theorem energy_nonneg (u : Field) (p : C2) : 0≤energy u p :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem zero_of_energy {u : Field} {p : C2} (e : energy u p=0) (j : Fin 4) :
    u j p=0 := by
  have h : u j p*u j p≤energy u p := Finset.single_le_sum
    (f:=fun i => u i p*u i p) (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  nlinarith

theorem end_small {ν C : ℝ} (hn : 0<ν) :
    Tendsto (fun s : ℝ => C*(1+s)^((-ν)/2)) atTop (𝓝 0) := by
  have t : Tendsto (fun s : ℝ => 1+s) atTop atTop := tendsto_atTop_mono
    (fun s : ℝ => show s≤1+s by linarith) tendsto_id
  have h := tendsto_rpow_neg_atTop (show 0<ν/2 by linarith)
  simpa only [neg_div,mul_zero,Function.comp_def] using!
    (tendsto_const_nhds (x:=C) (f:=atTop)).mul (h.comp t)

theorem affine_rough_zero {a ν : ℝ} (ha : 0<a) (hn : 0<ν)
    {A : Bool → Potential} {u : Bool → Field}
    (reg : ∀ i, Regular (A i) (u i))
    (glue : Compatible (fun i => energy (u i)))
    (eqn : ∀ i p j, affineLap a (A i) (u i) p j=0)
    (growth : ∃ C R : ℝ, ∀ i p, R≤fibreSquare p →
      energy (u i) p≤C*(1+fibreSquare p)^((-ν)/2)) :
    ∀ i j p, u i j p=0 := by
  obtain ⟨C,R,w⟩ := growth
  have d (i p) : 0≤lap a (energy (u i)) p := by
    simpa only [eqn,zero_mul,Finset.sum_const_zero,mul_zero] using! (reg i).bochner ha p
  have e : ∀ i p, energy (u i) p=0 := by
    refine decaying_subharmonic_zero ha (fun i => (reg i).energy_smooth)
      glue (fun i => energy_nonneg (u i)) d ?_
    intro ε hε
    obtain ⟨r,h⟩ := eventually_atTop.mp ((end_small (C:=C) hn).eventually_lt_const hε)
    refine ⟨max R r,fun i p hp => ?_⟩
    exact (w i p ((le_max_left _ _).trans hp)).trans (h _ ((le_max_right _ _).trans hp)).le
  exact fun i j p => zero_of_energy (e i p) j

end Ricci5.Kummer.EHMaximum.Rough
