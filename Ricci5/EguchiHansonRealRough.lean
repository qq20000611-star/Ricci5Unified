import Ricci5.EguchiHansonRealOverlap
import Ricci5.EguchiHansonRealLaplace
import Ricci5.EguchiHansonRoughZero
import Ricci5.FibreRoughWeight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2, line 567, in the coordinate conventions of the actual one-form
equation. Both charts include the exceptional curve. The only transition
hypothesis is the covector pullback law. -/
noncomputable section
open Matrix Set Filter Topology
namespace Ricci5.Kummer.EHMaximum.RealChart
open CanonicalForm CapMetric LocalMetric
local notation "D" => LocalMetric.partialDeriv
local notation "Γ" => LocalMetric.christoffel
variable {a : ℝ}

open LocalMetric.ShiftedSlice LocalMetric.ShiftedSlice.Bochner

variable {b : Bool → R → R}

theorem length_smooth (ha : 0<a) {u : R → R}
    (s : ∀ j, ContDiff ℝ 2 (fun x => u x j)) : ContDiff ℝ 2 (pair (gram a) u u) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    sq_smooth (gram_regular ha x) (fun j => (s j).contDiffAt)

theorem length_lap (ha : 0<a) {u : R → R} (s : ∀ j, ContDiff ℝ 2 (fun x => u x j))
    (e : ∀ x j, roughOne (gram a) u x j=0) (p : C2) : 0≤lap a (lengthSq a u) p := by
  unfold lengthSq
  rw [lap_equiv ha (length_smooth ha s)]
  exact subharmonic (gram_regular ha _) (fun j => (s j).contDiffAt) (e _)

theorem rough_zero_decay (ha : 0<a)
    (s : ∀ i j, ContDiff ℝ 2 (fun x => b i x j)) (o : Overlap b)
    (e : ∀ i x j, roughOne (gram a) (b i) x j=0)
    (d : ∀ ε : ℝ, 0<ε → ∃ r : ℝ, ∀ i p, r≤fibreSquare p → lengthSq a (b i) p≤ε) :
    ∀ i x, b i x=0 := by
  have z := decaying_subharmonic_zero ha
    (f:=fun i => lengthSq a (b i))
    (fun i => (length_smooth ha (s i)).comp coord.contDiff)
    (length_compatible ha o) (fun i p => sq_nonneg (gram_regular ha (coord p)) (b i))
    (fun i => length_lap ha (s i) (e i)) d
  intro i x
  apply zero_of_sq (gram_regular ha x)
  simpa only [lengthSq,ContinuousLinearEquiv.apply_symm_apply] using! z i (coord.symm x)

theorem rough_zero {ν : ℝ} (ha : 0<a) (hn : 0<ν)
    (s : ∀ i j, ContDiff ℝ 2 (fun x => b i x j)) (o : Overlap b)
    (e : ∀ i x j, roughOne (gram a) (b i) x j=0)
    (w : ∃ C r : ℝ, ∀ i p, r≤fibreSquare p →
      lengthSq a (b i) p≤C*(1+fibreSquare p)^((-ν)/2)) :
    ∀ i x, b i x=0 := by
  obtain ⟨C,r,g⟩ := w
  apply rough_zero_decay ha s o e
  intro ε hε
  obtain ⟨l,H⟩ := eventually_atTop.mp ((Rough.end_small (C:=C) hn).eventually_lt_const hε)
  refine ⟨max r l,fun i p hp => ?_⟩
  exact (g i p ((le_max_left _ _).trans hp)).trans (H _ ((le_max_right _ _).trans hp)).le

theorem length_physical (ha : 0<a) (u : R → R) (p : C2) :
    lengthSq a u p = Dilation.dualLength (gram a (coord p)) (u (coord p)) ^ 2 := by
  have z := sq_nonneg (gram_regular ha (coord p)) u
  rw [pair,contract_dot] at z
  rw [lengthSq,pair,contract_dot,Dilation.dualLength,Real.sq_sqrt z]

end Ricci5.Kummer.EHMaximum.RealChart
