import Ricci5.KummerRoughCoordinates
import Ricci5.KummerRoughTrace
import Ricci5.KummerRoughSites

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2, line 567. The connection Laplacian on the real cotangent bundle
has precisely the three expressions used in the weighted blow-up proof. -/
noncomputable section
open Bundle Manifold Set Filter Topology Function Matrix
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight Concentration Concentration.Physical
open EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice

open Concentration.Physical.CutMetric

/-- A change of real coordinates in any admissible chart, including
a nonlinear parametrization of a sheet of the punctured double cover. -/
theorem RoughSite.equation {P : BackgroundScale} {g : R → Mat}
    {u : OneForm → R → R} {q : R} (s : RoughSite P g u q) (T : Covector P) :
    roughOne g (u (readForm T)) q = u (readForm (rough P T)) q := by
  obtain ⟨F,X,h⟩ := s.frames
  have a := h.self_of_nhds
  funext j
  rw [a.form,read_rough_trace P T (F q) (fun i => X i (F q)) (g q)
    a.pos (fun i k => (a.metric i k).symm)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    congrArg ((g q)⁻¹ i k * ·) (SiteFrame.second h T i k j)

/-- No smallness condition is needed for the operator identity. -/
theorem rough_in_charts (P : BackgroundScale) : RoughInCharts P := by
  intro T
  exact ⟨fun b i q => (capSite P b i q).equation T,
    fun b x hx hr => (coneSite P b x hx hr).equation T,
    fun x reg ext => (outerSite P x reg ext).equation T⟩

/-- On all sufficiently small cutoffs the intrinsic kernel is zero. -/
theorem cut_kernel :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : BackgroundScale, SmallScale P ε →
      ∀ u : Covector P, rough P u = 0 → u = 0 := by
  obtain ⟨ε,he,H⟩ := CutMetric.no_kernel
  refine ⟨ε,he,?_⟩
  intro P hp u hu
  have e := rough_in_charts P u
  rw [hu,read_zero] at e
  apply read_injective
  rw [read_zero]
  exact H P hp _ e (read_smooth u)

/-- The geometric condition appearing in the earlier Fredholm theorem
has been discharged for the concrete family. -/
theorem cut_bijective :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : BackgroundScale, SmallScale P ε →
      ∀ f : Covector P, ∃! u : Covector P, rough P u = f := by
  obtain ⟨ε,he,H⟩ := uniform_bijective
  exact ⟨ε,he,fun P hp => H P hp (rough_in_charts P)⟩

theorem cut_solution {ν α : ℝ} (lo : 0<ν) (hi : ν<2) (ha : 0<α) (hb : α<1) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ P : BackgroundScale, SmallScale P ε →
      ∀ f : Covector P, ∃ u : Covector P,
        rough P u = f ∧ (∀ v : Covector P, rough P v = f → v=u) ∧
        supSize (geometry P) ν (readForm u) ≤ C * sourceSize P lo ha hb (read_smooth f) := by
  obtain ⟨ε,C,he,hc,H⟩ := uniform_solution lo hi ha hb
  exact ⟨ε,C,he,hc,fun P hp => H P hp (rough_in_charts P)⟩

end Ricci5.Kummer.RealGeometry
