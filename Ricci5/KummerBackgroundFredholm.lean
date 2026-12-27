import Ricci5.KummerCovectorPoisson
import Ricci5.KummerReadSmooth

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. Passing from the intrinsic smooth solutions to the uniform
background estimate requires the local expression of the connection
Laplacian. The remaining comparison is explicit here. -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.L2
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

/-- The remaining operator identity in all three chart types. -/
def RoughInCharts (P : BackgroundScale) : Prop :=
  ∀ u : Covector P, Equation P (readForm u) (readForm (rough P u))

theorem uniform_bijective :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : BackgroundScale, SmallScale P ε → RoughInCharts P →
      ∀ f : Covector P, ∃! u : Covector P, rough P u = f := by
  obtain ⟨ε,he,H⟩ := CutMetric.no_kernel
  refine ⟨ε,he,?_⟩
  intro P small chart f
  refine covector_solve P ?_ f
  intro w hw
  have eq := chart w
  rw [hw,read_zero] at eq
  apply read_injective
  rw [read_zero]
  exact H P small _ eq (read_smooth w)

theorem uniform_solution {ν α : ℝ} (lo : 0<ν) (hi : ν<2) (ha : 0<α) (hb : α<1) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ P : BackgroundScale, SmallScale P ε →
      RoughInCharts P → ∀ f : Covector P, ∃ u : Covector P,
        rough P u = f ∧ (∀ v : Covector P, rough P v = f → v=u) ∧
        supSize (geometry P) ν (readForm u) ≤ C * sourceSize P lo ha hb (read_smooth f) := by
  obtain ⟨a,pa,A⟩ := uniform_bijective
  obtain ⟨b,C,pb,hC,B⟩ := CutMetric.uniform_smooth lo hi ha hb
  refine ⟨min a b,C,lt_min pa pb,hC,?_⟩
  intro P small chart f
  have mono {t : ℝ} (h : min a b ≤ t) : SmallScale P t :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  obtain ⟨u,hu,uniq⟩ := A P (mono (min_le_left _ _)) chart f
  have eq := chart u
  rw [hu] at eq
  exact ⟨u,hu,uniq,B P (mono (min_le_right _ _)) eq (read_smooth u) (read_smooth f)⟩

end Ricci5.Kummer.RealGeometry
