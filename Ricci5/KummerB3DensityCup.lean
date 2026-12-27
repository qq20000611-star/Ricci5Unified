import Ricci5.KummerB3HodgeStar

/-! # The actual L² density preserves the fixed intersection pairing -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {F : FormSpace μ H} {L : End H}

theorem MetricPath.symmetric (p : MetricPath F) :
    ∀ᶠ t in 𝓝 0, ∀ u v, ⟪p.G t u,v⟫ = ⟪u,p.G t v⟫ := by
  filter_upwards [p.sym,p.density] with t s h
  intro u v
  rw [F.eval,F.eval]
  apply integral_congr_ae
  filter_upwards [h u,h v] with x a b
  rw [a,b,change_adjoint (s x).1]

theorem MetricPath.preserve (p : MetricPath F) (s : StarOn F L) :
    ∀ᶠ t in 𝓝 0, ∀ u v, ⟪L (p.G t u),p.G t v⟫ = ⟪L u,v⟫ := by
  filter_upwards [p.invariant,p.density] with t a d
  intro u v
  rw [s.cup,s.cup]
  apply integral_congr_ae
  filter_upwards [d u,d v,F.skew u,F.skew v] with x b c h k
  rw [b,c,a x _ _ h k]

theorem MetricPath.compatible (p : MetricPath F) (s : StarOn F L) :
    ∀ᶠ t in 𝓝 0, Density L (p.G t) := by
  filter_upwards [p.symmetric,p.preserve s] with t a r
  refine ⟨a,fun u => ?_⟩
  apply ext_inner_right ℝ
  intro v
  rw [a,r]

theorem FormSpace.exacts_closed (F : FormSpace μ H) (D : Calculus μ) :
    IsClosed (F.exacts D : Set H) :=
  Submodule.isClosed_topologicalClosure _

theorem StarOn.positive (s : StarOn F L) {u : H} {a : X → Fin 3 → ℝ}
    (e : F.val u =ᵐ[μ] fun x => rightQuaternion (a x)) : L u = u := by
  apply F.ext_ae
  filter_upwards [s u,e] with x hx h
  rw [hx,h,hodge_pos]

theorem StarOn.negative (s : StarOn F L) {u : H} {a : X → Fin 3 → ℝ}
    (e : F.val u =ᵐ[μ] fun x => quaternionMatrix (a x)) : (-L) u = u := by
  apply neg_injective
  rw [_root_.neg_apply,neg_neg,← neg_one_smul ℝ u]
  apply F.ext_ae
  filter_upwards [s u,e,F.smul (-1) u] with x hx h h'
  rw [hx,h',h,hodge_neg,neg_one_smul]

end Ricci5.Kummer.Projection.Tensor

