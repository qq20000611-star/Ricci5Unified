import Ricci5.KummerB3Parity

/-! # Normal jets on a hyperkähler fibre and the TT variation -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric

/-- Holonomy fixes the three positive parallel complex structures.
An oriented quaternionic frame at each point identifies them with the
right quaternion matrices. -/
structure Hyper (X : Type*) where
  R : X → Curv
  flat : ∀ x, FlatRicci (R x)
  holonomy : ∀ x v i j, R x i j*rightQuaternion v = rightQuaternion v*R x i j

structure Positive [TopologicalSpace X] (G : Hyper X) (C : Calculus μ) where
  a : X → Fin 3 → ℝ
  q : X → NormalData
  value : ∀ x, (q x).val = rightQuaternion (a x)
  skew : ∀ x i j, ((q x).dd i j)ᵀ = -(q x).dd i j
  commute : ∀ x, covariant (G.R x) (q x).val (q x).dd
  harmonic : ∀ x, exteriorLap (q x).dd = 0
  smooth : C.vector (fun x => bochner (q x))
  regular : Continuous (fun x => (bochner (q x)).d.trace)
  norm_d : ScalarRate (fun x => pair (q x).val (q x).val) (fun x => (bochner (q x)).val)

/-- Closed ASD representatives and the covariant derivative of closedness. -/
structure Negative (G : Hyper X) where
  b : X → Fin 3 → ℝ
  d : X → First I
  dd : X → Curv
  negative : ∀ x i, NegativeForm (d x i)
  negative₂ : ∀ x i j, ∃ v, dd x i j = quaternionMatrix v
  cycle : ∀ x, closed (d x)
  cycle₂ : ∀ x i, closed (dd x i)
  commute : ∀ x, covariant (G.R x) (quaternionMatrix (b x)) (dd x)

namespace Positive
variable [TopologicalSpace X] {G : Hyper X} {C : Calculus μ} (u : Positive G C)

def test (v : Negative G) (x : X) : PeriodTest (G.R x) where
  a := u.a x
  b := v.b x
  D := v.d x
  F := v.dd x
  dneg := v.negative x
  ddneg := v.negative₂ x
  cl := v.cycle x
  dcl := v.cycle₂ x
  commute := G.holonomy x (u.a x)
  commutator := v.commute x

theorem lap (x) : (u.q x).operator (G.R x) = 0 := by
  have s : (u.q x).valᵀ = -(u.q x).val := by rw [u.value]; exact (positive_quaternion _).1
  exact (weitzenbock (G.flat x) (u.commute x) s (u.skew x)).symm.trans (u.harmonic x)

variable [CompactSpace X] [OpensMeasurableSpace X] [μ.IsOpenPosMeasure] [IsFiniteMeasure μ]
theorem parallel : ∀ x i, (u.q x).d i = 0 := by
  have h (x) := parallel_lap (G.flat x) (u.q x)
    (fun i j => by rw [u.value]; exact G.holonomy x _ _ _) (u.lap x)
  exact bochner_rigid h u.smooth u.regular
    (u.regular.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem constant_length [PreconnectedSpace X] (x y : X) :
    pair (rightQuaternion (u.a x)) (rightQuaternion (u.a x)) =
      pair (rightQuaternion (u.a y)) (rightQuaternion (u.a y)) := by
  rw [← u.value,← u.value]
  exact u.norm_d.constant (fun x j => by simp [bochner,u.parallel,tensorPair]) _ _

end Positive

/-- The trace and divergence vanish along the fibre. The germ below
records their differentiated covariant slots in a normal frame. -/
structure TTFlat (R : Curv) extends Deformation R where
  curve : Variation.FlatCurve data
  tf : data.val.trace = 0
  transverse : data.divergence = 0
  along : ∀ i, ∃ f : ℝ → First I,
    (∀ k l m, HasDerivAt (fun t => f t k l m) (data.dd i k l m) 0) ∧
    ∀ᶠ t in 𝓝 0, ∀ j, (∑ k, f t k k j) = 0 ∧ (f t j).trace = 0

namespace TTFlat
variable {R : Curv} (v : TTFlat R)
theorem gauge : dBianchi v.data.dd = 0 := by
  ext i j
  obtain ⟨f,h,e⟩ := v.along i
  have a := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => (h k k j).sub ((h j k k).div_const 2))
  have z := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (f₁ := fun t => ∑ k, (f t k k j - f t j k k / 2)) (by
      filter_upwards [e] with t ht
      rw [Finset.sum_sub_distrib,← Finset.sum_div,(ht j).1,
        show (∑ k, f t j k k) = 0 from (ht j).2]
      norm_num)
  exact a.unique z

theorem kernel (r : FlatRicci R) : v.data.operator R = 0 :=
  in_kernel r v.commute v.sym v.sym2 v.curve.linearized v.gauge

def act (a : Fin 3 → ℝ) : NormalData where
  val := action v.data.val (rightQuaternion a)
  d j := action (v.data.d j) (rightQuaternion a)
  dd i j := action (v.data.dd i j) (rightQuaternion a)

theorem harmonic (r : FlatRicci R) (a : Fin 3 → ℝ)
    (h : ∀ i j, R i j*rightQuaternion a = rightQuaternion a*R i j) :
    NegativeForm (v.act a).val ∧ exteriorLap (v.act a).dd = 0 :=
  harmonic_action r v.commute v.sym v.tf v.sym2 v.curve.linearized v.gauge a h

end TTFlat
end Ricci5.Kummer.Projection.Tensor
