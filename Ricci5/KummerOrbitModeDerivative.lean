import Ricci5.KummerOrbitModeProjection

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
open QuatCalc
namespace Mode
abbrev Field := C2 → Pairing

def nabla (Γ : C2 → Connection) (L : Field) (p a b c : C2) :=
  rate L p a b c - L p (Γ p a b) c - L p b (Γ p a c)

def twist (I : Operator) (L : Field) : Field := fun p => (L p).comp (I p)

variable {Γ : C2 → Connection} {L : Field} {I : Operator} {p : C2} {W : C2 → Two}
  {B : C2 → ChartTriple}

theorem nabla_twist (d : RegularAt L p) (di : ∀ v, DifferentiableAt ℝ (fun z => I z v) p)
    (par : ParallelAt (Γ p) I p) (x y z : C2) :
    nabla Γ (twist I L) p x y z = nabla Γ L p x (I p y) z := by
  change fderiv ℝ (fun q => L q (I q y) z) p x - L p (I p (Γ p x y)) z -
    L p (I p y) (Γ p x z) = _
  rw [moving_rate d (di y),←par,opRate,map_add,LinearMap.add_apply,nabla]
  ring

theorem nabla_symm (Γ : C2 → Connection)
    (h : ∀ᶠ q in 𝓝 p, ∀ x y, L q x y = L q y x) (a b c : C2) :
    nabla Γ L p a b c = nabla Γ L p a c b := by
  rw [nabla,nabla,rate_symm h a b c,h.self_of_nhds (Γ p a b),h.self_of_nhds b]
  ring

theorem nabla_skew (Γ : C2 → Connection) (W : C2 → Two) (p a b c : C2) :
    nabla Γ (alt W) p a b c = -nabla Γ (alt W) p a c b := by
  have sk (x y) : alt W p x y = -alt W p y x := twoEvaluation_skew _ _ _
  rw [nabla,nabla,rate_skew,sk (Γ p a b),sk b]
  ring

theorem nabla_cyclic (t : ∀ a b, Γ p a b = Γ p b a)
    (d : DifferentiableAt ℝ W p) (cl : extDeriv W p = 0) (a b c : C2) :
    nabla Γ (alt W) p a b c - nabla Γ (alt W) p b a c + nabla Γ (alt W) p c a b = 0 := by
  have sk (x y) : alt W p x y = -alt W p y x := twoEvaluation_skew _ _ _
  unfold nabla
  rw [t b a,t c a,t c b,sk (Γ p a c)]
  linarith only [cyclic d cl a b c]

def tensor (B : C2 → ChartTriple) (W : C2 → Two) (j : Fin 3) := twist (patchOp B j) (alt W)

theorem tensor_eq (h : UnitWedge (B p)) (s : wedgeSign (B p) = 1)
    (W : C2 → Two) (j : Fin 3) (x y : C2) :
    tensor B W j p x y = modePair (B p) (W p) j x y := (modePair_eval h s _ j x y).symm

structure NormalField (B : C2 → ChartTriple) (Γ : C2 → Connection) (W : C2 → Two)
    (p : C2) : Prop where
  patch : ParallelQuaternionPatch B Γ p
  sign : wedgeSign (B p) = 1
  normal : WedgeNormal (B p) (W p)
  diff : DifferentiableAt ℝ W p
  closed : extDeriv W p = 0

theorem NormalField.symm (h : NormalField B Γ W p) (j : Fin 3) (v w : C2) :
    tensor B W j p v w = tensor B W j p w v := by
  rw [tensor_eq h.patch.unit h.sign,tensor_eq h.patch.unit h.sign]
  exact modePair_symmetric h.patch.unit h.sign h.normal j v w

theorem NormalField.deriv (h : NormalField B Γ W p) (j : Fin 3) (a b c : C2) :
    nabla Γ (tensor B W j) p a b c = nabla Γ (alt W) p a (patchOp B j p b) c :=
  nabla_twist (alt_reg h.diff) (fun v => (h.patch.operators j v).differentiableAt (by simp))
    (h.patch.parallel j) a b c

theorem derivative_normal (h : ∀ᶠ z in 𝓝 p, NormalField B Γ W z) (j : Fin 3) (a b c : C2) :
    nabla Γ (alt W) p a (patchOp B j p b) c = nabla Γ (alt W) p a (patchOp B j p c) b := by
  rw [←h.self_of_nhds.deriv,←h.self_of_nhds.deriv]
  exact nabla_symm Γ (h.mono fun z hz => hz.symm j) a b c

theorem derivative_cyclic (h : NormalField B Γ W p) (a b c : C2) :
    nabla Γ (alt W) p a b c - nabla Γ (alt W) p b a c + nabla Γ (alt W) p c a b = 0 :=
  nabla_cyclic h.patch.levi.torsion h.diff h.closed a b c

end Mode
end Ricci5.Kummer.Forms.IndependentMarking
