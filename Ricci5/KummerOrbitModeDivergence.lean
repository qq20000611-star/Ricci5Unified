import Ricci5.KummerOrbitModeFrame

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
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms Ricci5.LocalMetric
open Ricci5.PeriodMoments.PeriodForm

variable {B : C2 → ChartTriple} {p x : C2}
variable {Γ : C2 → Connection} {W : C2 → Two}

theorem derivative_odd (Γ : C2 → Connection) (W : C2 → Two) (p a b c : C2) :
    nabla Γ (alt W) p a (-b) c = -nabla Γ (alt W) p a b c := by
  have e : (fun q => alt W q (-b) c) = -(fun q => alt W q b c) := by
    funext q;rw [map_neg,LinearMap.neg_apply];rfl
  unfold nabla QuatCalc.rate
  rw [e,fderiv_neg,_root_.neg_apply,map_neg (Γ p a),map_neg,LinearMap.neg_apply,
    map_neg,LinearMap.neg_apply]
  ring

def derivativeMatrix (Γ : C2 → Connection) (W : C2 → Two) (p : C2) (E : Fin 4 → C2)
    (i : Fin 4) := entries E (nabla Γ (alt W) p (E i))

theorem derivative_matrix_negative (h : ∀ᶠ z in 𝓝 p, NormalField B Γ W z) (x a : C2) :
    ∃ u, entries (axes B p x) (nabla Γ (alt W) p a) = quaternionMatrix u :=
  negative_entries h.self_of_nhds.patch.toQuaternionPatch x _
    (nabla_skew Γ W p a) (derivative_odd Γ W p a) (fun j => derivative_normal h j a)

theorem derivative_matrix_closed (h : NormalField B Γ W p) (E : Fin 4 → C2) :
    closed (derivativeMatrix Γ W p E) := by
  intro i j k
  unfold derivativeMatrix entries
  rw [nabla_skew Γ W p (E j) (E k) (E i)]
  linarith only [derivative_cyclic h (E i) (E k) (E j)]

def divergence (Γ : C2 → Connection) (L : Field) (p : C2) (E : Fin 4 → C2) (v : C2) :=
  ∑ k, nabla Γ L p (E k) (E k) v

def divergenceMap (Γ : C2 → Connection) (W : C2 → Two) {p : C2}
    (d : DifferentiableAt ℝ W p) (E : Fin 4 → C2) : C2 →ₗ[ℝ] ℝ where
  toFun := divergence Γ (alt W) p E
  map_add' := by
    intro v w
    simp only [divergence,nabla,rate_add_right (alt_reg d),map_add,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro k _;ring
  map_smul' := by
    intro t v
    simp only [divergence,nabla,rate_smul_right (alt_reg d),map_smul,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _;ring

theorem normal_coclosed (h : ∀ᶠ z in 𝓝 p, NormalField B Γ W z)
    (hx : patchMetric B p x x = 1) (v : C2) :
    divergence Γ (alt W) p (axes B p x) v = 0 := by
  let E := axes B p x
  let L := divergenceMap Γ W h.self_of_nhds.diff E
  have e (j) : L (E j) = 0 :=
    closed_coclosed (derivative_matrix_closed h.self_of_nhds E)
      (fun i => derivative_matrix_negative h x (E i)) j
  have sub : Submodule.span ℝ (Set.range E) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact e j
  rw [show Submodule.span ℝ (Set.range E) = ⊤ from
    axes_span h.self_of_nhds.patch.toQuaternionPatch hx] at sub
  exact LinearMap.mem_ker.mp (sub (Submodule.mem_top : v ∈ (⊤ : Submodule ℝ C2)))

theorem mode_divergence (h : ∀ᶠ z in 𝓝 p, NormalField B Γ W z)
    (hx : patchMetric B p x x = 1) (j : Fin 3) (v : C2) :
    divergence Γ (tensor B W j) p (axes B p x) v = 0 := by
  have e (a) : nabla Γ (tensor B W j) p a a v =
      -nabla Γ (alt W) p a a (patchOp B j p v) := by
    rw [nabla_symm Γ (L:=tensor B W j) (h.mono fun z hz => hz.symm j) a a v,
      h.self_of_nhds.deriv,nabla_skew]
  simp only [divergence,e,Finset.sum_neg_distrib]
  exact neg_eq_zero.mpr (normal_coclosed h hx _)

end Mode
end Ricci5.Kummer.Forms.IndependentMarking
