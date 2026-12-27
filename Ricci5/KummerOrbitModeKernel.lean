import Ricci5.KummerOrbitModeCurvature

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
variable {L : Field}

theorem axes_expand (h : QuaternionPatch B p) (hx : patchMetric B p x x = 1) (v : C2) :
    ∑ i, patchMetric B p v (axes B p x i) • axes B p x i = v := by
  have hv : v ∈ Submodule.span ℝ (Set.range (axes B p x)) := by rw [axes_span h hx]; trivial
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    simp [axes_gram h hx,Matrix.one_apply,ite_smul]
  | zero => simp
  | add y z _ _ hy hz =>
    simp only [map_add,LinearMap.add_apply,add_smul,Finset.sum_add_distrib,hy,hz]
  | smul t y _ hy =>
    simp only [map_smul,LinearMap.smul_apply,smul_assoc,←Finset.smul_sum,hy]

theorem covariant_matrix (h : ParallelQuaternionPatch B Γ p) (hx : patchMetric B p x x = 1)
    (r : Twice L p) :
    let E := axes B p x
    Ricci5.PeriodMoments.PeriodForm.covariant (curvatureMatrix B Γ p E) (entries E (fun v w => L p v w))
      (hessianMatrix Γ L p E) := by
  intro E i j k l
  have e (m) : ∑ n, curvatureMatrix B Γ p E n m i j • E n =
      riemann Γ p (E i) (E j) (E m) := axes_expand h.toQuaternionPatch hx _
  change second Γ L p (E i) (E j) (E k) (E l) - second Γ L p (E j) (E i) (E k) (E l) = _
  rw [second_commutator h r,←e k,←e l]
  simp only [entries,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib]

theorem alt_twice (r : ContDiffAt ℝ 2 W p) : Twice (alt W) p := by
  intro v w
  have d := ((insertDir v).contDiff.contDiffAt.comp p r).clm_apply (contDiffAt_const (c:=w))
  simpa only [Function.comp_def,insertDir_apply] using! d

theorem twisted_entries (h : QuaternionPatch B p) (x : C2) (j : Fin 3) (f : C2 → C2 → ℝ)
    (sk : ∀ v w, f v w = -f w v) (odd : ∀ v w, f (-v) w = -f v w) :
    let E := axes B p x
    entries E (fun v w => f (patchOp B j p v) w) = J (-generator j) (entries E f) := by
  intro E
  funext i k
  change f (patchOp B j p (axes B p x i)) (E k) = _
  have eq := axes_action h x j i (fun v => f v (E k)) (fun v => odd v _)
  rw [eq,Ricci5.PeriodMoments.PeriodForm.J,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  change generator j i l * f (E l) (E k) = -generator j i l * f (E k) (E l)
  rw [sk (E l),mul_neg,neg_mul]

theorem tensor_entries (h : QuaternionPatch B p) (x : C2) (W : C2 → Two) (j : Fin 3) :
    let E := axes B p x
    entries E (fun v w => tensor B W j p v w) =
      J (-generator j) (entries E (fun v w => alt W p v w)) :=
  twisted_entries h x j (fun v w => alt W p v w) (fun v w => twoEvaluation_skew _ _ _)
    (fun v w => by rw [map_neg,LinearMap.neg_apply])

theorem tensor_hessian (h : SecondInput B Γ W p) (x : C2) (j : Fin 3) (i k : Fin 4) :
    let E := axes B p x
    hessianMatrix Γ (tensor B W j) p E i k =
      J (-generator j) (hessianMatrix Γ (alt W) p E i k) := by
  intro E
  unfold hessianMatrix
  have e : second Γ (tensor B W j) p (E i) (E k) =
      fun v w => second Γ (alt W) p (E i) (E k) (patchOp B j p v) w :=
    funext fun v => funext fun w => second_tensor h j _ _ v w
  rw [e]
  exact twisted_entries h.1.self_of_nhds.patch.toQuaternionPatch x j _
    (second_skew Γ W p _ _) (second_odd Γ W p _ _)

def lichnerowicz (B : C2 → ChartTriple) (Γ : C2 → Connection) (L : Field)
    (p : C2) (E : Fin 4 → C2) :=
  lap (curvatureMatrix B Γ p E) (entries E (fun v w => L p v w))
    (fun i => hessianMatrix Γ L p E i i)

theorem tensor_kernel (h : SecondInput B Γ W p) (hx : patchMetric B p x x = 1) (j : Fin 3) :
    lichnerowicz B Γ (tensor B W j) p (axes B p x) = 0 := by
  have reg := h.1.mono fun _ hz => hz.patch
  have hp := h.1.self_of_nhds.patch
  let E := axes B p x
  have neg (i k) : (hessianMatrix Γ (alt W) p E i k)ᵀ =
      -hessianMatrix Γ (alt W) p E i k := by
    obtain ⟨v,e⟩ := hessian_negative h x i k
    unfold E;rw [e];exact (negative_quaternion v).1
  have sk : (entries E (fun v w => alt W p v w))ᵀ = -entries E (fun v w => alt W p v w) := by
    funext i k;exact twoEvaluation_skew _ _ _
  unfold lichnerowicz
  simp only [tensor_entries hp.toQuaternionPatch,tensor_hessian h]
  apply harmonic_test_kernel (curvature_ricci_flat reg x) (covariant_matrix hp hx (alt_twice h.2))
    sk neg _ (normal_harmonic h x)
  intro i k
  rw [Matrix.mul_neg,Matrix.neg_mul,curvature_commutes reg x j i k]

end Mode
end Ricci5.Kummer.Forms.IndependentMarking
