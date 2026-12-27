import Ricci5.KummerOrbitQuatParallel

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
variable {B : C2 → ChartTriple} {p : C2}

theorem tangent_operator_reg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : C2 → C2 →L[ℝ] E} {n : WithTop ℕ∞}
    (h : ∀ v, ContDiffAt ℝ n (fun z => L z v) p) : ContDiffAt ℝ n L p := by
  let A := fun i => ContinuousLinearMap.smulRightL ℝ C2 E
    (tangentBasis.coord i).toContinuousLinearMap
  have eq : L = fun z => ∑ i, A i (L z (tangentBasis i)) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    have e := congrArg (L z) (tangentBasis.sum_repr v)
    simp only [map_sum,map_smul] at e
    rw [←e,_root_.sum_apply]
    rfl
  rw [eq]
  apply ContDiffAt.sum
  intro i _
  exact (A i).contDiff.contDiffAt.comp p (h _)

def metricFlat (B : C2 → ChartTriple) (z : C2) := (patchMetric B z).toContinuousBilinearMap

theorem QuaternionPatch.invertible (h : QuaternionPatch B p) : (metricFlat B p).IsInvertible := by
  let L := metricFlat B p
  have inj : Injective L := by
    intro v w e
    apply metric_ext (g:=patchMetric B) (p:=p) h.positive
    intro z
    exact DFunLike.congr_fun e z
  have dim : Module.finrank ℝ C2 = Module.finrank ℝ ChartDual :=
    (slotIso (B p 0) h.unit.pos.ne').finrank_eq
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=L.toLinearMap) dim).mp inj
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩

theorem QuaternionPatch.flat_regular (h : QuaternionPatch B p) :
    ContDiffAt ℝ 3 (metricFlat B) p :=
  tangent_operator_reg fun v => tangent_operator_reg fun w => h.regular v w

theorem QuaternionPatch.koszul_regular (h : QuaternionPatch B p) (x y z : C2) :
    ContDiffAt ℝ 2 (fun q => koszul (patchMetric B) q x y z) p := by
  have d (a b c : C2) : ContDiffAt ℝ 2 (fun q => rate (patchMetric B) q a b c) p :=
    ((h.regular b c).fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const
  exact (((d x y z).add (d y x z)).sub (d z x y)).div_const 2

theorem connection_regular {Γ : C2 → Connection}
    (h : ∀ᶠ z in 𝓝 p, QuaternionPatch B z ∧ LeviAt (patchMetric B) z (Γ z)) :
    ContDiffAt ℝ 2 (fun z => (Γ z).toContinuousBilinearMap) p := by
  have hp := h.self_of_nhds.1
  have inv : ContDiffAt ℝ 2 (fun z => (metricFlat B z).inverse) p :=
    hp.invertible.contDiffAt_map_inverse.comp p (hp.flat_regular.of_le (by norm_num))
  apply tangent_operator_reg
  intro x
  apply tangent_operator_reg
  intro y
  have d : ContDiffAt ℝ 2 (fun z => metricFlat B z (Γ z x y)) p := by
    apply tangent_operator_reg
    intro v
    apply (hp.koszul_regular x y v).congr_of_eventuallyEq
    exact h.mono fun q hq => hq.2.formula x y v
  apply (inv.clm_apply d).congr_of_eventuallyEq
  exact h.mono fun q hq => (hq.1.invertible.inverse_apply_self _).symm

def covariant (Γ : C2 → Connection) (Y : C2 → C2) (p x : C2) :=
  fderiv ℝ Y p x + Γ p x (Y p)

theorem covariant_quat {Γ : C2 → Connection} {Y : C2 → C2}
    (h : QuaternionPatch B p) (i : Fin 3) (par : ParallelAt (Γ p) (patchOp B i) p)
    (hy : DifferentiableAt ℝ Y p) (x : C2) :
    covariant Γ (fun z => patchOp B i z (Y z)) p x =
      patchOp B i p (covariant Γ Y p x) := by
  let L := fun z => LinearMap.toContinuousLinearMap (patchOp B i z)
  have d : DifferentiableAt ℝ L p :=
    (tangent_operator_reg (L:=L) (fun v => h.operators i v)).differentiableAt (by norm_num)
  have a := DFunLike.congr_fun (d.hasFDerivAt.clm_apply hy.hasFDerivAt).fderiv x
  have b := DFunLike.congr_fun (d.hasFDerivAt.clm_apply (hasFDerivAt_const (Y p) p)).fderiv x
  have e := par x (Y p)
  change fderiv ℝ (fun z => L z (Y p)) p x + Γ p x (L p (Y p)) = L p (Γ p x (Y p)) at e
  rw [b] at e
  change fderiv ℝ (fun z => L z (Y z)) p x + Γ p x (L p (Y p)) =
    L p (fderiv ℝ Y p x + Γ p x (Y p))
  rw [a,map_add]
  simp only [ContinuousLinearMap.comp_zero,zero_add,_root_.add_apply,
    ContinuousLinearMap.comp_apply] at e ⊢
  rw [add_assoc,e]

structure ParallelQuaternionPatch (B : C2 → ChartTriple) (Γ : C2 → Connection) (p : C2)
    : Prop extends QuaternionPatch B p where
  levi : LeviAt (patchMetric B) p (Γ p)
  regularConnection : ContDiffAt ℝ 2 (fun z => (Γ z).toContinuousBilinearMap) p
  integrability : ∀ i, nijenhuis (patchOp B i) p = 0
  parallel : ∀ i, ParallelAt (Γ p) (patchOp B i) p
  fields : ∀ i (Y : C2 → C2), DifferentiableAt ℝ Y p → ∀ x,
    covariant Γ (fun z => patchOp B i z (Y z)) p x = patchOp B i p (covariant Γ Y p x)

theorem PointwiseSolution.parallel_connection {M : IndependentMarking} {A : Mat}
    {a K q D H : ℝ} {u : ℕ → SmoothPotentialTriple} (sol : M.PointwiseSolution A a K q D H u)
    (y : Resolved) :
    ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t : ℝ) (Γ : C2 → Connection),
      i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧
      closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
      ∀ x ∈ ball (0:C2) (1/2),
        ParallelQuaternionPatch (fun z j => M.localTriple A u i o r t j z) Γ x := by
  obtain ⟨i,inst,o,r,t,Γ,e,hr,ht,dom,info⟩ := sol.parallel_patch y
  refine ⟨i,inst,o,r,t,Γ,e,hr,ht,dom,?_⟩
  intro x hx
  obtain ⟨hp,lc,par⟩ := info x hx
  exact ⟨hp,lc,connection_regular ((isOpen_ball.eventually_mem hx).mono fun z hz =>
    ⟨(info z hz).1,(info z hz).2.1⟩),fun j => (par j).1,fun j => (par j).2,
    fun j _ hy => covariant_quat hp j (par j).2 hy⟩

end Ricci5.Kummer.Forms.IndependentMarking
