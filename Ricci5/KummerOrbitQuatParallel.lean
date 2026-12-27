import Ricci5.KummerOrbitQuatKoszul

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

def patchOp (B : C2 → ChartTriple) (i : Fin 3) : Operator := fun z => quatField (B z) i
def patchMetric (B : C2 → ChartTriple) : C2 → Pairing := fun z => tripleMetric (B z)

theorem QuaternionPatch.cycle (h : QuaternionPatch B p) (i : Fin 3) (v : C2) :
    patchOp B (i+1) p (patchOp B i p v) = -patchOp B (i+2) p v ∧
    patchOp B (i+2) p (patchOp B i p v) = patchOp B (i+1) p v := by
  let Q := quatField (B p)
  have a (w) : Q 0 (Q 1 w) = Q 2 w := (h.product w).1
  have b (w) : Q 1 (Q 0 w) = -Q 2 w := (h.product w).2
  have sq j w : Q j (Q j w) = -w := h.square j w
  have c : Q 2 (Q 0 v) = Q 1 v := by
    rw [←a,b,map_neg,←a,sq,neg_neg]
  have d : Q 1 (Q 2 v) = Q 0 v := by
    rw [←a,b,←a,sq,map_neg,neg_neg]
  fin_cases i
  · exact ⟨b v,c⟩
  · change Q 2 (Q 1 v) = -Q 0 v ∧ Q 0 (Q 1 v) = Q 2 v
    exact ⟨by rw [←a,sq,map_neg],a v⟩
  · change Q 0 (Q 2 v) = -Q 1 v ∧ Q 1 (Q 2 v) = Q 0 v
    exact ⟨by rw [←a,sq],d⟩

theorem QuaternionPatch.fund (h : QuaternionPatch B p) (i : Fin 3) (x y : C2) :
    patchMetric B p (patchOp B i p x) y = alt (signedForm B i) p x y := h.fundamental _ _ _

theorem QuaternionPatch.nondegenerate (h : QuaternionPatch B p) (j : Fin 3) (v : C2)
    (e : ∀ z, alt (signedForm B j) p v z = 0) : v = 0 := by
  by_contra ne
  have t := e (patchOp B j p v)
  rw [←h.fund] at t
  exact (h.positive v ne).ne' ((h.isometry j v v).symm.trans t)

theorem signedForm_diff (reg : ∀ j, ContDiffAt ℝ 3 (fun z => B z j) p)
    (h : UnitWedge (B p)) (i : Fin 3) : DifferentiableAt ℝ (signedForm B i) p := by
  apply ((reg i).differentiableAt (by simp)).const_smul (wedgeSign (B p)) |>.congr_of_eventuallyEq
  filter_upwards [sign_locally_constant reg h] with z hz
  rw [signedForm,hz];rfl

theorem patch_nijenhuis (reg : ∀ j, ContDiffAt ℝ 3 (fun z => B z j) p)
    (h : ∀ᶠ z in 𝓝 p, QuaternionPatch B z) (i : Fin 3) (x y : C2) :
    nijenhuis (patchOp B i) p x y = 0 := by
  have s := h.self_of_nhds
  have d := signedForm_diff reg s.unit
  apply s.nondegenerate (i+1)
  intro z
  refine closed_pair_nijenhuis (d (i+1)) (d (i+2)) (s.closed _) (s.closed _)
    (I:=patchOp B i) (fun v => (s.operators i v).differentiableAt (by simp)) ?_ ?_ x y z
  · filter_upwards [h] with q hq
    intro v w
    rw [←hq.fund,←hq.fund,(hq.cycle i v).1,map_neg,LinearMap.neg_apply]
  · filter_upwards [h] with q hq
    intro v w
    rw [←hq.fund,←hq.fund,(hq.cycle i v).2]

theorem patch_parallel (reg : ∀ j, ContDiffAt ℝ 3 (fun z => B z j) p)
    (h : ∀ᶠ z in 𝓝 p, QuaternionPatch B z) :
    ∃ Γ, LeviAt (patchMetric B) p Γ ∧ ∀ i, ParallelAt Γ (patchOp B i) p := by
  have s := h.self_of_nhds
  have sym : ∀ᶠ z in 𝓝 p, ∀ v w, patchMetric B z v w = patchMetric B z w v :=
    h.mono fun _ hq => hq.symmetric
  have hg : RegularAt (patchMetric B) p := fun v w =>
    (s.regular v w).differentiableAt (by simp)
  obtain ⟨Γ,lc⟩ := levi_exists hg s.positive sym
  refine ⟨Γ,lc,fun i => lc.parallel s.positive hg (signedForm_diff reg s.unit i)
    (fun v => (s.operators i v).differentiableAt (by simp)) sym
    (h.mono fun _ hq => hq.fund i) (h.mono fun _ hq => hq.square i)
    (s.isometry i) (s.closed i) (patch_nijenhuis reg h i)⟩

theorem LeviAt.unique {g : C2 → Pairing} {Γ Δ : Connection} (lc : LeviAt g p Γ)
    (ld : LeviAt g p Δ) (pos : ∀ v : C2, v ≠ 0 → 0 < g p v v) : Γ = Δ := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply metric_ext pos
  intro z
  rw [lc.formula,ld.formula]

/-- The same torsion-free metric connection preserves all three operators on the chart. -/
theorem PointwiseSolution.parallel_patch {M : IndependentMarking} {A : Mat}
    {a K q D H : ℝ} {u : ℕ → SmoothPotentialTriple} (sol : M.PointwiseSolution A a K q D H u)
    (y : Resolved) :
    ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t : ℝ) (Γ : C2 → Connection),
      i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧
      closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
      let B := fun z j => M.localTriple A u i o r t j z
      ∀ x ∈ ball (0:C2) (1/2), QuaternionPatch B x ∧ LeviAt (patchMetric B) x (Γ x) ∧
        ∀ j, nijenhuis (patchOp B j) x = 0 ∧ ParallelAt (Γ x) (patchOp B j) x := by
  obtain ⟨i,inst,o,r,t,e,hr,ht,dom,reg,eq⟩ := sol.classical y
  let B := fun z j => M.localTriple A u i o r t j z
  have c (x) (hx : x ∈ ball (0:C2) (1/2)) (j) : ContDiffAt ℝ 3 (fun z => B z j) x :=
    (reg j).contDiffAt (isOpen_ball.mem_nhds hx)
  have patch (x) (hx : x ∈ ball (0:C2) (1/2)) : QuaternionPatch B x :=
    quaternionPatch_of_closed (c x hx) (unitWedge_of_gram i (eq x hx).2) (eq x hx).1
  have around (x) (hx : x ∈ ball (0:C2) (1/2)) : ∀ᶠ z in 𝓝 x, QuaternionPatch B z :=
    (isOpen_ball.eventually_mem hx).mono patch
  choose! Γ lc par using fun x hx => patch_parallel (c x hx) (around x hx)
  refine ⟨i,inst,o,r,t,Γ,e,hr,ht,dom,?_⟩
  intro _ x hx
  exact ⟨patch x hx,lc x hx,fun j => ⟨funext fun v => funext fun w =>
    patch_nijenhuis (c x hx) (around x hx) j v w,par x hx j⟩⟩

end Ricci5.Kummer.Forms.IndependentMarking
