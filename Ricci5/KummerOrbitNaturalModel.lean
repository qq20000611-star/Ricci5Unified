import Ricci5.KummerOrbitNaturalChart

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
open Metric


open Radial
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {z : U}
  {m : U → Marking} {x v w : U → C2}

open scoped Matrix.Norms.Operator

theorem two_of_pairs {F : U → Two}
    (h : ∀ v w : C2, ContDiffAt ℝ ∞ (fun t => F t ![v,w]) z) : ContDiffAt ℝ ∞ F z := by
  let L := rowA.prod rowB
  have inj : Injective L := by
    intro a b eq
    apply sub_eq_zero.mp
    exact rows_zero (by rw [map_sub,show rowA a = rowA b from congrArg Prod.fst eq,sub_self])
      (by rw [map_sub,show rowB a = rowB b from congrArg Prod.snd eq,sub_self])
  obtain ⟨J,hJ⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have sm : ContDiffAt ℝ ∞ (L ∘ F) z := by
    have row (a b : Fin 3 → Fin 4) : ContDiffAt ℝ ∞ (wedgeRow a b ∘ F) z :=
      contDiffAt_pi.mpr fun i => h (oriented (a i)) (oriented (b i))
    exact (row ![0,0,0] ![1,2,3]).prodMk (row ![2,1,1] ![3,3,2])
  have eq : J.toContinuousLinearMap ∘ (L ∘ F) = F := by
    funext t
    exact DFunLike.congr_fun hJ (F t)
  exact eq ▸ (J.toContinuousLinearMap.contDiff.contDiffAt.comp z sm :
    ContDiffAt ℝ ∞ (J.toContinuousLinearMap ∘ (L ∘ F)) z)

variable {M : U → IndependentMarking}

theorem marked_joint (hm : ∀ b, FrameSmoothAt (fun t => (M t).tip b) z)
    (hx : ContDiffAt ℝ ∞ x z) (e : ℍ) (i : ChartIndex) :
    ContDiffAt ℝ ∞ (fun t => (M t).markedTest e i (x t)) z := by
  apply two_of_pairs
  intro v w
  have eq (t : U) : (M t).markedTest e i (x t) ![v,w] =
      ((M t).tip (index i)).field e i (x t) v w :=
    bundled_apply (((M t).tip (index i)).field_exact e i (x t)) _ _
  simp_rw [eq]
  exact (hm _).chart_field hx e i v w

theorem scaled_joint (hm : ∀ b, FrameSmoothAt (fun t => (M t).tip b) z)
    (hx : ContDiffAt ℝ ∞ x z) (i : ChartIndex) (o : C2) (r t : ℝ) :
    ContDiffAt ℝ ∞ (fun y => (M y).scaledFrame i o r t (x y)) z :=
  contDiffAt_pi.mpr fun j => (liftTwo r t).contDiff.contDiffAt.comp z
    (marked_joint hm ((zoom_smooth o r t).contDiffAt.comp z hx) (component j) i)

theorem approximate_joint (hm : ∀ b, FrameSmoothAt (fun t => (M t).tip b) z)
    (hx : ContDiffAt ℝ ∞ x z) {A : U → Mat} (ha : ContDiffAt ℝ ∞ A z)
    (i : ChartIndex) (o : C2) (r t : ℝ) :
    ContDiffAt ℝ ∞ (fun y => (M y).approximateTriple (A y) i o r t (x y)) z := by
  have eq (y : U) : (M y).approximateTriple (A y) i o r t (x y) =
      matrixActionMap (A y) ((M y).scaledFrame i o r t (x y)) := by
    funext j
    rw [approximateTriple,axis,←(M y).plane_value]
    simp only [markedPlane,tripleMap,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul]
    rfl
  simp_rw [eq]
  exact (matrixActionMap.contDiff.contDiffAt.comp z ha).clm_apply (scaled_joint hm hx i o r t)


theorem frame_from_observed {R : ℝ} (hr : 0 < R)
    (h : ContDiffAt ℝ ∞ (observedFrame R ∘ M) z) (b : Tip) :
    FrameSmoothAt (fun t => (M t).tip b) z := by
  have g := contDiffAt_pi.mp h b
  refine ⟨g.fst,?_,?_⟩
  · apply (g.snd.fst.mul (contDiffAt_const (c:=R^8))).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => (div_mul_cancel₀ _ (by positivity : R^8 ≠ 0)).symm
  · apply (g.snd.snd.mul (contDiffAt_const (c:=R^2))).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => (div_mul_cancel₀ _ (by positivity : R^2 ≠ 0)).symm

def JointModel (M : Labels → IndependentMarking) (A : Labels → Mat) (u : Labels) : Prop :=
  ∀ (i : ChartIndex) (o : C2) (r t : ℝ) (x : C2),
    ContDiffAt ℝ ∞ (fun z : Labels × C2 => (M z.1).scaledFrame i o r t z.2) (u,x) ∧
    ContDiffAt ℝ ∞ (fun z : Labels × C2 => (M z.1).approximateTriple (A z.1) i o r t z.2) (u,x)

theorem joint_model {N : Labels → IndependentMarking} {A : Labels → Mat}
    {u : Labels} {R : ℝ} (hr : 0 < R) (h : ContDiffAt ℝ ∞ (observedFrame R ∘ N) u)
    (ha : ContDiffAt ℝ ∞ A u) : JointModel N A u := by
  intro i o r t y
  have hm (b : Tip) : FrameSmoothAt (fun z : Labels × C2 => (N z.1).tip b) (u,y) :=
    FrameSmoothAt.comp (m:=fun t => (N t).tip b) (y:=(u,y)) (f:=Prod.fst) (frame_from_observed hr h b) contDiffAt_fst
  exact ⟨scaled_joint (M:=N ∘ Prod.fst) hm contDiffAt_snd i o r t,
    approximate_joint (M:=N ∘ Prod.fst) hm contDiffAt_snd (ha.comp _ contDiffAt_fst) i o r t⟩

end Ricci5.Kummer.Forms.IndependentMarking
