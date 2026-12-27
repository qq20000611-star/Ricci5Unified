import Ricci5.KummerOrbitModeDivergence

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
open ContinuousAlternatingMap

def second (Γ : C2 → Connection) (L : Field) (p a b c d : C2) :=
  fderiv ℝ (fun z => nabla Γ L z b c d) p a -
  nabla Γ L p (Γ p a b) c d - nabla Γ L p b (Γ p a c) d - nabla Γ L p b c (Γ p a d)

def firstPair (Γ : C2 → Connection) (W : C2 → Two) (b : C2) : Field := fun p =>
  twoEvaluation (fderiv ℝ W p b) - (alt W p).comp (Γ p b) - (alt W p).compl₂ (Γ p b)

theorem firstPair_eval (Γ : C2 → Connection) (h : DifferentiableAt ℝ W p) (b c d : C2) :
    firstPair Γ W b p c d = nabla Γ (alt W) p b c d := by
  have e : QuatCalc.rate (alt W) p b c d = (fderiv ℝ W p b) ![c,d] :=
    fderiv_continuousAlternatingMap_apply_const_apply h _ _
  rw [nabla,e];rfl

def SecondInput (B : C2 → ChartTriple) (Γ : C2 → Connection) (W : C2 → Two) (p : C2) :=
  (∀ᶠ z in 𝓝 p, NormalField B Γ W z) ∧ ContDiffAt ℝ 2 W p

theorem firstPair_regular (h : SecondInput B Γ W p) (b : C2) :
    RegularAt (firstPair Γ W b) p := by
  intro c d
  have reg := h.1.self_of_nhds.patch.regularConnection
  have g (v) : DifferentiableAt ℝ (fun z => Γ z b v) p :=
    ((reg.clm_apply (contDiffAt_const (c:=b))).clm_apply
      (contDiffAt_const (c:=v))).differentiableAt (by norm_num)
  have a := alt_reg ((h.2.fderiv_right (m:=1) (by norm_num)).clm_apply
    (contDiffAt_const (c:=b)) |>.differentiableAt (by norm_num))
  have r := alt_reg h.1.self_of_nhds.diff
  let l := fun z => ((alt W z).flip d).toContinuousLinearMap
  let m := fun z => (alt W z c).toContinuousLinearMap
  have dl : DifferentiableAt ℝ l p := dual_reg (fun v => r v d)
  have dm : DifferentiableAt ℝ m p := dual_reg (fun v => r c v)
  exact ((a c d).sub (dl.clm_apply (g c))).sub (dm.clm_apply (g d))

theorem nabla_diff (h : SecondInput B Γ W p) (b c d : C2) :
    DifferentiableAt ℝ (fun z => nabla Γ (alt W) z b c d) p :=
  (firstPair_regular h b c d).congr_of_eventuallyEq
    (h.1.mono fun _ hz => (firstPair_eval Γ hz.diff b c d).symm)

theorem second_eval (h : SecondInput B Γ W p) (a b c d : C2) :
    second Γ (alt W) p a b c d = nabla Γ (firstPair Γ W b) p a c d -
      nabla Γ (alt W) p (Γ p a b) c d := by
  have e : (fun z => firstPair Γ W b z c d) =ᶠ[𝓝 p] fun z => nabla Γ (alt W) z b c d :=
    h.1.mono fun z hz => firstPair_eval Γ hz.diff b c d
  conv_rhs => lhs; unfold nabla QuatCalc.rate
  rw [second,e.fderiv_eq,
    firstPair_eval Γ h.1.self_of_nhds.diff,firstPair_eval Γ h.1.self_of_nhds.diff]
  ring

theorem second_tensor (h : SecondInput B Γ W p) (j : Fin 3) (a b c d : C2) :
    second Γ (tensor B W j) p a b c d = second Γ (alt W) p a b (patchOp B j p c) d := by
  let I := patchOp B j
  have hp := h.1.self_of_nhds
  have e : (fun z => nabla Γ (tensor B W j) z b c d) =ᶠ[𝓝 p]
      fun z => twist I (firstPair Γ W b) z c d :=
    h.1.mono fun z hz => (hz.deriv j b c d).trans (firstPair_eval Γ hz.diff b _ d).symm
  have he (v w) : twist I (firstPair Γ W b) p v w = nabla Γ (alt W) p b (I p v) w :=
    firstPair_eval Γ hp.diff b _ w
  have r := nabla_twist (firstPair_regular h b) (I:=I)
    (fun v => (hp.patch.operators j v).differentiableAt (by norm_num)) (hp.patch.parallel j) a c d
  conv_lhs at r => unfold nabla QuatCalc.rate
  rw [he,he] at r
  rw [second_eval h,second,e.fderiv_eq,hp.deriv,hp.deriv,hp.deriv]
  unfold I at *
  linarith only [r]

theorem second_skew (Γ : C2 → Connection) (W : C2 → Two) (p a b c d : C2) :
    second Γ (alt W) p a b c d = -second Γ (alt W) p a b d c := by
  have e : (fun z => nabla Γ (alt W) z b c d) = -(fun z => nabla Γ (alt W) z b d c) :=
    funext (fun z => nabla_skew _ _ _ _ _ _)
  rw [second,second,e,fderiv_neg,_root_.neg_apply,nabla_skew Γ W p (Γ p a b) c,
    nabla_skew Γ W p b (Γ p a c),nabla_skew Γ W p b c]
  ring

theorem second_odd (Γ : C2 → Connection) (W : C2 → Two) (p a b c d : C2) :
    second Γ (alt W) p a b (-c) d = -second Γ (alt W) p a b c d := by
  have e : (fun z => nabla Γ (alt W) z b (-c) d) = -(fun z => nabla Γ (alt W) z b c d) :=
    funext (fun z => derivative_odd _ _ _ _ _ _)
  rw [second,second,e,fderiv_neg,_root_.neg_apply,map_neg (Γ p a),
    derivative_odd,derivative_odd,derivative_odd]
  ring

theorem second_normal (h : SecondInput B Γ W p) (j : Fin 3) (a b c d : C2) :
    second Γ (alt W) p a b (patchOp B j p c) d =
    second Γ (alt W) p a b (patchOp B j p d) c := by
  have ds (v w) : nabla Γ (tensor B W j) p b v w = nabla Γ (tensor B W j) p b w v :=
    nabla_symm Γ (h.1.mono fun _ hz => hz.symm j) b v w
  have e : (fun z => nabla Γ (tensor B W j) z b c d) =ᶠ[𝓝 p]
      fun z => nabla Γ (tensor B W j) z b d c :=
    h.1.eventually_nhds.mono fun z hz => nabla_symm Γ (hz.mono fun _ ht => ht.symm j) b c d
  rw [←second_tensor h,←second_tensor h,second,second,e.fderiv_eq,
    nabla_symm Γ (L:=tensor B W j) (h.1.mono fun _ hz => hz.symm j) (Γ p a b) c d,
    ds (Γ p a c),ds c (Γ p a d)]
  ring

theorem second_cyclic (h : SecondInput B Γ W p) (a b c d : C2) :
    second Γ (alt W) p a b c d - second Γ (alt W) p a c b d +
    second Γ (alt W) p a d b c = 0 := by
  let D := fun b c d z => nabla Γ (alt W) z b c d
  have z : (fun q => D b c d q - D c b d q + D d b c q) =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
    h.1.mono fun _ hz => derivative_cyclic hz b c d
  have diff (v w u) : DifferentiableAt ℝ (D v w u) p := nabla_diff h v w u
  have e := DFunLike.congr_fun (z.fderiv_eq (𝕜:=ℝ)) a
  rw [fderiv_fun_add ((diff b c d).fun_sub (diff c b d)) (diff d b c),
    fderiv_fun_sub (diff _ _ _) (diff _ _ _),fderiv_const_apply,_root_.add_apply,
    _root_.sub_apply,_root_.zero_apply] at e
  unfold D at e
  unfold second
  have cy := derivative_cyclic h.1.self_of_nhds
  linarith only [e,cy (Γ p a b) c d,cy b (Γ p a c) d,cy b c (Γ p a d)]

def hessianMatrix (Γ : C2 → Connection) (L : Field) (p : C2) (E : Fin 4 → C2) : Curv :=
  fun i j => entries E (second Γ L p (E i) (E j))

theorem hessian_negative (h : SecondInput B Γ W p) (x : C2) (i j : Fin 4) :
    ∃ u, hessianMatrix Γ (alt W) p (axes B p x) i j = quaternionMatrix u :=
  negative_entries h.1.self_of_nhds.patch.toQuaternionPatch x _
    (second_skew Γ W p _ _) (second_odd Γ W p _ _) (fun k => second_normal h k _ _)

theorem hessian_closed (h : SecondInput B Γ W p) (E : Fin 4 → C2) (i : Fin 4) :
    closed (hessianMatrix Γ (alt W) p E i) := by
  intro j k l
  unfold hessianMatrix entries
  rw [second_skew Γ W p (E i) (E k) (E l) (E j)]
  linarith only [second_cyclic h (E i) (E j) (E l) (E k)]

theorem normal_harmonic (h : SecondInput B Γ W p) (x : C2) :
    exteriorLap (hessianMatrix Γ (alt W) p (axes B p x)) = 0 :=
  closed_harmonic (hessian_closed h _) (hessian_negative h x)

end Mode
end Ricci5.Kummer.Forms.IndependentMarking
