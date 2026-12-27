import Ricci5.KummerOrbitTangentClosed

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


variable {s t : ModeSite} {x : C2}

def ModeSite.factor (s t : ModeSite) := Real.sqrt (t.r*t.t) * (Real.sqrt (s.r*s.t))⁻¹

theorem ModeSite.matrix_derivative (hx : x ∈ modeBall) (ht : s.point x ∈ t.region) :
    s.matrix t (s.point x) = s.factor t • fderiv ℝ (t.coord ∘ s.point) x := by
  have h := (chart_change_hol (s.frame (s.mem_region hx)) (t.frame ht)).restrict_scalars ℝ
  change ContDiffAt ℝ _ (t.i.chart ∘ s.i.chart.symm) (s.i.chart (s.point x)) at h
  have e := s.i.chart.right_inv (s.target hx)
  change s.i.chart (s.point x) = zoom s.o s.r s.t x at e
  rw [e] at h
  have b (z : C2) : HasFDerivAt t.back (stretchMap t.r⁻¹ t.t⁻¹) z := by
    simpa only [ContinuousLinearMap.comp_id] using!
      ((stretchMap t.r⁻¹ t.t⁻¹).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜:=ℝ) z).sub_const t.o))
  have a := (b _).comp x (((h.differentiableAt (by simp)).hasFDerivAt).comp x
    ((zoom_smooth s.o s.r s.t).differentiable (by simp) x).hasFDerivAt)
  rw [show fderiv ℝ (t.coord ∘ s.point) x = _ from a.fderiv,zoom_deriv,matrix,e]
  apply ContinuousLinearMap.ext; intro v
  change (Real.sqrt (t.r*t.t)) • stretchMap t.r⁻¹ t.t⁻¹
    (fderiv ℝ (t.i.chart ∘ s.i.chart.symm) (zoom s.o s.r s.t x)
      ((Real.sqrt (s.r*s.t))⁻¹ • stretchMap s.r s.t v)) = _
  rw [map_smul,map_smul,smul_smul]
  rfl

theorem ModeSite.transport_closed (M : IndependentMarking) {a : OrbitSeq} (cv : AllFrames a)
    (hx : x ∈ modeBall) (ht : s.point x ∈ t.region) (j : Fin 3)
    (cl : Mode.ClosedTwoAt (fun z => t.correction a z j) (t.coord (s.point x))) :
    extDeriv (fun z => s.correction a z j) x = 0 := by
  let f := t.coord ∘ s.point
  let W := fun z => t.correction a z j
  have eq : (fun z => s.correction a z j) =ᶠ[𝓝 x] (s.factor t)^2 •
      (fun z => (W (f z)).compContinuousLinearMap (fderiv ℝ f z)) := by
    filter_upwards [isOpen_ball.mem_nhds hx,(s.point_continuous.continuousAt
      (isOpen_ball.mem_nhds hx)).eventually (t.open_region.mem_nhds ht)] with y hy ty
    have g := correction_change M cv (s.mem_region hy) ty j
    rw [s.coord_point hy,matrix_derivative hy ty] at g
    rw [g]
    ext w
    have hw : w = ![w 0,w 1] := by funext i;fin_cases i <;> rfl
    rw [hw]
    change W (f y) ((s.factor t • fderiv ℝ f y) ∘ ![w 0,w 1]) =
      (s.factor t)^2 • W (f y) (fderiv ℝ f y ∘ ![w 0,w 1])
    rw [show (s.factor t • fderiv ℝ f y) ∘ ![w 0,w 1] =
        fun i => s.factor t • (fderiv ℝ f y ∘ ![w 0,w 1]) i by rfl,
      ContinuousAlternatingMap.map_smul_univ]
    simp
  have de := extDeriv_pullback (f:=f) (cl.1.differentiableAt (by simp))
    (change_smooth hx ht).1 (by simp)
  have closed : extDeriv (fun z => t.correction a z j) (f x) = 0 := cl.2
  rw [eq.extDeriv_eq,extDeriv_smul,de,closed]
  simp;right;ext z;rfl


theorem PointwiseSolution.site_closed {M : IndependentMarking} {A : Mat} {a K q D H : ℝ}
    {u : OrbitSeq} (sol : M.PointwiseSolution A a K q D H u)
    (s : ModeSite) (hx : x ∈ modeBall) (j : Fin 3) :
    Mode.ClosedTwoAt (fun z => s.correction u z j) x ∧
    Mode.ClosedTwoAt (fun z => s.triple M A u z j) x := by
  obtain ⟨i,inst,o,r,t,E,eq,hr,ht,dom,reg⟩ := sol.regular (s.point x)
  have sub : modeBall ⊆ M.zoomDomain i o r t :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2)).trans dom)
  let b : ModeSite := ⟨i,inst,o,r,t,hr,ht,fun z hz => i.chart_target ▸ (sub hz).1⟩
  have mem : s.point x ∈ b.region := by
    have e : b.point 0 = s.point x := by change i.chart.symm (zoom o r t 0) = _;simp [zoom,eq]
    exact e ▸ b.mem_region (x:=0) (mem_ball_self (by norm_num))
  have ct : ContDiffAt ℝ (↑(3:ℕ)) (b.correction u) (b.coord (s.point x)) :=
    reg.1.contDiffAt (isOpen_ball.mem_nhds mem.2)
  have sm := (ModeSite.jet_transport (s:=s) (t:=b) (w:=fun _ => u) (z:=fun _ => x) M sol.convergence
    (fun _ => sol.convergence) hx mem tendsto_const_nhds (JetAlong.fixed ct tendsto_const_nhds)).target
  have cl : Mode.ClosedTwoAt (fun z => s.correction u z j) x :=
    ⟨(contDiffAt_pi.mp sm j).of_le (by norm_num),ModeSite.transport_closed M sol.convergence hx mem j
      ⟨(contDiffAt_pi.mp ct j).of_le (by norm_num),reg.2.1 _ mem.2 j⟩⟩
  refine ⟨cl,Mode.ClosedTwoAt.add (W:=fun z => M.approximateTriple A s.i s.o s.r s.t z j) ?_ cl⟩
  let B := M.markedTest (axis (A j)) s.i
  have hs : ContDiff ℝ ∞ B := (M.smooth_closed _ _).1
  have hc : extDeriv B = 0 := (M.smooth_closed _ _).2
  refine ⟨((liftTwo s.r s.t).contDiff.comp (hs.comp (zoom_smooth s.o s.r s.t))).contDiffAt.of_le (by simp),?_⟩
  have e := extDeriv_pullback (hs.differentiable (by simp) (zoom s.o s.r s.t x))
    (zoom_smooth s.o s.r s.t).contDiffAt (by simp)
  simp_rw [zoom_deriv] at e
  change extDeriv ((s.r*s.t)⁻¹ • (fun z => (M.markedTest (axis (A j)) s.i
    (zoom s.o s.r s.t z)).compContinuousLinearMap (stretchMap s.r s.t))) x = 0
  rw [extDeriv_smul,e,hc]
  simp;right;ext z;rfl

end Ricci5.Kummer.Forms.IndependentMarking
