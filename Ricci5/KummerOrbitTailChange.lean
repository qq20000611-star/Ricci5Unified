import Ricci5.KummerOrbitTailAxes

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

set_option synthInstance.maxHeartbeats 500000
local instance instTailChangeTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

open QuatCalc

theorem tail_expand (v : C2) : (∑ k, components v k • oriented k) = v := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [Fin.sum_univ_four,components_apply,oriented,Complex.real_smul]

def tailPair (X : TensorArray) (j : Fin 3) : C2 →ₗ[ℝ] C2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => tailEval j v w X)
    (by intros; simp [tailEval_apply,add_mul,Finset.sum_add_distrib])
    (by intros; simp [tailEval_apply,Finset.mul_sum,mul_assoc])
    (by intros; simp [tailEval_apply,mul_add,add_mul,Finset.sum_add_distrib])
    (by intros; simp [tailEval_apply,Finset.mul_sum,mul_left_comm,mul_comm])

theorem tailEval_slots (B : ChartTriple) (V : Two) (j : Fin 3) (v w : C2) :
    tailEval j v w (tensorSlots (B,V)) = V ![quatField B j v,w] := by
  rw [tailEval_apply]
  change _ = twoEvaluation V (quatField B j v) w
  conv => rhs; rw [←tail_expand v,←tail_expand w]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc,mul_left_comm]
  rfl

theorem ModeSite.tensorRead_pair {s : ModeSite} {M : IndependentMarking} {A : Mat}
    {u : OrbitSeq} {a K q D H : ℝ} (act : s.active M) (sol : M.PointwiseSolution A a K q D H u)
    (Q : GlobalModeForm) {y : Resolved} (hy : y ∈ s.region) (j : Fin 3) (v w : C2) :
    tailEval j v w (s.tensorRead M A u Q (s.coord y)) =
      M.globalModeTensor A u Q j y (s.basis hy v) (s.basis hy w) := by
  have hw : UnitWedge (s.triple M A u (s.coord y)) :=
    unitWedge_of_gram s.i (sol.local_gram s.i s.o s.hr s.ht (act hy.2))
  rw [tensorRead,tailEval_slots,globalModeTensor,ModeSite.operator act sol hy hw,s.read_apply _ _ hy]
  let L := realFrame (M.atlas.frame y)
  let v' := s.basis hy (quatField (s.triple M A u (s.coord y)) j v)
  let w' := s.basis hy w
  change Q y (L.symm ∘ ![L v',L w']) = Q y ![v',w']
  congr 1
  funext t
  fin_cases t <;> simp


variable {M : IndependentMarking} {A : Mat} {u : OrbitSeq} {y : Resolved}
  {E F : Module.Basis (Fin 4) ℝ (RTangent y)}

theorem MetricBasis.coefficient_left (h : M.MetricBasis A u y E) (v : RTangent y) (j : Fin 4) :
    E.repr v j = M.limitMetric A u y (E j) v := by
  conv => rhs; rw [←E.sum_repr v]
  unfold MetricBasis at h
  simp only [map_sum,map_smul,h,Matrix.one_apply,smul_eq_mul]
  simp

theorem MetricBasis.parseval (e : M.MetricBasis A u y E) (f : M.MetricBasis A u y F)
    (L : RTangent y →ₗ[ℝ] ℝ) :
    ∑ q, L (E q)^2 = ∑ k, L (F k)^2 := by
  have expand (B : Module.Basis (Fin 4) ℝ (RTangent y)) (v : RTangent y) :
      L v ^ 2 = ∑ j, L v * (B.repr v j * L (B j)) := by
    rw [←Finset.mul_sum,sq]
    congr 1
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg L (B.sum_repr v)).symm
  calc
    _ = ∑ q, ∑ k, L (E q) * (F.repr (E q) k * L (F k)) :=
      Finset.sum_congr rfl fun _ _ => expand F _
    _ = ∑ k, ∑ q, L (F k) * (E.repr (F k) q * L (E q)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => ?_
      rw [f.coefficient,e.coefficient_left]
      ring
    _ = _ := Finset.sum_congr rfl fun _ _ => (expand E _).symm

theorem MetricBasis.square_eq (e : M.MetricBasis A u y E) (f : M.MetricBasis A u y F)
    (T : RTangent y →ₗ[ℝ] RTangent y →ₗ[ℝ] ℝ) :
    ∑ q, ∑ k, T (E q) (E k)^2 = ∑ q, ∑ k, T (F q) (F k)^2 := by
  calc
    _ = ∑ q, ∑ k, T (E q) (F k)^2 := Finset.sum_congr rfl fun q _ => e.parseval f (T (E q))
    _ = ∑ k, ∑ q, T (E q) (F k)^2 := Finset.sum_comm
    _ = ∑ k, ∑ q, T (F q) (F k)^2 := Finset.sum_congr rfl fun k _ => e.parseval f (T.flip (F k))
    _ = _ := Finset.sum_comm


variable {P : BackgroundScale} {R c C : ℝ} {a : ModeConstants c C}

/-- Parameter derivatives on the fixed resolution, tested on a pair of fixed tangent vectors. -/
def tensorLabel (s : Labels → ModeSlice P R) (b : Tip) (j : Fin 3) (l : List Labels)
    (p : Labels) (y : Resolved) (v w : RTangent y) :=
  labelJet l (fun t => (s t).M.globalModeTensor (s t).A (s t).seq ((s t).Q b) j y v w) p

theorem ModeChart.tensorLabel_eq (i : ModeChart a) {p : Labels} (hp : p ∈ a.ball)
    {x : C2} (hx : x ∈ modeBall) (hy : y ∈ i.z.site.region)
    (ex : modeContraction x = i.z.site.coord y) (l : List Labels) (j : Fin 3) (v w : C2) :
    tensorLabel i.s i.b j l p y (i.z.site.basis hy v) (i.z.site.basis hy w) =
      tailEval j v w (i.tensorJet l p x) := by
  have d : ∀ᶠ t in 𝓝 p, ContDiffAt ℝ ∞ (fun r => i.tensor r x) t := by
    filter_upwards [isOpen_ball.mem_nhds hp] with t ht
    exact (i.tensor_regular t ht x hx).comp (f:=fun r : Labels => (r,x)) t
      (contDiffAt_id.prodMk contDiffAt_const)
  refine Eq.trans ?_ (labelJet_linear l (tailEval j v w) d).self_of_nhds
  apply (labelJet_germ l _).self_of_nhds
  filter_upwards [isOpen_ball.mem_nhds hp] with t ht
  simp only [Function.comp_apply,tensor,ex]
  exact (ModeSite.tensorRead_pair (i.ctrl.active t ht) (i.s t).sol _ hy j v w).symm

def labelSquare (s : Labels → ModeSlice P R) (b : Tip) (j : Fin 3) (l : List Labels)
    (p : Labels) (y : Resolved) (G : Module.Basis (Fin 4) ℝ (RTangent y)) :=
  ∑ q, ∑ k, (tensorLabel s b j l p y (G q) (G k)) ^ 2

theorem ModeChart.labelSquare_eq (i : ModeChart a) {p : Labels} (hp : p ∈ a.ball)
    {x : C2} (hx : x ∈ ball (0:C2) (1/4)) (hy : y ∈ i.z.site.region)
    (ex : modeContraction x = i.z.site.coord y) (l : List Labels) (j : Fin 3)
    (he : (i.s p).M.MetricBasis (i.s p).A (i.s p).seq y E) :
    labelSquare i.s i.b j l p y E = tailSquare (i.frame p x) (i.tensorJet l p x) j := by
  let L := (i.z.site.basis hy).symm.toLinearEquiv.toLinearMap
  let T := (tailPair (i.tensorJet l p x) j).compl₁₂ L L
  have hx' := modeDisk_sub (ball_subset_closedBall hx)
  have e (v w : RTangent y) : tensorLabel i.s i.b j l p y v w = T v w := by
    have eq := i.tensorLabel_eq hp hx' hy ex l j ((i.z.site.basis hy).symm v)
      ((i.z.site.basis hy).symm w)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at eq
    exact eq
  have h := unitRegion_unit (i.frame_mem hp hx)
  let F := (tailBasis h).map (i.z.site.basis hy).toLinearEquiv
  have fe (q) : F q = i.z.site.basis hy (tailAxes (i.frame p x) q) := by
    simp only [F,Module.Basis.map_apply,tailBasis_apply]
    rfl
  have hf : (i.s p).M.MetricBasis (i.s p).A (i.s p).seq y F := by
    have hw := h
    simp only [frame,Function.comp_apply,ModeSite.familyFrame,ex] at hw
    intro q k
    rw [fe,fe,ModeSite.metric (i.ctrl.active p hp) (i.s p).sol hy hw]
    have r := tailAxes_metric h q k
    simp only [frame,Function.comp_apply,ModeSite.familyFrame,ex] at r ⊢
    exact r
  unfold labelSquare
  simp_rw [e]
  rw [he.square_eq hf]
  unfold tailSquare
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← e,fe,fe,i.tensorLabel_eq hp hx' hy ex]

end Ricci5.Kummer.Forms.IndependentMarking
