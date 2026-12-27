import Ricci5.LocalHolderCalculus
import Ricci5.KummerSecondJetLimit
import Ricci5.KummerMongeHolderSolution
import Ricci5.KummerCofactorHolder
import Ricci5.KummerChartUniformEllipticity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Transfer the Hölder Hessian of the global Kummer potential from its
weighted physical charts to any holomorphic frame at the same point. -/
noncomputable section
open Function Set Filter Topology Metric
namespace Ricci5.Kummer.Variational
open Ricci5.Analysis CanonicalForm CapMetric Schauder Concentration RealGeometry Forms FibreWeight RadialHodge

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem holder_hessian_comp {T : V → W} {p : V} {f : W → ℝ} {α : ℝ}
    (ha : 0≤α) (h1 : α≤1) (ts : ContDiffAt ℝ 3 T p) (fs : ContDiffAt ℝ 2 f (T p))
    (hess : HolderNear α (fderiv ℝ (fderiv ℝ f)) (T p)) :
    HolderNear α (fderiv ℝ (fderiv ℝ (f ∘ T))) p := by
  let dT := fderiv ℝ T
  let hT := fderiv ℝ dT
  let df := fderiv ℝ f
  let hf := fderiv ℝ df
  have ts1 : ContDiffAt ℝ 1 T p := ts.of_le (by norm_num)
  have ds : ContDiffAt ℝ 2 dT p := ts.fderiv_right (by norm_num)
  have hs : ContDiffAt ℝ 1 hT p := ds.fderiv_right (by norm_num)
  have first : ContDiffAt ℝ 1 df (T p) := fs.fderiv_right (by norm_num)
  have last : ContinuousAt hf (T p) := (first.fderiv_right (m:=0) (by norm_num)).continuousAt
  let pack (x : V) := ((dT x,hT x),(df (T x),hf (T x)))
  have hd := holderNear_of_c1 (ds.of_le (show (1:WithTop ℕ∞)≤2 by norm_num)) ha h1
  have hh := holderNear_of_c1 hs ha h1
  have hdf := holderNear_of_c1 (first.comp p ts1) ha h1
  have hhf := hess.precomp_lipschitz ha ts.continuousAt ts1.exists_lipschitzOnWith
  have data : HolderNear α pack p := (hd.prod hh).prod (hdf.prod hhf)
  have pc : ContinuousAt pack p := (ds.continuousAt.prodMk hs.continuousAt).prodMk
    ((first.continuousAt.comp ts.continuousAt).prodMk (last.comp ts.continuousAt))
  let join := fun b : ((V →L[ℝ] W) × (V →L[ℝ] V →L[ℝ] W)) ×
      ((W →L[ℝ] ℝ) × (W →L[ℝ] W →L[ℝ] ℝ)) =>
    transportedHessian b.1.1 b.1.2 b.2.1 b.2.2
  have js : ContDiffAt ℝ 1 join (pack p) := by dsimp [join,transportedHessian]; fun_prop
  apply (HolderNear.postcomp_lipschitz js.exists_lipschitzOnWith pc data).congr
  have tr := (ts.of_le (show (2:WithTop ℕ∞)≤3 by norm_num)).eventually (by decide)
  have fr := ts.continuousAt.tendsto.eventually (fs.eventually (by decide))
  filter_upwards [tr,fr] with x tx fx
  exact hessian_comp tx fx

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup

theorem physicalHolder_in_frame {P : BackgroundScale} {v : Resolved → ℝ} {α : ℝ}
    (ha : 0≤α) (h1 : α≤1) (hp : PhysicalHolderHessian P α v) {y : Resolved} (F : SurfaceFrame y) :
    HolderNear α (secondJet (inCoordinates F v)) F.parameter.val := by
  obtain ⟨c,h,ok,ne,o,C,ho,ey,hC,sm,bound⟩ := hp y
  letI : Nonempty (patchIndex c).domain := ne
  let e := realizedChart ok
  have hr : 0<h/2 := dist_nonneg.trans_lt (mem_ball.mp ho)
  have inside : o∈ball (0:E) h := ball_subset_ball (by linarith) ho
  obtain ⟨T,atp,ts,eqn⟩ := inverse_physical_transition_order 3 ok inside ey F
  have l : HolderNear α (fderiv ℝ (fderiv ℝ (v ∘ e))) o := by
    refine ⟨ball (0:E) (h/2),isOpen_ball.mem_nhds ho,C,hC,fun a aa b bb => ?_⟩
    simpa only [e, dist_eq_norm] using bound a aa b bb
  have fs : ContDiffAt ℝ 2 (v ∘ e) o := (sm o ho).contDiffAt (isOpen_ball.mem_nhds ho)
  rw [←atp] at l fs
  exact (holder_hessian_comp ha h1 ts fs l).congr (((eqn v).fderiv (𝕜:=ℝ)).fderiv (𝕜:=ℝ))

theorem totalHolder_in_frame {P : BackgroundScale} {v : Resolved → ℝ} {α : ℝ}
    (ha : 0≤α) (h1 : α≤1) (hp : PhysicalHolderHessian P α v) {y : Resolved} (F : SurfaceFrame y)
    (sm : ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val) :
    HolderNear α (secondJet (totalPotential P F v)) F.parameter.val := by
  let u := P.potential F.index
  let s := inCoordinates F v
  have us : ContDiff ℝ 3 u := (P.potential_smooth F.index).of_le (WithTop.coe_le_coe.mpr (le_top : (3:ℕ∞)≤⊤))
  have c1 : ContDiffAt ℝ 1 (secondJet u) F.parameter.val :=
    ((us.contDiffAt.fderiv_right (m:=2) (by norm_num)).fderiv_right (m:=1) (by norm_num))
  have pair := (holderNear_of_c1 c1 ha h1).prod (physicalHolder_in_frame ha h1 hp F)
  have u2 : ContDiffAt ℝ 2 u F.parameter.val := us.contDiffAt.of_le (by norm_num)
  have continuous : ContinuousAt (fun p => (secondJet u p,secondJet s p)) F.parameter.val :=
    c1.continuousAt.prodMk ((sm.fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by norm_num)).continuousAt
  have addC : ContDiffAt ℝ 1 (fun w : RealJet × RealJet => w.1+w.2) (secondJet u F.parameter.val,secondJet s F.parameter.val) :=
    contDiffAt_fst.add contDiffAt_snd
  apply (HolderNear.postcomp_lipschitz (g:=fun p => (secondJet u p,secondJet s p)) addC.exists_lipschitzOnWith continuous pair).congr
  filter_upwards [u2.eventually (by decide),sm.eventually (by decide)] with x ux sx
  exact secondJet_add ux sx

end Ricci5.Kummer.Variational
