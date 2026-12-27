import Ricci5.KummerLocalSchauderBootstrap
import Ricci5.KummerStaticCanonicalMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A third continuous derivative of the genuine compact Monge solution
in active holomorphic coordinates on the resolved Kummer K3. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Filter Topology Metric MeasureTheory
open scoped NNReal Manifold ContDiff
namespace Ricci5.Kummer.Forms
open Ricci5.Analysis Variational RealGeometry CanonicalForm CapMetric RadialHodge MetricRigidity

theorem chartTotal_c3 (P : BackgroundScale) {v : Resolved → ℝ} {m α : ℝ}
    (hα : 0<α) (h1 : α<1) (pos : PositivePotential P v) (hold : PhysicalHolderHessian P α v)
    (sm : ∀ y (F : SurfaceFrame y), ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val)
    (eqn : ∀ y, mongeDensity P v 1 y=m*(P.relativeDensity y)⁻¹)
    (i : ChartIndex) [Nonempty i.domain] (p : i.domain) (hp : i.param p∈i.active P.S) :
    ContDiffAt ℝ 3 (chartTotal P v i) p.val := by
  let u := chartTotal P v i
  let L := axesToComplex
  let o := L.symm p.val
  let D (x : R4) := secondJet u (L x)
  let f := u ∘ L
  have p0 : L o=p.val := L.apply_symm_apply _
  have loc (q : i.domain) : HolderNear α (secondJet u) q.val :=
    totalHolder_in_frame hα.le h1.le hold (i.atParam q) (sm _ _)
  have dd : HolderNear α D o := by
    have atp := loc p
    rw [←p0] at atp
    exact atp.precomp_lipschitz hα.le L.continuous.continuousAt
      ((L.contDiff (n:=(1:WithTop ℕ∞))).contDiffAt.exists_lipschitzOnWith)
  obtain ⟨W,hW,C,hC,dh⟩ := dd
  have target : p.val∈i.chart.target := i.chart_target.symm ▸ p.property
  have py : i.chart.symm p.val∈i.active P.S := by rw [i.chart_symm_param]; exact hp
  have nearby := inter_mem (i.domain_open.mem_nhds p.property)
    ((i.chart.symm.continuousAt target).preimage_mem_nhds ((i.active_open P.S).mem_nhds py))
  rw [←p0] at nearby
  have around := inter_mem (L.continuous.continuousAt.preimage_mem_nhds nearby) hW
  obtain ⟨r,hr,small⟩ := Metric.mem_nhds_iff.mp around
  let rN : ℝ≥0 := ⟨r,hr.le⟩
  let αN : ℝ≥0 := ⟨α,hα.le⟩
  let K : ℝ≥0 := ⟨C,hC⟩
  have domain (x : R4) (hx : x∈ball o r) : L x∈i.domain := (small hx).1.1
  have active (x : R4) (hx : x∈ball o r) : i.param ⟨L x,domain x hx⟩∈i.active P.S := by
    rw [←i.chart_symm_param]; exact (small hx).1.2
  have sc (x : R4) (hx : x∈ball o r) : ContDiffAt ℝ 2 u (L x) := chartTotal_smoothAt P sm i ⟨_,domain x hx⟩
  have ff : ContDiffOn ℝ 2 f (ball o r) := fun x hx => ((sc _ hx).comp x L.contDiff.contDiffAt).contDiffWithinAt
  have hessF (x : R4) (hx : x∈ball o r) : HolderNear α (fderiv ℝ (fderiv ℝ f)) x :=
    holder_hessian_comp hα.le h1.le L.contDiff.contDiffAt (sc x hx) (loc ⟨_,domain x hx⟩)
  have hd (x : R4) (hx : x∈ball o r) (y : R4) (hy : y∈ball o r) :
      ‖D x-D y‖≤C*dist x y^α := by
    have estimate := dh x (small hx).2 y (small hy).2
    change dist (D x) (D y)≤_ at estimate
    rw [dist_eq_norm (D x) (D y)] at estimate
    exact estimate
  have Ppos : (leviJet (D o)).positive := by
    change (leviJet (secondJet u (L o))).positive
    rw [p0]
    let F := i.atParam p
    change (leviJet (secondJet (totalPotential P F v) F.parameter.val)).positive
    rw [←totalPotential_coefficients P F (sm _ F)]
    exact potential_positive_in_frame P pos F hp (sm _)
  have ell : Matrix.PosDef (fun j k : Fin 4 => pairEntry (D o) (D o) j k) :=
    midpoint_posDef Ppos Ppos
  have gain : ContDiffAt ℝ 3 f o := by
    apply c3_of_local_monge_equations f D o (R:=rN) (C:=K) (α:=αN) hr hα h1 ff hessF hd ell
    intro y hy z hz
    let h := L y-L z
    have zh : L z+h=L y := by dsimp [h]; abel
    have zy : ContDiffAt ℝ 2 u (L z+h) := zh ▸ sc y hy
    have det := (chartTotal_determinant P sm eqn i ⟨L y,domain y hy⟩ (active y hy)).trans
      (chartTotal_determinant P sm eqn i ⟨L z,domain z hz⟩ (active z hz)).symm
    have relation := translated_monge_equation (sc z hz) zy (zh ▸ det)
    rw [shiftedDifference_jet (sc z hz) zy,zh] at relation
    have jets (q : R4) (hq : q∈ball o r) (j k : Fin 4) :
        fderiv ℝ (fderiv ℝ f) q (EuclideanSpace.basisFun (Fin 4) ℝ j) (EuclideanSpace.basisFun (Fin 4) ℝ k)=
          jetEntry (D q) j k := by
      rw [show f=u ∘ axesToComplex from rfl,secondJet_comp_axes (sc q hq),axesToComplex_basis,axesToComplex_basis]
      rfl
    simpa only [jets y hy,jets z hz,pairEntry,D,jetEntry,ContinuousLinearMap.sub_apply] using relation
  have back := gain.comp p.val L.symm.contDiff.contDiffAt
  exact back.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => congrArg u (L.apply_symm_apply x).symm)

end Ricci5.Kummer.Forms
