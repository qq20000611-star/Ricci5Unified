import Ricci5.KummerBallBochner
import Ricci5.KummerPatchLength

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Algebra of classical solutions on a fixed system of charts.
The center equations determine the original covector source uniquely. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open FlatHodge hiding OneForm

variable {P : BackgroundScale} {patch : Resolved → SchauderPatch} {ν α δ C D : ℝ}
    {u v f g : OneForm} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}

theorem ChartSolution.sub (hu : ChartSolution P patch ν δ u f)
    (hv : ChartSolution P patch ν δ v g) :
    ChartSolution P patch ν δ (u-v) (f-g) := by
  refine ⟨hu.valid,?_,?_⟩
  · intro y x hx
    rw [SchauderPatch.read_sub]
    exact (hu.regular y hx).sub (hv.regular y hx)
  · intro y x hx
    have reg := (hu.valid y).regular (ball_subset_closedBall hx)
    rw [SchauderPatch.read_sub,SchauderPatch.read_sub,
      rough_one_difference reg (contDiffAt_pi.mp (hu.regular y hx))
        (contDiffAt_pi.mp (hv.regular y hx)),hu.equation y x hx,hv.equation y x hx]
    rfl

theorem ChartSolution.smul (hu : ChartSolution P patch ν δ u f) (t : ℝ) :
    ChartSolution P patch ν δ (t • u) (t • f) := by
  refine ⟨hu.valid,?_,?_⟩
  · intro y x hx
    rw [SchauderPatch.read_smul]
    exact (contDiffAt_const (c:=t)).smul (hu.regular y hx)
  · intro y x hx
    rw [SchauderPatch.read_smul,SchauderPatch.read_smul]
    change roughOne _ (t • ((patch y).read P ν u)) x = _
    rw [rough_smul,hu.equation y x hx]

theorem ChartSolution.add (hu : ChartSolution P patch ν δ u f)
    (hv : ChartSolution P patch ν δ v g) :
    ChartSolution P patch ν δ (u+v) (f+g) := by
  have neg (w : OneForm) : (-1 : ℝ) • w = -w := by
    funext p
    apply ContinuousLinearMap.ext
    intro z
    exact neg_one_smul ℝ (w p z)
  simpa only [neg,sub_neg_eq_add] using hu.sub (hv.smul (-1))

theorem ChartSolution.source_unique (hf : ChartSolution P patch ν δ u f)
    (hg : ChartSolution P patch ν δ u g) (hd : 0 < δ) : f = g := by
  apply sub_eq_zero.mp
  apply (rough_in_charts P (0 : Covector P)).physical.eq_zero (ν:=ν)
  intro y
  let A := patch y
  obtain ⟨χ,hχ,_,he⟩ := (hf.valid y).length_map hd (ν+2) (f-g)
  have atCenter : A.read P (ν+2) (f-g) A.center = 0 := by
    rw [SchauderPatch.read_sub,Pi.sub_apply]
    exact sub_eq_zero.mpr ((hf.equation y A.center (mem_ball_self hd)).symm.trans
      (hg.equation y A.center (mem_ball_self hd)))
  have h := he.self_of_nhds
  change Bochner.pair (A.metric P) (A.read P (ν+2) (f-g))
    (A.read P (ν+2) (f-g)) A.center = _ at h
  rw [Bochner.pair,atCenter,Bochner.contract_dot,zero_dotProduct,hχ] at h
  have z := (mul_eq_zero.mp h.symm).resolve_left
    (sq_pos_of_pos (Real.rpow_pos_of_pos (hf.valid y).scale_pos (ν+2))).ne'
  change (fourth P.a y)^(ν/4) * Physical.length P.energy (f-g) y ≤ 0
  rw [sq_eq_zero_iff.mp z,mul_zero]

theorem SchauderInverse.classical (G : SchauderInverse P lo ha hb δ C D) (f : Covector P) :
    ChartSolution P G.patch ν δ (readForm (G.solve f)) (readForm f) :=
  ⟨G.valid,fun y _ hx => (G.second y f).reg _ (ball_subset_closedBall hx),
    fun y _ hx => (G.valid y).equation (G.toCutInverse.local_equations f) ν
      (ball_subset_closedBall hx)⟩

end Ricci5.Kummer.RealGeometry
