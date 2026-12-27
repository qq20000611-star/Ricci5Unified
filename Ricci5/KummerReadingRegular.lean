import Ricci5.KummerOperatorDifferentiation
import Ricci5.KummerReadingContinuity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Evaluation as a C² operator-valued map. Only continuity of the
second derivative is needed here, not a bounded third derivative. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder Spatial
set_option synthInstance.maxSize 65536
local instance read1 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance read2 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance read3 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance read4 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance rrj1 : NormedAddCommGroup FullJet := inferInstance
local instance rrj2 : NormedSpace ℝ FullJet := inferInstance

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}

set_option maxHeartbeats 4000000 in
theorem operator_regular_reading (hd : 0 < δ) (le : δ ≤ 1/4) (ha : 0 < α) (hb : α < 1)
    (y : Resolved) : ∃ A : E → WeightedC2 P p ν α δ →L[ℝ] E,
    ContDiffOn ℝ 2 A (ball (p y).center δ) ∧
    ∀ x ∈ ball (p y).center δ, ∀ w, A x w = weightedRead y w x := by
  let W := WeightedC2 P p ν α δ
  let U := ball (p y).center δ
  obtain ⟨J,cj,eq⟩ := continuous_jet_reading (P:=P) (p:=p) (ν:=ν) hd le ha hb y
  let A : E → W →L[ℝ] E := fun x => (ContinuousLinearMap.fst ℝ E _).comp (J x)
  let B : E → W →L[ℝ] E →L[ℝ] E := fun x =>
    (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ E _).comp (J x))
  let D : E → W →L[ℝ] E →L[ℝ] E →L[ℝ] E := fun x =>
    (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ E _).comp (J x))
  have a (x) (hx : x ∈ U) (w : W) : A x w = weightedRead y w x :=
    congrArg Prod.fst (eq x hx w)
  have b (x) (hx : x ∈ U) (w : W) : B x w = fderiv ℝ (weightedRead y w) x :=
    congrArg (fun z : FullJet => z.2.1) (eq x hx w)
  have d (x) (hx : x ∈ U) (w : W) : D x w = fderiv ℝ (fderiv ℝ (weightedRead y w)) x :=
    congrArg (fun z : FullJet => z.2.2) (eq x hx w)
  have reg (x) (hx : x ∈ U) (w : W) : ContDiffAt ℝ 2 (weightedRead y w) x :=
    w.patch_regular y hx
  have da (x) (hx : x ∈ U) (w : W) : HasFDerivAt (fun t => A t w) (B x w) x := by
    rw [b x hx w]
    apply ((reg x hx w).differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq
    exact eventually_of_mem (isOpen_ball.mem_nhds hx) fun t ht => a t ht w
  have db (x) (hx : x ∈ U) (w : W) : HasFDerivAt (fun t => B t w) (D x w) x := by
    rw [d x hx w]
    have r := (reg x hx w).fderiv_right (m:=1) (by norm_num)
    apply (r.differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq
    exact eventually_of_mem (isOpen_ball.mem_nhds hx) fun t ht => b t ht w
  have cd : ContinuousOn D U := continuousOn_const.clm_comp (continuousOn_const.clm_comp cj)
  have cd0 : ContDiffOn ℝ (0:ℕ) D U := by rw [Nat.cast_zero,contDiffOn_zero]; exact cd
  have cb := contDiffOn_reading_succ isOpen_ball db cd0
  have ca := contDiffOn_reading_succ isOpen_ball da cb
  exact ⟨A,by simpa using ca,a⟩

end Ricci5.Kummer.RealGeometry
