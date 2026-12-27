import Ricci5.KummerRoundComass

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Sharp round angular bound for every smooth covector on each independently marked cap. -/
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


open Hopf Metric EHBolt Ricci5.EguchiHanson

open Ricci5.EguchiHanson.AngularForms

theorem exterior_rows {a r : ℝ} {z : Link.Angle} (ha : 0 < a)
    (hx : coords r z ∈ EguchiHanson.chart a) (i : ChartIndex)
    (hy : eulerPoint a (coords r z) ∈ i.domain) {w : RealCovector} (hw : SmoothCovector w) :
    let x := coords r z
    angularRows a x (exactTest w i (eulerPoint a x)) =
      fun j => Link.exterior (linkPull a r i w) j z := by
  intro x
  let F := pullOne (eulerPoint a) (covChart w i)
  have he := euler_smooth ha hx
  have c : ContDiffAt ℝ ∞ (covChart w i) (eulerPoint a x) := hw (i.atParam ⟨_,hy⟩)
  have hd : DifferentiableAt ℝ F (coords r z) := (pullOne_smoothAt he c).differentiableAt (by simp)
  have e (k l : Fin 4) :
      exactTest w i (eulerPoint a x) ![eulerAxes a x k,eulerAxes a x l] =
      fderiv ℝ F x (EHBolt.axis k) (EHBolt.axis l) - fderiv ℝ F x (EHBolt.axis l) (EHBolt.axis k) := by
    rw [←dOne_apply hd]
    unfold F x
    rw [dOne_pull he c,euler_fderiv ha hx,euler_fderiv ha hx]
    rfl
  funext j
  fin_cases j
  · exact (e 2 3).trans (congrArg₂ (· - ·) (slice_dy hd 2) (slice_dz hd 1)).symm
  · exact (e 3 1).trans (congrArg₂ (· - ·) (slice_dz hd 0) (slice_dx hd 2)).symm
  · exact (e 1 2).trans (congrArg₂ (· - ·) (slice_dx hd 1) (slice_dy hd 0)).symm

theorem round_pointwise (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {w : RealCovector} (hw : SmoothCovector w)
    (b : Tip) (r : ℝ) (z : Link.Angle) :
    let P := (M.tip b).scale
    (r,z) ∈ regularBox P →
      2/r * Link.Mode.density (linkPull P.a r (.cap b false) w) z ≤
      r^3 * Real.sin z.1 / 4 * M.exactEnergy w (northInv b (eulerPoint P.a (coords r z))) := by
  intro P hz
  let x := coords r z
  let i := ChartIndex.cap b false
  let u := eulerPoint P.a x
  have hx : x ∈ EguchiHanson.chart P.a := ⟨hz.1.1,hz.2⟩
  have hy : u ∈ affineDomain := euler_inside P hx hz.1.2
  let F := i.atParam ⟨u,hy⟩
  let L := M.markedPlane i u
  let D := exactTest w i u
  obtain ⟨t,ht,_⟩ := angular_extension P.ha hx L (M.markedPlane_positive i u) D
  have nz : formPf (D - L t) = 0 := angular_null P.ha hx (by rw [map_sub,ht,sub_self])
  have bd := M.extension_energy h hw F (mem_univ _) t nz
  let e := imaginary (t 0) (t 1) (t 2)
  let N := M.tip b
  have val (v w : C2) : L t ![v,w] = N.field e i u v w := by
    unfold L
    rw [M.plane_value]
    exact bundled_apply (N.field_exact e i u) v w
  have den : capD P.a P.S u = 1 := by
    rw [capD,show radiusSq u = discRoot P.a (x 0) from (euler_disc P.ha hx).2]
    exact (round_model P hx hz.1.2).2.2
  have pfval : formPf (L t) / Complex.normSq i.areaCoefficient = Quaternion.normSq e := by
    have g := N.cap_pf_coordinates b false u e rfl
    change 4*pf (N.field e i u) oriented = Quaternion.normSq e + (capD P.a P.S u-1)*_ at g
    rw [den,sub_self,zero_mul,add_zero] at g
    have d : Complex.normSq i.areaCoefficient = 1/4 := by
      norm_num [i,ChartIndex.areaCoefficient,Complex.normSq_apply]
    rw [d,←g]
    simp only [formPf,pf,val]
    ring
  have en : Quaternion.normSq e ≤ 2 * M.exactEnergy w (northInv b u) := by
    rw [←pfval,show northInv b u = chartParam b false ⟨u,hy⟩ from
      @ChartIndex.chart_symm_param _ i ⟨boltParameter 0⟩ ⟨u,hy⟩]
    exact bd
  have cal := round_comass P.ha hx (L t) (Quaternion.normSq e) (by
    intro v w hv hw'
    rw [val]
    exact marked_round N b e hx hz.1.2 v w hv hw')
  have er : angularRows P.a x (L t) = fun j => Link.exterior (linkPull P.a r i w) j z :=
    ht.trans (exterior_rows P.ha hx i hy hw)
  dsimp only at cal
  rw [er] at cal
  have rp : 0 < r := P.ha.trans hz.1.1
  have sp := Real.sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2
  exact cal.trans ((mul_le_mul_of_nonneg_left en
    (show 0 ≤ r^3*Real.sin z.1/8 by positivity)).trans_eq (by unfold u x; ring))

end Ricci5.Kummer.Forms.IndependentMarking
