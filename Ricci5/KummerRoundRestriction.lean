import Ricci5.KummerRoundMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The restriction of the positive plane is onto. Its unique extension costs at most twice the full energy. -/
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

def angularRows (a : ℝ) (x : Space4) :=
  let E := eulerAxes a x
  ({ toFun := fun B : Two => ![B ![E 2,E 3],B ![E 3,E 1],B ![E 1,E 2]]
     map_add' := by intro B C; funext i; fin_cases i <;> rfl
     map_smul' := by intro t B; funext i; fin_cases i <;> rfl } : Two →ₗ[ℝ] Period)

theorem angular_null {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a)
    {B : Two} (z : angularRows a x B = 0) : formPf B = 0 := by
  let E := eulerAxes a x
  have h₀ : B ![E 2,E 3] = 0 := congrFun z 0
  have h₁ : B ![E 1,E 3] = 0 :=
    (twoEvaluation_skew B (E 1) (E 3)).trans (neg_eq_zero.mpr (congrFun z 1))
  have h₂ : B ![E 1,E 2] = 0 := congrFun z 2
  have h := euler_pf ha hx B
  change pf (fun u v => B ![u,v]) E = _ at h
  simp only [pf,h₀,h₁,h₂,mul_zero,sub_zero,add_zero] at h
  have hp := ha.trans hx.1
  have ht := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
  exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (by positivity))

theorem angular_extension {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a)
    (L : Period →ₗ[ℝ] Two) (pos : ∀ t, t ≠ 0 → 0 < formPf (L t)) (B : Two) :
    ∃! t, angularRows a x (L t) = angularRows a x B := by
  let R := (angularRows a x).comp L
  have inj : Injective R := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    by_contra ne
    exact (pos t ne).ne' (angular_null ha hx ht)
  obtain ⟨t,ht⟩ := (LinearMap.injective_iff_surjective.mp inj) (angularRows a x B)
  exact ⟨t,ht,fun _ h => inj (h.trans ht.symm)⟩

theorem pair_plane (M : IndependentMarking) (i : ChartIndex) (x : C2) (B : Two) (v : Period) :
    formPfCross B (M.markedPlane i x v) / (2*Complex.normSq i.areaCoefficient) =
      v ⬝ᵥ M.pairRows i x B := by
  rw [markedPlane,cross_linear,dotProduct,Fin.sum_univ_three]
  simp only [pairRows,LinearMap.coe_mk,AddHom.coe_mk]
  ring

theorem extension_energy (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) {w : RealCovector} (hw : SmoothCovector w)
    {y : Resolved} (F : SurfaceFrame y) (hf : y ∈ F.index.active M.atlas.S)
    (t : Period) (hz : formPf (exactTest w F.index F.parameter.val -
      M.markedPlane F.index F.parameter.val t) = 0) :
    formPf (M.markedPlane F.index F.parameter.val t) / Complex.normSq F.index.areaCoefficient ≤
      2 * M.exactEnergy w y := by
  let i := F.index
  let x := F.parameter.val
  let d := Complex.normSq i.areaCoefficient
  let L := M.markedPlane i x
  let D := exactTest w i x
  let v := M.planeCoeff w y
  have dp : 0 < d := lt_of_le_of_ne (Complex.normSq_nonneg _) (right_ne_zero_of_mul (area_nonzero i)).symm
  have rows : M.pairRows i x (L v) = M.pairedDerivative w y := by
    have e : M.wedgeInFrame F = M.wedgeDensity y := by
      ext j k
      exact (M.frame_sum h F hf j k).trans (M.frame_sum h _ (M.atlas.frame_active y) j k).symm
    have eq : M.pairRows i x (L v) = M.wedgeInFrame F *ᵥ v := by
      funext j
      change M.pairRows F.index F.parameter.val
        (v 0 • M.markedTest (component 0) F.index F.parameter.val +
         v 1 • M.markedTest (component 1) F.index F.parameter.val +
         v 2 • M.markedTest (component 2) F.index F.parameter.val) j = _
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        M.marked_entry F hf,mulVec,dotProduct,Fin.sum_univ_three]
      ring
    rw [eq,e]
    unfold v planeCoeff
    rw [mulVec_mulVec,M.wedgeDensity_inv h,one_mulVec]
  have dr : M.pairRows i x D = M.pairedDerivative w y := by
    funext j
    exact (M.wedgeMoment_frame hw (e:=component j) rfl F hf).symm
  have pe : formPf (L v) / d = M.positiveEnergy w y := by
    have e := M.pair_plane i x (L v) v
    change formPfCross (L v) (L v) / (2*d) = _ at e
    rw [cross_diagonal,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),rows] at e
    exact e
  have cr : formPfCross D (L t) = formPfCross (L v) (L t) := by
    apply (div_left_inj' (area_nonzero i)).mp
    rw [show L = M.markedPlane i x from rfl,M.pair_plane,M.pair_plane,dr,rows]
  have nn : 0 ≤ formPf (L ((2:ℝ) • v - t)) := by
    by_cases z : (2:ℝ) • v - t = 0
    · simp [z,formPf,pf]
    exact (M.markedPlane_positive i x _ z).le
  rw [map_sub,map_smul] at nn
  have bd : formPf (L t) ≤ 4 * formPf (L v) - 2 * formPf D := by
    change formPf (D - L t) = 0 at hz
    simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul] at nn hz cr ⊢
    linarith only [nn,hz,cr]
  have de : formPf D / d = M.positiveEnergy w y - M.negativeEnergy w y :=
    (M.exactSquare_frame hw F hf).symm.trans (M.energy_split h hw y).symm
  refine (div_le_div_of_nonneg_right bd dp.le).trans_eq ?_
  rw [sub_div,mul_div_assoc,mul_div_assoc,pe,de,exactEnergy]
  ring

end Ricci5.Kummer.Forms.IndependentMarking
