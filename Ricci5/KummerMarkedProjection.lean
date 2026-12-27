import Ricci5.KummerMarkedEllipticity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The pointwise Gram matrix acts on the three marked wedge rows. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume
set_option maxHeartbeats 1600000

open RealGeometry RadialHodge
local notation "∞" => (⊤ : ℕ∞)
open scoped Matrix

theorem marked_entry (M : IndependentMarking) {y : Resolved} (F : SurfaceFrame y)
    (hf : y ∈ F.index.active M.atlas.S) (i j : Fin 3) :
    M.pairRows F.index F.parameter.val (M.markedTest (component j) F.index F.parameter.val) i =
      M.wedgeInFrame F i j := by
  let N := M.tip (index F.index)
  let A := fun e => M.markedTest e F.index F.parameter.val
  let B := fun e u v => N.form e y (F.components.symm u) (F.components.symm v)
  have val (k : Fin 3) (u v : C2) : B (component k) u v = A (component k) ![u,v] := by
    have hn : y ∈ F.index.active N.scale.S := M.active _ _ hf
    unfold B
    rw [N.form_in_frame (e:=component k) rfl F hn]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact (bundled_apply (N.field_exact _ _ _) u v).symm
  have add (u v : C2) : B (component i + component j) u v =
      A (component j) ![u,v] + A (component i) ![u,v] := by
    rw [←val,←val]
    unfold B
    rw [N.linear (e:=component i+component j) (by simp [component,imaginary]),
      N.linear (e:=component j) rfl,N.linear (e:=component i) rfl]
    simp only [Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add]
    ring
  let c := Complex.normSq F.index.areaCoefficient
  change formPfCross (A (component j)) (A (component i)) / (2*c) =
    (pf (B (component i + component j)) oriented / c - pf (B (component i)) oriented / c -
      pf (B (component j)) oriented / c)/2
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,add,val]
  ring

theorem plane_rows (M : IndependentMarking) (y : Resolved) (v : Period) :
    let F := M.atlas.frame y
    M.pairRows F.index F.parameter.val (M.markedPlane F.index F.parameter.val v) =
      M.wedgeDensity y *ᵥ v := by
  intro F
  funext i
  let U := fun k => M.markedTest (component k) F.index F.parameter.val
  change M.pairRows F.index F.parameter.val (v 0 • U 0 + v 1 • U 1 + v 2 • U 2) i = _
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,U,
    M.marked_entry F (M.atlas.frame_active y),Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  unfold F wedgeDensity
  ring

theorem wedgeDensity_inv (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (y : Resolved) :
    M.wedgeDensity y * (M.wedgeDensity y)⁻¹ = 1 := by
  apply Matrix.mul_nonsing_inv
  obtain ⟨b,hb⟩ := M.local_gram h y
  rw [hb.self_of_nhds,raw_det _ (realizes_pos h b)]
  exact isUnit_iff_ne_zero.mpr ((M.tip b).scale.relativeDensity_positive y).ne'

def planeCoeff (M : IndependentMarking) (a : RealCovector) (y : Resolved) : Period :=
  (M.wedgeDensity y)⁻¹ *ᵥ M.pairedDerivative a y

def positivePart (M : IndependentMarking) (a : RealCovector) (y : Resolved) : Two :=
  let F := M.atlas.frame y
  M.markedPlane F.index F.parameter.val (M.planeCoeff a y)

def negativePart (M : IndependentMarking) (a : RealCovector) (y : Resolved) : Two :=
  let F := M.atlas.frame y
  dOne (covChart a F.index) F.parameter.val - M.positivePart a y

theorem positivePart_rows (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (a : RealCovector) (y : Resolved) :
    let F := M.atlas.frame y
    M.pairRows F.index F.parameter.val (M.positivePart a y) = M.pairedDerivative a y := by
  exact (M.plane_rows y _).trans (by rw [planeCoeff,Matrix.mulVec_mulVec,M.wedgeDensity_inv h,
    Matrix.one_mulVec])

theorem negativePart_orthogonal (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (a : RealCovector) (y : Resolved) (v : Period) :
    let F := M.atlas.frame y
    formPfCross (M.negativePart a y) (M.markedPlane F.index F.parameter.val v) = 0 := by
  intro F
  let U := fun k => M.markedTest (component k) F.index F.parameter.val
  have z : M.pairRows F.index F.parameter.val (M.negativePart a y) = 0 := by
    rw [negativePart,map_sub,M.positivePart_rows h,sub_eq_zero]
    rfl
  have orth (k) : formPfCross (M.negativePart a y) (U k) = 0 :=
    (div_eq_zero_iff.mp (congrFun z k)).resolve_right (area_nonzero F.index)
  rw [show M.markedPlane F.index F.parameter.val = tripleMap U from rfl,cross_linear]
  simp [orth]

theorem wedgeDensity_inv_local (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (y : Resolved) :
    ∃ b, ∀ᶠ z in 𝓝 y, (M.wedgeDensity z)⁻¹ =
      raw ((M.tip b).scale.relativeDensity z)⁻¹ (p b) := by
  obtain ⟨b,hb⟩ := M.local_gram h y
  refine ⟨b,?_⟩
  filter_upwards [hb] with z hz
  apply Matrix.inv_eq_right_inv
  rw [hz,raw_mul _ _ (realizes_pos h b),mul_inv_cancel₀ ((M.tip b).scale.relativeDensity_positive z).ne',
    raw_one]

theorem wedgeDensity_inv_smooth (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (i j : Fin 3) :
    ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun y => (M.wedgeDensity y)⁻¹ i j) := by
  intro y
  obtain ⟨b,hb⟩ := M.wedgeDensity_inv_local h y
  let P := (M.tip b).scale
  have inv : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun z => (P.relativeDensity z)⁻¹) :=
    (RealGeometry.density_smooth P).inv₀ (fun z => (P.relativeDensity_positive z).ne')
  have sm : ContMDiff realModel 𝓘(ℝ,ℝ) ∞ (fun z => raw (P.relativeDensity z)⁻¹ (p b) i j) :=
    contMDiff_const.add (((inv.sub contMDiff_const).mul contMDiff_const).mul contMDiff_const)
  apply (sm y).congr_of_eventuallyEq
  filter_upwards [hb] with z hz
  rw [hz]

end Ricci5.Kummer.Forms.IndependentMarking
