import Ricci5.KummerOrbitTangentSystem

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


variable {M : IndependentMarking} {p : Labels} {s : Tip → Bool} {y : Resolved}
  {F : SurfaceFrame y}

def frameCoeff (M : IndependentMarking) {y : Resolved} (F : SurfaceFrame y) (B : Two) :=
  (M.wedgeDensity y)⁻¹ *ᵥ M.pairRows F.index F.parameter.val B

def framePositive (M : IndependentMarking) {y : Resolved} (F : SurfaceFrame y) (B : Two) :=
  M.markedPlane F.index F.parameter.val (M.frameCoeff F B)

def formEnergy (M : IndependentMarking) {y : Resolved} (F : SurfaceFrame y) (B : Two) :=
  2 * (M.frameCoeff F B ⬝ᵥ M.pairRows F.index F.parameter.val B) - framePair F B B

theorem framePositive_rows (h : M.Realizes p s) (hf : y ∈ F.index.active M.atlas.S) (B : Two) :
    M.pairRows F.index F.parameter.val (M.framePositive F B) =
      M.pairRows F.index F.parameter.val B := by
  let v := M.frameCoeff F B
  have e : M.wedgeInFrame F = M.wedgeDensity y := by
    ext j k
    exact (M.frame_sum h F hf j k).trans (M.frame_sum h _ (M.atlas.frame_active y) j k).symm
  have eq : M.pairRows F.index F.parameter.val (M.framePositive F B) = M.wedgeInFrame F *ᵥ v := by
    funext j
    change M.pairRows F.index F.parameter.val
      (v 0 • M.markedTest (component 0) F.index F.parameter.val +
       v 1 • M.markedTest (component 1) F.index F.parameter.val +
       v 2 • M.markedTest (component 2) F.index F.parameter.val) j = _
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      M.marked_entry F hf,mulVec,dotProduct,Fin.sum_univ_three]
    ring
  rw [eq,e]
  unfold v frameCoeff
  rw [mulVec_mulVec,M.wedgeDensity_inv h,one_mulVec]

theorem frame_orthogonal (h : M.Realizes p s) (hf : y ∈ F.index.active M.atlas.S)
    (B : Two) (v : Period) :
    formPfCross (B-M.framePositive F B) (M.markedPlane F.index F.parameter.val v) = 0 := by
  let U := fun k => M.markedTest (component k) F.index F.parameter.val
  have z : M.pairRows F.index F.parameter.val (B-M.framePositive F B) = 0 := by
    rw [map_sub,framePositive_rows h hf,sub_self]
  have orth (k) : formPfCross (B-M.framePositive F B) (U k) = 0 :=
    (div_eq_zero_iff.mp (congrFun z k)).resolve_right (area_nonzero F.index)
  rw [show M.markedPlane F.index F.parameter.val = tripleMap U from rfl,cross_linear]
  simp [orth]

theorem frame_positive_pf (h : M.Realizes p s) (hf : y ∈ F.index.active M.atlas.S) (B : Two) :
    formPf (M.framePositive F B) / Complex.normSq F.index.areaCoefficient =
      M.frameCoeff F B ⬝ᵥ M.pairRows F.index F.parameter.val B := by
  let V := M.framePositive F B
  let U := fun k => M.markedTest (component k) F.index F.parameter.val
  let v := M.frameCoeff F B
  let d := Complex.normSq F.index.areaCoefficient
  have z : formPfCross V (tripleMap U v) = 2 * formPf V := cross_diagonal _
  rw [cross_linear] at z
  have e (k) : M.pairRows F.index F.parameter.val B k = formPfCross V (U k) / (2*d) :=
    congrFun (framePositive_rows h hf B).symm k
  symm
  change v ⬝ᵥ _ = formPf V / d
  rw [dotProduct,Fin.sum_univ_three,e,e,e,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,
    ←add_div,←add_div,z,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem formEnergy_split (h : M.Realizes p s) (hf : y ∈ F.index.active M.atlas.S) (B : Two) :
    M.formEnergy F B = (formPf (M.framePositive F B) - formPf (B-M.framePositive F B)) /
      Complex.normSq F.index.areaCoefficient := by
  have z : formPfCross (B-M.framePositive F B) (M.framePositive F B) = 0 :=
    frame_orthogonal h hf B _
  rw [formPfCross,sub_add_cancel] at z
  rw [formEnergy,←frame_positive_pf h hf,framePair,cross_diagonal,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),←mul_div_assoc,←sub_div]
  congr 1
  linarith


theorem formEnergy_pos (h : M.Realizes p s) (hf : y ∈ F.index.active M.atlas.S) {B : Two}
    (ne : B ≠ 0) : 0 < M.formEnergy F B := by
  rw [formEnergy_split h hf]
  apply div_pos _ (lt_of_le_of_ne (Complex.normSq_nonneg _)
    (right_ne_zero_of_mul (area_nonzero F.index)).symm)
  have pos := M.markedPlane_positive F.index F.parameter.val
  by_cases e : M.frameCoeff F B = 0
  · have z : M.framePositive F B = 0 := by rw [framePositive,e,map_zero]
    have b := negative_complement _ pos (frame_orthogonal h hf B) (by rwa [z,sub_zero])
    rw [z,sub_zero] at b
    rw [z,sub_zero];simpa [show formPf (0:Two) = 0 by simp [formPf,pf]] using b
  have a : 0 < formPf (M.framePositive F B) := pos _ e
  by_cases g : B-M.framePositive F B = 0
  · rw [g];simpa [formPf,pf] using a
  exact sub_pos.mpr ((negative_complement _ pos (frame_orthogonal h hf B) g).trans a)

theorem formEnergy_nonneg (h : M.Realizes p s) (hf : y ∈ F.index.active M.atlas.S) (B : Two) :
    0 ≤ M.formEnergy F B := by
  by_cases b : B = 0
  · simp [b,formEnergy,framePair,cross_diagonal,formPf,pf]
  exact (formEnergy_pos h hf b).le

theorem formEnergy_cauchy (h : M.Realizes p s) (hf : y ∈ F.index.active M.atlas.S) (B C : Two) :
    (framePair F B C)^2 ≤ M.formEnergy F B * M.formEnergy F C := by
  let P := M.framePositive F
  let N := fun D => D-P D
  let d := Complex.normSq F.index.areaCoefficient
  have orth (U V) : formPfCross (N U) (P V) = 0 := frame_orthogonal h hf U _
  have bd : (formPfCross (P B) (P C) + formPfCross (N B) (N C))^2 ≤
      4 * (formPf (P B) - formPf (N B)) * (formPf (P C) - formPf (N C)) :=
    plane_pf_cauchy _ (M.markedPlane_positive _ _) (M.frameCoeff F B) (M.frameCoeff F C)
      _ _ (frame_orthogonal h hf B) (frame_orthogonal h hf C)
  have eq : formPfCross B C = formPfCross (P B) (P C) + formPfCross (N B) (N C) := by
    have a := pf_cross_sum (P B) (N B) (P C) (N C)
    rw [cross_commute (P B) (N C),orth,orth,add_zero,add_zero] at a
    simpa only [N,add_sub_cancel] using a
  rw [framePair,eq,formEnergy_split h hf,formEnergy_split h hf]
  calc
    _ ≤ (4 * (formPf (P B) - formPf (N B)) * (formPf (P C) - formPf (N C))) / (2*d)^2 := by
      rw [div_pow];exact div_le_div_of_nonneg_right bd (sq_nonneg _)
    _ = _ := by
      change _ = ((formPf (P B) - formPf (N B))/d) * ((formPf (P C) - formPf (N C))/d)
      have hn : d ≠ 0 := right_ne_zero_of_mul (area_nonzero F.index)
      field_simp
      ring


theorem frameCoeff_bound (h : M.Realizes p s) (det : M.densityClose) (B : Two) :
    let v := M.pairRows F.index F.parameter.val B
    M.frameCoeff F B ⬝ᵥ v ≤ 2 * rowSquare v := by
  intro v
  have he := det y
  obtain ⟨b,e⟩ := M.density_model h y
  let d := (M.tip b).scale.relativeDensity y
  have hp := realizes_pos h b
  have dp : 0 < d := (M.tip b).scale.relativeDensity_positive y
  rw [e,raw_det _ hp] at he
  have ed : 1/2 ≤ d := by linarith [(abs_le.mp he).1]
  have inv : (M.wedgeDensity y)⁻¹ = raw d⁻¹ (p b) := by
    apply Matrix.inv_eq_right_inv
    rw [e,raw_mul _ _ hp,mul_inv_cancel₀ dp.ne',raw_one]
  have hi : d⁻¹ - 1 ≤ 1 := by
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ dp];linarith
  change ((M.wedgeDensity y)⁻¹ *ᵥ v) ⬝ᵥ v ≤ 2 * (v ⬝ᵥ v)
  rw [inv,raw_quadratic]
  linarith only [mul_le_mul hi (unit_projection_sq hp v) (sq_nonneg _) zero_le_one]

theorem AllFrames.formEnergy_sum {u : OrbitSeq} (cv : AllFrames u) (h : M.Realizes p s)
    (hf : y ∈ F.index.active M.atlas.S) :
    ∑ i, M.formEnergy F (orbitLimit u F i) = M.frameDensity y (M.atlasLimit u y) := by
  let G := M.atlas.frame y
  apply Finset.sum_congr rfl
  intro i _
  have rows : M.pairRows F.index F.parameter.val (orbitLimit u F i) =
      M.pairRows G.index G.parameter.val (M.atlasLimit u y i) := by
    funext j
    have t := cv.axis_frame (M:=M) 1 F hf i j
    have a : ((1:Mat) *ᵥ M.pairRows F.index F.parameter.val (orbitLimit u F i)) j =
        ((1:Mat) *ᵥ M.projectedRows u y i) j := (M.axisSymbol_eval 1 _ _ _ j).trans t
    rw [one_mulVec,one_mulVec] at a
    exact a
  have m : framePair F (orbitLimit u F i) (orbitLimit u F i) =
      framePair G (M.atlasLimit u y i) (M.atlasLimit u y i) := cv.mixed_frame cv F hf i i
  have eq : M.formEnergy F (orbitLimit u F i) = M.formEnergy G (M.atlasLimit u y i) := by
    rw [formEnergy,formEnergy,frameCoeff,frameCoeff,rows,m]
  rw [eq,formEnergy_split h (M.atlas.frame_active y),sub_div,frame_positive_pf h (M.atlas.frame_active y),
    sub_eq_add_neg,←neg_div]
  rfl

end Ricci5.Kummer.Forms.IndependentMarking
