import Ricci5.KummerCoreArithmetic
import Ricci5.KummerTorusEncode
import Ricci5.KummerConeRescaledHodge

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! An oriented annular lift reads both endpoints with one sign.
The displacement on the torus is the physical dilation of the
difference in the normalized shell coordinates. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular EHMaximum.RealChart
open Schauder Concentration Concentration.Physical

variable {P : BackgroundScale} {b : Tip} {i : Bool} {r h : ℝ} {a : C2} {x z : E}

private theorem shell_read_torus (ad : Admissible P h (.shell b i r a))
    (hx : x ∈ closedBall (0:E) h) (ν : ℝ) :
    halfPeriod b + wrap (r • (coord a + x)) ∈ FlatHodge.regularPart ∧
    ∀ u : OneForm, ∀ j : I, shellReal r (-ν) b i a u j x =
      r^ν * onTorus u (halfPeriod b + wrap (r • (coord a + x))) j := by
  have hr := P.ha.trans_le ad.1
  obtain ⟨low,rad,_⟩ := ad.2.2.2 x hx
  let q := r • location a x
  have hl : lead i q ≠ 0 := by
    rw [show lead i q = r • lead i (location a x) by cases i <;> rfl]
    exact smul_ne_zero hr.ne' (norm_pos_iff.mp (P.ha.trans_le low))
  have hd : encodeFlat i q ∈ affineDomain := by
    change radiusSq _ < _
    rw [(encode_pullbacks i hl).1,show q = r • location a x from rfl,flatNorm_scale]
    exact rad.trans_lt (by core_bound)
  have co : q = coord.symm (r • (coord a + x)) := by
    unfold q
    rw [shell_location,map_smul,map_add,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have loc : periods q = wrap (r • (coord a + x)) := by
    rw [co]
    exact periods_complexCoordinates _
  rw [← loc]
  constructor
  · let d : affineDomain := ⟨_,hd⟩
    have down : blowdown (chartParam b i d) = quotientPoint (halfPeriod b + periods q) :=
      flatParam_encode b i q hl
    have reg : quotientPoint (halfPeriod b + periods q) ∈ regular := by
      rw [← down,regular_iff_normal_ne_zero]
      exact pow_ne_zero 2 hl
    rintro ⟨c,e⟩
    exact reg ⟨c,congrArg quotientPoint e⟩
  · intro u j
    rw [shell_components,← shell_location,coneNormal_eval hr,neg_neg,
      coneComponent_smul,onTorus,torusCoeffs_encode u b i hl hd]
    rfl

theorem shell_orientation {y : Torus} (ad : Admissible P h (.shell b i r a))
    (hx : x ∈ closedBall (0:E) h) (hz : z ∈ closedBall (0:E) h)
    (hy : quotientPoint y = quotientPoint (halfPeriod b + wrap (r • (coord a + x))))
    (ν : ℝ) :
    ∃ e : ℝ, |e| = 1 ∧ ∀ u : OneForm, ∀ j : I,
      shellReal r (-ν) b i a u j x = r^ν * (e * onTorus u y j) ∧
      shellReal r (-ν) b i a u j z = r^ν * (e * onTorus u (y + wrap (e • (r • (z-x)))) j) := by
  obtain ⟨rx,vx⟩ := shell_read_torus ad hx ν
  obtain ⟨rz,vz⟩ := shell_read_torus ad hz ν
  let T (q : E) := halfPeriod b + wrap (r • (coord a + q))
  have shift : T x + wrap (r • (z-x)) = T z := by
    have e : coord a + x + (z-x) = coord a + z := by abel
    unfold T
    rw [add_assoc,← FlatHodge.wrap_add,← smul_add,e]
  rcases (Quotient.exact hy : signSetoid.r y (T x)) with e | e
  · refine ⟨1,abs_one,fun u j => ?_⟩
    rw [e,one_smul,shift,one_mul,one_mul]
    exact ⟨vx u j,vz u j⟩
  · have rev : -T x + wrap (-(r • (z-x))) = -T z := by
      rw [wrap_neg,← shift]
      abel
    refine ⟨-1,by norm_num,fun u j => ?_⟩
    rw [e,neg_one_smul,rev,onTorus_odd u (T x) rx,onTorus_odd u (T z) rz,
      Pi.neg_apply,Pi.neg_apply,neg_one_mul,neg_one_mul,neg_neg,neg_neg]
    exact ⟨vx u j,vz u j⟩

end Ricci5.Kummer.RealGeometry
