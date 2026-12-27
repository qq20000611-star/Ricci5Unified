import Ricci5.KummerCoreArithmetic
import Ricci5.KummerShellCapSite
import Ricci5.KummerEncodeProjection

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The shell weight changes by the bounded dilation r/a. Both endpoints
can be read in the same affine side even when the shell test uses the
other side. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine Annular

theorem shell_cap_read {P : BackgroundScale} {b : Tip} {i k : Bool}
    {a : C2} {x : E} {r h : ℝ} (ad : Admissible P h (.shell b i r a))
    (hx : x ∈ closedBall (0:E) h) (hl : lead k ((r/P.a) • location a x) ≠ 0)
    (ν : ℝ) (u : OneForm) (j : I) (q : C2) :
    shellReal r (-ν) b i a u j x =
      ((r/P.a)^ν • encodeRow k j ((r/P.a) • location a x))
        ((SchauderPatch.cap b k q).read P ν u (coord (encodeFlat k ((r/P.a) • location a x)))) := by
  have hr := P.ha.trans_le ad.1
  let p := (r/P.a) • location a x
  have arg : P.a • p = r • location a x := by
    unfold p
    rw [smul_smul,mul_div_cancel₀ _ P.ha.ne']
  have hk : lead k (r • location a x) ≠ 0 := by
    rw [← arg,show lead k (P.a • p) = P.a • lead k p by cases k <;> rfl]
    exact smul_ne_zero P.ha.ne' hl
  have dom : encodeFlat k (r • location a x) ∈ affineDomain := by
    change radiusSq _ < _
    rw [(encode_pullbacks k hk).1,flatNorm_scale]
    exact (ad.2.2.2 x hx).2.1.trans_lt (by core_bound)
  obtain ⟨hi,hd⟩ := shell_encode_domain ad hx
  have same := (torusCoeffs_encode u b i hi hd).symm.trans (torusCoeffs_encode u b k hk dom)
  have cov := encode_cov_scaled P.ha ν u b k hl
  rw [arg] at cov
  rw [shell_components,← shell_location,coneNormal_eval hr,neg_neg,same,
    smul_apply,smul_eq_mul,encodeRow_apply,SchauderPatch.read,
    realCap,asReal,ContinuousLinearEquiv.symm_apply_apply,read_coeff,← cov,
    coneComponent_smul,coneComponent_smul,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← Real.mul_rpow
      (div_pos hr P.ha).le P.ha.le,div_mul_cancel₀ _ P.ha.ne']

end Ricci5.Kummer.RealGeometry
