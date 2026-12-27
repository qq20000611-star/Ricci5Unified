import Ricci5.KummerCoreArithmetic
import Ricci5.KummerEncodeScale
import Ricci5.KummerEncodeSite
import Ricci5.KummerShellOrientation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The true solution center in a cap is the holomorphic encoding of
the first shell point at scale r/a, on the side chosen by the solver. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open HodgeAffine Annular

variable {P : BackgroundScale} {b c : Tip} {i k : Bool} {a q : C2} {x : E} {r h : ℝ}

theorem shell_encode_domain (ad : Admissible P h (.shell b i r a))
    (hx : x ∈ closedBall (0:E) h) :
    lead i (r • location a x) ≠ 0 ∧ encodeFlat i (r • location a x) ∈ affineDomain := by
  obtain ⟨low,rad,_⟩ := ad.2.2.2 x hx
  have hr := P.ha.trans_le ad.1
  have hl : lead i (r • location a x) ≠ 0 := by
    rw [show lead i (r • location a x) = r • lead i (location a x) by cases i <;> rfl]
    exact smul_ne_zero hr.ne' (norm_pos_iff.mp (P.ha.trans_le low))
  refine ⟨hl,?_⟩
  change radiusSq _ < _
  rw [(encode_pullbacks i hl).1,flatNorm_scale]
  exact rad.trans_lt (by core_bound)

theorem shell_cap_site {y : Resolved} (ad : Admissible P h (.shell b i r a))
    (hx : x ∈ closedBall (0:E) h)
    (base : quotientPoint (halfPeriod b + wrap (r • (coord a + x))) = blowdown y)
    (site : CapSite P y c k q) :
    c = b ∧ lead k ((r/P.a) • location a x) ≠ 0 ∧ encodeFlat k ((r/P.a) • location a x) = q := by
  obtain ⟨f,eq,lin,_⟩ := site
  have arg : periods (r • location a x) = wrap (r • (coord a + x)) := by
    have co : r • location a x = coord.symm (r • (coord a + x)) := by
      rw [shell_location,map_smul,map_add,ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [co]
    exact periods_complexCoordinates _
  rw [← eq,← arg] at base
  obtain ⟨hl,dom⟩ := shell_encode_domain ad hx
  obtain ⟨tip,nz,e⟩ := encode_site hl dom base
  have scale : r • location a x = P.a • ((r/P.a) • location a x) := by
    rw [smul_smul,mul_div_cancel₀ _ P.ha.ne']
  rw [scale,encode_scaled P.ha,← lin] at e
  rw [scale,show ∀ w : C2, lead k (P.a • w) = P.a • lead k w by cases k <;> exact fun _ => rfl] at nz
  refine ⟨tip,fun h => nz (by rw [h,smul_zero]),?_⟩
  apply Prod.ext
  · have eq₁ := congrArg Prod.fst e
    exact eq₁
  · have eq₂ := congrArg Prod.snd e
    exact smul_right_injective ℂ (pow_ne_zero 2 P.ha.ne') eq₂

end Ricci5.Kummer.RealGeometry
