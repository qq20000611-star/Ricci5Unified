import Ricci5.KummerEncodeScale
import Ricci5.KummerEncodeSite
import Ricci5.KummerRegularCenter

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A cone center in a physical core chart has the same tip and is
encoded in the original affine chart at relative scale r/a. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart Concentration

theorem core_cone_site {P : BackgroundScale} {b c : Tip} {i k : Bool}
    {f : affineDomain} {v q : C2} {r : ℝ}
    (eq : CapHodgeScale.linear P.a v = f.val)
    (site : ConeSite (chartParam b i f) c k r q) :
    c = b ∧ lead i q ≠ 0 ∧ v = encodeFlat i ((r/P.a) • q) := by
  have base := cone_torus_center site
  rw [← map_smul coord] at base
  change quotientPoint (halfPeriod c + periods (r • q)) = _ at base
  obtain ⟨hr,_,hl,g,_,hg⟩ := site
  have nz : lead k (r • q) ≠ 0 := by
    rw [show lead k (r • q) = r • lead k q by cases k <;> rfl]
    exact smul_ne_zero hr.ne' (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans_le hl))
  have dom : encodeFlat k (r • q) ∈ affineDomain := by rw [hg]; exact g.property
  obtain ⟨tip,ne,e⟩ := encode_site nz dom base
  rw [show lead i (r • q) = r • lead i q by cases i <;> rfl] at ne
  refine ⟨tip.symm,fun h => ne (by rw [h,smul_zero]),?_⟩
  have scale : r • q = P.a • ((r/P.a) • q) := by
    rw [smul_smul,mul_div_cancel₀ _ P.ha.ne']
  rw [scale,encode_scaled P.ha,← eq] at e
  apply Prod.ext
  · have fst := congrArg Prod.fst e.symm
    exact fst
  · have snd := congrArg Prod.snd e.symm
    exact smul_right_injective ℂ (pow_ne_zero 2 P.ha.ne') snd

end Ricci5.Kummer.RealGeometry
