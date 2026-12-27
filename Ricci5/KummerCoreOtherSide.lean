import Ricci5.KummerMarkedSites
import Ricci5.KummerComplexAtlas

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Changing affine side at the same tip commutes with normalization
of the fibre coordinate, including along the exceptional sphere. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight Concentration

theorem core_other_side {P : BackgroundScale} {b : Tip} {i k : Bool}
    {f : affineDomain} {v q : C2}
    (eq : CapHodgeScale.linear P.a v = f.val)
    (site : CapSite P (chartParam b i f) b k q) (ne : k ≠ i) :
    v.1 ≠ 0 ∧ q = affineChange v := by
  obtain ⟨g,atG,eqG,_⟩ := site
  have hi := param_mem b i f
  have hk : chartParam b i f ∈ chartSet b k := atG ▸ param_mem b k g
  have slope : (coordinates b i (chartParam b i f)).1 ≠ 0 := by
    cases i <;> cases k
    · exact (ne rfl).elim
    · exact overlap_slope_ne_zero b hi hk
    · rw [chart_transition b _ hk hi]
      exact inv_ne_zero (overlap_slope_ne_zero b hk hi)
    · exact (ne rfl).elim
  rw [coordinates_param,← eq] at slope
  refine ⟨slope,?_⟩
  have scaled : CapHodgeScale.linear P.a q = CapHodgeScale.linear P.a (affineChange v) := by
    rw [eqG,← coordinates_param b k g,atG,(cap_coordinates_change b i k _ hi hk).1,
      coordinates_param,← eq,capChange,ite_eq_right ne.symm]
    apply Prod.ext <;> simp [affineChange,CapHodgeScale.linear_apply,CapScale.dilate,
      Complex.real_smul]
    ring
  rw [CapHodgeScale.linear_apply,CapHodgeScale.linear_apply] at scaled
  have fst := congrArg Prod.fst scaled
  have snd := congrArg Prod.snd scaled
  exact Prod.ext fst (smul_right_injective ℂ (pow_ne_zero 2 P.ha.ne') snd)

end Ricci5.Kummer.RealGeometry
