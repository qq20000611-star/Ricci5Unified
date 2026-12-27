import Ricci5.KummerCoreArithmetic
import Ricci5.KummerWindowNoCap
import Ricci5.KummerPhysicalCubes

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A closed core cube determines a surface point outside the flat
exterior. Any cap site at that point has the original tip, and the
same affine side recovers the original normalized coordinates. -/
noncomputable section
open Metric Set
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight HodgeAffine Concentration Schauder

theorem core_center {P : BackgroundScale} {b : Tip} {i : Bool} {a : C2} {x : E} {h : ℝ}
    (ad : Admissible P h (.core b i a)) (hx : x ∈ closedBall (0:E) h) :
    ∃ (y : Resolved) (f : affineDomain), chartParam b i f = y ∧
      CapHodgeScale.linear P.a (CenteredCap.location a x) = f.val ∧
      y ∉ exterior P.S ∧ ∀ (c : Tip) (k : Bool) (q : C2),
      CapSite P y c k q → c = b ∧ (k = i → q = CenteredCap.location a x) := by
  let z := CenteredCap.location a x
  have core : P.a^2 * radiusSq z ≤ P.S := ad.2.2 x hx
  have dom : CapHodgeScale.linear P.a z ∈ affineDomain := by
    change radiusSq (CapHodgeScale.linear P.a z) < coreRadius^2
    rw [CapHodgeScale.linear_apply,CapScale.dilate_radius]
    have fit := P.fit
    exact core.trans_lt (by linarith [core_sq_pos,core_sq_le])
  let f : affineDomain := ⟨CapHodgeScale.linear P.a z,dom⟩
  refine ⟨chartParam b i f,f,rfl,rfl,no_core_exterior (f:=f) rfl core,?_⟩
  rintro c k q ⟨g,site,eq,_⟩
  have same : c = b := by
    have h₁ : chartParam b i f ∈ chartSet c k := site ▸ param_mem c k g
    have h₂ := param_mem b i f
    by_contra ne
    exact disjoint_left.mp (quotient_balls_disjoint ne)
      ((mem_tipBall_iff c _).mpr (h₁.1.trans_le gate_le_quarter))
      ((mem_tipBall_iff b _).mpr (h₂.1.trans_le gate_le_quarter))
  refine ⟨same,?_⟩
  intro side
  subst c k
  have scaled : CapHodgeScale.linear P.a q = CapHodgeScale.linear P.a z := by
    rw [eq,← coordinates_param b i g,site,coordinates_param b i f]
  rw [CapHodgeScale.linear_apply,CapHodgeScale.linear_apply] at scaled
  have fst := congrArg Prod.fst scaled
  have snd := congrArg Prod.snd scaled
  exact Prod.ext fst (smul_right_injective ℂ (pow_ne_zero 2 P.ha.ne') snd)

end Ricci5.Kummer.RealGeometry
