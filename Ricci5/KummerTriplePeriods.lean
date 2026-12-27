import Ricci5.KummerReferenceTriple
import Mathlib.Analysis.SpecialFunctions.Pow.Real

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact oriented exceptional periods, in the affine area normalization
of the Kummer atlas. The same scale realizes the prescribed vector at all
sixteen exceptional curves. -/
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm PeriodFrame CapMetric

def boltDensity (P : BackgroundScale) (e : ℍ) (b : Tip) (side : Bool) (s : ℂ) :=
  let L := mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) s
  reference P e (exceptionalLine b side s) (L (1:ℂ)) (L Complex.I)

theorem boltDensity_eq (P : BackgroundScale) (e : ℍ) (b : Tip) (side : Bool) (s : ℂ) :
    boltDensity P e b side s = e.imI*(P.a^2/(CapMetric.weight s)^2) := by
  let i := ChartIndex.cap b side
  let F := i.atParam (boltParameter s)
  let L := mfderiv 𝓘(ℂ) complexModel (exceptionalLine b side) s
  have hv (z : ℂ) : F.components (L z)=(z,0) := exceptionalLine_components b side s z
  have hp : i.param (boltParameter s) ∈ F.index.active P.S := mem_univ _
  change reference P e (i.param (boltParameter s)) (L (1:ℂ)) (L Complex.I)=_
  have e1 := P.metric_in_frame F hp (L (1:ℂ)) (L Complex.I)
  have e2 := canonical_in_frame P F (L (1:ℂ)) (L Complex.I)
  unfold reference
  dsimp only [F] at e1 e2
  change P.metric (i.param (boltParameter s)) (L (1:ℂ)) (L Complex.I)=_ at e1
  change canonical P (i.param (boltParameter s)) (L (1:ℂ)) (L Complex.I)=_ at e2
  rw [e1,e2]
  simp only [show (i.atParam (boltParameter s)).components (L (1:ℂ))=((1,0):C2) from hv 1,
    show (i.atParam (boltParameter s)).components (L Complex.I)=((Complex.I,0):C2) from hv Complex.I]
  have h₀ := (CapMetric.bolt_values P.a P.hS s).1
  simp [F,i,ChartIndex.atParam,ChartIndex.areaForm,chartForm,area,chartFrame,metricFrame,
    HermitianCoframe.pair,verticalLinear,coefficient,boltParameter,h₀,Complex.mul_im,-Complex.ofReal_div,-Complex.ofReal_pow]

theorem bolt_integral (P : BackgroundScale) (e : ℍ) (b : Tip) (side : Bool) :
    (∫ s : ℂ, boltDensity P e b side s) = e.imI*(Real.pi*P.a^2) := by
  simp only [boltDensity_eq,integral_const_mul,exceptional_chart_area]

theorem rotated_bolt_integral (P : BackgroundScale) {p : Period} (hh : 0<horizontal p)
    (b : Tip) (side : Bool) (i : Fin 3) :
    (∫ s : ℂ, boltDensity P (star (PeriodFrame.lift p)*component i*PeriodFrame.lift p) b side s) =
      p i/magnitude p*(Real.pi*P.a^2) := by rw [bolt_integral,frame_component hh]

/-- The radius a and cutoff S can be chosen simultaneously, with the same
marked period on every exceptional sphere and from either affine chart. -/
theorem small_period_realization : ∃ η : ℝ, 0<η ∧ ∀ p : Period,
    0<horizontal p → magnitude p<η → ∃ P : BackgroundScale,
    Real.pi*P.a^2=magnitude p ∧ P.S^4=P.a ∧ P.a^2≤P.S ∧
    ∀ (b : Tip) (side : Bool) (i : Fin 3),
      (∫ s : ℂ, boltDensity P (star (PeriodFrame.lift p)*component i*PeriodFrame.lift p) b side s)=p i := by
  obtain ⟨ε,hε,h⟩ := small_background_scales
  let r := min ε 1
  have hr : 0<r := lt_min hε zero_lt_one
  refine ⟨Real.pi*r^16,mul_pos Real.pi_pos (pow_pos hr _),?_⟩
  intro p hh hp
  have hm : 0<magnitude p := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hh) (sq_nonneg _))
  let R := (magnitude p/Real.pi)^(1/16:ℝ)
  have hR : 0<R := Real.rpow_pos_of_pos (div_pos hm Real.pi_pos) _
  have h16 : R^16=magnitude p/Real.pi := by
    rw [show R^16= (magnitude p/Real.pi)^((1/16:ℝ)*(16:ℕ)) from
      (Real.rpow_mul_natCast (div_pos hm Real.pi_pos).le _ 16).symm]
    norm_num
  have hl : R<r := by
    by_contra! he
    have hc := pow_le_pow_left₀ hr.le he 16
    rw [h16,le_div_iff₀ Real.pi_pos] at hc
    linarith
  obtain ⟨P,ha,hS⟩ := h R ⟨hR,hl.trans_le (min_le_left _ _)⟩
  have he : Real.pi*P.a^2=magnitude p := by
    rw [ha,show (R^8)^2=R^16 from by ring,h16]; field_simp
  refine ⟨P,he,?_,?_,?_⟩
  · rw [ha,hS]; ring
  · rw [ha,hS,show (R^8)^2=R^2*R^14 from by ring]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hR.le (hl.le.trans (min_le_right ε 1)))
  · intro b side i
    rw [rotated_bolt_integral P hh,he,div_mul_cancel₀ _ hm.ne']

end Ricci5.Kummer.Forms
