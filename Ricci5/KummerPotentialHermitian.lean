import Ricci5.KummerLocalizedMonge

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Hermitian coefficients of the actual (1,1) form of a real potential,
in the oriented affine coordinates used by the global determinant. -/
noncomputable section
open Function Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric MetricRigidity RadialHodge RealGeometry

def upperEntry (A : Two) (i j : Fin 4) := A ![oriented i,oriented j]
def hermitianCoefficients (A : Two) : Form :=
  ⟨upperEntry A 0 1,upperEntry A 2 3,⟨upperEntry A 0 3,upperEntry A 0 2⟩⟩

def HermitianEntries (A : Two) : Prop :=
  upperEntry A 1 3=upperEntry A 0 2 ∧ upperEntry A 1 2= -upperEntry A 0 3

theorem ddc_hermitian {f : C2 → ℝ} {p : C2} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f p) :
    HermitianEntries (dOne (dc f) p) := by
  let D := fderiv ℝ (fderiv ℝ f) p
  have sy (u v : C2) : D u v=D v u :=
    (hf.isSymmSndFDerivAt (by simp <;> exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).eq u v
  have ja : Complex.I • oriented 0=oriented 1 := by simp [oriented,Prod.smul_mk]
  have jb : Complex.I • oriented 2=oriented 3 := by simp [oriented,Prod.smul_mk]
  have jc : Complex.I • oriented 1= -oriented 0 := by rw [←ja,smul_smul,Complex.I_mul_I,neg_one_smul]
  have jd : Complex.I • oriented 3= -oriented 2 := by rw [←jb,smul_smul,Complex.I_mul_I,neg_one_smul]
  constructor
  · simp only [upperEntry,ddc_at hf,ja,jb,jc,jd,map_neg]
    change (-D (oriented 3) (oriented 0)- -D (oriented 1) (oriented 2))/4=
      (D (oriented 2) (oriented 1)-D (oriented 0) (oriented 3))/4
    rw [sy (oriented 3),sy (oriented 1)]
    ring
  · simp only [upperEntry,ddc_at hf,ja,jb,jc,jd,map_neg]
    change (-D (oriented 2) (oriented 0)-D (oriented 1) (oriented 3))/4=_
    rw [sy (oriented 2),sy (oriented 1)]
    ring

theorem HermitianEntries.add {A B : Two} (ha : HermitianEntries A) (hb : HermitianEntries B) :
    HermitianEntries (A+B) := by
  rcases ha with ⟨ha,ha'⟩; rcases hb with ⟨hb,hb'⟩
  constructor <;> simp only [upperEntry,ContinuousAlternatingMap.add_apply] at * <;> linarith

theorem HermitianEntries.smul {A : Two} (h : HermitianEntries A) (t : ℝ) :
    HermitianEntries (t • A) := by
  rcases h with ⟨h,h'⟩
  constructor <;> simp only [upperEntry,ContinuousAlternatingMap.smul_apply,smul_eq_mul] at * <;>
    first | rw [h] | rw [h',mul_neg]

theorem formPf_hermitian {A : Two} (h : HermitianEntries A) :
    formPf A=(hermitianCoefficients A).determinant := by
  change upperEntry A 0 1*upperEntry A 2 3-upperEntry A 0 2*upperEntry A 1 3+
    upperEntry A 0 3*upperEntry A 1 2=_
  rw [h.1,h.2]
  simp only [hermitianCoefficients,Form.determinant,Complex.normSq_apply]
  ring

theorem mixed_hermitian {A B : Two} (ha : HermitianEntries A) (hb : HermitianEntries B) :
    formPfCross A B=mixed (hermitianCoefficients A) (hermitianCoefficients B) := by
  rw [formPfCross,formPf_hermitian (ha.add hb),formPf_hermitian ha,formPf_hermitian hb]
  simp only [hermitianCoefficients,mixed,Form.determinant,Complex.normSq_apply,
    upperEntry,ContinuousAlternatingMap.add_apply]
  ring

def potentialForm (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) (f : Resolved → ℝ) :=
  baseForm P F+exactKahlerChart F f

theorem potential_hermitian (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) {y : Resolved} (F : SurfaceFrame y) :
    HermitianEntries (potentialForm P F f) :=
  (ddc_hermitian (P.potential_smooth F.index).contDiffAt).add (ddc_hermitian (smooth_inCoordinates hf F))

def PositivePotential (P : BackgroundScale) (f : Resolved → ℝ) : Prop :=
  ∀ y, (hermitianCoefficients (potentialForm P (P.frame y) f)).positive

theorem corrected_determinant (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤ : ℕ∞) f) (y : Resolved) :
    (hermitianCoefficients (potentialForm P (P.frame y) f)).determinant=
      mongeDensity P f 1 y*formPf (baseForm P (P.frame y)) := by
  rw [←formPf_hermitian (potential_hermitian P hf _)]
  unfold mongeDensity densityInFrame potentialForm
  rw [one_smul,div_mul_cancel₀ _ (by rw [baseForm_pf]; exact (Wirtinger.chart_hessian_det_pos P _ _).ne')]

end Ricci5.Kummer.Forms
