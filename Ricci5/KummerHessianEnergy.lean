import Ricci5.KummerMongePositivePath
import Ricci5.KummerMongePolarization

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Determinant, trace and Hermitian Hessian energy on the compact K3.
The algebra needs only positivity of the background Hermitian form. -/
noncomputable section
open Function Set
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric MetricRigidity RealGeometry RadialHodge Wirtinger

theorem hermitian_discriminant (G H : Form) (hp : G.positive) :
    0≤(mixed G H)^2-4*G.determinant*H.determinant := by
  have de : G.a^2*((mixed G H)^2-4*G.determinant*H.determinant)=
      (G.a*mixed G H-2*G.determinant*H.a)^2+
      4*G.determinant*((G.a*H.off.re-H.a*G.off.re)^2+(G.a*H.off.im-H.a*G.off.im)^2) := by
    simp only [Form.determinant,mixed,Complex.normSq_apply]; ring
  have nh : 0≤G.determinant := hp.2.le
  exact nonneg_of_mul_nonneg_right (de ▸ (by positivity)) (sq_pos_of_pos hp.1)

def hessianEnergy (P : BackgroundScale) (f : Resolved → ℝ) (y : Resolved) :=
  (mongeLinear P f y)^2-2*mongeDensity P f 0 y

theorem linear_discriminant (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) (y : Resolved) :
    4*mongeDensity P f 0 y≤(mongeLinear P f y)^2 := by
  let F := P.frame y
  let B := baseForm P F
  let Z := exactKahlerChart F f
  let G := hermitianCoefficients B
  let H := hermitianCoefficients Z
  have hB : HermitianEntries B := ddc_hermitian (P.potential_smooth F.index).contDiffAt
  have hZ : HermitianEntries Z := ddc_hermitian (smooth_inCoordinates hf F)
  have det : formPf B=G.determinant := formPf_hermitian hB
  have dp : 0<G.determinant := by rw [←det,show B=baseForm P F from rfl,baseForm_pf]; exact chart_hessian_det_pos P _ _
  have pd : G.positive := ⟨baseForm_first_pos P F,dp⟩
  have l : mongeLinear P f y=mixed G H/G.determinant := by
    rw [mongeLinear_in_frame P hf F (P.frame_active y)]
    change formPfCross B Z/formPf B=_
    rw [mixed_hermitian hB hZ,det]
  have q : mongeDensity P f 0 y=H.determinant/G.determinant := by
    rw [mongeDensity_in_frame P hf 0 F (P.frame_active y)]
    simp only [densityInFrame,zero_smul,zero_add]
    change formPf Z/formPf B=_
    rw [formPf_hermitian hZ,det]
  rw [l,q,←sub_nonneg]
  have frac : (mixed G H/G.determinant)^2-4*(H.determinant/G.determinant)=
      ((mixed G H)^2-4*G.determinant*H.determinant)/G.determinant^2 := by field_simp [dp.ne']
  rw [frac]
  exact div_nonneg (hermitian_discriminant G H pd) (sq_nonneg _)

theorem quadratic_le_hessianEnergy (P : BackgroundScale) {f : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) (y : Resolved) :
    2*|mongeDensity P f 0 y|≤hessianEnergy P f y := by
  unfold hessianEnergy
  rcases le_total 0 (mongeDensity P f 0 y) with h|h
  · rw [abs_of_nonneg h]; linarith only [linear_discriminant P hf y]
  · rw [abs_of_nonpos h]; linarith only [sq_nonneg (mongeLinear P f y)]

theorem mongeLinear_combine (P : BackgroundScale) {f g : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) g)
    (s t : ℝ) (y : Resolved) :
    mongeLinear P (fun z => s*f z+t*g z) y=s*mongeLinear P f y+t*mongeLinear P g y := by
  unfold mongeLinear
  rw [monge_two_potentials P hf hg 1,monge_two_potentials P hf hg 0]
  unfold mongeLinear; ring

/-- A free positive scaling in the polarization will allow optimization
*after* integrating. This avoids any choice of moving unitary frames. -/
theorem quadratic_difference_energy (P : BackgroundScale) {f g : Resolved → ℝ}
    (hf : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) f) (hg : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) g)
    {t : ℝ} (ht : t≠0) (y : Resolved) :
    let a := t+t⁻¹
    let b := t-t⁻¹
    8*|mongeDensity P f 0 y-mongeDensity P g 0 y|≤
      hessianEnergy P (fun z => a*f z+b*g z) y+hessianEnergy P (fun z => b*f z+a*g z) y := by
  let a := t+t⁻¹
  let b := t-t⁻¹
  let plus (z : Resolved) := a*f z+b*g z
  let minus (z : Resolved) := b*f z+a*g z
  have sm (u v : ℝ) : ContMDiff realModel 𝓘(ℝ,ℝ) (⊤:ℕ∞) (fun z => u*f z+v*g z) :=
    ((show ContDiff ℝ (⊤:ℕ∞) (fun z : ℝ => u*z) by fun_prop).contMDiff.comp hf).add
      ((show ContDiff ℝ (⊤:ℕ∞) (fun z : ℝ => v*z) by fun_prop).contMDiff.comp hg)
  have de : mongeDensity P plus 0 y-mongeDensity P minus 0 y=4*(mongeDensity P f 0 y-mongeDensity P g 0 y) := by
    rw [show plus=(fun z => a*f z+b*g z) from rfl,show minus=(fun z => b*f z+a*g z) from rfl,
      monge_two_potentials P hf hg,monge_two_potentials P hf hg]
    dsimp only [a,b]; field_simp [ht]; ring
  have bound := abs_sub (mongeDensity P plus 0 y) (mongeDensity P minus 0 y)
  rw [de,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at bound
  have A := quadratic_le_hessianEnergy P (sm a b) y
  have B := quadratic_le_hessianEnergy P (sm b a) y
  change 2*|mongeDensity P plus 0 y|≤hessianEnergy P plus y at A
  change 2*|mongeDensity P minus 0 y|≤hessianEnergy P minus y at B
  change 8*|mongeDensity P f 0 y-mongeDensity P g 0 y|≤hessianEnergy P plus y+hessianEnergy P minus y
  linarith only [bound,A,B]

end Ricci5.Kummer.Forms
