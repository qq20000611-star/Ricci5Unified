import Ricci5.KummerConeTriple

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The actual transition-annulus background tends to the flat metric
in relative coordinates. The error is R^28 for cap size R^8, with smooth
coefficients all the way to the zero value of the amplitude. -/
noncomputable section
open Set Metric Topology Filter
namespace Ricci5.Kummer.AnnularMetric
open CanonicalForm CapMetric Radial

abbrev V := C2 × C2
def q (t b : ℝ) := Real.sqrt (b^2+t*cutoff b)
def d (t b : ℝ) := 1+t/(2*b)*deriv cutoff b

theorem q_pos {t b : ℝ} (ht : 0≤t) (hb : 0<b) : 0<q t b :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (mul_nonneg ht (cutoff_nonneg b)))

theorem q_diff {t b : ℝ} (ht : 0≤t) (hb : 0<b) : q t b-b=t*cutoff b/(q t b+b) := by
  apply (eq_div_iff (add_pos (q_pos ht hb) hb).ne').mpr
  have H : (q t b)^2=b^2+t*cutoff b := Real.sq_sqrt (by nlinarith [mul_nonneg ht (cutoff_nonneg b),sq_nonneg b])
  nlinarith

theorem profiles_rescale {R : ℝ} (hR : 0<R) (b : ℝ) :
    momentum (R^8) (R^2) (R^2*b)=R^2*q (R^28) b ∧ density (R^8) (R^2) (R^2*b)=d (R^28) b := by
  have e : R^2*b/R^2=b := by field_simp
  constructor
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).mp
    change (momentum (R^8) (R^2) (R^2*b))^2=(R^2*q (R^28) b)^2
    rw [momentum_sq,e,mul_pow (R^2) (q _ _) 2,q,Real.sq_sqrt (add_nonneg (sq_nonneg b) (mul_nonneg (by positivity) (cutoff_nonneg b)))]
    ring
  · by_cases hb : b=0
    · simp [hb,d,density]
    · rw [density,e,d]; field_simp

def profile (w : ℝ × V) : ℝ :=
  let b:=flatNorm w.2.1
  let Q:=q w.1 b
  cutoff b/((Q+b)*b^2)*Complex.normSq (area w.2.1 w.2.2)+
    (deriv cutoff b/2-cutoff b/(Q+b))/(b*Q)*Complex.normSq (radialLinear w.2.1 w.2.2)

def defect (R : ℝ) (z : V) :=
  flatEnergy (momentum (R^8) (R^2) (flatNorm (R • z.1))) (density (R^8) (R^2) (flatNorm (R • z.1)))
    (R • z.1) z.2-flatNorm z.2

private theorem scale_flat (R : ℝ) (z v : C2) : flatNorm (R • z)=R^2*flatNorm z ∧
    area (R • z) v=R • area z v ∧ radialLinear (R • z) v=R • radialLinear z v := by
  simp only [flatNorm,area,radialLinear,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,
    Complex.normSq_ofReal,star_mul,Complex.star_def,map_mul,Complex.conj_ofReal]
  constructor
  · ring
  constructor <;> ring

theorem factor {R : ℝ} (hR : 0<R) {z : V} (hb : 0<flatNorm z.1) :
    defect R z=R^28*profile (R^28,z) := by
  let b:=flatNorm z.1
  let Q:=q (R^28) b
  let A:=Complex.normSq (area z.1 z.2)
  let B:=Complex.normSq (radialLinear z.1 z.2)
  have hQ : 0<Q := q_pos (by positivity) hb
  have hb0 : b≠0 := hb.ne'
  have hQ0 : Q≠0 := hQ.ne'
  have hsum : Q+b≠0 := (add_pos hQ hb).ne'
  have dQ : Q-b=R^28*cutoff b/(Q+b) := q_diff (by positivity) hb
  obtain ⟨hh,ha,hl⟩ := scale_flat R z.1 z.2
  obtain ⟨hq,hd⟩ := profiles_rescale hR b
  rw [defect,hh,hq,hd,flatEnergy,hh,ha,hl]
  simp only [Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal]
  have he : flatNorm z.2=(A+B)/b := by
    apply (eq_div_iff hb.ne').mpr
    exact (mul_comm _ _).trans (flat_lagrange_identity z.1 z.2).symm
  rw [he]
  change R^2*Q/(R^2*b)^2*(R*R*A)+(1+R^28/(2*b)*deriv cutoff b)/(R^2*Q)*(R*R*B)-(A+B)/b =
    R^28*(cutoff b/((Q+b)*b^2)*A+(deriv cutoff b/2-cutoff b/(Q+b))/(b*Q)*B)
  have ha' : Q/b^2-1/b=R^28*(cutoff b/((Q+b)*b^2)) := by
    calc
      _ = (Q-b)/b^2 := by field_simp
      _ = _ := by rw [dQ]; field_simp [hb0,hsum,hQ0]
  have hb' : (1+R^28/(2*b)*deriv cutoff b)/Q-1/b=
      R^28*((deriv cutoff b/2-cutoff b/(Q+b))/(b*Q)) := by
    calc
      _ = (R^28*(deriv cutoff b/2)-(Q-b))/(b*Q) := by field_simp [hb0,hQ0]; ring
      _ = _ := by rw [dQ]; ring
  calc
    _ = (Q/b^2-1/b)*A+((1+R^28/(2*b)*deriv cutoff b)/Q-1/b)*B := by
      field_simp [hR.ne',hb0,hQ0]; ring
    _ = _ := by rw [ha',hb']; ring

theorem profile_smooth {w : ℝ × V} (ht : 0≤w.1) (hb : 0<flatNorm w.2.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) profile w := by
  let b (z : ℝ × V) := flatNorm z.2.1
  have hs : ContDiff ℝ (⊤ : ℕ∞) b := by unfold b flatNorm; fun_prop
  have hcount := cutoff_smooth
  have hdr : ContDiff ℝ (⊤ : ℕ∞) (deriv cutoff) := ContDiff.deriv' (by simpa using cutoff_smooth)
  have hc : ContDiff ℝ (⊤ : ℕ∞) (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  have HQ : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × V => q z.1 (b z)) w := by
    unfold q
    exact ((hs.contDiffAt.pow 2).add (contDiffAt_fst.mul ((hcount.comp hs).contDiffAt))).sqrt
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (mul_nonneg ht (cutoff_nonneg _))).ne'
  have H := q_pos ht hb
  have H1 := (mul_pos (add_pos H hb) (sq_pos_of_pos hb)).ne'
  have H2 := (mul_pos hb H).ne'
  have H3 := (add_pos H hb).ne'
  change ContDiffAt ℝ _ (fun z : ℝ × V =>
    cutoff (b z)/((q z.1 (b z)+b z)*(b z)^2)*Complex.normSq (area z.2.1 z.2.2)+
    (deriv cutoff (b z)/2-cutoff (b z)/(q z.1 (b z)+b z))/(b z*q z.1 (b z))*Complex.normSq (radialLinear z.2.1 z.2.2)) w
  unfold area radialLinear
  fun_prop (disch := first | exact H1 | exact H2 | exact H3)

/-- Uniform bounds on all mixed derivatives of the factored profile. -/
theorem profile_bounds {K : Set V} (hK : IsCompact K) (haway : ∀ z∈K, 0<flatNorm z.1) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t∈Icc (0:ℝ) 1, ∀ z∈K, ‖iteratedFDeriv ℝ n profile (t,z)‖≤C := by
  have hc : ContinuousOn (fun w => ‖iteratedFDeriv ℝ n profile w‖) (Icc (0:ℝ) 1 ×ˢ K) := by
    intro w hw
    exact ((profile_smooth hw.1.1 (haway _ hw.2)).differentiableAt_iteratedFDeriv
      (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n))).continuousAt.norm.continuousWithinAt
  obtain ⟨C,H⟩ := (isCompact_Icc.prod hK).bddAbove_image hc
  exact ⟨max 0 C,le_max_left _ _,fun _ ht _ hz => (H (mem_image_of_mem _ ⟨ht,hz⟩)).trans (le_max_right _ _)⟩

theorem cap_defect (P : BackgroundScale) {R : ℝ} (hR : 0<R) (ha : P.a=R^8) (hS : P.S=R^2)
    (s : Bool) (z v : C2) (hz : 0<flatNorm z) (hn : lead s (R • z)≠0) :
    backgroundEnergy P.a P.S (encodeFlat s (R • z)) (fderiv ℂ (encodeFlat s) (R • z) v)-flatNorm v =
      R^28*profile (R^28,(z,v)) := by
  rw [Forms.encode_energy P s hn,Forms.coneEnergy,ha,hS]
  exact factor (z:=(z,v)) hR hz

end Ricci5.Kummer.AnnularMetric
