import Ricci5.KummerBiholomorph
import Ricci5.KummerCapCoframe
import Ricci5.KummerRadialEstimates
import Mathlib.Analysis.InnerProductSpace.Calculus

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The interpolated Hermitian tensor in both exceptional charts. Its real
smooth coefficients extend to the exceptional curve, where the tangential part
is a² times the Fubini–Study coefficient. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer.CapMetric
open CanonicalForm MetricRigidity Radial

def capQ (a S : ℝ) (p : C2) := momentum a S (radiusSq p)
def capD (a S : ℝ) (p : C2) := density a S (radiusSq p)
def backgroundMatrix (a S : ℝ) (p : C2) := matrix (capQ a S p) (capD a S p) p
def backgroundEnergy (a S : ℝ) (p v : C2) := energy (capQ a S p) (capD a S p) p v

theorem radiusSq_nonneg (p : C2) : 0≤radiusSq p := mul_nonneg (norm_nonneg _) (weight_pos _).le
theorem radiusSq_pos {p : C2} (hp : p.2≠0) : 0<radiusSq p := mul_pos (norm_pos_iff.mpr hp) (weight_pos _)
theorem radiusSq_square (p : C2) : radiusSq p^2=Complex.normSq p.2*(weight p.1)^2 := by
  rw [radiusSq,mul_pow,Complex.normSq_eq_norm_sq]

theorem bolt_values (a : ℝ) {S : ℝ} (hS : 0<S) (s : ℂ) :
    capQ a S (s,0)=a^2 ∧ capD a S (s,0)=1 := by
  have hz : radiusSq (s,0)=0 := by simp [radiusSq]
  rw [capQ,capD,hz,(inner_model a hS hS).1,(inner_model a hS hS).2]
  simp [show a^4=(a^2)^2 by ring,Real.sqrt_sq (sq_nonneg a)]

theorem capQ_pos {a S : ℝ} (ha : 0<a) (hS : 0<S) (p : C2) : 0<capQ a S p := by
  rcases p with ⟨s,k⟩
  by_cases h : k=0
  · subst k; rw [(bolt_values a hS s).1]; positivity
  · exact momentum_pos _ _ (radiusSq_pos h)

theorem capD_pos {a S M : ℝ} (hS : 0<S) (hm : 0≤M) (hb : ∀ u, |deriv cutoff u|≤M)
    (hscale : a^4*M<2*S^2) (p : C2) : 0<capD a S p := by
  rcases p with ⟨s,k⟩
  by_cases h : k=0
  · subst k; rw [(bolt_values a hS s).2]; norm_num
  · exact density_positive hS hm hb hscale (radiusSq_pos h)

theorem background_determinant {a S : ℝ} (ha : 0<a) (hS : 0<S) (p : C2) :
    (backgroundMatrix a S p).determinant=capD a S p/4 :=
  determinant_matrix (capQ_pos ha hS p).ne' _ p

theorem background_positive {a S M : ℝ} (ha : 0<a) (hS : 0<S) (hm : 0≤M) (hb : ∀ u, |deriv cutoff u|≤M)
    (hscale : a^4*M<2*S^2) (p : C2) : (backgroundMatrix a S p).positive :=
  positive_matrix (capQ_pos ha hS p) (capD_pos hS hm hb hscale p) p

theorem exceptional_matrix (a : ℝ) {S : ℝ} (hS : 0<S) (s : ℂ) :
    backgroundMatrix a S (s,0)=⟨a^2/(weight s)^2,(1/(4*a^2))*(weight s)^2,0⟩ := by
  rw [backgroundMatrix,(bolt_values a hS s).1,(bolt_values a hS s).2,bolt_matrix]

theorem background_change (a S : ℝ) {p : C2} (hp : p.1≠0) (v : C2) :
    backgroundEnergy a S (affineChange p) (fderiv ℂ affineChange p v)=backgroundEnergy a S p v := by
  unfold backgroundEnergy capQ capD
  rw [radiusSq_change hp,energy_change _ _ hp]

/-- Applies the metric compatibility to points of the actual exceptional atlas. -/
theorem actual_metric_overlap (a S : ℝ) (b : Tip) {y : Resolved} (hn : y∈chartSet b false) (hs : y∈chartSet b true) (v : C2) :
    backgroundEnergy a S (coordinates b true y) (fderiv ℂ affineChange (coordinates b false y) v)=
      backgroundEnergy a S (coordinates b false y) v := by
  rw [show coordinates b true y=affineChange (coordinates b false y) from chart_transition b y hn hs]
  exact background_change a S (overlap_slope_ne_zero b hn hs) v

@[fun_prop] theorem normSq_smooth : ContDiff ℝ (⊤ : ℕ∞) Complex.normSq := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => Complex.normSq z)
  simp_rw [Complex.normSq_eq_norm_sq]
  exact contDiff_norm_sq ℂ

@[fun_prop] theorem weight_smooth : ContDiff ℝ (⊤ : ℕ∞) weight := contDiff_const.add normSq_smooth

theorem radiusSq_continuous : Continuous radiusSq := continuous_snd.norm.mul (weight_smooth.continuous.comp continuous_fst)
theorem radiusSq_smoothAt {p : C2} (hp : p.2≠0) : ContDiffAt ℝ (⊤ : ℕ∞) radiusSq p :=
  (contDiffAt_snd.norm ℝ hp).mul ((weight_smooth.comp contDiff_fst).contDiffAt)

private theorem inner_near_bolt {p : C2} (hp : p.2=0) {S : ℝ} (hS : 0<S) :
    ∀ᶠ x in 𝓝 p, radiusSq x<S :=
  (isOpen_lt radiusSq_continuous continuous_const).mem_nhds (by simpa [radiusSq,hp] using hS)

theorem capQ_smooth {a S : ℝ} (ha : 0<a) (hS : 0<S) : ContDiff ℝ (⊤ : ℕ∞) (capQ a S) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.2=0
  · have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : C2 => Real.sqrt (Complex.normSq x.2*(weight x.1)^2+a^4)) p := by
      apply ContDiffAt.sqrt
      · exact ((normSq_smooth.comp contDiff_snd).contDiffAt.mul ((weight_smooth.comp contDiff_fst).contDiffAt.pow 2)).add contDiffAt_const
      · simp [hp,ha.ne']
    apply h.congr_of_eventuallyEq
    filter_upwards [inner_near_bolt hp hS] with x hx
    rw [capQ,(inner_model a hS hx).1,radiusSq_square]
  · have r := radiusSq_smoothAt hp
    apply ContDiffAt.sqrt
    · exact (r.pow 2).add (contDiffAt_const.mul (cutoff_smooth.contDiffAt.comp p (r.div_const S)))
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (radiusSq_pos hp)) (mul_nonneg (by positivity) (cutoff_nonneg _))).ne'

theorem capD_smooth (a : ℝ) {S : ℝ} (hS : 0<S) : ContDiff ℝ (⊤ : ℕ∞) (capD a S) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p.2=0
  · apply (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq
    exact (inner_near_bolt hp hS).mono fun _ hx => (inner_model a hS hx).2
  · have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv cutoff) := ContDiff.deriv' (by simpa using cutoff_smooth)
    have r := radiusSq_smoothAt hp
    apply contDiffAt_const.add
    apply ContDiffAt.mul
    · exact contDiffAt_const.div (contDiffAt_const.mul r) (mul_ne_zero (by positivity) (radiusSq_pos hp).ne')
    · exact hd.contDiffAt.comp p (r.div_const S)

end Ricci5.Kummer.CapMetric
