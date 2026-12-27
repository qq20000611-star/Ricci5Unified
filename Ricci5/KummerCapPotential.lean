import Ricci5.KummerLeviCalculus
import Ricci5.KummerFlatMetricComparison
import Ricci5.KummerPotentialProfile
import Ricci5.KummerCapBackground

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On each exceptional chart one potential works through the whole zero
section. Its actual Levi form gives the interpolated Hermitian metric. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer.CapMetric
open CanonicalForm Radial LineJet

def fibreSquare (p : C2) := Complex.normSq p.2 * (weight p.1)^2
def fibreSlope (p v : C2) := normSlope p.2 v.2*(weight p.1)^2+
  2*Complex.normSq p.2*weight p.1*normSlope p.1 v.1
def fibreSecond (p v : C2) := 2*Complex.normSq v.2*(weight p.1)^2+
  4*normSlope p.2 v.2*weight p.1*normSlope p.1 v.1+
  Complex.normSq p.2*(2*normSlope p.1 v.1^2+4*weight p.1*Complex.normSq v.1)

theorem fibreSquare_nonneg (p : C2) : 0≤fibreSquare p :=
  mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)

private theorem weight_line_jet (p v : C2) :
    HasJet (fun t : ℝ => weight (p+t • v).1) 0 (normSlope p.1 v.1) (2*Complex.normSq v.1) := by
  have h (t : ℝ) : (t • v).1=t • v.1 := rfl
  simpa only [weight,normLine,Prod.fst_add,h,zero_add] using (constant 1 0).add (normLine_jet p.1 v.1)

private theorem fibre_line_jet (p v : C2) :
    HasJet (fun t : ℝ => fibreSquare (p+t • v)) 0 (fibreSlope p v) (fibreSecond p v) := by
  have h := weight_line_jet p v
  have hh := (normLine_jet p.2 v.2).mul (h.mul h)
  convert hh using 1
  · funext t; simp only [fibreSquare,pow_two]; rfl
  · simp [fibreSlope,normLine]; ring
  · simp [fibreSecond,normLine]; ring

private theorem sum_normSlope_sq (z v : ℂ) :
    normSlope z v^2+normSlope z (Complex.I*v)^2=4*Complex.normSq z*Complex.normSq v := by
  simp [normSlope,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

private theorem sum_fibreSlope_sq (p v : C2) :
    fibreSlope p v^2+fibreSlope p (Complex.I • v)^2=4*fibreSquare p*Complex.normSq (vertical p v) := by
  simp [fibreSlope,fibreSquare,vertical,coefficient,normSlope,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,smul_eq_mul]
  ring

private theorem sum_fibreSecond (p v : C2) :
    fibreSecond p v+fibreSecond p (Complex.I • v)=4*Complex.normSq (vertical p v)+
      8*Complex.normSq p.2*Complex.normSq v.1 := by
  simp [fibreSecond,vertical,coefficient,normSlope,weight,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,smul_eq_mul]
  ring

def capPotential (a S : ℝ) (p : C2) := a^2*Real.log (weight p.1)+boltPrimitive a S (fibreSquare p)

theorem capPotential_smooth {a S : ℝ} (ha : 0<a) (hS : 0<S) :
    ContDiff ℝ (⊤ : ℕ∞) (capPotential a S) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hi : -(a^4)<fibreSquare p := (neg_lt_zero.mpr (pow_pos ha _)).trans_le (fibreSquare_nonneg p)
  have hf : ContDiff ℝ (⊤ : ℕ∞) fibreSquare := by unfold fibreSquare; fun_prop
  exact (contDiffAt_const.mul ((weight_smooth.contDiffAt.comp p contDiffAt_fst).log (weight_pos p.1).ne')).add
    ((boltPrimitive_smooth ha hS hi).comp p hf.contDiffAt)

private def potentialSecond (a S : ℝ) (p v : C2) :=
  a^2*((-((weight p.1)^2)⁻¹)*normSlope p.1 v.1^2+(weight p.1)⁻¹*(2*Complex.normSq v.1))+
  deriv (boltSlope a S) (fibreSquare p)*fibreSlope p v^2+boltSlope a S (fibreSquare p)*fibreSecond p v

private theorem potential_second {a S : ℝ} (ha : 0<a) (hS : 0<S) (p v : C2) :
    deriv (deriv fun t : ℝ => capPotential a S (p+t • v)) 0=potentialSecond a S p v := by
  let f := fun t : ℝ => fibreSquare (p+t • v)
  have hf : f 0=fibreSquare p := by simp [f]
  have hi : -(a^4)<fibreSquare p := (neg_lt_zero.mpr (pow_pos ha _)).trans_le (fibreSquare_nonneg p)
  have hp : HasJet (boltPrimitive a S) (f 0) (boltSlope a S (fibreSquare p))
      (deriv (boltSlope a S) (fibreSquare p)) := by
    rw [hf]
    exact ⟨boltSlope a S,Eventually.of_forall (boltPrimitive_deriv ha hS),rfl,
      ((boltSlope_smooth ha hS hi).differentiableAt (by simp)).hasDerivAt⟩
  have hw := weight_line_jet p v
  have hw₀ : 0<weight (p+(0:ℝ) • v).1 := weight_pos _
  have hlog := (logarithm hw₀).comp (f:=fun t : ℝ => weight (p+t • v).1) hw
  have hj := (((constant (a^2) 0).mul hlog).add (hp.comp (f:=f) (fibre_line_jet p v))).second
  change deriv (deriv fun t : ℝ => capPotential a S (p+t • v)) 0=_ at hj
  rw [hj]
  simp [potentialSecond]
  ring

theorem capPotential_levi {a S : ℝ} (ha : 0<a) (hS : 0<S) (p v : C2) :
    lineLevi (capPotential a S) p v=backgroundEnergy a S p v := by
  rw [lineLevi,potential_second ha hS,potential_second ha hS]
  have hw := (weight_pos p.1).ne'
  have hi : -(a^4)<fibreSquare p := (neg_lt_zero.mpr (pow_pos ha _)).trans_le (fibreSquare_nonneg p)
  have hx : (radiusSq p)^2=fibreSquare p := radiusSq_square p
  have hs : Real.sqrt (fibreSquare p)=radiusSq p := hx ▸ Real.sqrt_sq (radiusSq_nonneg p)
  have hq : rootMomentum a S (fibreSquare p)=capQ a S p := hx ▸ rootMomentum_on_sq a S _ (radiusSq_nonneg p)
  have h₁ := boltSlope_identity (S:=S) ha hi
  have h₂ := boltSlope_derivative_identity ha hS (fibreSquare_nonneg p)
  rw [hq] at h₁
  rw [hs,hq] at h₂
  change _=capD a S p/(4*capQ a S p) at h₂
  have hn : Complex.normSq ((Complex.I • v).1)=Complex.normSq v.1 := by simp [smul_eq_mul,Complex.normSq_mul]
  have hz : normSlope p.1 v.1^2+normSlope p.1 (Complex.I • v).1^2=4*Complex.normSq p.1*Complex.normSq v.1 :=
    sum_normSlope_sq _ _
  have hk : (1/weight p.1-Complex.normSq p.1/(weight p.1)^2)=1/(weight p.1)^2 := by
    field_simp [hw]; simp [weight]
  unfold potentialSecond backgroundEnergy energy
  rw [hn,←h₂,←h₁]
  have hs₁ := sum_fibreSlope_sq p v
  have hs₂ := sum_fibreSecond p v
  have hn' : fibreSquare p/(weight p.1)^2=Complex.normSq p.2 := by
    unfold fibreSquare; field_simp [hw]
  linear_combination (norm := ring_nf)
    -(a^2/(4*(weight p.1)^2))*hz + deriv (boltSlope a S) (fibreSquare p)/4*hs₁ +
    boltSlope a S (fibreSquare p)/4*hs₂ + a^2*Complex.normSq v.1*hk -
    2*boltSlope a S (fibreSquare p)*Complex.normSq v.1*hn'

theorem flatPotential_levi (p v : C2) : lineLevi flatNorm p v=flatNorm v := by
  have h (u : C2) := ((normLine_jet p.1 u.1).add (normLine_jet p.2 u.2)).second
  change ∀ u : C2, deriv (deriv fun t : ℝ => flatNorm (p+t • u)) 0=_ at h
  rw [lineLevi,h,h]
  simp [flatNorm,smul_eq_mul,Complex.normSq_mul]
  ring

/-- Levi form of the squared fibre norm on the full exceptional bundle. -/
theorem fibreSquare_levi (p v : C2) :
    lineLevi fibreSquare p v = Complex.normSq (vertical p v)+2*Complex.normSq p.2*Complex.normSq v.1 := by
  rw [lineLevi,(fibre_line_jet p v).second,(fibre_line_jet p (Complex.I • v)).second,
    sum_fibreSecond]
  ring

/-- Levi form of an affine Fubini–Study potential plus a function of the
squared fibre norm. This includes the scale derivative on the zero section. -/
theorem logWeight_profile_levi (p v : C2) {j : ℝ → ℝ} {b c : ℝ} (jet : HasJet j (fibreSquare p) b c) :
    lineLevi (fun q => Real.log (weight q.1)+j (fibreSquare q)) p v=
      Complex.normSq v.1/(weight p.1)^2+(c*fibreSquare p+b)*Complex.normSq (vertical p v)+
      2*b*Complex.normSq p.2*Complex.normSq v.1 := by
  have jet2 (u : C2) : deriv (deriv fun t : ℝ =>
      Real.log (weight (p+t • u).1)+j (fibreSquare (p+t • u))) 0=
      (-(weight p.1^2)⁻¹*normSlope p.1 u.1^2+(weight p.1)⁻¹*(2*Complex.normSq u.1))+
        (c*fibreSlope p u^2+b*fibreSecond p u) := by
    let F := fun t : ℝ => fibreSquare (p+t • u)
    let W := fun t : ℝ => weight (p+t • u).1
    have hF : HasJet j (F 0) b c := by simpa [F] using jet
    have hw : 0<W 0 := weight_pos _
    simpa [W,F] using (((logarithm hw).comp (f:=W) (weight_line_jet p u)).add
      (hF.comp (f:=F) (fibre_line_jet p u))).second
  rw [lineLevi,jet2,jet2]
  have hn : Complex.normSq ((Complex.I • v).1)=Complex.normSq v.1 := by simp [smul_eq_mul,Complex.normSq_mul]
  rw [hn]
  have hz : normSlope p.1 v.1^2+normSlope p.1 (Complex.I • v).1^2=4*Complex.normSq p.1*Complex.normSq v.1 :=
    sum_normSlope_sq _ _
  have hk : 1/weight p.1-Complex.normSq p.1/(weight p.1)^2=1/(weight p.1)^2 := by
    field_simp [(weight_pos p.1).ne']; simp [weight]
  linear_combination (norm := ring_nf) -(1/(4*(weight p.1)^2))*hz+c/4*(sum_fibreSlope_sq p v)+
    b/4*(sum_fibreSecond p v)+Complex.normSq v.1*hk

end Ricci5.Kummer.CapMetric

