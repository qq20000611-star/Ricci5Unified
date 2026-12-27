import Ricci5.KummerConeMaximum
import Ricci5.KummerCapPotential

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A smooth strictly subharmonic exhaustion for the uncut Eguchi–Hanson
metric. The complex trace is taken in two orthogonal affine directions
of the actual Hermitian coframe, including on the exceptional sphere. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.EHMaximum
open CanonicalForm CapMetric

def Q (a : ℝ) (p : C2) : ℝ := Real.sqrt (a^4+fibreSquare p)

theorem Q_pos {a : ℝ} (ha : 0<a) (p : C2) : 0<Q a p :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (pow_pos ha _) (fibreSquare_nonneg p))

def horizontal (p : C2) : C2 := (1,-coefficient p/(CapMetric.weight p.1 : ℂ))
def alongFibre : C2 := (0,1)

theorem vertical_horizontal (p : C2) : vertical p (horizontal p)=0 := by
  have hw : (CapMetric.weight p.1 : ℂ)≠0 := by exact_mod_cast (weight_pos p.1).ne'
  simp only [vertical,horizontal,mul_one]
  field_simp [hw]; ring

theorem vertical_fibre (p : C2) : vertical p alongFibre=(CapMetric.weight p.1 : ℂ) := by
  simp [vertical,alongFibre]

theorem orthogonal_energy (a : ℝ) (p : C2) (z w : ℂ) :
    energy (Q a p) 1 p (z • horizontal p+w • alongFibre)=
      Q a p/(CapMetric.weight p.1)^2*Complex.normSq z + (CapMetric.weight p.1)^2/(4*Q a p)*Complex.normSq w := by
  have he : vertical p (z • horizontal p+w • alongFibre)=w*(CapMetric.weight p.1 : ℂ) := by
    have hh := vertical_horizontal p
    unfold vertical at hh ⊢
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    change _*(z*(horizontal p).2+w*1)+_*(z*(horizontal p).1+w*0)=_
    linear_combination z*hh
  rw [energy,he,Complex.normSq_mul,Complex.normSq_ofReal]
  change Q a p/(CapMetric.weight p.1)^2*Complex.normSq (z*1+w*0)+_=_
  simp only [mul_one,mul_zero,add_zero]
  ring

/-- Four times the complex trace in the displayed orthogonal frame. -/
def lap (a : ℝ) (f : C2 → ℝ) (p : C2) : ℝ :=
  4*((CapMetric.weight p.1)^2/Q a p*lineLevi f p (horizontal p)+
    (4*Q a p)/(CapMetric.weight p.1)^2*lineLevi f p alongFibre)

theorem fibreSquare_change {p : C2} (hp : p.1≠0) : fibreSquare (affineChange p)=fibreSquare p :=
  (radiusSq_square _).symm.trans ((congrArg (fun x : ℝ => x^2) (radiusSq_change hp)).trans (radiusSq_square _))

theorem fibreSquare_smooth : ContDiff ℝ 2 fibreSquare := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fibreSquare :=
    (normSq_smooth.comp contDiff_snd).mul ((weight_smooth.comp contDiff_fst).pow 2)
  exact h.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))

theorem lap_fibreSquare (a : ℝ) (p : C2) :
    lap a fibreSquare p=16*Q a p+8*fibreSquare p/Q a p := by
  rw [lap,fibreSquare_levi,fibreSquare_levi,vertical_horizontal,vertical_fibre]
  simp only [horizontal,alongFibre,map_zero,map_one,mul_zero,add_zero,zero_add,mul_one,
    Complex.normSq_ofReal,fibreSquare]
  by_cases hQ : Q a p=0
  · simp [hQ]
  · field_simp [(weight_pos p.1).ne',hQ]; ring

theorem lap_fibreSquare_pos {a : ℝ} (ha : 0<a) (p : C2) : 0<lap a fibreSquare p := by
  rw [lap_fibreSquare]
  have := Q_pos ha p
  have := fibreSquare_nonneg p
  positivity

private theorem smooth_line_jet {f : C2 → ℝ} (hf : ContDiff ℝ 2 f) (p v : C2) :
    let g := fun t : ℝ => f (p+t • v)
    LineJet.HasJet g 0 (deriv g 0) (deriv (deriv g) 0) := by
  let g := fun t : ℝ => f (p+t • v)
  have hg : ContDiff ℝ 2 g := hf.comp (by fun_prop)
  have hd : ContDiff ℝ 1 (deriv g) := hg.deriv'
  exact ⟨deriv g,Eventually.of_forall (fun t => (hg.differentiable (by norm_num) t).hasDerivAt),
    rfl,(hd.differentiable (by norm_num) 0).hasDerivAt⟩

private theorem levi_add_barrier {f : C2 → ℝ} (hf : ContDiff ℝ 2 f) (η : ℝ) (p v : C2) :
    lineLevi (fun x => f x+η*fibreSquare x) p v =
      lineLevi f p v+η*lineLevi fibreSquare p v := by
  have he (u : C2) := ((smooth_line_jet hf p u).add
    ((LineJet.constant η 0).mul (smooth_line_jet fibreSquare_smooth p u))).second
  unfold lineLevi
  rw [he v,he (Complex.I • v)]
  ring

theorem lap_add_barrier {f : C2 → ℝ} (hf : ContDiff ℝ 2 f) (η a : ℝ) (p : C2) :
    lap a (fun x => f x+η*fibreSquare x) p=lap a f p+η*lap a fibreSquare p := by
  simp only [lap,levi_add_barrier hf]; ring

theorem lap_nonpos_at_max {a : ℝ} (ha : 0<a) {f : C2 → ℝ} {p : C2}
    (hf : ContinuousAt f p) (hm : IsLocalMax f p) : lap a f p≤0 := by
  have hv (v : C2) : deriv (deriv fun t : ℝ => f (p+t • v)) 0≤0 := by
    let l := fun t : ℝ => p+t • v
    have hl : Continuous l := by dsimp [l]; fun_prop
    have he : l 0=p := by simp [l]
    apply FlatCone.line_second_nonpos
    · exact (he.symm ▸ hm : IsLocalMax f (l 0)).comp_continuous hl.continuousAt
    · exact (he.symm ▸ hf : ContinuousAt f (l 0)).comp hl.continuousAt
  have hL (v : C2) : lineLevi f p v≤0 := div_nonpos_of_nonpos_of_nonneg
    (add_nonpos (hv v) (hv (Complex.I • v))) (by norm_num)
  have hQ := Q_pos ha p
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hL _))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hL _)))

/-- Real linearity of the EH Laplacian on twice differentiable functions. -/
theorem lap_add_scaled {f g : C2 → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c a : ℝ) (p : C2) :
    lap a (fun y => f y + c*g y) p = lap a f p + c*lap a g p := by
  have hlev (v : C2) : lineLevi (fun x => f x+c*g x) p v =
      lineLevi f p v+c*lineLevi g p v := by
    have he (u : C2) := ((smooth_line_jet hf p u).add
      ((LineJet.constant c 0).mul (smooth_line_jet hg p u))).second
    unfold lineLevi
    rw [he v, he (Complex.I • v)]
    ring
  simp only [lap,hlev]
  ring

end Ricci5.Kummer.EHMaximum
