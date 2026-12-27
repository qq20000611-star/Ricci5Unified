import Ricci5.KummerA5Family

/-! # A real Fourier family at arbitrary positive heat speed -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def multiplier (p : Params) (l : ℕ) (t : ℝ) :=
  Real.exp ((-(l:ℝ)^2 * p.a) * (t-p.T))

theorem multiplier_pos (p : Params) (l : ℕ) (t : ℝ) : 0 < multiplier p l t := Real.exp_pos _
@[simp] theorem multiplier_final (p : Params) (l : ℕ) : multiplier p l p.T = 1 := by
  simp [multiplier]

def tone (p : Params) (l : ℕ) (φ : ℝ) : Chain := fun j u =>
  multiplier p l u.1 * (l:ℝ)^j * Real.cos ((l:ℝ)*u.2 + φ + (j:ℝ)*(Real.pi/2))

theorem tone_smooth (p : Params) (l : ℕ) (φ : ℝ) : SmoothHeat p (tone p l φ) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j t x
    have d := ((((hasDerivAt_id' x).const_mul (l:ℝ)).add_const φ).add_const
      ((j:ℝ)*(Real.pi/2))).cos.const_mul (multiplier p l t * (l:ℝ)^j)
    refine d.congr_deriv ?_
    simp only [tone,Nat.cast_succ,add_mul,one_mul,←add_assoc,Real.cos_add_pi_div_two,pow_succ]
    ring
  · intro j t x
    have d := (((((hasDerivAt_id' t).sub_const p.T).const_mul (-(l:ℝ)^2*p.a)).exp).mul_const
      ((l:ℝ)^j)).mul_const (Real.cos ((l:ℝ)*x+φ+(j:ℝ)*(Real.pi/2)))
    refine d.congr_deriv ?_
    simp only [tone,multiplier,Nat.cast_add,Nat.cast_ofNat,add_mul,
      show (2:ℝ)*(Real.pi/2) = Real.pi by ring,←add_assoc,Real.cos_add_pi,pow_add]
    ring
  intro j; unfold tone multiplier; fun_prop

theorem tone_periodic (p : Params) (l : ℕ) (φ : ℝ) (j : ℕ) :
    periodic p (tone p l φ j) := by
  intro t _ x
  have z : (l:ℝ)*(x+2*Real.pi)+φ+(j:ℝ)*(Real.pi/2) =
      (l:ℝ)*x+φ+(j:ℝ)*(Real.pi/2)+l*(2*Real.pi) := by ring
  simp only [tone,z,Real.cos_add_nat_mul_two_pi]

def tones (p : Params) (b : Pattern) (i : Fin (p.k+1)) :=
  tone p (b.freq i) (b.phase i)

def fourier (p : Params) (b : Pattern) : Coeff p →ₗ[ℝ] Chain := combine (tones p b)

theorem fourier_smooth (p : Params) (b : Pattern) (v : Coeff p) :
    SmoothHeat p (fourier p b v) := SmoothHeat.sum (fun _ => tone_smooth _ _ _) _

theorem fourier_periodic (p : Params) (b : Pattern) (v : Coeff p) (j : ℕ) :
    periodic p (fourier p b v j) := by
  intro t h x
  simp only [fourier,combine_apply,tones,tone_periodic p _ _ j t h x]

theorem fourier_sym (p : Params) (b : Pattern) (v : Coeff p) :
    b.Sym p (fourier p b v 0) := by
  intro w u _
  cases b with
  | one => exact (w rfl).elim
  | pair z hz =>
    simp [fourier,combine_apply,tones,tone,Pattern.phase,flip,mul_neg]

theorem fourier_trace (p : Params) (b : Pattern) (v : Coeff p) (t : ℝ) :
    (fun x => fourier p b v 0 (t,x)) =
      synth p b (fun i => v i * multiplier p (b.freq i) t) := by
  ext x
  simp [synth,fourier,combine_apply,tones,tone,Pattern.mode,mul_assoc]

theorem fourier_final (p : Params) (b : Pattern) (v : Coeff p) :
    (fun x => fourier p b v 0 (p.T,x)) = synth p b v := by
  simp [fourier_trace]

theorem fourier_initial (p : Params) (b : Pattern) (v : Coeff p) :
    Initial p b (bundle p (fourier p b v)) := ⟨_,(fourier_trace p b v p.t₀).symm⟩

theorem fourier_forward (p : Params) (b : Pattern) (v : Coeff p) :
    Forward p (bundle p (fourier p b v)) :=
  ⟨(fourier_smooth p b v).classical,fourier_periodic _ _ _ _,
    ((fourier_smooth p b v).continuous 0).continuousOn⟩

theorem Initial.admits {p : Params} {b : Pattern} {U : Jet} (a : Initial p b U) :
    ∃ v : Coeff p, ∀ x, U .v (p.t₀,x) = fourier p b v 0 (p.t₀,x) := by
  obtain ⟨y,e⟩ := a
  refine ⟨fun i => y i / multiplier p (b.freq i) p.t₀,?_⟩
  have h := fourier_trace p b (fun i => y i / multiplier p (b.freq i) p.t₀) p.t₀
  simp_rw [div_mul_cancel₀ _ (multiplier_pos _ _ _).ne'] at h
  exact fun x => congrFun (h.trans e).symm x

end Ricci5.Kummer.Terminal
