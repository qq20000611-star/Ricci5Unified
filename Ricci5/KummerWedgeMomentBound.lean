import Ricci5.KummerAnnularFluxObstruction
import Ricci5.KummerRadialSolvability
import Ricci5.KummerRadialEstimates

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform size of the compensator for the prescribed normalized wedge
source. Its moment is controlled by the exact, cutoff-independent
Kummer volume defect even as the original shell shrinks. -/
noncomputable section
open Set MeasureTheory
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm Radial Forms.Gram PeriodFrame

private def profile (P : BackgroundScale) (x : ℝ) :=
  (density P.a P.S x)^(-(1/3):ℝ)*(density P.a P.S x-1)

private theorem pos (P : BackgroundScale) (x : ℝ) : 0<density P.a P.S x := by
  by_cases h : 0<x
  · exact density_positive P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small h
  rw [density_one_inner P.hS ((le_of_not_gt h).trans P.hS.le)]
  norm_num

private theorem profile_cont (P : BackgroundScale) : Continuous (profile P) :=
  ((density_smooth _ P.hS).continuous.rpow_const (fun x => Or.inl (pos P x).ne')).mul
    ((density_smooth _ P.hS).continuous.sub continuous_const)

private theorem density_le_one (P : BackgroundScale) {x : ℝ} (xp : 0<x) : density P.a P.S x≤1 := by
  change 1+_≤1
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by norm_num) P.hS.le) xp.le)) cutoff_antitone.deriv_nonpos)

private theorem profile_moment (P : BackgroundScale) :
    -(P.a^4)≤sourceMoment P (profile P) ∧ sourceMoment P (profile P)≤0 := by
  let d := density P.a P.S
  let h (x:ℝ) := 2*x*d x*profile P x
  let l (x:ℝ) := 2*(x*(d x-1))
  have dc : Continuous d := (density_smooth _ P.hS).continuous
  have hc : Continuous h := ((continuous_const.mul continuous_id).mul dc).mul (profile_cont P)
  have lc : Continuous l := continuous_const.mul (continuous_id.mul (dc.sub continuous_const))
  have leS : P.S≤2*P.S := by linarith [P.hS]
  have il : (∫ x in P.S..2*P.S, l x)= -(P.a^4) := by
    unfold l d
    rw [intervalIntegral.integral_const_mul,integrated_defect P.a P.hS]
    ring
  have pt (x:ℝ) (hx:x∈Icc P.S (2*P.S)) : l x≤h x ∧ h x≤0 := by
    have xp := P.hS.trans_le hx.1
    have dp : 0<d x := pos P x
    have cap : d x≤1 := density_le_one P xp
    have powle := Real.rpow_le_one dp.le cap (by norm_num : 0≤(2/3:ℝ))
    have de : d x*(d x)^(-(1/3):ℝ)=(d x)^(2/3:ℝ) := by
      conv_lhs => arg 1; rw [←Real.rpow_one (d x)]
      rw [←Real.rpow_add dp]
      norm_num
    have formula : h x=l x*(d x)^(2/3:ℝ) := by
      change 2*x*d x*((d x)^(-(1/3):ℝ)*(d x-1))=_
      rw [←de]
      dsimp [l]
      ring
    have sl : l x≤0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos xp.le (sub_nonpos.mpr cap))
    rw [formula]
    constructor
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos sl (sub_nonpos.mpr powle)]
    · exact mul_nonpos_of_nonpos_of_nonneg sl (Real.rpow_nonneg dp.le _)
  constructor
  · rw [←il]
    exact intervalIntegral.integral_mono_on leS (lc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      (fun x hx => (pt x hx).1)
  · change (∫ x in P.S..2*P.S, h x)≤0
    simpa using intervalIntegral.integral_mono_on (μ:=volume) (g:=fun _ => (0:ℝ)) leS (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun x hx => (pt x hx).2)

def wedgeCoefficient (v : Period) (i j : Fin 3) := unitCoord v i*unitCoord v j-if i=j then 1/3 else 0

private theorem profile_moment_neg (P : BackgroundScale) : sourceMoment P (profile P)<0 := by
  let h (x:ℝ) := 2*x*density P.a P.S x*profile P x
  have c : Continuous h := ((continuous_const.mul continuous_id).mul (density_smooth _ P.hS).continuous).mul (profile_cont P)
  have sign (x:ℝ) (hx:P.S≤x) : 0<2*x*density P.a P.S x*(density P.a P.S x)^(-(1/3):ℝ) :=
    mul_pos (mul_pos (mul_pos (by norm_num) (P.hS.trans_le hx)) (pos P x)) (Real.rpow_pos_of_pos (pos P x) _)
  have form (x:ℝ) : h x=(2*x*density P.a P.S x*(density P.a P.S x)^(-(1/3):ℝ))*(density P.a P.S x-1) := by
    dsimp [h,profile]; ring
  obtain ⟨v,hv,drop⟩ := radial_density_drops P.ha P.hS
  have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (g:=fun _ => (0:ℝ))
    (show P.S<2*P.S by linarith [P.hS]) c.continuousOn continuousOn_const
    (fun x hx => (form x).trans_le (mul_nonpos_of_nonneg_of_nonpos (sign x hx.1.le).le
      (sub_nonpos.mpr (density_le_one P (P.hS.trans hx.1)))))
    ⟨v,hv,(form v).trans_lt (mul_neg_of_pos_of_neg (sign v hv.1) (sub_neg.mpr drop))⟩
  simpa only [intervalIntegral.integral_zero] using! lt

private theorem factored_moment (P : BackgroundScale) {v : Period} (hv : 0<magnitude v) (i j : Fin 3) : sourceMoment P (wedgeDatum P v i j)=sourceMoment P (profile P)*wedgeCoefficient v i j := by
  unfold sourceMoment
  rw [←intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x _
  change 2*x*density P.a P.S x*wedgeDatum P v i j x=(2*x*density P.a P.S x*profile P x)*wedgeCoefficient v i j
  simp only [wedgeDatum,source_entry _ hv,profile,wedgeCoefficient]
  ring

theorem wedge_moment_zero_iff (P : BackgroundScale) {v : Period} (hv : 0<magnitude v) (i j : Fin 3) :
    sourceMoment P (wedgeDatum P v i j)=0 ↔ wedgeCoefficient v i j=0 := by
  rw [factored_moment P hv i j]
  simp [(profile_moment_neg P).ne]

theorem wedge_moment_bound (P : BackgroundScale) {v : Period} (hv : 0<magnitude v) (i j : Fin 3) :
    |sourceMoment P (wedgeDatum P v i j)|≤P.a^4*|wedgeCoefficient v i j| := by
  have e := factored_moment P hv i j
  obtain ⟨lo,hi⟩ := profile_moment P
  rw [e,abs_mul,abs_of_nonpos hi]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem fixed_shell_bound (P : BackgroundScale) {v : Period} (hv : 0<magnitude v) (i j : Fin 3)
    {B x : ℝ} (hsep : 2*P.S≤B) (hx : B≤x) :
    |compensatedSource P B (wedgeDatum P v i j) x|≤
      P.a^4*|wedgeCoefficient v i j| *cutoffDerivativeBound/(2*B^2) := by
  have hB := (mul_pos (by norm_num : (0:ℝ)<2) P.hS).trans_le hsep
  have xp := hB.trans_le hx
  have de := density_one_outer (a:=P.a) P.hS (hsep.trans hx)
  have zero : wedgeDatum P v i j x=0 := by rw [wedgeDatum,source_entry _ hv,de]; simp
  rw [compensatedSource,zero,zero_add,de,mul_one,abs_div,abs_mul,abs_of_pos (by positivity : 0<2*B*x)]
  calc
    _ ≤ (P.a^4*|wedgeCoefficient v i j| *cutoffDerivativeBound)/(2*B*x) :=
      div_le_div_of_nonneg_right (mul_le_mul (wedge_moment_bound P hv i j)
        (cutoffDerivativeBound_spec.2 _) (abs_nonneg _) (by positivity)) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by positivity) cutoffDerivativeBound_spec.1)
      (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hx hB.le])

/-- Keeping the other three real rows zero, the unmodified wedge entry
is realizable with the prescribed support exactly for a vanishing angular coefficient. -/
theorem raw_wedge_solvable_iff (P : BackgroundScale) {B : ℝ} (hsep : 2*P.S≤B)
    (hf : 2*B<(coreRadius/2)^2) {v : Period} (hv : 0<magnitude v) (i j : Fin 3) :
    (∃ u : FibreWeight.OneForm, SolvesRows P B u (fun x => (0,Complex.I*(wedgeDatum P v i j x:ℂ)))) ↔
      wedgeCoefficient v i j=0 := by
  let z : ShellDatum P.S := ⟨fun _ => 0,contDiff_const,fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨sm,lo,hi⟩ := wedge_data_regular P hv i j
  let d : ShellDatum P.S := ⟨wedgeDatum P v i j,sm,lo,hi⟩
  let g : Fin 4 → ShellDatum P.S := ![z,z,z,d]
  have tar : shellValues g=(fun x => (0,Complex.I*(wedgeDatum P v i j x:ℂ))) := by
    funext x; simp [shellValues,g,d,z]
  rw [←tar,radial_solvability_iff P hsep hf g,←wedge_moment_zero_iff P hv i j]
  simp [VanishingMoments,g,z,d,curlMoment,sourceMoment]

theorem exists_obstructed_wedge_entry (P : BackgroundScale) {B : ℝ} (hsep : 2*P.S≤B)
    (hf : 2*B<(coreRadius/2)^2) {v : Period} (hv : 0<magnitude v) :
    ∃ i j : Fin 3, ¬ ∃ u : FibreWeight.OneForm,
      SolvesRows P B u (fun x => (0,Complex.I*(wedgeDatum P v i j x:ℂ))) := by
  have someEntry : ∃ i j : Fin 3, wedgeCoefficient v i j≠0 := by
    by_contra! zero
    have a := zero 0 0
    have b := zero 1 1
    have c := zero 0 1
    simp [wedgeCoefficient] at a b c
    rcases c with c | c
    · rw [c] at a; norm_num at a
    · rw [c] at b; norm_num at b
  obtain ⟨i,j,h⟩ := someEntry
  exact ⟨i,j,fun sol => h ((raw_wedge_solvable_iff P hsep hf hv i j).mp sol)⟩

/-- The correction has a fixed smooth radial shape for every prescribed
gauge datum once the supporting shells are separated. -/
theorem compensator_as_density (P : BackgroundScale) {B : ℝ} (hsep : 2*P.S<B) (g : ℝ → ℝ) :
    (fun x => compensatedSource P B g x-g x) = fun x => sourceMoment P g*(density 1 B x-1) := by
  have hB := (mul_pos (by norm_num : (0:ℝ)<2) P.hS).trans hsep
  funext x
  by_cases hx : 2*P.S≤x
  · rw [compensatedSource,add_sub_cancel_left,density_one_outer (a:=P.a) P.hS hx,mul_one]
    simp only [density,one_pow,add_sub_cancel_left,div_eq_mul_inv]
    ring
  have inner := deriv_cutoff_inner ((div_lt_one hB).mpr ((lt_of_not_ge hx).trans hsep))
  simp [compensatedSource,density,inner]

/-- Every derivative in the squared radius of the added outer source is
uniform as the inner cap shrinks. The same constant works for all outer
shells after the stated scaling. -/
theorem fixed_shell_derivatives (k : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ (P : BackgroundScale)
    {B : ℝ}, 2*P.S<B → ∀ {v : Period}, 0<magnitude v → ∀ (i j : Fin 3) (x : ℝ),
    B^k*|iteratedDeriv k (fun t => compensatedSource P B (wedgeDatum P v i j) t-wedgeDatum P v i j t) x|≤
      P.a^4*|wedgeCoefficient v i j|/B^2*C := by
  obtain ⟨C,hC,est⟩ := uniform_scaled_derivatives k
  refine ⟨C,hC,fun P B hsep v hv i j x => ?_⟩
  have hB := (mul_pos (by norm_num : (0:ℝ)<2) P.hS).trans hsep
  have reg : ContDiff ℝ k (fun t => density 1 B t-1) :=
    ((density_smooth 1 hB).sub contDiff_const).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [compensator_as_density P hsep,iteratedDeriv_const_mul _ reg.contDiffAt,abs_mul]
  calc
    _ = |sourceMoment P (wedgeDatum P v i j)| *(B^k*|iteratedDeriv k (fun t => density 1 B t-1) x|) := by ring
    _ ≤ (P.a^4*|wedgeCoefficient v i j|)*(1^4/B^2*C) :=
      mul_le_mul (wedge_moment_bound P hv i j) (est 1 B x hB) (by positivity) (by positivity)
    _ = _ := by ring

end Ricci5.Kummer.RadialHodge
