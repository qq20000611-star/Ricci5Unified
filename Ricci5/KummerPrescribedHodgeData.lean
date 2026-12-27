import Ricci5.KummerGlobalRadialCorrection

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A smooth annular scalar source is prescribed before solving. Its
signed radial moment gives the compensator in a second shell. Complex
multiplication selects the gauge and self-dual rows of the real system. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric FibreWeight HodgeAffine Wirtinger ChartCompactness Annular Concentration Radial

theorem complex_representative (c : ℂ) (u : OneForm) (i : ChartIndex) (z : C2) :
    representative (c • u) i z=c • representative u i z := by
  classical
  by_cases hz : z∈i.domain
  · simp [representative,hz,chartCoeffs,FibreWeight.coefficients]
  · simp [representative,hz]

theorem complex_lift (c : ℂ) (u : OneForm) (b : Tip) (s : Bool) (p : C2) :
    inLift (c • u) b s p=c • inLift u b s p := by
  simp [inLift,complex_representative,FibreWeight.coefficients,covMap,mul_add,← mul_assoc]

theorem mul_rows (c : ℂ) (A : Fin 2 → Fin 2 → ℂ) (D : C2 →L[ℝ] C2) :
    hodgeRows A (c • D)=c • hodgeRows A D := by
  have e (v : C2) (i : Fin 2) : component (c • v) i=c*component v i := by fin_cases i <;> rfl
  have j (b : Bool) (i k : Fin 2) : wirtingerJet b i k (c • D)=c*wirtingerJet b i k D := by
    simp only [wirtingerJet,ContinuousLinearMap.smul_apply,e]; ring
  apply Prod.ext <;> simp only [hodgeRows,j,Fin.sum_univ_two,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

def compensatedSource (P : BackgroundScale) (B : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  g x+sourceMoment P g*deriv cutoff (x/B)/(2*B*x*density P.a P.S x)

theorem compensated_inside (P : BackgroundScale) {B x : ℝ} (hB : 0<B) (hx : x<B) (g : ℝ → ℝ) :
    compensatedSource P B g x=g x := by simp [compensatedSource,deriv_cutoff_inner ((div_lt_one hB).mpr hx)]

theorem compensated_of_zero_moment (P : BackgroundScale) (B : ℝ) {g : ℝ → ℝ} (hm : sourceMoment P g=0) :
    compensatedSource P B g=g := by funext x; simp [compensatedSource,hm]

/-- A global section with the specified rows. Its exterior vanishing and
vanishing on the exceptional curves hold on neighborhoods. -/
theorem solve_prescribed (P : BackgroundScale) {B : ℝ} (hsep : 2*P.S≤B) (hfit : 2*B<(coreRadius/2)^2)
    (c : ℂ) (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hcore : ∀ x≤P.S, g x=0) (hout : ∀ x, 2*P.S≤x → g x=0) :
    ∃ u : OneForm, SmoothInCharts u ∧ (∀ y∈exterior B, u y=0) ∧
      (∀ (b : Tip) (s : Bool) (q : affineDomain), radiusSq q.val<P.S → u (chartParam b s q)=0) ∧
      ∀ (b : Tip) (s : Bool) (p : C2), lead s p≠0 → 0<flatNorm p → flatNorm p<coreRadius^2 →
        hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ (inLift u b s) p)=
          (0,c*(compensatedSource P B g (flatNorm p):ℂ)) := by
  let U := fluxFor P hsep g hg hcore hout
  let v := correction P B U
  have smooth := correction_smooth P U hfit
  refine ⟨c • v,?_,?_,?_,?_⟩
  · intro i
    simp only [show representative (c • v) i=(fun z => c • representative v i z) from
      funext (complex_representative c v i)]
    let L : C2 →L[ℝ] C2 := ContinuousLinearMap.lsmul ℝ ℂ c
    exact L.contDiff.contDiffOn.comp (smooth i) (fun _ _ => mem_univ _)
  · intro y hy
    change c • correction P B U y=0
    rw [correction_exterior P U hfit hy]
    apply ContinuousLinearMap.ext
    intro w
    exact mul_zero c
  · intro b s q h
    have z := correction_core P U hfit b s q h
    change c • correction P B U (chartParam b s q)=0
    rw [z]
    apply ContinuousLinearMap.ext
    intro w
    exact mul_zero c
  · intro b s p hl hp hb
    have hv : DifferentiableAt ℝ (inLift v b s) p := (smooth.lift b s hl hb).differentiableAt (by simp)
    rw [show inLift (c • v) b s=c • inLift v b s from funext (complex_lift c v b s),
      (hv.hasFDerivAt.const_smul c).fderiv,mul_rows]
    change c • (hodgeRows _ (fderiv ℝ (inLift (correction P B U) b s) p))=_
    rw [physical_correction P U hfit b s hl hp hb]
    have ej := (prescribed_derivative P hsep g hg hcore hout (flatNorm p)).deriv
    have hd := (density_positive P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small hp).ne'
    have hB := (lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ)<2) P.hS) hsep).ne'
    have e : deriv U.val (flatNorm p)/(2*flatNorm p*density P.a P.S (flatNorm p))=
        compensatedSource P B g (flatNorm p) := by
      rw [show deriv U.val _=_ from ej]
      unfold compensatedSource
      field_simp [hp.ne',hd,hB]
    rw [e]
    simp

open Forms.Gram PeriodFrame
def wedgeDatum (P : BackgroundScale) (v : Period) (i j : Fin 3) (x : ℝ) :=
  tracefree (normalized (raw (density P.a P.S x) v)) i j

theorem wedge_data_regular (P : BackgroundScale) {v : Period} (hv : 0<magnitude v) (i j : Fin 3) :
    let g := wedgeDatum P v i j
    ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x≤P.S, g x=0) ∧ (∀ x, 2*P.S≤x → g x=0) := by
  let g := fun x => tracefree (normalized (raw (density P.a P.S x) v)) i j
  have eqn (x : ℝ) := source_entry (density P.a P.S x) hv i j
  have m : ContDiff ℝ (⊤ : ℕ∞) g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have d := (density_smooth P.a P.hS).contDiffAt (x:=x)
    have pos : 0<density P.a P.S x := by
      by_cases h : 0<x
      · exact density_positive P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small h
      rw [density_one_inner P.hS ((le_of_not_gt h).trans P.hS.le)]
      norm_num
    simp only [g,eqn]
    exact ((d.rpow_const_of_ne pos.ne').mul (d.sub contDiffAt_const)).mul contDiffAt_const
  have lo (x:ℝ) (hx:x≤P.S) : g x=0 := by simp [g,eqn,density_one_inner P.hS hx]
  have hi (x:ℝ) (hx:2*P.S≤x) : g x=0 := by simp [g,eqn,density_one_outer P.hS hx]
  exact ⟨m,lo,hi⟩

/-- For each fixed period direction, a prescribed entry of the actual
normalized wedge defect agrees with the imaginary Hodge row throughout
the original shell. The real (codifferential) row is zero everywhere
on punctured cap lifts. -/
theorem solve_wedge_entry (P : BackgroundScale) {B : ℝ} (hsep : 2*P.S<B) (hfit : 2*B<(coreRadius/2)^2)
    {v : Period} (hv : 0<magnitude v) (i j : Fin 3) :
    let g := fun x => tracefree (normalized (raw (density P.a P.S x) v)) i j
    ∃ u : OneForm, SmoothInCharts u ∧ (∀ y∈exterior B, u y=0) ∧
      (∀ (b : Tip) (s : Bool) (q : affineDomain), radiusSq q.val<P.S → u (chartParam b s q)=0) ∧
      ∀ (b : Tip) (s : Bool) (p : C2), lead s p≠0 → 0<flatNorm p → flatNorm p<coreRadius^2 →
        codifferential P.a P.S (inLift u b s) p=0 ∧
        hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ (inLift u b s) p)=
          (0,Complex.I*(compensatedSource P B g (flatNorm p):ℂ)) ∧
        (flatNorm p<B → (hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ (inLift u b s) p)).2.im=g (flatNorm p)) := by
  dsimp only
  let g := fun x => tracefree (normalized (raw (density P.a P.S x) v)) i j
  obtain ⟨m,lo,hi⟩ := wedge_data_regular P hv i j
  obtain ⟨u,hu,hout,hbolt,hrows⟩ := solve_prescribed P hsep.le hfit Complex.I g m lo hi
  refine ⟨u,hu,hout,hbolt,fun b s p hl hp hb => ?_⟩
  have h := hrows b s p hl hp hb
  have hd := (density_positive P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small hp).ne'
  have hz := codifferential_eq (w:=inLift u b s) P.hS hp hd ((hu.lift b s hl hb).differentiableAt (by simp))
  rw [h] at hz
  refine ⟨by simpa [Complex.mul_re] using hz,h,fun small => ?_⟩
  rw [h,compensated_inside P (lt_trans (mul_pos (by norm_num) P.hS) hsep) small g]
  simp [g]

end Ricci5.Kummer.RadialHodge
