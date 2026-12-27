import Ricci5.KummerCapSectionExtension
import Ricci5.KummerCompactHodgeFlux
import Ricci5.KummerRadialIntegration

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Necessary and sufficient conditions for four radial shell data to be
the uncancelled Hodge rows of a smooth compact K3 covector vanishing
near the exceptional spheres and on the prescribed exterior. -/
noncomputable section
open Set Filter Topology Function MeasureTheory
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric FibreWeight HodgeAffine Wirtinger ChartCompactness Annular Concentration Radial

local notation "ν₄" => (Measure.addHaar : Measure C2)

def VanishingMoments (P : BackgroundScale) (g : Fin 4 → ShellDatum P.S) : Prop :=
  curlMoment P (g 0)=0 ∧ curlMoment P (g 1)=0 ∧ sourceMoment P (g 2).val=0 ∧ sourceMoment P (g 3).val=0

private theorem gauge_zero (P : BackgroundScale) (d : ShellDatum P.S)
    (h : (∫ p, density P.a P.S (flatNorm p)*d.val (flatNorm p) ∂ν₄)=0) :
    sourceMoment P d.val=0 := by
  let f (x:ℝ) := density P.a P.S x*d.val x
  have zz := (polar_shell_zero_iff P.hS f (fun x hx => by simp [f,d.core x hx])
    (fun x hx => by simp [f,d.outside x hx])).mp h
  calc
    sourceMoment P d.val = ∫ x in P.S..2*P.S, 2*(x*f x) :=
      intervalIntegral.integral_congr (fun x _ => by dsimp [f]; ring)
    _ = 0 := by rw [intervalIntegral.integral_const_mul,zz,mul_zero]

theorem lift_moments_necessary (P : BackgroundScale) (g : Fin 4 → ShellDatum P.S) {w : C2 → C2}
    (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (h₀ : w =ᶠ[𝓝 0] 0)
    (hr : ∀ p : C2, p≠0 → hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ w p)=shellValues g (flatNorm p)) :
    VanishingMoments P g := by
  obtain ⟨⟨ci,cz⟩,⟨gi,gz⟩⟩ := compact_row_integrals P hw hc h₀
  let C (p:C2) := (shellValues g (flatNorm p)).1
  let G (p:C2) := (density P.a P.S (flatNorm p):ℂ)*(shellValues g (flatNorm p)).2
  have nz : ∀ᵐ p ∂ν₄, p≠(0:C2) := by simp [ae_iff]
  have ce : (fun p => (hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ w p)).1) =ᵐ[ν₄] C :=
    nz.mono fun p hp => congrArg Prod.fst (hr p hp)
  have ge : (fun p => (density P.a P.S (flatNorm p):ℂ)*(hodgeRows (physicalInverse P.a P.S p)
      (fderiv ℝ w p)).2) =ᵐ[ν₄] G := nz.mono fun p hp => by simp [G,hr p hp]
  have zi : (∫ p, C p ∂ν₄)=0 := (integral_congr_ae ce.symm).trans cz
  have zj : (∫ p, G p ∂ν₄)=0 := (integral_congr_ae ge.symm).trans gz
  have c₀ := (integral_re (ci.congr ce)).trans (congrArg Complex.re zi)
  have c₁ := (integral_im (ci.congr ce)).trans (congrArg Complex.im zi)
  have g₀ := (integral_re (gi.congr ge)).trans (congrArg Complex.re zj)
  have g₁ := (integral_im (gi.congr ge)).trans (congrArg Complex.im zj)
  have czero (d : ShellDatum P.S) := (polar_shell_zero_iff P.hS d.val d.core d.outside).mp
  exact ⟨czero _ (by simpa [C,shellValues,Complex.mul_re] using c₀),
    czero _ (by simpa [C,shellValues,Complex.mul_im] using c₁),
    gauge_zero P _ (by simpa [G,shellValues,Complex.mul_re] using g₀),
    gauge_zero P _ (by simpa [G,shellValues,Complex.mul_im] using g₁)⟩

theorem radial_solvability_iff (P : BackgroundScale) {B : ℝ}
    (hsep : 2*P.S≤B) (hf : 2*B<(coreRadius/2)^2) (g : Fin 4 → ShellDatum P.S) :
    (∃ u : OneForm, SolvesRows P B u (shellValues g)) ↔ VanishingMoments P g := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨smooth,support,core⟩ := hu.compact_extension hf (0:Tip)
    exact lift_moments_necessary P g smooth support core
      (fun _ hp => SolvesRows.extension_rows P g hu hsep hf 0 hp)
  rintro ⟨a,b,c,d⟩
  exact solve_zero_moments P hsep hf g a b c d

end Ricci5.Kummer.RadialHodge
