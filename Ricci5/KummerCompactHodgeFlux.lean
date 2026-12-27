import Ricci5.KummerAnnularFluxObstruction

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Integral compatibility for both complex rows of the actual cap
operator. The correcting covector may have arbitrary angular dependence. -/
noncomputable section
open Set Filter Topology Function MeasureTheory
namespace Ricci5.Kummer.RadialHodge
open CanonicalForm CapMetric HodgeAffine Wirtinger ChartCompactness Annular Concentration Radial

local notation "ν₄" => (Measure.addHaar : Measure C2)

private theorem hol_integral {w : C2 → C2} (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w)
    (i j : Fin 2) :
    let A := fun p => wirtingerJet false i j (fderiv ℝ w p)
    Integrable A ν₄ ∧ (∫ p, A p ∂ν₄)=0 := by
  let g (p:C2) := star (component (w p) j)
  have gc : ContDiff ℝ 1 g := by
    fin_cases j
    · exact Complex.conjCLE.contDiff.comp hw.fst
    · exact Complex.conjCLE.contDiff.comp hw.snd
  have gs : HasCompactSupport g := by
    rw [hasCompactSupport_iff_eventuallyEq] at hc ⊢
    exact hc.mono fun p hp => by change w p=0 at hp; fin_cases j <;> simp [g,hp,component]
  have eqn : (fun p => wirtingerJet false i j (fderiv ℝ w p))=
      fun p => star (bar i g p) := funext fun p => hol_from_bar (hw.differentiable (by simp) p) i j
  dsimp only
  rw [eqn]
  exact ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_bar gc gs i),
    (integral_conj (f:=bar i g)).trans (by rw [integral_bar_zero gc gs i]; simp)⟩

theorem compact_row_integrals (P : BackgroundScale) {w : C2 → C2} (hw : ContDiff ℝ 1 w)
    (hc : HasCompactSupport w) (h₀ : w =ᶠ[𝓝 0] 0) :
    let H := fun p => hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ w p)
    let C := fun p => (H p).1
    let G := fun p => (density P.a P.S (flatNorm p):ℂ)*(H p).2
    (Integrable C ν₄ ∧ (∫ p, C p ∂ν₄)=0) ∧ (Integrable G ν₄ ∧ (∫ p, G p ∂ν₄)=0) := by
  obtain ⟨ai,az⟩ := hol_integral hw hc 0 1
  obtain ⟨bi,bz⟩ := hol_integral hw hc 1 0
  constructor
  · exact ⟨ai.sub bi,(integral_sub ai bi).trans (by rw [az,bz,sub_zero])⟩
  let q := flux P.a P.S w
  let L := fun (p:C2) => bar 0 (q 0) p+bar 1 (q 1) p
  have reg (i : Fin 2) := flux_regular P hw hc h₀ i
  have a := integrable_bar (reg 0).1 (reg 0).2 0
  have b := integrable_bar (reg 1).1 (reg 1).2 1
  have z : (∫ p, L p ∂ν₄)=0 := (integral_add a b).trans
    (by rw [integral_bar_zero (reg 0).1 (reg 0).2,integral_bar_zero (reg 1).1 (reg 1).2,add_zero])
  have nz : ∀ᵐ p ∂ν₄, p≠(0:C2) := by simp [ae_iff]
  have eqn := nz.mono fun p hp => flux_identity (w:=w) P.hS (flatNorm_positive hp)
    (density_positive P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small (flatNorm_positive hp)).ne'
    (hw.differentiable (by simp) p)
  simp only [Fin.sum_univ_two] at eqn
  have same : L =ᵐ[ν₄] (fun p => (density P.a P.S (flatNorm p):ℂ)*
      (hodgeRows (physicalInverse P.a P.S p) (fderiv ℝ w p)).2) := eqn
  exact ⟨(a.add b).congr same,(integral_congr_ae same.symm).trans z⟩

end Ricci5.Kummer.RadialHodge
