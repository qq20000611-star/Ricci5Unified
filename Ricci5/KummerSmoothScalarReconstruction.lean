import Ricci5.KummerGlobalAreaPartner
import Ricci5.KummerGlobalScalarGradient
import Ricci5.KummerRadialCurlCharts

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Smooth global reconstruction from two scalar potentials. In a bolt chart
the second term carries the coefficient of the holomorphic area form. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric FibreWeight Concentration Wirtinger

private theorem coordinate_partner_smooth (P : BackgroundScale) (i : ChartIndex)
    {u : C2 → C2} {z : C2} (hu : ContDiffAt ℝ (⊤ : ℕ∞) u z) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p => partnerCoords P i p (u p)) z := by
  have sm (j l : Fin 2) := (smooth (chartInverse P i j l)).contDiffAt (x:=z)
  have r (j : Fin 2) : ContDiffAt ℝ (⊤ : ℕ∞) (fun p =>
      (chartInverse P i 0 j).val p*(u p).1+(chartInverse P i 1 j).val p*(u p).2) z :=
    ((sm 0 j).mul hu.fst).add ((sm 1 j).mul hu.snd)
  have c (j : Fin 2) := Complex.conjCLE.contDiff.contDiffAt.comp z (r j)
  exact (contDiffAt_const.mul (c 1)).prodMk (contDiffAt_const.mul (c 0))

private theorem active_partner_smooth (P : BackgroundScale) {u : OneForm} (hu : SmoothInCharts u)
    {y : Resolved} (F : SurfaceFrame y) (h : y∈F.index.active P.S) :
    ContDiffAt ℝ (⊤ : ℕ∞) (representative (areaPartner P u) F.index) F.parameter.val := by
  rcases F with ⟨i,p,rfl⟩
  letI : Nonempty i.domain := ⟨p⟩
  change ContDiffAt ℝ (⊤ : ℕ∞) (representative (areaPartner P u) i) p.val
  have ht : p.val∈i.chart.target := i.chart_target.symm ▸ p.property
  have hy : i.chart.symm p.val∈i.active P.S := by rw [i.chart_symm_param]; exact h
  have near := (i.chart.symm.continuousAt ht).preimage_mem_nhds ((i.active_open P.S).mem_nhds hy)
  apply (coordinate_partner_smooth P i ((hu i).contDiffAt (i.domain_open.mem_nhds p.property))).congr_of_eventuallyEq
  filter_upwards [near,i.domain_open.mem_nhds p.property] with x hx hd
  let q : i.domain := ⟨x,hd⟩
  change i.chart.symm q.val∈i.active P.S at hx
  rw [i.chart_symm_param] at hx
  rw [representative_at (areaPartner P u) i q,representative_at u i q]
  exact areaPartner_in_frame (i.atParam q) P hx u

theorem areaPartner_smooth (P : BackgroundScale) {u : OneForm} (hu : SmoothInCharts u) :
    SmoothInCharts (areaPartner P u) := by
  intro i x hx
  let F := i.atParam ⟨x,hx⟩
  let G := P.frame (i.param ⟨x,hx⟩)
  exact (RadialHodge.chart_regularity_transfer _ F G
    (active_partner_smooth P hu G (P.frame_active _))).contDiffWithinAt

def reconstruction (P : BackgroundScale) {f g : Resolved → ℂ} (hf : ScalarSmooth f) (hg : ScalarSmooth g) :
    smoothFields := smoothGradient P hf + ⟨areaPartner P (scalarGradient P g),areaPartner_smooth P (scalarGradient_smooth P hg)⟩

theorem reconstruction_coefficients (P : BackgroundScale) {f g : Resolved → ℂ}
    (hf : ScalarSmooth f) (hg : ScalarSmooth g) {y : Resolved} (F : SurfaceFrame y) (h : y∈F.index.active P.S) :
    let v := holPart (fderiv ℝ (chartValue F.index f) F.parameter.val)
    let w := holPart (fderiv ℝ (chartValue F.index g) F.parameter.val)
    chartCoeffs F ((reconstruction P hf hg).val y)=v+partnerCoords P F.index F.parameter w := by
  change chartCoeffs F (scalarGradient P f y)+chartCoeffs F (areaPartner P (scalarGradient P g) y)=_
  rw [scalarGradient_coeffs P hf F,areaPartner_in_frame F P h (scalarGradient P g),scalarGradient_coeffs P hg F]

end Ricci5.Kummer.Variational
