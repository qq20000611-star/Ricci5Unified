import Ricci5.KummerTestHolder
import Ricci5.KummerCapFields

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Recover Hölder regularity of the physical cap covector at every
interior point of a core test, including points on the exceptional curve. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.RealGeometry.Localize
open CanonicalForm CapMetric FibreWeight HodgeAffine Schauder ChartCompactness
open Concentration Concentration.Physical

private theorem centered_location (p : C2) (x : E) :
    centeredCoordinates p (CenteredCap.location p x) = x := by
  rw [centeredCoordinates,CenteredCap.location,CenteredCap.point,add_sub_cancel_left,
    CenteredCap.back_tangent]
  have e : ComplexChart.physical x = ((x 0:ℂ)+Complex.I*(x 1:ℂ),
      ((x 2:ℂ)+Complex.I*(x 3:ℂ))+((x 2:ℂ)+Complex.I*(x 3:ℂ))) := rfl
  rw [e]
  funext j
  fin_cases j <;> simp [unphysical,Complex.mul_re,Complex.mul_im]

theorem core_rep_holder {P : BackgroundScale} {u : OneForm} {ν α F h : ℝ}
    {x : E} {b : Tip} {i : Bool} {p : C2}
    (ha : 0 < α) (_hb : α < 1) (src : SourceCharts P ν α u F)
    (hh : 0 < h) (h1 : h ≤ 1) (ad : Admissible P h (.core b i p)) (hx : x ∈ ball (0:E) h) :
    UniformHolderNear α (fun _ => representative u (.cap b i))
      (CapHodgeScale.linear P.a (CenteredCap.location p x)) := by
  let L := CapHodgeScale.linear P.a⁻¹
  have left (v : C2) : L (CapHodgeScale.linear P.a v) = v := by
    refine Prod.ext rfl ?_
    change (P.a⁻¹ ^ 2 : ℝ) • ((P.a ^ 2 : ℝ) • v.2) = v.2
    rw [inv_pow,inv_smul_smul₀ (pow_ne_zero 2 P.ha.ne')]
  have right (v : C2) : CapHodgeScale.linear P.a (L v) = v := by
    refine Prod.ext rfl ?_
    change (P.a ^ 2 : ℝ) • ((P.a⁻¹ ^ 2 : ℝ) • v.2) = v.2
    rw [inv_pow,smul_inv_smul₀ (pow_ne_zero 2 P.ha.ne')]
  let φ := centeredCoordinates p ∘ L
  have smooth : ContDiff ℝ 1 φ := (centered_coordinates_smooth p).comp L.contDiff
  have e : φ (CapHodgeScale.linear P.a (CenteredCap.location p x)) = x := by
    simp only [φ,comp_apply,left,centered_location]
  have t := test_holder src hh h1 ad hx
  rw [← e] at t
  have w := (t.precomp ha.le smooth.contDiffAt).postcomp (recover_smooth p)
  let m := FibreWeight.multiplier P.a (-(ν+2))
  have hm : m ≠ 0 := (multiplier_pos P.ha _).ne'
  have d : ContDiff ℝ 1 (fun z : C2 => L (m⁻¹ • z)) := L.contDiff.comp
    ((contDiff_const (c:=m⁻¹)).smul (contDiff_id (E:=C2)))
  apply (w.postcomp d).congr
  filter_upwards with z n
  change representative u (.cap b i) z = L (m⁻¹ • recoverCovector p
    (capVector p (capNormal P.a (-(ν+2)) u b i) (centeredCoordinates p (L z))))
  rw [cap_vector_value,locate_coordinates,recover_frame,capNormal,CapHodgeScale.pull,
    right,inv_smul_smul₀ hm,left]

end Ricci5.Kummer.RealGeometry.Localize
