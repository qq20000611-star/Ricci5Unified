import Ricci5.KummerTestHolder
import Ricci5.KummerDecodeHolder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A source estimate on a single shell gives local Hölder control of the
unscaled covector in the punctured flat lift. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry.Localize
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular
open Concentration Concentration.Physical Schauder

theorem shell_lift_holder {P : BackgroundScale} {u : OneForm} {ν α F h r : ℝ}
    {x : E} {b : Tip} {i : Bool} {z : C2}
    (ha : 0 < α) (_hb : α < 1) (src : SourceCharts P ν α u F) (hh : 0 < h) (h1 : h ≤ 1)
    (ad : Admissible P h (.shell b i r z)) (hx : x ∈ ball (0:E) h) :
    UniformHolderNear α (fun _ => inLift u b i) (r • location z x) := by
  have hr : 0 < r := P.ha.trans_le ad.1
  let δ := -(ν+2)
  let d := r^(-δ)
  have hd : d ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  let coord (p : C2) := complexCoordinates.symm (r⁻¹ • p - z)
  have smooth : ContDiff ℝ 1 coord := complex_coordinates_symm_c1.comp
    (((contDiff_const (c:=r⁻¹)).smul contDiff_id).sub contDiff_const)
  have at_x : coord (r • location z x) = x := by
    simp only [coord,inv_smul_smul₀ hr.ne',shell_location,add_sub_cancel_left,
      Homeomorph.symm_apply_apply]
  have test : UniformHolderNear α
      (fun _ => patchForm P (.shell b i r z) δ u) (coord (r • location z x)) := by
    rw [at_x]
    exact test_holder src hh h1 ad hx
  have decoded := (test.precomp ha.le (smooth.contDiffAt (x:=r • location z x))).postcomp
    ((contDiff_const (c:=d⁻¹)).smul covector_of_components_c1)
  apply decoded.congr
  filter_upwards with p n
  have vals : patchForm P (.shell b i r z) δ u (coord p) =
      coneComponent (d • inLift u b i p) := by
    funext j
    change shellReal r δ b i z u j (coord p) = _
    rw [shell_components,coneNormal_eval hr]
    simp only [coord,Homeomorph.apply_symm_apply,add_sub_cancel,smul_inv_smul₀ hr.ne']
    rfl
  change inLift u b i p = d⁻¹ • covectorOfComponents (patchForm P (.shell b i r z) δ u (coord p))
  rw [vals,covector_of_components,inv_smul_smul₀ hd]

end Ricci5.Kummer.RealGeometry.Localize

