import Ricci5.KummerCoreArithmetic
import Ricci5.KummerReadPatch
import Ricci5.KummerConeRescaledHodge

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A shell centred at a general nonzero vector is read by moving
the constant factor into the scale. The chosen affine side is valid
on the whole test even if the defining side of the lift changes. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

open HodgeAffine Annular
set_option backward.isDefEq.respectTransparency false

theorem read_shell {P : BackgroundScale} {h c r : ℝ} {b : Tip} {i : Bool}
    (hc : 0<c) (hr : 0<r) (ok : Admissible P h (.shell b i (c*r) (c⁻¹ • coord.symm p)))
    (x : E) (hx : c⁻¹ • (x-p) ∈ closedBall (0:E) h) (δ : ℝ) (w : OneForm) :
    Dilation.form 0 r (lifted w b) (r^δ) x =
      (c^δ)⁻¹ • patchForm P (.shell b i (c*r) (c⁻¹ • coord.symm p)) (-δ) w (c⁻¹ • (x-p)) := by
  let z := c⁻¹ • coord.symm p
  let t := c⁻¹ • (x-p)
  have loc : c • location z t = coord.symm x := by
    rw [shell_location]
    change c • (z + coord.symm t) = coord.symm x
    simp only [z,t,map_smul,map_sub,smul_add,smul_inv_smul₀ hc.ne']
    abel
  let q := (c*r) • location z t
  have atq : r • x = coord q := by
    rw [show q=r • coord.symm x from by
      rw [← loc,smul_smul,mul_comm r c],map_smul,ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨low,rad,_⟩ := ok.2.2.2 _ hx
  have hl : lead i q≠0 := by
    rw [show lead i q=(c*r) • lead i (location z t) by cases i <;> rfl]
    exact smul_ne_zero (mul_pos hc hr).ne' (norm_pos_iff.mp (P.ha.trans_le low))
  have hd : encodeFlat i q ∈ affineDomain := by
    change radiusSq _<_
    rw [(encode_pullbacks i hl).1,show q=(c*r) • location z t from rfl,flatNorm_scale]
    exact rad.trans_lt (by core_bound)
  have val : patchForm P (.shell b i (c*r) z) (-δ) w t =
      c^δ • r^δ • lifted w b (r • x) := by
    rw [atq,lifted_at w b i hl hd]
    funext j
    change shellReal (c*r) (-δ) b i z w j t = _
    rw [shell_components,← shell_location,coneNormal_eval (mul_pos hc hr),neg_neg,
      Real.mul_rpow hc.le hr.le,coneComponent_smul,smul_smul]
    rfl
  change (r^δ) • lifted w b (0 + r • x) = (c^δ)⁻¹ • patchForm P (.shell b i (c*r) z) (-δ) w t
  rw [val,inv_smul_smul₀ (Real.rpow_pos_of_pos hc δ).ne']
  rw [zero_add]

theorem cone_fields (ha : 0≤α) (prob : ∀ n, Problem (D n) ν α (u n) (f n) 1)
    (h : Shrinking D) (b : Tip) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (rp : ∀ n,0<r n)
    (ht : Tendsto (fun n => (D n).scale.a/r n) atTop (𝓝 0)) (hp : p∈punctured) :
    FieldsAt p α (pull r ν (fun n => lifted (u n) b))
      (pull r (ν+2) (fun n => lifted (f n) b)) := by
  let q := coord.symm p
  have nq : q ≠ 0 := (map_ne_zero_iff coord.symm coord.symm.injective).mpr hp
  let c := Real.sqrt (flatNorm q)
  have hc : 0<c := Real.sqrt_pos.mpr (flatNorm_positive nq)
  let z := c⁻¹ • q
  let i := side z
  have hl : lead i z≠0 := side_valid (smul_ne_zero (inv_ne_zero hc.ne') nq)
  have unit : flatNorm z=1 := normalized_shell_unit nq
  have rad : Tendsto (fun n => c*r n) atTop (𝓝 0) := by simpa using! hr.const_mul c
  have ratio : Tendsto (fun n => (D n).scale.a/(c*r n)) atTop (𝓝 0) := by
    simpa only [div_mul_eq_div_div_swap,zero_div] using! ht.div_const c
  obtain ⟨s,hs,h1,ok⟩ := admissible_shell_tail (P:=fun n => (D n).scale)
    h.cap rad (fun n => mul_pos hc (rp n)) ratio b i unit hl
  let T : E → E := fun x => c⁻¹ • (x-p)
  have dt : ContDiff ℝ (⊤ : ℕ∞) T := (contDiff_const (c:=c⁻¹)).smul (contDiff_id.sub (contDiff_const (c:=p)))
  refine read_patch (p:=p) ha prob hs h1 ok (fun _ => rfl) dt (by simp [T])
    (F:=fun δ v => (c^δ)⁻¹ • v) (fun δ => (contDiff_const (c:=(c^δ)⁻¹)).smul contDiff_id)
    (fun n δ w => Dilation.form 0 (r n) (lifted w b) ((r n)^δ)) ?_
  exact fun n hn => read_shell (p:=p) hc (rp n) hn

end Physical
end Ricci5.Kummer.Concentration
