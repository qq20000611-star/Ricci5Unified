import Ricci5.EguchiHansonEndClosure

/-! The three-form dr ∧ F is the symbol of exterior differentiation
in the radial direction. All coefficients use the lifted flat coframe. -/
noncomputable section
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf
local notation "D" => LocalMetric.partialDeriv

def radius (x : Source) := Real.sqrt (mass x)

def radialSymbol (F : Components) (x : Source) (p : Triple) :=
  D radius p.1 x*F p.2.1 p.2.2 x+D radius p.2.1 x*F p.2.2 p.1 x+
    D radius p.2.2 x*F p.1 p.2.1 x

theorem partial_radius {x : Source} {r : ℝ} (hr : 0<r) (hx : mass x=r^2)
    (i : Fin 4) : D radius i x=x i/r := by
  have nz : x≠0 := fun e => by
    have z := (mass_eq_zero_iff x).mpr e
    nlinarith
  have eq : radius=fun y : Source => mass y^((1:ℝ)/2) :=
    funext fun _ => Real.sqrt_eq_rpow _
  rw [eq,partial_radial _ nz,show (1:ℝ)/2-1= -(1/2) by ring,
    Real.rpow_neg (mass_nonneg _),←Real.sqrt_eq_rpow,hx,Real.sqrt_sq hr.le]
  ring

theorem radialSymbol_bound {F : Components} {C : ℝ} (jets : ∀ i j, EndJets (F i j) C)
    {x : Source} {r : ℝ} (hr : 1≤r) (hx : mass x=r^2) :
    ‖radialSymbol F x‖≤6*C/r^2 := by
  have hc := (jets 0 0).pos
  have rp : 0<r := by linarith
  have term (i j k) : |D radius i x*F j k x|≤2*C/r^2 := by
    have v := (jets j k).square x (by nlinarith)
    rw [hx,Real.rpow_neg (sq_nonneg _),Real.rpow_one,←div_eq_mul_inv] at v
    rw [abs_mul,partial_radius rp hx,abs_div,abs_of_pos rp]
    have h : |x i|/r≤1 := by
      apply (div_le_one rp).mpr
      nlinarith only [sq_abs (x i),component_le_mass x i,hx,rp]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans v
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤6*C/r^2)).mpr
  rintro ⟨i,j,k⟩
  rw [Real.norm_eq_abs]
  change |D radius i x*F j k x+D radius j x*F k i x+D radius k x*F i j x|≤_
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (term i j k) (term j k i))) (term k i j)).trans_eq ?_)
  ring

theorem curl_product {F : Components} {x : Source} (hf : ∀ i j, DifferentiableAt ℝ (F i j) x)
    {f : ℝ → ℝ} {v : ℝ} (hd : HasDerivAt f v (radius x)) (hx : 0<mass x) :
    curl (fun j k y => f (radius y)*F j k y) x=
      f (radius x) • curl F x+v • radialSymbol F x := by
  have dr : DifferentiableAt ℝ radius x :=
    (mass_smooth.differentiable (by simp) x).sqrt hx.ne'
  have d := hd.comp_hasFDerivAt x dr.hasFDerivAt
  have one (i j k) : D (fun y => f (radius y)*F j k y) i x=
      v*D radius i x*F j k x+f (radius x)*D (F j k) i x := by
    change D (fun y => (f ∘ radius) y*F j k y) i x=_
    rw [LocalMetric.partial_mul_at d.differentiableAt (hf j k)]
    unfold LocalMetric.partialDeriv
    rw [d.fderiv]
    simp
    <;> ring
  ext p
  simp only [curl,one,radialSymbol,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Ricci5.Kummer.FlatCone.Exterior
