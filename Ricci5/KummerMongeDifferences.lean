import Ricci5.KummerMongeLinearization

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact, elliptic difference equations for translated potentials on an
active Kummer chart. All Hessians are Fréchet derivatives of functions. -/
noncomputable section
open Set Filter Topology Function Matrix
open scoped Manifold
namespace Ricci5.Kummer.Forms
open CanonicalForm CapMetric MetricRigidity RadialHodge

abbrev secondJet (u : C2 → ℝ) (p : C2) : RealJet := fderiv ℝ (fderiv ℝ u) p

theorem secondJet_add {u v : C2 → ℝ} {p : C2} (hu : ContDiffAt ℝ 2 u p)
    (hv : ContDiffAt ℝ 2 v p) : secondJet (u+v) p=secondJet u p+secondJet v p := by
  have hu' := (hu.of_le (show (1 : WithTop ℕ∞)≤2 by norm_num)).eventually (by decide)
  have hv' := (hv.of_le (show (1 : WithTop ℕ∞)≤2 by norm_num)).eventually (by decide)
  have g : fderiv ℝ (u+v) =ᶠ[𝓝 p] fderiv ℝ u + fderiv ℝ v := by
    filter_upwards [hu',hv'] with x hx hy
    exact fderiv_add (hx.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  exact g.fderiv_eq.trans (fderiv_add (hu.fderiv_right (m:=1) (by norm_num) |>.differentiableAt (by norm_num))
    (hv.fderiv_right (m:=1) (by norm_num) |>.differentiableAt (by norm_num)))

theorem secondJet_sub {u v : C2 → ℝ} {p : C2} (hu : ContDiffAt ℝ 2 u p)
    (hv : ContDiffAt ℝ 2 v p) : secondJet (u-v) p=secondJet u p-secondJet v p := by
  have hu' := (hu.of_le (show (1 : WithTop ℕ∞)≤2 by norm_num)).eventually (by decide)
  have hv' := (hv.of_le (show (1 : WithTop ℕ∞)≤2 by norm_num)).eventually (by decide)
  have g : fderiv ℝ (u-v) =ᶠ[𝓝 p] fderiv ℝ u - fderiv ℝ v := by
    filter_upwards [hu',hv'] with x hx hy
    exact fderiv_sub (hx.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  exact g.fderiv_eq.trans (fderiv_sub (hu.fderiv_right (m:=1) (by norm_num) |>.differentiableAt (by norm_num))
    (hv.fderiv_right (m:=1) (by norm_num) |>.differentiableAt (by norm_num)))

theorem secondJet_shift (u : C2 → ℝ) (p h : C2) :
    secondJet (fun x => u (x+h)) p=secondJet u (p+h) := by
  unfold secondJet
  have e : fderiv ℝ (fun x => u (x+h))=fun x => fderiv ℝ u (x+h) :=
    funext (fun _ => fderiv_comp_add_right _)
  rw [e,fderiv_comp_add_right]

def shiftedDifference (u : C2 → ℝ) (h : C2) : C2 → ℝ := (fun x => u (x+h))-u

private theorem shiftedSmooth {u : C2 → ℝ} {p h : C2} (hh : ContDiffAt ℝ 2 u (p+h)) :
    ContDiffAt ℝ 2 (fun x => u (x+h)) p :=
  hh.comp p (contDiffAt_id.add contDiffAt_const)

theorem shiftedDifference_jet {u : C2 → ℝ} {p h : C2} (hp : ContDiffAt ℝ 2 u p)
    (hh : ContDiffAt ℝ 2 u (p+h)) :
    secondJet (shiftedDifference u h) p=secondJet u (p+h)-secondJet u p := by
  rw [shiftedDifference,secondJet_sub (shiftedSmooth hh) hp,secondJet_shift]

private theorem levi_sub (D H : RealJet) :
    subtractForm (leviJet D) (leviJet H)=leviJet (D-H) := by
  apply Form.ext <;> simp [leviJet,jetEntry,subtractForm] <;> try ring
  apply Complex.ext <;> simp <;> ring

theorem midpoint_posDef {A B : Form} (ha : A.positive) (hb : B.positive) :
    (cofactorReal (midpoint A B)).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have pa := (Matrix.posDef_iff_dotProduct_mulVec.mp (cofactorReal_posDef ha)).2 hx
    have pb := (Matrix.posDef_iff_dotProduct_mulVec.mp (cofactorReal_posDef hb)).2 hx
    rw [symbol_matrix] at pa pb ⊢
    have e : symbol (midpoint A B) x=(symbol A x+symbol B x)/2 := by
      simp [symbol,midpoint,Complex.div_re,Complex.div_im]; ring
    rw [e]; exact div_pos (add_pos pa pb) (by norm_num)

theorem translated_monge_equation {u : C2 → ℝ} {p h : C2} (hp : ContDiffAt ℝ 2 u p)
    (hh : ContDiffAt ℝ 2 u (p+h))
    (det : (leviJet (secondJet u (p+h))).determinant=(leviJet (secondJet u p)).determinant) :
    ∑ i, ∑ j, cofactorReal (midpoint (leviJet (secondJet u (p+h))) (leviJet (secondJet u p))) i j*
      jetEntry (secondJet (shiftedDifference u h) p) i j=0 := by
  apply cofactor_difference_equation _ _ _
  · exact (((shiftedSmooth hh).sub hp).isSymmSndFDerivAt (by norm_num)).eq
  · rw [shiftedDifference_jet hp hh,levi_sub]
  · exact det

def totalPotential (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y) (v : Resolved → ℝ) :
    C2 → ℝ := P.potential F.index+inCoordinates F v

theorem totalPotential_coefficients (P : BackgroundScale) {y : Resolved} (F : SurfaceFrame y)
    {v : Resolved → ℝ} (hv : ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val) :
    hermitianCoefficients (potentialForm P F v)=leviJet (secondJet (totalPotential P F v) F.parameter.val) := by
  have hb := (P.potential_smooth F.index).contDiffAt (x:=F.parameter.val)
    |>.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))
  have a := coefficients_are_leviJet hb
  have b := coefficients_are_leviJet hv
  rw [totalPotential,secondJet_add hb hv]
  change hermitianCoefficients (dOne (dc (P.potential F.index)) F.parameter.val+
    dOne (dc (inCoordinates F v)) F.parameter.val)=_
  have mat (A B : Two) : hermitianCoefficients (A+B)=
      ⟨(hermitianCoefficients A).a+(hermitianCoefficients B).a,
       (hermitianCoefficients A).b+(hermitianCoefficients B).b,
       (hermitianCoefficients A).off+(hermitianCoefficients B).off⟩ := rfl
  rw [mat,a,b]
  apply Form.ext
  · simp [leviJet,jetEntry]; ring
  · simp [leviJet,jetEntry]; ring
  · apply Complex.ext <;> simp [leviJet,jetEntry] <;> ring

theorem active_total_determinant {P : BackgroundScale} {y : Resolved} (F : SurfaceFrame y)
    {v : Resolved → ℝ} {m : ℝ} (hv : ContDiffAt ℝ 2 (inCoordinates F v) F.parameter.val)
    (ha : y∈F.index.active P.S) (eqn : mongeDensity P v 1 y=m*(P.relativeDensity y)⁻¹) :
    (leviJet (secondJet (totalPotential P F v) F.parameter.val)).determinant=
      m*Complex.normSq F.index.areaCoefficient := by
  rw [←totalPotential_coefficients P F hv]
  exact active_chart_determinant F hv ha eqn

end Ricci5.Kummer.Forms
