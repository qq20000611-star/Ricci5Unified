import Ricci5.KummerUnitCubes
import Ricci5.KummerGradientPfaffian
import Ricci5.KummerMarkingJacobian

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Holomorphic coordinate maps of the three physical patches. The real
one-form used in the Schauder estimate is the normalized pullback of
the (1,0) gradient under these actual maps. -/
noncomputable section
open Set Filter Function Topology Metric
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder RealGeometry Forms FibreWeight HodgeAffine ChartCompactness Wirtinger Concentration Annular RadialHodge

def wide : Frame := ⟨1,0,2⟩
def dilationFrame (a : ℝ) : Frame := ⟨1,0,(a^2:ℝ)⟩

private theorem physical_wide (x : E) : ComplexChart.physical x=wide.tangent (ordinaryMap x) := by
  let z (i j : Fin 4) := (x i:ℂ)+Complex.I*(x j:ℂ)
  change (z 0 1,z 2 3+z 2 3)=wide.tangent ((⟨x 0,x 1⟩ : ℂ),(⟨x 2,x 3⟩ : ℂ))
  apply Prod.ext <;> apply Complex.ext <;>
    simp [z,wide,Frame.tangent_apply,Complex.mul_re,Complex.mul_im] <;> ring

private theorem real_component_pair (w : C2 → C2) (x : E) (j : I) :
    ComplexChart.realForm w j x=(covPair (w (ComplexChart.physical x)) (wide.tangent (oriented j))).re := by
  let t := w (ComplexChart.physical x)
  fin_cases j
  · change t.1.re=(covPair t (wide.tangent (1,0))).re
    simp [covPair,wide,Frame.tangent_apply]
  · change -t.1.im=(covPair t (wide.tangent (Complex.I,0))).re
    simp [covPair,wide,Frame.tangent_apply]
  · change t.2.re+t.2.re=(covPair t (wide.tangent (0,1))).re
    simp [covPair,wide,Frame.tangent_apply]; ring
  · change -(t.2.im+t.2.im)=(covPair t (wide.tangent (0,Complex.I))).re
    simp [covPair,wide,Frame.tangent_apply,Complex.mul_re,Complex.mul_im]; ring

private theorem window_component (w : C2) (j : I) :
    coneComponent w j=(covPair w (oriented j)).re := by
  fin_cases j <;> simp [coneComponent,covPair,oriented,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons]

theorem dil_tangent (a : ℝ) (w : C2) : (dilationFrame a).tangent w=CapHodgeScale.linear a w := by
  apply Prod.ext <;> simp [dilationFrame,Frame.tangent_apply,CapHodgeScale.linear_apply,CapScale.dilate,Complex.real_smul]

private theorem dil_dual (a : ℝ) (w : C2) : (dilationFrame a).dual w=CapHodgeScale.linear a w := by
  apply Prod.ext <;> simp [dilationFrame,Frame.dual_apply,CapHodgeScale.linear_apply,CapScale.dilate,Complex.real_smul]

private theorem wide_squeeze (w : C2) : squeeze.tangent (wide.tangent w)=w := by
  apply Prod.ext <;> simp [wide,squeeze,Frame.tangent_apply]

def patchIndex : LocalPatch → ChartIndex
  | .core b s _ | .shell b s _ _ => .cap b s
  | .window t => .window t

def patchGain (P : BackgroundScale) (δ : ℝ) : LocalPatch → ℝ
  | .core .. => multiplier P.a δ
  | .shell _ _ r _ => multiplier r δ
  | .window _ => 1

def patchCoordinates (P : BackgroundScale) : LocalPatch → C2 → C2
  | .core _ _ p => fun z => (dilationFrame P.a).tangent (p+(CenteredCap.adapted p).tangent (wide.tangent z))
  | .shell _ s r p => fun z => encodeFlat s (r • (p+z))
  | .window _ => id

theorem core_location (p : C2) (x : E) : CenteredCap.location p x=p+(CenteredCap.adapted p).tangent (wide.tangent (ordinaryMap x)) := by
  rw [←physical_wide]; rfl

theorem annular_location (p : C2) (x : E) : location p x=p+ordinaryMap x := by
  rw [location,Annular.atPoint,physical_wide,wide_squeeze]

private theorem rp_smul (a : ℝ) (p w : C2) : covPair (a • p) w=(a:ℂ)*covPair p w := by
  simp [covPair,Complex.real_smul]; ring

private theorem rp_smul_right (a : ℝ) (p w : C2) : covPair p (a • w)=(a:ℂ)*covPair p w := by
  simp [covPair,Complex.real_smul]; ring

theorem core_map_deriv (P : BackgroundScale) (b : Tip) (s : Bool) (p z : C2) :
    HasFDerivAt (patchCoordinates P (.core b s p))
      ((dilationFrame P.a).tangent.comp ((CenteredCap.adapted p).tangent.comp wide.tangent)) z :=
  (dilationFrame P.a).tangent.hasFDerivAt.comp z
    (((CenteredCap.adapted p).tangent.hasFDerivAt.comp z wide.tangent.hasFDerivAt).const_add p)

theorem scaled_add_deriv (r : ℝ) (p z : C2) :
    HasFDerivAt (fun u : C2 => r • (p+u)) ((r:ℂ) • ContinuousLinearMap.id ℂ C2) z := by
  have e : (fun u : C2 => r • (p+u))=fun u => (r:ℂ) • (p+u) := by
    funext u; exact_mod_cast (rfl : r • (p+u)=r • (p+u))
  rw [e]
  exact ((hasFDerivAt_id z).const_add p).const_smul (r:ℂ)

theorem shell_lead_of_unit_tests {P : BackgroundScale} {h r : ℝ} {b : Tip} {s : Bool} {p : C2}
    (ok : UnitCubes.Admissible P h (.shell b s r p)) {x : E} (hx : x∈closedBall (0:E) h) :
    lead s (r • (p+ordinaryMap x))≠0 := by
  have lb := (ok.2.2.2 x hx).1
  rw [annular_location] at lb
  have hl := norm_pos_iff.mp (P.ha.trans_le lb)
  have eqn : lead s (r • (p+ordinaryMap x))=r • lead s (p+ordinaryMap x) := by cases s <;> rfl
  rw [eqn]
  exact smul_ne_zero (P.ha.trans_le ok.1).ne' hl

theorem shell_lead {P : BackgroundScale} {h r : ℝ} {b : Tip} {s : Bool} {p : C2}
    (ok : Admissible P h (.shell b s r p)) {x : E} (hx : x∈closedBall (0:E) h) :
    lead s (r • (p+ordinaryMap x))≠0 :=
  shell_lead_of_unit_tests (UnitCubes.of_admissible ok) hx

theorem patchCoordinates_analytic {P : BackgroundScale} {h : ℝ} {c : LocalPatch} (ok : Admissible P h c)
    {x : E} (hx : x∈closedBall (0:E) h) : ContDiffAt ℂ ⊤ (patchCoordinates P c) (ordinaryMap x) := by
  cases c with
  | core b s p =>
    exact (dilationFrame P.a).tangent.contDiff.contDiffAt.comp _ (contDiffAt_const.add
      ((CenteredCap.adapted p).tangent.contDiff.contDiffAt.comp _ wide.tangent.contDiff.contDiffAt))
  | shell b s r p =>
    change ContDiffAt ℂ ⊤ (encodeFlat s ∘ (fun u : C2 => r • (p+u))) (ordinaryMap x)
    refine ((encode_analytic s (shell_lead ok hx)).of_le le_top).comp (ordinaryMap x) ?_
    change ContDiffAt ℂ ⊤ (fun u : C2 => r • (p+u)) _
    exact ((contDiff_const.add contDiff_id).const_smul (r:ℝ)).contDiffAt
  | window t => exact contDiffAt_id

theorem physical_values_pull {P : BackgroundScale} {δ : ℝ} (u : OneForm) (c : LocalPatch)
    {x : E} (reg : ∀ b s r p, c=.shell b s r p → lead s (r • (p+ordinaryMap x))≠0) (j : I) :
    c.values P δ u j x=patchGain P δ c*(covPair (representative u (patchIndex c) (patchCoordinates P c (ordinaryMap x)))
      (fderiv ℂ (patchCoordinates P c) (ordinaryMap x) (oriented j))).re := by
  cases c with
  | core b s p =>
    let U := representative u (.cap b s)
    change ComplexChart.realForm (CenteredCap.pullForm p (capNormal P.a δ u b s)) j x=_
    rw [real_component_pair,CenteredCap.pullForm,Frame.pair]
    change (covPair (multiplier P.a δ • CapHodgeScale.linear P.a (U (CapHodgeScale.linear P.a (CenteredCap.location p x)))) _).re=_
    rw [rp_smul,←dil_dual,Frame.pair,core_location,←dil_tangent,(core_map_deriv P b s p (ordinaryMap x)).fderiv]
    simp only [patchGain,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  | shell b s r p =>
    let A := fun u : C2 => r • (p+u)
    have hl := reg b s r p rfl
    have df := ((encode_analytic s hl).differentiableAt (by simp)).hasFDerivAt.comp (ordinaryMap x)
      (scaled_add_deriv r p (ordinaryMap x))
    change ComplexChart.realForm (inFrame p (coneNormal r δ u b s)) j x=_
    rw [real_component_pair,inFrame,Frame.pair,wide_squeeze]
    change (covPair (multiplier r δ • r • inLift u b s (r • location p x)) _).re=_
    rw [annular_location,rp_smul,rp_smul r,←rp_smul_right r,inLift,coefficients_eval,ContinuousLinearMap.comp_apply,covMap_apply]
    have H : fderiv ℂ (patchCoordinates P (.shell b s r p)) (ordinaryMap x)=_ := df.fderiv
    rw [H]
    simp only [patchGain,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    congr 2
  | window t =>
    change coneComponent _ j=_
    rw [window_component]
    simp [patchIndex,patchCoordinates,patchGain,ordinaryMap_apply]

end Ricci5.Kummer.Variational
