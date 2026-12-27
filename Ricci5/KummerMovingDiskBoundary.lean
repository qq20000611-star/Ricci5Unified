import Ricci5.KummerCoreArithmetic
import Ricci5.KummerMovingDisk
import Ricci5.KummerCapPotential
import Mathlib.Analysis.Calculus.Deriv.Prod

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The moving Kummer disk is compact. Its lateral face is a regular
level in each genuine cap chart, with an explicit transverse velocity. -/
noncomputable section
open Set Filter Function Topology Metric
namespace Ricci5.Kummer.MovingDisk
open CanonicalForm CapMetric

private theorem wrapped_mass_bound (x : Hopf.Source) : ‖wrap x‖≤shapeBound * Real.sqrt (Hopf.mass x) := by
  apply (wrap_bound _).trans
  apply mul_le_mul_of_nonneg_left _ shape_pos.le
  have m := Hopf.mass_nonneg x
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  have e : |x i|≤Real.sqrt (Hopf.mass x) := by
    nlinarith only [Hopf.component_le_mass x i,Real.sq_sqrt m,sq_abs (x i),Real.sqrt_nonneg (Hopf.mass x),abs_nonneg (x i)]
  exact e

theorem disk_as_closed_set (b : Tip) (A : Cut) : disk b A=
    {y | radius b (blowdown y)≤shapeBound * Real.sqrt A.val ∧ denominator b (blowdown y)≤A.val} := by
  ext y; constructor
  · rintro ⟨⟨s,hs⟩,hd⟩
    let p := affineChart b s ⟨y,hs⟩
    have hit : chartParam b s p=y := congrArg Subtype.val ((affineChart b s).symm_apply_apply ⟨y,hs⟩)
    obtain ⟨hr,den⟩ := cap_radius_data b s p
    rw [hit] at hr den
    refine ⟨?_,hd⟩
    rw [hr]
    apply (wrapped_mass_bound _).trans
    apply mul_le_mul_of_nonneg_left _ shape_pos.le
    apply Real.sqrt_le_sqrt
    rw [line_mass]
    change radiusSq p.val≤A.val
    rwa [←den]
  · rintro ⟨hr,hd⟩
    apply (disk_iff b A y).mpr
    exact ⟨hr.trans_lt ((mul_lt_mul_of_pos_left ((Real.sqrt_lt' coreRadius_pos).mpr A.property.2)
      shape_pos).trans_eq shape_core),hd⟩

theorem disk_isClosed (b : Tip) (A : Cut) : IsClosed (disk b A) := by
  rw [disk_as_closed_set]
  exact (isClosed_le ((continuous_radius b).comp continuous_blowdown) continuous_const).inter
    (isClosed_le ((continuous_denominator b).comp continuous_blowdown) continuous_const)

theorem disk_isCompact (b : Tip) (A : Cut) : IsCompact (disk b A) := (disk_isClosed b A).isCompact

theorem boundary_coordinate {b : Tip} {s : Bool} {y : Resolved} (h : y∈chartSet b s) (A : Cut) :
    denominator b (blowdown y)=A.val ↔ fibreSquare (coordinates b s y)=A.val^2 := by
  let p := affineChart b s ⟨y,h⟩
  have hit : chartParam b s p=y := congrArg Subtype.val ((affineChart b s).symm_apply_apply ⟨y,h⟩)
  have d := (cap_radius_data b s p).2
  rw [hit] at d
  change _=radiusSq (coordinates b s y) at d
  rw [d,←show radiusSq (coordinates b s y)^2=fibreSquare (coordinates b s y) from radiusSq_square _]
  constructor
  · exact fun e => congrArg (fun v : ℝ => v^2) e
  · intro e; nlinarith only [e,radiusSq_nonneg (coordinates b s y),A.property.1]

theorem square_dilation (v : ℝ) (p : C2) : fibreSquare (multiplyFibre v p)=v^2*fibreSquare p := by
  simp only [multiplyFibre,fibreSquare,Complex.normSq_mul,Complex.normSq_ofReal]
  ring

theorem boundary_radial_derivative (p : C2) (A : Cut) (onFace : fibreSquare p=A.val^2) :
    HasDerivAt (fun v : ℝ => fibreSquare (multiplyFibre v p)) (2*A.val^2) 1 ∧ 0<2*A.val^2 := by
  simp_rw [square_dilation,onFace]
  refine ⟨?_,mul_pos (by norm_num) (sq_pos_of_pos A.property.1)⟩
  convert ((hasDerivAt_id (1:ℝ)).pow 2).mul_const (A.val^2) using 1 <;> norm_num

theorem boundary_fderiv_ne_zero (p : C2) (A : Cut) (onFace : fibreSquare p=A.val^2) :
    fderiv ℝ fibreSquare p ≠ 0 := by
  let v : C2 := (0,p.2)
  have path : HasDerivAt (fun t : ℝ => multiplyFibre t p) v 1 := by
    have ds : HasDerivAt (fun t : ℝ => (t:ℂ)*p.2) p.2 1 := by
      simpa only [one_smul,id_eq,Complex.real_smul] using (hasDerivAt_id (1:ℝ)).smul_const p.2
    exact HasDerivAt.prodMk (hasDerivAt_const (1:ℝ) p.1) ds
  have dp : Differentiable ℝ fibreSquare := by
    exact ((normSq_smooth.comp contDiff_snd).mul ((weight_smooth.comp contDiff_fst).pow 2)).differentiable (by simp)
  have atOne : multiplyFibre 1 p=p := by simp [multiplyFibre]
  have comp := (dp (multiplyFibre 1 p)).hasFDerivAt.comp_hasDerivAt 1 path
  rw [atOne] at comp
  have b := boundary_radial_derivative p A onFace
  have e := comp.unique b.1
  intro z
  rw [z] at e
  exact (ne_of_lt b.2) (by simpa using e)

end Ricci5.Kummer.MovingDisk
