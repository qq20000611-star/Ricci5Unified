import Ricci5.FibreRoughBochner
import Ricci5.KummerConeMaximum

/-! The trace of the scalar Hessian at a local maximum is nonpositive
for an arbitrary positive definite coordinate metric. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice.Bochner
local notation "D" => partialDeriv
variable {d : ℕ} {x : CoordinateSpace d} {f h : CoordinateSpace d → ℝ}

private theorem expand_dir (f : CoordinateSpace d → ℝ) (x v : CoordinateSpace d) :
    fderiv ℝ f x v = ∑ i, v i * D f i x := by
  have e : v = ∑ i, v i • (Pi.single i 1 : CoordinateSpace d) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [e,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

private theorem line_second (hf : ContDiffAt ℝ 2 f x) (v : CoordinateSpace d) :
    deriv (deriv fun t : ℝ => f (x+t • v)) 0 =
      ∑ i, ∑ k, v i * v k * D (D f k) i x := by
  let l (t : ℝ) := x+t • v
  have dl (t : ℝ) : HasDerivAt l v t := by
    simpa only [l,one_smul,id_eq] using
      (((hasDerivAt_id t).smul_const (v : CoordinateSpace d)).const_add x)
  have z : l 0 = x := by simp [l]
  have lim : Tendsto l (𝓝 0) (𝓝 x) := z ▸ (dl 0).continuousAt.tendsto
  let a (k : Fin d) (p : CoordinateSpace d) := v k * D f k p
  have ha (k : Fin d) : DifferentiableAt ℝ (a k) x :=
    (SpatialJet.partial_differentiable hf k).const_mul _
  have sum : DifferentiableAt ℝ (fun p => ∑ k, a k p) (l 0) := by
    rw [z]
    exact DifferentiableAt.fun_sum fun k _ => ha k
  have e : deriv (fun t : ℝ => f (x+t • v)) =ᶠ[𝓝 0] fun t => ∑ k, a k (l t) := by
    filter_upwards [lim.eventually (hf.eventually (by norm_num))] with t ht
    have ht' := ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dl t)).deriv
    exact ht'.trans (expand_dir _ _ _)
  rw [e.deriv_eq]
  refine (sum.hasFDerivAt.comp_hasDerivAt 0 (dl 0)).deriv.trans ?_
  rw [z,expand_dir]
  simp_rw [partial_sum_at ha]
  simp only [a,partial_scale,Finset.mul_sum,mul_assoc]

open scoped MatrixOrder in
theorem scalarLap_nonpos {g : CoordinateSpace d → CoordinateMatrix d}
    (hg : RegularAt g x) (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) :
    scalarLap g f x ≤ 0 := by
  have neg (v : CoordinateSpace d) : (∑ i, ∑ k, v i * v k * D (D f k) i x) ≤ 0 := by
    rw [← line_second hf v]
    let l := fun t : ℝ => x+t • v
    have hl : Continuous l := by dsimp [l]; fun_prop
    have he : l 0=x := by simp [l]
    apply Kummer.FlatCone.line_second_nonpos
    · exact (he.symm ▸ hm : IsLocalMax f (l 0)).comp_continuous hl.continuousAt
    · exact (he.symm ▸ hf.continuousAt : ContinuousAt f (l 0)).comp hl.continuousAt
  have van (i : Fin d) : D f i x = 0 := by
    rw [partialDeriv,hm.fderiv_eq_zero]; rfl
  obtain ⟨A,e⟩ : ∃ A : CoordinateMatrix d, (g x)⁻¹ = Aᴴ*A :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hg.at_point.inv.posSemidef.nonneg
  simp only [scalarLap,covHess,van,mul_zero,Finset.sum_const_zero,sub_zero,e,
    Matrix.mul_apply,conjTranspose_apply,star_trivial,Finset.sum_mul]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_nonpos (fun j _ => neg (A j))

theorem scalarLap_add_mul (g : CoordinateSpace d → CoordinateMatrix d)
    (hf : ContDiffAt ℝ 2 f x) (hh : ContDiffAt ℝ 2 h x) (ε : ℝ) :
    scalarLap g (fun y => f y + ε * h y) x = scalarLap g f x + ε * scalarLap g h x := by
  have ha (i) : D (fun y => f y + ε * h y) i x = D f i x + ε * D h i x := by
    rw [add_d (hf.differentiableAt (by norm_num))
      (hh.differentiableAt (by norm_num) |>.const_mul ε),partial_scale]
  have hb (i k) : D (D (fun y => f y + ε * h y) k) i x =
      D (D f k) i x + ε * D (D h k) i x := by
    have e : D (D (fun y => f y + ε * h y) k) i x =
        D (D f k) i x + D (D (fun y => ε * h y) k) i x :=
      (SpatialJet.second k i).eval_add hf (contDiffAt_const.mul hh)
    rw [e,show D (fun y => ε * h y) k = fun y => ε * D h k y from
      funext (partial_scale ε h k),partial_scale]
  have H (i k) : covHess g (fun y => f y + ε * h y) x i k =
      covHess g f x i k + ε * covHess g h x i k := by
    simp only [covHess,ha,hb,mul_add,Finset.sum_add_distrib,mul_sub,Finset.mul_sum,
      show ∀ a b : ℝ, a * (ε * b) = ε * (a * b) from fun a b => mul_left_comm a ε b]
    ring
  simp only [scalarLap,H,mul_add,Finset.sum_add_distrib,Finset.mul_sum,
    show ∀ a b : ℝ, a * (ε * b) = ε * (a * b) from fun a b => mul_left_comm a ε b]

end Ricci5.LocalMetric.ShiftedSlice.Bochner
