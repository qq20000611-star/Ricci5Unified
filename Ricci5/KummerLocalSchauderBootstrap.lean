import Ricci5.SchauderAffineJets
import Ricci5.KummerSchauderCoefficients
import Ricci5.KummerSchauderGain

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Interior regularity from the local two-point Monge equation. The input
is a twice differentiable potential on an open ball. All extended and
bounded versions of its jets are constructed in the proof. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function Filter Topology Metric
open scoped NNReal BoundedContinuousFunction
namespace Ricci5.Analysis
open Ricci5.Kummer.Forms Ricci5.Kummer.CanonicalForm Ricci5.Kummer.CapMetric
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Analysis.Parabolic.Euclidean
private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev e (i : Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ i
private abbrev hess (f : X → ℝ) := fderiv ℝ (fderiv ℝ f)
private local instance : NormedAddCommGroup (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem c3_of_local_monge_equations (f : X → ℝ) (D : X → RealJet) (p : X) {R C α : ℝ≥0}
    (hR : 0<R) (ha : 0<α) (h1 : α<1) (sm : ContDiffOn ℝ 2 f (ball p R))
    (hold : ∀ x∈ball p R, HolderNear (α:ℝ) (hess f) x)
    (dh : ∀ x∈ball p R, ∀ y∈ball p R, ‖D x-D y‖≤(C:ℝ)*dist x y^(α:ℝ))
    (ell : Matrix.PosDef (fun i j : Fin 4 => pairEntry (D p) (D p) i j))
    (eqn : ∀ y∈ball p R, ∀ z∈ball p R,
      ∑ i, ∑ j, pairEntry (D y) (D z) i j*(hess f y (e i) (e j)-hess f z (e i) (e j))=0) :
    ContDiffAt ℝ 3 f p := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => pairEntry (D p) (D p) i j
  have co := small_frozen_cofactor p ha h1 hR dh ell
  have radius : ∀ᶠ r : ℝ in 𝓝[>] 0, r<(R:ℝ)/4 := (gt_mem_nhds (show 0<(R:ℝ)/4 by positivity)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,params,rs,positive⟩ := (co.and (radius.and self_mem_nhdsWithin)).exists
  change 0<r at positive
  obtain ⟨K,M,small,x₀,coeff⟩ := params
  let F (x : X) := f (clippedChart p r x)-f p
  obtain ⟨sf,compact,hl⟩ := clipped_chart_jets p positive (show 3*r<(R:ℝ) by linarith) sm h1.le hold
  obtain ⟨u,du,H,uf,df,hf,d1,d2,G1,G2,g1,g2⟩ := bounded_jets_of_compact_potential sf compact h1.le hl
  change (u : X → ℝ)=F at uf
  change (H : X → X →L[ℝ] X →L[ℝ] ℝ)=hess F at hf
  let J (i j : Fin 4) := ‖A i j‖₊+M
  have inside (x : X) (hx : x∈ball (0:X) 2) : p+r • x∈ball p R := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg positive.le]
    have h := mem_ball_zero_iff.mp hx
    nlinarith
  have hj (x : X) (hx : x∈ball (0:X) 2) (i j : Fin 4) :
      H x (e i) (e j)=r^2*hess f (p+r • x) (e i) (e j) := by
    change (H : X → X →L[ℝ] X →L[ℝ] ℝ) x (e i) (e j)=_
    rw [hf]
    exact clipped_hessian_at p r hx ((sm _ (inside x hx)).contDiffAt (isOpen_ball.mem_nhds (inside x hx))) _ _
  have gain := third_derivative_from_translated_equations u du H d1 d2 ha h1 g1 g2 A ell
    (lt_trans small (by norm_num)) J
  have cu : ContDiffOn ℝ 3 (u : X → ℝ) (ball (0:X) (1/4)) := by
    apply gain
    intro v hv n
    let θ : ℝ := (1/2:ℝ)^n
    have th : 0≤θ := pow_nonneg (by norm_num) n
    have th1 : θ≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have sv : ‖θ • v‖≤1 := by
      rw [norm_smul,Real.norm_of_nonneg th]
      exact (mul_le_of_le_one_left (norm_nonneg _) th1).trans hv
    obtain ⟨a,ac⟩ := coeff (θ • v) sv
    refine ⟨a,x₀,fun i j => (ac i j).2.1,fun i j => ?_,fun i j => (ac i j).1,
      fun i j => (ac i j).2.2.1,fun x hx => ?_⟩
    · exact_mod_cast (ac i j).2.2.2.1
    · have hx' : x∈ball (0:X) 2 := ball_subset_ball (by norm_num) hx
      have hy : x+θ • v∈ball (0:X) 2 := by
        rw [mem_ball_zero_iff]; linarith [mem_ball_zero_iff.mp hx,norm_add_le x (θ • v)]
      have b := eqn _ (inside _ hy) _ (inside _ hx')
      rw [variableMatrixLap_apply]
      change ∑ i, ∑ j, a i j x*(θ⁻¹*(H (x+θ • v) (e i) (e j)-H x (e i) (e j)))=0
      calc
        _ = (θ⁻¹*r^2)*(∑ i, ∑ j, pairEntry (D (p+r • (x+θ • v))) (D (p+r • x)) i j*
                (hess f (p+r • (x+θ • v)) (e i) (e j)-hess f (p+r • x) (e i) (e j))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [(ac i j).2.2.2.2 _ (ball_subset_closedBall hx),hj _ hy,hj _ hx']
          ring
        _ = 0 := by rw [b,mul_zero]
  have z : (0:X)∈ball (0:X) (1/4) := mem_ball_self (by norm_num)
  apply rescale_derivative_back p positive f
  change ContDiffAt ℝ 3 F 0
  rw [←uf]
  exact (cu _ z).contDiffAt (isOpen_ball.mem_nhds z)

end Ricci5.Analysis
