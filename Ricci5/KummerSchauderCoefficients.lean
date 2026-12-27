import Ricci5.KummerScaledCofactor
import DifferentialGeometry.Analysis.Schauder.Elliptic.VariableCoefficient.BallInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The frozen coefficient hypotheses for the interior Euclidean Schauder
estimate. The freezing matrix and all upper bounds are independent of the
translation of the Hessian. -/
noncomputable section
open Set Filter Function Topology Metric
open scoped NNReal
namespace Ricci5.Kummer.Forms
open Ricci5.Analysis DifferentialGeometry.Analysis.Schauder CapMetric CanonicalForm MetricRigidity
private abbrev X := EuclideanSpace ℝ (Fin 4)

private theorem distHolder {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {C α : ℝ≥0} (hd : ∀ x y, dist (f x) (f y)≤(C:ℝ)*dist x y^(α:ℝ)) :
    HolderWith C α f := by
  intro x y
  rw [edist_nndist,edist_nndist,←ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ←ENNReal.coe_mul,ENNReal.coe_le_coe,←NNReal.coe_le_coe]
  simpa only [coe_nndist,NNReal.coe_mul,NNReal.coe_rpow] using hd x y

theorem small_frozen_cofactor {D : X → RealJet} (p : X) {α C R : ℝ≥0}
    (ha : 0<α) (h1 : α<1) (hR : 0<R)
    (hold : ∀ x∈ball p R, ∀ y∈ball p R, ‖D x-D y‖≤(C:ℝ)*dist x y^(α:ℝ))
    (hA : Matrix.PosDef (fun i j : Fin 4 => pairEntry (D p) (D p) i j)) :
    let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => pairEntry (D p) (D p) i j
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ K M : ℝ≥0,
      spdLaplacianSchauderDefectConst A hA α (16*(M+K)) (16*M)<1/2 ∧
      ∃ x₀ : X, ∀ v : X, ‖v‖≤1 →
        ∃ a : Fin 4 → Fin 4 → BoundedContinuousFunction X ℝ, ∀ i j,
          HolderWith K α (a i j : X → ℝ) ∧ (a i j) x₀=A i j ∧
          (∀ x, ‖(a i j) x₀-(a i j) x‖≤(M:ℝ)) ∧ ‖a i j‖≤‖A i j‖+(M:ℝ) ∧
          ∀ x∈closedBall (0:X) 1, (a i j) x=pairEntry (D (p+r • (x+v))) (D (p+r • x)) i j := by
  intro A
  let W : ℝ≥0 := C*(4:ℝ≥0)^(α:ℝ)
  let L : ℝ≥0 := C/2+W
  let d := spdLaplacianSchauderDefectConst A hA α (16*(W+L)) (16*W)
  have apos : 0<(α:ℝ) := ha
  have tend : Tendsto (fun r : ℝ => r^(α:ℝ)*(d:ℝ)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow apos.ne'] using
      ((Real.continuousAt_rpow_const (0:ℝ) (α:ℝ) (Or.inr apos.le)).tendsto.mul_const (d:ℝ))
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r^(α:ℝ)*(d:ℝ)<1/2 := (tend.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)).filter_mono nhdsWithin_le_nhds
  have radius : ∀ᶠ r : ℝ in 𝓝[>] 0, r<(R:ℝ)/4 := (gt_mem_nhds (show (0:ℝ)<(R:ℝ)/4 by positivity)).filter_mono nhdsWithin_le_nhds
  filter_upwards [small,radius,self_mem_nhdsWithin] with r rd rr hr
  change 0<r at hr
  let c : ℝ≥0 := ⟨r^(α:ℝ),Real.rpow_nonneg hr.le _⟩
  refine ⟨c*L,c*W,?_,EuclideanSpace.single (0:Fin 4) (3:ℝ),?_⟩
  · rw [show 16*(c*W+c*L)=c*(16*(W+L)) by ring,show 16*(c*W)=c*(16*W) by ring,
      spdLaplacianSchauderDefectConst_nnreal_mul]
    exact_mod_cast rd
  · intro v hv
    let e (i j : Fin 4) := freezeOutside (0:X) (A i j)
      (fun x => pairEntry (D (p+r • (x+v))) (D (p+r • x)) i j)
    have eM : ((c*W:ℝ≥0):ℝ)=(C:ℝ)*(4*r)^(α:ℝ) := by
      rw [NNReal.coe_mul,show (c:ℝ)=r^(α:ℝ) from rfl]; simp only [W,NNReal.coe_mul,NNReal.coe_rpow,NNReal.coe_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤4) hr.le]; ring
    have eK : ((c*L:ℝ≥0):ℝ)=((C:ℝ)/2)*r^(α:ℝ)+(C:ℝ)*(4*r)^(α:ℝ) := by
      rw [NNReal.coe_mul,show (c:ℝ)=r^(α:ℝ) from rfl]; simp only [L,W,NNReal.coe_add,NNReal.coe_div,NNReal.coe_mul,NNReal.coe_rpow,NNReal.coe_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤4) hr.le]; ring
    have bounds i j := scaled_cofactor_extension p ha.le h1.le C.coe_nonneg hr
      (show 4*r<(R:ℝ) by linarith) hold v hv i j
    have ho (i j : Fin 4) : HolderWith (c*L) α (e i j) := by
      apply distHolder
      intro x y
      rw [eK,Real.dist_eq]
      exact (bounds i j).2.1 x y
    have ez (i j : Fin 4) (x : X) : ‖e i j x‖≤‖A i j‖+(c*W:ℝ≥0) := by
      have b := (bounds i j).1 x
      rw [eM]
      change |e i j x - A i j|≤_ at b
      simpa [Real.norm_eq_abs] using (abs_sub_abs_le_abs_sub (e i j x) (A i j)).trans b |> (sub_le_iff_le_add.mp ·) |>.trans_eq (add_comm _ _)
    let a (i j : Fin 4) := BoundedContinuousFunction.ofNormedAddCommGroup (e i j)
      ((ho i j).continuous ha) _ (ez i j)
    refine ⟨a,fun i j => ?_⟩
    have atBase : (a i j) (EuclideanSpace.single (0:Fin 4) (3:ℝ))=A i j :=
      (bounds i j).2.2.2 _ (by norm_num [EuclideanSpace.norm_single])
    refine ⟨ho i j,atBase,fun x => ?_,BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) (ez i j),
      (bounds i j).2.2.1⟩
    rw [atBase,norm_sub_rev,eM,Real.norm_eq_abs]
    exact (bounds i j).1 x

end Ricci5.Kummer.Forms
