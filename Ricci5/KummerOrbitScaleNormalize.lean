import Ricci5.KummerOrbitScaleEquation

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instScaleNormalizeTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι : Type} {W X : ι → C2 → ChartTriple} {δ : ι → ℝ}

def removeWeight (δ : ι → ℝ) (X : ι → C2 → ChartTriple) (i : ι) := (δ i)⁻¹ • X i

def restoreWeight (δ : ι → ℝ) (i : ι) : ChartTriple →L[ℝ] ChartTriple :=
  δ i • ContinuousLinearMap.id ℝ ChartTriple

def backgroundRow (V : ChartTriple) : CoupledRows :=
  (rhsMap V).comp (ContinuousLinearMap.inr ℝ ChartTriple ChartTriple)

def scaledForcing (δ : ι → ℝ) (W : ι → C2 → ChartTriple) (i : BallDirections ι) (x : C2) :=
  (δ i.1)⁻¹ • tangentRhs ((W i.1 x,0),dirField W i x)

theorem backgroundRow_smooth : ContDiff ℝ ∞ backgroundRow := by
  let _ := two_finite
  apply contDiff_clm_apply_iff.mpr
  intro p
  exact tangentRhs_smooth.comp (contDiff_const (c:=((0:ChartTriple),p)) |>.prodMk contDiff_id)

theorem scaled_rhs (W X V : ChartTriple) (c : ℝ) :
    c • tangentRhs ((W,X),V) =
      c • tangentRhs ((W,0),V) + backgroundRow V (c • X) := by
  have eq : (W,X) = (W,(0:ChartTriple)) + ((0:ChartTriple),X) := by simp
  change c • (rhsMap V (W,X)) = c • (rhsMap V (W,0)) + rhsMap V (0,c • X)
  rw [eq,map_add,smul_add,←map_smul,←map_smul]
  simp

theorem removeWeight_closed (δ : ι → ℝ) (cl : ∀ i, RowsClosed (X i)) (i : ι) :
    RowsClosed (removeWeight δ X i) := by
  intro j x hx
  obtain ⟨sm,eq,_⟩ := cl i j x hx
  refine ⟨sm.const_smul ((δ i)⁻¹),?_,fderiv_const_apply _⟩
  change extDeriv ((δ i)⁻¹ • rowField (X i) j) x = 0
  rw [extDeriv_smul,eq,smul_zero]

theorem removeWeight_low (dp : ∀ i, 0 < δ i) (cl : ∀ i, RowsClosed (X i))
    {K : ℝ} (low : ∀ i x, x ∈ modeBall → ∀ n ≤ 4,
      ‖iteratedFDeriv ℝ n (X i) x‖ ≤ K * δ i) :
    UniformJetSup (removeWeight δ X) 4 := by
  intro r hr
  refine ⟨K^2,sq_nonneg _,?_⟩
  intro i l hs hl x hx
  have h := closedBall_subset_ball hr.2 hx
  obtain ⟨m,hm,_,v,hv,e⟩ := all_list_directions
    (f:=X i) (fun y hy => ((cl i).reg y hy).contDiffWithinAt) l hs hl
  have b : ‖jetList l (X i) x‖ ≤ K * δ i := by
    rw [e x h]
    let L := iteratedFDeriv ℝ m (X i) x
    exact (L.le_opNorm v).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hv j))).trans (low i x h m hm))
  change ‖jetList l (restoreWeight (fun j => (δ j)⁻¹) i ∘ X i) x‖ ^ 2 ≤ _
  rw [jet_linear l _ ((cl i).reg x h)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖(δ i)⁻¹ • jetList l (X i) x‖ ≤ K
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (dp i)),inv_mul_le_iff₀ (dp i),mul_comm]
  exact b


theorem normalize_equation (dp : ∀ i, 0 < δ i) {D K : ℝ} (db : ∀ i, δ i ≤ D)
    (sys : InteriorSystem (fun i x => coupledSymbol (W i x) (X i x)) X)
    (low : ∀ i x, x ∈ modeBall → ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (X i) x‖ ≤ K * δ i)
    (sw : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (W i) x)
    (w : ∀ n, UniformJetSup W n)
    (src : ∀ n, UniformMass (scaledForcing δ W) n)
    (eq : ∀ i : BallDirections ι, ∀ x ∈ modeBall, ∀ j,
      balanceVariation j (W i.1 x) (X i.1 x) (dirField W i x) (dirField X i x) = 0) :
    ScaleEquation W (removeWeight δ X) (restoreWeight δ)
      (fun i x => backgroundRow (dirField W i x)) (scaledForcing δ W) := by
  have sym : scaledSymbol W (removeWeight δ X) (restoreWeight δ) =
      fun i x => coupledSymbol (W i x) (X i x) := by
    funext i x
    change coupledSymbol _ (δ i • (δ i)⁻¹ • X i x) = _
    rw [smul_inv_smul₀ (dp i).ne']
  have dw (i : BallDirections ι) (x) (hx : x ∈ modeBall) :
      ContDiffAt ℝ ∞ (dirField W i) x := jet_smooth [i.2.val] (sw i.1 x hx)
  have sq (i : BallDirections ι) (x) (hx : x ∈ modeBall) :=
    backgroundRow_smooth.contDiffAt.comp x (dw i x hx)
  refine ⟨?_,removeWeight_low dp sys.closed low,⟨D,?_⟩,sw,sq,?_,w,?_,src,?_⟩
  · rw [sym]
    exact ⟨sys.reg,removeWeight_closed δ sys.closed,sys.cover⟩
  · intro i
    apply (restoreWeight δ i).opNorm_le_bound ((dp i).le.trans (db i))
    intro z
    change ‖δ i • z‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (dp i)]
    exact mul_le_mul_of_nonneg_right (db i) (norm_nonneg _)
  · intro i x hx
    exact (tangentRhs_smooth.contDiffAt.comp x
      (((sw i.1 x hx).prodMk (contDiffAt_const (c:=(0:ChartTriple)))).prodMk (dw i x hx))).const_smul _
  · intro n
    have c := (w (n+1)).directions.compact (fun i x hx => (dw i x hx).contDiffWithinAt)
    exact (c.post backgroundRow_smooth).sup (fun i x hx => (sq i x hx).contDiffWithinAt)
  intro i x hx
  rw [sym]
  have dy : dirField (removeWeight δ X) i x = (δ i.1)⁻¹ • dirField X i x :=
    jet_linear [i.2.val] (restoreWeight (fun j => (δ j)⁻¹) i.1) ((sys.closed i.1).reg x hx)
  rw [dy,map_smul,tangentRhs_eq (eq i x hx)]
  exact scaled_rhs _ _ _ _

end Ricci5.Kummer.Forms.IndependentMarking
