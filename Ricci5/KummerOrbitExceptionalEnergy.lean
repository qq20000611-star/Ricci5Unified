import Ricci5.KummerOrbitExceptionalApprox

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {V : WedgeTest}
variable {p : Labels} {s : Tip → Bool}

theorem PointwiseSolution.correction_square (sol : M.PointwiseSolution A a K q D H u)
    (h : M.Realizes p s) (w : RealCovector) (y : Resolved) :
    M.correctionRows u w y ⬝ᵥ M.correctionRows u w y ≤
      M.exactEnergy w y * M.frameDensity y (M.atlasLimit u y) := by
  let F := M.atlas.frame y
  let v (n : ℕ) (j : Fin 3) := M.testMoment w (exactTest ((u n).val j)) y
  have c := (sol.convergence F).limit
  have t (j) : Tendsto (fun n => v n j) atTop (𝓝 (M.correctionRows u w y j)) :=
    framePair_limit F (tendsto_const_nhds (x:=exactTest w F.index F.parameter.val))
      (tendsto_pi_nhds.mp c j)
  have l : Tendsto (fun n => v n ⬝ᵥ v n) atTop
      (𝓝 (M.correctionRows u w y ⬝ᵥ M.correctionRows u w y)) :=
    tendsto_finsetSum _ fun j _ => (t j).mul (t j)
  apply le_of_tendsto_of_tendsto l (((M.frameDensity_cont y).continuousAt.tendsto.comp c).const_mul
    (M.exactEnergy w y))
  filter_upwards with n
  change v n ⬝ᵥ v n ≤ M.exactEnergy w y * M.tripleEnergy (u n).val y
  rw [tripleEnergy,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    simpa only [sq,v] using M.exact_pair_cauchy h w ((u n).val j) y

theorem correction_sub (M : IndependentMarking) (u : ℕ → SmoothPotentialTriple)
    {w z : RealCovector} (hw : SmoothCovector w) (hz : SmoothCovector z) (y : Resolved) :
    M.correctionRows u (z-w) y = M.correctionRows u z y - M.correctionRows u w y := by
  funext j
  simp only [correctionRows,Pi.sub_apply,exactTest_sub_frame hz hw]
  apply eq_sub_iff_add_eq.mpr
  rw [←framePair_add,sub_add_cancel]

def rowSquare (v : Period) := v ⬝ᵥ v

theorem PointwiseSolution.data_difference (sol : M.PointwiseSolution A a K q D H u)
    (h : M.Realizes p s) (hn : A * intersection p * Aᵀ = 1)
    (b : Tip) (v : Period) {w z : RealCovector} (hw : SmoothCovector w)
    (hz : SmoothCovector z) (y : Resolved) :
    rowSquare (M.representativeData A u b v w y - M.representativeData A u b v z y) ≤
      M.exactEnergy (z-w) y * M.frameDensity y (M.atlasLimit u y) := by
  rw [representativeData,representativeData,←Matrix.mulVec_sub,sub_sub_sub_cancel_left,
    ←M.correction_sub u hw hz]
  exact (normalizer_inverse_nonexpansive hn _).trans (sol.correction_square h _ _)

theorem rowSquare_add (v w : Period) :
    rowSquare (v+w) ≤ 2 * rowSquare v + 2 * rowSquare w := by
  have nn : 0 ≤ (v-w) ⬝ᵥ (v-w) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub] at nn
  unfold rowSquare
  rw [add_dotProduct,dotProduct_add,dotProduct_add]
  linarith

theorem rowSquare_le {v : Period} {ε : ℝ} (h : ∀ j, |v j| ≤ ε) : rowSquare v ≤ 3 * ε^2 := by
  have b (j) : v j * v j ≤ ε^2 := by
    rw [←sq,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h j) _
  simpa [rowSquare,dotProduct] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => b j)

end Ricci5.Kummer.Forms.IndependentMarking
