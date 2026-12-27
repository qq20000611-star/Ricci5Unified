import Ricci5.KummerBalancedForcing

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Normalized wedge products in every active frame, including the bolt.
The paired equation suffices for a positive orthonormal plane of closed forms. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Matrix

theorem correctedGram_frame (M : IndependentMarking) (A : Mat) {a : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) {y : Resolved} (G : SurfaceFrame y)
    (hg : y ∈ G.index.active M.atlas.S) (i j : Fin 3) :
    M.correctedGram A a y i j =
      formPfCross (M.correctedTest A a i G.index G.parameter.val)
        (M.correctedTest A a j G.index G.parameter.val) /
          (2 * Complex.normSq G.index.areaCoefficient) := by
  let F := M.atlas.frame y
  let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
  have nat (k) := (M.corrected_regular A ha k).natural F G (M.atlas.frame_active y) hg
  have h := cross_transform (T:=T) (nat i) (nat j)
  apply (div_eq_div_iff (area_nonzero F.index) (area_nonzero G.index)).mpr
  rw [h,area_jacobian F G]
  unfold T
  ring

theorem cross_commute (U V : Two) : formPfCross U V = formPfCross V U := by
  unfold formPfCross
  rw [add_comm U V]
  ring

theorem cross_diagonal (U : Two) : formPfCross U U = 2 * formPf U := by
  simp only [formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply]
  ring

theorem perfect_pairing {U : Fin 3 → Two} {d : ℝ}
    (h : ∀ i j, formPfCross (U i) (U j) = (1:Mat) i j * d) (v w : Period) :
    formPfCross (tripleMap U v) (tripleMap U w) = (v ⬝ᵥ w) * d := by
  have row (j : Fin 3) : formPfCross (tripleMap U v) (U j) = v j * d := by
    rw [cross_commute,cross_linear,h,h,h]
    fin_cases j <;> norm_num [Matrix.one_apply]
  rw [cross_linear,row,row,row,dotProduct,Fin.sum_univ_three]
  ring

theorem perfect_positive {U : Fin 3 → Two} {d : ℝ} (hd : 0 < d)
    (h : ∀ i j, formPfCross (U i) (U j) = (1:Mat) i j * d) (v : Period) (hv : v ≠ 0) :
    0 < formPf (tripleMap U v) := by
  have e := perfect_pairing h v v
  rw [cross_diagonal] at e
  have pos : 0 < v ⬝ᵥ v := by simpa using (dotProduct_self_star_pos_iff.mpr hv)
  linarith only [e,mul_pos pos hd]

theorem corrected_pairing (M : IndependentMarking) {A : Mat} {a : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) {y : Resolved} (hp : M.correctedGram A a y = 1)
    (G : SurfaceFrame y) (hg : y ∈ G.index.active M.atlas.S) (i j : Fin 3) :
    formPfCross (M.correctedTest A a i G.index G.parameter.val)
      (M.correctedTest A a j G.index G.parameter.val) =
        (1:Mat) i j * (2 * Complex.normSq G.index.areaCoefficient) := by
  apply (div_eq_iff (area_nonzero _)).mp
  rw [←M.correctedGram_frame A ha G hg,hp]

theorem corrected_positive (M : IndependentMarking) {A : Mat} {a : Potentials}
    (ha : ∀ i, SmoothCovector (a i)) {y : Resolved} (hp : M.correctedGram A a y = 1)
    (G : SurfaceFrame y) (hg : y ∈ G.index.active M.atlas.S) (v : Period) (hv : v ≠ 0) :
    0 < formPf (tripleMap (fun i => M.correctedTest A a i G.index G.parameter.val) v) := by
  have h := Complex.normSq_nonneg G.index.areaCoefficient
  exact perfect_positive (lt_of_le_of_ne (by positivity) (area_nonzero G.index).symm)
    (M.corrected_pairing ha hp G hg) v hv

end Ricci5.Kummer.Forms.IndependentMarking
