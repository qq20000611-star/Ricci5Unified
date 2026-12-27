import Ricci5.KummerOrbitMetricLists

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
open Metric


theorem jet_size_three {f : C2 → ChartTriple} {G : ℝ} (gp : 0 ≤ G)
    (sm : ∀ x, ContDiffAt ℝ ∞ f x)
    (bd : ∀ x ∈ modeBall, ∀ l : List C2, Short l → l.length ≤ 4 → ‖jetList l f x‖ ≤ G) :
    JetSize 3 f G := by
  refine ⟨fun x _ => (sm x).of_le (by simp),?_⟩
  intro l hs len x hx
  refine ⟨bd x hx l hs (by omega),?_⟩
  intro y hy
  rw [dist_eq_norm]
  apply (convex_ball (0:C2) (1/2)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (fun z _ => (jet_smooth l (sm z)).differentiableAt (by simp)) _ hy hx
  intro z hz
  apply ContinuousLinearMap.opNorm_le_of_unit_norm gp
  intro v hv
  have sh : Short (l ++ [v]) := by
    intro w hw
    rcases List.mem_append.mp hw with a|a
    · exact hs _ a
    rw [List.mem_singleton.mp a,hv]
  have e := bd z hz _ sh (by simp;omega)
  rw [jet_append] at e
  exact e

def matrixAct (A : Mat) : ChartTriple →L[ℝ] ChartTriple :=
  let _ := two_finite
  LinearMap.toContinuousLinearMap
    { toFun := fun B j => tripleMap B (A j)
      map_add' := by
        intro B C
        funext j
        simp only [tripleMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,smul_add]
        abel
      map_smul' := by
        intro c B
        funext j
        simp only [tripleMap,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_add,RingHom.id_apply]
        simp only [smul_comm c] }

theorem matrixAct_norm (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    {B : ChartTriple} {G : ℝ} (bd : ‖B‖ ≤ G) : ‖matrixAct A B‖ ≤ 6*G := by
  have gp := (norm_nonneg _).trans bd
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 6*G)).mpr
  intro j
  have a (k : Fin 3) : ‖A j k‖ ≤ 2 := by
    have l := M.normalizer_row_sq h hn det j
    simp only [dotProduct,Fin.sum_univ_three] at l
    rw [Real.norm_eq_abs,abs_le]
    fin_cases k <;> simp <;> constructor <;> nlinarith [sq_nonneg (A j 0),sq_nonneg (A j 1),sq_nonneg (A j 2)]
  have u (k) : ‖A j k • B k‖ ≤ 2*G := by
    rw [norm_smul]
    exact mul_le_mul (a k) ((norm_le_pi_norm B k).trans bd) (norm_nonneg _) (by norm_num)
  change ‖A j 0 • B 0 + A j 1 • B 1 + A j 2 • B 2‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (u 0) (u 1))) (u 2)).trans (by linarith))

theorem approximate_jets (M : IndependentMarking) {p : Labels} {s : Tip → Bool}
    (h : M.Realizes p s) (det : M.densityClose) {A : Mat} (hn : A * intersection p * Aᵀ = 1)
    (i : ChartIndex) (o : C2) (r t : ℝ) {G : ℝ} (gp : 0 ≤ G)
    (bd : ∀ x ∈ modeBall, ∀ l : List C2, Short l → l.length ≤ 4 →
      ‖jetList l (M.scaledFrame i o r t) x‖ ≤ G) :
    JetSize 3 (M.approximateTriple A i o r t) (6*G) := by
  have eq : M.approximateTriple A i o r t = matrixAct A ∘ M.scaledFrame i o r t := by
    funext x j
    rw [approximateTriple,axis,←M.plane_value]
    simp only [markedPlane,tripleMap,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul]
    rfl
  rw [eq]
  have sm := M.scaledFrame_smooth i o r t
  apply jet_size_three (by positivity) (fun x => (matrixAct A).contDiff.contDiffAt.comp x (sm x))
  intro x hx l hs hl
  rw [jet_linear l _ (sm x)]
  exact M.matrixAct_norm h det hn (bd x hx l hs hl)

theorem flat_jets_size :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ (M : IndependentMarking) (w : Torus) (o : C2)
      {r : ℝ}, 0 < r → ∀ x, ∀ l : List C2, ‖jetList l (M.scaledFrame (.window w) o r r) x‖ ≤ F := by
  obtain ⟨F,fp,bd⟩ := flat_frame_size
  refine ⟨F,fp,?_⟩
  intro M w o r hr x l
  cases l with
  | nil => exact bd M w o hr x
  | cons v l =>
    let B := M.scaledFrame (.window w) o r r
    have e : B = fun _ => B 0 := by
      funext z j
      exact congrArg (liftTwo r r) (flat_marked M M w w _ _ _)
    have k : along v B = 0 := by
      funext z
      unfold along
      rw [e,fderiv_const_apply]
      rfl
    change ‖jetList l (along v B) x‖ ≤ F
    rw [k,jet_zero]
    simpa using fp

end Ricci5.Kummer.Forms.IndependentMarking
