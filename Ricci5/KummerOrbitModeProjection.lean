import Ricci5.KummerOrbitModeGram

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
open private pf_transform from Ricci5.KummerGlobalMongeDensity

def wedgeCoordinates (B : ChartTriple) (U : Two) : Period :=
  fun j => formPfCross (B j) U / (2*formPf (B 0))

def normalPart (B : ChartTriple) (U : Two) : Two :=
  U - tripleMap B (wedgeCoordinates B U)

variable {B C : ChartTriple} {U V : Two}

theorem normalPart_orth (h : UnitWedge B) (U : Two) : WedgeNormal B (normalPart B U) := by
  have e (j : Fin 3) : formPfCross (B j) (tripleMap B (wedgeCoordinates B U)) = formPfCross (B j) U := by
    have d (k l : Fin 3) : formPfCross (B k) (B l) = if k = l then 2*formPf (B 0) else 0 := by
      split
      · subst l;rw [cross_diagonal,h.equal k]
      · exact h.orth k l (by assumption)
    rw [cross_linear]
    fin_cases j <;> simp [d,wedgeCoordinates,h.pos.ne']
  intro j
  have sub := congrFun (map_sub (capSymbol B) U (tripleMap B (wedgeCoordinates B U))) j
  change 2 * formPfCross (normalPart B U) (B j) = 2 * formPfCross U (B j) -
    2 * formPfCross (tripleMap B (wedgeCoordinates B U)) (B j) at sub
  rw [cross_commute U,cross_commute (tripleMap _ _),e] at sub
  rw [cross_commute]
  linarith only [sub]

theorem normalPart_fixed (h : WedgeNormal B U) : normalPart B U = U := by
  have e : wedgeCoordinates B U = 0 := by funext j; simp [wedgeCoordinates,h j]
  rw [normalPart,e,map_zero,sub_zero]

theorem normalPart_negative (h : UnitWedge B) (U : Two) (ne : normalPart B U ≠ 0) :
    formPf (normalPart B U) < 0 := by
  have e j := (cross_commute _ _).trans (normalPart_orth h U j)
  exact negative_complement (tripleMap B) h.plane (fun v => by simp [cross_linear,e]) ne

theorem normalPart_pull (h : UnitWedge B) {T : C2 →L[ℝ] C2}
    (e : ∀ j v w, B j ![v,w] = C j ![T v,T w]) (f : ∀ v w, U ![v,w] = V ![T v,T w])
    (v w : C2) : normalPart B U ![v,w] = normalPart C V ![T v,T w] := by
  have d := pf_transform (T:=T) (e 0)
  have ne : T.toLinearMap.det ≠ 0 := left_ne_zero_of_mul (d ▸ h.pos.ne')
  have coeff : wedgeCoordinates B U = wedgeCoordinates C V := by
    funext j
    rw [wedgeCoordinates,wedgeCoordinates,cross_transform (T:=T) (e j) f,d,
      mul_left_comm (2:ℝ),mul_div_mul_left _ _ ne]
  rw [normalPart,normalPart,coeff,ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.sub_apply,f]
  let p := wedgeCoordinates C V
  change _ - (p 0 • B 0 + p 1 • B 1 + p 2 • B 2) ![v,w] =
    _ - (p 0 • C 0 + p 1 • C 1 + p 2 • C 2) ![T v,T w]
  simp only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,e]

theorem modePair_pull (h : UnitWedge B) (k : UnitWedge C) (s : wedgeSign B = 1)
    {T : C2 →L[ℝ] C2} (e : ∀ j v w, B j ![v,w] = C j ![T v,T w])
    (f : ∀ v w, U ![v,w] = V ![T v,T w]) (j : Fin 3) (v w : C2) :
    modePair B (normalPart B U) j v w = modePair C (normalPart C V) j (T v) (T w) := by
  have t := (h.sign_pull k (D:=T) e).symm.trans s
  rw [modePair_eval h s,modePair_eval k t,normalPart_pull h (T:=T) e f,
    h.quatField_eq,k.quatField_eq,h.quat_pull k (T:=T) e]

theorem mode_gram_positive (h : UnitWedge B) (U : Two) (ne : normalPart B U ≠ 0) (j : Fin 3) :
    0 < LinearMap.trace ℝ C2 (modeEnd B (normalPart B U) j * modeEnd B (normalPart B U) j) := by
  rw [mode_trace_same h (normalPart_orth h U) (normalPart_orth h U),cross_diagonal]
  exact div_pos (mul_pos_of_neg_of_neg (by norm_num)
    (mul_neg_of_pos_of_neg (by norm_num) (normalPart_negative h U ne))) h.pos

variable {M : IndependentMarking} {A : Mat} {a K q D H : ℝ} {u : ℕ → SmoothPotentialTriple}

theorem PointwiseSolution.mode_change (sol : M.PointwiseSolution A a K q D H u)
    (ori : M.OrientedMetric A u) {y : Resolved} (F G : SurfaceFrame y)
    (hf : y ∈ F.index.active M.atlas.S) (hg : y ∈ G.index.active M.atlas.S)
    (trans : ∀ v w, let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
      U ![v,w] = V ![T v,T w]) (j : Fin 3) (v w : C2) :
    let T := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
    let R := M.limitTriple A u F
    let S := M.limitTriple A u G
    modePair R (normalPart R U) j v w = modePair S (normalPart S V) j (T v) (T w) :=
  modePair_pull (sol.unit F hf) (sol.unit G hg)
    ((sol.sign_frame F hf).trans (ori.positiveSign y))
    (T:=fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val) (sol.natural F G hf hg) trans j v w

/-- Pointwise algebra for the 16 × 3 tensors. This statement makes no
harmonicity or divergence assumption on the input forms. -/
theorem PointwiseSolution.mode_algebra (sol : M.PointwiseSolution A a K q D H u)
    (ori : M.OrientedMetric A u) {y : Resolved} (F : SurfaceFrame y)
    (hf : y ∈ F.index.active M.atlas.S) (forms : Tip → Two) :
    let R := M.limitTriple A u F
    let Ω := fun b => normalPart R (forms b)
    let Z := fun b j => modeEnd R (Ω b) j
    ∀ b j, (∀ v w, tripleMetric R (Z b j v) w = tripleMetric R (Z b j w) v) ∧
      LinearMap.trace ℝ C2 (Z b j) = 0 ∧
      ∀ c k, LinearMap.trace ℝ C2 (Z b j * Z c k) =
        (1:Mat) j k * (-2 * formPfCross (Ω b) (Ω c) / Complex.normSq F.index.areaCoefficient) := by
  intro R Ω Z b j
  have h := sol.unit F hf
  have sig := (sol.sign_frame F hf).trans (ori.positiveSign y)
  have n (d) := normalPart_orth h (forms d)
  refine ⟨modePair_symmetric h sig (n b) j,modeEnd_trace h (n b) j,?_⟩
  intro c k
  have d := (div_eq_iff (area_nonzero F.index)).mp (sol.gram F hf 0 0)
  rw [cross_diagonal,Matrix.one_apply_eq] at d
  have e : formPf (R 0) = Complex.normSq F.index.areaCoefficient := by
    change 2 * formPf (R 0) = _ at d
    linarith
  rw [←e]
  exact mode_trace_gram h (n b) (n c) j k

end Ricci5.Kummer.Forms.IndependentMarking
