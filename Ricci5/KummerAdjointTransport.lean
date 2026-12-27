import Ricci5.KummerAdjointDefinite

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

open private pf_transform from Ricci5.KummerGlobalMongeDensity

theorem adjointQ_sign (M : IndependentMarking) (i : ChartIndex) (p : C2)
    {x y : ChartDual} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 < M.adjointQ i p x ↔ 0 < M.adjointQ i p y := by
  let e : ChartDual ≃ₗ[ℝ] Module.Dual ℝ C2 := {
    toFun := fun v => v.toLinearMap
    invFun := fun v => v.toContinuousLinearMap
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have dim : 1 < Module.finrank ℝ ChartDual := by
    rw [e.finrank_eq,Subspace.dual_finrank_eq,components.finrank_eq]; simp
  have pc := (isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank dim) 0).isConnected.isPreconnected
  have step (v w : ChartDual) (hv : v ≠ 0) (hw : w ≠ 0)
      (hp : 0 < M.adjointQ i p v) : 0 < M.adjointQ i p w := by
    by_contra! hn
    obtain ⟨z,hz,he⟩ := pc.intermediate_value (a:=w) (b:=v) hw hv
      (M.adjointQ_cont i p).continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hn,hp.le⟩)
    exact M.adjointQ_ne i p hz he
  exact ⟨step x y hx hy,step y x hy hx⟩

theorem bracket_pull {A B : Two} {D : C2 →L[ℝ] C2}
    (hD : ∀ v w, A ![v,w] = B ![D v,D w]) (x y : ChartDual) :
    wedgeBracket A (x.comp D) (y.comp D) = D.toLinearMap.det * wedgeBracket B x y := by
  apply cross_transform (T:=D) _ hD
  intro v w
  rw [simpleTwo_eval,simpleTwo_eval]
  rfl

theorem ratio_pull {A B A' B' : Two} {D : C2 →L[ℝ] C2}
    (ha : ∀ v w, A ![v,w] = A' ![D v,D w]) (hb : ∀ v w, B ![v,w] = B' ![D v,D w])
    (h : formPf A ≠ 0) (h' : formPf A' ≠ 0) (x : ChartDual) :
    symRatio A B h (x.comp D) = (symRatio A' B' h' x).comp D := by
  apply ContinuousLinearMap.ext
  intro v
  have slot : twoSlot A v = (twoSlot A' (D v)).comp D := ContinuousLinearMap.ext (ha v)
  rw [ContinuousLinearMap.comp_apply,symRatio_apply,symRatio_apply,slot,bracket_pull hb]
  have e := pf_transform ha
  have ne : D.toLinearMap.det ≠ 0 := left_ne_zero_of_mul (e ▸ h)
  rw [e,mul_div_mul_left _ _ ne]

theorem adjointQ_chart (M : IndependentMarking) {y : Resolved} (F G : SurfaceFrame y)
    (hf : y ∈ F.index.active M.atlas.S) (hg : y ∈ G.index.active M.atlas.S) (x : ChartDual) :
    let D := fderiv ℝ (G.chart ∘ F.chart.symm) F.parameter.val
    M.adjointQ F.index F.parameter.val (x.comp D) =
      D.toLinearMap.det * M.adjointQ G.index G.parameter.val x := by
  intro D
  have eq (k) (v w) : M.blockForm F.index F.parameter.val k ![v,w] =
      M.blockForm G.index G.parameter.val k ![D v,D w] :=
    M.field_change_real (e:=component k) rfl F G hf hg v w
  rw [adjointQ_alt,adjointQ_alt,rowRatio,rowRatio,
    ratio_pull (eq 0) (eq 1) _ (M.block_pos G.index G.parameter.val 0).ne',bracket_pull (eq 2)]
end Ricci5.Kummer.Forms.IndependentMarking
