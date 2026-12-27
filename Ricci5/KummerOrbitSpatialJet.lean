import Ricci5.KummerOrbitSpatialCover
import Ricci5.KummerMultiBoxNorm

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


local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem direction_list {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : C2 → E} {U : Set C2} (op : IsOpen U) (sm : ContDiffOn ℝ 3 f U)
    {n : ℕ} (hn : n ≤ 3) (v : Fin n → C2) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ l : List C2, Short l ∧ l.length = n ∧
      ∀ x ∈ U, iteratedFDeriv ℝ n f x v = jetList l f x := by
  induction n with
  | zero => exact ⟨[],by simp [Short],rfl,fun x _ => iteratedFDeriv_zero_apply v⟩
  | succ n ih =>
    obtain ⟨l,hs,hl,eq⟩ := ih (by omega) (Fin.tail v) (fun i => hv i.succ)
    refine ⟨l ++ [v 0],?_,by simp [hl],?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with a|a
      · exact hs _ a
      rw [List.mem_singleton.mp a]
      exact hv 0
    intro x hx
    have e : (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) =ᶠ[𝓝 x] jetList l f :=
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ U from op.mem_nhds hx) fun y hy => eq y hy
    have d := (sm.contDiffAt (op.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m:=n) (by exact_mod_cast (show n < 3 by omega))
    rw [d.iteratedFDeriv_succ_apply_left',e.fderiv_eq,jet_append]
    rfl

def SpatialBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C2 → E) (D : ℝ) : Prop :=
  let U := ball (0:C2) (1/2)
  ContDiffOn ℝ 3 f U ∧ ∀ n : ℕ, n ≤ 3 → ∀ x ∈ U,
    ‖iteratedFDeriv ℝ n f x‖ ≤ D ∧ ∀ y ∈ U, ∀ α ∈ Ioc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖ ≤ D * dist x y ^ α

theorem spatial_of_lists {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : C2 → E} {D : ℝ} (dp : 0 ≤ D) (sm : ContDiffOn ℝ 3 f (ball (0:C2) (1/2)))
    (h : ∀ l : List C2, Short l → l.length ≤ 3 → ∀ x ∈ ball (0:C2) (1/2),
      ‖jetList l f x‖ ≤ D ∧ ∀ y ∈ ball (0:C2) (1/2),
        dist (jetList l f x) (jetList l f y) ≤ D * dist x y) :
    SpatialBound f D := by
  refine ⟨sm,?_⟩
  intro n hn x hx
  constructor
  · apply multi_norm_of_unit_ball
    intro v hv
    obtain ⟨l,hs,hl,e⟩ := direction_list isOpen_ball sm hn v hv
    rw [e x hx]
    exact (h l hs (hl.trans_le hn) x hx).1
  intro y hy α hα
  apply multi_norm_of_unit_ball
  intro v hv
  obtain ⟨l,hs,hl,e⟩ := direction_list isOpen_ball sm hn v hv
  rw [_root_.sub_apply,e x hx,e y hy,←dist_eq_norm]
  have lt : dist x y ≤ 1 := by
    have a := mem_ball.mp hx
    have b := mem_ball.mp hy
    linarith [dist_triangle_right x y 0]
  apply ((h l hs (hl.trans_le hn) x hx).2 y hy).trans
  apply mul_le_mul_of_nonneg_left _ dp
  simpa using Real.rpow_le_rpow_of_exponent_ge' (dist_nonneg (x:=x) (y:=y)) lt hα.1.le hα.2

end Ricci5.Kummer.Forms.IndependentMarking
