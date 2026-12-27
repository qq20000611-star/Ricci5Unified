import Ricci5.KummerPhysicalSolver
import Ricci5.KummerBallUniqueness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Shrinking all solution balls leaves the underlying covector unchanged.
The target norm can only decrease. The global uniqueness theorem applied
on the smaller atlas rules out additional classical solutions there. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ d B : ℝ}

theorem ChartSolution.on_smaller {u f : OneForm} (h : ChartSolution P p ν δ u f)
    (hd : 0 < d) (le : d ≤ δ) : ChartSolution P p ν d u f := by
  refine ⟨?_,fun y _ hx => h.regular y (ball_subset_ball le hx),
    fun y x hx => h.equation y x (ball_subset_ball le hx)⟩
  intro y
  obtain ⟨based,center,dom⟩ := h.valid y
  exact ⟨based,center.trans (by simpa only [one_div] using one_div_le_one_div_of_le hd le),
    (closedBall_subset_closedBall le).trans dom⟩

theorem TargetBound.on_smaller {u : OneForm} (h : TargetBound P p ν α δ B u)
    (le : d ≤ δ) : TargetBound P p ν α d B u :=
  ⟨h.nonneg,h.sup,fun y r hr => h.localBound y r (hr.trans_le le)⟩

def PhysicalSolver.on_smaller (L : PhysicalSolver P ν α δ B) (hd : 0 < d)
    (le : d ≤ δ) : PhysicalSolver P ν α d B := by
  let T : TestSource P ν α →ₗ[ℝ] WeightedC2 P L.patch ν α d := {
    toFun f := WeightedC2.ofBound ((L.solve f).bound.on_smaller le)
    map_add' f g := by
      apply WeightedC2.toForm_injective P L.patch ν α d
      rw [map_add WeightedC2.toForm]
      change WeightedC2.toForm (L.solve (f+g)) =
        WeightedC2.toForm (L.solve f) + WeightedC2.toForm (L.solve g)
      rw [map_add,map_add]
    map_smul' t f := by
      apply WeightedC2.toForm_injective P L.patch ν α d
      rw [RingHom.id_apply,map_smul WeightedC2.toForm]
      change WeightedC2.toForm (L.solve (t • f)) = t • WeightedC2.toForm (L.solve f)
      rw [map_smul,map_smul] }
  have est (f : TestSource P ν α) : ‖T f‖ ≤ B * ‖f‖ :=
    (WeightedC2.ofBound_norm_le ((L.solve f).bound.on_smaller le)).trans
      (L.solve.le_of_opNorm_le L.norm_le f)
  have nn := (norm_nonneg _).trans L.norm_le
  refine ⟨L.patch,T.mkContinuous _ est,ContinuousLinearMap.opNorm_le_bound _ nn est,?_⟩
  intro f u
  have cl := ((L.spec f _).mpr rfl).on_smaller hd le
  change ChartSolution P L.patch ν d u (TestSource.toForm f) ↔
    u = WeightedC2.toForm (L.solve f)
  exact ⟨fun hu => hu.unique cl hd, fun e => e.symm ▸ cl⟩

theorem cut_small_patch_solver (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ B : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1/4 ∧ 0 < B ∧
      ∀ P : BackgroundScale, SmallScale P ε → Nonempty (PhysicalSolver P ν α δ B) := by
  obtain ⟨ε,r,K,he,hr,_,hK,solve⟩ := cut_physical_solver lo hi ha hb
  have hd : 0 < min r (1/4) := lt_min hr (by norm_num)
  refine ⟨ε,min r (1/4),K,he,hd,min_le_right _ _,hK,?_⟩
  intro Q small
  obtain ⟨L⟩ := solve Q small
  exact ⟨L.on_smaller hd (min_le_left _ _)⟩

end Ricci5.Kummer.RealGeometry
