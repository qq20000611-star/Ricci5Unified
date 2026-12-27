import Ricci5.KummerUniformValueTests
import Ricci5.KummerCenterWeight
import Ricci5.KummerPatchBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Reduction of the full, background-uniform chart comparison to
nearby pairs of points. The comparison constant is chosen before the
background and the atlas. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

def NearComparison (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν α s θ C : ℝ) : Prop :=
  ∀ {B : ℝ} {f : OneForm}, 0 ≤ B → PatchBound P p ν α s B f → NearTests P ν α θ (C*B) f

variable {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ s θ C K : ℝ}

theorem PatchComparison.near (h : PatchComparison P p ν α s C) (θ : ℝ) :
    NearComparison P p ν α s θ C :=
  fun hB b => (h hB b).near θ

/-- The choice of a small fraction θ costs only a factor in the
far-pair estimate. The bound K concerns reference inverse matrices at
the centers alone. -/
theorem uniform_patch_comparison (hd : 0 < δ) (lo : 0 < ν) (ha : 0 ≤ α)
    (ht : 0 < θ) (hk : 0 ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      {s C : ℝ}, P.a ≤ 1 → (∀ y, (p y).valid P y δ) →
      (∀ y (i j : I), |((p y).metric P (p y).center)⁻¹ i j| ≤ K) → 0 ≤ s →
      NearComparison P p ν α s θ C → PatchComparison P p ν α s (max D C) := by
  obtain ⟨M,hm,weight⟩ := uniform_center_weight hd lo hk
  obtain ⟨L,hl,tests⟩ := uniform_tests_of_near lo ha ht
  refine ⟨L*M,mul_pos (zero_lt_one.trans_le hl) hm,?_⟩
  intro Q q r F small valid inv hr near B u hB b
  have w := weight small valid inv hB (fun y j => (b y j).sup _ (mem_closedBall_self hr))
  rw [max_mul_of_nonneg _ _ hB,mul_assoc]
  exact tests (mul_nonneg hm.le hB) w (near hB b)

end Ricci5.Kummer.RealGeometry
