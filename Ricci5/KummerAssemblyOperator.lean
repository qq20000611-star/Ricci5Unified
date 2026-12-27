import Ricci5.KummerReadContinuous

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A bounded family of assembled sources defines a family of bounded
operators. Center readings detect equality, so linearity follows from
linearity of the individual real coordinate tests. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem assembly_operator {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℕ → ℝ → X → PatchRows} {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {ν α δ : ℝ} {B : ℕ → ℝ} (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (f : X → ℕ → ℝ → TestSource P ν α)
    (hread : ∀ u n, ∀ b ∈ ball (1:ℝ) (1/2), ∀ y, ∀ x ∈ ball (p y).center δ,
      (p y).read P (ν+2) (TestSource.toForm (f u n b)) x = F n b u y x)
    (bounds : ∀ u n, ∀ b ∈ ball (1:ℝ) (1/2), ‖f u n b‖ ≤ B n * ‖u‖)
    (hB : ∀ n, 0 ≤ B n)
    (linear : ∀ n b y, ∀ x ∈ ball (p y).center δ, ∀ j, ∃ L : X →ₗ[ℝ] ℝ,
      ∀ u, L u = F n b u y x j) :
    ∃ A : ℕ → ℝ → X →L[ℝ] TestSource P ν α, ∀ n, ∀ b ∈ ball (1:ℝ) (1/2),
      ‖A n b‖ ≤ B n ∧ ∀ u, A n b u = f u n b := by
  let R (y : Resolved) := TestSource.patchReadCLM P (p y) ν α (p y).center
  have sep {s t : TestSource P ν α} (e : ∀ y j, R y s j = R y t j) : s = t :=
    TestSource.toForm_injective P ν α
      (patch_read_ext (ν:=ν+2) valid hd (fun y => funext (e y)))
  have make (n : ℕ) (b : ℝ) : ∃ A : X →L[ℝ] TestSource P ν α,
      b ∈ ball (1:ℝ) (1/2) → ‖A‖ ≤ B n ∧ ∀ u, A u = f u n b := by
    by_cases hb : b ∈ ball (1:ℝ) (1/2)
    · have test (y : Resolved) (j : I) : ∃ L : X →ₗ[ℝ] ℝ, ∀ u, R y (f u n b) j = L u := by
        obtain ⟨L,hL⟩ := linear n b y _ (mem_ball_self hd) j
        refine ⟨L,fun u => ?_⟩
        exact (congrFun (hread u n b hb y _ (mem_ball_self hd)) j).trans (hL u).symm
      let T : X →ₗ[ℝ] TestSource P ν α :=
        { toFun := fun u => f u n b
          map_add' := by
            intro u v
            apply sep
            intro y j
            obtain ⟨L,hL⟩ := test y j
            rw [map_add,Pi.add_apply,hL,hL,hL,map_add]
          map_smul' := by
            intro c u
            apply sep
            intro y j
            obtain ⟨L,hL⟩ := test y j
            rw [map_smul,Pi.smul_apply,hL,hL,map_smul]
            rfl }
      have bound (u : X) : ‖T u‖ ≤ B n * ‖u‖ := bounds u n b hb
      exact ⟨T.mkContinuous _ bound,fun _ =>
        ⟨ContinuousLinearMap.opNorm_le_bound _ (hB n) bound,fun _ => rfl⟩⟩
    · exact ⟨0,fun h => (hb h).elim⟩
  choose A hA using make
  exact ⟨A,hA⟩

end Ricci5.Kummer.RealGeometry
