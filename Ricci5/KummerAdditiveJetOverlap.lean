import Ricci5.KummerUniformAdditiveOverlap
import Ricci5.KummerAdditiveFieldSmooth
import Ricci5.KummerFixedOverlapJets

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The mixed jet identities hold on a single spatial neighbourhood
for all orders and directions. No uniformity is obtained by taking
an infinite intersection of germs. -/
noncomputable section
open Set Filter Topology Function Matrix Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder
open Schauder.SecondOrder.Change LocalMetric.ShiftedSlice
open GaugeWeight

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ m ν α ρ : ℝ}

def AdditiveJetOverlap (m ρ : ℝ) (h : Tip → ℝ) (w : (Tip → ℝ) → WeightedC2 P p ν α δ) : Prop :=
  ∀ y, ∀ x ∈ ball (p y).center (δ/2), ∀ z F, F x ∈ ball (p z).center (δ/2) →
    PatchPair P p y z F x →
    ∀ᶠ r in 𝓝 x, ∀ u ∈ ball (0 : Tip → ℝ) ρ, ∀ n, ∀ d : Fin n → (Tip → ℝ),
      jac F r *ᵥ (iteratedFDeriv ℝ n (fun v => additiveShift m v (w v) y r) u d) =
        iteratedFDeriv ℝ n (fun v => additiveShift m v (w v) z (F r)) u d ∧
      (p y).scale P ^ 2 • (Matrix.of fun i j =>
        iteratedFDeriv ℝ n (fun v => additiveHorizontal m v h (w v) y r i j) u d) =
      (jac F r)ᵀ * ((p z).scale P ^ 2 • (Matrix.of fun i j =>
        iteratedFDeriv ℝ n (fun v => additiveHorizontal m v h (w v) z (F r) i j) u d)) * jac F r

theorem UniformAdditiveOverlap.mono (law : UniformAdditiveOverlap m P p ν α δ ρ)
    {σ : ℝ} (sub : σ ≤ ρ) : UniformAdditiveOverlap m P p ν α δ σ := by
  intro y x hx z F hy tr
  filter_upwards [law y x hx z F hy tr] with r hr
  exact fun u hu => hr u (ball_subset_ball sub hu)

set_option maxHeartbeats 2700000 in
theorem UniformAdditiveOverlap.jets (law : UniformAdditiveOverlap m P p ν α δ ρ)
    (hd : 0 < δ) (h : Tip → ℝ) (w : (Tip → ℝ) → WeightedC2 P p ν α δ)
    (smooth : ∀ u ∈ ball (0 : Tip → ℝ) ρ, ∀ y, ∀ x ∈ ball (p y).center (δ/2),
      ContDiffAt ℝ (⊤ : ℕ∞) (fun v => additiveShift m v (w v) y x) u ∧
      ∀ i j : I, ContDiffAt ℝ (⊤ : ℕ∞) (fun v => additiveHorizontal m v h (w v) y x i j) u) :
    AdditiveJetOverlap m ρ h w := by
  intro y x hx z F hy tr
  have sub := (half_lt_self hd).le
  have e := law y x (ball_subset_ball sub hx) z F (ball_subset_ball sub hy) tr
  filter_upwards [e,tr.interior hx hy] with r er hr
  intro u hu n d
  obtain ⟨sy,ky⟩ := smooth u hu y r hr.1
  have kz := (smooth u hu z (F r) hr.2.1).2
  constructor
  · refine fixed_vector_jets (J:=jac F r) (n:=n) (f:=fun v => additiveShift m v (w v) y r)
      (g:=fun v => additiveShift m v (w v) z (F r)) (sy.of_le (by simp)) ?_ d
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv using (er v hv h (w v)).1
  · refine fixed_congruence_jets (J:=jac F r) (n:=n) (f:=fun v => additiveHorizontal m v h (w v) y r)
      (g:=fun v => additiveHorizontal m v h (w v) z (F r))
      (fun i j => (ky i j).of_le (by simp)) (fun i j => (kz i j).of_le (by simp)) ?_ d
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv using (er v hv h (w v)).2

end Ricci5.Kummer.RealGeometry
