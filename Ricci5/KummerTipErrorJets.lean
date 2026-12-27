import Ricci5.KummerPeriodMetricBox
import Ricci5.KummerSmallFrechetBounds

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Every derivative in the independent tip parameters retains the
fourth-power decay of the cut metric error. For the Lipschitz bound
we take the spatial difference before composing with the tip scale. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight GaugeWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

theorem tip_error_jets {δ : ℝ} (hd : 0 < δ) (le : δ ≤ 1/4) (D : ℕ → ℝ) :
    ∃ (r : ℝ) (C : ℕ → ℝ), 0 < r ∧ (∀ n, 0 < C n) ∧
    ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) →
      ∀ (φ : (Tip → ℝ) → ℝ) (u : Tip → ℝ), φ u ∈ ball (1:ℝ) (1/2) →
        ContDiffAt ℝ (⊤ : ℕ∞) φ u → (∀ n, ‖iteratedFDeriv ℝ n φ u‖ ≤ D n) →
      ∀ y i j, ∀ x ∈ ball (p y).center δ,
        ContDiffAt ℝ (⊤ : ℕ∞) (fun v => areaEntryError P (p y) i j (φ v,x)) u ∧
        ∀ n, ‖iteratedFDeriv ℝ n (fun v => areaEntryError P (p y) i j (φ v,x)) u‖ ≤
          C n * (P.a / radiusAt P.a y)^4 ∧
        ∀ z ∈ ball (p y).center δ,
          ‖iteratedFDeriv ℝ n (fun v => areaEntryError P (p y) i j (φ v,x) -
            areaEntryError P (p y) i j (φ v,z)) u‖ ≤
          C n * ((P.a / radiusAt P.a y)^4 * dist x z) := by
  obtain ⟨r,hr,est⟩ := area_error_decay hd le
  choose M _ bound using fun k : ℕ => est (List.replicate k none)
  refine ⟨min r capScaleThreshold,frechetCompCost D M,
    lt_min hr capScaleThreshold_pos,frechetCompCost_pos D M,?_⟩
  intro P p small valid φ u hit dφ bφ y i j x hx
  have red {a : ℝ} (h : min r capScaleThreshold ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  let ε := (P.a / radiusAt P.a y)^4
  have he : 0 ≤ ε := by unfold ε; positivity
  let F := areaEntryError P (p y) i j
  let g (z : E) (b : ℝ) := F (b,z)
  have sm (z) (hz : z ∈ ball (p y).center δ) (b) (hb : b ∈ ball (1:ℝ) (1/2)) :
      ContDiffAt ℝ (⊤ : ℕ∞) F (b,z) :=
    area_error_smoothAt (red (min_le_right _ _)) (valid y) le hb hz i j
  have dg (z) (hz : z ∈ ball (p y).center δ) :
      ContDiffAt ℝ (⊤ : ℕ∞) (g z) (φ u) :=
    (sm z hz _ hit).comp (φ u) (contDiffAt_id.prodMk contDiffAt_const)
  have jet (z) (hz : z ∈ ball (p y).center δ) (k : ℕ) :
      iteratedDeriv k (g z) (φ u) = mixD (List.replicate k none) F (φ u,z) :=
    mixD_parameter isOpen_ball (sm z hz) k _ hit
  have value (k : ℕ) : ‖iteratedFDeriv ℝ k (g x) (φ u)‖ ≤ M k * ε := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,jet x hx]
    exact (bound k (red (min_le_left _ _)) (valid y) _ hit (i,j) x hx).1
  refine ⟨(dg x hx).comp u dφ,fun n => ⟨small_comp_bound dφ (dg x hx) he bφ value n,?_⟩⟩
  intro z hz
  have diff (k : ℕ) :
      ‖iteratedFDeriv ℝ k (fun b => g x b - g z b) (φ u)‖ ≤ M k * (ε * dist x z) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_fun_sub ((dg x hx).of_le (by simp)) ((dg z hz).of_le (by simp)),
      Real.norm_eq_abs, jet x hx, jet z hz, ← mul_assoc]
    exact (bound k (red (min_le_left _ _)) (valid y) _ hit (i,j) x hx).2 z hz
  exact small_comp_bound dφ ((dg x hx).sub (dg z hz)) (mul_nonneg he dist_nonneg) bφ diff n

end Ricci5.Kummer.RealGeometry
