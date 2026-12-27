import Ricci5.KummerTipDirection
import Ricci5.KummerAdditiveData
import Ricci5.KummerTipwisePath
import Ricci5.KummerMultiBoxCompose
import Ricci5.KummerRawGammaBox

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform Hölder bounds for mixed period derivatives of the connection.
The local scale depends on all marked areas through the volume constraint.
The full Fréchet derivative of this scale enters the composition estimate. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric Schauder Schauder.SecondOrder

theorem multi_gamma_box {m α δ : ℝ} (hm : 0 < m)
    (ha : 0 < α) (hb : α < 1) (hd : 0 < δ) (le : δ ≤ 1/4) :
    ∃ (r ρ : ℝ) (D : ℕ → ℝ), 0 < r ∧ 0 < ρ ∧ (∀ n, 0 < D n) ∧
      ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}, SmallScale P r →
      (∀ y, (p y).valid P y δ) → ∀ u ∈ ball (0:Tip → ℝ) ρ, ∀ y i j k,
      (∀ x ∈ closedBall (p y).center (δ/2), ContDiffAt ℝ (⊤ : ℕ∞)
        (fun t => christoffel (tipwisePath P p (additiveScales m P t) y) x i j k) u) ∧
      ∀ n, ∀ d : Fin n → (Tip → ℝ), (∀ a, ‖d a‖ ≤ 1) →
        Box (closedBall (p y).center (δ/2)) (δ/2) α
          (fun x => iteratedFDeriv ℝ n
            (fun t => christoffel (tipwisePath P p (additiveScales m P t) y) x i j k) u d)
          (D n) := by
  obtain ⟨r,M,hr,_,raw⟩ := raw_gamma_box ha hb hd le
  obtain ⟨s,ρ,D,_,_,hs,hρ,_,data⟩ := additive_data_smooth hm
  obtain ⟨t,σ,_,_,ht,hσ,_,_,inputs⟩ := additive_inputs hm zero_lt_one
  refine ⟨min r (min s t),min ρ σ,frechetCompCost D M,lt_min hr (lt_min hs ht),
    lt_min hρ hσ,frechetCompCost_pos D M,?_⟩
  intro P p small valid u hit y i j k
  have red {a : ℝ} (h : min r (min s t) ≤ a) : SmallScale P a :=
    ⟨small.1.trans_le h,small.2.1.trans_le h,small.2.2.trans_le h⟩
  have jet := (data P (red ((min_le_right _ _).trans (min_le_left _ _))) u
    (ball_subset_ball (min_le_left _ _) hit)).1
  have inside := (inputs P (red ((min_le_right _ _).trans (min_le_right _ _))) u
    (ball_subset_ball (min_le_right _ _) hit)).2.2.1 (tipAt y)
  obtain ⟨sm,_,bound⟩ := tip_direction_bounds (h:=0) jet.1 jet.2 (by simp) (tipAt y)
  obtain ⟨outer,boxes⟩ := raw (red (min_le_left _ _)) valid _ inside y i j k
  constructor
  · intro x hx
    exact (outer x hx).comp u (f:=fun v => additiveScales m P v (tipAt y)) sm
  · exact multi_box_compose (F:=fun b x => christoffel (areaPath P p b y) x i j k)
      (φ:=fun v => additiveScales m P v (tipAt y)) (half_pos hd) outer boxes sm
      (fun n => (bound n).1)

end Ricci5.Kummer.RealGeometry
