import Ricci5.KummerParametricBall
import Ricci5.KummerParametricSpatial
import Ricci5.KummerParametricRowJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform spatial Hölder control and Lipschitz variation of an actual
smooth row on compact parameter families of moving coordinate balls.
The difference is estimated in the same exponent as the original row. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder
set_option synthInstance.maxSize 4096
local instance family2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance family2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance family3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance family3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {o : X → E} {t ρ δ α : ℝ} {F : (ℝ × X) × E → E}

private theorem row_jet_diff {p : (ℝ × X) × E} (hf : ContDiffAt ℝ (⊤ : ℕ∞) F p) :
    ContDiffAt ℝ 1 (fun z : (ℝ × X) × E => spatialRowJet (fun x => F (z.1,x)) z.2) p :=
  (hf.of_le (by simp)).prodMk ((spatial_one hf).prodMk ((spatial_two hf).prodMk (spatial_three hf)))

theorem parametric_row (hK : IsCompact K) (ho : Continuous o) (hr : 0 < ρ)
    (hd : 0 < δ) (le : δ ≤ 1) (ha : 0 < α) (hb : α < 1)
    (hf : ∀ p ∈ chartCylinder K o t ρ δ, ContDiffAt ℝ (⊤ : ℕ∞) F p) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ K, ∀ b ∈ closedBall t ρ,
      OnBall (fun x => F ((b,q),x)) (o q) (δ/2) α C ∧
      OnBall (fun x => F ((b,q),x) - F ((t,q),x)) (o q) (δ/2) α (C*dist b t) := by
  obtain ⟨C,hC,val,diff,_⟩ := cylinder_bound hK ho (fun p hp => row_jet_diff (hf p hp))
  refine ⟨C,hC,?_⟩
  intro q hq b hq'
  have sub : closedBall (o q) (δ/2) ⊆ closedBall (o q) δ :=
    closedBall_subset_closedBall (half_lt_self hd).le
  have sm (c : ℝ) (hc : c ∈ closedBall t ρ) (x : E) (hx : x ∈ closedBall (o q) (δ/2)) :
      ContDiffAt ℝ 3 (fun y => F ((c,q),y)) x :=
    ((hf ((c,q),x) ⟨hc,hq,sub hx⟩).of_le (by simp)).comp x
      (f := fun y => ((c,q),y)) (contDiffAt_const.prodMk contDiffAt_id)
  have ht := mem_closedBall_self (x:=t) hr.le
  constructor
  · exact onBall_of_spatialRowJet le ha hb hC.le (sm b hq')
      (fun x hx => val ((b,q),x) ⟨hq',hq,sub hx⟩)
  · change OnBall ((fun x => F ((b,q),x)) - (fun x => F ((t,q),x))) _ _ _ _
    apply onBall_of_spatialRowJet le ha hb (mul_nonneg hC.le dist_nonneg)
      (fun x hx => (sm b hq' x hx).sub (sm t ht x hx))
    intro x hx
    exact (congrArg norm (spatialRowJet_sub (sm b hq' x hx) (sm t ht x hx))).le.trans
      (diff q hq b hq' t ht x (sub hx))

end Ricci5.Kummer.RealGeometry
