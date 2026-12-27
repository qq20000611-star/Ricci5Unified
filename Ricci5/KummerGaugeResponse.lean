import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Ricci5.KummerTips
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Recover a smooth family of linear responses from the unique
solutions on the unit ball. The construction uses all sixteen coordinate
directions and places no restriction on the velocity of a path. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
local notation "∞" => (⊤ : ℕ∞)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

def GaugeGraph (G : (Tip → ℝ) → W → Prop) : Prop :=
  ∃ (J : Type) (A : J → W →L[ℝ] ℝ) (B : J → (Tip → ℝ) →L[ℝ] ℝ),
    ∀ h w, G h w ↔ ∀ j, A j w = B j h

def sumResponse (w : Tip → W) : (Tip → ℝ) →L[ℝ] W :=
  LinearMap.toContinuousLinearMap {
    toFun := fun h => ∑ i, h i • w i
    map_add' := by
      intro h k
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro c h
      simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply] }

theorem GaugeGraph.response {G : (Tip → ℝ) → W → Prop} (graph : GaugeGraph G)
    (unique : ∀ v w, G 0 v → G 0 w → v = w)
    (w : Tip → W) (solve : ∀ i, G (Pi.single i 1) (w i)) :
    ∀ h v, G h v ↔ v = sumResponse w h := by
  obtain ⟨J,A,B,eq⟩ := graph
  intro h v
  have basis : h = ∑ i, h i • (Pi.single i 1 : Tip → ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have sol (j : J) : A j (sumResponse w h) = B j h := by
    change A j (∑ i, h i • w i) = B j h
    conv_rhs => rw [basis]
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,(eq _ _).mp (solve i) j]
  constructor
  · intro hv
    apply sub_eq_zero.mp
    apply unique _ _ ((eq _ _).mpr ?_) ((eq _ _).mpr ?_)
    · intro j
      rw [map_sub,(eq _ _).mp hv j,sol,sub_self,map_zero]
    · intro j
      rw [map_zero,map_zero]
  · rintro rfl
    exact (eq _ _).mpr sol

theorem smooth_gauge_response {U : Set (Tip → ℝ)} {G : (Tip → ℝ) → (Tip → ℝ) → W → Prop}
    (graph : ∀ u ∈ U, GaugeGraph (G u))
    (get : ∀ h : Tip → ℝ, ‖h‖ ≤ 1 → ∃ w : (Tip → ℝ) → W,
      ContDiffOn ℝ ∞ w U ∧ ∀ u ∈ U, ∀ v, G u h v ↔ v = w u) :
    ∃ L : (Tip → ℝ) → (Tip → ℝ) →L[ℝ] W, ContDiffOn ℝ ∞ L U ∧
      ∀ u ∈ U, ∀ h v, G u h v ↔ v = L u h := by
  choose w sm eq using fun i : Tip => get (Pi.single i 1) (by rw [Pi.norm_single,norm_one])
  obtain ⟨zero,_,un⟩ := get 0 (by simp)
  refine ⟨fun u => sumResponse (fun i => w i u),?_,?_⟩
  · refine contDiffOn_clm_apply.mpr ?_
    intro h
    change ContDiffOn ℝ ∞ (fun u => ∑ i, h i • w i u) U
    exact ContDiffOn.sum fun i _ => contDiffOn_const.smul (sm i)
  intro u hu
  exact (graph u hu).response (fun v v' a b => ((un u hu v).mp a).trans ((un u hu v').mp b).symm)
    (fun i => w i u) (fun i => (eq i u hu _).mpr rfl)

end Ricci5.Kummer.RealGeometry
