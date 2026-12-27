import Ricci5.KummerNearbySolver
import Ricci5.KummerTargetLimit
import Ricci5.KummerOnBallTools

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Transfer a parameter estimate to the actual reference patch. Equality
on the original open ball suffices, including for the derivatives on the
boundary of the half ball. -/
noncomputable section
open Metric Set Filter Topology
namespace Ricci5.Kummer

namespace Schauder.SecondOrder

theorem OnBall.congr_of_ball {o : E} {r R α B : ℝ} {v w : E → E}
    (h : OnBall w o r α B) (hr : r < R) (e : EqOn w v (ball o R)) :
    OnBall v o r α B := by
  apply h.of_germs
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hr hx)] with y hy
  exact (e hy).symm

end Schauder.SecondOrder

namespace RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric (RegularAt)
open Schauder Schauder.SecondOrder

theorem nearby_of_row_bounds {X : Type} {S : Set X} {o : X → E}
    {t ρ δ α C : ℝ} {g : (ℝ × X) → MetricField} (hr : 0 < ρ) (hd : 0 < δ) (hc : 0 < C)
    (reg : ∀ q ∈ S, ∀ b ∈ closedBall t ρ, ∀ x ∈ ball (o q) δ, RegularAt (g (b,q)) x)
    (inv : ∀ q ∈ S, ∀ b ∈ closedBall t ρ, ∀ x ∈ closedBall (o q) δ, ∀ i j : I,
      |(g (b,q) x)⁻¹ i j| ≤ C)
    (bounds : ∀ i : I, ∃ D : ℝ, 0 < D ∧ ∀ q ∈ S, ∀ b ∈ closedBall t ρ,
      OnBall (fun x j => g (b,q) x i j) (o q) (δ/2) α D ∧
      OnBall (fun x j => g (b,q) x i j - g (t,q) x i j) (o q) (δ/2) α (D * dist b t)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch}
      (a : Resolved → X), (∀ y, a y ∈ S) → (∀ y, o (a y) = (p y).center) →
      (∀ y, EqOn (g (t,a y)) ((p y).metric P) (ball (p y).center δ)) →
      ∀ b ∈ closedBall t ρ, ∀ ε : ℝ, dist b t ≤ ε →
        NearbyMetric P p α δ ε K (fun y => g (b,a y)) := by
  choose d _ rows using bounds
  obtain ⟨D,hD⟩ := (Set.finite_range d).bddAbove
  let K := max C D
  have pos : 0 < K := hc.trans_le (le_max_left _ _)
  have large (i : I) : d i ≤ K := (hD (show d i ∈ Set.range d from ⟨i,rfl⟩)).trans
    (le_max_right _ _)
  refine ⟨K,pos,?_⟩
  intro P p a inside center base b hb ε he
  have ht : t ∈ closedBall t ρ := mem_closedBall_self hr.le
  have half := half_lt_self hd
  have inverse (y : Resolved) (c : ℝ) (hc' : c ∈ closedBall t ρ) (x : E)
      (hx : x ∈ closedBall (p y).center (δ/2)) (i j : I) :
      |(g (c,a y) x)⁻¹ i j| ≤ K := by
    have m := inv (a y) (inside y) c hc'
    rw [center] at m
    exact (m x (closedBall_subset_closedBall half.le hx) i j).trans (le_max_left _ _)
  have row (y : Resolved) (i : I) (c : ℝ) (hc' : c ∈ closedBall t ρ) :
      OnBall (fun x j => g (c,a y) x i j) (p y).center (δ/2) α K := by
    rw [← center]
    exact (rows i _ (inside y) c hc').1.mono (Set.Subset.refl _) (large i)
  refine ⟨?_,fun y => inverse y b hb,?_,fun y i => row y i b hb,?_,?_⟩
  · intro y x hx
    exact reg _ (inside y) _ hb x (by rwa [center])
  · intro y x hx i j
    rw [← base y (closedBall_subset_ball half hx)]
    exact inverse y t ht x hx i j
  · intro y i
    apply (row y i t ht).congr_of_ball half
    intro x hx
    simp only [base y hx]
  · intro y i
    have r := (rows i _ (inside y) b hb).2
    rw [center] at r
    have cost := mul_le_mul (large i) he dist_nonneg pos.le
    apply (r.mono (Set.Subset.refl _) cost).congr_of_ball half
    intro x hx
    simp only [base y hx]

end RealGeometry
end Ricci5.Kummer
