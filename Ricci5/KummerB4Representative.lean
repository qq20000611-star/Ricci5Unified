import Ricci5.KummerB4Continuity

/-! # Closedness of the combined distributional equation in coordinates -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]


variable {Ω : Set (Chart V)} {a : Frame V ι}
    {r : Chart V → Value V} {R : Chart V → V → V → ℝ}
def StrongAt (a : Frame V ι) (Ω : Set (Chart V)) (r : Chart V → Value V)
    (R : Chart V → V → V → ℝ) :=
  ∃ d : Chart V → Rate V, CRate d ∧ (∀ p ∈ Ω, HasRate r d p) ∧
    ∀ p ∈ Ω, ∀ x y, R p x y = (r p).classical a x y (d p)

def Current (a : Frame V ι) (x y : V) (r : Chart V → Value V)
    (R : Chart V → V → V → ℝ) (p : Chart V) :=
  R p x y - (r p).lower a x y

theorem StrongAt.ordinary (e : StrongAt a Ω r R) (c : Continuous r) (x y : V) :
    Strong Ω (direction a x y) (Current a x y r R) (fun i p => (r p).flux a x y i) := by
  obtain ⟨d,t,h,g⟩ := e
  refine ⟨_,derivative_cont a x y c t,fun i p hp => (h p hp).flux a x y i,?_⟩
  intro p hp
  rw [Current,g p hp,Value.divergence]

open MeasureTheory
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure (Chart V)} [μ.IsAddHaarMeasure]
def Representative (a : Frame V ι) (μ : Measure (Chart V)) (Ω : Set (Chart V))
    (r : Chart V → Value V) (R : Chart V → V → V → ℝ) :=
  Continuous r ∧ (∀ x y, Continuous (fun p => R p x y)) ∧
  ∀ x y, Identity μ Ω (direction a x y) (Current a x y r R) (fun i p => (r p).flux a x y i)

theorem limit {z : ℝ → Chart V → Value V} {S : ℝ → Chart V → V → V → ℝ}
    (c : Continuous (Function.uncurry z))
    (d : ∀ x y, Continuous (fun u : ℝ × Chart V => S u.1 u.2 x y))
    (h : ∀ t, t ≠ 0 → StrongAt a Ω (z t) (S t)) :
    Representative a μ Ω (z 0) (S 0) := by
  refine ⟨c.comp (continuous_const.prodMk continuous_id),
    fun x y => (d x y).comp (continuous_const.prodMk continuous_id),fun x y => ?_⟩
  exact extension (R:=fun t => Current a x y (z t) (S t))
    (flux:=fun t i p => (z t p).flux a x y i)
    (fun t ht => (h t ht).ordinary (c.comp (continuous_const.prodMk continuous_id)) x y)
    ((d x y).sub (lower_cont a x y c)) (flux_cont a x y c)
end Weak

end Ricci5.Kummer.Residual
