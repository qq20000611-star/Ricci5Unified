import Ricci5.KummerWeightedUniform

/-! # Uniform linear estimate at the origin, including a zero right hand side -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Weighted

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {J S A : Type} {p : Ultrafilter I} {b : Bool}
open AtlasHeat

variable {H₀ : Type} {a : A} {v : H₀} (B₀ : Family A H₀ J S α)

namespace Family

theorem closed {v : Test J S} (h : ∀ N > M, v.Pass α N) : v.Pass α M := by
  have t : Tendsto (fun r : ℝ => r) (𝓝[>] M) (𝓝 M) := nhdsWithin_le_nhds
  have a : ∀ᶠ r in 𝓝[>] M, v.Pass α r := (eventually_mem_nhdsWithin).mono fun _ m => h _ m
  refine ⟨ge_of_tendsto t (a.mono fun _ e => e.1),fun s j => ⟨?_,?_,?_⟩⟩
  · intro w e x m
    exact ge_of_tendsto t (a.mono fun _ f => (f.2 s j).sup w e x m)
  · intro w e x m y u r p b
    exact ge_of_tendsto (t.mul_const _) (a.mono fun _ f => (f.2 s j).top w e m u p b)
  intro w e x m y u r p b d
  exact ge_of_tendsto (t.mul_const _) (a.mono fun _ f => (f.2 s j).time w e m u p b d)

theorem estimate (g : B₀.Small δ) (d : 0 < δ) (m : |B₀.size a| ≤ δ)
    (h : B₀.solution a v M) (u : 0 ≤ M) : (B₀.test a v).Pass α (δ⁻¹ * M) := by
  apply closed
  intro N r
  have t := (mul_nonneg (inv_nonneg.mpr d.le) u).trans_lt r
  obtain ⟨x,b,e⟩ := B₀.scale _ _ _ h N⁻¹ (inv_pos.mpr t)
  have i : N⁻¹*M ≤ δ := by
    rw [inv_mul_le_iff₀ t,mul_comm]
    exact (inv_mul_lt_iff₀ d).mp r |>.le
  have c := g _ m _ _ (by positivity) i b
  simpa only [inv_inv,mul_one] using (e.inv (inv_pos.mpr t)).pass (by positivity)
    (B₀.smooth _ _ _ b) c

def Uniform (δ C : ℝ) := ∀ a, |B₀.size a| ≤ δ → ∀ x M, 0 ≤ M → B₀.solution a x M →
  (B₀.test a x).Pass α (C*M)

theorem coercive [Fintype J] (k : Fraction α) (q : B₀.Rigidity) :
    ∃ δ C, 0 < δ ∧ 0 < C ∧ B₀.Uniform δ C := by
  obtain ⟨δ,d,u⟩ := B₀.small k q
  exact ⟨δ,δ⁻¹,d,inv_pos.mpr d,fun _ m _ _ a e => B₀.estimate u d m e a⟩

end Family

end Ricci5.Weighted
