import Ricci5.KummerReadingEquation
import Ricci5.KummerCylinderDiverge

/-! # A finite norm for a parametrized family of samples from compactness of the normalized profiles -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter I} {u v : I → ℝ}

variable {J K : Type} [Fintype J] {R₀ : K → Sample J}

def Precompact (α : ℝ) (R₀ : K → Sample J) :=
  ∀ (p : Ultrafilter ℕ) (k : ℕ → K) (b : Bool), (∀ᶠ i in p, (R₀ (k i)).initial = b) →
    ∀ z ∈ region b, ∀ j, Envelope p 1 α (fun i => (R₀ (k i)).field j) z

theorem finite (a : Fraction α) (h : Precompact α R₀) : ∃ M, ∀ k, (R₀ k).Bound α M := by
  by_contra! e
  choose k q using (fun i : ℕ => e (i:ℝ))
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have r : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨b,u⟩ : ∃ b, ∀ᶠ n in p, (R₀ (k n)).initial = b := by
    by_cases g : ∀ᶠ n in p, (R₀ (k n)).initial = true
    · exact ⟨true,g⟩
    exact ⟨false,(Ultrafilter.eventually_not.mpr g).mono fun _ i => by simpa using i⟩
  have d : Tendsto (fun i : ℕ => (i:ℝ)) p atTop := tendsto_natCast_atTop_atTop.mono_left r
  have l (j : J) := compact_bound a (compact b) (Weighted.sub b)
    (fun z m => h p k b u z m j) d
  obtain ⟨i,e,w⟩ := (u.and (eventually_all.mpr l)).exists
  apply q i
  unfold Sample.Bound
  rw [e]
  exact w

end Ricci5.Reading
