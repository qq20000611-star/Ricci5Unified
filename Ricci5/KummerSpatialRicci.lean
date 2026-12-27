import Ricci5.KummerSpatialCurvature
import Ricci5.KummerB4FrameInvariance
import Ricci5.EguchiHansonRicciFlat

/-! # Actual Ricci flatness of the Eguchi-Hanson jet for any contracting frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spatial

open Kummer.Residual Matrix
variable {n : ℕ} {x y z p : R n} {A H : Mat n} {g h : R n → Mat n} {i j k l : Fin n}

theorem zero_of_entries {H : Form (R n)} (e : ∀ i j, H (unit i) (unit j) = 0) : H = 0 := by
  apply ext
  intro i
  apply ext
  intro j
  exact e i j

theorem ricci_eq (m : ∀ᶠ z in 𝓝 p, Regular (form ∘ g) (sharp ∘ g) z) (k j : Fin n) :
    ricci (standard n) (spatial (form ∘ g) p) (sharp (g p)) (unit j) (unit k) =
      ∑ i, LocalMetric.riemann g p i k i j :=
  Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => riemann m i k i j

open EguchiHanson EguchiHanson.AngularForms
variable {a : ℝ} {u : Space4}

theorem regular_EH (h : 0 < a) (m : u ∈ chart a) :
    Regular (form ∘ metric a) (sharp ∘ metric a) u :=
  regular (metric_entry_smooth h m) (((isOpen_chart a).eventually_mem m).mono
    fun _ l => metric_posDef h l)

theorem flat {I : Type*} [Fintype I] (h : 0 < a) (m : u ∈ chart a) (f : Frame Space4 I)
    (x y : Space4) : ricci f (spatial (form ∘ metric a) u) (sharp (metric a u)) x y = 0 := by
  have l : ∀ᶠ z in 𝓝 u, Regular (form ∘ metric a) (sharp ∘ metric a) z :=
    ((isOpen_chart a).eventually_mem m).mono fun _ l => regular_EH h l
  have e : ricciForm (standard 4) (spatial (form ∘ metric a) u) (sharp (metric a u)) = 0 :=
    zero_of_entries fun i j => (ricci_eq l j i).trans (ricci_flat_euler h m j i)
  rw [Green.ric_same f (standard 4)]
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) y

end Ricci5.Spatial
