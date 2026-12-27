import Ricci5.KummerSpokeReduction

/-! # Exhaustion of all physical scales for the unprojected nonlinear term -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Spoke

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
open Kummer.Terminal Terminal.Mirror
open Microscope (Grid Focus phase actual atTime angle HasOrder sampleSlot)
open Pencil (Stroke)
open Tracking
variable {T : ℝ} {f : Focus a} {H : ∀ i, Focus (B i)} {σ δ : ℕ → ℝ} {v w : Stroke}
    {o : Spin} {N : ℕ} {u : Slot}
open Dial.Annulus (time place plane)
open BaseMetric (lateral)
open Reading (reach)
variable {F G : Focus a} {P : ∀ i, Probe (B i)} {Q : Probe a}
   {y : Y} {K h : ℝ} {q : C2} {X : ℕ → C2}

open Outside (Above project)
open Outer (physical)
open Dial.Annulus (Polar)
open AxialFamily (fits)
open Horizon.Zone (unwind change_center)

variable (run : Parcel.Run L c p) (W : ∀ n, Probe (run.index n))

theorem exterior (e : L.p.m = 1000) (k : c+1 ≤ 2996) (m : z ∈ Convey.Zone) :
    run.Small (fun i => .inl (W i)) z := by
  rcases divide p W with g|d
  · exact (Dial.Annulus.decay run W m (by rw [e]; norm_num; linarith) g).1
  obtain ⟨r,b,h⟩ := Wide.radius p W
  rcases positions m h b.1 with a|a
  · exact (free run W m a).1
  exact (curved run W m e (by linarith) d h a).1

theorem decay (A : ∀ i, RingAt (run.index i)) (e : L.p.m = 1000)
    (k : c+1 ≤ 2996) (m : z ∈ Convey.Zone) : run.Small A z := by
  intro j
  rcases Optics.alternatives p A with ⟨P₀,h⟩|⟨Q₀,h⟩
  · apply (exterior run P₀ e k m j).congr
    filter_upwards [joint_fst.eventually h] with y a
    unfold Parcel.Run.amplitude Parcel.Run.tensor
    rw [←a]
  apply ((Dial.core_decay run Q₀ m (by rw [e]; norm_num; linarith)).1 j).congr
  filter_upwards [joint_fst.eventually h] with y a
  unfold Parcel.Run.amplitude Parcel.Run.tensor
  rw [←a]

end Ricci5.Spoke
