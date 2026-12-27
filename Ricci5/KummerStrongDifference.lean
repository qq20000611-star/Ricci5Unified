import Ricci5.KummerStrongLimit

/-! # Strong difference estimate on all rescaling limits -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Strong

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

variable (run : Parcel.Run L c p) (A : ∀ n, RingAt (run.index n))
  (W : ∀ n, Probe (run.index n)) (R : ∀ n, Core (run.index n))

open Spoke (Wide size ratio small exposure)
open Outer (physical)

open Spoke (Chart label label_converges nearby test positions)
theorem large (m : z ∈ Convey.Zone) (e : L.p.m = 1000) (u : 1300 ≤ c)
    (g : Tendsto (fun i => share (W i) * ratio (W i)) p (𝓝 s))
    (h : Tendsto (fun i => (W i).radius) p (𝓝 r)) (k : Chart p W z r) :
    Small run (fun i => .inl (W i)) z := by
  obtain ⟨X,q,t,b⟩ := k
  obtain ⟨l,n,f⟩ := label_converges m e h t
  have y : ∀ᶠ i in p, Spoke.Beyond (W i) :=
    (cancel run W (thin run W g)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/128^2))
  have a : run.Validated (fun i => .inl (W i)) z Reduction.outer
      (fun i => label (W i) (X i)) (fun i => small (W i)) := by
    filter_upwards [Parcel.Run.zone (p:=p) m,nearby m h t b,
      joint_fst.eventually y] with v₀ v d j U N i₀
    obtain ⟨b₀,o⟩ := t.above v₀.1
    exact test e v j i₀ o d.1 d.2
  let A₀ : ∀ i, RingAt (run.index i) := fun i => .inl (W i)
  have d : Reduction.Packet p 1 L.p.α z Reduction.outer (fun i => label (W i) (X i))
      (run.wave A₀) (fun i => small (W i)) (run.amplitude A₀) (fun i => small (W i)^2) :=
    ⟨⟨_,Reduction.outer_ready n,f⟩,run.state_track A₀ m (r:=1) (fun _ => rfl),
      cancel run W (light run W g), Dial.outer_weight run W,Eventually.of_forall fun _ => rfl⟩
  exact fun j => a.variation d (first run A₀ (light run W g)) (quadratic run A₀ e u) j

theorem exterior (m : z ∈ Convey.Zone) (e : L.p.m = 1000) (u : 1300 ≤ c) (k : c+1 ≤ 2996) :
    Small run (fun i => .inl (W i)) z := by
  rcases cases_radius run W with t|⟨s,g⟩
  · exact transfer run _ e u (Dial.Annulus.decay run W m (by rw [e]; norm_num; linarith)
      (cancel run W t)) t
  obtain ⟨r,b,h⟩ := Wide.radius p W
  rcases positions m h b.1 with a|a
  · exact transfer run _ e u (Spoke.free run W m a) (by simp)
  exact large run W m e u g h a

theorem decay (e : L.p.m = 1000) (u : 1300 ≤ c) (k : c+1 ≤ 2996)
    (m : z ∈ Convey.Zone) : Small run A z := by
  intro j
  rcases Optics.alternatives p A with ⟨P₀,h⟩|⟨Q₀,h⟩
  · apply (exterior run P₀ m e u k j).congr
    filter_upwards [joint_fst.eventually h] with y a
    rw [←a]
  apply (inner run Q₀ e u k m j).congr
  filter_upwards [joint_fst.eventually h] with y a
  rw [←a]

end Ricci5.Strong
