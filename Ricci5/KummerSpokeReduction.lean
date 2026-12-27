import Ricci5.KummerSpokePatch

/-! # Flat and curved outer source tests at the fixed point scale -/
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

theorem free (m : z ∈ Convey.Zone) (k : Clear p W z) :
    run.Decay (fun i => .inl (W i)) z 0 := by
  let q : C2 := (1,0)
  let l : Bearing.Point := (0,0,q)
  have n : 0 < flatNorm l.2.2 := by simp [l,q,flatNorm]
  have g : run.Validated (fun i => .inl (W i)) z Reduction.outer (fun _ _ => l) 0 := by
    filter_upwards [k,Parcel.Run.zone (p:=p) m] with y v h U N d
    have a := d.euclidean ((W y.1).valid.clear h.2.le) v (Dial.Annulus.maps (W y.1) h.1)
      (W y.1).positive 0 q 0
    exact a
  have j : run.Rate (fun i => .inl (W i)) 0 0 :=
    ⟨Dial.outer_weight run W,tendsto_const_nhds,by simp⟩
  exact g.decay m (r:=1) (fun _ => rfl) j
    (Tracking.const (a:=fun _ => l) tendsto_const_nhds _ _ _)
    (Reduction.outer_ready n) (Eventually.of_forall fun _ => show (0:ℝ)^2 = 0 by norm_num)

theorem curved (m : z ∈ Convey.Zone) (e : L.p.m = 1000) (u : c+1 ≤ 3980)
    (g : Wide p W) (h : Tendsto (fun i => (W i).radius) p (𝓝 r)) (k : Chart p W z r) :
    run.Decay (fun i => .inl (W i)) z (fun i => small (W i)) := by
  obtain ⟨X,q,t,b⟩ := k
  obtain ⟨l,n,f⟩ := label_converges m e h t
  have a : run.Validated (fun i => .inl (W i)) z Reduction.outer
      (fun i => label (W i) (X i)) (fun i => small (W i)) := by
    filter_upwards [Parcel.Run.zone (p:=p) m,nearby m h t b,
      joint_fst.eventually (g.beyond run.small)] with y v d j U N i₀
    obtain ⟨b₀,o⟩ := t.above y.1
    exact test e v j i₀ o d.1 d.2
  have l₀ : run.Rate (fun i => .inl (W i)) (fun i => small (W i)) (fun i => small (W i)^2) :=
    ⟨Dial.outer_weight run W,g.light run.small,g.cheap run.small u⟩
  exact a.decay m (r:=1) (fun _ => rfl) l₀ f (Reduction.outer_ready n)
    (Eventually.of_forall fun _ => rfl)

end Ricci5.Spoke
