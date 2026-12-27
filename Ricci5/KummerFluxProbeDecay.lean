import Ricci5.KummerFluxShell
import Ricci5.KummerFluxWide
import Ricci5.KummerFluxReading

/-! # Vanishing weighted Ricci energy at every exterior scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order)
open Parcel (Run amp)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
variable {J₀ : ℝ} {P : FiveManifold} {C : ℕ → ℝ}

variable (m : L.p.m = 1000) (w : Run L order p) (W : ∀ i, Probe (w.index i))
    (c₀ : Recorded w (fun i => .inl (W i)) C) (d : z ∈ Convey.Zone)
    (o : Sees p (fun i => .inl (W i)) z)
include m d c₀ o

open Dial.Annulus in
theorem narrow_decay (h : Tendsto (fun i => factor (W i)) p (𝓝 0)) :
    Decays p (fun i => .inl (W i)) C := by
  obtain ⟨X,q,t⟩ := extract p W
  obtain ⟨η,r,u,v,a⟩ := ready t d h
  apply transfer (r:=1) m w _ d o (fun _ => rfl) (rate w W (price m) h)
    v (ring_model u) (fun _ _ => rfl) c₀
  filter_upwards [Parcel.Run.zone (p:=p) d,a,t.small (Dial.Annulus.vanishes h) z] with y h₀ b l i₀ j₀
  obtain ⟨b₀,o⟩ := t.above y.1
  exact shell_corresponds (W y.1) i₀ h₀ o b.1 b.2.1 b.2.2 l j₀

open Spoke
theorem clear_decay (k : Clear p W z) : Decays p (fun i => .inl (W i)) C := by
  let q : C2 := (1,0)
  let l : Bearing.Point := (0,0,q)
  have n : 0 < flatNorm l.2.2 := by simp [l,q,flatNorm]
  have j : w.Rate (fun i => .inl (W i)) 0 0 :=
    ⟨Dial.outer_weight w W,tendsto_const_nhds,by simp⟩
  apply transfer (r:=1) m w _ d o (fun _ => rfl) j
    (Tracking.const (a:=fun _ => l) tendsto_const_nhds _ _ _) (outer_model n)
    (fun _ _ => show (0:ℝ)^2 = 0 by norm_num) c₀
  filter_upwards [Parcel.Run.zone (p:=p) d,k] with y v f i₀ j₀
  exact clear_corresponds (W y.1) i₀ v f j₀ l

theorem wide_decay (g : Wide p W) (h : Tendsto (fun i => (W i).radius) p (𝓝 r))
    (k : Chart p W z r) : Decays p (fun i => .inl (W i)) C := by
  obtain ⟨X,q,t,b⟩ := k
  obtain ⟨l,n,f⟩ := label_converges d m h t
  have j : w.Rate (fun i => .inl (W i)) (fun i => small (W i)) (fun i => small (W i)^2) :=
    ⟨Dial.outer_weight w W,g.light w.small,g.cheap w.small (by norm_num [order])⟩
  apply transfer (r:=1) m w _ d o (fun _ => rfl) j f (outer_model n)
    (fun _ _ => rfl) c₀
  filter_upwards [Parcel.Run.zone (p:=p) d,nearby d h t b,
    joint_fst.eventually (g.beyond w.small)] with y v h₁ j₁ i₀ j₀
  obtain ⟨b₀,o⟩ := t.above y.1
  exact wide_corresponds m v j₁ i₀ o h₁.2 j₀

omit o d in
theorem probe_decay : Decays p (fun i => .inl (W i)) C := by
  obtain ⟨z,d,o⟩ := select (B:=w.index) p (fun i => .inl (W i))
  rcases divide p W with g|a
  · exact narrow_decay m w W c₀ d o g
  obtain ⟨r,b,h⟩ := Wide.radius p W
  rcases positions d h b.1 with k|k
  · exact clear_decay m w W c₀ d o k
  exact wide_decay m w W c₀ d o a h k

end Ricci5.Flux

