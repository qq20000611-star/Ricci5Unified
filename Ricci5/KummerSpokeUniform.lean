import Ricci5.KummerSpokeEnvelope

/-! # Uniform Hölder control on the full regular observation region -/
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
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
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

open Outer (physical)
def item (u : Slot) (Q : Probe a) (z : Y) : Spin :=
  (envelope Q)⁻¹ • MomentFlow.axis L a.l a.H (time Q z)
    (Microscope.angle Q.focus.u Q.radius z) u

theorem evaluate (m : z ∈ Convey.Zone) (Q : Probe a) (u : Slot) (j : Fin 3) :
    item u Q z j = (envelope Q)⁻¹ * (atPoint Q m).entry u j := rfl

theorem value (e : L.p.m = 1000) (d : Degree u N) (j : Fin 3)
    (m : z ∈ Convey.Zone) (Q : Probe a) : |item u Q z j| ≤ 32 := by
  rw [evaluate m,abs_mul,abs_of_pos (inv_pos.mpr (envelope_pos Q)),inv_mul_le_iff₀ (envelope_pos Q),
    mul_comm]
  exact (single (paid e Q m) d j).trans (mul_le_of_le_one_right
    (mul_nonneg (by norm_num) (envelope_pos Q).le) (unit _))

theorem variation (e : L.p.m = 1000) (d : Degree u N) (j : Fin 3)
    (m : z ∈ Convey.Zone) (n : y ∈ Convey.Zone) (Q : Probe a) (k : 0 < r) (v : AxisHeat.Near z y r) :
    |item u Q y j - item u Q z j| ≤ 128*(2*physical.R)^L.p.α * r^L.p.α := by
  rw [evaluate n,evaluate m,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (envelope_pos Q)),
    inv_mul_le_iff₀ (envelope_pos Q)]
  have s := Q.positive
  have a := both (paid e Q m) (paid e Q n) d j
    (h:=2*Q.radius*r) (by positivity) (Microscope.pair Q.focus Q.shift Q.positive v)
  apply a.trans
  rw [Real.mul_rpow (by positivity) k.le,mul_comm (128:ℝ) (envelope Q)]
  simp only [mul_assoc]
  have := envelope_pos Q
  have y₀ := Q.range.2
  have o := L.p.holder.pos
  have i := physical.size
  have j₀ : 0 < physical.R := by linarith
  gcongr

theorem tracked (e : L.p.m = 1000) (d : Degree u N) (m : z ∈ Convey.Zone)
    (p : Ultrafilter ℕ) (P : ∀ i, Probe (B i)) :
    ∃ o, Track p 1 L.p.α (fun i => item u (P i)) z o := by
  have h (j : Fin 3) : Controlled p 1 L.p.α (fun i y => item u (P i) y j) z := by
    have w := Real.rpow_nonneg (show 0 ≤ 2*physical.R by linarith [physical.size]) L.p.α
    refine ⟨Convey.Zone,Convey.window.near z m,32+128*(2*physical.R)^L.p.α,by positivity,?_⟩
    filter_upwards with i
    refine ⟨fun y b => (value e d j b (P i)).trans (by linarith),?_⟩
    intro a b y n r k v
    exact (variation e d j b n (P i) k v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg k.le _))
  choose b v using fun j => Parcel.trace (h j) L.p.holder m.1
  exact ⟨b,Tracking.pi v⟩

end Ricci5.Spoke
