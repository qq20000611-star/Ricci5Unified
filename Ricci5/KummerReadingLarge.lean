import Ricci5.KummerReadingPhase

/-! # Uniform convergence of regular exterior coefficients, including small punctured charts -/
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
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

open Microscope
open Horizon (State packet fieldJet frozen)
open Tracking (Track)
namespace Probe
variable (q : Probe a)
variable {B : ℕ → Stage L} {Q : ∀ i, Probe (B i)}

theorem separated (p : Ultrafilter ℕ) (Q : ∀ i, Probe (B i)) (m : ‖z.2‖ < 2) :
    ∀ᶠ w in joint p 1 z, 0 < ρ ((Q w.1).x + (Q w.1).radius • w.2.2) := by
  have u : ∀ᶠ y in 𝓝[slab 1] z, ‖y.2‖ < 2 := mem_nhdsWithin_of_mem_nhds
    (continuousAt_snd.norm.eventually (gt_mem_nhds m))
  filter_upwards [joint_snd.eventually u] with w e
  exact (Q w.1).positive.trans_le ((Q w.1).place e.le)

theorem Large.state_limit (d : Large p Q) (m : ‖z.2‖ < 2) :
    Track p 1 L.p.α (fun n => (Q n).state) z frozen := by
  obtain ⟨r,b,h⟩ := ultra_compact (p:=p) (u:=fun n => (Q n).radius) isCompact_Icc
    (Eventually.of_forall fun i => (Q i).range)
  let σ := fun n => (Q n).shift
  let δ := fun n => (Q n).radius
  have e : ∀ᶠ n in p, δ n ≤ ρ ((Q n).x + δ n • z.2) :=
    Eventually.of_forall fun n => (Q n).place m.le
  rcases b.1.eq_or_lt with rfl|b'
  · obtain ⟨q₀,q,k,v⟩ := Horizon.axis_limit p (fun n => (Q n).x) δ
      (fun n => (Q n).valid.regular) (fun n => (Q n).positive)
      (Eventually.of_forall fun n => (Q n).scale)
    have u := Eventually.of_forall (f:=(p : Filter ℕ)) v
    exact (d.zone z).annulus AxialFamily.fits σ (separated p Q m) u h k
      (Horizon.Zone.distant e (d.zone z).pos u k)
  obtain ⟨x,_,k⟩ := ultra_compact (p:=p) (u:=fun i => (Q i).pick) (isCompact_closedBall _ _)
    (Eventually.of_forall fun i => (Q i).compact_pick)
  have j : r ≤ ρ (x+r • z.2) := by
    apply le_of_tendsto_of_tendsto h
      (physical.radius.cont.continuousAt.tendsto.comp (k.add (h.smul_const z.2)))
    filter_upwards [e] with n a
    exact a.trans_eq (Outside.same_radius (Outside.close_add (Q n).close (δ n • z.2)).1)
  exact Horizon.transfer AxialFamily.fits
    ((d.zone z).regular AxialFamily.fits σ k h b' (b'.trans_le j))
    (Eventually.of_forall fun n => ⟨(Q n).close.1.symm,(Q n).close.2.symm⟩)

end Probe

end Ricci5.Reading
