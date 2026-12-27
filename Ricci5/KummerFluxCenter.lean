import Ricci5.KummerFluxDilution

/-! # Physical centers of the normalized observations -/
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

def moment : RingAt a → ℝ := Sum.elim Probe.t Core.t

def center (q : RingAt a) : Y :=
  (Reading.center a.T (Optics.radius q) (moment q),0)

def fluctuation (q : RingAt a) (U : Tensor) :=
  (Canvas.sample (Parcel.raw q U) (moment q,Parcel.origin q)).dilate (Parcel.length q)

theorem reconstruct (q : RingAt a) :
    (Parcel.path q).act (center q) = (moment q,Parcel.origin q) := by
  cases q with
  | inl y => exact y.valid.admits.reconstruct _
  | inr y => exact y.admits.reconstruct _

theorem centered (q : RingAt a) : center q ∈ Convey.Zone := by
  refine ⟨?_,by simp [center]⟩
  cases q with
  | inl y => exact Weighted.sub _ y.valid.admits.mark
  | inr y => exact Weighted.sub _ y.admits.mark

theorem at_center (w : Run L order p) (A : ∀ i, RingAt (w.index i)) (i : ℕ) :
    w.amplitude A i • w.wave A i (center (A i)) = fluctuation (A i) (w.state i) := by
  rw [Parcel.Run.amplitude,Parcel.Run.wave,Parcel.profile,reconstruct,smul_inv_smul₀ (Parcel.positive _ _).ne']
  rfl

def Sees (p : Ultrafilter ℕ) (A : ∀ i, RingAt (B i)) (z : Y) :=
  Tendsto (fun i => (i,center (A i))) p (joint p 1 z)

theorem select (p : Ultrafilter ℕ) (A : ∀ i, RingAt (B i)) :
    ∃ z, z ∈ Convey.Zone ∧ Sees p A z := by
  let u i := (center (A i)).1
  have h : ∀ i, u i ∈ Icc 0 1 := fun i => (centered _).1
  obtain ⟨t,m,k⟩ := ultra_compact (p:=p) isCompact_Icc (Eventually.of_forall h)
  refine ⟨(t,0),⟨m,by simp⟩,tendsto_id.prodMk (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)⟩
  · exact k.prodMk_nhds tendsto_const_nhds
  exact Eventually.of_forall h

end Ricci5.Flux
