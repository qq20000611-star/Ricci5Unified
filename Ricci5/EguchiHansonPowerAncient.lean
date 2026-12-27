import Ricci5.EguchiHansonPowerHeat

/-! Pointwise decay and differentiated tensor equations imply the
abstract ancient derivative hypotheses. No L² assumption is imposed on
the undifferentiated tensor. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}

variable {v : Profile OpenChart Columns}

theorem PowerField.agree (f g : PowerField a T) (ha : 0<a) (ht : t≤T) {z}
    (e : f.val t z=g.val t z) : f.asLp ha t z=g.asLp ha t z := by
  apply Lp.ext
  refine (f.rep ha ht z).symm.trans ?_
  rw [e]
  exact g.rep ha ht z

structure PowerPair (ha : 0<a) (c T : ℝ) where
  W : PowerHeat ha c T
  Z : PowerHeat ha c T
  origin : ∀ t≤T, ∀ z, Z.W.val t z=W.axial.val t z

def PowerPair.pair (p : PowerPair ha c T) : AxialPair (tensorOperator ha) c T where
  W := p.W.heat
  Z := p.Z.heat
  dz t ht z := (p.Z.value_eq ht z).trans
    (p.Z.W.agree p.W.axial ha ht (p.origin t ht z))
  U := p.W.W.bound ha
  D := p.Z.W.bound ha
  bound _ ht := p.W.bound ht
  slope _ ht := p.Z.bound ht

structure PowerAncient (ha : 0<a) (c T : ℝ) (v : Profile OpenChart Columns) where
  t₁ : PowerPair ha c T
  t₂ : PowerPair ha c T
  z₂ : PowerPair ha c T
  uz : ℝ → OpenChart → Columns
  evolution : ∀ t≤T, ∀ z, t₂.W.W.val t z=t₁.W.time.val t z
  time : ∀ t≤T, ∀ z x, HasDerivWithinAt (fun r => v r z x) (t₁.W.W.val t z x) (Iic T) t
  first : ∀ z x, HasDerivAt (fun y => v T y x) (uz z x) z
  second : ∀ z x, HasDerivAt (fun y => uz y x) (z₂.W.W.val T z x) z

namespace PowerAncient

def extended (p : PowerAncient ha c T v) : Profile OpenChart Columns :=
  fun t z x => extendPast T (fun r => v r z x) (fun r => p.t₁.W.W.val r z x) t

theorem extended_eq (p : PowerAncient ha c T v) (ht : t≤T) : p.extended t=v t := by
  funext z x
  exact extendPast_eq ht _ _

def actual (p : PowerAncient ha c T v) : AncientDerivatives (chartVol ha) c T p.extended where
  L := tensorOperator ha
  t₁ := p.t₁.pair
  t₂ := p.t₂.pair
  z₂ := p.z₂.pair
  evolution t ht z := (p.t₂.W.value_eq ht z).trans
    (p.t₂.W.W.agree p.t₁.W.time ha ht (p.evolution t ht z))
  ut := p.t₁.W.W.val
  uz _ := p.uz
  uzz := p.z₂.W.W.val
  time _ ht z x := extendPast_deriv (fun r m => p.time r m z x) ht
  first z x := by rw [p.extended_eq le_rfl]; exact p.first z x
  second := p.second
  ct := p.t₁.W.W.continuous
  cz := p.z₂.W.W.continuous T le_rfl
  repT t ht z := by
    change _=ᵐ[chartVol ha] (p.t₁.W.heat.value t z : OpenChart → Columns)
    rw [p.t₁.W.value_eq ht]
    exact p.t₁.W.W.rep ha ht z
  repZ z := by
    change _=ᵐ[chartVol ha] (p.z₂.W.heat.value T z : OpenChart → Columns)
    rw [p.z₂.W.value_eq le_rfl]
    exact p.z₂.W.W.rep ha le_rfl z

theorem past_bound (p : PowerAncient ha c T v)
    (b : ∀ x, ∃ M, ∀ t≤T, ∀ z, ‖v t z x‖≤M) :
    ∀ x, ∃ M, ∀ t≤T, ∀ z, ‖p.extended t z x‖≤M := by
  intro x
  obtain ⟨M,m⟩ := b x
  exact ⟨M,fun t ht z => by rw [p.extended_eq ht]; exact m t ht z⟩

theorem stationary (p : PowerAncient ha c T v) (hc : 0<c)
    (b : ∀ x, ∃ M, ∀ t≤T, ∀ z, ‖v t z x‖≤M) (z : ℝ) :
    p.t₁.W.W.val T z=0 ∧ p.z₂.W.W.val T z=0 :=
  ⟨p.actual.time_zero hc (p.past_bound b) z,p.actual.axial_zero hc (p.past_bound b) z⟩

end PowerAncient

end Ricci5.EguchiHanson.Link
