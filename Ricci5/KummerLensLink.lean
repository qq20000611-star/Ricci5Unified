import Ricci5.KummerLensAffine

/-! # Local parabolic changes on a joint filter -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Lens

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

variable {m : I → Map} {w : Y}

def visit (m : I → Map) (v : I × Y) := (v.1,(m v.1).act v.2)
def via (m : I → Map) (f : I → Field) (i : I) := f i ∘ (m i).act

def distorts (m : Map) (D : Set Y) (R : ℝ) :=
  ∀ ⦃y⦄, y ∈ D → ∀ ⦃z⦄, z ∈ D → ∀ ⦃r⦄, 0 < r → Near y z r → Near (m.act y) (m.act z) (R*r)

structure Link (l : Filter I) (T S : ℝ) (m : I → Map) (z w : Y) : Prop where
  arrive : Tendsto (visit m) (joint l T z) (joint l S w)
  distortion : ∃ D ∈ 𝓝[slab T] z, ∃ R > 0, ∀ᶠ n in l, distorts (m n) D R

namespace Link
variable (h : Link l T S m z w)
include h

theorem inside : ∀ᶠ v in joint l T z, (m v.1).Inside T S v.2 :=
  joint_local (P:=fun i y => (m i).act y ∈ slab S)
    (h.arrive.eventually (joint_snd.eventually self_mem_nhdsWithin))

theorem maps (a : D ∈ 𝓝[slab S] w) :
    ∃ B ∈ 𝓝[slab T] z, ∃ R > 0, ∀ᶠ n in l,
      MapsTo (m n).act B D ∧ distorts (m n) B R := by
  obtain ⟨A,j,K,k,u⟩ := h.distortion
  have e : ∀ᶠ v in joint l T z, (m v.1).act v.2 ∈ D :=
    h.arrive.eventually (joint_snd.eventually a)
  obtain ⟨B,b,C,c,d⟩ := Filter.mem_prod_iff.mp e
  refine ⟨A ∩ C,inter_mem j c,K,k,?_⟩
  filter_upwards [u,b] with n q v
  exact ⟨fun y p => @d (n,y) ⟨v,p.2⟩,fun _ r _ s _ t => q r.1 s.1 t⟩

theorem converge (a : Converges l S f F w) :
    Tendsto (Function.uncurry (via m f)) (joint l T z) (𝓝 (F w)) := a.comp h.arrive

end Link

end Ricci5.Lens
