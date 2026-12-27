import Ricci5.KummerCylinderJetOps

/-! # A change of parabolic coordinates with a time-independent spatial diffeomorphism -/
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

structure Map where
  start : ℝ
  speed : ℝ
  φ : E → E

namespace Map
variable {m : Map}

def clock (m : Map) (t : ℝ) := m.start + m.speed*t
def act (m : Map) (y : Y) : Y := (m.clock y.1,m.φ y.2)

def Inside (m : Map) (T S : ℝ) (z : Y) := ∀ᶠ y in 𝓝[slab T] z, m.act y ∈ slab S

theorem clock_d (m : Map) (t : ℝ) : HasDerivAt m.clock m.speed t := by
  simpa only [mul_one,clock] using! (((hasDerivAt_id' t).const_mul m.speed).const_add m.start)

theorem deriv (a : Smooth S F (m.act z)) (b : m.Inside T S z) :
    HasDerivWithinAt (fun t => (F ∘ m.act) (t,z.2)) (rate S F (m.act z) * m.speed)
      (Icc 0 T) z.1 := by
  have h : Tendsto (fun t => (t,z.2)) (𝓝[Icc 0 T] z.1) (𝓝[slab T] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds |>.prodMk_nhds
      tendsto_const_nhds,self_mem_nhdsWithin⟩
  have u : m.clock ⁻¹' Icc 0 S ∈ 𝓝[Icc 0 T] z.1 := h.eventually b
  have k := HasDerivWithinAt.comp z.1 (h:=m.clock) a.time.hasDerivWithinAt
    (m.clock_d _).hasDerivWithinAt (mapsTo_preimage _ _)
  exact k.mono_of_mem_nhdsWithin u

theorem smooth (a : Smooth S F (m.act z)) (b : m.Inside T S z)
    (p : ContDiffAt ℝ 2 m.φ z.2) : Smooth T (F ∘ m.act) z :=
  ⟨a.space.comp z.2 (f:=m.φ) p,(deriv a b).differentiableWithinAt⟩

theorem rate_eq (a : Smooth S F (m.act z)) (b : m.Inside T S z)
    (p : 0 < T) (h : z ∈ slab T) :
    rate T (F ∘ m.act) z = rate S F (m.act z) * m.speed :=
  (deriv a b).derivWithin (uniqueDiffOn_Icc p _ h)

theorem chain (a : SpatialAt F (m.act z)) (b : DifferentiableAt ℝ m.φ z.2) (i : Ix) :
    ds i (F ∘ m.act) z = ∑ j, ds j F (m.act z) * tangent m.φ i j z := by
  change fderiv ℝ (slice F (m.clock z.1) ∘ m.φ) z.2 _ = _
  rw [fderiv_comp (f:=m.φ) (g:=slice F (m.clock z.1)) z.2 a b]
  exact vec_expand (fderiv ℝ (slice F (m.clock z.1)) (m.φ z.2)) (fderiv ℝ m.φ z.2 (e i))

end Map

end Ricci5.Lens
