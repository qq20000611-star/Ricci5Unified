import Ricci5.KummerRenderSheet
import Ricci5.KummerChannelEngine

/-! # Direct passage from the sheared covariant equation to smooth heat charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
namespace Chart
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [Fintype I] {C : Chart X I} {T α : ℝ} {z : Y} {U : Set Y}

open Channel
def system (C : Chart X I) (T : ℝ) : Law :=
  ⟨C.Q.A,Compensate.rawDrift T C.Q (C.drift T) C.Z C.ξ⟩

theorem interior_time (h : Bootstrap.Interior T α U) (e : z ∈ U) : z.1 ∈ Ioo 0 T := by
  rw [←interior_Icc,mem_interior_iff_mem_nhds]
  have p : Tendsto (fun t => (t,z.2)) (𝓝 z.1) (𝓝 z) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (p.eventually (h.openSet.eventually_mem e)).mono fun _ u => h.slabSet u

theorem raw (h : Bootstrap.Interior T α U) (n : U.Nonempty)
    (r : ∀ z ∈ U, C.Regular T α z)
    (o : ∀ z ∈ U, ∀ x y, C.op T z x y = 0) :
    LocalCoords.Raw T α C.Q (C.drift T) C.Z C.ξ C.M U := by
  have t (x : Y) (l : x ∈ U) : ∀ᶠ y in 𝓝 x, C.Regular T α y :=
    (h.openSet.eventually_mem l).mono r
  have d (x : Y) (l : x ∈ U) : Bochner.Description T α C.Q (C.drift T) C.Z C.ξ C.M x := by
    have s := r x l
    exact description s.direction (h.slabSet l) s.axes ((t x l).mono fun _ a => a.metric)
      s.symmetric s.phase s.lift s.dual s.rate
  obtain ⟨x,l⟩ := n
  refine ⟨h,(r x l).axes.vertical (vector_zero (r x l).direction _),d,fun y u => ?_⟩
  have w := r y u
  have a := t y u
  exact evolution (interior_time h u) w.direction w.axes
    (fun i => a.mono fun _ j => j.cycle i) (a.mono fun _ j => j.symmetric)
    w.reference (a.mono fun _ j => j.material) (a.mono fun _ j => j.refMetric)
    (a.mono fun _ j => j.metric) w.coeff w.advect (d y u) (o y u)

theorem solved (h : Bootstrap.Interior T α U)
    (r : ∀ z ∈ U, C.Regular T α z)
    (o : ∀ z ∈ U, ∀ x y, C.op T z x y = 0) :
    Solved T α (C.system T) U :=
  fun z l => of_raw (raw h ⟨z,l⟩ r o) z l

end Chart

end Ricci5.Render
