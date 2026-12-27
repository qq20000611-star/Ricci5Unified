import Ricci5.KummerCovariantScalarBochner
import Ricci5.KummerPolarOnto

/-! # Euler points determine continuous scalar and tensor fields up to the bolt -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltScalar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open Kummer.Residual EguchiHanson EguchiHanson.AngularForms
open BoltFrame (encode spherical)
open Spatial (standard)
variable {x y z p : Space4} {q : C2} {d : Bool} {V : ALE.Spin}
    {a t r u : ℝ} {ι : Type*} [Fintype ι] {b : Frame Space4 ι}

def free := ({(0:ℂ)}ᶜ ×ˢ {(0:ℂ)}ᶜ : Set C2)

theorem dense : Dense free :=
  (dense_compl_singleton _).prod (dense_compl_singleton _)

variable [FlatShape]

theorem cover (e : q ∈ free) :
    ∃ x ∈ chart 1, eulerPoint 1 x = q := by
  obtain ⟨x,m,l⟩ := polar_onto one_pos (radiusSq q+1)
    (show q ∈ affineCell (radiusSq q+1) from ⟨by linarith,e.1,e.2⟩)
  exact ⟨x,polar_chart m,l⟩

theorem principle {D : Set C2} (c : IsClosed D) (k : ∀ x ∈ chart 1, eulerPoint 1 x ∈ D)
    (q : C2) : q ∈ D := by
  refine closure_minimal (s:=free) ?_ c (dense q)
  intro y m
  obtain ⟨x,a,rfl⟩ := cover m
  exact k x a

theorem determine {D : Set Space4} (c : IsClosed D)
    (k : ∀ x ∈ chart 1, spherical false 1 x ∈ D) (x : Space4) : x ∈ D := by
  have m := principle (D:=encode ⁻¹' D) (c.preimage encode.continuous)
    (fun y a => by simpa [spherical,BoltFrame.mapped,BoltFrame.point_north] using k y a)
    (encode.symm x)
  simpa using m

end Ricci5.BoltScalar
