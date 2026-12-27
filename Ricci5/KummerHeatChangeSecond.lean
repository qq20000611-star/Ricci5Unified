import Ricci5.KummerHeatChangeRate

/-! # Second order parabolic regularity in the new coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.HeatChange

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

namespace Sheet
variable (r : Sheet T α φ ψ D R)
include r

theorem inverse_rate (h : high T α D F) (u : z ∈ D) :
    rate T (F ∘ moveTo ψ) (moveTo φ z) =
      rate T F z - ∑ j, ds j (F ∘ moveTo ψ) (moveTo φ z) * rate T (φ j) z := by
  have a := ((r.comp_c1 h).contDiffAt
    (r.target.openSet.mem_nhds (r.forward u))).differentiableAt one_ne_zero
  have b := rate_chain r.source.positive (r.source.slabSet u)
    ((r.move u).c.differentiableAt one_ne_zero) a
  rw [(same_rate (r.pull F u)).eq_of_nhds] at b
  exact eq_sub_iff_add_eq.mpr b.symm

theorem inverse_rate_local (h : high T α D F) (u : z ∈ D) :
    Local T α (rate T (F ∘ moveTo ψ) ∘ moveTo φ) z := by
  apply ((h z u).time.sub (Local.total fun j =>
    ((r.ds_low h j z u).zero.mul (r.smooth j z u).time))).congr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (r.source.openSet.mem_nhds u)] with y d
  exact (r.inverse_rate h d).symm

theorem transfer (h : high T α D F) : high T α R (F ∘ moveTo ψ) := by
  intro y e
  exact ⟨r.target.localize (fun _ d => r.comp_smooth h d) e,
    r.comp_low (F:=F) (fun z d => (h z d).value) y e,
    fun i => r.comp_ds h i y e,r.loc e (r.inverse_rate_local h (r.backward e))⟩

theorem transfer_map {θ : Ix → Field} (h : ∀ i, high T α D (θ i)) (e : y ∈ R) (i : Ix) :
    Second T α (θ i ∘ moveTo ψ) y :=
  r.transfer (h i) _ e

theorem pull_ds (h : high T α D F) (u : z ∈ D) (i : Ix) :
    ds i F z = ∑ j, ds j (F ∘ moveTo ψ) (moveTo φ z) * ds i (φ j) z := by
  have w := (r.transfer h _ (r.forward u)).value.near.self_of_nhdsWithin
    (r.target.slabSet (r.forward u))
  exact (same_ds (r.pull F u) i).eq_of_nhds.symm.trans (ds_chain (r.last u) w i)

end Sheet

end Ricci5.HeatChange
