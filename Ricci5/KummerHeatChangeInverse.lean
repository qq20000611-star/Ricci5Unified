import Ricci5.KummerHeatChangeSheet

/-! # Inverse Jacobian formula and first-order transfer -/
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

open Matrix

theorem inverse_chain (u : z ∈ D) (h : SpatialAt F (moveTo φ z)) (i : Ix) :
    ds i F (moveTo φ z) =
      ∑ j, ds j (F ∘ moveTo φ) z * dual (jacobian φ z) j i := by
  let v : Row := fun k => ds k F (moveTo φ z)
  let J := mat (jacobian φ z)
  have e : (fun j => ds j (F ∘ moveTo φ) z) = v ᵥ* J :=
    funext fun j => ds_chain (r.last u) h _
  change v i = ((fun j => ds j (F ∘ moveTo φ) z) ᵥ* J⁻¹) i
  rw [e,vecMul_vecMul,show J * J⁻¹ = 1 from inv_ok (r.basis z u),vecMul_one]

theorem dual_low (j i : Ix) :
    low T α D (fun z => dual (jacobian φ z) j i) :=
  r.source.rule.inverse (m:=fun z => mat (jacobian φ z))
    (fun j i z h => (r.smooth j z h).space i) r.basis j i

theorem comp_low (h : low T α D F) : low T α R (F ∘ moveTo ψ) := by
  intro y e
  have x := r.backward e
  have q := h _ x
  have a := r.back e
  have m := slab_mem r.source x
  refine ⟨r.target.localize (fun _ d => r.on_space h d) e,a.localComp r.target.frac m q.zero,
    a.halfComp r.target.frac m q,fun i => r.loc e ?_⟩
  apply (Local.total fun j => (q.one j).mul ((r.dual_low j i _ x).zero)).congr
  filter_upwards [r.source.localize (fun y u => show moveTo φ y ∈ R from r.forward u) x,
    mem_nhdsWithin_of_mem_nhds (r.source.openSet.mem_nhds x)] with y v d
  rw [Function.comp_apply,r.inverse_chain d (r.on_space h v)]
  exact Finset.sum_congr rfl fun j _ => by rw [(same_ds (r.pull F d) j).eq_of_nhds]

theorem ds_low (h : high T α D F) (i : Ix) :
    low T α D (ds i (F ∘ moveTo ψ) ∘ moveTo φ) := by
  apply r.source.rule.congr (r.source.rule.total fun j =>
    r.source.rule.mul (show low T α D (ds j F) from fun z d => (h z d).space j) (r.dual_low j i))
  intro y d
  have w := r.on_space (F:=F) (fun z m => (h z m).value) (r.forward d)
  rw [Function.comp_apply,r.inverse_chain d w]
  exact Finset.sum_congr rfl fun j _ => by rw [(same_ds (r.pull F d) j).eq_of_nhds]

end Sheet

end Ricci5.HeatChange
