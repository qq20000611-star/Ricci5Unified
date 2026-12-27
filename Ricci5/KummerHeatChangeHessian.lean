import Ricci5.KummerHeatChangeSecond

/-! # Spatial Hessian of a scalar field in a moving chart -/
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

theorem second_chain (h : high T α D F) (u : z ∈ D) (i j : Ix) :
    ds i (ds j F) z =
      ∑ l, ((∑ k, ds k (ds l (F ∘ moveTo ψ)) (moveTo φ z) * ds i (φ k) z) * ds j (φ l) z +
        ds l (F ∘ moveTo ψ) (moveTo φ z) * ds i (ds j (φ l)) z) := by
  have e : ds j F =ᶠ[𝓝 z]
      (fun x => ∑ l, (ds l (F ∘ moveTo ψ) ∘ moveTo φ) x * ds j (φ l) x) :=
    (r.source.openSet.eventually_mem u).mono fun _ d => r.pull_ds h d j
  have v l := ((r.transfer h _ (r.forward u)).space l).near.self_of_nhdsWithin
      (r.target.slabSet (r.forward u))
  have b l := (r.smooth l z u).space j
  let q₀ : Coeff Unit := ⟨fun _ _ => 0,fun _ _ _ => 0,fun _ _ => 0⟩
  have c := Match.total (fun l =>
    (spatial_code q₀ T (spatial_chain (r.last u) (v l))).mul
      (spatial_code q₀ T ((b l).near.self_of_nhdsWithin (r.source.slabSet u))))
  refine (same_ds e i).eq_of_nhds.trans ((c.space i).trans ?_)
  simp only [Jet.sum_d,Jet.mul_d_apply,code_d,code_v]
  exact Finset.sum_congr rfl fun l _ => by rw [ds_chain (r.last u) (v l)]; rfl

end Sheet

end Ricci5.HeatChange
