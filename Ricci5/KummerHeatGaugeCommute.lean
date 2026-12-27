import Ricci5.FibreRoughBochner
import Ricci5.FibreBianchiLie

/-! # Commuting covariant derivatives of constant covectors in dimension five -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology Matrix
open scoped ContDiff
namespace Ricci5.HeatGauge

open LocalMetric LocalMetric.ShiftedSlice
open LocalMetric.ShiftedSlice.Bochner
local notation "∂₀" => partialDeriv
local notation "Γ" => christoffel
variable {g : Space5 → MetricMatrix} {x : Space5} {p v : Space5} {i j k : Index5}

def H (g : Space5 → MetricMatrix) (p : Space5) := gradOne g (fun _ => p)

theorem H_eq (g : Space5 → MetricMatrix) (p x : Space5) (i j : Index5) :
    H g p x i j = -(∑ l, Γ g x l i j * p l) := by simp [H,gradOne,connOne]

theorem H_symm (h : RegularAt g x) (p : Space5) (i j : Index5) :
    H g p x i j = H g p x j i := by
  simp only [H_eq,fibre_symbol_symm h _ i j]

theorem nabla_symm (h : RegularAt g x) (p : Space5) (i j k : Index5) :
    nablaTensor g (H g p) x i j k = nablaTensor g (H g p) x i k j := by
  have e : (fun y => H g p y j k) =ᶠ[𝓝 x] (fun y => H g p y k j) :=
    h.near.mono fun _ t => H_symm t p j k
  simp only [nablaTensor,partial_germ_eq e,fun l => H_symm h p l k,
    fun l => H_symm h p l j]
  ring

theorem commute (h : RegularAt g x) (p : Space5) (j : Index5) :
    (∑ i, ∑ k, (g x)⁻¹ i k *
      (nablaTensor g (H g p) x i j k - nablaTensor g (H g p) x j i k)) =
      ∑ t, ricci g x t j * ((g x)⁻¹ *ᵥ p) t := by
  let W : Space5 → Space5 := fun _ => (g x)⁻¹ *ᵥ p
  have a : lowerField g W x = p := by
    simp only [lowerField,W,mulVec_mulVec,mul_nonsing_inv _ h.at_point.det_pos.ne'.isUnit,one_mulVec]
  have b (i k : Index5) :=
    riemann_on_one (b:=fun _ => p) h (fun _ => contDiffAt_const) i j k
  have d (i k : Index5) :=
    riemann_on_one (b:=lowerField g W) h (lower_c2 h (fun _ => contDiffAt_const)) i j k
  change _ = ∑ t, OrthogonalSlice.fibreRicci g x t j * W x t
  rw [←contracted_commutator (W:=W) h (fun _ => contDiffAt_const) j]
  simp only [H,b,d,a]

end Ricci5.HeatGauge
