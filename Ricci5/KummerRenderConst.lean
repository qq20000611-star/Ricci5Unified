import Ricci5.KummerRenderOperator

/-! # Jets of locally constant fields and finite products -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
variable {V X W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T α : ℝ} {z : Y} {i j k : Ix} {I J : Type*} [Fintype I] {Q : Coeff J}

variable {a : Frame V Ix} {u : Y → Data V W} {F : Field} {b : Sharp V}

open AtlasHeat (Smooth)

theorem same_code {G : Field} (h : z ∈ slab T) (Q : Coeff J) (e : F =ᶠ[𝓝 z] G) :
    code T Q z F = code T Q z G :=
  HeatJet.Jet.ext e.eq_of_nhds (funext fun i => (AtlasHeat.same_ds e i).eq_of_nhds)
    (Upgrade.Box.principal_same Q h (e.filter_mono nhdsWithin_le_nhds))

theorem constant (Q : Coeff J) (T : ℝ) (z : Y) (c : ℝ) :
    code T Q z (fun _ => c) = lit (symbol Q z) c := by
  have e (j : Ix) : ds j (fun _ => c) = (fun _ => 0) := by
    funext y; simp [ds,show AtlasHeat.slice (fun _ => c) y.1 = (fun _ => c) from rfl]
  apply HeatJet.Jet.ext
  · rfl
  · ext k; exact congrFun (e k) _
  simp [code,AtlasHeat.Coeff.principal,e,AtlasHeat.rate,ds,show AtlasHeat.slice (fun _ => 0) z.1 = (fun _ => 0) from rfl,lit]

theorem constant_product {f g : I → Field} (Q : Coeff J) (r : 0 < T)
    (t : z ∈ slab T) (p : ∀ i, Smooth T (f i) z) (q : ∀ i, Smooth T (g i) z)
    (c : ℝ) (e : ∀ᶠ y in 𝓝 z, ∑ i, f i y * g i y = c) :
    (∑ i, code T Q z (f i) * code T Q z (g i)) = lit (symbol Q z) c := by
  simp_rw [←HeatJet.code_mul Q r t (p _) (q _)]
  rw [←HeatJet.code_total Q r t (f:=fun i => f i * g i) (fun i => (p i).mul (q i))]
  exact (same_code t Q (G:=fun _ => c) e).trans (constant Q _ _ _)

end Ricci5.Render
