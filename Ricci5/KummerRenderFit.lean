import Ricci5.KummerRenderAxis
import Ricci5.KummerRenderOperator

/-! # Realization of the formal phase frame by its coordinate functions -/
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

variable {a : Frame (Space X) Ix} {ξ : I → Field} {R : I → Y → Data (Space X) X}
  {P : Y → Pulse X I} {Z : I → Ix → Field} {b d : Sharp (Space X)}
  {F G : Y → Data (Space X) (Form (Space X))}
  {u : Y → Space X} {w : Ix → Field} {m : Ix → Ix → Field}

omit [FiniteDimensional ℝ X] [Fintype I] in
theorem fits {g : Jet (Space X)} (e : Axes ξ) (t : z.1 ∈ Ioo 0 T)
    (k : Axial a) (v : ∀ i, ∀ᶠ y in 𝓝 z, Material a (R i) y)
    (w : ∀ i j, ∀ᶠ y in 𝓝 z, Z i j y = side a j (R i y).x)
    (s : ∀ i j, Second T α (Z i j) z)
    (m : g.Metric b) (c : symbol Q z = co a b) :
    Fits (pulse T R ξ z) a b T Q z Z ξ :=
  ⟨k,c,fun i j => Material.code_eq (v i) _ (w i j) t (s i j) m c,fun i j => e.slope i j z,
    fun i j k => e.bend i j k z,fun _ => rfl⟩

structure Path (a : Frame (Space X) Ix) (P : Y → Pulse X I) (z : Y) : Prop where
  vector : ∀ i, Material a (fun y => (P y).vector i) z
  slope : ∀ i j, HasDerivAt (fun t => (P (slide j t z)).slope i)
    ((P z).bend i * q (a.e j)) 0

omit [FiniteDimensional ℝ X] [Fintype I] in
theorem path (e : Axes ξ) (k : Axial a) (t : z ∈ slab T)
    (v : ∀ i, Material a (R i) z) (s : ∀ i, Second T α (ξ i) z) :
    Path a (pulse T R ξ) z := by
  refine ⟨v,fun i j => ?_⟩
  have h : q (a.e j) = if j=0 then 1 else 0 := by
    simp only [←k.axis,k.basis 0 j,eq_comm (a:=0) (b:=j)]
  have b := spatial_rate (((s i).space 0).near.self_of_nhdsWithin t) j
  rw [e.bend] at b
  simp only [pulse,h,mul_ite,mul_one,mul_zero]
  simpa only [ite_true] using b

end Ricci5.Render
