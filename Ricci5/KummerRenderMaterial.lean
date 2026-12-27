import Ricci5.KummerRenderDirection

/-! # Material slots along a spatial line and a time line -/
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

structure Material (a : Frame V Ix) (u : Y → Data V W) (z : Y) : Prop where
  space : ∀ i, HasDerivAt (fun t => (u (slide i t z)).x) ((u z).d (a.e i)) 0
  hessian : ∀ i, HasDerivAt (fun t => (u (slide i t z)).d) ((u z).dd (a.e i)) 0
  time : HasDerivAt (fun t => (u (t,z.2)).x) (u z).t z.1

theorem ds_eq {f : Y → W} {v : W} (l : Dual W) (e : ∀ᶠ y in 𝓝 z, F y = l (f y))
    (r : AtlasHeat.SpatialAt F z) (h : HasDerivAt (fun t => f (slide i t z)) v 0) :
    ds i F z = l v := by
  apply (spatial_rate r i).unique
  apply (l.hasFDerivAt.comp_hasDerivAt 0 h).congr_of_eventuallyEq
  exact e.filter_mono (tends i z)

omit [FiniteDimensional ℝ V] in
theorem Material.first (h : Material a u z) (l : Dual W)
    (e : ∀ᶠ y in 𝓝 z, F y = l (u y).x)
    (r : AtlasHeat.SpatialAt F z) (i : Ix) : ds i F z = l ((u z).d (a.e i)) :=
  ds_eq (f:=fun y => (u y).x) l e r (h.space i)

omit [FiniteDimensional ℝ V] in
theorem Material.clock (h : Material a u z) (l : Dual W)
    (e : ∀ᶠ y in 𝓝 z, F y = l (u y).x) (r : z.1 ∈ Ioo 0 T) :
    AtlasHeat.rate T F z = l (u z).t := by
  have t : Tendsto (fun s => (s,z.2)) (𝓝 z.1) (𝓝 z) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  rw [AtlasHeat.rate,derivWithin_of_mem_nhds (Icc_mem_nhds r.1 r.2)]
  exact ((l.hasFDerivAt.comp_hasDerivAt _ h.time).congr_of_eventuallyEq
    (show (fun t => F (t,z.2)) =ᶠ[𝓝 z.1] _ from t.eventually e)).deriv

end Ricci5.Render
