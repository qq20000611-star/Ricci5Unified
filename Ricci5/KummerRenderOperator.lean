import Ricci5.KummerRenderMaterial

/-! # Evaluation of the principal diffusion by physical spacetime derivatives -/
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

theorem full (r : z.1 ∈ Ioo 0 T) : 𝓝[slab T] z = 𝓝 z := by
  apply nhdsWithin_eq_nhds.mpr
  exact continuousAt_fst (Icc_mem_nhds r.1 r.2)

omit [FiniteDimensional ℝ V] in
theorem Material.second (h : ∀ᶠ y in 𝓝 z, Material a u y) (l : Dual W)
    (e : ∀ᶠ y in 𝓝 z, F y = l (u y).x) (r : z.1 ∈ Ioo 0 T)
    (s : Second T α F z) (i j : Ix) : ds i (ds j F) z = l ((u z).dd (a.e i) (a.e j)) := by
  have t := s.value.near
  rw [full r] at t
  apply ds_eq (f:=fun y => (u y).d (a.e j)) l _ ((s.space j).near.self_of_nhdsWithin
    (show z ∈ slab T from Ioo_subset_Icc_self r)) (evald (h.self_of_nhds.hessian i) (a.e j))
  filter_upwards [h,eventually_eventually_nhds.mpr e,t] with y b c d using b.first l c d j

omit [FiniteDimensional ℝ V] in
theorem Material.code_eq {g : Jet V} (h : ∀ᶠ y in 𝓝 z, Material a u y) (l : Dual W)
    (e : ∀ᶠ y in 𝓝 z, F y = l (u y).x) (r : z.1 ∈ Ioo 0 T)
    (s : Second T α F z) (m : g.Metric b) (c : symbol Q z = co a b) :
    (u z).take a (symbol Q z) b l = code T Q z F := by
  have k := h.self_of_nhds
  apply HeatJet.Jet.ext
  · exact e.self_of_nhds.symm
  · ext j
    exact (k.first l e (s.value.near.self_of_nhdsWithin
      (show z ∈ slab T from Ioo_subset_Icc_self r)) j).symm
  rw [HeatJet.code_op,AtlasHeat.Coeff.principal,k.clock l e r]
  simp only [Data.take,Material.second h l e r s]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e (j : Ix) : Q.A i j z = a.l j (b (a.l i)) := congrFun ((congrFun c i).trans (co_row m _ _)) j
  conv_lhs => rw [←a.expand (b (a.l i))]
  simp only [e,map_sum,map_smul,smul_eq_mul]

end Ricci5.Render
