import Ricci5.KummerTestZoneCongruence

/-! # Vanishing of the three moments from the projected equation on the actual test region -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.TestZone

open EguchiHanson EguchiHanson.PeriodForm MeasureTheory
open EguchiHanson.AngularForms.FrameJet
open Kummer
open Kummer.PeriodFrame (magnitude)
open ALE (Spin rad)
open Recenter VolumeRead
variable {v : Spin} {Q H : Slice} {x : Space4} {m : ℝ}

open Kummer.AxisHeat ProductAtlas
open CapRead (record strip)
open Kummer.Residual (Frame)
variable {I : Type*} [Fintype I] {ξ : Frame Space4 I} [FlatShape]
  {U W F : Tensor} {T α S t r : ℝ} {b : Tip} {P₀ : BaseMetric.Path}

omit [FlatShape] in
theorem constrained {L : Recenter.Family} {p : Plane} (k : L.Regular p)
    (e : Recenter.pick (L.phase p) (L.corrected ξ p) = 0) :
    L.Solves ξ (L.corrected ξ p) p := by
  refine ⟨k,(k.int ξ).sub (k.small.int _),?_⟩
  rw [remove,e,ALE.inject_zero,sub_zero]

theorem start (z : ∀ x, U (0,x) = 0) (P₀ : BaseMetric.Path) (T S : ℝ)
    (b : Tip) (i : Fin 3) (r : ℝ) : (record P₀ T S U b).moment i (0,r) = 0 := by
  have e : CapRead.field S b U 0 r = 0 := by
    funext d p
    simp [CapRead.field,CapRead.get,z]
  have g : BoltFrame.material 0 = 0 := by funext x i j; rfl
  simp only [Recenter.Family.moment,record,e,g,measure_zero,Pi.zero_apply]

theorem zero (h : CapRead.Regular T S α P₀ U) (z : ∀ x, U (0,x) = 0)
    (e : ∀ t ∈ Ioo 0 T, ∀ r, Recenter.pick (P₀ t (Circle.exp r))
      ((record P₀ T S U b).corrected ξ (t,r)) = 0)
    (i : Fin 3) : EqOn ((record P₀ T S U b).moment i) (fun _ => 0) (strip T) := by
  obtain ⟨D,d⟩ := h.source.bounded b
  have c : closure (Ioo 0 T ×ˢ (univ : Set ℝ)) = strip T := by
    rw [closure_prod_eq,closure_Ioo h.pos.ne,closure_univ]; rfl
  have a : EqOn ((record P₀ T S U b).moment i) (fun _ => 0) (Ioo 0 T ×ˢ univ) := by
    rintro ⟨t,r⟩ ⟨m,_⟩
    change t ∈ Ioo 0 T at m
    have l : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right m.2.le
    have j : (record P₀ T S U b).Slab ξ ((record P₀ T S U b).corrected ξ) 0 t D := by
      refine ⟨m.1.le,fun i => (h.source.continuous b i).mono (Set.prod_mono l Subset.rfl),
        fun i s u => d i s (l u),start z _ _ _ _,?_⟩
      intro s q y
      have x : s ∈ Ioo 0 T := ⟨q.1,q.2.trans_lt m.2⟩
      exact constrained (h.valid b x y) (e s x y)
    exact j.zero i t (right_mem_Icc.mpr m.1.le) r
  exact a.of_subset_closure (h.source.continuous b i) continuousOn_const
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl) c.ge

end Ricci5.TestZone
