import Ricci5.KummerReadingReverse

/-! # Local Hölder compactness at a fixed point from normalized reads -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter I} {u v : I → ℝ}

theorem unit_envelope (d : region (early r t) ∈ 𝓝[slab 1] y)
    (a : ∀ᶠ i in l, Measured α M (u i) r x t (f i) (g i) (v i)) :
    Envelope l 1 α (fun i => measure M (start (u i) r t) r x (f i)) y :=
  ⟨_,d,1,zero_le_one,a.mono fun _ k => ⟨k.smooth,k.whole⟩⟩

theorem recover (m : Admits T r t) (s : t ∈ Ioo 0 T) (k : Fraction α)
    (h : 0 < M) (b : Tendsto u p (𝓝 T))
    (a : ∀ᶠ i in p, Measured α M (u i) r x t (f i) (g i) (v i)) :
    Puncture.Bound p α f (t,x) := by
  let d := t-1/2
  let o := fun i => (d-start (u i) r t)/r^2
  have l : Tendsto o p (𝓝 ((d-start T r t)/r^2)) :=
    (((start_cont.tendsto (T,r,t)).comp (b.prodMk_nhds tendsto_const_nhds)).const_sub d).div_const _
  have j : (d-start T r t)/r^2+(r⁻¹)^2*(1/2) ∈ Ioo 0 1 := by
    rw [show (d-start T r t)/r^2+(r⁻¹)^2*(1/2) = center T r t from
      congrArg Prod.fst (middle m.pos T t x)]
    have g : 0 ≤ Weighted.start (early r t) := by unfold Weighted.start; split <;> norm_num
    exact ⟨g.trans_lt (m.lower s.1),m.upper s.2⟩
  have q : Lens.Strong p 1 1 α (fun i => reverse d (start (u i) r t) r x) (1/2,x)
      ((reverse d (start T r t) r x).act (1/2,x)) :=
    Lens.zooms k l tendsto_const_nhds tendsto_const_nhds
      (Lens.interior _ _ l tendsto_const_nhds j)
  rw [middle m.pos] at q
  have w := unit_envelope (mem_nhdsWithin_of_mem_nhds (m.open_center s)) a
  exact restore (d:=d) h m.pos k (q.jet (w.bound k) k one_pos)

end Ricci5.Reading
