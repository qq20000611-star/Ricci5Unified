import Ricci5.KummerB2Field
import Ricci5.KummerB2Partition

/-! # Additivity of divergence for the finite partition -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Y ι : Type*} [TopologicalSpace Y] {R : ℝ} {site : Y → ι}

namespace Cover
variable (C : Cover R site)

open Schauder.SecondOrder.Change
open MeasureTheory
variable {g : ι → X → Mx} {W : ι → X → X} {φ : Y → ℝ}

theorem div_sum {α : Type*} (s : Finset α) {v : α → ι → X → X} {i x}
    (a : ∀ b ∈ s, ContDiffAt ℝ 2 (v b i) x)
    (e : ∀ᶠ y in 𝓝 x, ∑ b ∈ s, v b i y = W i y) :
    ∑ b ∈ s, div g (v b) i x = div g W i x := by
  have d l : D (fun y => W i y l) l x = ∑ b ∈ s, D (fun y => v b i y l) l x := by
    have u : (fun y => W i y l) =ᶠ[𝓝 x] fun y => ∑ b ∈ s, v b i y l :=
      e.mono fun y h => by dsimp; rw [← h,Finset.sum_apply]
    rw [partial_germ_eq u,partialDeriv,fderiv_fun_sum
      (fun b hb => (contDiffAt_pi.mp (a b hb) l).differentiableAt (by norm_num)),_root_.sum_apply]
    rfl
  have p l : W i x l = ∑ b ∈ s, v b i x l := by rw [← e.self_of_nhds,Finset.sum_apply]
  unfold div vectorDiv
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_add_distrib,d,Finset.sum_comm]
  simp only [p,Finset.mul_sum]

namespace Partition
variable {C} (P : C.Partition)

theorem add (b : C.Vector g W) (i x) (h : x ∈ ball (0:X) R) :
    ∑ l ∈ P.index, div g (C.times (P.weight l) W) i x = div g W i x := by
  apply div_sum P.index (fun l _ => (b.multiply (P.smooth l)).smooth _ _ h)
  exact Eventually.of_forall fun y => by
    simp only [times,← Finset.sum_smul,P.sum,one_smul]

theorem off_patch [T2Space Y] (i y) (a : y ∉ C.patch i) :
    read (site:=site) (div g (C.times (P.weight i) W)) y = 0 := by
  have h : C.chart (site y) 0 ∈ (C.core i)ᶜ := by
    rw [C.center]
    exact fun e => a (C.core_le i e)
  apply div_zero (i:=site y)
  filter_upwards [(C.chart (site y)).continuousAt (C.source _ (mem_ball_self C.pos))
    |>.eventually ((C.core_closed _).isOpen_compl.mem_nhds h)] with z e
  simp [times,P.off i _ e]

/-- Extend the local vector by zero beyond its chart before integration. -/
def piece (W : ι → X → X) (i : ι) :=
  (ball (0:X) R).indicator (C.times (P.weight i) W i)

theorem piece_near (W : ι → X → X) {i x} (h : x ∈ ball (0:X) R) :
    P.piece W i =ᶠ[𝓝 x] C.times (P.weight i) W i :=
  eventually_of_mem (isOpen_ball.mem_nhds h) fun _ k => Set.indicator_of_mem k _

theorem piece_zero (W : ι → X → X) (i x) (h : x ∉ closedBall (0:X) (R/2)) :
    P.piece W i x = 0 := by
  by_cases hx : x ∈ ball (0:X) R
  · have a : C.chart i x ∉ C.core i := by
      rintro ⟨y,hy,e⟩
      have dy := C.source i (closedBall_subset_ball (half_lt_self C.pos) hy)
      have q := (C.chart i).injOn dy (C.source i hx) e
      exact h (q ▸ hy)
    rw [(P.piece_near W hx).self_of_nhds,times,P.off _ _ a,zero_smul]
  exact Set.indicator_of_notMem hx _

theorem piece_div (g : ι → X → Mx) (W : ι → X → X)
    {i x} (h : x ∈ ball (0:X) R) :
    vectorDiv (g i) (P.piece W i) x = div g (C.times (P.weight i) W) i x := by
  have e := P.piece_near W (i:=i) h
  have d l : (fun y => P.piece W i y l) =ᶠ[𝓝 x] fun y => C.times (P.weight i) W i y l :=
    e.mono fun _ q => congrFun q _
  simp only [div,vectorDiv,partial_germ_eq (d _),e.self_of_nhds]

end Partition
end Cover
end Ricci5.Kummer.AxialGauge
