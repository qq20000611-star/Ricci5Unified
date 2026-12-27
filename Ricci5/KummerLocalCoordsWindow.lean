import Ricci5.KummerLocalCoordsLocal

/-! # Local existence in coordinates with normalized symbol -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.LocalCoords

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {b : Ix → Field} {r : ℝ} {φ : Ix → Field}

open Metric

def DataAt (T α : ℝ) (q : Coeff J) (b : Ix → Field) (z : Y) :=
  Elliptic T α q z ∧ ∀ j, Local T α (b j) z

theorem normalized_chart (k : Fraction α) (m : slab T ∈ 𝓝 z) (s : 0 < z.1)
    (h : ∀ᶠ y in 𝓝 z, DataAt T α q b y)
    (e : ∀ i j, q.excess i j z = 0) :
    ∃ φ, Around T α q b φ z := by
  have l := mem_of_mem_nhds m
  have p := s.trans_le l.2
  have t : 0 < T+1 := by positivity
  have u := h.filter_mono (show 𝓝[slab T] z ≤ 𝓝 z from nhdsWithin_le_nhds)
  obtain ⟨r,g,a⟩ := choose_box k t l (u.mono fun _ d => d.1) e (u.mono fun _ d => d.2)
  let B j y := g.cutoff.u y * b j y
  have v j : Good T α (B j) := by
    refine ⟨disk T z r,⟨inter_subset_right,fun y w b => ⟨?_,w⟩⟩,disk_compact _ _ _,?_⟩
    · by_contra f
      exact b (mul_eq_zero_of_left (g.cutoff.off y f) _)
    intro y w
    exact ⟨(smooth_local k g.cutoff.smooth).mul (a y w j),contDiffAt_id⟩
  have d : Global T α (T+1) g.wide B := ⟨k,t,p.le,by nlinarith,g.small_wide k t,v⟩
  obtain ⟨φ,y⟩ := d.chart m s
  refine ⟨φ,y.basis,?_⟩
  filter_upwards [y.near,closedBall_mem_nhds z (half_pos g.radius)] with x f w i
  have z₀ := g.cutoff.one x w
  have b₀ := (f i).2
  rw [Box.wide,retain q z₀] at b₀
  exact ⟨(f i).1,b₀.trans (by simp only [advect,B,z₀,one_mul])⟩

end Ricci5.LocalCoords
