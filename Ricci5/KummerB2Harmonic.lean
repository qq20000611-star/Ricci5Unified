import Ricci5.KummerB2Cover
import Ricci5.KummerLocalMaximum

/-! # Descending scalar fields and the compact maximum principle -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Y ι : Type*} [TopologicalSpace Y] {R : ℝ} {site : Y → ι}

namespace Cover
variable (C : Cover R site)

open Bochner (scalarLap strong_local_max)

def Compatible (u : ι → X → ℝ) :=
  ∀ i k x, x ∈ ball (0:X) R → C.chart i x ∈ C.patch k →
    u i x = u k (C.Tr i k x)

def read (u : ι → X → ℝ) (y : Y) := u (site y) 0

variable {C} {u : ι → X → ℝ}

theorem Compatible.at_chart (a : C.Compatible u) (i x) (hx : x ∈ ball (0:X) R) :
    read (site:=site) u (C.chart i x) = u i x := by
  let j := site (C.chart i x)
  have h : C.chart j 0 = C.chart i x := C.center _
  have e : C.Tr i j x = 0 := by
    unfold Tr
    rw [Function.comp_apply,← h,(C.chart j).left_inv (C.source j (mem_ball_self C.pos))]
  rw [a i j x hx ⟨0,mem_ball_self C.pos,h⟩,e]
  rfl

theorem Compatible.germ (a : C.Compatible u) (i x) (hx : x ∈ ball (0:X) R) :
    read (site:=site) u ∘ C.chart i =ᶠ[𝓝 x] u i :=
  eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ k => a.at_chart _ _ k

theorem Compatible.cont (a : C.Compatible u)
    (d : ∀ i x, x ∈ ball (0:X) R → ContinuousAt (u i) x) :
    Continuous (read (site:=site) u) :=
  C.continuous fun i x hx => (d i x hx).congr (a.germ i x hx).symm

theorem Compatible.constant [CompactSpace Y] [ConnectedSpace Y] (a : C.Compatible u)
    {g : ι → X → Mx} (d : ∀ i x, x ∈ ball (0:X) R →
      RegularAt (g i) x ∧ ContDiffAt ℝ 2 (u i) x ∧ scalarLap (g i) (u i) x = 0) :
    ∃ t, ∀ i x, x ∈ ball (0:X) R → u i x = t := by
  let f := read (site:=site) u
  have s : Continuous f := a.cont fun i x hx => (d i x hx).2.1.continuousAt
  obtain ⟨y,_,m⟩ := isCompact_univ.exists_isMaxOn univ_nonempty s.continuousOn
  let L := {z | f z = f y}
  have o : IsOpen L := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    let i := site z
    have h : 0 ∈ ball (0:X) R := mem_ball_self C.pos
    have b : ∀ᶠ x in 𝓝 0, RegularAt (g i) x ∧ ContDiffAt ℝ 2 (u i) x ∧
        scalarLap (g i) (u i) x = 0 :=
      eventually_of_mem (isOpen_ball.mem_nhds h) (d i)
    have max : IsLocalMax (u i) 0 := by
      filter_upwards [a.germ i 0 h] with x hx
      rw [← hx]
      change f (C.chart i x) ≤ f z
      rw [show f z=f y from hz]
      exact m (mem_univ _)
    have e := strong_local_max (b.mono fun _ k => k.1) (b.mono fun _ k => k.2.1)
      (b.mono fun _ k => k.2.2.ge) max
    rw [← C.nhds z]
    exact ((a.germ i 0 h).and e).mono fun _ k => (k.1.trans k.2).trans hz
  have c : IsClopen L := ⟨isClosed_eq s continuous_const,o⟩
  have e := c.eq_univ ⟨y,rfl⟩
  refine ⟨f y,fun i x hx => ?_⟩
  rw [← a.at_chart i x hx]
  exact show C.chart i x ∈ L by rw [e]; exact mem_univ _

end Cover
end Ricci5.Kummer.AxialGauge
