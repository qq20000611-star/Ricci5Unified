import Ricci5.KummerOpticsSpectrum

/-! # Continuity and zero initial values on the whole observation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

variable {J : Type} {v : I → Sample J}

theorem cont (k : Fraction α) (h : Envelope l T α f z) :
    ∀ᶠ a in joint l T z, ContinuousWithinAt (f a.1) (slab T) a.2 := by
  obtain ⟨D,d,_,_,e⟩ := (h.bound k).lower.value
  have u : ∀ᶠ y in 𝓝[slab T] z, D ∈ 𝓝[slab T] y :=
    eventually_eventually_nhdsWithin.mpr d
  filter_upwards [joint_fst.eventually e,joint_snd.eventually u,joint_snd.eventually d]
    with a p m n
  exact (p.2.cont one_pos _ n).mono_of_mem_nhdsWithin m

theorem admissible (k : Fraction α) (h : ∀ᶠ i in l, (v i).initial = b)
    (u : ∀ᶠ i in l, (v i).initial = true → ∀ x j, (v i).field j (0,x) = 0)
    (m : z ∈ region b) (j : J) (a : Envelope l 1 α (Sample.read v j) z) :
    Admissible l 1 (Sample.read v j) z := by
  have f : ∀ᶠ y in 𝓝[slab 1] z, y.1 = 0 → b = true := by
    cases b
    · have s : 0 < z.1 := lt_of_lt_of_le (by norm_num [Weighted.start]) m.1.1
      filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_fst.eventually (lt_mem_nhds s))]
        with w e using fun r => (e.ne' r).elim
    exact Eventually.of_forall fun _ _ => rfl
  filter_upwards [joint_fst.eventually h,joint_fst.eventually u,joint_snd.eventually f,
    a.smooth,cont k a] with w d e r s t
  refine ⟨s,t,fun y => ?_⟩
  simpa only [Sample.read,←y] using e (d.trans (r y)) w.2.2 j

end Ricci5.Optics
