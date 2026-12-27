import Ricci5.KummerCliffPlucker

/-! # Closure of the Plücker relation in a two-jet limit -/
set_option maxHeartbeats 700000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cliff

open EguchiHanson LocalMetric
open scoped Matrix
variable {z r : ℝ} {g h : MetricField} {x : Space5}
  {F : Space5 → Space5} {A B : Space4 → Mat4}

open Filter
variable {ι : Type*} {l : Filter ι} {P : ι → Space4 → Mat4}
  {K : ι → ℝ} {b : ι → PairForm}

theorem image_limit (j : MetricTwoJetLimit l (fun _ => 0) 0 P A)
    (p : (A 0).PosDef) (i k : Fin 4) :
    Tendsto (fun t => image (P t) i k) l (𝓝 (image A i k)) := by
  unfold image lowered
  apply tendsto_finsetSum
  intro a _
  exact (j.entries i a).value.mul (j.riemann p.det_pos.ne' a k 0 1)

theorem area_limit (j : MetricTwoJetLimit l (fun _ => 0) 0 P A) (i k : Fin 4) :
    Tendsto (fun t => area (P t) i k) l (𝓝 (area A i k)) :=
  ((((j.entries i i).value.mul (j.entries k k).value).mul (j.entries 0 0).value).mul
    (j.entries 1 1).value)

theorem plucker_limit [l.NeBot]
    (v : ∀ i k, Tendsto (fun t => image (P t) i k) l (𝓝 (image A i k)))
    (w : ∀ i k, Tendsto (fun t => area (P t) i k) l (𝓝 (area A i k)))
    (e : Tendsto K l (𝓝 0))
    (q : ∀ᶠ t in l, Approx (P t) (K t) (b t)) :
    plucker (image A) = 0 := by
  have c (i k : Fin 4) : Tendsto (fun t => b t i k) l (𝓝 (image A i k)) := by
    have a : Tendsto (fun t => image (P t) i k - b t i k) l (𝓝 0) := by
      have d : Tendsto (fun t => Real.sqrt (K t ^ 2 * area (P t) i k)) l (𝓝 0) := by
        simpa using ((e.pow 2).mul (w i k)).sqrt
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ d
      filter_upwards [q] with t m
      exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (m.estimates i k))
    simpa using (v i k).sub a
  have y : Tendsto (fun t => plucker (b t)) l (𝓝 (plucker (image A))) :=
    (((c 0 1).mul (c 2 3)).sub ((c 0 2).mul (c 1 3))).add ((c 0 3).mul (c 1 2))
  exact tendsto_nhds_unique y (tendsto_const_nhds.congr' (q.mono fun _ a => a.zero.symm))

theorem obstruction (j : MetricTwoJetLimit l (fun _ => 0) 0 P A)
    (p : (A 0).PosDef) (n : plucker (image A) ≠ 0) (e : Tendsto K l (𝓝 0)) :
    ∀ᶠ t in l, ¬ ∃ y : ℝ × PairForm, 0 ≤ y.1 ∧ y.1 ≤ K t ∧ Approx (P t) y.1 y.2 := by
  classical
  let D (t : ι) (y : ℝ × PairForm) := 0 ≤ y.1 ∧ y.1 ≤ K t ∧ Approx (P t) y.1 y.2
  by_contra h
  have f : ∃ᶠ t in l, ∃ y, D t y := by simpa only [not_not,D] using not_eventually.mp h
  let m := l ⊓ 𝓟 {t | ∃ y, D t y}
  have : m.NeBot := frequently_iff_neBot.mp f
  let b t := Classical.epsilon (D t)
  have u : ∀ᶠ t in m, D t (b t) :=
    (show ∀ᶠ t in 𝓟 {t | ∃ y, D t y}, D t (b t) from
      eventually_principal.mpr fun _ d => Classical.epsilon_spec d).filter_mono inf_le_right
  have a : Tendsto (fun t => (b t).1) m (𝓝 0) := squeeze_zero' (u.mono fun _ k => k.1)
    (u.mono fun _ k => k.2.1) (e.mono_left inf_le_left)
  exact n (plucker_limit (P:=P) (b:=fun t => (b t).2)
    (fun i k => (image_limit j p i k).mono_left inf_le_left)
    (fun i k => (area_limit j i k).mono_left inf_le_left)
    a (u.mono fun _ w => w.2.2))

end Ricci5.Cliff
