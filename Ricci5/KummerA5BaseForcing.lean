import Ricci5.KummerA5PerturbMap

/-! # Putting the seed into the forcing space with an extra 1−β power -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {ι : Type} [Fintype ι] {p : Params} {b : Pattern} {P : Coefficients ι}
  {G L q : ℝ} {W : Vector ι}

structure Background (p : Params) (b : Pattern) (W : Vector ι) : Prop where
  regular : ∀ i, Regular p b (W i) p.n
  solves : ∀ i, EqOn (heat p (W i)) 0 p.strip

theorem seed_background (p : Params) (b : Pattern) (amp : ℝ) :
    Background p b (seed p b amp) :=
  ⟨seed_regular p b amp,fun _ x _ => congrFun (seed_heat _ _ _ _) x⟩

theorem Background.bounds (h : Background p b W) :
    ∃ M : ℝ, 0 < M ∧ (∀ i, GlobalU p (W i) M) ∧ (∀ i, BothU p b (W i) p.n M) := by
  choose A _ a using fun i => (h.regular i).global
  choose B _ l using fun i => (h.regular i).localU
  obtain ⟨C,c,t⟩ := collect_cost (fun i => max (A i) (B i))
  exact ⟨C,c,fun i => Full.mono (a i) zero_lt_one ((le_max_left _ _).trans (t i)),
    fun i => (l i).mono ((le_max_right _ _).trans (t i))⟩

omit [Fintype ι] in
theorem Background.deriv (h : Background p b W) (i : ι) : Classical p (W i) :=
  (h.regular i).forward.deriv

theorem weight_diff (p : Params) : (p.n:ℝ) - p.γ = 1-p.β := by
  unfold Params.γ Params.w Params.k; push_cast; ring

namespace Coefficients.Controlled
variable (a : P.Controlled p b G L) (h : Background p b W)

include a h in
theorem base_bounds : ∃ M : ℝ, 0 ≤ M ∧ ∀ i, GlobalF p (P.perturb p W i) M ∧
    ∀ c, b.atEvent c → ∀ ⦃u⦄, Centre p c u →
      Source (window p c u) (P.perturb p W i) p.α p.γ (p.ρ c u)
        (M * p.ρ c u ^ ((1:ℝ)-p.β)) := by
  obtain ⟨N,d,g,l⟩ := h.bounds
  have x := row_pos ι
  have y := a.local_nn
  have z := a.global_nn
  let M := rowPrice ι * G * N + rowPrice ι * L * N
  refine ⟨M,by unfold M; positivity,fun i =>
    ⟨Source.mono (a.outer d.le h.deriv g i) zero_lt_one (le_add_of_nonneg_right (by positivity)),?_⟩⟩
  intro c e u w
  have j := (a.inner d.le h.deriv l i c e w).change_weight w.pos p.γ
  rw [weight_diff] at j
  exact j.mono w.pos (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (Real.rpow_nonneg w.pos.le _))

include a h in
theorem base_datum (i : ι) : Datum p b (P.perturb p W i) := by
  obtain ⟨M,d,k⟩ := a.base_bounds h
  refine ⟨a.circ h.deriv (fun j => (h.regular j).forward.circ) i,
    a.sym h.deriv (fun j => (h.regular j).sym) i,⟨M,d,(k i).1⟩,M,d,?_⟩
  intro c e u t
  exact ((k i).2 c e t).mono t.pos (mul_le_of_le_one_right d
    (Real.rpow_le_one t.pos.le (t.small.le.trans p.radius.2) (sub_nonneg.mpr p.gain.lt.le)))

def base : Forcing p b ι := fun i => (a.base_datum h i).pack

def bracket (F : Forcing p b ι) (e : Solution p b ι) : Forcing p b ι :=
  a.base h + a.Dmap e + F

theorem bracket_eq (F : Forcing p b ι) (e : Solution p b ι) (i : ι) :
    EqOn (P.perturb p (W+fields e) i + (F i).src) (a.bracket h F e i).src p.strip := by
  intro x s
  rw [perturb_add,Pi.add_apply,Pi.add_apply,(a.base_datum h i).read s,a.Dmap_eq e i s]
  rfl

end Coefficients.Controlled

end Ricci5.Kummer.Terminal
