import Ricci5.KummerOnBallEquation

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Simultaneous interior convergence on a countable family of balls.
Each extraction refines the previous sequence. The diagonal follows each
fixed row eventually, which preserves the same local limit on that ball. -/
noncomputable section
open Set Metric Filter Topology Function
namespace Ricci5.Kummer.Schauder.SecondOrder
open ChartCompactness LocalMetric LocalMetric.ShiftedSlice

private def Follows (ψ φ : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ k, n ≤ k ∧ ψ n = φ k

private theorem follows_around {X V : Type*} [PseudoMetricSpace X] [MetricSpace V]
    {ψ φ : ℕ → ℕ} (h : Follows ψ φ) (w : ℕ → X → V) {v : X → V}
    (lim : ConvergesAround (w ∘ φ) v) : ConvergesAround (w ∘ ψ) v := by
  intro x ε he
  obtain ⟨r,hr,H⟩ := lim x ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  refine ⟨r,hr,?_⟩
  filter_upwards [h,eventually_ge_atTop N] with n hn hn'
  obtain ⟨k,hk,eq⟩ := hn
  simp only [comp_apply,eq]
  exact hN k (hn'.trans hk)

private theorem follows_c2 {ψ φ : ℕ → ℕ} {Ω : Set E} (h : Follows ψ φ)
    (w : ℕ → E → E) {v : E → E} (lim : OpenC2Limit Ω (w ∘ φ) v) :
    OpenC2Limit Ω (w ∘ ψ) v :=
  ⟨lim.reg,follows_around h (fun n (x : Ω) => w n x) lim.value,
    follows_around h (fun n (x : Ω) => fderiv ℝ (w n) x) lim.first,
    follows_around h (fun n (x : Ω) => fderiv ℝ (fderiv ℝ (w n)) x) lim.second⟩

private theorem diagonal_choice {ι : Type*} [Countable ι] (P : ι → (ℕ → ℕ) → Prop)
    (keep : ∀ i ψ φ, P i φ → Follows ψ φ → P i ψ)
    (step : ∀ i φ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P i (φ ∘ ψ)) :
    ∃ φ, StrictMono φ ∧ ∀ i, P i φ := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨id,strictMono_id,fun i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨a,ha⟩ := exists_surjective_nat ι
    let Row := {φ : ℕ → ℕ // StrictMono φ}
    choose pick mono good using fun (n : ℕ) (s : Row) => step (a n) s.val s.property
    let rows : ℕ → Row := Nat.rec ⟨id,strictMono_id⟩ fun n s =>
      ⟨s.val ∘ pick n s,s.property.comp (mono n s)⟩
    have later (m n : ℕ) (h : m ≤ n) (k : ℕ) :
        ∃ j, k ≤ j ∧ (rows n).val k = (rows m).val j := by
      induction n, h using Nat.le_induction generalizing k with
      | base => exact ⟨k,le_rfl,rfl⟩
      | succ n _ ih =>
        obtain ⟨j,le,eq⟩ := ih (pick n (rows n) k)
        exact ⟨j,((mono n (rows n)).id_le k).trans le,eq⟩
    let d := fun n => (rows n).val n
    have md : StrictMono d := by
      apply strictMono_nat_of_lt_succ
      intro n
      exact (rows n).property ((Nat.lt_succ_self n).trans_le
        ((mono n (rows n)).id_le (n+1)))
    refine ⟨d,md,?_⟩
    intro i
    obtain ⟨m,rfl⟩ := ha i
    apply keep (a m) d (rows (m+1)).val (good m (rows m))
    exact (eventually_ge_atTop (m+1)).mono fun n hn => later (m+1) n hn n

theorem OnBall.simultaneous {ι : Type*} [Countable ι] {o : ι → E} {R α B : ℝ}
    {u : ι → ℕ → E → E} {g : ι → MetricField} {f : ι → E → E}
    (hr : 0 < R) (ha : 0 < α) (h : ∀ i n, OnBall (u i n) (o i) R α B)
    (reg : ∀ i x, x ∈ ball (o i) R → RegularAt (g i) x)
    (rhs : ∀ i x, x ∈ ball (o i) R →
      Tendsto (fun n => roughOne (g i) (u i n) x) atTop (𝓝 (f i x))) :
    ∃ (φ : ℕ → ℕ) (v : ι → E → E), StrictMono φ ∧ ∀ i,
      OpenC2Limit (ball (o i) R) (u i ∘ φ) (v i) ∧
      (∀ r : ℝ, r < R → OnBall (v i) (o i) r α B) ∧
      ∀ x ∈ ball (o i) R, roughOne (g i) (v i) x = f i x := by
  let P (i : ι) (φ : ℕ → ℕ) := ∃ v : E → E,
    OpenC2Limit (ball (o i) R) (u i ∘ φ) v ∧
    (∀ r : ℝ, r < R → OnBall v (o i) r α B) ∧
    ∀ x ∈ ball (o i) R, roughOne (g i) v x = f i x
  have keep : ∀ i ψ φ, P i φ → Follows ψ φ → P i ψ := by
    rintro i ψ φ ⟨v,lim,b,eq⟩ tail
    exact ⟨v,follows_c2 tail (u i) lim,b,eq⟩
  have step : ∀ i φ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P i (φ ∘ ψ) := by
    intro i φ hm
    obtain ⟨ψ,v,hψ,lim,b,eq⟩ := OnBall.solve_limit (u:=u i ∘ φ) (f:=f i) hr ha
      (fun n => h i (φ n)) (reg i) (fun x hx => (rhs i x hx).comp hm.tendsto_atTop)
    exact ⟨ψ,hψ,v,lim,b,eq⟩
  obtain ⟨φ,hm,H⟩ := diagonal_choice P keep step
  choose v hv using H
  exact ⟨φ,v,hm,hv⟩

end Ricci5.Kummer.Schauder.SecondOrder
