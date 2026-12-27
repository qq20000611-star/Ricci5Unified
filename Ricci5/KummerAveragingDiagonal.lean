import Ricci5.KummerRescalingRadial

/-! # A diagonal criterion for local uniform estimates over arbitrary varying sets -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Averaging

open MeasureTheory Kummer.AxisHeat AtlasHeat Parametrix Cylinder Upgrade
open Metric
variable {I : Type*} {l : Filter I} {p : Ultrafilter ℕ}
    {T α t r M : ℝ} {z y : Y} {f g : I → Field} {D : Set Y}

def Escapes (p : Ultrafilter ℕ) := ∃ d : ℕ → ℕ, Tendsto d p atTop

theorem escapes {φ : ℕ → ℝ} (h : Tendsto φ p (𝓝[>] 0)) : Escapes p :=
  ⟨_,tendsto_nat_floor_atTop.comp h.inv_tendsto_nhdsGT_zero⟩

theorem diagonal (h : Escapes p) {P : ℕ → ℕ → Prop} (u : ∀ m, ∀ᶠ i in p, P i m) :
    ∃ m : ℕ → ℕ, Tendsto m p atTop ∧ ∀ᶠ i in p, P i (m i) := by
  classical
  obtain ⟨b,w⟩ := h
  refine ⟨fun i => Nat.findGreatest (P i) (b i),tendsto_atTop.2 fun n => ?_,?_⟩
  · filter_upwards [w.eventually (eventually_ge_atTop n),u n] with i t v
    exact Nat.le_findGreatest t v
  filter_upwards [u 0] with i q
  exact Nat.findGreatest_spec (Nat.zero_le _) q

theorem lift {X : Type*} [Nonempty X] {S : ℕ → Set X} {F : ℕ → X → Field}
    (u : Escapes p)
    (a : ∀ x : ℕ → X, (∀ᶠ i in p, x i ∈ S i) → Controlled p T α (fun i => F i (x i)) z) :
    ∃ M > (0:ℝ), ∀ᶠ i in p, ∀ x ∈ S i,
      Bdd (cell T z M) (F i x) M ∧ Osc (cell T z M) (F i x) α M := by
  classical
  let L (n : ℕ) : ℝ := n+1
  have v : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun n => le_add_of_nonneg_right zero_le_one) ?_
    exact tendsto_natCast_atTop_atTop
  let B (i n : ℕ) (x : X) := Bdd (cell T z (L n)) (F i x) (L n) ∧
    Osc (cell T z (L n)) (F i x) α (L n)
  by_contra h
  have q (n : ℕ) : ∀ᶠ i in p, ∃ x ∈ S i, ¬B i n x := by
    have k : ¬∀ᶠ i in p, ∀ x ∈ S i, B i n x := fun d => h ⟨L n,by unfold L; positivity,d⟩
    simpa using Ultrafilter.eventually_not.mpr k
  obtain ⟨m,r,e⟩ := diagonal u (P:=fun i n => ∃ x ∈ S i, ¬B i n x) q
  have f (i) : ∃ x : X, (∃ x ∈ S i, ¬B i (m i) x) → x ∈ S i ∧ ¬B i (m i) x := by
    by_cases w : ∃ x ∈ S i, ¬B i (m i) x
    · exact ⟨_,fun _ => w.choose_spec⟩
    exact ⟨Classical.arbitrary _,fun t => (w t).elim⟩
  choose x k using f
  obtain ⟨D,d,M,_,j⟩ := a x (e.mono fun i b => (k i b).1)
  obtain ⟨i,g,h₁,b,c⟩ := (e.and (j.and (((v.comp r).eventually (small_cell d)).and
    ((v.comp r).eventually (eventually_ge_atTop M))))).exists
  exact (k i g).2 ⟨(h₁.1.restrict b).mono c,(h₁.2.restrict b).mono c⟩

end Ricci5.Averaging
