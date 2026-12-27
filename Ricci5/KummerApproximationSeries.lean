import Ricci5.KummerApproximationAlgebra
import Ricci5.KummerApproximationTests

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Absolute series of data admitting bounded approximation. For the
N-th smooth approximant sum the first N terms, each at stage N of its
own approximation. The physical weight gives a summable majorant
after evaluation against any fixed tangent vector. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric

variable {P : BackgroundScale} {ν α : ℝ}

theorem readForm_sum {ι : Type*} (s : Finset ι) (g : ι → Covector P) :
    readForm (∑ n ∈ s, g n) = ∑ n ∈ s, readForm (g n) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,read_zero]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,readForm_add,ih]

theorem sourceSize_sum (lo : 0 < ν) (ha : 0 < α) (hb : α < 1) {ι : Type*}
    (s : Finset ι) (g : ι → Covector P) :
    sourceSize P lo ha hb (read_smooth (∑ n ∈ s, g n)) ≤
      ∑ n ∈ s, sourceSize P lo ha hb (read_smooth (g n)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ((sourceSize_zero_iff lo ha hb _).mpr rfl).le
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (sourceSize_add lo ha hb _ _).trans (add_le_add le_rfl ih)

variable {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}

theorem BoundedApproximation.series {A : ℕ → ℝ} {f : ℕ → OneForm}
    (h : ∀ n, BoundedApproximation P lo ha hb (A n) (f n)) (s : Summable A) :
    ∃ v : OneForm, BoundedApproximation P lo ha hb (∑' n, A n) v ∧
      ∀ (y : Resolved) (w : SurfaceTangent y), HasSum (fun n => f n y w) (v y w) := by
  have pos (i : ℕ) : 0 ≤ A i := (h i).tests.1
  choose g b lim using h
  let G (n : ℕ) : Covector P := ∑ i ∈ Finset.range n, g i n
  have bound (n : ℕ) : sourceSize P lo ha hb (read_smooth (G n)) ≤ ∑' i, A i :=
    (sourceSize_sum lo ha hb (Finset.range n) (fun i => g i n)).trans
      ((Finset.sum_le_sum (fun i _ => b i n)).trans (s.sum_le_tsum _ (fun i _ => pos i)))
  have weight (n : ℕ) := ((sourceSize_tests lo ha hb (G n)).mp (bound n)).2.1
  obtain ⟨l,hl,v,le,hv,_⟩ := form_cluster weight
  have diag (y : Resolved) (w : SurfaceTangent y) :
      Tendsto (fun n => readForm (G n) y w) atTop (𝓝 (v y w)) ∧
      HasSum (fun i => f i y w) (v y w) := by
    let c := Real.sqrt ((fourth P.a y)^((-(ν+2))/2) * P.energy y w)
    have dom (i n : ℕ) : ‖readForm (g i n) y w‖ ≤ A i * c :=
      (weight_test_iff P (ν+2) _ (pos i)).mp
        (((sourceSize_tests lo ha hb _).mp (b i n)).2.1) y w
    have sm : Summable (fun i => f i y w) :=
      (s.mul_right c).of_norm_bounded (fun i =>
        le_of_tendsto (lim i y w).norm (Eventually.of_forall (dom i)))
    let t (n i : ℕ) := if i < n then readForm (g i n) y w else 0
    have dt (i : ℕ) : Tendsto (fun n => t n i) atTop (𝓝 (f i y w)) :=
      (lim i y w).congr' ((eventually_gt_atTop i).mono fun n hn => (ite_eq_left hn).symm)
    have bd (n i : ℕ) : ‖t n i‖ ≤ A i * c := by
      unfold t
      split
      · exact dom i n
      · rw [norm_zero]
        exact mul_nonneg (pos i) (Real.sqrt_nonneg _)
    have T := tendsto_tsum_of_dominated_convergence (f:=t)
      (s.mul_right c) dt (Eventually.of_forall bd)
    have cv : Tendsto (fun n => readForm (G n) y w) atTop (𝓝 (∑' i, f i y w)) := by
      apply T.congr
      intro n
      rw [tsum_eq_sum (s:=Finset.range n) (fun i hi => ite_eq_right (by simpa using hi))]
      unfold G
      rw [readForm_sum,Finset.sum_apply,sum_apply]
      exact Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi))
    have e := tendsto_nhds_unique (cv.mono_left le) (hv y w)
    exact ⟨e ▸ cv,e ▸ sm.hasSum⟩
  exact ⟨v,⟨G,bound,fun y w => (diag y w).1⟩,fun y w => (diag y w).2⟩

end Ricci5.Kummer.RealGeometry
