import Ricci5.KummerA5Diagonal

/-! # Linear combinations, spatial iterates and mixed heat jets -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

structure SmoothHeat (p : Params) (V : Chain) : Prop extends Caloric p V where
  continuous : ∀ j, Continuous (V j)

variable {p : Params} {V W : Chain} {ι : Type} [Fintype ι] {H : ι → Chain}

def combine (H : ι → Chain) : (ι → ℝ) →ₗ[ℝ] Chain where
  toFun y j u := ∑ i, y i * H i j u
  map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [Finset.mul_sum,mul_assoc]

theorem combine_apply (H : ι → Chain) (y : ι → ℝ) (j : ℕ) (u : Point) :
    combine H y j u = ∑ i, y i * H i j u := rfl

theorem SmoothHeat.sum (a : ∀ i, SmoothHeat p (H i)) (y : ι → ℝ) :
    SmoothHeat p (combine H y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j t x
    exact HasDerivAt.fun_sum (A:=fun i z => y i * H i j (t,z))
      (fun i _ => ((a i).space j t x).const_mul _)
  · intro j t x
    refine (HasDerivAt.fun_sum (u:=Finset.univ) (A:=fun i s => y i * H i j (s,x))
      (fun i _ => ((a i).time j t x).const_mul _)).congr_deriv ?_
    rw [combine_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  exact fun j => continuous_finsetSum _ fun i _ => continuous_const.mul ((a i).continuous j)

theorem SmoothHeat.sub (a : SmoothHeat p V) (b : SmoothHeat p W) :
    SmoothHeat p (V-W) := by
  refine ⟨⟨fun j t x => (a.space j t x).sub (b.space j t x),?_⟩,
    fun j => (a.continuous j).sub (b.continuous j)⟩
  intro j t x
  simpa only [Pi.sub_apply,mul_sub] using! (a.time j t x).sub (b.time j t x)

theorem SmoothHeat.smul (a : SmoothHeat p V) (y : ℝ) : SmoothHeat p (y • V) := by
  refine ⟨⟨fun j t x => (a.space j t x).const_mul _,?_⟩,
    fun j => (a.continuous j).const_smul y⟩
  intro j t x
  simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm y p.a] using! (a.time j t x).const_mul y

theorem Caloric.iter (a : Caloric p V) (j n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun x => V j (t,x)) = fun x => V (j+n) (t,x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun x => (a.space (j+n) t x).deriv

theorem Caloric.trace (a : Caloric p V) (j : ℕ) (t c : ℝ) :
    V j (t,c) = iteratedDeriv j (fun x => V 0 (t,x)) c := by
  rw [a.iter,zero_add]

theorem Caloric.mixed (a : Caloric p V) (j n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t => iteratedDeriv j (fun z => V 0 (t,z)) x) =
      fun t => p.a^n * V (j+2*n) (t,x) := by
  induction n with
  | zero => simp [a.iter]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    rw [((a.time (j+2*n) t x).const_mul (p.a^n)).deriv,pow_succ,mul_assoc,
      show j+2*(n+1)=j+2*n+2 by omega]

end Ricci5.Kummer.Terminal
