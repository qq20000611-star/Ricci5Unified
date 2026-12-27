import Ricci5.KummerA5Pattern

/-! # Exact support of polynomial and sine-polynomial terminal data -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

theorem travel {E : Submodule ℝ (ℝ → ℝ)} {v : ℝ → ℝ}
    (prod : ∀ u x, v (u+x) + v (u-x) = 2*Real.cos x*v u)
    (c : ℝ) (n : ℕ) (k : ℤ)
    (band : ∀ i : ℤ, k-n ≤ i → i ≤ k+n → (fun x => v (i*x)) ∈ E) :
    (fun x => (Real.cos x-c)^n * v (k*x)) ∈ E := by
  induction n generalizing k with
  | zero => simpa using! band k (by simp) (by simp)
  | succ n ih =>
    have u := ih (k+1) (fun i l r => band i (by omega) (by omega))
    have d := ih (k-1) (fun i l r => band i (by omega) (by omega))
    have a := ih k (fun i l r => band i (by omega) (by omega))
    convert! E.sub_mem (E.smul_mem (1/2:ℝ) (E.add_mem u d)) (E.smul_mem c a) using 1
    funext x
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_one,
      Int.cast_sub,add_mul,sub_mul,one_mul,←mul_add,prod,pow_succ]
    ring

theorem cosine_product (u x : ℝ) :
    Real.cos (u+x) + Real.cos (u-x) = 2*Real.cos x*Real.cos u := by
  rw [Real.cos_add,Real.cos_sub]; ring

theorem sine_product (u x : ℝ) :
    Real.sin (u+x) + Real.sin (u-x) = 2*Real.cos x*Real.sin u := by
  rw [Real.sin_add,Real.sin_sub]; ring

theorem cos_band {E : Submodule ℝ (ℝ → ℝ)} {d : ℕ}
    (q : ∀ l : ℕ, l ≤ d → (fun x => Real.cos (l*x)) ∈ E) (c : ℝ) :
    (fun x => (Real.cos x-c)^d) ∈ E := by
  have b (i : ℤ) (l : 0-d ≤ i) (r : i ≤ 0+d) : (fun x => Real.cos (i*x)) ∈ E := by
    have h := q i.natAbs (by omega)
    rcases le_total 0 i with u|u
    · simpa [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (show (0:ℝ) ≤ i by exact_mod_cast u)] using! h
    simpa [Nat.cast_natAbs,Int.cast_abs,abs_of_nonpos (show (i:ℝ) ≤ 0 by exact_mod_cast u),neg_mul] using! h
  simpa using! travel cosine_product c d 0 b

theorem sin_band {E : Submodule ℝ (ℝ → ℝ)} {d : ℕ}
    (q : ∀ l : ℕ, l ≤ d → (fun x => Real.sin ((l+1:ℝ)*x)) ∈ E) (c : ℝ) :
    (fun x => (Real.cos x-c)^d * Real.sin x) ∈ E := by
  have b (i : ℤ) (l : 1-d ≤ i) (r : i ≤ 1+d) : (fun x => Real.sin (i*x)) ∈ E := by
    by_cases s : i = 0
    · subst i; simp only [Int.cast_zero,zero_mul,Real.sin_zero]; exact E.zero_mem
    have h := q (i.natAbs-1) (by omega)
    rw [←Nat.cast_succ, show (i.natAbs-1).succ = i.natAbs by omega,Nat.cast_natAbs,Int.cast_abs] at h
    rcases le_total 0 i with u|u
    · rwa [abs_of_nonneg (show (0:ℝ) ≤ i by exact_mod_cast u)] at h
    rw [abs_of_nonpos (show (i:ℝ) ≤ 0 by exact_mod_cast u)] at h
    have e : (fun x => Real.sin (-(i:ℝ)*x)) = -(fun x => Real.sin ((i:ℝ)*x)) := by
      ext; simp [neg_mul]
    rw [e] at h; exact (E.neg_mem_iff).mp h
  simpa using! travel sine_product c d 1 b

theorem terminal_mem {p : Params} (b : Pattern) {i : ℕ} (l : i ≤ p.k) :
    b.terminal i ∈ modes p b := by
  cases b with
  | pair z hz =>
    apply cos_band (d:=i) (c:=Real.cos z)
    intro j h; rw [←Pattern.mode_pair z hz]; exact mode_mem _ (h.trans l)
  | one =>
    let d := i/2
    rcases show i = 2*d ∨ i = 2*d+1 by unfold d; omega with e|e
    · have x := cos_band (E:=modes p .one) (d:=d)
        (fun j h => by rw [←Pattern.mode_even]; apply mode_mem; omega) 1
      rw [e,Pattern.terminal_even]
      convert! (modes p .one).smul_mem ((-1:ℝ)^d) x using 1
      ext; simp [←mul_pow]
    have x := sin_band (E:=modes p .one) (d:=d)
      (fun j h => by rw [←Pattern.mode_odd]; apply mode_mem; omega) 1
    rw [e,Pattern.terminal_odd]
    convert! (modes p .one).smul_mem ((-1:ℝ)^d) x using 1
    ext; simp [←mul_assoc,←mul_pow]

end Ricci5.Kummer.Terminal
