import Ricci5.KummerB3Principal

/-! # Uniform estimates for the connection, its trace and the quadratic terms -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor

variable {Ω : Type*} {p : ScaleDomain Ω} {n m : ℕ} {a b c : Ω → ℝ}
  {d : Ω → Five} {A : Ω → First D} {B : Ω → Second D}

def Size₂ (p : ScaleDomain Ω) (n : ℕ) (a : Ω → ℝ) (d : Ω → Five) :=
  ∀ i j, Est p n a (fun x => d x i j)
def Size₃ (p : ScaleDomain Ω) (n : ℕ) (a : Ω → ℝ) (A : Ω → First D) :=
  ∀ k, Size₂ p n a (fun x => A x k)
def Size₄ (p : ScaleDomain Ω) (n : ℕ) (a : Ω → ℝ) (B : Ω → Second D) :=
  ∀ k, Size₃ p n a (fun x => B x k)

theorem koszul_est (h : Size₃ p n a A) (i j k) :
    Est p n a (fun x => koszul (A x) i j k) :=
  ((h i j k).add (h j i k)).sub (h k i j)

theorem gamma_est (hd : Size₂ p n a d) (h : Size₃ p m b A)
    (k : ∀ x, a x*b x ≤ c x) (i j l) :
    Est p (n+m) c (fun x => gamma (d x) (A x) i j l) := by
  unfold gamma
  apply Est.div_const
  apply Est.finite
  exact fun q => (hd l q).mul_le (koszul_est h i j q) k

theorem deturck_est (hd : Size₂ p n a d) (h : Size₃ p m b A)
    (k : ∀ x, a x*b x ≤ c x) (i) :
    Est p (n+m) c (fun x => deturck (d x) (A x) i) := by
  unfold deturck
  apply Est.div_const
  apply Est.finite
  intro l
  apply Est.finite
  exact fun q => (hd l q).mul_le (koszul_est h l q i) k

theorem principal_est (hd : Size₂ p 0 a d) (h : Size₄ p 2 b B)
    (k : ∀ x, a x*b x ≤ c x) (i j) :
    Est p 2 c (fun x => principal (d x) (B x) i j) := by
  apply Est.sub _ ((deturck_est hd (h i) k j).add (deturck_est hd (h j) k i))
  unfold twiceLinear
  apply Est.const_mul
  apply Est.finite
  exact fun l => (gamma_est hd (h l) k i j l).sub (gamma_est hd (h j) k i l l)

theorem inverseD_est (hd : Size₂ p 0 1 d) (h : Size₃ p 1 p.H A) (i : D) :
    Size₂ p 1 p.H (fun x => inverseD (d x) (A x) i) := by
  intro k l
  simp only [inverseD,Matrix.neg_apply,Matrix.mul_apply]
  apply Est.neg
  apply Est.finite
  intro t
  apply Est.right _ (hd t l)
  apply Est.finite
  exact fun u => (hd k u).left (h i u t)

theorem quadratic_est (hd : Size₂ p 0 1 d) (h : Size₃ p 1 p.H A) (i j) :
    Est p 2 p.rem (fun x => quadraticRicci (d x) (A x) i j) := by
  have k (x) : (1 : Ω → ℝ) x * p.H x ≤ p.H x := by simp
  have C := gamma_est hd h k
  have V := deturck_est hd h k
  have G (a) := gamma_est (inverseD_est hd h a) h p.HH
  have W (a) := deturck_est (inverseD_est hd h a) h p.HH
  unfold quadraticRicci
  apply Est.add
  · apply Est.sub _ ((W i j).add (W j i))
    apply Est.const_mul
    apply Est.finite
    intro l
    apply Est.add ((G l i j l).sub (G j i l l))
    apply Est.finite
    exact fun r => ((C l r l).mul_le (C i j r) p.HH).sub ((C j r l).mul_le (C i l r) p.HH)
  · apply Est.const_mul
    apply Est.finite
    exact fun l => (C i j l).mul_le (V l) p.HH

variable {m₀ : Ω → Slice} {v : Ω → Field}

/-- Quantifying "sufficiently small" in the statement. The last condition
follows from the zeroth order component bound by making sup H small. -/
def Small (m₀ : Ω → Slice) (v : Ω → Field) :=
  ∃ K > 0, (∀ x, Entries.Size (m₀ x).dual K) ∧
    ∀ x, Entries.Size (v x).h (Entries.threshold D K)

theorem small_of_H (hg : Background p m₀) (h : FieldBound p p.H v) :
    ∃ ε > 0, (∀ x, p.H x ≤ ε) → Small m₀ v := by
  obtain ⟨K,k,base⟩ := hg.dual.uniform
  have size : MatBig p.z p.H (fun x => (v x).h) := fun i j => (h.value i j).big
  obtain ⟨L,l,h'⟩ := size.uniform
  have hk := zero_lt_one.trans_le k
  have hl := zero_lt_one.trans_le l
  refine ⟨Entries.threshold D K/L,div_pos (Entries.threshold_pos hk) hl,fun low =>
    ⟨K,hk,fun x i j => ?_,fun x i j => ?_⟩⟩
  · simpa using (base i j).value x
  · exact ((h' i j).value x).trans ((le_div_iff₀' hl).mp (low x))

theorem nonlinear_est (hg : Background p m₀) (h : FieldBound p p.H v)
    (small : Small m₀ v) (un : ∀ x, p.H x ≤ 1)
    (inv : ∀ x, d x * ((m₀ x).base+(v x).h) = 1) (i j : I) :
    Est p 2 p.rem (fun x => nonlinear (v x) (m₀ x) (d x) i j) := by
  obtain ⟨K,hk,base,low⟩ := small
  obtain ⟨hd,hb⟩ := MatBig.perturbed hk base low (fun x => (m₀ x).dual_mul) inv hg.base hg.dual
    (w := p.H) (fun i j => (h.value i j).big) un
  have d0 : Size₂ p 0 1 d := fun r s => Est.of_big p (hd r s)
  have db : Size₂ p 0 p.H (fun x => d x-(m₀ x).dual) := fun r s => Est.of_big p (hb r s)
  have A0 : Size₃ p 1 p.H (fun x => (v x).first (m₀ x)) := h.covariant_one hg
  have U0 : Size₄ p 2 p.H (fun x => (v x).ordered) := h.ordered
  have E0 : Size₄ p 2 p.rem (fun x => (v x).adjustment (m₀ x)) := h.adjustment hg
  exact ((quadratic_est d0 A0 _ _).add (principal_est db U0 p.HH _ _)).add
    (principal_est d0 E0 (fun x => by simp : ∀ x, (1:Ω → ℝ) x*p.rem x ≤ p.rem x) _ _)

end Ricci5.Kummer.Projection.Tensor
