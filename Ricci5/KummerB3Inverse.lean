import Ricci5.KummerB3Matrix

/-! # Perturbed inverse minus reference inverse has the full perturbation weight -/
noncomputable section
open Set Real
namespace Ricci5.Kummer.Projection
variable {Ω : Type*}
open Matrix Entries
namespace MatBig
variable {I J K : Type*} [Fintype J]
  {z : Zone Ω} {w v : Ω → ℝ} {A B : Ω → Matrix I J ℝ} {C : Ω → Matrix J K ℝ}

omit [Fintype J] in
theorem mono (h : MatBig z w A) (hw : ∀ x, w x ≤ v x) : MatBig z v A :=
  fun i j => (h i j).mono hw

omit [Fintype J] in
theorem congr (h : MatBig z w A) (a : ∀ i, A i = B i) : MatBig z w B := funext a ▸ h

omit [Fintype J] in
theorem const (z : Zone Ω) (D : Matrix I J ℝ) : MatBig z 1 (fun _ => D) :=
  fun _ _ => Big.const z _

omit [Fintype J] in
theorem smul (h : MatBig z w A) (a : ℝ) : MatBig z w (fun x => a • A x) :=
  fun i j => (h i j).const_mul a

theorem left (h : MatBig z 1 A) (k : MatBig z w C) (hw : ∀ i, 0 ≤ w i) :
    MatBig z w (fun x => A x * C x) :=
  (h.mul k (fun _ => zero_le_one) hw).mono (by simp)

theorem right (h : MatBig z w A) (k : MatBig z 1 C) (hw : ∀ i, 0 ≤ w i) :
    MatBig z w (fun x => A x * C x) :=
  (h.mul k hw (fun _ => zero_le_one)).mono (by simp)

theorem unit_mul (h : MatBig z 1 A) (k : MatBig z 1 C) :
    MatBig z 1 (fun x => A x * C x) := h.left k (fun _ => zero_le_one)

variable [DecidableEq J] [Nonempty J]
  {g h b d : Ω → Matrix J J ℝ}

theorem perturbed {L : ℝ} (hl : 0 < L) (base : ∀ i, Size (b i) L)
    (small : ∀ i, Size (h i) (threshold J L))
    (inv : ∀ i, b i * g i = 1) (inv' : ∀ i, d i * (g i+h i) = 1)
    (hg : MatBig z 1 g) (hb : MatBig z 1 b) (hh : MatBig z w h)
    (hw : ∀ i, w i ≤ 1) :
    MatBig z 1 d ∧ MatBig z w (fun i => d i-b i) := by
  have aux (i) : Size (d i) (2*L) := by
    apply inverse_le hl (inv i) (inv' i) (base i)
    rw [add_sub_cancel_left]
    exact small i
  have main := (hg.add (hh.mono hw)).inverse inv' (by positivity) aux
  refine ⟨main,?_⟩
  have nn : ∀ i, 0 ≤ w i := (hh (Classical.arbitrary J) (Classical.arbitrary J)).weight
  apply ((((hb.left hh nn).right main nn).smul (-1))).congr
  intro i
  have e := difference (inv i) (inv' i)
  rw [add_sub_cancel_left] at e
  rw [neg_one_smul,← e,neg_sub]

end MatBig
end Ricci5.Kummer.Projection
