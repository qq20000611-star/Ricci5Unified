import Ricci5.KummerB3Rescaling

/-! # Global parabolic Hölder control on a lifted circle strip -/
noncomputable section
open Set Real
namespace Ricci5.Kummer.Projection
variable {f : Axial → ℝ} {c K T α R B : ℝ} {S : Set Axial}

theorem ParBound.uniform (hc : 0 < c) (hK : 0 ≤ K) (hα : 0 < α)
    (h : ∀ x ∈ S, ParBound (back x c) c α f K) :
    ParBound S 1 α f (K + 2*K/c^α) := by
  have val (x) (hx : x ∈ S) := (h x hx).value _ (mem_back x hc.le)
  constructor
  · exact fun x hx => (val x hx).trans (le_add_of_nonneg_right (by positivity))
  · intro x hx y hy
    have hd := pd_nn x y
    rw [div_one]
    suffices |f x - f y| ≤ 2*K*(pd x y/c)^α by
      rw [div_rpow hd hc.le, ← mul_div_assoc, mul_div_right_comm] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) (by positivity))
    by_cases H : pd x y ≤ c
    · apply le_trans _ (mul_le_mul_of_nonneg_right (show K ≤ 2*K by linarith)
        (by positivity : 0 ≤ (pd x y/c)^α))
      rcases le_total y.2 x.2 with ht | ht
      · exact (h x hx).osc _ (mem_back x hc.le) _ ⟨ht,H⟩
      · exact (h y hy).osc _ ⟨ht,by rwa [pd_symm]⟩ _ (mem_back y hc.le)
    exact (abs_sub _ _).trans <| le_trans (by linarith [val x hx,val y hy] :
      |f x|+|f y| ≤ 2*K) (le_mul_of_one_le_right (by positivity)
        (one_le_rpow ((one_le_div hc).mpr (not_le.mp H).le) hα.le))

theorem ParBound.glue (hα : 0 < α) (hR : 0 < R) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (ht : ∀ x ∈ S, x.2 ≤ T)
    (h : ParBound {x ∈ S | radius T x ≤ 2*R} 1 α f K)
    (k : ParBound {x ∈ S | R ≤ radius T x} 1 α f B) :
    ParBound S 1 α f (K+B+2*(K+B)/R^α) := by
  have val (x) (hx : x ∈ S) : |f x| ≤ K+B := by
    rcases le_or_gt (radius T x) (2*R) with p|p
    · exact (h.value _ ⟨hx,p⟩).trans (le_add_of_nonneg_right hB)
    · exact (k.value _ ⟨hx,by linarith⟩).trans (le_add_of_nonneg_left hK)
  have m : K+B ≤ K+B+2*(K+B)/R^α := le_add_of_nonneg_right (by positivity)
  refine ⟨fun x hx => (val x hx).trans m,?_⟩
  intro x hx y hy
  have hd := pd_nn x y
  by_cases H : R ≤ pd x y
  · rw [div_one]
    have h1 : R^α ≤ (pd x y)^α := rpow_le_rpow hR.le H hα.le
    have h2 : |f x-f y| ≤ 2*(K+B) := (abs_sub _ _).trans (by linarith [val x hx,val y hy])
    apply h2.trans
    calc
      _ = 2*(K+B)/R^α * R^α := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
  have hxy := radius_lipschitz (ht x hx) (ht y hy)
  have hyx := radius_lipschitz (ht y hy) (ht x hx)
  rw [pd_symm] at hyx
  by_cases q : radius T x ≤ 2*R ∧ radius T y ≤ 2*R
  · exact (h.osc x ⟨hx,q.1⟩ y ⟨hy,q.2⟩).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right hB).trans m) (by positivity))
  push Not at q
  have u : R ≤ radius T x := by by_contra! p; linarith [q (by linarith)]
  have v : R ≤ radius T y := by by_contra! p; linarith [q (by linarith)]
  exact (k.osc x ⟨hx,u⟩ y ⟨hy,v⟩).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left hK).trans m) (by positivity))

/-- The regular complement needs only one uniform radius and norm, no overlap count. -/
theorem Terminal.global (t : Terminal) {w : Axial → Scales} {r : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hr : 0 < r) (hB : 0 ≤ B) (hR : 0 < R)
    (ht : ∀ x ∈ S, x.2 < T)
    (h : ∀ x ∈ S, radius T x ≤ 2*R → t.Local T c K w f x)
    (he : ∀ x ∈ S, R ≤ radius T x → ParBound (back x r) r t.α f B) :
    ∃ D ≥ 0, ParBound (insert (0,T) S) 1 t.α (extend T f) D := by
  have left := t.boundary hc hK {x ∈ S | radius T x ≤ 2*R} (fun x hx => h x hx.1 hx.2)
  have eq : insert (0,T) {x ∈ S | radius T x ≤ 2*R} =
      {x ∈ insert (0,T) S | radius T x ≤ 2*R} := by
    ext x
    simp only [mem_insert_iff, mem_ofPred_eq]
    by_cases hx : x = (0,T)
    · subst x; simp [radius,hR.le]
    · simp [hx]
  rw [eq] at left
  have right := ParBound.uniform (S := {x ∈ S | R ≤ radius T x}) hr hB t.holder
    (fun x hx => he x hx.1 hx.2)
  have ext (x) (hx : x ∈ {x ∈ insert (0,T) S | R ≤ radius T x}) :
      x ∈ {x ∈ S | R ≤ radius T x} ∧ extend T f x = f x := by
    obtain ⟨h1|h1,h2⟩ := hx
    · subst x
      simp [radius,not_le.mpr hR] at h2
    · exact ⟨⟨h1,h2⟩,extend_before (ht x h1)⟩
  have k : ParBound {x ∈ insert (0,T) S | R ≤ radius T x} 1 t.α
      (extend T f) (B+2*B/r^t.α) := by
    constructor
    · intro x hx
      rw [(ext x hx).2]; exact right.value _ (ext x hx).1
    · intro x hx y hy
      rw [(ext x hx).2,(ext y hy).2]; exact right.osc _ (ext x hx).1 _ (ext y hy).1
  have hp := t.size_nn hK
  have hq := t.zoomConst_nn hc hK
  refine ⟨_,?_,ParBound.glue t.holder hR (by positivity) (by positivity) ?_ left k⟩
  · positivity
  · rintro x (rfl|hx)
    · exact le_rfl
    · exact (ht x hx).le

end Ricci5.Kummer.Projection
