import Ricci5.KummerFlatSchauder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Change of length scale in an actual Euclidean coordinate cube. The
estimate explicitly displays both powers of the physical radius. -/
noncomputable section
open Set Metric
namespace Ricci5.Kummer.Schauder

def zoomPoint (o : E) (r : ℝ) (y : E) := o+r • y

def Field.zoom (f : Field) (o : E) (r : ℝ) : Field :=
  ⟨fun y => f (zoomPoint o r y),by
    have dz : ContDiff ℝ (⊤ : ℕ∞) (zoomPoint o r) := by unfold zoomPoint; fun_prop
    exact f.smooth.comp dz⟩

theorem zoom_derivative (f : Field) (o : E) (r : ℝ) (i : I) (y : E) :
    ((f.zoom o r).d i) y=r*f.d i (zoomPoint o r y) := by exact (scaled_derivative f o r i y)

theorem zoom_distance (o : E) {r : ℝ} (hr : 0≤r) (y z : E) :
    ‖zoomPoint o r y-zoomPoint o r z‖=r*‖y-z‖ := by
  simp only [zoomPoint,add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]

theorem zoom_mem (o : E) {r : ℝ} (hr : 0≤r) {s : ℝ} {y : E} (hy : y∈closedBall (0:E) s) :
    zoomPoint o r y∈closedBall o (r*s) := by
  rw [mem_closedBall,dist_eq_norm,zoomPoint,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hr

theorem zoom_rows (u : I → Field) (o : E) (r : ℝ) (k : I) (x : E) :
    hodgeRow (fun j => (u j).zoom o r) k x=r*hodgeRow u k (zoomPoint o r x) := by
  rw [hodgeRow_eq,hodgeRow_eq]
  simp only [zoom_derivative]
  fin_cases k <;> simp [FlatCone.rows] <;> ring

theorem zoom_holder {u : I → Field} {o : E} {r s α J : ℝ} (hr : 0<r)
    (h : ∀ k, HolderOn (hodgeRow u k) (closedBall o (r*s)) α J) (k : I) :
    HolderOn (hodgeRow (fun j => (u j).zoom o r) k) (closedBall 0 s) α (r^(1+α)*J) := by
  intro x hx y hy
  have hb := h k _ (zoom_mem o hr.le hx) _ (zoom_mem o hr.le hy)
  rw [zoom_distance o hr.le,Real.mul_rpow hr.le (norm_nonneg _)] at hb
  rw [zoom_rows,zoom_rows,←mul_sub,abs_mul,abs_of_pos hr,Real.rpow_add hr,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hb hr.le).trans_eq (by ring)

/-- A single C(α) for every r>0. The inner coordinates x,y have size at
most 1/2 and their physical separation is r‖x−y‖. -/
theorem scaled_hodge {α : ℝ} (ha : 0<α) (ha' : α<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : I → Field) (o : E) {r U J : ℝ}, 0<r → 0≤U → 0≤J →
      (∀ j x, x∈closedBall o (r*3) → |u j x|≤U) →
      (∀ k, HolderOn (hodgeRow u k) (closedBall o (r*3)) α J) →
      ∀ j i, (∀ x∈closedBall (0:E) (1/2), r*|(u j).d i (zoomPoint o r x)|≤C*(U+r^(1+α)*J)) ∧
        (∀ x∈closedBall (0:E) (1/2), ∀ y∈closedBall (0:E) (1/2),
          r*|(u j).d i (zoomPoint o r x)-(u j).d i (zoomPoint o r y)|≤
            C*(U+r^(1+α)*J)*‖x-y‖^α) := by
  obtain ⟨C,hC,h⟩ := interior_hodge ha ha'
  refine ⟨C,hC,?_⟩
  intro u o r U J hr hU hJ hu hj j i
  obtain ⟨hs,hh⟩ := h (fun k => (u k).zoom o r) 0 hU
    (mul_nonneg (Real.rpow_nonneg hr.le _) hJ)
    (fun k x hx => by change |(u k) (zoomPoint o r x)|≤U; exact hu k _ (zoom_mem o hr.le hx)) (zoom_holder hr hj) j i
  constructor
  · intro x hx
    simpa only [zoom_derivative,abs_mul,abs_of_pos hr] using hs x hx
  · intro x hx y hy
    simpa only [zoom_derivative,←mul_sub,abs_mul,abs_of_pos hr] using hh x hx y hy

end Ricci5.Kummer.Schauder
