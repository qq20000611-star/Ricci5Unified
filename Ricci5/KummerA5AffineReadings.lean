import Ricci5.KummerA5AffineNorm

/-! # The physical weighted readings are exactly the unit-box readings -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {u : Point} {r q α M c : ℝ} {U : Jet} {f : Fn} {E : Set Point} {p : Params}

theorem source_coordinates (a : 0 < r) :
    Source (boxMap u r '' E) f α q r M ↔
      Source E (scaled u r f) α 0 1 (M*r^q) := by
  have k : Coordinates.unitField u r 0 f = scaled u r f := by ext; simp [Coordinates.unitField]
  have s := Coordinates.bdd (M:=M) (q:=q) (d:=0) (u:=u) (f:=f) (E:=E) a
  have w := Coordinates.osc (M:=M) (q:=q) (α:=α) (d:=0) (u:=u) (f:=f) (E:=E) a
  simp only [k,sub_zero] at s w
  constructor
  · intro v
    exact ⟨by simpa using s.mp v.sup,by simpa using w.mp v.osc⟩
  intro v
  exact ⟨s.mpr (by simpa using v.sup),w.mpr (by simpa using v.osc)⟩

theorem full_coordinates (a : 0 < r) :
    Full (boxMap u r '' E) U α q r M ↔
      Full E (rescaled u r U) α 0 1 (M*r^q) := by
  have s (j) := Coordinates.bdd (M:=M) (q:=q) (d:=deg j) (u:=u) (f:=U j) (E:=E) a
  have w (j) := Coordinates.osc (M:=M) (q:=q) (α:=α) (d:=2) (u:=u) (f:=U j) (E:=E) a
  have t := Coordinates.time (M:=M) (q:=q) (α:=α) (d:=1) (u:=u) (f:=U .z) (E:=E) a
  rw [show q-1-(1+α) = q-2-α by ring] at t
  constructor
  · intro v
    constructor
    · intro j; simp only [Real.one_rpow,mul_one]; exact (s j).mp (v.sup j)
    · simp only [Real.one_rpow,mul_one]; exact (w .zz).mp v.hess
    · simp only [Real.one_rpow,mul_one]; exact (w .t).mp v.rate
    simp only [Real.one_rpow,mul_one]; exact t.mp v.tick
  intro v
  constructor
  · intro j; apply (s j).mpr
    simpa only [Real.one_rpow,mul_one] using! v.sup j
  · apply (w .zz).mpr; simpa only [Real.one_rpow,mul_one] using! v.hess
  · apply (w .t).mpr; simpa only [Real.one_rpow,mul_one] using! v.rate
  apply t.mpr; simpa only [Real.one_rpow,mul_one] using! v.tick

theorem localF_coordinates (k : Fits p) :
    LocalF p c f q M ↔ ∀ ⦃u⦄, Centre p c u →
      Source (Qbox p.κ) (scaled u (p.ρ c u) f) p.α 0 1 (M*p.ρ c u^q) :=
  ⟨fun h _ v => (source_coordinates v.pos).mp (by rw [window_image v k]; exact h v),
    fun h _ v => by rw [←window_image v k]; exact (source_coordinates v.pos).mpr (h v)⟩

theorem localU_coordinates (k : Fits p) :
    LocalU p c U q M ↔ ∀ ⦃u⦄, Centre p c u →
      Full (Qbox p.κ) (rescaled u (p.ρ c u) U) p.α 0 1 (M*p.ρ c u^q) :=
  ⟨fun h _ v => (full_coordinates v.pos).mp (by rw [window_image v k]; exact h v),
    fun h _ v => by rw [←window_image v k]; exact (full_coordinates v.pos).mpr (h v)⟩

end Ricci5.Kummer.Terminal
