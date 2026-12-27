import Ricci5.KummerA5AllScales

/-! # Recovering the top time reading from the equation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

def fieldJet (u : ℕ → Fn) (f : Fn) (a : ℝ) : Jet
  | .v => u 0
  | .z => u 1
  | .zz => u 2
  | .t => f + a • u 2

def chain (U : Jet) : ℕ → Fn
  | 0 => U .v
  | 1 => U .z
  | _ => U .zz

structure Partial (D : Set Point) (V : ℕ → Fn) (α q r M : ℝ) : Prop where
  sup : ∀ j : ℕ, j ≤ 2 → Bdd D (V j) (M * r^(q-j))
  hess : Osc D (V 2) α (M * r^(q-2-α))
  tick : Tick D (V 1) α (M * r^(q-2-α))

variable {p : Params} {D : Set Point} {U : Jet} {V W : ℕ → Fn} {f g : Fn}
  {α q r M N : ℝ}

theorem Bdd.congr (e : Bdd D f M) (a : EqOn f g D) : Bdd D g M :=
  fun x h => by rw [←a h]; exact e x h
theorem Osc.congr (e : Osc D f α M) (a : EqOn f g D) : Osc D g α M := by
  intro u j y s h d b
  rw [←a j,←a s]; exact e j s d b
theorem Tick.congr (e : Tick D f α M) (a : EqOn f g D) : Tick D g α M := by
  intro u j y s h d b k
  rw [←a j,←a s]; exact e j s d b k

theorem Partial.add (a : Partial D V α q r M) (b : Partial D W α q r N) :
    Partial D (V+W) α q r (M+N) := by
  constructor
  · intro i d; rw [add_mul]; exact (a.sup i d).add (b.sup i d)
  · rw [add_mul]; exact a.hess.add b.hess
  · rw [add_mul]; exact a.tick.add b.tick

theorem Partial.congr (a : Partial D V α q r M) (b : ∀ j, j ≤ 2 → EqOn (V j) (W j) D) :
    Partial D W α q r M :=
  ⟨fun j h => (a.sup j h).congr (b j h),a.hess.congr (b 2 le_rfl),
    a.tick.congr (b 1 (by decide))⟩

theorem Partial.complete (a : Partial D (chain U) p.α q r M) (d : 0 < r) (m : 0 ≤ M)
    (b : Source D f p.α (q-2) r N) (n : 0 ≤ N) (e : EqOn (heat p U) f D) :
    Full D U p.α q r (M+(N+p.a*M)) := by
  have eq : EqOn (f + p.a • U .zz) (U .t) D := by
    intro x h
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,←e h,heat,sub_add_cancel]
  have t := a.sup 2 le_rfl
  rw [Nat.cast_ofNat] at t
  have v := p.speed
  have base := (b.sup.add (t.smul p.a)).congr eq
  have top := (b.osc.add (a.hess.smul p.a)).congr eq
  rw [abs_of_pos v,←mul_assoc,←add_mul] at base top
  have s (x : ℝ) : M * r^x ≤ (M+(N+p.a*M)) * r^x :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have u (x : ℝ) : (N+p.a*M) * r^x ≤ (M+(N+p.a*M)) * r^x :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left m) (by positivity)
  constructor
  · intro i
    cases i with
    | v => simpa [deg,chain] using (a.sup 0 (by decide)).mono (s _)
    | z => simpa [deg,chain] using (a.sup 1 (by decide)).mono (s _)
    | zz => exact t.mono (s _)
    | t => exact base.mono (u _)
  · exact a.hess.mono (s _)
  · exact top.mono (u _)
  · exact a.tick.mono (s _)

end Ricci5.Kummer.Terminal
