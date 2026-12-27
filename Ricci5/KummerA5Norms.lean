import Ricci5.KummerA5Boxes

/-! # Full parabolic Hölder readings in physical derivatives -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

inductive Slot where
  | v | z | zz | t
  deriving DecidableEq

instance : Fintype Slot := ⟨{.v,.z,.zz,.t},by intro i; cases i <;> simp⟩
open Slot
abbrev Jet := Slot → Fn

def deg : Slot → ℝ
  | .v => 0
  | .z => 1
  | _ => 2

def periodic (p : Params) (f : Fn) :=
  ∀ t ∈ p.I, Function.Periodic (fun x => f (t,x)) (2*Real.pi)
def evenOn (p : Params) (f : Fn) := ∀ u ∈ p.strip, f (flip u) = f u

/-- The time derivative on the bottom and top faces is one-sided. -/
structure Classical (p : Params) (U : Jet) : Prop where
  space : ∀ t ∈ p.I, ∀ x, HasDerivAt (fun y => U .v (t,y)) (U .z (t,x)) x
  second : ∀ t ∈ p.I, ∀ x, HasDerivAt (fun y => U .z (t,y)) (U .zz (t,x)) x
  time : ∀ x, ∀ t ∈ p.I, HasDerivWithinAt (fun s => U .v (s,x)) (U .t (t,x)) p.I t

def heat (p : Params) (U : Jet) : Fn := fun x => U .t x - p.a * U .zz x

def Bdd (D : Set Point) (f : Fn) (M : ℝ) := ∀ u ∈ D, |f u| ≤ M

def Osc (D : Set Point) (f : Fn) (α H : ℝ) :=
  ∀ ⦃u⦄, u ∈ D → ∀ ⦃y⦄, y ∈ D → ∀ ⦃h : ℝ⦄, 0 < h → distP u y ≤ h →
    |f y - f u| ≤ H * h^α

def Tick (D : Set Point) (f : Fn) (α H : ℝ) :=
  ∀ ⦃u⦄, u ∈ D → ∀ ⦃y⦄, y ∈ D → ∀ ⦃h : ℝ⦄, 0 < h → |y.1-u.1| ≤ h^2 → y.2 = u.2 →
    |f y - f u| ≤ H * h^(1+α)

/-- Scaled forcing norm at radius r, with weight q. -/
structure Source (D : Set Point) (f : Fn) (α q r M : ℝ) : Prop where
  sup : Bdd D f (M * r^q)
  osc : Osc D f α (M * r^(q-α))

/-- The readings of the full solution norm.  The last reading controls
the time increments of the first derivative at exponent (1+α)/2. -/
structure Full (D : Set Point) (U : Jet) (α q r M : ℝ) : Prop where
  sup : ∀ i, Bdd D (U i) (M * r^(q-deg i))
  hess : Osc D (U .zz) α (M * r^(q-2-α))
  rate : Osc D (U .t) α (M * r^(q-2-α))
  tick : Tick D (U .z) α (M * r^(q-2-α))

def LocalF (p : Params) (c : ℝ) (f : Fn) (q M : ℝ) :=
  ∀ ⦃u⦄, Centre p c u → Source (window p c u) f p.α q (p.ρ c u) M
def LocalU (p : Params) (c : ℝ) (U : Jet) (q M : ℝ) :=
  ∀ ⦃u⦄, Centre p c u → Full (window p c u) U p.α q (p.ρ c u) M

def GlobalF (p : Params) (f : Fn) (M : ℝ) := Source p.strip f p.α 0 1 M
def GlobalU (p : Params) (U : Jet) (M : ℝ) := Full p.strip U p.α 0 1 M

variable {p : Params} {D D' : Set Point} {f g : Fn} {U V : Jet} {α q r M N : ℝ}

theorem GlobalF.sup (a : GlobalF p f M) : Bdd p.strip f M := by
  simpa using Source.sup a
theorem GlobalF.osc (a : GlobalF p f M) : Osc p.strip f p.α M := by
  simpa using Source.osc a
theorem GlobalU.sup (a : GlobalU p U M) (i) : Bdd p.strip (U i) M := by
  simpa using Full.sup a i
theorem GlobalU.hess (a : GlobalU p U M) : Osc p.strip (U .zz) p.α M := by
  simpa using Full.hess a
theorem GlobalU.rate (a : GlobalU p U M) : Osc p.strip (U .t) p.α M := by
  simpa using Full.rate a
theorem GlobalU.tick (a : GlobalU p U M) : Tick p.strip (U .z) p.α M := by
  simpa using Full.tick a

theorem Osc.near (a : Osc D f α M) (t : AxisHeat.Fraction α) (m : 0 ≤ M)
    {u y : Point} (x : u ∈ D) (b : y ∈ D) {h : ℝ} (j : 0 < h) (e : Close u y h) :
    |f y-f u| ≤ 2*M*h^α := by
  apply (a x b (mul_pos (by norm_num : (0:ℝ) < 2) j) e.dist).trans
  rw [Real.mul_rpow (by norm_num) j.le,←mul_assoc,mul_comm M]
  have g := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) t.lt.le
  rw [Real.rpow_one] at g; gcongr

theorem Bdd.restrict (a : Bdd D f M) (b : D' ⊆ D) : Bdd D' f M := fun _ x => a _ (b x)
theorem Osc.restrict (a : Osc D f α M) (b : D' ⊆ D) : Osc D' f α M :=
  fun _ x _ y => a (b x) (b y)
theorem Tick.restrict (a : Tick D f α M) (b : D' ⊆ D) : Tick D' f α M :=
  fun _ x _ y => a (b x) (b y)
theorem Source.restrict (a : Source D f α q r M) (b : D' ⊆ D) : Source D' f α q r M :=
  ⟨a.sup.restrict b,a.osc.restrict b⟩
theorem Full.restrict (a : Full D U α q r M) (b : D' ⊆ D) : Full D' U α q r M :=
  ⟨fun i => (a.sup i).restrict b,a.hess.restrict b,a.rate.restrict b,a.tick.restrict b⟩

theorem Bdd.mono (a : Bdd D f M) (e : M ≤ N) : Bdd D f N := fun _ u => (a _ u).trans e
theorem Osc.mono (a : Osc D f α M) (e : M ≤ N) : Osc D f α N :=
  fun _ u _ y _ d g => (a u y d g).trans (mul_le_mul_of_nonneg_right e (by positivity))
theorem Tick.mono (a : Tick D f α M) (e : M ≤ N) : Tick D f α N :=
  fun _ u _ y _ d g k => (a u y d g k).trans (mul_le_mul_of_nonneg_right e (by positivity))
theorem Source.mono (a : Source D f α q r M) (d : 0 < r) (e : M ≤ N) : Source D f α q r N :=
  ⟨a.sup.mono (by gcongr),a.osc.mono (by gcongr)⟩
theorem Full.mono (a : Full D U α q r M) (d : 0 < r) (e : M ≤ N) : Full D U α q r N :=
  ⟨fun i => (a.sup i).mono (by gcongr),a.hess.mono (by gcongr),
    a.rate.mono (by gcongr),a.tick.mono (by gcongr)⟩

end Ricci5.Kummer.Terminal
