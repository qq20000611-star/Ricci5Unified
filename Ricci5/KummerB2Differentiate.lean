import Ricci5.KummerB2Symbol

/-! # Commuting a spatial derivative through the covector equation -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω Λ : Type*} {R r α : ℝ} {f g : Ω → X → ℝ} {n m : ℕ}

variable {G : Ω → X → Mx} {A : Ω → X → Coeff} {u v F : Ω → X → X}

def Regular (R : ℝ) (u : Ω → X → X) := ∀ j, Smooth R (fun w x => u w x j)
def Degree (R : ℝ) (n : ℕ) (u : Ω → X → X) :=
  ∀ j, Order R n (fun w x => u w x j)
def Controlled (R : ℝ) (u : Ω → X → X) := ∀ j, Uniform R (fun w x => u w x j)

def derivX (u : X → X) (i : IX) (x : X) : X := fun j => D (fun y => u y j) i x
def derivA (A : X → Coeff) (i : IX) (x : X) : Coeff := fun j s => D (fun y => A y j s) i x

def Satisfies (R : ℝ) (G : Ω → X → Mx) (u F : Ω → X → X) :=
  ∀ w x, x ∈ ball (0:X) R → roughOne (G w) (u w) x = F w x

theorem Degree.regular (h : Degree R n u) : Regular R u := fun j => (h j).smooth

theorem Degree.pick (h : Degree R (n+2) u) (j) (s : Slot) :
    Order R n (fun w => AxialGauge.pick (u w) j s) :=
  (h _).jets _ (Slot.size s)

theorem Degree.row (h : Degree R (n+2) u)
    (c : ∀ j s, Order R n (fun w x => A w x j s)) :
    Degree R n (fun w => AxialGauge.row (A w) (u w)) :=
  fun j => Order.sum fun s => (c j s).mul (h.pick j s)

theorem Regular.derivative (h : Regular R u) (i : IX) :
    Regular R (fun w => derivX (u w) i) := fun j => (h j).part i

theorem Regular.c2 (h : Regular R u) (w) {x} (hx : x ∈ ball (0:X) R) (j) :
    ContDiffAt ℝ 2 (fun y => u w y j) x := (h j w x hx).of_le (by simp)

theorem Regular.pick (h : Regular R u) (j) (s : Slot) :
    Smooth R (fun w => AxialGauge.pick (u w) j s) :=
  (h _).jet _

theorem pick_deriv (h : Regular R u) (w) {x} (hx : x ∈ ball (0:X) R) (i j) (s : Slot) :
    pick (derivX (u w) i) j s x = D (pick (u w) j s) i x :=
  diff_commute isOpen_ball (h (Slot.entry j s) w) hx (Slot.indices s) i

theorem row_scale (h : Regular R u) (w) {x} (hx : x ∈ ball (0:X) R)
    (A : X → Coeff) (c : ℝ) (j) :
    row A (c • u w) x j = c * row A (u w) x j := by
  simp only [row,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have e : pick (c • u w) j s x = c * pick (u w) j s x :=
    diff_scale isOpen_ball (h (Slot.entry j s) w) c _ hx
  rw [e,mul_left_comm]

theorem Satisfies.row_eq (h : Satisfies R G u F) (g : ChartMetric R G)
    (k : Regular R u) (w) {x} (hx : x ∈ ball (0:X) R) (j) :
    row (rowCoef (G w)) (u w) x j = F w x j :=
  (row_formula (g.regular w hx) (k.c2 w hx) j).trans (congrFun (h w x hx) j)

theorem Satisfies.scale (h : Satisfies R G u F) (g : ChartMetric R G)
    (k : Regular R u) (c : Ω → ℝ) :
    Satisfies R G (fun w => c w • u w) (fun w => c w • F w) := by
  intro w x hx
  funext j
  have a : Regular R (fun w => c w • u w) :=
    fun j w x hx => (contDiffAt_const (c := c w)).mul (k j w x hx)
  rw [← row_formula (g.regular w hx) (a.c2 w hx),row_scale k w hx,h.row_eq g k w hx]
  rfl

theorem row_deriv (c : ∀ j s, Smooth R (fun w x => A w x j s)) (h : Regular R u)
    (w) {x} (hx : x ∈ ball (0:X) R) (i j) :
    D (fun y => row (A w) (u w) y j) i x =
      row (derivA (A w) i) (u w) x j + row (A w) (derivX (u w) i) x j := by
  have d (s) := (c j s).da w hx
  have e (s) := (h.pick j s).da w hx
  rw [show (fun y => row (A w) (u w) y j) =
    fun y => ∑ s, A w y j s * pick (u w) j s y from rfl]
  rw [partial_sum (F := fun s y => A w y j s * pick (u w) j s y)
    (fun s => (d s).mul (e s)),row,row,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by
    rw [partial_mul_at (d s) (e s),pick_deriv h w hx]
    rfl

theorem Satisfies.derivative (h : Satisfies R G u F) (g : ChartMetric R G)
    (k : Regular R u) (i : IX) :
    Satisfies R G (fun w => derivX (u w) i)
      (fun w => derivX (F w) i - AxialGauge.row (derivA (rowCoef (G w)) i) (u w)) := by
  intro w x hx
  funext j
  have eq : (fun y => row (rowCoef (G w)) (u w) y j) =ᶠ[𝓝 x] fun y => F w y j :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ hy => h.row_eq g k w hy j
  have e := partial_germ_eq eq i
  rw [row_deriv (A := fun w => rowCoef (G w)) (fun j s => (g.coefficients j s).smooth)
    k w hx] at e
  rw [← row_formula (g.regular w hx) ((k.derivative i).c2 w hx)]
  exact eq_sub_of_add_eq' e

theorem Degree.commutator (h : Degree R (n+2) u) (g : ChartMetric R G)
    (k : Degree R (n+1) F) (i : IX) :
    Degree R n (fun w => derivX (F w) i - AxialGauge.row (derivA (rowCoef (G w)) i) (u w)) := by
  have e := h.row (A := fun w => derivA (rowCoef (G w)) i)
    (fun j s => (g.coefficients j s).derivative i n)
  exact fun j => ((k j).derivative i).sub (e j)

end Ricci5.Kummer.AxialGauge
