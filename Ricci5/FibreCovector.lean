import Ricci5.ShiftedSliceBianchi

/-! First and second covariant derivatives of a one-form in the
same charts and conventions as the actual fibre Ricci operator. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

open OrthogonalSlice (lieMetric fibreRicci)
variable {b W : CoordinateSpace d → CoordinateSpace d}

def lowerField (g : CoordinateSpace d → CoordinateMatrix d)
    (W : CoordinateSpace d → CoordinateSpace d) (q : CoordinateSpace d) :=
  g q *ᵥ W q

def connOne (g : CoordinateSpace d → CoordinateMatrix d)
    (b : CoordinateSpace d → CoordinateSpace d) (q : CoordinateSpace d) (i j : Fin d) :=
  ∑ l, Γ g q l i j * b q l

def gradOne (g : CoordinateSpace d → CoordinateMatrix d)
    (b : CoordinateSpace d → CoordinateSpace d) (q : CoordinateSpace d) :
    CoordinateMatrix d := fun i j => D (fun x => b x j) i q - connOne g b q i j

def roughOne (g : CoordinateSpace d → CoordinateMatrix d)
    (b : CoordinateSpace d → CoordinateSpace d) (q : CoordinateSpace d) (j : Fin d) :=
  ∑ i, ∑ k, (g q)⁻¹ i k * nablaTensor g (gradOne g b) q i k j

theorem fibre_symbol_symm (h : RegularAt g q) (k i j : Fin d) :
    Γ g q k i j=Γ g q k j i := by
  have e : (fun a => Γ g q a i j)=(fun a => Γ g q a j i) := by
    rw [gamma_vec,gamma_vec]
    exact congrArg _ (funext fun a => firstKind_symmetric h a i j)
  exact congrFun e k

theorem jet_diff {f : CoordinateSpace d → ℝ} (h : ContDiffAt ℝ 2 f q) (i : Fin d) :
    DifferentiableAt ℝ (D f i) q :=
  ((h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
    (by norm_num)

theorem lower_c2 (h : RegularAt g q)
    (r : ∀ j, ContDiffAt ℝ 2 (fun y => W y j) q) (i : Fin d) :
    ContDiffAt ℝ 2 (fun y => lowerField g W y i) q :=
  ContDiffAt.sum (s:=Finset.univ) fun k _ => (h.smooth i k).mul (r k)

theorem conn_diff (h : RegularAt g q)
    (a : ∀ i, DifferentiableAt ℝ (fun y => b y i) q) (i j : Fin d) :
    DifferentiableAt ℝ (fun y => connOne g b y i j) q :=
  DifferentiableAt.fun_sum (u:=Finset.univ) fun l _ => (gamma_diff h l i j).mul (a l)

theorem grad_diff (h : RegularAt g q)
    (r : ∀ i, ContDiffAt ℝ 2 (fun y => b y i) q) (i j : Fin d) :
    DifferentiableAt ℝ (fun y => gradOne g b y i j) q :=
  (jet_diff (r j) i).sub (conn_diff h (fun l => (r l).differentiableAt (by norm_num)) i j)

theorem sub_d {f w : CoordinateSpace d → ℝ}
    (a : DifferentiableAt ℝ f q) (b : DifferentiableAt ℝ w q) (i : Fin d) :
    D (fun y => f y-w y) i q = D f i q - D w i q := by
  simp only [partialDeriv,fderiv_fun_sub a b,ContinuousLinearMap.sub_apply]

theorem add_d {f w : CoordinateSpace d → ℝ}
    (a : DifferentiableAt ℝ f q) (b : DifferentiableAt ℝ w q) (i : Fin d) :
    D (fun y => f y+w y) i q = D f i q + D w i q := by
  simp only [partialDeriv,fderiv_fun_add a b,ContinuousLinearMap.add_apply]

theorem conn_deriv (h : RegularAt g q)
    (a : ∀ i, DifferentiableAt ℝ (fun y => b y i) q) (i j k : Fin d) :
    D (fun y => connOne g b y j k) i q =
      (∑ l, D (fun y => Γ g y l j k) i q * b q l) +
       ∑ l, Γ g q l j k * D (fun y => b y l) i q := by
  unfold connOne
  rw [partial_sum_at (f:=fun l y => Γ g y l j k * b y l)
    (fun l => (gamma_diff h l j k).mul (a l)),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => partial_mul_at (gamma_diff h l j k) (a l) i

theorem grad_deriv (h : RegularAt g q)
    (r : ∀ i, ContDiffAt ℝ 2 (fun y => b y i) q) (i j k : Fin d) :
    D (fun y => gradOne g b y j k) i q =
      D (D (fun y => b y k) j) i q -
      ((∑ l, D (fun y => Γ g y l j k) i q * b q l) +
       ∑ l, Γ g q l j k * D (fun y => b y l) i q) := by
  have a := fun l => (r l).differentiableAt (by norm_num)
  simp only [gradOne]
  rw [sub_d (jet_diff (r k) j) (conn_diff h a j k),conn_deriv h a]

end Ricci5.LocalMetric.ShiftedSlice
