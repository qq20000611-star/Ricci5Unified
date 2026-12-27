import Ricci5.ShiftedSliceBracket

/-! Differentiate the orthogonality identities in physical time.
The time set allows a right derivative on a half-open interval. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
open OrthogonalSlice (lieMetric tangential)
local notation "D" => partialDeriv
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {χ : CoordinateSpace (d+1) → CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

variable {G : ℝ → CoordinateMatrix (d+1)} {s : Set ℝ} {t : ℝ}
    {dt : CoordinateMatrix (d+1)} {b : CoordinateSpace d}

def normalVelocity (b : CoordinateSpace d) : CoordinateSpace (d+1) :=
  Fin.cons 0 (fun k => -b k)

theorem time_normal (r : ∀ k, HasDerivWithinAt (fun u => sliceShift (G u) k) (b k) s t)
    (i : Fin (d+1)) :
    HasDerivWithinAt (fun u => normal (G u) i) (normalVelocity b i) s t := by
  cases i using Fin.cases with
  | zero =>
    simp only [normal_zero,normalVelocity,Fin.cons_zero]
    exact hasDerivWithinAt_const _ _ _
  | succ i =>
    simp only [normal_succ,normalVelocity,Fin.cons_succ]
    exact (r i).neg

theorem time_against (ht : t∈s) (a : UniqueDiffWithinAt ℝ s t)
    (h : ∀ᶠ u in 𝓝[s] t, (G u).PosDef ∧ lapse (G u)=1)
    (r : ∀ i j, HasDerivWithinAt (fun u => G u i j) (dt i j) s t)
    (w : ∀ i, HasDerivWithinAt (fun u => sliceShift (G u) i) (b i) s t)
    (j : Fin (d+1)) :
    against (G t) dt j = ∑ i : Fin d, G t i.succ j * b i := by
  let c := (Pi.single 0 1 : CoordinateSpace (d+1)) j
  let f := fun u => ∑ i, G u i j * normal (G u) i
  have m : f =ᶠ[𝓝[s] t] fun _ => c := by
    filter_upwards [h] with u y
    exact lower_normal_unit y.1 y.2 j
  have d₀ : HasDerivWithinAt f 0 s t :=
    (hasDerivWithinAt_const _ _ c).congr_of_eventuallyEq_of_mem m ht
  have d₁ : HasDerivWithinAt f (∑ i, (dt i j * normal (G t) i +
      G t i j * normalVelocity b i)) s t :=
    HasDerivWithinAt.fun_sum (A:=fun i u => G u i j * normal (G u) i)
      (fun i _ => (r i j).mul (time_normal w i))
  have q := (d₁.derivWithin a).symm.trans (d₀.derivWithin a)
  rw [Finset.sum_add_distrib] at q
  have u : ∑ i, G t i j * normalVelocity b i = -(∑ i : Fin d, G t i.succ j * b i) := by
    rw [Fin.sum_univ_succ]
    simp only [normalVelocity,Fin.cons_zero,Fin.cons_succ,mul_zero,zero_add,
      mul_neg,Finset.sum_neg_distrib]
  rw [u] at q
  exact sub_eq_zero.mp q

def gaugedTime (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (dt : CoordinateMatrix (d+1)) (χ : CoordinateSpace (d+1) → CoordinateSpace (d+1))
    (x : CoordinateSpace (d+1)) : CoordinateMatrix (d+1) :=
  fun i j => dt i j - lieMetric g χ x i j

def mixedVelocity (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (χ : CoordinateSpace (d+1) → CoordinateSpace (d+1))
    (b : CoordinateSpace d) (z : ℝ) (p : CoordinateSpace d) (k : Fin d) :=
  b k - D (fun y => χ y k.succ) 0 (insertSlice z p) +
    verticalBracket (restrictedShift g z) (tangential χ z) p k

theorem gauged_against (h : RegularAt g (insertSlice z p))
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=1)
    (v : ∀ᶠ y in 𝓝 (insertSlice z p), χ y 0=0)
    (c : ∀ i, DifferentiableAt ℝ (fun y => χ y i) (insertSlice z p))
    (u : ∀ j, against (g (insertSlice z p)) dt j =
       ∑ i : Fin d, g (insertSlice z p) i.succ j * b i)
    (j : Fin (d+1)) :
    let x := insertSlice z p
    against (g x) (gaugedTime g dt χ x) j =
      ∑ i : Fin d, g x i.succ j * mixedVelocity g χ b z p i := by
  dsimp only
  have m : against (g (insertSlice z p)) (gaugedTime g dt χ (insertSlice z p)) j =
      against (g (insertSlice z p)) dt j -
      against (g (insertSlice z p)) (lieMetric g χ (insertSlice z p)) j := by
    simp only [against,gaugedTime,sub_mul,Finset.sum_sub_distrib]
  rw [m,u,lie_against h e v,sub_neg_eq_add]
  conv_lhs => rhs; rw [Fin.sum_univ_succ,bracket_zero v,mul_zero,zero_add]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [bracket_succ h v.self_of_nhds c,mixedVelocity]
    ring

end Ricci5.LocalMetric.ShiftedSlice
