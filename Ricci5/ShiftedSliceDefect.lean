import Ricci5.ShiftedSliceTime

/-! The complete three components of the gauged defect of Appendix
B2, line 550, including the time derivative of the actual shift. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
open OrthogonalSlice (lieMetric tangential)
local notation "D" => partialDeriv
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {χ : CoordinateSpace (d+1) → CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

theorem vertical_against_twice {G : CoordinateMatrix (d+1)} (h : G.PosDef)
    {A : CoordinateMatrix (d+1)} {b : CoordinateSpace d}
    (w : ∀ j, against G A j = ∑ i : Fin d, G i.succ j * b i) :
    (∑ j, against G A j * normal G j)=0 := by
  simp only [w,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have e : (∑ j, G i.succ j*normal G j)=0 := by
    change (G *ᵥ normal G) i.succ=0
    rw [lower_normal h,Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
  simp only [mul_right_comm (G i.succ _) (b i),← Finset.sum_mul,e,zero_mul]

variable {g : Space5 → MetricMatrix} {x : Space5} {p : CoordinateSpace 4}
  {χ : Space5 → Space5} {dt : MetricMatrix} {b : CoordinateSpace 4}

def defect (g : Space5 → MetricMatrix) (dt : MetricMatrix)
    (χ : Space5 → Space5) (x : Space5) : MetricMatrix :=
  fun i j => gaugedTime g dt χ x i j + 2*ricci g x i j

theorem defect_normalRow (j : Index5) :
    against (g x) (defect g dt χ x) j =
      against (g x) (gaugedTime g dt χ x) j + 2*normalRow g x j := by
  simp only [against,defect,normalRow,add_mul,Finset.sum_add_distrib,
    Finset.mul_sum,mul_assoc]
  rfl

theorem defect_nn (h : RegularAt g x)
    {u : CoordinateSpace 4}
    (r : ∀ j, against (g x) (gaugedTime g dt χ x) j=∑ i : Fin 4, g x i.succ j * u i)
    (a : normalNormal g x= -sizeSq g x/4) :
    (∑ j, against (g x) (defect g dt χ x) j * normal (g x) j) = -sizeSq g x/2 := by
  simp only [defect_normalRow,add_mul,Finset.sum_add_distrib,
    vertical_against_twice h.at_point r,mul_assoc,← Finset.mul_sum]
  change 0+2*normalNormal g x=_
  rw [a]
  ring

theorem defect_fibre (h : RegularAt g (insertSlice z p))
    (v : ∀ᶠ y in 𝓝 (insertSlice z p), χ y 0=0)
    (c : ∀ i, DifferentiableAt ℝ (fun y => χ y i) (insertSlice z p))
    (i j : Fin 4)
    (r : 2*ricci g (insertSlice z p) i.succ j.succ =
      square g (insertSlice z p) i j-material g (S g) (insertSlice z p) i j) :
    let x := insertSlice z p
    defect g dt χ x i.succ j.succ =
      dt i.succ j.succ - lieMetric (induced g z) (tangential χ z) p i j -
      material g (S g) x i j + square g x i j := by
  dsimp only
  rw [defect,gaugedTime,lie_horizontal (V:=χ) h c,projected_vertical v,v.self_of_nhds,r]
  ring

theorem axial_defect {F : ℝ → Space5 → MetricMatrix} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (a : UniqueDiffWithinAt ℝ s t)
    (h : RegularAt (F t) (insertSlice z p))
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth (F t) y=1)
    (u : ∀ᶠ w in 𝓝[s] t, (F w (insertSlice z p)).PosDef ∧ depth (F w) (insertSlice z p)=1)
    (r : ∀ i j, HasDerivWithinAt (fun w => F w (insertSlice z p) i j) (dt i j) s t)
    (w : ∀ i, HasDerivWithinAt (fun w => sliceShift (F w (insertSlice z p)) i) (b i) s t)
    (v : ∀ᶠ y in 𝓝 (insertSlice z p), χ y 0=0)
    (c : ∀ i, DifferentiableAt ℝ (fun y => χ y i) (insertSlice z p))
    (tr : ∀ᶠ y in 𝓝 (insertSlice z p), trace (raised (F t) y)=0)
    (dv : ∀ j, divS (F t) z p j=0)
    (rf : ∀ i j, OrthogonalSlice.fibreRicci (induced (F t) z) p i j=0) :
    let x := insertSlice z p
    let G := F t
    let m := induced G z
    let E := defect G dt χ x
    (∑ j, against (G x) E j * normal (G x) j)= -sizeSq G x/2 ∧
    (∀ j : Fin 4, against (G x) E j.succ =
      ∑ i, m p i j * mixedVelocity G χ b z p i) ∧
    (∀ i j : Fin 4, E i.succ j.succ =
       dt i.succ j.succ - lieMetric m (tangential χ z) p i j -
       material G (S G) x i j + square G x i j) ∧
    scalar G x= -sizeSq G x/4 := by
  have d := time_against (G:=fun w => F w (insertSlice z p)) (dt:=dt) (b:=b) ht a u r w
  have m := gauged_against (b:=b) (dt:=dt) h e v c d
  obtain ⟨n,q,l,k,_⟩ := axial_background h e tr dv rf
  dsimp only
  refine ⟨defect_nn h m n,?_,fun i j => defect_fibre h v c i j (l i j),k⟩
  intro j
  rw [defect_normalRow,m,q,mul_zero,add_zero]
  rfl

end Ricci5.LocalMetric.ShiftedSlice
