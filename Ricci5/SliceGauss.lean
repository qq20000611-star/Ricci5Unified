import Ricci5.SliceAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Gauss equation for any coordinate level set z = constant. The
second form uses the normal pointing towards increasing z and the
convention B(X,Y) = ⟨∇_X n,Y⟩. -/

noncomputable section
open Filter Topology Matrix
namespace Ricci5.LocalMetric

variable {d : ℕ}

def insertSlice (z : ℝ) (y : CoordinateSpace d) : CoordinateSpace (d+1) := Fin.cons z y

def induced (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (z : ℝ)
    (y : CoordinateSpace d) : CoordinateMatrix d := tangents (g (insertSlice z y))

theorem insertSlice_smooth (z : ℝ) : ContDiff ℝ 2 (insertSlice (d := d) z) := by
  apply contDiff_pi.mpr
  intro k
  cases k using Fin.cases with
  | zero => simpa [insertSlice] using (contDiff_const (c := z) : ContDiff ℝ 2 (fun _ : CoordinateSpace d => z))
  | succ k => simpa [insertSlice] using (contDiff_apply ℝ ℝ k : ContDiff ℝ 2 (fun y : CoordinateSpace d => y k))

theorem partial_slice {z : ℝ} {p : CoordinateSpace d} {f : CoordinateSpace (d+1) → ℝ}
    (hf : DifferentiableAt ℝ f (insertSlice z p)) (k : Fin d) :
    partialDeriv (fun y => f (insertSlice z y)) k p = partialDeriv f k.succ (insertSlice z p) := by
  let A : CoordinateSpace d →L[ℝ] CoordinateSpace (d+1) :=
    ContinuousLinearMap.finCons (0 : CoordinateSpace d →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ _)
  have hA : HasFDerivAt (insertSlice z) A p :=
    (hasFDerivAt_const (𝕜 := ℝ) z p).finCons (hasFDerivAt_id p)
  have he : A (Pi.single k 1) = Pi.single k.succ 1 := by
    ext j
    cases j using Fin.cases with
    | zero => simp [A, ContinuousLinearMap.finCons]
    | succ j => simp [A, ContinuousLinearMap.finCons, Pi.single_apply]
  change fderiv ℝ (f ∘ insertSlice z) p _ = _
  rw [(hf.hasFDerivAt.comp p hA).fderiv, ContinuousLinearMap.comp_apply, he]
  rfl

variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {z : ℝ} {p : CoordinateSpace d}

theorem RegularAt.induced (h : RegularAt g (insertSlice z p)) : RegularAt (induced g z) p where
  positive := ((insertSlice_smooth z).continuous.continuousAt.eventually h.positive).mono
    fun _ hy => tangents_posDef hy
  smooth i j := (h.smooth i.succ j.succ).comp p (insertSlice_smooth z).contDiffAt

theorem firstKind_induced (h : RegularAt g (insertSlice z p)) (l i j : Fin d) :
    firstKind (induced g z) p l i j = firstKind g (insertSlice z p) l.succ i.succ j.succ := by
  have hs (u v : Fin d) := (h.smooth u.succ v.succ).differentiableAt (by norm_num)
  unfold firstKind
  simp only [induced, tangents, submatrix_apply, partial_slice (hs _ _)]

private theorem differentiated_firstKind_induced (h : RegularAt g (insertSlice z p)) (k l i j : Fin d) :
    partialDeriv (fun y => firstKind (induced g z) y l i j) k p =
      partialDeriv (fun x => firstKind g x l.succ i.succ j.succ) k.succ (insertSlice z p) := by
  have he : (fun y => firstKind (induced g z) y l i j) =ᶠ[𝓝 p]
      fun y => firstKind g (insertSlice z y) l.succ i.succ j.succ :=
    ((insertSlice_smooth z).continuous.continuousAt.eventually h.near).mono fun _ hy =>
      firstKind_induced hy l i j
  rw [partial_germ_eq he, partial_slice (firstKind_diff h _ _ _)]

def secondForm (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)) (x : CoordinateSpace (d+1))
    (i j : Fin d) : ℝ :=
  -normalCoeff (g x) (fun l => firstKind g x l i.succ j.succ)

theorem secondForm_symm {x : CoordinateSpace (d+1)} (h : RegularAt g x) (i j : Fin d) :
    secondForm g x i j = secondForm g x j i := by
  unfold secondForm
  congr 2
  funext l
  exact firstKind_symmetric h l i.succ j.succ

theorem gauss_lowered (h : RegularAt g (insertSlice z p)) (l k i j : Fin d) :
    lowered (induced g z) p l k i j =
      lowered g (insertSlice z p) l.succ k.succ i.succ j.succ +
      secondForm g (insertSlice z p) i l * secondForm g (insertSlice z p) j k -
      secondForm g (insertSlice z p) j l * secondForm g (insertSlice z p) i k := by
  have ht (u v : Fin d) :
      tailCov (fun b => firstKind g (insertSlice z p) b u.succ v.succ) =
      fun b => firstKind (induced g z) p b u v := by
    funext b
    exact (firstKind_induced h b u v).symm
  rw [lowered_formula h.induced, lowered_formula h, differentiated_firstKind_induced h,
    differentiated_firstKind_induced h, dual_split h.at_point, dual_split h.at_point]
  simp only [ht, induced, secondForm]
  ring

theorem gauss_sectional (h : RegularAt g (insertSlice z p)) (i j : Fin d) :
    coordinateSectional (induced g z) p i j =
      coordinateSectional g (insertSlice z p) i.succ j.succ +
      (secondForm g (insertSlice z p) i i * secondForm g (insertSlice z p) j j -
       (secondForm g (insertSlice z p) i j)^2) / planeGram (induced g z p) i j := by
  change lowered (induced g z) p i j i j / planeGram (induced g z p) i j =
    lowered g (insertSlice z p) i.succ j.succ i.succ j.succ / planeGram (induced g z p) i j + _
  rw [gauss_lowered h, secondForm_symm h j i]
  ring

end Ricci5.LocalMetric
