import Ricci5.ShiftedSliceTrace

/-! The axial background of Appendix B2 and the spatially constant
lapse generalization used in B3. No restrictions on the shift. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

variable {ℓ : ℝ}

theorem const_hessian {f : CoordinateSpace d → ℝ} {m : CoordinateSpace d → CoordinateMatrix d}
    (e : ∀ᶠ y in 𝓝 p, f y=ℓ) (i j : Fin d) :
    OrthogonalSlice.hessian m f p i j=0 := by
  have a (k : Fin d) : D f k p=0 := by
    rw [partial_germ_eq (h:=fun _ => ℓ) e,partialDeriv_const]
  have w : (fun q => D f i q) =ᶠ[𝓝 p] (fun _ => 0) := by
    filter_upwards [eventually_eventually_nhds.mpr e] with q h
    rw [partial_germ_eq (h:=fun _ => ℓ) h,partialDeriv_const]
  simp only [OrthogonalSlice.hessian,partial_germ_eq w,partialDeriv_const,a,
    mul_zero,Finset.sum_const_zero,sub_zero]

theorem const_lapse_hessian (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=ℓ) (i j : Fin d) :
    OrthogonalSlice.hessian (induced g z) (fun q => depth g (insertSlice z q)) p i j=0 :=
  const_hessian (ℓ:=ℓ) ((insertSlice_smooth z).continuous.continuousAt.eventually e) i j

theorem const_advance (e : ∀ᶠ y in 𝓝 x, depth g y=ℓ) :
    advance g (depth g) x=0 := by
  rw [advance_congr (v:=fun _ => ℓ) e]
  simp [advance]

theorem normal_tracefree (h : RegularAt g (insertSlice z p))
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=ℓ)
    (t : ∀ᶠ y in 𝓝 (insertSlice z p), trace (raised g y)=0) :
    normalNormal g (insertSlice z p) = -sizeSq g (insertSlice z p)/4 := by
  rw [normal_ricci h,trace_advance_zero t,t.self_of_nhds]
  simp only [fibreLaplace,const_lapse_hessian e,mul_zero,Finset.sum_const_zero]
  ring

theorem horizontal_flat (h : RegularAt g (insertSlice z p))
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=ℓ)
    (t : trace (raised g (insertSlice z p))=0)
    (f : ∀ i j, OrthogonalSlice.fibreRicci (induced g z) p i j=0) (i j : Fin d) :
    let x := insertSlice z p
    2*OrthogonalSlice.fibreRicci g x i.succ j.succ =
       (square g x i j - material g (S g) x i j)/ℓ^2 := by
  dsimp only
  rw [horizontal_ricci h,e.self_of_nhds,const_lapse_hessian e,t,f,const_advance e]
  ring

theorem horizontal_trace_zero (h : RegularAt g (insertSlice z p))
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=ℓ)
    (t : ∀ᶠ y in 𝓝 (insertSlice z p), trace (raised g y)=0)
    (f : ∀ i j, OrthogonalSlice.fibreRicci (induced g z) p i j=0) :
    let x := insertSlice z p
    ∑ j : Fin d, ∑ i : Fin d, (tangents (g x))⁻¹ i j *
      OrthogonalSlice.fibreRicci g x i.succ j.succ=0 := by
  dsimp only
  apply mul_left_cancel₀ (show (2:ℝ)≠0 by norm_num)
  rw [mul_zero]
  have sw : ∀ i j, (tangents (g (insertSlice z p)))⁻¹ i j =
      (tangents (g (insertSlice z p)))⁻¹ j i := real_metric_symm (tangents_posDef h.at_point).inv
  conv_lhs => rhs; arg 2; ext j; arg 2; ext i; rw [sw i j]
  have v (i j : Fin d) := horizontal_flat h e t.self_of_nhds f j i
  let x := insertSlice z p
  let A := (tangents (g x))⁻¹
  have b (i j : Fin d) :
      2*(A i j*OrthogonalSlice.fibreRicci g x j.succ i.succ)=
        (A i j*square g x j i-A i j*material g (S g) x j i)/ℓ^2 := by
    rw [mul_left_comm,v i j]
    ring
  change 2*(∑ i, ∑ j, A i j * OrthogonalSlice.fibreRicci g x j.succ i.succ)=0
  have c : ∑ i, ∑ j, A i j*square g x j i=sizeSq g x := rfl
  have a : ∑ i, ∑ j, A i j*material g (S g) x j i=sizeSq g x := by
    rw [trace_material_sum h,trace_advance_zero t,add_zero]
  simp only [Finset.mul_sum,b,← Finset.sum_div,Finset.sum_sub_distrib,c,a,sub_self,zero_div]

theorem scalar_flat {g : Space5 → MetricMatrix} {p : CoordinateSpace 4}
    (h : RegularAt g (insertSlice z p))
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=ℓ)
    (t : ∀ᶠ y in 𝓝 (insertSlice z p), trace (raised g y)=0)
    (f : ∀ i j, OrthogonalSlice.fibreRicci (induced g z) p i j=0) :
    scalar g (insertSlice z p) = -sizeSq g (insertSlice z p)/(4*ℓ^2) := by
  rw [split_scalar h,normal_tracefree h e t,e.self_of_nhds]
  have b := horizontal_trace_zero h e t f
  change (∑ j : Fin 4, ∑ i : Fin 4, (tangents (g (insertSlice z p)))⁻¹ i j *
      ricci g (insertSlice z p) i.succ j.succ)=0 at b
  rw [b,add_zero,div_div]

end Ricci5.LocalMetric.ShiftedSlice
