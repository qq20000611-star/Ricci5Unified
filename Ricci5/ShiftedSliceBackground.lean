import Ricci5.ShiftedSliceDivergence
import Ricci5.ShiftedSliceConstant
import Ricci5.ShiftedSliceSize

/-! Appendix B2, lines 585–590. The actual metric supplies the normal,
the shift, the second form, and the strain. The TT and Ricci-flat
input conditions here are geometric hypotheses on that metric. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g : CoordinateSpace (d+1) → CoordinateMatrix (d+1)} {x : CoordinateSpace (d+1)}
variable {z : ℝ} {p : CoordinateSpace d}

def covS (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (z : ℝ) (p : CoordinateSpace d) (i j k : Fin d) :=
  D (fun q => S g (insertSlice z q) j k) i p -
    (∑ l, Γ (induced g z) p l i j * S g (insertSlice z p) l k) -
    ∑ l, Γ (induced g z) p l i k * S g (insertSlice z p) j l

def divS (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (z : ℝ) (p : CoordinateSpace d) (j : Fin d) :=
  ∑ i, ∑ k, (induced g z p)⁻¹ i k * covS g z p i j k

theorem mean_strain (g : CoordinateSpace (d+1) → CoordinateMatrix (d+1))
    (z : ℝ) (p : CoordinateSpace d) :
    trace (raised g (insertSlice z p))=2*depth g (insertSlice z p)*meanK g z p := by
  simp only [meanK,trace,Matrix.mul_apply,diag_apply,raised,induced,sliceK,S,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem mean_zero (h : RegularAt g (insertSlice z p))
    (t : ∀ᶠ y in 𝓝 (insertSlice z p), trace (raised g y)=0) :
    ∀ᶠ q in 𝓝 p, meanK g z q=0 := by
  filter_upwards [(insertSlice_smooth z).continuous.continuousAt.eventually
    (h.positive.and t)] with q a
  have n : 0 < depth g (insertSlice z q) := lapse_pos a.1
  have u := a.2
  rw [mean_strain] at u
  exact (mul_eq_zero.mp u).resolve_left (by positivity)

theorem covS_eq (h : RegularAt g (insertSlice z p)) {ℓ : ℝ}
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=ℓ) (i j k : Fin d) :
    covS g z p i j k = 2*ℓ*covK g z p i j k := by
  have b : (fun q => S g (insertSlice z q) j k) =ᶠ[𝓝 p]
      fun q => (2*ℓ)*secondForm g (insertSlice z q) j k := by
    filter_upwards [(insertSlice_smooth z).continuous.continuousAt.eventually e] with q a
    rw [S,a]
  have a : DifferentiableAt ℝ (fun q => secondForm g (insertSlice z q) j k) p := by
    have r : DifferentiableAt ℝ (fun y => secondForm g y j k) (insertSlice z p) := by
      simp_rw [K_symbol]
      exact ((depth_diff h).mul (gamma_diff h _ _ _)).neg
    exact r.comp p ((insertSlice_smooth z).differentiable (by norm_num) p)
  rw [covS,covK,partial_germ_eq b,
    partial_mul_at (f:=fun _ => (2:ℝ)*ℓ) (differentiableAt_const _) a,partialDeriv_const]
  simp only [S,e.self_of_nhds,mul_sub,Finset.mul_sum,zero_mul,zero_add]
  congr 2
  · exact Finset.sum_congr rfl fun l _ => by ring
  · funext l
    ring

theorem divS_eq (h : RegularAt g (insertSlice z p)) {ℓ : ℝ}
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=ℓ) (j : Fin d) :
    divS g z p j=2*ℓ*divK g z p j := by
  simp only [divS,divK,covS_eq h e,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem mixed_tt (h : RegularAt g (insertSlice z p)) {ℓ : ℝ}
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=ℓ)
    (t : ∀ᶠ y in 𝓝 (insertSlice z p), trace (raised g y)=0)
    (j : Fin d) (v : divS g z p j=0) : normalRow g (insertSlice z p) j.succ=0 := by
  have n : 0<ℓ := by rw [← e.self_of_nhds]; exact lapse_pos h.at_point
  rw [divS_eq h e] at v
  rw [mixed_divergence h,partial_germ_eq (h:=fun _ => 0) (mean_zero h t),
    partialDeriv_const,(mul_eq_zero.mp v).resolve_left (by positivity)]
  ring

/-- Both curvature identities and all three components on a chart
of the five-dimensional axial family with unit lapse. -/
theorem axial_background {g : Space5 → MetricMatrix} {p : CoordinateSpace 4}
    (h : RegularAt g (insertSlice z p))
    (e : ∀ᶠ y in 𝓝 (insertSlice z p), depth g y=1)
    (t : ∀ᶠ y in 𝓝 (insertSlice z p), trace (raised g y)=0)
    (v : ∀ j, divS g z p j=0)
    (f : ∀ i j, OrthogonalSlice.fibreRicci (induced g z) p i j=0) :
    let x := insertSlice z p
    normalNormal g x = -sizeSq g x/4 ∧
    (∀ j : Fin 4, normalRow g x j.succ=0) ∧
    (∀ i j : Fin 4, 2*ricci g x i.succ j.succ=square g x i j-material g (S g) x i j) ∧
    scalar g x= -sizeSq g x/4 ∧ scalar g x ≤ 0 := by
  dsimp only
  have a := scalar_flat h e t f
  rw [one_pow,mul_one] at a
  refine ⟨normal_tracefree h e t,fun j => mixed_tt h e t j (v j),?_,a,?_⟩
  · intro i j
    have b := horizontal_flat h e t.self_of_nhds f i j
    dsimp only at b
    rw [one_pow,div_one] at b
    exact b
  · rw [a]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sizeSq_nonneg h)) (by norm_num)

end Ricci5.LocalMetric.ShiftedSlice
