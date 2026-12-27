import Ricci5.KummerAxialBackground
import Ricci5.KummerAxialResidual

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Consequences for the five-dimensional flow equation on the explicit
one-scale Kummer background. All statements are in the fixed product
coordinates with zero mixed terms. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer.Axial
open LocalMetric CircleHeat

/-- The axial equation itself forces growth of the local axial entry.
No spatial constancy of this entry is needed for this identity. -/
theorem axial_entry_evolution {c : ℝ → ℝ → ℝ} (P : ℝ → ℝ → BackgroundScale)
    {t z : ℝ} (hc : ContDiff ℝ 2 (c t)) (hcpos : ∀ u, 0<c t u)
    (ha : ContDiff ℝ 2 (fun u => (P t u).a)) (hS : Continuous (fun u => (P t u).S))
    (flow : HasDerivAt (fun q => capBlock (c q) (P q) (axis z) 0 0)
      (-2*ricci (capBlock (c t) (P t)) (axis z) 0 0) t) :
    HasDerivAt (fun q => c q z) (2*(deriv (fun u => (P t u).a^2) z / (P t z).a^2)^2) t := by
  rw [capBlock_ricci hc hcpos (P t) ha hS] at flow
  simpa only [capBlock,block,Fin.cases_zero,axis_zero,
    mul_neg,neg_mul,neg_neg] using flow

/-- A spatially constant axial entry cannot accommodate a nonconstant
periodic bolt area in an exact solution of this block form. -/
theorem capBlock_periodic_rigidity {c : ℝ → ℝ} (P : ℝ → ℝ → BackgroundScale)
    {t p : ℝ} (hp : 0<p) (hc : 0<c t) (ha : ContDiff ℝ 2 (fun z => (P t z).a))
    (hS : Continuous (fun z => (P t z).S)) (hper : Periodic (fun z => (P t z).a) p)
    (flow : ∀ z, HasDerivAt (fun q => capBlock (fun _ => c q) (P q) (axis z) 0 0)
      (-2*ricci (capBlock (fun _ => c t) (P t)) (axis z) 0 0) t) :
    deriv c t=0 ∧ ∀ u v, (P t u).a=(P t v).a := by
  have hflow (z : ℝ) := (axial_entry_evolution (c:=fun q _ => c q) P
    contDiff_const (fun _ => hc) ha hS (flow z)).deriv
  obtain ⟨hd,h⟩ := constant_of_exact_axial_equation hp ((ha.pow 2).differentiable (by decide))
    (fun z => sq_pos_of_pos (P t z).ha) (fun z => congrArg (fun w : ℝ => w^2) (hper z)) hflow
  exact ⟨hd,fun u v => (sq_eq_sq₀ (P t u).ha.le (P t v).ha.le).mp (h u v)⟩

/-- The two-component Fourier seed, used solely as an area radius in a fixed
complex structure, forces arbitrarily large axial residuals. The statement
also covers any positive spatial lapse with a spatially constant time rate d. -/
theorem seed_capBlock_residual {m : ℕ} (hm : 0<m) {lam : ℝ} (hlam : 0<lam) (E : ℝ) :
    ∀ᶠ s in 𝓝[<] (0:ℝ), ∀ (P : ℝ → BackgroundScale)
      (_ : ∀ z, (P z).a=seedRadius m lam s z)
      (_ : ContDiff ℝ 2 (fun z => (P z).a)) (_ : Continuous (fun z => (P z).S))
      (c : ℝ → ℝ) (_ : ContDiff ℝ 2 c) (_ : ∀ z, 0<c z) (d : ℝ),
      ∃ z, E < |d+2*ricci (capBlock c P) (axis z) 0 0| := by
  filter_upwards [seed_forces_axial_error hm hlam E] with s hs
  intro P hr ha hS c hc hcpos d
  obtain ⟨z,hz⟩ := hs d
  have he : (fun u => (P u).a^2)=seedArea m lam s := funext fun u => by rw [hr u,seedArea_eq]
  refine ⟨z,?_⟩
  rw [capBlock_ricci hc hcpos P ha hS,he,show (P z).a^2=seedArea m lam s z from congrFun he z]
  simpa only [mul_neg,sub_eq_add_neg] using hz

end Ricci5.Kummer.Axial
