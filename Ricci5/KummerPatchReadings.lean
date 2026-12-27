import Ricci5.KummerTargetComplete

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Linear readings in a fixed patch. The values at all patch centers
separate one-forms by the physical dual norm. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice

def patchReadLinear (P : BackgroundScale) (A : SchauderPatch) (ν : ℝ) :
    OneForm →ₗ[ℝ] (E → E) where
  toFun u := A.read P ν u
  map_add' u v := by
    apply sub_eq_iff_eq_add.mp
    rw [← SchauderPatch.read_sub,add_sub_cancel_right]
  map_smul' t u := A.read_smul P ν t u

@[simp] theorem patchReadLinear_apply (P : BackgroundScale) (A : SchauderPatch)
    (ν : ℝ) (u : OneForm) : patchReadLinear P A ν u = A.read P ν u := rfl

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ ν α : ℝ}

theorem patch_read_ext {f g : OneForm} (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (eq : ∀ y, (p y).read P ν f (p y).center = (p y).read P ν g (p y).center) :
    f = g := by
  apply sub_eq_zero.mp
  funext y
  apply (dual_zero_iff P y ((f-g) y)).mp
  let A := p y
  obtain ⟨χ,hχ,_,he⟩ := (valid y).length_map hd ν (f-g)
  have zero : A.read P ν (f-g) A.center = 0 := by
    rw [SchauderPatch.read_sub,Pi.sub_apply]
    exact sub_eq_zero.mpr (eq y)
  have h := he.self_of_nhds
  change Bochner.pair (A.metric P) (A.read P ν (f-g)) (A.read P ν (f-g)) A.center = _ at h
  rw [Bochner.pair,zero,Bochner.contract_dot,zero_dotProduct,hχ] at h
  have z := (mul_eq_zero.mp h.symm).resolve_left
    (sq_pos_of_pos (Real.rpow_pos_of_pos (valid y).scale_pos ν)).ne'
  rwa [Physical.length,legendre,Real.sq_sqrt (dual_nonneg _ _ _)] at z

theorem WeightedC2.patch_regular (u : WeightedC2 P p ν α δ) (y : Resolved) {x : E}
    (hx : x ∈ ball (p y).center δ) :
    ContDiffAt ℝ 2 ((p y).read P ν (WeightedC2.toForm u)) x :=
  (u.bound.localBound y _ (mem_ball.mp hx)).reg x (mem_closedBall.mpr le_rfl)

end Ricci5.Kummer.RealGeometry
