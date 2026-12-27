import Ricci5.KummerB4FrameInvariance
import Ricci5.KummerB4Derivatives

/-! # Transport of metric two-jets between distinct model vector spaces -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Relabel

open Kummer.Residual
variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {g r : Jet V} {h s : Jet X} {A : X ≃L[ℝ] V} {b : Sharp V} {d : Sharp X}
  {ι : Type*} [Fintype ι]

structure Carries (A : X ≃L[ℝ] V) (g : Jet V) (h : Jet X) : Prop where
  base : ∀ x y, h.val x y = g.val (A x) (A y)
  first : ∀ t x y, h.d t x y = g.d (A t) (A x) (A y)
  second : ∀ u t x y, h.dd u t x y = g.dd (A u) (A t) (A x) (A y)

def moved (A : X ≃L[ℝ] V) (a : Frame X ι) : Frame V ι where
  e i := A (a.e i)
  l i := (a.l i).comp A.symm.toContinuousLinearMap
  expand x := by
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      map_sum,map_smul,A.apply_symm_apply] using congrArg A (a.expand (A.symm x))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ X] in
theorem inverse (p : Carries A g h) (m : g.Metric b) (n : h.Metric d)
    {l : Dual X} {u : Dual V} (e : ∀ x, l x = u (A x)) : A (d l) = b u := by
  rw [←m.left (A (d l))]
  congr 1
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := A.surjective y
  rw [←p.base,n.right,e]

theorem connection (p : Carries A g h) (m : g.Metric b) (n : h.Metric d) (x y : X) :
    A (christ d h.d x y) = christ b g.d (A x) (A y) := by
  rw [christ_apply,christ_apply]
  apply inverse p m n
  intro z
  simp only [koszul_apply,p.first]

theorem differential (p : Carries A g h) (m : g.Metric b) (n : h.Metric d) (i x y : X) :
    A (dc d h i x y) = dc b g (A i) (A x) (A y) := by
  rw [dc_apply,dc_apply]
  apply inverse p m n
  intro z
  change koszul _ _ _ _ - h.d _ _ _ = koszul _ _ _ _ - g.d _ _ _
  simp only [koszul_apply,p.second,p.first,connection p m n]

end Ricci5.Relabel
