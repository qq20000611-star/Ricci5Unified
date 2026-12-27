import Ricci5.KummerAreaSite
import Ricci5.KummerPatchRegular
import Ricci5.KummerPatchDescent
import Ricci5.KummerPatchUnweight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A reading at an interior point is nonzero on some covector.
Consequently any factorization through a center frame identifies
the actual point of the surface, independently of the weight. -/
noncomputable section
open Filter Topology Metric Matrix
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm FibreWeight EHMaximum.RealChart
open Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem RoughSite.read_nonzero {P : BackgroundScale} {g : R → Mat}
    {u : OneForm → R → R} {x : R} (s : RoughSite P g u x) :
    ∃ f : OneForm, u f x ≠ 0 := by
  obtain ⟨a,_,_,read⟩ := s.data.self_of_nhds
  let f : OneForm := fun y => (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
    (P.frame y).components.toContinuousLinearMap
  let y := s.index.param a
  obtain ⟨v,hv⟩ := s.bij.2
    ((s.index.atParam a).components ((P.frame y).components.symm (1,0)))
  refine ⟨f,fun hz => ?_⟩
  have h := read f (coord.symm v)
  rw [hz, zero_dotProduct, ContinuousLinearEquiv.apply_symm_apply, hv,
    ContinuousLinearEquiv.symm_apply_apply] at h
  change 0 = ((P.frame y).components ((P.frame y).components.symm (1,0))).1.re at h
  simp at h

theorem frame_point_eq {P : BackgroundScale} {p : Resolved → SchauderPatch}
    {δ β : ℝ} {y z q : Resolved} {x : E} {T : E →ₗ[ℝ] E}
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (hx : x ∈ ball (p y).center δ)
    (e : ∀ f : OneForm, (p y).read P β f x = T ((p z).read P β f (p z).center))
    (test : ∀ f g : OneForm, f q = g q → (p y).read P 1 f x = (p y).read P 1 g x) :
    q = z := by
  classical
  have reg : LocalMetric.RegularAt (areaPath P p 1 y) x := by
    rw [areaPath_one]
    exact (valid y).regular (ball_subset_closedBall hx)
  obtain ⟨s⟩ := area_site (capScaleChange_S P 1) (valid y) hx reg.positive
  obtain ⟨f,hf⟩ := s.read_nonzero
  by_contra ne
  let g : OneForm := fun w => if w = q then f w else 0
  have gz : (p z).read P β g (p z).center = (p z).read P β 0 (p z).center :=
    (patch_read_center_iff (valid z) hd β g 0).mpr (by simp [g,Ne.symm ne])
  have hz : (p z).read P β 0 = 0 := (patchReadLinear P (p z) β).map_zero
  have zero := e g
  rw [gz,hz,Pi.zero_apply,map_zero,SchauderPatch.read_as_smul] at zero
  have h := (smul_eq_zero.mp zero).resolve_left
    (Real.rpow_pos_of_pos (valid y).scale_pos β).ne'
  apply hf
  rw [test f g (by simp [g])]
  simp only [SchauderPatch.read_as_smul,h,smul_zero]

end Ricci5.Kummer.RealGeometry
