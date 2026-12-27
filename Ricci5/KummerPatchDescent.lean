import Ricci5.KummerPatchTransition

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Every field of center readings comes from a unique one-form.
An entire family of local fields represents that one-form precisely
when the values transform under all changes from a center frame. -/
noncomputable section
open Function Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Schauder Concentration Concentration.Physical Concentration.Physical.CutMetric

abbrev PatchRows := Resolved → E → E

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {δ : ℝ}

def centerLinear (P : BackgroundScale) (p : Resolved → SchauderPatch) (ν : ℝ) :
    OneForm →ₗ[ℝ] (Resolved → E) :=
  LinearMap.pi fun y => (LinearMap.proj (p y).center : (E → E) →ₗ[ℝ] E).comp
    (patchReadLinear P (p y) ν)

theorem center_bijective (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (ν : ℝ) :
    Bijective (centerLinear P p ν) := by
  refine ⟨fun _ _ eq => patch_read_ext (ν:=ν) valid hd (congrFun eq),?_⟩
  intro v
  choose f hf using fun y => center_read_onto (valid y) hd ν (v y)
  let g : OneForm := fun y => f y y
  refine ⟨g,funext fun y => ?_⟩
  exact ((patch_read_center_iff (valid y) hd ν g (f y)).mpr rfl).trans (hf y)

def assemble (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (ν : ℝ) :
    PatchRows →ₗ[ℝ] OneForm :=
  (LinearEquiv.ofBijective _ (center_bijective valid hd ν)).symm.toLinearMap.comp
    (LinearMap.pi fun y => (LinearMap.proj (p y).center : (E → E) →ₗ[ℝ] E).comp
      (LinearMap.proj y : PatchRows →ₗ[ℝ] (E → E)))

theorem assemble_center (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) (ν : ℝ)
    (w : PatchRows) (y : Resolved) :
    (p y).read P ν (assemble valid hd ν w) (p y).center = w y (p y).center :=
  congrFun ((LinearEquiv.ofBijective _ (center_bijective valid hd ν)).apply_symm_apply
    (fun z => w z (p z).center)) y

def FrameLaw (P : BackgroundScale) (p : Resolved → SchauderPatch)
    (ν δ : ℝ) (w : PatchRows) : Prop :=
  ∀ y, ∀ x ∈ ball (p y).center δ, ∀ (z : Resolved) (T : E →ₗ[ℝ] E),
    (∀ f : OneForm, (p y).read P ν f x = T ((p z).read P ν f (p z).center)) →
    w y x = T (w z (p z).center)

variable {ν : ℝ} {w : PatchRows}

theorem FrameLaw.assemble_eq (h : FrameLaw P p ν δ w)
    (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ)
    (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    (p y).read P ν (assemble valid hd ν w) x = w y x := by
  obtain ⟨z,T,e⟩ := patch_transition valid hd ν y hx
  rw [e,assemble_center,← h y x hx z T e]

theorem frameLaw_iff (valid : ∀ y, (p y).valid P y δ) (hd : 0 < δ) :
    FrameLaw P p ν δ w ↔
    ∃! f : OneForm, ∀ y, ∀ x ∈ ball (p y).center δ, (p y).read P ν f x = w y x := by
  constructor
  · intro h
    refine ⟨assemble valid hd ν w,h.assemble_eq valid hd,?_⟩
    intro f hf
    apply patch_read_ext (ν:=ν) valid hd
    intro y
    exact (hf y _ (mem_ball_self hd)).trans (assemble_center valid hd ν w y).symm
  · rintro ⟨f,hf,_⟩ y x hx z T e
    rw [← hf y x hx,← hf z _ (mem_ball_self hd),e]

end Ricci5.Kummer.RealGeometry
