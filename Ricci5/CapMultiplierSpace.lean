import Ricci5.CapHolderSum
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! A Banach space of three real multiplier coefficients on a finite
parabolic cylinder, lifted periodically to the axial line. Its norm
is the maximum of the uniform bound and the Hölder seminorm. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Ricci5.PeriodMoments.AxialHolder
open Ricci5.CapMoments

abbrev Cylinder (T : ℝ) := {p : AxialPoint // p.t ∈ Icc 0 T}
abbrev Sample (T : ℝ) := Cylinder T ⊕ (Cylinder T × Cylinder T)
abbrev Ambient (T : ℝ) := lp (fun _ : Sample T => Coeff) ∞
variable {T L α : ℝ}

def shift (L : ℝ) (x : Cylinder T) : Cylinder T := ⟨⟨x.val.z+L,x.val.t⟩,x.property⟩
def eval (i : Sample T) : Ambient T →L[ℝ] Coeff := LinearMap.mkContinuous
  { toFun := fun v => v i
    map_add' := fun v w => rfl
    map_smul' := fun r v => rfl } 1 (fun v => by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by simp) v i)

def graph (T L α : ℝ) : Submodule ℝ (Ambient T) where
  carrier := {v | (∀ x : Cylinder T, v (.inl (shift L x))=v (.inl x)) ∧
    ∀ x y : Cylinder T, v (.inr (x,y))=(dist x y^α)⁻¹ • (v (.inl x)-v (.inl y))}
  zero_mem' := by
    exact ⟨fun _ => rfl,fun x y => by change (0:Coeff)=_ • ((0:Coeff)-0); simp⟩
  add_mem' := by
    intro f g hf hg
    constructor
    · intro x
      simp only [lp.coeFn_add,Pi.add_apply,hf.1,hg.1]
    · intro x y
      simp only [lp.coeFn_add,Pi.add_apply,hf.2,hg.2,add_sub_add_comm,smul_add]
  smul_mem' := by
    intro r f hf
    constructor
    · intro x
      simp only [lp.coeFn_smul,Pi.smul_apply,hf.1]
    · intro x y
      simp only [lp.coeFn_smul,Pi.smul_apply,hf.2,←smul_sub]
      exact smul_comm _ _ _

abbrev Space (T L α : ℝ) := ↥(graph T L α)

theorem closed (T L α : ℝ) : IsClosed ((graph T L α) : Set (Ambient T)) := by
  change IsClosed ({v : Ambient T | ∀ x : Cylinder T, v (.inl (shift L x))=v (.inl x)} ∩
    {v : Ambient T | ∀ x y : Cylinder T, v (.inr (x,y))=(dist x y^α)⁻¹ • (v (.inl x)-v (.inl y))})
  refine IsClosed.inter ?_ ?_
  · rw [setOf_forall]
    apply isClosed_iInter
    intro x
    exact isClosed_eq (eval (.inl (shift L x))).continuous (eval (.inl x)).continuous
  · rw [setOf_forall]
    apply isClosed_iInter
    intro x
    rw [setOf_forall]
    apply isClosed_iInter
    intro y
    exact isClosed_eq (eval (.inr (x,y))).continuous
      ((continuous_const (y:=(dist x y^α)⁻¹)).smul ((eval (.inl x)).continuous.sub (eval (.inl y)).continuous))

instance complete (T L α : ℝ) : CompleteSpace (Space T L α) := (closed T L α).completeSpace_coe

def value (v : Space T L α) (x : Cylinder T) : Coeff := v.val (.inl x)

theorem periodic (v : Space T L α) (x : Cylinder T) : value v (shift L x)=value v x :=
  v.property.1 x

@[ext] theorem ext {v w : Space T L α} (h : ∀ x, value v x=value w x) : v=w := by
  apply Subtype.ext
  apply lp.ext
  funext p
  rcases p with x|⟨x,y⟩
  · exact h x
  · rw [v.property.2,w.property.2]
    unfold value at h
    rw [h,h]

theorem control (v : Space T L α) : BoxBound univ α (value v) ‖v‖ := by
  constructor
  · exact fun x _ => lp.norm_apply_le_norm (by simp) v.val (.inl x)
  · intro x _ y _
    by_cases same : x=y
    · subst y
      rw [sub_self,norm_zero]
      positivity
    have hd := Real.rpow_pos_of_pos (dist_pos.mpr same) α
    have b := lp.norm_apply_le_norm (by simp) v.val (.inr (x,y))
    rw [v.property.2,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),
      inv_mul_le_iff₀ hd,mul_comm] at b
    exact b

theorem norm_le {v : Space T L α} {C : ℝ} (hc : 0≤C)
    (b : BoxBound univ α (value v) C) : ‖v‖≤C := by
  apply lp.norm_le_of_forall_le hc (f:=v.val)
  rintro (x|⟨x,y⟩)
  · exact b.size x (mem_univ _)
  · rw [v.property.2,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    by_cases same : x=y
    · subst y
      simpa using hc
    rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr same) α),mul_comm]
    exact b.diff x (mem_univ _) y (mem_univ _)

/-- Build a multiplier from the usual two-point inequality. -/
def ofBound (f : Cylinder T → Coeff) (per : ∀ x, f (shift L x)=f x)
    {C : ℝ} (hc : 0≤C) (b : BoxBound univ α f C) : Space T L α := by
  let q : Sample T → Coeff := Sum.elim f (fun p => (dist p.1 p.2^α)⁻¹ • (f p.1-f p.2))
  have mem : Memℓp q ∞ := by
    apply memℓp_infty
    refine ⟨C,?_⟩
    rintro _ ⟨(x|⟨x,y⟩),rfl⟩
    · exact b.size x (mem_univ _)
    · change ‖(dist x y^α)⁻¹ • (f x-f y)‖≤C
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      by_cases same : x=y
      · subst y
        simpa using hc
      rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr same) α),mul_comm]
      exact b.diff x (mem_univ _) y (mem_univ _)
  exact ⟨⟨q,mem⟩,per,fun _ _ => rfl⟩

@[simp] theorem value_ofBound (f : Cylinder T → Coeff) (per : ∀ x, f (shift L x)=f x)
    {C : ℝ} (hc : 0≤C) (b : BoxBound univ α f C) :
    value (ofBound f per hc b)=f := rfl

end Ricci5.PeriodMoments.AxialHolder
