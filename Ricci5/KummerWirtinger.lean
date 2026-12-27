import Ricci5.KummerClosedKahlerForm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Wirtinger differentiation on the two affine complex coordinates. All
derivatives act on actual smooth functions and are defined using real Fréchet
derivatives. The finite sums used below are taken in this algebra. -/
noncomputable section
open Function
namespace Ricci5.Kummer.Wirtinger
open CanonicalForm

def smoothAlg : Subalgebra ℂ (C2 → ℂ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f}
  algebraMap_mem' z := by change ContDiff ℝ (⊤ : ℕ∞) (fun _ : C2 => z); exact contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ (⊤ : ℕ∞) f at hf
    change ContDiff ℝ (⊤ : ℕ∞) g at hg
    exact hf.add hg
  mul_mem' {f g} hf hg := by
    change ContDiff ℝ (⊤ : ℕ∞) f at hf
    change ContDiff ℝ (⊤ : ℕ∞) g at hg
    exact hf.mul hg

abbrev Scalar := ↥smoothAlg

def pack (f : C2 → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Scalar := ⟨f,hf⟩

@[simp] theorem pack_apply (f : C2 → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (p : C2) :
    (pack f hf).val p=f p := rfl

def C (z : ℂ) : Scalar := pack (fun _ => z) contDiff_const

def atPoint (p : C2) : Scalar →+* ℂ :=
  (Pi.evalRingHom (fun _ : C2 => ℂ) p).comp smoothAlg.val

@[simp] theorem atPoint_apply (p : C2) (f : Scalar) : atPoint p f = f.val p := rfl

theorem ext {f g : Scalar} (h : ∀ p, atPoint p f=atPoint p g) : f=g :=
  Subtype.ext (funext h)

@[simp] theorem C_apply (z : ℂ) (p : C2) : (C z).val p=z := rfl

@[simp] theorem add_apply (f g : Scalar) (p : C2) : (f+g).val p=f.val p+g.val p := rfl
@[simp] theorem sub_apply (f g : Scalar) (p : C2) : (f-g).val p=f.val p-g.val p := rfl
@[simp] theorem mul_apply (f g : Scalar) (p : C2) : (f*g).val p=f.val p*g.val p := rfl
@[simp] theorem neg_apply (f : Scalar) (p : C2) : (-f).val p= -f.val p := rfl
@[simp] theorem zero_apply (p : C2) : (0:Scalar).val p=0 := rfl
@[simp] theorem one_apply (p : C2) : (1:Scalar).val p=1 := rfl

theorem smooth (f : Scalar) : ContDiff ℝ (⊤ : ℕ∞) f.val := f.property
theorem diff (f : Scalar) (p : C2) : DifferentiableAt ℝ f.val p := (smooth f).differentiable (by norm_num) p

def cj : Scalar →+* Scalar where
  toFun f := pack (fun p => star (f.val p)) (Complex.conjCLE.contDiff.comp (smooth f))
  map_zero' := ext (fun _ => by simp)
  map_one' := ext (fun _ => by simp)
  map_add' f g := ext (fun p => by change star (f.val p+g.val p)=_; simp)
  map_mul' f g := ext (fun p => by change star (f.val p*g.val p)=_; simp)

@[simp] theorem cj_apply (f : Scalar) (p : C2) : (cj f).val p=star (f.val p) := rfl
@[simp] theorem cj_cj (f : Scalar) : cj (cj f)=f := ext fun _ => by simp
@[simp] theorem cj_C (z : ℂ) : cj (C z)=C (star z) := rfl

def dir (v : C2) (f : Scalar) : Scalar :=
  pack (fun p => fderiv ℝ f.val p v)
    (((smooth f).fderiv_right (m:=((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const)

@[simp] theorem dir_apply (v : C2) (f : Scalar) (p : C2) : (dir v f).val p=fderiv ℝ f.val p v := rfl

theorem dir_add (v : C2) (f g : Scalar) : dir v (f+g)=dir v f+dir v g := by
  apply ext; intro p
  change fderiv ℝ (fun x => f.val x+g.val x) p v=_
  rw [fderiv_fun_add (diff f p) (diff g p)]
  rfl

theorem dir_mul (v : C2) (f g : Scalar) : dir v (f*g)=dir v f*g+f*dir v g := by
  apply ext; intro p
  change fderiv ℝ (fun x => f.val x*g.val x) p v=_
  rw [fderiv_fun_mul (diff f p) (diff g p)]
  simp [mul_comm,add_comm]

theorem dir_C (v : C2) (z : ℂ) : dir v (C z)=0 := by
  apply ext; intro p
  change fderiv ℝ (fun _ : C2 => z) p v=0
  simp

theorem dir_cj (v : C2) (f : Scalar) : dir v (cj f)=cj (dir v f) := by
  apply ext; intro p
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp p (diff f p).hasFDerivAt
  change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ f.val) p v=_
  rw [h.fderiv]; rfl

private theorem hessian (v u : C2) (f : Scalar) (p : C2) :
    (dir v (dir u f)).val p=fderiv ℝ (fderiv ℝ f.val) p v u := by
  have h : DifferentiableAt ℝ (fderiv ℝ f.val) p := ((smooth f).fderiv_right (m:=1) (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).differentiable (by decide) p
  let ev := (ContinuousLinearMap.apply ℝ ℂ) u
  change fderiv ℝ (ev ∘ (fderiv ℝ f.val)) p v=_
  rw [(ev.hasFDerivAt.comp p h.hasFDerivAt).fderiv]; rfl

theorem dir_comm (v u : C2) (f : Scalar) : dir v (dir u f)=dir u (dir v f) := by
  apply ext; intro p; simp only [atPoint_apply,hessian]
  exact ((smooth f).contDiffAt.isSymmSndFDerivAt (by simp <;> exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))).eq v u

/-- false selects ∂ and true selects ∂̄ along the complex direction v. -/
def sign (b : Bool) : ℂ := if b then Complex.I else -Complex.I
def W (b : Bool) (v : C2) (f : Scalar) : Scalar :=
  C (1/2)*(dir v f+C (sign b)*dir (Complex.I • v) f)

theorem W_add (b : Bool) (v : C2) (f g : Scalar) : W b v (f+g)=W b v f+W b v g := by
  simp only [W,dir_add]; ring

theorem W_mul (b : Bool) (v : C2) (f g : Scalar) : W b v (f*g)=W b v f*g+f*W b v g := by
  simp only [W,dir_mul]; ring

@[simp] theorem W_C (b : Bool) (v : C2) (z : ℂ) : W b v (C z)=0 := by simp [W,dir_C]
@[simp] theorem W_zero (b : Bool) (v : C2) : W b v 0=0 := W_C b v 0
@[simp] theorem W_one (b : Bool) (v : C2) : W b v 1=0 := W_C b v 1

def Wadd (b : Bool) (v : C2) : Scalar →+ Scalar where
  toFun := W b v
  map_zero' := W_zero b v
  map_add' := W_add b v

theorem W_sub (b : Bool) (v : C2) (f g : Scalar) : W b v (f-g)=W b v f-W b v g := (Wadd b v).map_sub f g
theorem W_neg (b : Bool) (v : C2) (f : Scalar) : W b v (-f)= -W b v f := (Wadd b v).map_neg f
theorem W_sum {ι : Type*} [Fintype ι] (b : Bool) (v : C2) (f : ι → Scalar) :
    W b v (∑ i, f i)=∑ i, W b v (f i) := map_sum (Wadd b v) f _

theorem cj_add (f g : Scalar) : cj (f+g)=cj f+cj g := cj.map_add _ _
theorem cj_mul (f g : Scalar) : cj (f*g)=cj f*cj g := cj.map_mul _ _
theorem cj_neg (f : Scalar) : cj (-f)= -cj f := cj.map_neg _
theorem cj_sub (f g : Scalar) : cj (f-g)=cj f-cj g := cj.map_sub _ _
theorem cj_zero : cj 0=0 := cj.map_zero

theorem W_cj (b : Bool) (v : C2) (f : Scalar) : W b v (cj f)=cj (W (!b) v f) := by
  have hh : star (1/2 : ℂ)=1/2 := by norm_num
  have hi : star (sign (!b))=sign b := by cases b <;> simp [sign]
  simp only [W,dir_cj,cj_mul,cj_add,cj_C,hh,hi]

theorem W_comm (a b : Bool) (v u : C2) (f : Scalar) :
    W a v (W b u f)=W b u (W a v f) := by
  simp only [W,dir_mul,dir_C,dir_add,zero_mul,zero_add]
  rw [dir_comm v u,dir_comm v (Complex.I • u),dir_comm (Complex.I • v) u,dir_comm (Complex.I • v) (Complex.I • u)]
  ring

def axis (i : Fin 2) : C2 := if i=0 then (1,0) else (0,1)
abbrev Z (i : Fin 2) := W false (axis i)
abbrev B (i : Fin 2) := W true (axis i)

end Ricci5.Kummer.Wirtinger
