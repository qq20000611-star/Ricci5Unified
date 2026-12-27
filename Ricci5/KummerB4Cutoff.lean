import Ricci5.KummerB4Degrees

/-! # Space-time product rule in the scaled chart -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]  {m l s : I → ℝ}

abbrev Cutoff (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ℝ × Dual V × Form V × ℝ
namespace Cutoff
variable (c : Cutoff (Space X)) (f : ChangeField X)
open ContinuousLinearMap

def d : Tri (Space X) ℝ :=
  slot3 i x y => c.1*f.1.d i x y + c.2.1 i*f.1.val x y

def dd : Quad (Space X) ℝ :=
  slot4 i j x y => c.1*f.1.dd i j x y + c.2.1 i*f.1.d j x y +
      c.2.1 j*f.1.d i x y + c.2.2.1 i j*f.1.val x y

def apply : ChangeField X :=
  ((c.1 • f.1.val,c.d f,c.dd f), c.1 • f.2 + c.2.2.2 • f.1.val)

def full : Cutoff (Space X) := (1,0,0,0)

theorem full_apply : apply full f = f := by
  apply Prod.ext
  · apply jet_ext <;> intros <;> simp [Jet.val, Jet.d, Jet.dd, apply, full, d, dd]
  · simp [apply,full]

theorem time_value : (c.apply f).2 = c.1 • f.2+c.2.2.2 • f.1.val := rfl

theorem zero_apply : apply 0 f = 0 := by
  apply Prod.ext
  · apply jet_ext <;> intros <;> simp [Jet.val, Jet.d, Jet.dd, apply, d, dd]
  · simp [apply]

theorem degree : Homogeneous 1 (apply (X:=X)) where
  scale c f s := by
    rw [pow_one]
    apply Prod.ext
    · apply jet_ext <;> intros <;>
        simp [apply,d,dd,Jet.val,Jet.d,Jet.dd] <;> ring
    · simp [apply,Jet.val,smul_add,smul_comm s]
  smooth := by
    unfold apply
    apply ContDiff.prodMk
    · apply ContDiff.prodMk
      · fun_prop
      apply ContDiff.prodMk
      · repeat' (apply contDiff_clm_apply_iff.mpr; intro)
        simp only [d,bundle3_apply]; fun_prop
      repeat' (apply contDiff_clm_apply_iff.mpr; intro)
      simp only [dd,bundle4_apply]; fun_prop
    fun_prop

theorem bound {κ : Points I → Cutoff (Space X)} {w : I → ℝ} {f : Points I → ChangeField X}
    {δ : Grid I} (g : H δ 1 κ) (h : H δ w f) : H δ w (fun i => (κ i).apply (f i)) := by
  simpa only [pow_one] using (degree (X:=X)).bound g h

end Cutoff

end Ricci5.Kummer.Residual
