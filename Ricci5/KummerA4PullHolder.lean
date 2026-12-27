import Ricci5.KummerA4Symmetry

/-! # Global Hölder control after the change of variables -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Anchor

variable {p : Params} {B G A : Fn} {z c s t x y h M K r : ℝ} {u v : Point} {b χ : ℝ → ℝ}

namespace Aligned

variable {φ : Motion}

theorem D (a : Aligned p A B G M r φ) : Holder p φ.D :=
  (Holder.const p 1).add ((Holder.spacelike p (contDiff_infty_iff_deriv.mp a.cut.smooth).2
    (per_deriv a.cut.periodic)).mul (a.path.offset a.drift))

theorem DD (a : Aligned p A B G M r φ) : Holder p φ.DD :=
  (Holder.spacelike p (contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp a.cut.smooth).2).2 (per_deriv (per_deriv a.cut.periodic))).mul
      (a.path.offset a.drift)

theorem velocity (a : Aligned p A B G M r φ) : Holder p (φ.velocity B) :=
  (Holder.spacelike p a.cut.smooth a.cut.periodic).mul (a.path.speed a.drift)

theorem comp (a : Aligned p A B G M r φ) {f : Fn} (i : Holder p f) :
    Holder p (f ∘ φ.map) := by
  obtain ⟨N,j,g⟩ := a.velocity
  have m : Bdd p.strip φ.D 2 := by
    intro u l
    rw [abs_of_pos (a.orient u l)]
    linarith [(abs_le.mp (a.jac u l)).2]
  apply i.comp (F:=φ.map) (fun _ l => l) (by positivity : 0 < 3+N)
  intro u k v y h d q o
  have l := (rect_strip p).time k y (φ.temporal a.path) g.sup
  have w := (rect_strip p).space k y (fun t _ => φ.spatial a.cut t) m
  have f := o.time.trans (by nlinarith : h^2 ≤ h)
  simp only [distP,Motion.map]
  linarith [o.space,mul_le_mul_of_nonneg_left f j,Real.sqrt_le_iff.mpr ⟨d.le,o.time⟩,
    abs_sub_le (φ.pos v) (φ.pos (u.1,v.2)) (φ.pos u)]

theorem top (a : Aligned p A B G M r φ) (i : Holder p A) : Holder p (φ.top A) := by
  have k := a.D.inv (fun _ => a.half)
  have h : φ.top A = (A ∘ φ.map) * (φ.D⁻¹*φ.D⁻¹) := by
    ext; simp [Motion.top,div_eq_mul_inv,sq]
  rw [h]
  exact (a.comp i).mul (k.mul k)

theorem transformed_drift (a : Aligned p A B G M r φ) (i : Holder p A) :
    Holder p (φ.drift A B) := by
  have k := a.D.inv (fun _ => a.half)
  have h : φ.drift A B =
      ((B ∘ φ.map) + φ.velocity B) * φ.D⁻¹ -
      ((A ∘ φ.map) * φ.DD) * ((φ.D⁻¹*φ.D⁻¹)*φ.D⁻¹) := by
    ext; simp [Motion.drift,div_eq_mul_inv,pow_succ,mul_assoc]
  rw [h]
  exact (((a.comp a.drift.holder).add a.velocity).mul k).sub
    (((a.comp i).mul a.DD).mul ((k.mul k).mul k))

end Aligned

end Anchor

end Ricci5.Kummer.Terminal
