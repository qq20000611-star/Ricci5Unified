import Ricci5.KummerA2Reproduces

/-! # The zero-initial rough solution, its correction and the removable residual field -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

structure TailResult (L : Cover) (T B a θ A : ℝ) (c : Parity)
    (H : Field) (U W : Tower) : Prop where
  heat : Forward L T U H
  global : Par T U 2 a A
  symmetry : Component L c U
  reconstruction : Reproduces L T B θ A c H U W
  corrected : Forward L T (U-W) (H-P W)
  scaled : ∀ z : Y, 0 < L.radius.ρ z.2 →
    Scaled (box T z (L.radius.ρ z.2 / 8)) (U-W) 2 a (3+θ) (L.radius.ρ z.2) A
  source : ∀ z : Y, 0 < L.radius.ρ z.2 →
    SourceScale (box T z (L.radius.ρ z.2 / 8)) (H-P W) (L.radius.ρ z.2) a θ A
  removable : ∀ z ∈ L.radius.axis, z ∈ slab T → Removable T (U-W) z

variable {L : Cover} {s : Collar} {T B a θ M C : ℝ} {c : Parity} {H : Field}

theorem Tail.result (f : Tail L.radius s T a θ M H) (h : Lift L T c H)
    (d : 0 < B) (k : T ≤ B^2) (j : Prices L.radius s B a θ C) :
    TailResult L T B a θ (C*M) c H (roughJet B (extend T H))
      (whitney L.radius B (extend T H)) := by
  have u := f.reproduces h d k j
  have q := f.rough.heat d k
  have g := rough_forward d k h f.rough
  have r := f.weighted
  have v := mul_le_mul_of_nonneg_right j.rough f.nn
  rw [mul_assoc] at v
  refine ⟨g,⟨q.jets,whole_mono q.estimates v⟩,h.heat d f.rough.data,u,
    g.correction u.component (fun x => u.past (0,x) le_rfl []) u.regular,
    ?_,?_,fun _ x t => r.removable d k x t⟩
  · intro z p
    apply scaled_mono (r.annular d k z p) p
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right j.scaled f.nn
  intro z p
  have b := r.reducedScale d k (small_patch L.radius T z p)
  have l := b.mono p (show reducedCost B θ*(exteriorCost L.radius s a θ*M) ≤ C*M by
    rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right j.corrected f.nn)
  have eq (y : Y) (x : y ∈ slab T) :
      (H-P (whitney L.radius B (extend T H))) y = reduced L.radius B (extend T H) y := by
    rw [reduced,Pi.sub_apply,Pi.sub_apply,ext_eq _ x]
  constructor
  · intro y x
    rw [eq y x.1]
    exact l.sup y x
  intro y x w v b p q
  rw [eq y x.1,eq w v.1]
  exact l.osc x v p q

end Ricci5.Kummer.AxisHeat
