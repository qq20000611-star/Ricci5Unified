import Ricci5.KummerA5Maximum
import Ricci5.KummerA5Global

/-! # Uniqueness of the entire jet from the initial trace and source -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {p : Params} {f g : Fn} {U V : Jet}

theorem periodic.add (a : periodic p f) (b : periodic p g) : periodic p (f+g) :=
  fun t s x => by simp only [Pi.add_apply,a t s x,b t s x]
theorem periodic.sub (a : periodic p f) (b : periodic p g) : periodic p (f-g) :=
  fun t s x => by simp only [Pi.sub_apply,a t s x,b t s x]
theorem periodic.smul (a : periodic p f) (c : ℝ) : periodic p (c • f) :=
  fun t s x => by simp only [Pi.smul_apply,a t s x]

theorem heat_add (p : Params) (U V : Jet) : heat p (U+V) = heat p U + heat p V := by
  ext; simp only [heat,Pi.add_apply]; ring
theorem heat_sub (p : Params) (U V : Jet) : heat p (U-V) = heat p U - heat p V := by
  ext; simp only [heat,Pi.sub_apply]; ring
theorem heat_smul (p : Params) (U : Jet) (a : ℝ) : heat p (a • U) = a • heat p U := by
  ext; simp only [heat,Pi.smul_apply,smul_eq_mul]; ring

structure Forward (p : Params) (U : Jet) : Prop where
  deriv : Classical p U
  circ : periodic p (U .v)
  cont : ContinuousOn (U .v) p.strip

theorem Forward.add (h : Forward p U) (s : Forward p V) : Forward p (U+V) :=
  ⟨h.deriv.add s.deriv,h.circ.add s.circ,h.cont.add s.cont⟩
theorem Forward.sub (h : Forward p U) (s : Forward p V) : Forward p (U-V) :=
  ⟨h.deriv.sub s.deriv,h.circ.sub s.circ,h.cont.sub s.cont⟩
theorem Forward.smul (h : Forward p U) (a : ℝ) : Forward p (a • U) :=
  ⟨h.deriv.smul a,h.circ.smul a,h.cont.const_smul a⟩

theorem Forward.compare (h : Forward p U) (s : Forward p V)
    (i : ∀ x, U .v (p.t₀,x) ≤ V .v (p.t₀,x))
    (e : ∀ u ∈ p.strip, heat p U u ≤ heat p V u) :
    ∀ u ∈ p.strip, U .v u ≤ V .v u := by
  have a := h.sub s
  intro u x
  apply sub_nonpos.mp
  apply maximum a.deriv a.circ a.cont (fun v => sub_nonpos.mpr (i v)) _ x
  intro y l; rw [heat_sub,Pi.sub_apply]; exact sub_nonpos.mpr (e y l)

theorem Classical.equal (h : Classical p U) (s : Classical p V)
    (v : EqOn (U .v) (V .v) p.strip) : ∀ i, EqOn (U i) (V i) p.strip := by
  have z : EqOn (U .z) (V .z) p.strip := by
    rintro ⟨t,x⟩ j
    have k : (fun y => U .v (t,y)) = fun y => V .v (t,y) :=
      funext fun _ => v (show (t,_) ∈ p.strip from j)
    have a := h.space t j x
    rw [k] at a
    exact a.unique (s.space _ j _)
  intro i
  cases i with
  | v => exact v
  | z => exact z
  | zz =>
    rintro ⟨t,x⟩ j
    have k : (fun y => U .z (t,y)) = fun y => V .z (t,y) :=
      funext fun _ => z (show (t,_) ∈ p.strip from j)
    have a := h.second t j x
    rw [k] at a
    exact a.unique (s.second _ j _)
  | t =>
    rintro ⟨t,x⟩ j
    have a : HasDerivWithinAt (fun r => V .v (r,x)) (U .t (t,x)) p.I t :=
      (h.time _ _ j).congr (fun y l => (v (show (y,x) ∈ p.strip from l)).symm) (v j).symm
    exact (a.derivWithin (uniqueDiffOn_Icc p.span _ j)).symm.trans
      ((s.time _ _ j).derivWithin (uniqueDiffOn_Icc p.span _ j))

theorem Forward.unique (h : Forward p U) (s : Forward p V)
    (i : ∀ x, U .v (p.t₀,x) = V .v (p.t₀,x)) (e : EqOn (heat p U) (heat p V) p.strip) :
    ∀ j, EqOn (U j) (V j) p.strip :=
  h.deriv.equal s.deriv fun u x => le_antisymm
    (h.compare s (fun _ => (i _).le) (fun _ l => (e l).le) u x)
    (s.compare h (fun _ => (i _).ge) (fun _ l => (e l).ge) u x)

end Ricci5.Kummer.Terminal
