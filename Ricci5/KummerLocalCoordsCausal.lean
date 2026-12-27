import Ricci5.KummerLocalCoordsScalar

/-! # Vanishing of all controlled jets before the source turns on -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.LocalCoords

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {b : Ix → Field} {r : ℝ} {φ : Ix → Field}

variable {u : Unit → Tower} {f : Unit → Field}

theorem Global.vanish (g : Global T α B q b)
    (h : Control T α M u) (e : Satisfies T (evolution T q b) f u)
    (d : t ∈ Icc 0 T) (a : ∀ z ∈ slab t, f () z = 0) :
    ∀ j, ∀ z ∈ slab t, u () [some j] z = 0 := by
  obtain ⟨_,_,p⟩ := (g.cut d).inverse
  obtain ⟨_,_,_,c⟩ := p (Source.zero t g.frac)
  have r : Satisfies t (evolution t q b) 0 u := by
    rintro ⟨⟩ z l
    rw [e _ _ (shrink d.2 l),a z l,evolution_eq q b u (shrink d.2 l),evolution_eq q b u l]
    rfl
  have w : Satisfies t (evolution t q b) 0 0 := by
    rintro ⟨⟩ z l
    rw [evolution_eq q b 0 l]
    simp [P,expression]
  intro j z l
  exact (c ((h.toPrefix zero_lt_one).2 t d) r () [some j] (by simp [cost]) l).trans
    (c (Control.zero t α) w () [some j] (by simp [cost]) l).symm

theorem Global.gradient (g : Global T α B q b) (h : Control T α M u)
    (e : Satisfies T (evolution T q b) f u)
    (m : z ∈ slab T) (d : t ∈ Icc 0 T) (a : ∀ z ∈ slab t, f () z = 0)
    (p : 0 < r) (s : |z.1-t| ≤ r^2) (j : Ix) :
    |ds j (u () []) z| ≤ M*r^(1+α) := by
  have k : (t,z.2) ∈ slab T := d
  have v : Near (t,z.2) z r := ⟨by simp only [sub_self,norm_zero]; exact p.le,s⟩
  have w := (h.par ()).estimates.time [some j] (by simp [cost]) k m p v rfl
  rw [g.vanish h e d a j (t,z.2) (show t ∈ Icc 0 t from ⟨d.1,le_rfl⟩),sub_zero] at w
  rwa [Tower.ds_eq g.frac (h.par ()) h.nn j (by decide) m]

end Ricci5.LocalCoords
