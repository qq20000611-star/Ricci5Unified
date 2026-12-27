import Ricci5.KummerCollarSwap

/-! # Compatibility of both slots on affine chart overlaps -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

variable [FlatShape]

open Kummer.EHBolt
variable {i d : Bool}

theorem interchange (S : ℝ) (h : Band v) (d : Bool) (k : p.1 ≠ 0) :
    (∀ i j, cap S (!d) v (affineChange p) (fderiv ℂ affineChange p i) (fderiv ℂ affineChange p j)
      = cap S d v p i j) ∧ (∀ w, capShift S (!d) v (affineChange p) w =
        fderiv ℂ affineChange p (capShift S d v p w)) := by
  by_cases r : p.2 = 0
  · have u : (affineChange p).2 = 0 := by simp [affineChange,r]
    simp only [cap,capShift,ite_eq_left r,ite_eq_left u]
    exact ⟨switch_affine v k,switch k d v⟩
  let x := capLift d p.2 p
  have n : lead d x ≠ 0 := base_lead d r
  have g : encodeFlat d x = p := encode_capLift_center d r
  have j : (encodeFlat d x).1 ≠ 0 := by rwa [g]
  have e := match_of S h n g
  have f := match_of S h (lead_other j) ((encode_swap n j).trans (congrArg _ g))
  have z (a : C2) := swap_d n j a
  simp only [g] at z
  constructor
  · intro i l
    obtain ⟨i,rfl⟩ := onto n i
    obtain ⟨l,rfl⟩ := onto n l
    rw [←z,←z,f.tensor,e.tensor]
  intro w
  rw [f.velocity,e.velocity,z]

theorem cap_change (S : ℝ) (h : Band v) (d i : Bool) (k : d ≠ i → p.1 ≠ 0) :
    (∀ x y, cap S i v (capChange d i p) (fderiv ℂ (capChange d i) p x)
        (fderiv ℂ (capChange d i) p y) = cap S d v p x y) ∧
    (∀ w, capShift S i v (capChange d i p) w = fderiv ℂ (capChange d i) p (capShift S d v p w)) := by
  by_cases m : d = i
  · subst i
    have l : capChange d d = id := by funext y; simp [capChange]
    simp [l]
  have l : capChange d i = affineChange := by funext y; simp [capChange,m]
  rw [l]
  have u : i = !d := by cases i <;> cases d <;> simp_all
  rw [u]; exact interchange S h d (k m)

end Ricci5.Collar
