import Ricci5.KummerCollarBackground

/-! # Exact equality in the inner and outer regions -/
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

theorem flat (s : 0 < S) (d : 2*S ≤ flatNorm x) (v : Spin) :
    metric S v x = euclid ∧ liftMap S v x = 0 := by
  have e : fraction S x = 0 := Radial.cutoff_outer ((le_div_iff₀ s).mpr d)
  simp [metric,liftMap,e]
  apply ContinuousLinearMap.ext
  intro i
  exact zero_smul ℝ (_ : C2)

theorem full (s : 0 < S) (d : flatNorm x ≤ S) (v : Spin) :
    metric S v x = leaf v (guide v) x ∧
    liftMap S v x = shift v (guide v) (fderiv ℝ guide v) x := by
  have e : fraction S x = 1 := Radial.cutoff_inner ((div_le_one s).mpr d)
  simp [metric,liftMap,e]

theorem still (h : Band v) (s : 0 < S) (d : flatNorm x ≤ S)
    (e : flatNorm x < 64 * scale v) :
    metric S v x = cone (magnitude v) x ∧
    ∀ w, liftMap S v x w = -ALE.coverShift (magnitude v) (spin v w) x := by
  rw [←guide_area h] at e
  have a := guide_band h
  obtain ⟨l,r⟩ := a.inner e
  rw [(full s d v).1,(full s d v).2]
  constructor
  · apply ContinuousLinearMap.ext
    intro i
    apply ContinuousLinearMap.ext
    intro j
    rw [leaf_apply,r.fderiv_eq,fderiv_id,r.eq_of_nhds]
    rfl
  intro w
  change horizontalField _ _ _ _ _ = _
  rw [horizontalField,r.eq_of_nhds,id_eq,a.arm_inner e,l.fderiv_eq,fderiv_id,zero_sub]
  rfl

end Ricci5.Collar
