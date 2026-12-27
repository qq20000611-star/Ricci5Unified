import Ricci5.KummerSchauderPatch

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Two intersecting coordinate hyperplanes in the Euclidean cover stay
away from every half-period. They connect a point to its negative, which
precludes any nonzero odd, locally constant field there. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer
open EHMaximum.RealChart

def Remote (x : R) : Prop :=
  ∀ b : Tip, gateRadius ≤ radius b (quotientPoint (wrap x)) ∧
    coreRadius^2 ≤ denominator b (quotientPoint (wrap x))

private theorem quarter_norm {r : ℝ} (hr : r = 1/4 ∨ r = -(1/4)) (b : Tip) (i : Fin 4) :
    1/4 ≤ ‖halfPeriod b i + (r : UnitAddCircle)‖ := by
  have half : halfPeriod b i + halfPeriod b i = 0 := by
    change (halfPeriod b + halfPeriod b) i = 0
    rw [← map_add,tip_double,map_zero]
    rfl
  have dbl : ‖(r : UnitAddCircle) + (r : UnitAddCircle)‖ = 1/2 := by
    rw [← AddCircle.coe_add]
    rcases hr with rfl | rfl
    · rw [show (1:ℝ)/4 + 1/4 = 1/2 by norm_num]
      simpa using AddCircle.norm_half_period_eq (1:ℝ)
    · rw [show -((1:ℝ)/4) + -(1/4) = -(1/2) by norm_num,AddCircle.coe_neg,norm_neg]
      simpa using AddCircle.norm_half_period_eq (1:ℝ)
  have h := norm_add_le (halfPeriod b i + (r : UnitAddCircle))
    (halfPeriod b i + (r : UnitAddCircle))
  rw [add_add_add_comm,half,zero_add,dbl] at h
  linarith

private theorem remote_of_quarter {x : R} (i : Fin 4) (hi : x i = 1/4 ∨ x i = -(1/4)) :
    Remote (toBasis.symm x) := by
  intro b
  have h : 1/4 ≤ ‖halfPeriod b + basisWrap x‖ :=
    (quarter_norm hi b i).trans (norm_le_pi_norm (halfPeriod b + basisWrap x) i)
  rw [wrap_onto_basis]
  change gateRadius ≤ ‖halfPeriod b + basisWrap x‖ ∧ coreRadius^2 ≤ denomAt (halfPeriod b + basisWrap x)
  refine ⟨gate_le_quarter.trans h,?_⟩
  unfold denomAt
  linarith [show coreRadius^2 ≤ (1/16 : ℝ)^2 from pow_le_pow_left₀ coreRadius_pos.le coreRadius_le 2, Hopf.mass_nonneg (centered (halfPeriod b + basisWrap x)),
    le_max_right (0:ℝ) (‖halfPeriod b + basisWrap x‖ - 1/8)]

private theorem plane_preconnected (i : Fin 4) (r : ℝ) :
    IsPreconnected {x : R | x i = r} := by
  apply Convex.isPreconnected
  intro x hx y hy a b _ _ hab
  change x i = r at hx
  change y i = r at hy
  change a * x i + b * y i = r
  rw [hx,hy,← add_mul,hab,one_mul]

theorem remote_path :
    ∃ (S : Set R) (x : R), IsPreconnected S ∧ x ∈ S ∧ -x ∈ S ∧ ∀ z ∈ S, Remote z := by
  let v : R := fun i => if i = 0 then 1/4 else -(1/4)
  have hc := IsPreconnected.union v (show v ∈ {z : R | z 0 = 1/4} by simp [v])
    (show v ∈ {z : R | z 1 = -(1/4)} by simp [v])
    (plane_preconnected _ _) (plane_preconnected _ _)
  let x : R := fun _ => 1/4
  refine ⟨_, toBasis.symm x, hc.image toBasis.symm toBasis.symm.continuous.continuousOn,
    ⟨x,Or.inl rfl,rfl⟩, ⟨-x,Or.inr rfl,map_neg _ _⟩,?_⟩
  rintro _ ⟨z,h|h,rfl⟩
  · exact remote_of_quarter 0 (Or.inl h)
  · exact remote_of_quarter 1 (Or.inr h)

theorem remote_zero (u : R → R) (odd : ∀ x, Remote x → u (-x) = -u x)
    (loc : ∀ x, Remote x → ∀ᶠ z in 𝓝 x, u z = u x) : ∃ x, Remote x ∧ u x = 0 := by
  obtain ⟨S,x,hs,hx,hn,remote⟩ := remote_path
  have eq : u (-x) = u x := hs.induction₂ (fun y z => u z = u y)
    (fun y hy => (loc y (remote y hy)).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ a b => b.trans a) (fun _ _ _ _ a => a.symm) hx hn
  rw [odd x (remote x hx)] at eq
  refine ⟨x,remote x hx,?_⟩
  funext i
  have e : -(u x i) = u x i := congrFun eq i
  change u x i = 0
  linarith

end Ricci5.Kummer
