import Ricci5.KummerB4Mesh

/-! # Hölder estimates across a cutoff with no continuation of the uncut field -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I J E : Type*}
namespace Mesh
variable {g q : Mesh I J} {W : Scale → ℝ} {D : ℝ} {φ : J → ℝ}

def Retains (g q : Mesh I J) (φ : J → ℝ) : Prop :=
  q.d = g.d ∧ q.p = g.p ∧ ∀ i, φ (g.point i) ≠ 0 → q.point i = g.point i

theorem Retains.same (g : Mesh I J) (φ : J → ℝ) : g.Retains g φ :=
  ⟨rfl,rfl,fun _ _ => rfl⟩

theorem Retains.medium (r : g.Retains q φ) (h : g.Medium D) : q.Medium D :=
  ⟨h.1, by rw [r.2.1]; exact h.2⟩

def duplicate (g : Mesh I J) (b : Bool) : Mesh I J :=
  ⟨g.d,fun i => g.point (i.1,b),g.p⟩

theorem Retains.endpoint (b : Bool) (h : ∀ i, φ (g.point (i,!b)) = 0) :
    g.Retains (g.duplicate b) φ := by
  refine ⟨rfl,rfl,?_⟩
  rintro ⟨i,e⟩ he
  cases e <;> cases b <;> first | rfl | exact False.elim (he (h i))

/-- On a mixed pair the uncut field is sampled twice at the active
    endpoint. The difference across the interface is carried by φ. -/
theorem Retains.bound [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : J → E} (r : g.Retains q φ) (v : H g.d 1 (φ ∘ g.point)) (h : q.Bound W F) :
    g.Bound W (fun j => φ j • F j) := by
  unfold Bound at h
  rw [r.1,r.2.1] at h
  have w := v.smul h
  rw [one_mul] at w
  refine w.congr fun i => ?_
  simp only [Function.comp_apply]
  by_cases a : φ (g.point i) = 0
  · rw [a,zero_smul,zero_smul]
  rw [r.2.2 i a]

end Mesh

end Ricci5.Kummer.Residual
