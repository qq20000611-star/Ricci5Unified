import Ricci5.KummerA3FlatWeight

/-! # From physical unit estimates to the comparison principle on clipped boxes -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
namespace Cylinders
variable {A P X Y Z : ℕ → Type*} {s : Scales A} {a : Sites s P}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
  [∀ n, NormedAddCommGroup (Z n)] [∀ n, NormedSpace ℝ (Z n)]
  {p : ∀ n, Problem (X n) (Y n) (Z n)} {K C B k : ℝ}
variable {u : Cylinders a p K} {m : ℕ → ℕ} {x : ∀ n, P (m n)}
open Hopf FlatCone FlatHeat
variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {g : Flat.Lift (u.probes m x) E W s.σ}

/-- All regularity, convergence, initial data and upper face information
    used on a compact annulus. No model decay bound is an input. -/
def Annulus (g : Flat.Lift (u.probes m x) E W s.σ) (k C : ℝ) (n : ℕ)
    (s₀ Z₀ r R δ L : ℝ) (edge : Bool) : Prop :=
  (∀ t ∈ Icc s₀ 0, ∀ z ∈ Icc (-Z₀) Z₀, ∀ y, mass y ∈ Icc r R →
    u.flat_read m x g k C n t z y) ∧
  ∀ v : Ball X (m n), ContinuousOn (g.field n v) (box s₀ 0 Z₀ r R) ∧
    (∀ t ∈ Ioc s₀ 0, ∀ z ∈ Ioo (-Z₀) Z₀, ∀ y, mass y ∈ Ioo r R →
      ‖g.model - g.op n (t,z,y)‖ ≤ δ ∧ ‖g.jet n v (t,z,y)‖ ≤ L ∧
      ‖g.op n (t,z,y) (g.jet n v (t,z,y))‖ ≤ L * (u.probes m x).Y n v ∧
      ∀ l : E →L[ℝ] ℝ, RegularAt (l ∘ g.field n v) t z y ∧
        operator g.c (l ∘ g.field n v) t z y = l (g.model (g.jet n v (t,z,y)))) ∧
    (edge = true → ∀ t ∈ Icc s₀ 0, ∀ z ∈ Icc (-Z₀) Z₀, ∀ y, mass y = R →
      ‖g.field n v (t,z,y)‖ ≤ δ)

def PhysicalWindows (g : Flat.Lift (u.probes m x) E W s.σ)
    (k R : ℝ) (edge : Bool) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ r, 0 < r → r ≤ R → ∀ Z₀, 0 < Z₀ →
    ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∃ s₀ ∈ Icc (-h) 0, Annulus g k C n s₀ Z₀ r R δ L edge ∧
        (s₀ = -h ∨ ∀ v, ∀ z ∈ Icc (-Z₀) Z₀, ∀ y,
          mass y ∈ Icc r R → g.field n v (s₀,z,y) = 0)

theorem PhysicalWindows.control {R : ℝ} {edge : Bool} (h : PhysicalWindows g k R edge)
    (hm : Tendsto m atTop atTop) (hk : 0 ≤ k) (hb : 0 ≤ B)
    (bound : u.UnitBound B) (cost : k*B*s.weightCost 4 ≤ g.C) :
    g.Control R (if edge then 0 else g.C * R ^ (-s.σ/2)) := by
  intro T hT r hr hR Z₀ hz
  obtain ⟨D,L,hD,hL,p⟩ := h T hT r hr hR Z₀ hz
  refine ⟨L,hL,fun δ hd => ?_⟩
  filter_upwards [p δ hd,flat_weight hm hD hk hb bound cost] with n hn growth
  obtain ⟨s₀,hs,⟨read,data⟩,face⟩ := hn
  have bd (t) (ht : t ∈ Icc s₀ 0) (z) (hZ : z ∈ Icc (-Z₀) Z₀) (y) (hy : mass y ∈ Icc r R) :=
    growth t z y (hr.trans_le hy.1) (read t ht z hZ y hy)
  refine ⟨s₀,hs,fun v => ?_,face⟩
  obtain ⟨con,eq,dir⟩ := data v
  refine ⟨con,eq,fun t ht z hZ y hy => bd t ht z hZ y hy v,?_⟩
  intro t ht z hZ y hy
  split
  · simpa only [zero_add] using dir ‹edge = true› t ht z hZ y hy
  have e := bd t ht z hZ y (hy.symm ▸ (right_mem_Icc.mpr hR)) v
  rw [hy] at e
  exact e.trans (le_add_of_nonneg_right hd.le)

end Cylinders

end Ricci5.Kummer.MovingCap
