import Ricci5.KummerA3FlatWindow

/-! # Selection of the two flat comparison models from the scaled radii -/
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
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {g : Flat.Lift (u.probes m x) E W s.σ}

theorem neck_comparison (hm : Tendsto m atTop atTop) (hk : 0 ≤ k) (hb : 0 ≤ B)
    (bound : u.UnitBound B) (cost : k*B*s.weightCost 4 ≤ g.C)
    (point : Tendsto (fun n => mass (g.points n)) atTop (𝓝 1))
    (windows : ∀ R : ℝ, 2 ≤ R → PhysicalWindows g k R false) :
    Flat.Comparison (u.probes m x) s.σ false := by
  let l : Flat.Lift (u.probes m x) E W s.σ := { g with m := 1/2, away := by norm_num }
  refine .chart l (show l.Neck from ⟨2,show (1:ℝ)/2 ≤ 2 by norm_num,?_,?_⟩)
  · exact point.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2<1) (by norm_num : (1:ℝ)<2))
  exact fun R hR => (windows R hR).control hm hk hb bound cost

theorem edge_comparison (hm : Tendsto m atTop atTop) (hk : 0 ≤ k) (hb : 0 ≤ B)
    (bound : u.UnitBound B) (cost : k*B*s.weightCost 4 ≤ g.C)
    {ρ : ℝ} (hρ : 0 < ρ) (outer : Tendsto (fun n => a.outer (m n) (x n)) atTop (𝓝 ρ))
    (point : Tendsto (fun n => mass (g.points n) - (a.outer (m n) (x n))^2) atTop (𝓝 0))
    (inside : ∀ᶠ n in atTop, mass (g.points n) ≤ 1)
    (windows : PhysicalWindows g k 1 true) :
    Flat.Comparison (u.probes m x) s.σ true := by
  have lim : Tendsto (fun n => mass (g.points n)) atTop (𝓝 (ρ^2)) := by
    simpa only [Pi.add_apply,sub_add_cancel,zero_add] using! point.add (outer.pow 2)
  have le := le_of_tendsto lim inside
  let l : Flat.Lift (u.probes m x) E W s.σ := { g with m := ρ^2/2, away := by positivity }
  have h := half_lt_self (show 0 < ρ^2 by positivity)
  refine .chart l (show l.Edge from ⟨h.le.trans le,?_,windows.control hm hk hb bound cost⟩)
  filter_upwards [lim.eventually (lt_mem_nhds h),inside] with n hn h'
  exact ⟨hn.le,h'⟩

end Cylinders

end Ricci5.Kummer.MovingCap
