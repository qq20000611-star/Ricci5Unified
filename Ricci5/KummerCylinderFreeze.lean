import Ricci5.KummerCylinderProduct

/-! # A coefficient converging at the center times a bounded top derivative tending to zero -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

theorem freeze (p : Controlled l T α f z) (q : Controlled l T α g z)
    (b : Converges l T f 0 z) (r : Fades l T g z) :
    Decays l T α (fun n x => f n x * g n x) z := by
  refine ⟨r.mul p,fun ε e => ?_⟩
  obtain ⟨D,d,M,m,a⟩ := p
  obtain ⟨S,s,N,_,v⟩ := q
  obtain ⟨U,u,w⟩ := r
  obtain ⟨k,h,j,_⟩ := margin (m.trans (le_max_left M N)) e
  have t : ∀ᶠ i in joint l T z, |f i.1 i.2| ≤ k :=
    (Filter.Tendsto.abs b).eventually (ge_mem_nhds (by simpa using h))
  obtain ⟨A,i,W,y,low⟩ := Filter.mem_prod_iff.mp t
  let R := D ∩ S ∩ U ∩ W
  have l₁ : R ⊆ D := fun _ j => j.1.1.1
  have l₂ : R ⊆ S := fun _ j => j.1.1.2
  have l₃ : R ⊆ U := fun _ j => j.1.2
  refine ⟨R,inter_mem (inter_mem (inter_mem d s) u) y,?_⟩
  filter_upwards [i,a,v,w _ h] with n m₁ b₁ b₂ b₃
  have ac : Bdd R (f n) k := fun x d => low (show (n,x) ∈ A ×ˢ W from ⟨m₁,d.2⟩)
  refine (osc_mul h.le h.le ac (b₃.restrict l₃) ((b₁.2.restrict l₁).mono (le_max_left M N))
    ((b₂.2.restrict l₂).mono (le_max_right M N))).mono ?_
  rwa [add_comm]

theorem Fades.lim (p : Fades l T f z) : Converges l T f 0 z := by
  obtain ⟨D,d,h⟩ := p
  rw [Upgrade.Converges,Metric.tendsto_nhds]
  intro ε e
  filter_upwards [joint_fst.eventually (h _ (half_pos e)),joint_snd.eventually d] with i b m
  simpa [Function.uncurry,Real.dist_eq] using! (b _ m).trans_lt (half_lt_self e)

theorem Decays.of_local (p : Decays l T α f z) (h : Local T α F z) :
    Decays l T α (fun n y => F y * f n y) z :=
  p.mul (constant _ h)

end Ricci5.Cylinder
