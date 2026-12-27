import Ricci5.KummerTwistedProfile

/-! # Exact moving coefficients on the subset where the outer cutoff is one -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Twisted

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame
open ALE (Spin)
open Mark Collar
variable [FlatShape] {x y : E} {t r a b S T α η : ℝ} {q w : C2} {v u : Spin} {z : Y}

variable {p : Rotation} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : V → Rotation} {c : V → ℝ} {A B : V → C2} {l : V}

open ProductAtlas
open BaseMetric (stack lateral)
open Horizon (State packet pair)
open Outside (Above ρ)
open AtlasHeat Parametrix Cylinder Upgrade
variable {b₀ : Tip} {m : E}

theorem local_jet (s : Fits S) (k : Band v) (e : 0 < r) (m : 0 < a)
    (g : Above x b₀ (r • q)) (d : 0 < ρ (x + r • z.2))
    (l : flatNorm (r • (q+lateral z.2)) < S)
    (b : flatNorm (r • (q+lateral z.2)) < coreRadius^2) (t : ℝ) :
    packet s (a^2 • v) t r x z = pair (shape ((v,r^2/a),a/r,q)) z.2 := by
  apply Horizon.packet_of s (k.rescale (sq_pos_of_pos m)) d
  have f : Continuous (fun y => flatNorm (r • (q+lateral y))) := by
    unfold flatNorm lateral; fun_prop
  have p : Continuous (fun y : E => ρ (x+r • y)) :=
    Outer.physical.radius.cont.comp (by fun_prop)
  filter_upwards [(f.tendsto z.2).eventually (gt_mem_nhds l),
    (f.tendsto z.2).eventually (gt_mem_nhds b),(p.tendsto z.2).eventually (lt_mem_nhds d)]
    with y i j n
  have u := g.add (r • y)
  rw [Horizon.displace] at u
  obtain ⟨_,w⟩ := u.stem n j
  rw [w.metric s (k.rescale (sq_pos_of_pos m)),shell_eq k m e s.pos (le_of_lt i)]
  rfl

theorem packet_actual (s : Fits S) (k : Band v) (e : 0 < r) (m : 0 < a)
    (g : Above x b₀ (r • q)) (d : 0 < ρ (x + r • z.2))
    (l : flatNorm (r • (q+lateral z.2)) < S)
    (b : flatNorm (r • (q+lateral z.2)) < coreRadius^2) (t : ℝ) :
    packet s v t r x z = pair (shape (((a^2)⁻¹ • v,r^2/a),a/r,q)) z.2 := by
  have h := local_jet s (k.rescale (inv_pos.mpr (sq_pos_of_pos m))) e m g d l b t
  rw [smul_inv_smul₀ (sq_pos_of_pos m).ne'] at h
  exact h

end Ricci5.Twisted
