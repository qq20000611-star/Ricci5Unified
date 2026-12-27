import Ricci5.KummerPondSupply

/-! # Existence of simultaneous truncations arbitrarily close to the open endpoint -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Pond

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open Outside (ρ component project duration Above)
open Microscope (atTime angle Focus Grid)
open Kummer.EHBolt Kummer.Forms
open BaseMetric (lateral height)
open Convey (Expanded Zone)
variable [FlatShape] {L : Setup} {c M l T : ℝ} {a : Stage L} {z : Y}
    {P : FiveManifold} {t r u : ℝ} {x : E} {j : J} {U V F : Tensor}

def Prepared (L : Setup) (l : ℝ) :=
  ∀ᶠ T in 𝓝[<] (duration L), ∀ H ∈ L.ball l,
    ∃ a : Stage L, a.l = l ∧ a.T = T ∧ a.H = H

theorem prepared (L : Setup) : ∀ᶠ l in 𝓝[>] 0, Prepared L l := by
  filter_upwards [stages L] with l h
  have v := Outside.duration_pos L
  have d : duration L * (3/4) < duration L := by linarith
  filter_upwards [Ioo_mem_nhdsLT d] with T m
  exact h T ⟨by linarith [m.1],show L.b+T < L.p.T from add_lt_of_lt_sub_left m.2⟩ m.1.le

theorem Prepared.stage (q : Prepared L l) (t₀ : t < duration L) :
    ∃ a : Stage L, a.l = l ∧ t < a.T := by
  obtain ⟨T,x,y⟩ := (q.and (Ioo_mem_nhdsLT t₀)).exists
  obtain ⟨a,z,w,_⟩ := x 0 (L.zero_ball l)
  exact ⟨a,z,w.symm ▸ y.1⟩

theorem Prepared.phase (q : Prepared L l) (h : l < r)
    {H : Setup.Triple} (d : H ∈ L.ball l) :
    ∀ᶠ T in 𝓝[<] (duration L), ∃ a : Stage L, a.l = l ∧ a.T = T ∧ a.H = H ∧ a.size ≤ r := by
  have b : Tendsto (fun T => l + Real.sqrt (duration L - T))
      (𝓝[<] (duration L)) (𝓝 l) := by
    have e := (continuous_const.add (continuous_const.sub continuous_id).sqrt :
      Continuous (fun T => l + Real.sqrt (duration L - T)))
    simpa only [Pi.add_apply,sub_self,Real.sqrt_zero,add_zero] using! (e.continuousWithinAt (x:=duration L) (s:=Iio (duration L))).tendsto
  filter_upwards [q,b.eventually (ge_mem_nhds h)] with T g v
  obtain ⟨a,y,z,k⟩ := g H d
  exact ⟨a,y,z,k,by rw [Stage.size,Stage.last,y,z]; exact v⟩

end Ricci5.Pond
