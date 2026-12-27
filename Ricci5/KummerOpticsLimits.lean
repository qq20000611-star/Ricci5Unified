import Ricci5.KummerOpticsBatch

/-! # Operator, admissibility and the three true loads in the Schauder limit -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Kummer Kummer.Main Panel Reading CapLens ProductAtlas
open Stage (Scope Series)
open Kummer.CanonicalForm Kummer.CapMetric
open ALE (Spin)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {j : J} {n : ℕ}
    {U W : Tensor} {p : Ultrafilter ℕ} {B : ℕ → Stage L}
    {P : ∀ i, Probe (B i)} {C : ∀ i, Core (B i)}
    {A : ∀ i, RingAt (B i)} {e : 0 ≤ c+1}

variable (w : GroupData (L:=L) e p n) (a₀ : ∀ i, RingAt (w.index i))

omit [FlatShape] in
theorem nearby (m : z ∈ region b) : ∀ᶠ y in 𝓝[slab 1] z, ‖y.2‖ < 2 :=
  mem_nhdsWithin_of_mem_nhds (continuousAt_snd.norm.eventually (gt_mem_nhds (within m)))

theorem combine (w₁ : Batch (L:=L) e p n) (A₁ : ∀ i, RingAt (w₁.index i)) (m : z ∈ region b) (j : J)
    (f : Decays p 1 L.p.α (load w₁.toArchive A₁ w₁.F j) z)
    (u : Decays p 1 L.p.α (load w₁.toArchive A₁ (pulse w₁.toArchive) j) z)
    (v : Decays p 1 L.p.α (load w₁.toArchive A₁ (feedback w₁.toArchive) j) z) :
    Decays p 1 L.p.α (fun i => (sample w₁.toArchive A₁ i).law.act 1 (sample w₁.toArchive A₁ i).field j) z := by
  apply ((f.add u).add v).congr
  filter_upwards [joint_snd.eventually self_mem_nhdsWithin,joint_snd.eventually (nearby m)]
    with y a g
  rw [identity w₁ A₁ y.1 a g.le j]
  simp only [load,rhs,force_add,Pi.add_apply]

def bounded (b : Bool) :=
  ∀ z ∈ region b, ∀ j, Envelope p 1 L.p.α (Sample.read (sample w a₀) j) z

def negligible (b : Bool) (V : ℕ → Tensor) :=
  ∀ z ∈ region b, ∀ j, Decays p 1 L.p.α (load w a₀ V j) z

theorem limits (w₁ : Batch (L:=L) e p n) (A₁ : ∀ i, RingAt (w₁.index i)) (h : ∀ᶠ i in p, (sample w₁.toArchive A₁ i).initial = b)
    (a : bounded w₁.toArchive A₁ b) (f : negligible w₁.toArchive A₁ b w₁.F)
    (u : negligible w₁.toArchive A₁ b (pulse w₁.toArchive)) (v : negligible w₁.toArchive A₁ b (feedback w₁.toArchive)) :
    ∃ Q, Sample.Limits p L.p.α (sample w₁.toArchive A₁) b Q := by
  obtain ⟨Q,d⟩ := spectra A₁ w₁.small c
  exact ⟨Q,a,fun z m j => admissible L.p.holder h
      (Eventually.of_forall fun i => trace (w₁.reply i).zero (A₁ i)) m j (a z m j),
    fun _ m => d.control (within m),fun _ m => d.limit (within m),
    fun _ m => d.positive (within m),
    fun z m j => combine w₁ A₁ m j (f z m j) (u z m j) (v z m j)⟩

end Ricci5.Optics
