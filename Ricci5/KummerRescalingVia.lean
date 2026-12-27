import Ricci5.KummerRescalingRead

/-! # Recenter with an arbitrary convergent smooth spatial profile -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Rescaling

open Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix Cylinder Upgrade Optics
variable {I : Type*} {l : Filter I} {T α : ℝ} {x : E} {z : Y} {b : Bool}
variable {P V W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : I → E → V} {G : I → E → W} {v : V} {w : W} {d : I → V} {k : V → W}

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open Reading Panel CapLens
open BaseMetric (height lateral)
open Microscope (atTime angle)
open CapScale (dilate)
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {j : J} {p : Ultrafilter ℕ} {e : 0 ≤ c+1}
    {σ δ g₀ θ R : ℕ → ℝ} {a u r s t κ : ℝ} {q q' : C2} {H : ℕ → E → C2}
    {i₀ : Tip} {d₀ : Bool}

variable {W₀ : GroupData (L:=L) e p n}
variable (m : Anchor W₀ T σ δ θ g₀ z r)

variable {C : ∀ i, Core (W₀.index i)} {n₀ : ℕ} {y : Y}
    {Φ : ℕ → E → E} {A : Stage L} {U : Tensor}

def through (σ δ : ℕ → ℝ) (a₀ : ∀ i, RingAt (W₀.index i)) (Φ : ℕ → E → E) (i : ℕ) : Lens.Map :=
  ⟨offset (time W₀ i) (radius (a₀ i)) (pointTime (a₀ i)) (σ i),
    (δ i / radius (a₀ i))^2,Φ i⟩

theorem time_at (σ δ : ℕ → ℝ) (a₀ : ∀ i, RingAt (W₀.index i)) (Φ : ℕ → E → E) (i : ℕ) (y : Y) :
    atTime (Reading.start (time W₀ i) (radius (a₀ i)) (pointTime (a₀ i))) (radius (a₀ i))
        ((through σ δ a₀ Φ i).act y) = atTime (σ i) (δ i) y := by
  have k := (Optics.admits (a₀ i)).pos
  simp only [atTime,through,Lens.Map.act,Lens.Map.clock]
  rw [Optics.clock_eq k,offset,
    mul_div_cancel₀ _ (sq_pos_of_pos k).ne',add_sub_cancel]

theorem profile_read (a₀ : ∀ i, RingAt (W₀.index i)) (e : 0 < T) (k : Timed p T (time W₀) σ δ z)
    (h : ∀ᶠ i in p, pointTime (a₀ i) = atTime (σ i) (δ i) z)
    (v : Tendsto (fun i => δ i / radius (a₀ i)) p (𝓝 r)) (f : Profile p z.2 Φ 0)
    (b : Bool) (j : J) :
    Good p T L.p.α z b (Lens.via (through σ δ a₀ Φ) (values W₀ a₀ b j)) := by
  generalize eq : (0 : E) = x at f
  cases f with
  | mk φ d m => exact recenter W₀ a₀ k e h v d m eq.symm b j

theorem chart_entry (g : Tendsto R p (𝓝 0)) (h : Profile p z.2 H q) (T : ℝ) :
    ∀ᶠ y in joint p T z, dilate (R y.1) (H y.1 y.2.2) ∈ affineDomain := by
  have d := ((g.comp (joint_fst (T:=T) (z:=z))).pow 2).mul
    (radiusSq_continuous.continuousAt.tendsto.comp (h.jointly T))
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at d
  filter_upwards [d.eventually (gt_mem_nhds (sq_pos_of_pos coreRadius_pos))] with y m
  change radiusSq _ < coreRadius^2
  rw [CapScale.dilate_radius]; exact m

end Ricci5.Rescaling
