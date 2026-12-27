import Ricci5.KummerCoveringStage

/-! # Returning the radial estimate to the completed nonlinear solution -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room sample decode)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order Solution)
open Parcel (Run)
open Pencil (Stroke Sheet)
open AxialFamily (fits patch)
open BaseMetric (height lateral Good)
open Outside (Above project)
open Portal (Active)
open Flux (moment spot center)
variable [FlatShape] {L : Setup} {a : Stage L} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}
    {A₀ A₁ : Site} {P : FiveManifold} {b : Tip} {d : Bool} {q : C2} {v : Spin}

def Uniform (a : Stage L) :=
  ∀ U ∈ Pond.states L order a.l (Safety.budget a.l), ∀ q : RingAt a, satisfied q U


open Epoch (stop region line)
variable (s₀ : Solution L l)

omit [FlatShape] in
theorem adjust {u y r K : ℝ} (k : 0 < u) (e : u ≤ r) (j : u*y ≤ K*u - 1) :
    y ≤ K - 1/r := by
  have t : 1/r ≤ 1/u := one_div_le_one_div_of_le k e
  apply le_trans _ (sub_le_sub_left t K)
  rw [le_sub_comm,div_le_iff₀ k]
  linarith

theorem read_back (e : a.l = l) (b : a.H = s₀.X) (A : Site) (P : FiveManifold) (t : ℝ) :
    billAt a s₀.U (t+stop L) A P = bill s₀ A (t,A.chart P) := by
  rw [billAt,phaseAt,e,b,bill,Weld.state,Epoch.input]
  exact price_sample (Canvas.plate patch A.index) (localValue A.index)
    (line s₀ (t,A.chart P)) (Epoch.perturb s₀ A) (t,A.chart P)

theorem affordable (g : t ∈ Ioo 0 (stop L)) (e : a.l = l) (b : a.H = s₀.X)
    (j : Affordable a s₀.U (t+stop L) P) :
    ∃ A : Site, Good patch A P ∧ bill s₀ A (t,A.chart P) ≤
      heightBound l - 1/factor s₀ A (t,A.chart P) := by
  obtain ⟨A,d,u⟩ := j
  have r : (t,A.chart P) ∈ region L A := ⟨g,BaseMetric.domain_mem d⟩
  have h := Epoch.band s₀ r
  refine ⟨A,d,adjust (size_positive h _ _) (size_le_weight h _ _) ?_⟩
  rw [read_back s₀ e b,radiusAt,phaseAt,e,b] at u
  exact u

theorem estimate (u : ∀ a : Stage L, a.l = l → a.size ≤ 2*l → Uniform a) :
    Estimate s₀ (potential s₀) 1 (heightBound l) := by
  refine ⟨one_pos,fun w _ => positive s₀ w,?_⟩
  rintro ⟨t,P⟩ g
  have v : (t,(selected P).chart P) ∈ region L (selected P) :=
    ⟨g,BaseMetric.domain_mem (good P)⟩
  obtain ⟨a,e,b,k,j⟩ := Flux.selected s₀ v
  obtain ⟨q,d,y⟩ := Flux.place a j P
  have f := u a e k s₀.U (by rw [e]; exact s₀.bound) q
  rw [satisfied,d,y] at f
  obtain ⟨A,m,i⟩ := affordable s₀ g e b f
  have n := (Weld.source s₀ A t P).mpr ⟨g,m⟩
  exact ⟨A,n,prior s₀ ((Weld.place s₀ A).map.map_source n),(charged s₀ n).trans_le i⟩

end Ricci5.Covering
