import Mathlib.Topology.Subpath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-! Local transport of path classes with a fixed initial point. -/
noncomputable section
open Function Set Filter Topology
namespace Ricci5.Kummer.PathLift
open Path.Homotopic.Quotient
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {o : Y}

abbrev Q {Y : Type} [TopologicalSpace Y] (a b : Y) := Path.Homotopic.Quotient a b
abbrev Sheet (o : Y) := Σ y : Y, Q o y

def Tracks (a b : Sheet o) (p : unitInterval → Y) : Prop :=
  ∃ q : Path a.1 b.1, ⇑q = p ∧ a.2.trans (mk q) = b.2

theorem Tracks.source {a b : Sheet o} {p} (h : Tracks a b p) : a.1 = p 0 := by
  obtain ⟨q,rfl,_⟩ := h
  exact q.source.symm

theorem Tracks.target {a b : Sheet o} {p} (h : Tracks a b p) : b.1 = p 1 := by
  obtain ⟨q,rfl,_⟩ := h
  exact q.target.symm

theorem Tracks.unique {a b c : Sheet o} {p} (h : Tracks a b p) (k : Tracks a c p) : b = c := by
  have e := h.target.trans k.target.symm
  rcases b with ⟨b,u⟩
  rcases c with ⟨c,v⟩
  change b = c at e
  subst c
  obtain ⟨q,eq,r⟩ := h
  obtain ⟨s,es,t⟩ := k
  have f : q = s := by ext z;exact congrFun (eq.trans es.symm) z
  subst s
  exact congrArg (Sigma.mk b) (r.symm.trans t)

theorem Tracks.reverse {a b : Sheet o} {p} (h : Tracks a b p) :
    Tracks b a (p ∘ unitInterval.symm) := by
  obtain ⟨q,rfl,r⟩ := h
  refine ⟨q.symm,rfl,?_⟩
  rw [←r,mk_symm,trans_assoc,trans_symm,trans_refl]

/-- Locally the chosen classes vary by composition along every path. -/
def Lifts (f : X → Y) (s : X → Sheet o) (U : Set X) : Prop :=
  ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∀ a b, ∀ p : Path a b, (∀ t, p t ∈ V) →
    Tracks (s a) (s b) (f ∘ p)

variable {U V : Set X} {f : X → Y} {s t : X → Sheet o}

theorem Lifts.over (h : Lifts f s U) {x} (hx : x ∈ U) : (s x).1 = f x := by
  obtain ⟨V,hv,H⟩ := h x hx
  exact (H x x (Path.refl x) (fun _ => mem_of_mem_nhds hv)).source

theorem Lifts.mono (h : Lifts f s U) (e : V ⊆ U) : Lifts f s V :=
  fun _ hx => h _ (e hx)

theorem Lifts.comp {W : Set Z} {g : Z → X} (h : Lifts f s U) (ho : IsOpen W)
    (hc : ContinuousOn g W) (m : MapsTo g W U) : Lifts (f ∘ g) (s ∘ g) W := by
  intro x hx
  obtain ⟨V,hv,H⟩ := h _ (m hx)
  refine ⟨W ∩ g ⁻¹' V,inter_mem (ho.mem_nhds hx)
    ((hc.continuousAt (ho.mem_nhds hx)) hv),?_⟩
  intro a b p hp
  let q := p.map' (hc.mono (range_subset_iff.mpr fun z => (hp z).1))
  exact H _ _ q (fun z => (hp z).2)

theorem Lifts.local_congr {g : X → Y} (h : Lifts f s U) {x} (hx : x ∈ U)
    (hf : f =ᶠ[𝓝 x] g) (hs : s =ᶠ[𝓝 x] t) :
    ∃ V ∈ 𝓝 x, ∀ a b, ∀ p : Path a b, (∀ z, p z ∈ V) →
      Tracks (t a) (t b) (g ∘ p) := by
  obtain ⟨V,hv,H⟩ := h x hx
  refine ⟨V ∩ {w | f w = g w} ∩ {w | s w = t w}, inter_mem (inter_mem hv hf) hs, ?_⟩
  intro a b p hp
  have e : f ∘ p = g ∘ p := funext fun z => (hp z).1.2
  have u : s a = t a := by simpa only [p.source] using (show s (p 0) = t (p 0) from (hp 0).2)
  have v : s b = t b := by simpa only [p.target] using (show s (p 1) = t (p 1) from (hp 1).2)
  rw [←e,←u,←v]
  exact H a b p (fun z => (hp z).1.1)

theorem Lifts.congr {g : X → Y} (h : Lifts f s U) (ho : IsOpen U) (hf : EqOn f g U)
    (hs : EqOn s t U) : Lifts g t U :=
  fun _ hx => h.local_congr hx (hf.eventuallyEq_of_mem (ho.mem_nhds hx))
    (hs.eventuallyEq_of_mem (ho.mem_nhds hx))

def modify (c : Q o o) (a : Sheet o) : Sheet o := ⟨a.1,c.trans a.2⟩

theorem Lifts.modify_by (h : Lifts f s U) (c : Q o o) : Lifts f (modify c ∘ s) U := by
  intro x hx
  obtain ⟨V,hv,H⟩ := h x hx
  refine ⟨V,hv,?_⟩
  intro a b p hp
  obtain ⟨q,e,k⟩ := H a b p hp
  exact ⟨q,e,(trans_assoc _ _ _).trans (congrArg (fun r => c.trans r) k)⟩

theorem modify_exists {a b : Sheet o} (h : a.1 = b.1) : ∃ c, modify c a = b := by
  rcases a with ⟨a,u⟩
  rcases b with ⟨b,v⟩
  change a = b at h
  subst b
  refine ⟨v.trans u.symm,?_⟩
  simp [modify,trans_assoc]

end Ricci5.Kummer.PathLift
