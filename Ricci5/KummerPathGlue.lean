import Ricci5.KummerPathLift

noncomputable section
open Function Set Filter Topology
namespace Ricci5.Kummer.PathLift
open Path.Homotopic.Quotient
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {o : Y}

variable [LocallyPathConnectedSpace X] {U V : Set X} {f : X → Y} {s t : X → Sheet o}

/-- Two lifts locally agree or locally differ. -/
theorem Lifts.same_near (h : Lifts f s U) (k : Lifts f t V) {x} (hx : x ∈ U ∩ V) :
    ∀ᶠ z in 𝓝 x, s x = t x ↔ s z = t z := by
  obtain ⟨A,ha,H⟩ := h x hx.1
  obtain ⟨B,hb,K⟩ := k x hx.2
  obtain ⟨D,⟨hd,cp,_⟩,sub⟩ :=
    (pathConnected_subset_basis isOpen_univ (mem_univ x)).mem_iff.mp (inter_mem ha hb)
  filter_upwards [hd] with z hz
  have j := cp.joinedIn x (mem_of_mem_nhds hd) z hz
  have r := H x z j.somePath (fun u => (sub (j.somePath_mem u)).1)
  have q := K x z j.somePath (fun u => (sub (j.somePath_mem u)).2)
  constructor
  · intro e; rw [e] at r; exact r.unique q
  · intro e
    have a := r.reverse
    rw [e] at a
    exact a.unique q.reverse

theorem Lifts.unique (h : Lifts f s U) (k : Lifts f t V) (cp : IsPreconnected (U ∩ V))
    {x} (hx : x ∈ U ∩ V) (e : s x = t x) : EqOn s t (U ∩ V) := by
  intro z hz
  exact (cp.induction₂ (fun a b => s a = t a ↔ s b = t b)
    (fun _ ha => (h.same_near k ha).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) hx hz).mp e

theorem Lifts.align (h : Lifts f s U) (k : Lifts f t V) (cp : IsPreconnected (U ∩ V)) :
    ∃ r : X → Sheet o, Lifts f r V ∧ EqOn s r (U ∩ V) := by
  rcases (U ∩ V).eq_empty_or_nonempty with e|⟨x,hx⟩
  · exact ⟨t,k,by rw [e];exact eqOn_empty _ _⟩
  obtain ⟨c,eq⟩ := modify_exists ((k.over hx.2).trans (h.over hx.1).symm)
  have a := k.modify_by c
  exact ⟨_,a,h.unique a cp hx eq.symm⟩

theorem glue (ho : IsOpen U) (ko : IsOpen V) (cp : IsPreconnected (U ∩ V))
    (h : ∃ s : X → Sheet o, Lifts f s U) (k : ∃ s : X → Sheet o, Lifts f s V) :
    ∃ s : X → Sheet o, Lifts f s (U ∪ V) := by
  classical
  obtain ⟨s,h⟩ := h
  obtain ⟨t,k⟩ := k
  obtain ⟨r,g,eq⟩ := h.align k cp
  refine ⟨fun x => if x ∈ U then s x else r x,?_⟩
  rintro x (hx|hx)
  · apply h.local_congr hx EventuallyEq.rfl
    filter_upwards [ho.mem_nhds hx] with z hz
    exact (ite_eq_left hz).symm
  · apply g.local_congr hx EventuallyEq.rfl
    filter_upwards [ko.mem_nhds hx] with z hz
    split
    · exact (eq ⟨by assumption,hz⟩).symm
    · rfl

variable [PathConnectedSpace Y]

def constant (o : Y) : Sheet o := ⟨o,refl o⟩

omit [LocallyPathConnectedSpace X] in
/-- Lift on a simply connected open set by taking the image of any path from its center. -/
theorem on_domain (o : Y) {f : X → Y} (hc : ContinuousOn f U) (ho : IsOpen U)
    (hp : IsSimplyConnected U) : ∃ s : X → Sheet o, Lifts f s U := by
  classical
  let := hp.simplyConnectedSpace
  obtain ⟨x,hx⟩ := hp.nonempty
  let base : U := ⟨x,hx⟩
  let g : C(U,Y) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hc⟩
  let r := mk (PathConnectedSpace.somePath o (g base))
  let line := fun z : U => PathConnectedSpace.somePath base z
  let a : U → Sheet o := fun z => ⟨g z,r.trans (mk ((line z).map g.continuous))⟩
  let s := fun z => if hz : z ∈ U then a ⟨z,hz⟩ else constant o
  refine ⟨s,fun z hz => ⟨U,ho.mem_nhds hz,?_⟩⟩
  intro b c p h
  have hb : b ∈ U := p.source ▸ h 0
  have hd : c ∈ U := p.target ▸ h 1
  let i : U := ⟨b,hb⟩
  let j : U := ⟨c,hd⟩
  let q : Path i j := ⟨⟨fun t => ⟨p t,h t⟩, p.continuous.subtype_mk _⟩,
    Subtype.ext p.source,Subtype.ext p.target⟩
  simp only [s,dite_eq_left hb,dite_eq_left hd]
  refine ⟨q.map g.continuous,rfl,?_⟩
  change (r.trans (mk ((line i).map g.continuous))).trans (mk (q.map g.continuous)) =
    r.trans (mk ((line j).map g.continuous))
  rw [trans_assoc,←mk_trans,←Path.map_trans, mk_map _ g, mk_map _ g]
  congr 2
  exact Subsingleton.elim _ _

end Ricci5.Kummer.PathLift
