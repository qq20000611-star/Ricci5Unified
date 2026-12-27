import Ricci5.KummerPathLift

noncomputable section
open Function Set Filter Topology
namespace Ricci5.Kummer.PathLift
open Path.Homotopic.Quotient
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {o : Y}

/-! A section for the identity map trivializes all monodromy. -/
private theorem short {a b : Y} (p : Path a b) (x : unitInterval) {V : Set Y}
    (hv : V ∈ 𝓝 (p x)) :
    ∀ᶠ z in 𝓝 x, ∀ t, p.subpath x z t ∈ V := by
  obtain ⟨W,sub,op,hx⟩ := mem_nhds_iff.mp hv
  let H (r : unitInterval × unitInterval) := p.subpath x r.1 r.2
  have hc : Continuous H := p.subpath_continuous_family.comp (continuous_const.prodMk continuous_id)
  have k : {x} ×ˢ (univ : Set unitInterval) ⊆ H ⁻¹' W := by
    rintro ⟨z,t⟩ ⟨hz,_⟩
    obtain rfl : z = x := hz
    change p.subpath _ _ t ∈ W
    rw [p.subpath_self]
    exact hx
  obtain ⟨A,B,ha,_,i,j,g⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (op.preimage hc) k
  filter_upwards [ha.mem_nhds (i (mem_singleton x))] with z hz
  exact fun t => sub (g (a:=(z,t)) ⟨hz,j (mem_univ _)⟩)

private theorem along {a b : Y} (p : Path a b) {u : Q o a} {v : Q o b}
    (h : Tracks ⟨a,u⟩ ⟨b,v⟩ p) : u.trans (mk p) = v := by
  obtain ⟨q,eq,r⟩ := h
  have k : q = p := by ext z;exact congrFun eq z
  subst q
  exact r

theorem simply_connected [PathConnectedSpace Y] {s : Y → Sheet o} (h : Lifts id s univ) :
    SimplyConnectedSpace Y := by
  have over (x : Y) : ∃ u : Q o x, s x = ⟨x,u⟩ := by
    have e : (s x).1 = x := h.over (mem_univ x)
    generalize s x = t at e ⊢
    rcases t with ⟨y,v⟩
    change y = x at e
    subst y
    exact ⟨v,rfl⟩
  choose r hr using over
  have transport {a b : Y} (p : Path a b) : (r a).trans (mk p) = r b := by
    let P := fun x z => (r (p x)).trans (mk (p.subpath x z)) = r (p z)
    have eq : P 0 1 := by
      refine isPreconnected_univ.induction₂ P ?_ ?_ ?_ (mem_univ _) (mem_univ _)
      · intro x _
        obtain ⟨V,hv,H⟩ := h (p x) (mem_univ _)
        apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
        filter_upwards [short p x hv] with z hz
        have e := H _ _ (p.subpath x z) hz
        rw [hr,hr] at e
        exact along _ e
      · intro x y z _ _ _ u v
        unfold P at *
        rw [←Path.Homotopic.mk_subpath_trans_mk_subpath p x y z,←trans_assoc,u,v]
      · intro x z _ _ u
        unfold P at *
        rw [←u,trans_assoc,Path.Homotopic.mk_subpath_trans_mk_subpath,p.subpath_self,mk_refl,
          trans_refl]
    have tr : Tracks (s (p 0)) (s (p 1)) (p.subpath 0 1) := by
      rw [hr,hr]
      exact ⟨p.subpath 0 1,rfl,eq⟩
    rw [p.subpath_zero_one,Path.cast_coe,p.source,p.target,hr,hr] at tr
    exact along p tr
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance,?_⟩
  intro a b p q
  apply Path.Homotopic.Quotient.eq.mp
  have e := congrArg (fun u : Q o b => (r a).symm.trans u)
    ((transport p).trans (transport q).symm)
  simp only [←trans_assoc,symm_trans,refl_trans] at e
  exact e

end Ricci5.Kummer.PathLift
