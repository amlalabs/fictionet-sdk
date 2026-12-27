import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Effect.Discovery.ArpKeptCore
import LinkLayer.Record.SameTactic

/-! # What the Neighbor Discovery frames a link sends write in it -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop
open LinkLayerArp (bind_triple_ok_elim)

set_option autoImplicit false

namespace LinkEffect

/-- A Router Solicitation counts, and the next is timed. -/
theorem emit_rs_keeps_parts {s s' : ArrayLink} {now : U64} {out out' : Slice U8}
    (run : discovery.Link.emit_rs Mem s now out = ok (s', out')) :
    LinkRecord.Keeps [.ndSolicitations, .ndSolicitAt, .ndLastRs, .due] s s' := by
  unfold discovery.Link.emit_rs at run
  iterate 4 obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, _, -, run⟩ := bind_pair_ok_elim run
  iterate 3 obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, _, -, run⟩ := bind_pair_ok_elim run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain rfl := (Library.ok_pair_inj run).1
  frame_same

/-- A Neighbor Solicitation goes for the entry in `place`: its timer starts anew. -/
theorem emit_ns_row {s s' : ArrayLink} {now : U64} {place : Usize} {out out' : Slice U8}
    (run : discovery.Link.emit_ns Mem s now place out = ok (s', out')) :
    ∃ row deadline sent, s.nd.cache.val[place.val]? = some row ∧
      s'.nd.cache.val = s.nd.cache.val.set place.val
        { row with since := now, deadline, sent, want_ns := .Nothing, ns_spaced_from := .At now } ∧
      LinkRecord.Keeps [.ndCache, .due] s s' := by
  unfold discovery.Link.emit_ns at run
  iterate 3 obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, _, _, -, run⟩ := bind_triple_ok_elim run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, _, -, run⟩ := bind_pair_ok_elim run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, deadline, -, run⟩ := bind_pair_ok_elim run
  obtain ⟨_, _, asMut, run⟩ := bind_pair_ok_elim run
  obtain ⟨row, put, index, run⟩ := bind_pair_ok_elim run
  obtain ⟨sent, -, run⟩ := bind_ok_elim run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain rfl := (Library.ok_pair_inj run).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj asMut)
  obtain ⟨_, read, write⟩ := LinkLayerResCap.slice_index_mut_ok_bounds _ _ _ _ index
  exact ⟨row, deadline, sent, read, write _, by frame_same⟩

/-- A refused test of an own address waits again. -/
theorem dad_refused_row {s s' : ArrayLink} {now : U64} {at_ : Usize}
    (run : discovery.Link.dad_refused Mem s now at_ = ok s') :
    ∃ own deadline, s.nd.own.val[at_.val]? = some own ∧
      s'.nd.own.val = s.nd.own.val.set at_.val { own with deadline, refused := .At now } ∧
      LinkRecord.Keeps [.ndOwn, .due] s s' := by
  unfold discovery.Link.dad_refused at run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨deadline, -, run⟩ := bind_ok_elim run
  obtain ⟨_, _, asMut, run⟩ := bind_pair_ok_elim run
  obtain ⟨own, put, index, run⟩ := bind_pair_ok_elim run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain rfl := Library.ok_inj run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj asMut)
  obtain ⟨_, read, write⟩ := LinkLayerResCap.slice_index_mut_ok_bounds _ _ _ _ index
  exact ⟨own, deadline, read, write _, by frame_same⟩

/-- The Neighbor Discovery frame that goes, if one is ready, and whether one went. -/
inductive WriteNdReady (s : ArrayLink) (now : U64) (out : Slice U8) : Bool → ArrayLink → Prop
  | dad {at_ : Usize} {s' : ArrayLink} {out' : Slice U8} (run : discovery.Link.emit_dad Mem s now at_ out = ok (s', out'))
      (first : discovery.Link.ready_dad Mem s now = ok at_) (inside : at_ < s.nd.own_len) : WriteNdReady s now out true s'
  | ns {place : Usize} {s' : ArrayLink} {out' : Slice U8} (run : discovery.Link.emit_ns Mem s now place out = ok (s', out'))
      (first : discovery.Link.ready_ns Mem s now = ok place) (inside : place < 8#usize) : WriteNdReady s now out true s'
  | rs {s' : ArrayLink} {out' : Slice U8} (run : discovery.Link.emit_rs Mem s now out = ok (s', out'))
      (ready : discovery.Link.ready_rs Mem s now = ok true) : WriteNdReady s now out true s'
  | none (idle : discovery.Link.nd_ready_len Mem s now = ok 0#usize) : WriteNdReady s now out false s

theorem write_nd_ready_steps {s s' : ArrayLink} {now : U64} {out out' : Slice U8} {sent : Bool}
    (run : discovery.Link.write_nd_ready Mem s now out = ok (sent, s', out')) : WriteNdReady s now out sent s' := by
  unfold discovery.Link.write_nd_ready at run
  obtain ⟨_, dad, run⟩ := bind_ok_elim run
  split at run
  · next inside =>
    obtain ⟨_, _, emit, run⟩ := bind_pair_ok_elim run
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Library.ok_inj run)
    exact .dad emit dad inside
  next noDad =>
  obtain ⟨_, ns, run⟩ := bind_ok_elim run
  obtain ⟨_, len, run⟩ := bind_ok_elim run
  split at run
  · next inside =>
    obtain ⟨_, _, emit, run⟩ := bind_pair_ok_elim run
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Library.ok_inj run)
    obtain rfl := Library.ok_inj ((LinkLayerNdCore.cache_len_eq s.nd).symm.trans len)
    exact .ns emit ns inside
  next noNs =>
  obtain ⟨due, rs, run⟩ := bind_ok_elim run
  cases due with
  | true =>
    obtain ⟨_, _, emit, run⟩ := bind_pair_ok_elim run
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Library.ok_inj run)
    exact .rs emit rs
  | false =>
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Library.ok_inj run)
    refine .none ?_
    unfold discovery.Link.nd_ready_len
    simp only [dad, ns, len, rs, Std.bind_ok, noDad, noNs, Bool.false_eq_true, ↓reduceIte]

end LinkEffect
