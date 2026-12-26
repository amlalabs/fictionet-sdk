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

/-- The Neighbor Discovery frame that goes, if one is ready. -/
inductive WriteNdReady (s : ArrayLink) (now : U64) (out : Slice U8) : ArrayLink → Prop
  | dad {at_ : Usize} {s' : ArrayLink} {out' : Slice U8}
      (run : discovery.Link.emit_dad Mem s now at_ out = ok (s', out')) : WriteNdReady s now out s'
  | ns {place : Usize} {s' : ArrayLink} {out' : Slice U8}
      (run : discovery.Link.emit_ns Mem s now place out = ok (s', out')) : WriteNdReady s now out s'
  | rs {s' : ArrayLink} {out' : Slice U8} (run : discovery.Link.emit_rs Mem s now out = ok (s', out')) :
      WriteNdReady s now out s'
  | none : WriteNdReady s now out s

theorem write_nd_ready_steps {s s' : ArrayLink} {now : U64} {out out' : Slice U8} {sent : Bool}
    (run : discovery.Link.write_nd_ready Mem s now out = ok (sent, s', out')) : WriteNdReady s now out s' := by
  unfold discovery.Link.write_nd_ready at run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  split at run
  · obtain ⟨_, _, emit, run⟩ := bind_pair_ok_elim run
    obtain rfl := (Prod.mk.inj (Library.ok_pair_inj run).2).1
    exact .dad emit
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  split at run
  · obtain ⟨_, _, emit, run⟩ := bind_pair_ok_elim run
    obtain rfl := (Prod.mk.inj (Library.ok_pair_inj run).2).1
    exact .ns emit
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  split at run
  · obtain ⟨_, _, emit, run⟩ := bind_pair_ok_elim run
    obtain rfl := (Prod.mk.inj (Library.ok_pair_inj run).2).1
    exact .rs emit
  · obtain rfl := (Prod.mk.inj (Library.ok_pair_inj run).2).1
    exact .none

end LinkEffect
