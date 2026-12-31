import StackProofs.Top.Glue.TcpPrepare
import TcpLayer.Effect.Tcp.LayerThenGrows
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Output.Write
import CoreProofs.Lemmas.CountedLength

/-! # Native TCP `emit` writes in place

It gives back as many octets as it was given, for a segment of a connection,
a queued reset, and a call that writes nothing. Every write goes back through
a range of the same buffer, so no bound on the text is needed. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackGlue (tcpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {T B G C O : Type}

private theorem segment_write_length {net : fictionet_proto_tcp.segment.Network}
    {o : fictionet_proto_tcp.segment.Outgoing} {extra octets out : Slice U8} {length : Usize} {b : Bool}
    (run : fictionet_proto_tcp.segment.write net o extra length octets = ok (b, out)) :
    out.length = octets.length := by
  unfold fictionet_proto_tcp.segment.write at run
  dsimp only at run
  split at run
  · rw [(Library.ok_pair_inj run).2]
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, back⟩, opened, run⟩ := Library.bind_ok_inv run
    have kept := (Counted.len_index_mut_range_to opened).2.2
    obtain ⟨⟨answer, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases answer with
    | none => rw [← (Library.ok_pair_inj run).2]; exact kept _
    | some _ =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, sealed_, run⟩ := Library.bind_ok_inv run
      unfold fictionet_proto_tcp.segment.seal fictionet_proto_tcp.segment.put16 at sealed_
      obtain ⟨_, _, sealed_⟩ := Library.bind_ok_inv sealed_
      obtain ⟨_, _, sealed_⟩ := Library.bind_ok_inv sealed_
      obtain ⟨⟨_, backSeal⟩, openedSeal, sealed_⟩ := Library.bind_ok_inv sealed_
      simp only [lift, bind_ok] at sealed_
      obtain ⟨_, _, sealed_⟩ := Library.bind_ok_inv sealed_
      rw [← (Library.ok_pair_inj run).2, ← Library.ok_inj sealed_]
      exact ((Counted.len_index_mut_range openedSeal).2.2 _).trans (kept _)

private theorem write_reset_length {mem : memory.Memory T B G C O} {host next : Tcp T B G C O}
    {body wire : Slice U8} (run : Tcp.write_reset mem host body = ok (next, wire)) :
    wire.length = body.length := by
  rw [TcpEffect.Tcp.write_reset_eq] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨written, _⟩, wrote, run⟩ := Library.bind_ok_inv run
  have kept := segment_write_length wrote
  simp only [uncurry_apply_pair] at run
  split at run
  · split at run <;> rw [← (Library.ok_pair_inj run).2] <;> exact kept
  · rw [← (Library.ok_pair_inj run).2]; exact kept

private theorem conn_write_length {Bf E : Type} {iR : core.convert.AsRef Bf (Slice U8)}
    {iM : core.convert.AsMut Bf (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {c : conn.Conn Bf E} {built : output.Built}
    {out out' : Slice U8} {b : Bool} (run : output.Conn.write iR iM eR eM c built out = ok (b, out')) :
    out'.length = out.length := by
  have headed {r : Option fictionet_codec.checksum.Internet × Slice U8}
      (header : TcpEffect.OutputWriteHeader iR iM eR eM c built out r) : r.2.length = out.length := by
    cases header with
    | full _ opened _ | established _ _ _ _ opened _ => exact (Counted.len_index_mut_range_to opened).2.2 _
  generalize answer : (b, out') = r at run
  cases (TcpEffect.output_write_effect iR iM eR eM c built out r).mp run with
  | bad_length _ _ => rw [(Prod.mk.inj answer).2]
  | header_none _ _ header => rw [(Prod.mk.inj answer).2]; exact headed header
  | written _ _ header tail =>
    rw [(Prod.mk.inj answer).2]
    cases tail with
    | with_text _ _ openedBody _ openedSeal _ =>
      exact ((Counted.len_index_mut_range_to openedSeal).2.2 _).trans
        (((Counted.len_index_mut_range_from openedBody).2 _).trans (headed header))
    | empty_text _ openedSeal _ =>
      exact ((Counted.len_index_mut_range_to openedSeal).2.2 _).trans (headed header)

theorem tcp_emit_length {mem : memory.Memory T B G C O} {host next : Tcp T B G C O} {now : U64}
    {body wire : Slice U8} (emitted : (tcpLayer mem).emit host now body = ok (next, wire)) :
    wire.length = body.length := by
  obtain ⟨_, emitted, _⟩ := TcpEffect.Tcp.layer_emit_ok.mp emitted
  rw [TcpEffect.Tcp.write_chosen_eq] at emitted
  obtain ⟨⟨_, clocked⟩, _, emitted⟩ := Library.bind_ok_inv emitted
  simp only [uncurry_apply_pair] at emitted
  split at emitted
  · rw [(Library.ok_pair_inj emitted).2]
  · obtain ⟨⟨_, _⟩, wrote, emitted⟩ := Library.bind_ok_inv emitted
    rw [← (Library.ok_pair_inj emitted).2]
    exact write_reset_length wrote
  · obtain ⟨⟨row, _⟩, _, emitted⟩ := Library.bind_ok_inv emitted
    obtain ⟨⟨_, written⟩, wrote, emitted⟩ := Library.bind_ok_inv emitted
    have kept : written.length = body.length := by
      cases row with
      | none => rw [(Library.ok_pair_inj wrote).2]
      | some conn =>
        obtain ⟨⟨done, _⟩, out, wrote⟩ := Library.bind_ok_inv wrote
        have same := conn_write_length out
        cases done with
        | true =>
          simp only [uncurry_apply_pair, ↓reduceIte] at wrote
          obtain ⟨_, _, wrote⟩ := Library.bind_ok_inv wrote
          obtain ⟨_, _, wrote⟩ := Library.bind_ok_inv wrote
          rw [← (Library.ok_pair_inj wrote).2]; exact same
        | false =>
          simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at wrote
          rw [← (Library.ok_pair_inj wrote).2]; exact same
    obtain ⟨_, _, emitted⟩ := Library.bind_ok_inv emitted
    obtain ⟨_, _, emitted⟩ := Library.bind_ok_inv emitted
    split at emitted <;> rw [← (Library.ok_pair_inj emitted).2] <;> exact kept

#print axioms tcp_emit_length

end StackGlue.Poll
