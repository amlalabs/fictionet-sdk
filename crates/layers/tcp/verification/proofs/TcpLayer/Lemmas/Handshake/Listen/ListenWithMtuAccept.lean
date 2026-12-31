import TcpLayer.Effect.Tcp.Listen
import TcpLayer.Effect.Tcp.SynWouldOweReset
import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Effect.Conn.DeviceMss
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec

/-! # A LISTEN row takes a SYN at a device MTU

`listen_with_mtu` on a SYN without RST, ACK or FIN runs `accept_syn_with_mtu`,
seats the connection's timestamp offset when the row offers Timestamps, and
keeps the row in SYN-RECEIVED when the agreed send MSS is positive (RFC 9293
section 3.10.7.2). `Tcp::syn_would_owe_reset` on a LISTEN row owes no reset
when the device MSS exceeds the SYN,ACK's option overhead (RFC 9293 section
3.7.1): the twelve octets of the Timestamps option when the row offers them
and the SYN carries them, else none.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerListenMtu

/-- A usable initial SYN at the device MTU `mtu` takes the acceptance path and
stamps the row with the offset derived from its endpoints. -/
theorem listen_with_mtu_initial_syn_of_accept {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row accepted : conn.Conn B E} {key : Array U8 32#usize}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64} {mtu : U32} {offset : U32}
    (off : ts_offset key ends = ok offset)
    (unmapped : mapped_peer ends = ok false)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8)
    (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (run : user.Conn.accept_syn_with_mtu iR iM eR eM row mss ws sack seg ends now mtu = ok accepted)
    (nonzero : accepted.agreed.send_mss ≠ 0#u64) :
    listen_with_mtu iR iM eR eM row key mss ws sack seg ends now mtu =
      ok (.None, { accepted with incarnation.send_cold :=
        { accepted.send_cold with ts_offset :=
          TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } }) := by
  have hhas : ∀ f : U8, arrive.has seg.flags f = ok ((seg.flags &&& f) != 0#u8) := fun f =>
    TcpLayerHas.has_eq _ _
  rw [TcpEffect.listen_with_mtu_eq]
  simp only [hhas, bind_ok, noRst, noAck, noFin, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, syn, unmapped, run]
  cases h : accepted.settings.offer_timestamps
  · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have keep : accepted.incarnation.agreed.send_mss ≠ 0#u64 := nonzero
    simp only [keep, ↓reduceIte, TcpLayerTopHandshakeConnSpecs.listenOffset, h]
    rfl
  · simp only [↓reduceIte, off, bind_ok]
    have keep : accepted.incarnation.agreed.send_mss ≠ 0#u64 := nonzero
    simp only [keep, ↓reduceIte, TcpLayerTopHandshakeConnSpecs.listenOffset, h]
    rfl

/-- `listen_with_mtu` on a SYN without RST, ACK or FIN: `accept_syn_with_mtu`,
the timestamp offset seated when the row offers Timestamps, then the reset when
the agreed send MSS is zero (RFC 9293 section 3.7.1), else SYN-RECEIVED. -/
theorem listen_with_mtu_syn_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Array U8 32#usize)
    (mss : Option U16) (ws : Option U8) (sack : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32) (offset : U32)
    (off : ts_offset key ends = ok offset)
    (unmapped : mapped_peer ends = ok false)
    (noRst : (seg.flags &&& arrive.RST) = 0#u8)
    (noAck : (seg.flags &&& arrive.ACK) = 0#u8)
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (noFin : (seg.flags &&& arrive.FIN) = 0#u8) :
    listen_with_mtu iR iM eR eM row key mss ws sack seg ends now mtu =
      (do let accepted ← user.Conn.accept_syn_with_mtu iR iM eR eM row mss ws sack seg ends now mtu
          let stamped := { accepted with incarnation.send_cold :=
            { accepted.send_cold with
              ts_offset := TcpLayerTopHandshakeConnSpecs.listenOffset accepted offset } }
          if accepted.agreed.send_mss = 0#u64 then
            let closed ← arrive.Conn.reset iR iM eR eM stamped
            let reply ← arrive.reset_for seg
            ok (reply, closed)
          else ok (.None, stamped)) := by
  have hhas : ∀ f : U8, arrive.has seg.flags f = ok ((seg.flags &&& f) != 0#u8) := fun f =>
    TcpLayerHas.has_eq _ _
  rw [TcpEffect.listen_with_mtu_eq]
  simp only [hhas, bind_ok, noRst, noAck, noFin, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, syn, unmapped, Bool.true_and, not_false_eq_true, decide_true]
  congr 1
  funext accepted
  cases h : accepted.settings.offer_timestamps <;>
    simp [TcpLayerTopHandshakeConnSpecs.listenOffset, h, off]

variable {M Bf Rn Rw Ow : Type}

/-- On a LISTEN row, with a device MSS above the SYN,ACK's option overhead,
the SYN reset guard owes no reset. -/
theorem syn_would_owe_reset_listen_room (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) {at_ : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (listen : row.incarnation.state = .Listen)
    (sg : arrive.Seg) (mss : Option U16) (net : fictionet_proto_tcp.segment.Network) (mtu : U32)
    (room : (if row.settings.offer_timestamps && sg.stamps.isSome then 12 else 0) <
      (TcpEffect.deviceMss net mtu).val) :
    Tcp.syn_would_owe_reset mem s at_ sg mss net mtu = ok false := by
  have hhas : ∀ f : U8, arrive.has sg.flags f = ok ((sg.flags &&& f) != 0#u8) := fun f =>
    TcpLayerHas.has_eq _ _
  have tsLen : arrive.TIMESTAMPS_LEN.val = 12 := by
    simp [arrive.TIMESTAMPS_LEN_eq]
  unfold Tcp.syn_would_owe_reset
  simp only [hhas, bind_ok, read, listen, TcpEffect.device_mss_eq]
  cases offer : row.settings.offer_timestamps <;> cases stamps : sg.stamps <;>
    simp only [offer, stamps, core.option.Option.is_some, Option.isSome_none, Option.isSome_some, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] at room ⊢ <;>
    split_ifs <;> try rfl
  all_goals
    simp only [bind_ok, ok.injEq, decide_eq_false_iff_not]
    scalar_tac

/-- A listener owes no reset for the MSS of a segment it ignores: with RST, or
with no SYN or with FIN. -/
theorem syn_would_owe_reset_listen_ignored (mem : memory.Memory M Bf Rn Rw Ow)
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (listen : row.incarnation.state = .Listen)
    (sg : arrive.Seg) (mss : Option U16) (net : fictionet_proto_tcp.segment.Network) (mtu : U32)
    (ignore : (sg.flags &&& arrive.RST) ≠ 0#u8 ∨ (sg.flags &&& arrive.SYN) = 0#u8 ∨
      (sg.flags &&& arrive.FIN) ≠ 0#u8) :
    Tcp.syn_would_owe_reset mem s at_ sg mss net mtu = ok false := by
  rcases ignore with reset | noSyn | fin
  · exact TcpEffect.syn_would_owe_reset_of_flags mem mss net mtu (.inr (bne_iff_ne.mpr reset))
  · exact TcpEffect.syn_would_owe_reset_of_flags mem mss net mtu (.inl (bne_eq_false_iff_eq.mpr noSyn))
  · unfold Tcp.syn_would_owe_reset
    simp only [TcpLayerHas.has_eq, bind_ok, read, listen, bne_iff_ne.mpr fin, ↓reduceIte, ite_self]

/-- On a LISTEN row, at a nonzero device MTU whose MSS does not exceed the
SYN,ACK's option overhead, a SYN without RST or FIN owes the reset (RFC 9293
section 3.7.1; crates/layers/tcp/tests/suite/listen_small_device_mtu.rs). -/
theorem syn_would_owe_reset_listen_no_room (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) {at_ : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (listen : row.incarnation.state = .Listen)
    (sg : arrive.Seg) (mss : Option U16) (net : fictionet_proto_tcp.segment.Network) (mtu : U32)
    (syn : ((sg.flags &&& arrive.SYN) != 0#u8) = true)
    (noRst : (sg.flags &&& arrive.RST) = 0#u8) (noFin : (sg.flags &&& arrive.FIN) = 0#u8)
    (device : mtu ≠ 0#u32)
    (full : (TcpEffect.deviceMss net mtu).val ≤
      (if row.settings.offer_timestamps && sg.stamps.isSome then 12 else 0)) :
    Tcp.syn_would_owe_reset mem s at_ sg mss net mtu = ok true := by
  have hhas : ∀ f : U8, arrive.has sg.flags f = ok ((sg.flags &&& f) != 0#u8) := fun f =>
    TcpLayerHas.has_eq _ _
  have tsLen : arrive.TIMESTAMPS_LEN.val = 12 := by
    simp [arrive.TIMESTAMPS_LEN_eq]
  unfold Tcp.syn_would_owe_reset
  simp only [hhas, bind_ok, read, listen, TcpEffect.device_mss_eq, syn, noRst, noFin, device,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  cases offer : row.settings.offer_timestamps <;> cases stamps : sg.stamps <;>
    simp only [offer, stamps, core.option.Option.is_some, Option.isSome_none, Option.isSome_some,
      Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, bind_ok, ok.injEq,
      decide_eq_true_eq] at full ⊢ <;>
    scalar_tac

end TcpLayerListenMtu
