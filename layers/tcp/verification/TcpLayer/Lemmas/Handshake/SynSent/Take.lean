import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.ArriveRowWith

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: host-step `*_spec` lemmas

Exact `*_spec` lemmas, each the only place its function's body is unfolded,
for the host functions a segment for a `SynSent` row runs through:

* `TcpLayerHas.has_eq`: `arrive.has`.
* `row_would_owe_reset_synSent_spec`: `Tcp.row_would_owe_reset` on a
  `SynSent` slot (RFC 9293 section 3.10.7.3, the unacceptable-ACK reset).
* `syn_unsent_synSent_spec`: `user.Conn.syn_unsent` in `SynSent`.
* `arrive_row_with_synSent_spec`: `arrive_row_with` on a `SynSent` row whose
  SYN has gone, whose clock is already `now`, and whose timers are not due
  runs `arrive.Conn.arrive_syn_sent` directly.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentTake


/-! ## `Tcp.row_would_owe_reset` on a `SynSent` slot -/

variable {M Bf Rn Rw Ow : Type}

theorem row_would_owe_reset_synSent_spec
    (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (i : Usize) (row : conn.Conn Bf Rn) (seg : arrive.Seg)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (hst : row.state = .SynSent)
    (huna : row.send.una.val < 2 ^ 62) :
    ∃ ack : U64, seq.lift_seq row.send.una seg.ack = ok ack ∧
      Tcp.row_would_owe_reset mem s i seg =
        ok (if ((seg.flags &&& arrive.RST) != 0#u8) = true then false
            else if ((seg.flags &&& arrive.ACK) != 0#u8) = true then
              ((ack <= row.send.iss) || (ack > row.send.max))
            else false) := by
  obtain ⟨ack, hack, -⟩ := ok_of_spec (lift_seq_spec row.send.una seg.ack huna)
  refine ⟨ack, hack, ?_⟩
  have readRst := TcpLayerHas.has_eq seg.flags arrive.RST
  have readAck := TcpLayerHas.has_eq seg.flags arrive.ACK
  cases rst : ((seg.flags &&& arrive.RST) != 0#u8) <;> rw [rst] at readRst
  · cases hasAck : ((seg.flags &&& arrive.ACK) != 0#u8) <;> rw [hasAck] at readAck
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact TcpLayerRowWouldOweReset.of_run mem (.synSentNoAck hrow readRst hst readAck)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact TcpLayerRowWouldOweReset.of_run mem (.synSent hrow readRst hst readAck hack)
  · simp only [↓reduceIte]
    exact TcpLayerRowWouldOweReset.of_run mem (.reset hrow readRst)

/-! ## `user.Conn.syn_unsent` in `SynSent` -/

theorem syn_unsent_synSent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (hst : c.state = .SynSent) :
    user.Conn.syn_unsent bR bM eR eM c =
      ok (match c.incarnation.isn with
        | .Due => decide (c.send.max = c.send.iss)
        | .Seated => false) := by
  unfold user.Conn.syn_unsent
  have state : c.incarnation.state = .SynSent := hst
  cases hi : c.incarnation.isn with
  | Due => simp only [bind_ok, ↓reduceIte, state]
  | Seated => simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]

/-! ## `arrive_row_with` on a quiet `SynSent` row -/

/-- An issued SYN or an incoming ACK bypasses initial sequence seating. -/
theorem arrive_row_with_synSent_without_seating {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (now : U64)
    (hnow : row.now = now)
    (hwake : seq.reached row.timers.wake now = ok false)
    (hst : row.state = .SynSent)
    (noSeating : row.send.iss.val < row.send.max.val ∨ ((seg.flags &&& arrive.ACK) != 0#u8) = true) :
    arrive_row_with bR bM eR eM row key decoded seg bytes net sp dp ce now =
      arrive.Conn.arrive_syn_sent bR bM eR eM row decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted seg bytes
        row.agreed.receive_shift := by
  obtain ⟨unsent, unsentRun, seating⟩ :
      ∃ unsent, user.Conn.syn_unsent bR bM eR eM row = ok unsent ∧
        (unsent = false ∨ ((seg.flags &&& arrive.ACK) != 0#u8) = true) := by
    rcases noSeating with sent | ack
    · have nonzero : row.send.max ≠ row.send.iss := by
        intro same
        rw [same] at sent
        exact Nat.lt_irrefl _ sent
      refine ⟨false, ?_, Or.inl rfl⟩
      rw [syn_unsent_synSent_spec bR bM eR eM row hst]
      cases row.incarnation.isn <;> simp [nonzero]
    · rw [syn_unsent_synSent_spec bR bM eR eM row hst]
      exact ⟨_, rfl, Or.inr ack⟩
  cases row
  cases ‹conn.Incarnation›
  dsimp only at hnow hwake hst
  subst hnow hst
  simp only [TcpEffect.arrive_row_with_eq]
  have hng : ∀ x : U64, ¬ (x > x) := fun x h => Nat.lt_irrefl _ h
  simp only [hng, ↓reduceIte, bind_ok]
  rw [hwake, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  rw [unsentRun, bind_ok]
  simp only [TcpLayerHas.has_eq, bind_ok]
  rcases seating with noUnsent | ack
  · simp only [noUnsent, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
  · simp [ack, bind_ok]

theorem arrive_row_with_synSent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (now : U64)
    (hnow : row.now = now)
    (hwake : seq.reached row.timers.wake now = ok false)
    (hst : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val) :
    arrive_row_with bR bM eR eM row key decoded seg bytes net sp dp ce now =
      arrive.Conn.arrive_syn_sent bR bM eR eM row decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted seg bytes
        row.agreed.receive_shift :=
  arrive_row_with_synSent_without_seating bR bM eR eM row key decoded seg bytes net sp dp ce now
    hnow hwake hst (Or.inl sent)

/-! ## `arrive.Conn.arrive_syn_sent`: the branches that keep the row (RFC 9293 section 3.10.7.3) -/

/-- First check, unacceptable `ACK` (`SEG.ACK =< ISS` or `SEG.ACK > SND.NXT`): a reset
`<SEQ=SEG.ACK><CTL=RST>` unless the segment is itself a reset; the row only owes a pull. -/
theorem arrive_syn_sent_badAck_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    (hackf : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hbad : ((ack <= c.send.iss) || (ack > c.send.max)) = true) :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok ((if ((seg.flags &&& arrive.RST) != 0#u8) = true then arrive.Reply.None
           else arrive.Reply.Reset seg.ack), { c with owes := true }) := by
  unfold arrive.Conn.arrive_syn_sent
  rw [TcpLayerHas.has_eq, bind_ok]
  simp only [hackf, ↓reduceIte]
  rw [hlift, bind_ok]
  simp only [hbad, ↓reduceIte]
  unfold arrive.reset_for
  rw [TcpLayerHas.has_eq, bind_ok]
  by_cases hr : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · simp only [hr, ↓reduceIte, bind_ok]
  · simp only [hr, ↓reduceIte, Bool.false_eq_true, bind_ok]
    rw [TcpLayerHas.has_eq, bind_ok]
    simp only [hackf, ↓reduceIte, bind_ok]

/-- Second check with an acceptable `ACK`: a `RST` closes the connection (`reset`). -/
theorem arrive_syn_sent_rstAck_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    (hackf : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hgood : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true)
    (hacc : ((c.send.una < ack) && (ack <= c.send.max)) = true) :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      (do
        let c' ← arrive.Conn.reset bR bM eR eM { c with owes := true }
        ok (arrive.Reply.None, c')) := by
  unfold arrive.Conn.arrive_syn_sent
  rw [TcpLayerHas.has_eq, bind_ok]
  simp only [hackf, ↓reduceIte]
  rw [hlift, bind_ok]
  simp only [hgood, Bool.false_eq_true, ↓reduceIte]
  rw [TcpLayerHas.has_eq, bind_ok]
  simp only [hrst, hacc, ↓reduceIte]

/-- Second check: a `RST` without an acceptable `ACK` is dropped; the row only owes a pull. -/
theorem arrive_syn_sent_rstDrop_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true)
    (hnot : ((seg.flags &&& arrive.ACK) != 0#u8) = false ∨
      (((ack <= c.send.iss) || (ack > c.send.max)) = false ∧
        ((c.send.una < ack) && (ack <= c.send.max)) = false)) :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (arrive.Reply.None, { c with owes := true }) := by
  unfold arrive.Conn.arrive_syn_sent
  rw [TcpLayerHas.has_eq, bind_ok]
  rcases hnot with hna | ⟨hgood, hnacc⟩
  · simp only [hna, Bool.false_eq_true, ↓reduceIte]
    rw [TcpLayerHas.has_eq, bind_ok]
    simp only [hrst, ↓reduceIte]
  · by_cases hackf : ((seg.flags &&& arrive.ACK) != 0#u8) = true
    · simp only [hackf, ↓reduceIte]
      rw [hlift, bind_ok]
      simp only [hgood, Bool.false_eq_true, ↓reduceIte]
      rw [TcpLayerHas.has_eq, bind_ok]
      simp only [hrst, hnacc, Bool.false_eq_true, ↓reduceIte]
    · simp only [hackf, Bool.false_eq_true, ↓reduceIte]
      rw [TcpLayerHas.has_eq, bind_ok]
      simp only [hrst, ↓reduceIte]

/-- Fourth/fifth check: neither `SYN` nor `RST` (and no unacceptable `ACK`): dropped; the
row only owes a pull. -/
theorem arrive_syn_sent_noSyn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hnrst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hnsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (hgood : ((seg.flags &&& arrive.ACK) != 0#u8) = true →
      ((ack <= c.send.iss) || (ack > c.send.max)) = false) :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (arrive.Reply.None, { c with owes := true }) := by
  unfold arrive.Conn.arrive_syn_sent
  rw [TcpLayerHas.has_eq, bind_ok]
  by_cases hackf : ((seg.flags &&& arrive.ACK) != 0#u8) = true
  · simp only [hackf, ↓reduceIte]
    rw [hlift, bind_ok]
    simp only [hgood hackf, Bool.false_eq_true, ↓reduceIte]
    rw [TcpLayerHas.has_eq, bind_ok]
    simp only [hnrst, Bool.false_eq_true, ↓reduceIte]
    rw [TcpLayerHas.has_eq, bind_ok]
    simp only [hnsyn, Bool.false_eq_true, ↓reduceIte]
  · simp only [hackf, Bool.false_eq_true, ↓reduceIte]
    rw [TcpLayerHas.has_eq, bind_ok]
    simp only [hnrst, Bool.false_eq_true, ↓reduceIte]
    rw [TcpLayerHas.has_eq, bind_ok]
    simp only [hnsyn, Bool.false_eq_true, ↓reduceIte]

end TcpLayerTopHandshakeSynSentTake
