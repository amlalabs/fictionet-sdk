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
import TcpLayer.Effect.Arrive.ArriveSynSent
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.EchoesUnsent
import TcpLayer.Effect.Arrive.ResetFor
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.ArriveRowWithMtu
import TcpLayer.Effect.User.SynUnsent

/-! # Phase 1 (`Handshake`), SYN-SENT arrival: host-step `*_spec` lemmas

Exact `*_spec` lemmas, each the only place its function's body is unfolded,
for the host functions a segment for a `SynSent` row runs through:

* `TcpLayerHas.has_eq`: `arrive.has`.
* `row_would_owe_reset_synSent_spec`: `Tcp.row_would_owe_reset` on a
  `SynSent` slot (RFC 9293 section 3.10.7.3, the unacceptable-ACK reset).
* `syn_unsent_synSent_spec`: `user.Conn.syn_unsent` in `SynSent`.
* `arrive_row_with_synSent_spec`: `arrive_row_with_mtu` on a `SynSent` row whose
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
              (((ack <= row.send.iss) || (ack > row.send.max)) ||
                TcpEffect.echoesUnsent row seg.stamps)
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
  rw [TcpEffect.syn_unsent_eq]
  have state : c.incarnation.state = .SynSent := hst
  unfold TcpEffect.synUnsent
  cases c.incarnation.isn <;> simp [state]

/-! ## `arrive_row_with_mtu` on a quiet `SynSent` row -/

/-- An issued SYN or an incoming ACK bypasses initial sequence seating. -/
theorem arrive_row_with_synSent_without_seating {mtu : U32} {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Std.Array U8 32#usize) {micros : Std.U64}
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce twOffers : Bool) (now : U64)
    (hnow : row.now = now)
    (hwake : seq.reached row.timers.wake now = ok false)
    (hst : row.state = .SynSent)
    (noSeating : row.send.iss.val < row.send.max.val ∨ ((seg.flags &&& arrive.ACK) != 0#u8) = true) :
    arrive_row_with_mtu bR bM eR eM row key micros decoded seg bytes net sp dp ce twOffers now mtu =
      TcpEffect.thenWaits (arrive.Conn.arrive_syn_sent bR bM eR eM row decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted seg bytes
        row.agreed.receive_shift) := by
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
  simp only [TcpEffect.arrive_row_with_mtu_eq]
  have hng : ∀ x : U64, ¬ (x > x) := fun x h => Nat.lt_irrefl _ h
  simp only [hng, ↓reduceIte, bind_ok]
  rw [hwake, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  rw [unsentRun, bind_ok]
  simp only [TcpLayerHas.has_eq, bind_ok]
  rcases seating with noUnsent | ack
  · simp only [noUnsent, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
  · simp [ack, bind_ok]

theorem arrive_row_with_synSent_spec {mtu : U32} {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Std.Array U8 32#usize) {micros : Std.U64}
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce twOffers : Bool) (now : U64)
    (hnow : row.now = now)
    (hwake : seq.reached row.timers.wake now = ok false)
    (hst : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val) :
    arrive_row_with_mtu bR bM eR eM row key micros decoded seg bytes net sp dp ce twOffers now mtu =
      TcpEffect.thenWaits (arrive.Conn.arrive_syn_sent bR bM eR eM row decoded.options.mss
        decoded.options.window_scale decoded.options.sack_permitted seg bytes
        row.agreed.receive_shift) :=
  arrive_row_with_synSent_without_seating bR bM eR eM row key decoded seg bytes net sp dp ce twOffers now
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
  have isAck := bne_iff_ne.mp hackf
  have hreset := TcpEffect.reset_for_with_ack isAck
  have hout : ack ≤ c.incarnation.send.iss ∨ c.incarnation.send.max < ack := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt] at hbad
    exact hbad
  exact (TcpEffect.arrive_syn_sent_effect bR bM eR eM c mss ws sack_perm seg bytes shift _).mpr
    (.unacceptable_ack (bne_iff_ne.mp hackf) hlift hout hreset)

/-- Unsent timestamp echo with an in-range `ACK`: a reset `<SEQ=SEG.ACK><CTL=RST>`
unless the segment is itself a reset; the row stays in `SYN-SENT` with `owes := true`. -/
theorem arrive_syn_sent_unsentEcho_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    (hackf : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hgood : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (hunsent : TcpEffect.echoesUnsent c seg.stamps = true) :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok ((if ((seg.flags &&& arrive.RST) != 0#u8) = true then arrive.Reply.None
           else arrive.Reply.Reset seg.ack), { c with owes := true }) := by
  have hbounds : c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt] at hgood
    exact ⟨Nat.lt_of_not_le hgood.1, Nat.le_of_not_lt hgood.2⟩
  have isAck := bne_iff_ne.mp hackf
  exact (TcpEffect.arrive_syn_sent_effect bR bM eR eM c mss ws sack_perm seg bytes shift _).mpr
    (.unsent_echo isAck hlift hbounds.1 hbounds.2 hunsent (TcpEffect.reset_for_with_ack isAck))

/-- Second check with an acceptable `ACK` and valid timestamp echo: a `RST` closes
the connection (`reset`). -/
theorem arrive_syn_sent_rstAck_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (ack : U64)
    (hackf : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hgood : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (hecho : TcpEffect.echoesUnsent c seg.stamps = false)
    (hrst : ((seg.flags &&& arrive.RST) != 0#u8) = true)
    (hacc : ((c.send.una < ack) && (ack <= c.send.max)) = true)
    {c' : conn.Conn B E}
    (hreset : arrive.Conn.reset bR bM eR eM { c with owes := true } = ok c') :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (arrive.Reply.None, c') := by
  have hbounds : c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt] at hgood
    exact ⟨Nat.lt_of_not_le hgood.1, Nat.le_of_not_lt hgood.2⟩
  have huna : decide (c.incarnation.send.una < ack) = true := by
    simp only [Bool.and_eq_true] at hacc
    exact hacc.1
  have hstatus : TcpEffect.SynSentAckStatus c seg.flags seg.ack seg.stamps true := by
    rw [← huna]
    exact .ack (bne_iff_ne.mp hackf) hlift hbounds.1 hbounds.2 hecho
  exact (TcpEffect.arrive_syn_sent_effect bR bM eR eM c mss ws sack_perm seg bytes shift _).mpr
    (.rst_reset hstatus (bne_iff_ne.mp hrst) hreset)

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
  rcases hnot with hna | ⟨hgood, hnacc⟩
  · have hna0 : (seg.flags &&& arrive.ACK) = 0#u8 := by simpa [bne_eq_false_iff_eq] using hna
    exact (TcpEffect.arrive_syn_sent_effect bR bM eR eM c mss ws sack_perm seg bytes shift _).mpr
      (.rst_ignored (.no_ack hna0) (bne_iff_ne.mp hrst))
  · by_cases hackf : ((seg.flags &&& arrive.ACK) != 0#u8) = true
    · have hbounds : c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt] at hgood
        exact ⟨Nat.lt_of_not_le hgood.1, Nat.le_of_not_lt hgood.2⟩
      cases hecho : TcpEffect.echoesUnsent c seg.stamps with
      | true =>
        exact (TcpEffect.arrive_syn_sent_effect bR bM eR eM c mss ws sack_perm seg bytes shift _).mpr
          (.unsent_echo (bne_iff_ne.mp hackf) hlift hbounds.1 hbounds.2 hecho
            (TcpEffect.reset_for_rst (bne_iff_ne.mp hrst)))
      | false =>
        have huna_f : decide (c.incarnation.send.una < ack) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnacc
          exact decide_eq_false (hnacc.resolve_right (not_not.mpr hbounds.2))
        have hstatus : TcpEffect.SynSentAckStatus c seg.flags seg.ack seg.stamps false := by
          rw [← huna_f]
          exact .ack (bne_iff_ne.mp hackf) hlift hbounds.1 hbounds.2 hecho
        exact (TcpEffect.arrive_syn_sent_effect bR bM eR eM c mss ws sack_perm seg bytes shift _).mpr
          (.rst_ignored hstatus (bne_iff_ne.mp hrst))
    · have hna0 : (seg.flags &&& arrive.ACK) = 0#u8 := by
        simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hackf
      exact (TcpEffect.arrive_syn_sent_effect bR bM eR eM c mss ws sack_perm seg bytes shift _).mpr
        (.rst_ignored (.no_ack hna0) (bne_iff_ne.mp hrst))

/-- Fourth/fifth check: neither `SYN` nor `RST` (and no unacceptable `ACK` or unsent
timestamp echo): dropped; the row only owes a pull. -/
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
      ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (hecho : ((seg.flags &&& arrive.ACK) != 0#u8) = true →
      TcpEffect.echoesUnsent c seg.stamps = false) :
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (arrive.Reply.None, { c with owes := true }) := by
  have hnrst0 : (seg.flags &&& arrive.RST) = 0#u8 := by simpa [bne_eq_false_iff_eq] using hnrst
  have hnsyn0 : (seg.flags &&& arrive.SYN) = 0#u8 := by simpa [bne_eq_false_iff_eq] using hnsyn
  by_cases hackf : ((seg.flags &&& arrive.ACK) != 0#u8) = true
  · have hgood' := hgood hackf
    have hbounds : c.incarnation.send.iss < ack ∧ ack ≤ c.incarnation.send.max := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt] at hgood'
      exact ⟨Nat.lt_of_not_le hgood'.1, Nat.le_of_not_lt hgood'.2⟩
    exact (TcpEffect.arrive_syn_sent_effect bR bM eR eM c mss ws sack_perm seg bytes shift _).mpr
      (.no_syn (.ack (bne_iff_ne.mp hackf) hlift hbounds.1 hbounds.2 (hecho hackf)) hnrst0 hnsyn0)
  · have hna0 : (seg.flags &&& arrive.ACK) = 0#u8 := by
      simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hackf
    exact (TcpEffect.arrive_syn_sent_effect bR bM eR eM c mss ws sack_perm seg bytes shift _).mpr
      (.no_syn (.no_ack hna0) hnrst0 hnsyn0)

end TcpLayerTopHandshakeSynSentTake
