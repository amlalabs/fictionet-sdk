import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Step
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Recv.PeerOctetsSynText
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Recv.PeerOctetsSynTextFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc synAckInc_proto synAckInc_agreed
  synAckInc_entries)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields
open TcpLayerTopHandshakeSynSentEstTextRecv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextRow

/-! # SYN-SENT `<SYN,ACK>` carrying text: the match of the new row (`TcpLayerTopHandshakeSynSentEstTextRow`)

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN,ACK>` whose ACK
acknowledges our SYN moves the row to ESTABLISHED, and "If there are other
controls or text in the segment, then continue processing at the sixth step
under Section 3.10.7.4 where the URG bit is checked". Data on the `<SYN,ACK>`
is queued and acknowledged (section 3.10.7.4, seventh check: "Once in the
ESTABLISHED state, it is possible to deliver segment data to user RECEIVE
buffers"). The log takes the SYN and its text as one event
(`TcpLayerTopHandshakeSynSentEstTextRecv`).

For a `<SYN,ACK>` with text and neither URG nor FIN, `synAck_plain_rowMatchesInc`
gives the match of the row `after` that `arrive_text` leaves on the
ESTABLISHED row `offered` of the steps before the text (`SynAckRowFacts`):
the fields that read only what `arrive_text` keeps come from `offered`
(`plain_part_same`); RCV.NXT, the receive buffer, the unacknowledged count and
the owed ACK are read from `after`:

* `synAck_text_rcv_sync`: RCV.NXT = SEG.SEQ + 1 + k, no FIN, nothing queued;
* `synAck_text_recv_buf_bytes`: the buffer holds the k octets of the text the
  receive state passed, in order, each accepted;
* `synAck_text_ack_allowance_sync`, `synAck_text_ack_timer_unacked`: at most
  the one segment counted unacknowledged;
* `ts_sync_of_next_le`: `ts_sync` carries to a row whose RCV.NXT only grew.

The nine fields of `synAckNine` (`synAckTen` without `rcv_sync`) are named
inputs for `offered`, with the producer `synAck_nine`.
-/

/-- The parts of a row `arrive_text` writes for a `<SYN,ACK>` with text and
neither URG nor FIN. -/
def plainChanged : List Part := [.recvNext, .recvUnack, .recvBuffer, .ackOwed, .timersAck]

theorem plainChanged_sub : ∀ p ∈ plainChanged,
    p ∈ TcpLayerTopHandshakeSynSentEstStep.synAckTextChanged := by decide

/-- The fields of `synAckTen` other than `rcv_sync`: for a `<SYN,ACK>` with
text they are read of the row before the text. -/
def synAckNine : List Fld :=
  [.no_pending_obl, .agreed_scaling_sync, .agreed_sack_sync, .agreed_sync, .ts_sync, .cong_sync,
    .ecn_sync, .alive_sync, .rto_sync, .karn_sync]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The row `after` is `offered` with at most RCV.NXT, the unacknowledged
count, the receive buffer, the owed ACK, the timers and the change flag
written, the retransmission timer kept: every part outside `plainChanged` is
kept. -/
theorem plain_part_same {offered after : conn.Conn Bf Rn}
    (hA : after = { offered with
      changed := after.changed
      incarnation.ack_owed := after.ack_owed
      incarnation.timers := after.timers
      incarnation.recv := { offered.recv with
        next := after.recv.next, unacknowledged := after.recv.unacknowledged }
      recv_buffer := after.recv_buffer })
    (hrt : after.timers.retransmit = offered.timers.retransmit) :
    ∀ p, p ∉ plainChanged → p.Same offered after := by
  intro p hp
  cases p <;> first
    | exact absurd (by decide) hp
    | exact hrt
    | (rw [hA]; simp [Part.Same, hrt, TcpLayerUser.connSynTimestampOffer])

/-- `ts_sync` carries to a row that keeps every part it reads but RCV.NXT, and
whose RCV.NXT only grew. -/
theorem ts_sync_of_next_le {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : ∀ p ∈ Fld.rowReads .ts_sync, p ≠ .recvNext → p.Same row row')
    (hle : row.recv.next.val ≤ row'.recv.next.val)
    (h : Fld.ts_sync.holds deviceMtu lwB lwE l nm row inc) :
    Fld.ts_sync.holds deviceMtu lwB lwE l nm row' inc := by
  have est : row'.state = row.state := hs .state (by decide) (by decide)
  have eag : row'.agreed = row.agreed := hs .agreed (by decide) (by decide)
  have ets : row'.send_cold.ts_bytes = row.send_cold.ts_bytes ∧
      row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := hs .sendColdTs (by decide) (by decide)
  have enow : row.now.val ≤ row'.now.val := hs .now (by decide) (by decide)
  have etr : row'.ts_recent = row.ts_recent := hs .tsRecent (by decide) (by decide)
  have elas : row'.last_ack_sent = row.last_ack_sent := hs .lastAckSent (by decide) (by decide)
  have erts : row'.recv_cold.ts_recent_at = row.recv_cold.ts_recent_at :=
    hs .recvColdTs (by decide) (by decide)
  have eed : row'.recv.edge = row.recv.edge := hs .recvEdge (by decide) (by decide)
  dsimp only [Fld.holds] at h ⊢
  intro hft hstamps
  rw [est] at hft
  rw [eag] at hstamps
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h hft hstamps
  refine ⟨fun hss => p1 (by rw [← est]; exact hss), by rw [ets.1]; exact p2,
    by rw [ets.2]; exact le_trans p3 enow, p4, by rw [ets.1, ets.2]; exact p5,
    by rw [ets.2]; exact p6, fun tc htc => ?_⟩
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := p7 tc htc
  refine ⟨by rw [etr]; exact q1, by rw [elas]; exact q2, by rw [erts]; exact q3,
    fun hv => ?_, by rw [elas]; omega, by rw [eed, elas]; exact q6⟩
  have := q4 hv
  rw [erts]
  omega

/-- `ack_allowance_sync` with at most one segment counted unacknowledged: the
`<SYN,ACK>` is a segment to acknowledge. -/
theorem synAck_text_ack_allowance_sync {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (hunack : row.recv.unacknowledged.val ≤ 1) (answered : x.replyWithheld = false) :
    Fld.ack_allowance_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, ackAllowance_snoc_rx _ _ _ answered]
  intro _ _
  refine ⟨?_, fun h => (by cases h), fun _ => Or.inl ?_⟩
  · split <;> omega
  · split <;> omega

/-- `ack_timer_unacked`: the delayed-ACK timer is set only with a segment
counted unacknowledged. -/
theorem synAck_text_ack_timer_unacked {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (h : row.timers.ack = seq.FAR ∨ 0 < row.recv.unacknowledged.val) :
    Fld.ack_timer_unacked.holds deviceMtu lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ _ hne
  rcases h with h | h
  · exact absurd h hne
  · exact h

/-- The sequence number of a position past IRS = SEG.SEQ, in both forms. -/
theorem ofNat_irs_add {s : UInt32} {irs : Nat} (hseqw : s = UInt32.ofNat irs) (k : Nat) :
    UInt32.ofNat (s.toNat + 1 + k) = UInt32.ofNat (irs + 1 + k) := by
  apply UInt32.toNat_inj.mp
  rw [hseqw]
  simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
  omega

/-- `rcv_sync` after a `<SYN,ACK>` whose first `k` octets of text were taken:
RCV.NXT = SEG.SEQ + 1 + k, no FIN, no ACK sent yet, nothing queued (RFC 9293
sections 3.10.7.3 and 3.10.7.4, seventh check). -/
theorem synAck_text_rcv_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {k : Nat}
    (hnp : NoProc inc.proto) (htaken : x.taken = true) (hfinx : x.seg.header.flags.fin = false)
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648)
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hq : x.d.queued = []) (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hseqw : x.seg.header.seq = UInt32.ofNat row.recv.irs.val)
    (hnext : row.recv.next.val = row.recv.irs.val + 1 + k)
    (hfin : row.recv.fin = false) (hkf : keptPeerFin row = none) :
    Fld.rcv_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hrs := receiveState_synText hnp htaken hfinx hpos hk hest
  have hsa' := sentAcks_synAck (a' := a') (x := x) hnp hsa0
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _ _
  refine ⟨_, hrs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show UInt32.ofNat (x.seg.header.seq.toNat + 1 + k) = UInt32.ofNat row.recv.next.val
    rw [hnext, ofNat_irs_add hseqw]
  · show false = row.recv.fin
    rw [hfin]
  · intro _
    show (none : Option UInt32) = keptPeerFin row
    rw [hkf]
  · rw [peerFinSeq_synText hnp htaken hfinx hpos hk hest, hfin]
    rfl
  · intro w hw
    rw [hsa'] at hw
    cases hw
  · intro sa hsa
    rw [hsa'] at hsa
    cases hsa
  · intro y hy
    have hy' : y ∈ x.d.queued := hy
    rw [hq] at hy'
    cases hy'

/-- `recv_buf_bytes` after a `<SYN,ACK>` whose first `k` octets of text were
taken: nothing delivered yet, the buffer holds those `k` octets in order, each
the peer's octet at its offset and accepted. -/
theorem synAck_text_recv_buf_bytes {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {k : Nat} {bytes : Slice U8} {at_ : Nat}
    (hnp : NoProc inc.proto) (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true)
    (hfinx : x.seg.header.flags.fin = false)
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hd : x.seg.data.length < 4294967296)
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hrs : receivedStream (entries inc.log) = [])
    (hdata : ∀ j, j < k → x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (at_ + j) 0#u8).val)
    (hlen : row.recv_buffer.len.val = k)
    (hbytes : ∀ j, j < k →
      ringByteAt lwB row.recv_buffer j = UInt8.ofNat (bytes.val.getD (at_ + j) 0#u8).val)
    (hfin : row.recv.fin = false)
    (hnext : row.recv.next.val = row.recv.irs.val + 1 + k)
    (hsig : row.recv_cold.urgent_signaled = false) :
    Fld.recv_buf_bytes.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs,
    rcvdData_synText hnp htaken hfinx hpos hk hest, hlen, hfin, hsig]
  intro _ _
  refine ⟨by simp, by simp [hnext], fun h => (by cases h), fun _ j hj => ?_⟩
  simp only [List.length_nil, Nat.zero_add]
  rw [hbytes j hj, ← hdata j hj]
  exact ⟨peerOctets_synText hnp htaken hsyn hfinx hpos hk hkd hd hest j hj,
    acceptedBytes_synText hnp htaken hsyn hfinx hpos hk hkd hest j hj⟩

/-- `unacked_rx_le` after a `<SYN,ACK>` taken in SYN-SENT: no arrival of the SYN-SENT log
was taken, so the `<SYN,ACK>` is the only one that may wait for our acknowledgment; it left
RCV.NXT where the new row's `rcv_sync` puts it, and the right edge is at most 2^30 past it. -/
theorem synAck_unacked_rx_le {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c row : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hstR : row.state ≠ .SynSent)
    (hrcv : Fld.rcv_sync.holds deviceMtu lwB lwE l' nm' row (synAckInc inc a' x m rtt cg urg))
    (hwin : row.recv.edge.val ≤ row.recv.next.val + 1073741824) :
    Fld.unacked_rx_le.holds deviceMtu lwB lwE l' nm' row (synAckInc inc a' x m rtt cg urg) := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto] at hrcv ⊢
  refine TcpLayerTopInv.unackedRxLe_arrival hm.unacked_rx_le (fun _ => hft) (fun h => absurd h hstR)
    (fun h => absurd hst h) x [] (by simp) (fun _ h => by cases h) (fun h => absurd h hstR) ?_
    (fun _ => by have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl; omega)
  intro hftR _
  obtain ⟨rs, h1, h2, -⟩ := hrcv hftR hstR
  exact ⟨rs, by simpa using h1, h2⟩

end

/-- The parts of a row `arrive_text` writes for a `<SYN,ACK>` with URG and no
FIN: `plainChanged` and the urgent pointer with its signal. -/
def urgChanged : List Part :=
  [.recvNext, .recvUnack, .recvBuffer, .ackOwed, .timersAck, .recvUrgent, .recvColdUrgent,
    .recvColdLast]

theorem urgChanged_sub : ∀ p ∈ urgChanged,
    p ∈ TcpLayerTopHandshakeSynSentEstStep.synAckTextChanged := by decide

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- With URG `arrive_text` also writes RCV.UP, the urgent signal and consumed
mark, the reports and the cold mask: every part outside `urgChanged` is kept. -/
theorem urg_part_same {offered after : conn.Conn Bf Rn}
    (hA : after = { offered with
      changed := after.changed
      incarnation.ack_owed := after.ack_owed
      incarnation.timers := after.timers
      incarnation.cold_mask := after.cold_mask
      incarnation.recv := { offered.recv with
        next := after.recv.next, unacknowledged := after.recv.unacknowledged,
        urgent := after.recv.urgent }
      incarnation.recv_cold := after.recv_cold
      recv_buffer := after.recv_buffer
      reports := after.reports })
    (hrt : after.timers.retransmit = offered.timers.retransmit)
    (hts : after.recv_cold.ts_recent_at = offered.recv_cold.ts_recent_at)
    (hef : after.recv_cold.early_fin = offered.recv_cold.early_fin)
    (hinv : after.recv_cold.invalid_ack_at = offered.recv_cold.invalid_ack_at) :
    ∀ p, p ∉ urgChanged → p.Same offered after := by
  intro p hp
  cases p <;> first
    | exact absurd (by decide) hp
    | exact hrt
    | exact hts
    | exact hef
    | exact hinv
    | (rw [hA]; simp [Part.Same, hrt, TcpLayerUser.connSynTimestampOffer])

/-- `rx_urgent_sync` with the receive urgent pointer `v` octets past
SEG.SEQ + 1: RCV.UP there, the user signaled only past offset 0 (nothing is
delivered yet). -/
theorem synAck_text_rx_urgent_sync {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat} {v : Nat}
    (hrs : receivedStream (entries inc.log) = [])
    (hupv : rcvUpOffset a' (inc.proto ++ [.received x]) = some v)
    (hurgA : row.recv.urgent.val = row.recv.irs.val + 1 + v)
    (hsigA : row.recv_cold.urgent_signaled = true ↔ 0 < v) :
    Fld.rx_urgent_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs, hupv]
  intro _ _ _
  refine ⟨(fun h => by simp at h), fun w hw => ?_⟩
  obtain rfl := Option.some.inj hw
  refine ⟨hurgA, fun hle => ?_⟩
  simp only [List.length_nil] at hle
  cases hs : row.recv_cold.urgent_signaled
  · rfl
  · have := hsigA.mp hs
    omega

/-- `rx_urgent_floor` with the receive urgent pointer `v` octets past
SEG.SEQ + 1. -/
theorem synAck_text_rx_urgent_floor {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat} {v : Nat}
    (hrs : receivedStream (entries inc.log) = [])
    (hupv : rcvUpOffset a' (inc.proto ++ [.received x]) = some v)
    (hfloor : row.recv.irs.val + 1 ≤ row.recv.urgent.val)
    (hsigA : row.recv_cold.urgent_signaled = true ↔ 0 < v) :
    Fld.rx_urgent_floor.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs, hupv]
  intro _ _ _
  refine ⟨hfloor, fun hs w hw => ?_⟩
  obtain rfl := Option.some.inj hw
  simp only [List.length_nil]
  by_contra hlt
  have := hsigA.mpr (by omega)
  rw [hs] at this
  cases this

/-- `rcv_sync` after a `<SYN,ACK>` whose first `k` octets of text were taken:
RCV.NXT = SEG.SEQ + 1 + k, no FIN, no ACK sent yet, nothing queued (RFC 9293
sections 3.10.7.3 and 3.10.7.4, seventh check). -/
theorem synAck_textOff_rcv_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {k : Nat}
    (hnp : NoProc inc.proto) (htaken : x.taken = true)
    (hoff : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648)
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hq : x.d.queued = []) (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hseqw : x.seg.header.seq = UInt32.ofNat row.recv.irs.val)
    (hnext : row.recv.next.val = row.recv.irs.val + 1 + k)
    (hfin : row.recv.fin = false) (hkf : keptPeerFin row = none) :
    Fld.rcv_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hrs := receiveState_synText' hnp htaken hoff hpos hk hest
  have hsa' := sentAcks_synAck (a' := a') (x := x) hnp hsa0
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _ _
  refine ⟨_, hrs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show UInt32.ofNat (x.seg.header.seq.toNat + 1 + k) = UInt32.ofNat row.recv.next.val
    rw [hnext, ofNat_irs_add hseqw]
  · show false = row.recv.fin
    rw [hfin]
  · intro _
    show (none : Option UInt32) = keptPeerFin row
    rw [hkf]
  · rw [peerFinSeq_synText' hnp htaken hoff hpos hk hest, hfin]
    rfl
  · intro w hw
    rw [hsa'] at hw
    cases hw
  · intro sa hsa
    rw [hsa'] at hsa
    cases hsa
  · intro y hy
    have hy' : y ∈ x.d.queued := hy
    rw [hq] at hy'
    cases hy'

/-- `synAck_text_recv_buf_bytes'` for a `<SYN,ACK>` whose FIN, if any, lies
outside the positions the log takes (`hoff`). -/
theorem synAck_textOff_recv_buf_bytes' {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {k : Nat} {bytes : Slice U8} {at_ : Nat}
    (hnp : NoProc inc.proto) (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true)
    (hoff : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hd : x.seg.data.length < 4294967296)
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hrs : receivedStream (entries inc.log) = [])
    (hdata : ∀ j, j < k → x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (at_ + j) 0#u8).val)
    (hlen : row.recv_buffer.len.val = k)
    (hbytes : ∀ j, j < k →
      ringByteAt lwB row.recv_buffer j = UInt8.ofNat (bytes.val.getD (at_ + j) 0#u8).val)
    (hfin : row.recv.fin = false)
    (hnext : row.recv.next.val = row.recv.irs.val + 1 + k)
    (hcons : row.recv_cold.urgent_signaled = true →
      row.recv_cold.consumed.val = row.recv.irs.val + 1) :
    Fld.recv_buf_bytes.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs,
    rcvdData_synText' hnp htaken hoff hpos hk hest, hlen, hfin]
  intro _ _
  refine ⟨by simp, by simp [hnext], fun h _ => by simp [hcons h], fun _ j hj => ?_⟩
  simp only [List.length_nil, Nat.zero_add]
  rw [hbytes j hj, ← hdata j hj]
  exact ⟨peerOctets_synText' hnp htaken hsyn hoff hpos hk hkd hd hest j hj,
    acceptedBytes_synText' hnp htaken hsyn hoff hpos hk hkd hest j hj⟩

end

/-! ## A `<SYN,ACK>` whose text and FIN fit the window -/

/-- The parts of a row `arrive_text` and `arrive_fin` write for a `<SYN,ACK>`
with FIN in the window, besides the state. -/
def finChanged : List Part :=
  [.recvNext, .recvUnack, .recvBuffer, .ackOwed, .timersAck, .recvFin, .recvEarly]

/-- The fields read of the row before the text that carry from ESTABLISHED to
CLOSE-WAIT. -/
def swapFields : List Fld :=
  [.no_pending_obl, .agreed_scaling_sync, .agreed_sack_sync, .snd_sync, .edge_sync,
    .rx_ack_window_sync,
    .agreed_sync, .ts_sync,
    .cong_sync, .ecn_sync, .receive_mss_ok, .device_mss_sync, .smss_le_send_mss, .alive_sync, .retrans_sync, .window_probe_sync, .rto_sync,
    .retrans_timer_ge_lastSend, .karn_sync, .sent_before, .written_eq, .send_buf_bytes,
    .repair_sack_sync]

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The fields of `swapFields` read the state only where ESTABLISHED and
CLOSE-WAIT agree (both have a four-tuple, neither is SYN-SENT nor TIME-WAIT). -/
theorem fld_closeWait_of_est {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (f : Fld) (hf : f ∈ swapFields) (hst : row.state = .Established)
    (h : f.holds deviceMtu lwB lwE l nm row inc) :
    f.holds deviceMtu lwB lwE l nm { row with incarnation.state := .CloseWait } inc := by
  simp only [swapFields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  all_goals first
    | exact WindowProbeSync.row_frame h (fun _ _ => by rw [hst]; exact ⟨trivial, nofun⟩) rfl
        (TcpEffect.probing_frame rfl rfl)
    | (simp only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
        rowRepairHistory, textStart] at h ⊢
       rw [hst] at h
       simpa [HasFourTuple, KeepAliveRests, TcpEffect.KeepAliveEligible] using h)

/-- `ts_sync` carries to a row in CLOSE-WAIT that keeps every part it reads
but RCV.NXT and the state, from an ESTABLISHED row, RCV.NXT only grown. -/
theorem ts_sync_closeWait {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row mid : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : ∀ p ∈ Fld.rowReads .ts_sync, p ≠ .recvNext → p.Same row mid)
    (hle : row.recv.next.val ≤ mid.recv.next.val) (hst : mid.state = .Established)
    (h : Fld.ts_sync.holds deviceMtu lwB lwE l nm row inc) :
    Fld.ts_sync.holds deviceMtu lwB lwE l nm { mid with incarnation.state := .CloseWait } inc :=
  fld_closeWait_of_est .ts_sync (by decide) hst (ts_sync_of_next_le hs hle h)

/-- `rcv_sync` after a `<SYN,ACK>` whose `d` octets of text and FIN were taken:
RCV.NXT past the FIN, the FIN done, no ACK sent yet, nothing queued (RFC 9293
section 3.10.7.4, eighth check). -/
theorem synAck_textFin_rcv_sync {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {d : Nat}
    (hnp : NoProc inc.proto) (htaken : x.taken = true) (hfinx : x.seg.header.flags.fin = true)
    (hlenx : x.seg.segLen = d + 2)
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hq : x.d.queued = []) (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hseqw : x.seg.header.seq = UInt32.ofNat row.recv.irs.val)
    (hnext : row.recv.next.val = row.recv.irs.val + 1 + (d + 1))
    (hfin : row.recv.fin = true) :
    Fld.rcv_sync.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  have hrs := receiveState_synTextFin hnp htaken hfinx hlenx hpos hd hest
  have hsa' := sentAcks_synAck (a' := a') (x := x) hnp hsa0
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto]
  intro _ _
  refine ⟨_, hrs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show UInt32.ofNat (x.seg.header.seq.toNat + 1 + (d + 1)) = UInt32.ofNat row.recv.next.val
    rw [hnext, ofNat_irs_add hseqw]
  · show true = row.recv.fin
    rw [hfin]
  · intro hf
    rw [hfin] at hf
    cases hf
  · rw [peerFinSeq_synTextFin hnp htaken hfinx hlenx hpos hd hest, hfin]
    rfl
  · intro w hw
    rw [hsa'] at hw
    cases hw
  · intro sa hsa
    rw [hsa'] at hsa
    cases hsa
  · intro y hy
    have hy' : y ∈ x.d.queued := hy
    rw [hq] at hy'
    cases hy'

/-- `recv_buf_bytes` after such a `<SYN,ACK>`: the buffer holds its `d` octets
of text, RCV.NXT one past them for the FIN. -/
theorem synAck_textFin_recv_buf_bytes {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {d : Nat} {bytes : Slice U8} {at_ : Nat}
    (hnp : NoProc inc.proto) (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true)
    (hfinx : x.seg.header.flags.fin = true)
    (hdd : x.seg.data.length = d) (hlenx : x.seg.segLen = d + 2)
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hrs : receivedStream (entries inc.log) = [])
    (hdata : ∀ j, j < d → x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (at_ + j) 0#u8).val)
    (hlen : row.recv_buffer.len.val = d)
    (hbytes : ∀ j, j < d →
      ringByteAt lwB row.recv_buffer j = UInt8.ofNat (bytes.val.getD (at_ + j) 0#u8).val)
    (hfin : row.recv.fin = true)
    (hnext : row.recv.next.val = row.recv.irs.val + 1 + (d + 1)) :
    Fld.recv_buf_bytes.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs,
    rcvdData_synTextFin hnp htaken hfinx hlenx hpos hd hest, hlen, hfin]
  intro _ _
  refine ⟨by simp, by simp only [hnext, ↓reduceIte]; omega, (fun _ hf => by cases hf), fun _ j hj => ?_⟩
  simp only [List.length_nil, Nat.zero_add]
  rw [hbytes j hj, ← hdata j hj]
  exact ⟨peerOctets_synTextFin hnp htaken hsyn hfinx hdd hlenx hpos hd hest j hj,
    acceptedBytes_synTextFin hnp htaken hsyn hfinx hdd hlenx hpos hd hest j hj⟩

/-- `rx_urgent_sync` once the peer's FIN is taken: no condition. -/
theorem synAck_fin_rx_urgent_sync {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hfin : row.recv.fin = true) :
    Fld.rx_urgent_sync.holds deviceMtu lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ _ hf
  rw [hfin] at hf
  cases hf

/-- `rx_urgent_floor` once the peer's FIN is taken: no condition. -/
theorem synAck_fin_rx_urgent_floor {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hfin : row.recv.fin = true) :
    Fld.rx_urgent_floor.holds deviceMtu lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ _ hf
  rw [hfin] at hf
  cases hf

/-- No peer FIN is kept out of order once it was taken. -/
theorem keptPeerFin_of_fin {row : conn.Conn Bf Rn} (hfin : row.recv.fin = true) :
    keptPeerFin row = none := by
  unfold keptPeerFin
  rw [hfin]
  simp

end

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The parts a `<SYN,ACK>` with URG and a FIN in the window writes:
`finChanged` and the urgent pointer with its signal. -/
def finUrgChanged : List Part := finChanged ++ [.recvUrgent, .recvColdUrgent, .recvColdLast]

theorem finUrgChanged_sub : ∀ p ∈ finUrgChanged,
    p ∈ TcpLayerTopHandshakeSynSentEstStep.synAckTextChanged := by decide

end

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-! ## A FIN outside the window -/

/-- `recv_buf_bytes` after a `<SYN,ACK>` whose first `k` octets of text were
taken: nothing delivered yet, the buffer holds those `k` octets in order, each
the peer's octet at its offset and accepted. -/
theorem synAck_textOff_recv_buf_bytes {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {a' : Agreed}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    {k : Nat} {bytes : Slice U8} {at_ : Nat}
    (hnp : NoProc inc.proto) (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true)
    (hoff : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hd : x.seg.data.length < 4294967296)
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hrs : receivedStream (entries inc.log) = [])
    (hdata : ∀ j, j < k → x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (at_ + j) 0#u8).val)
    (hlen : row.recv_buffer.len.val = k)
    (hbytes : ∀ j, j < k →
      ringByteAt lwB row.recv_buffer j = UInt8.ofNat (bytes.val.getD (at_ + j) 0#u8).val)
    (hfin : row.recv.fin = false)
    (hnext : row.recv.next.val = row.recv.irs.val + 1 + k)
    (hsig : row.recv_cold.urgent_signaled = false) :
    Fld.recv_buf_bytes.holds deviceMtu lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs,
    rcvdData_synText' hnp htaken hoff hpos hk hest, hlen, hfin, hsig]
  intro _ _
  refine ⟨by simp, by simp [hnext], fun h => (by cases h), fun _ j hj => ?_⟩
  simp only [List.length_nil, Nat.zero_add]
  rw [hbytes j hj, ← hdata j hj]
  exact ⟨peerOctets_synText' hnp htaken hsyn hoff hpos hk hkd hd hest j hj,
    acceptedBytes_synText' hnp htaken hsyn hoff hpos hk hkd hest j hj⟩

end

end TcpLayerTopHandshakeSynSentEstTextRow

#print axioms TcpLayerTopHandshakeSynSentEstTextRow.plain_part_same
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.ts_sync_of_next_le
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_text_rcv_sync
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_text_recv_buf_bytes
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_textOff_recv_buf_bytes'
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.fld_closeWait_of_est
