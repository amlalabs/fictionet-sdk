import TcpLayer.Lemmas.Stream.Closed
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Handshake.SynSent.Est.Bare
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.Recv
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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextRow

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
    (h : Fld.ts_sync.holds lwB lwE l nm row inc) :
    Fld.ts_sync.holds lwB lwE l nm row' inc := by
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
    (hunack : row.recv.unacknowledged.val ≤ 1) :
    Fld.ack_allowance_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, ackAllowance_snoc_rx]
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
    Fld.ack_timer_unacked.holds lwB lwE l' nm row inc' := by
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
    Fld.rcv_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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
    Fld.recv_buf_bytes.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs,
    rcvdData_synText hnp htaken hfinx hpos hk hest, hlen, hfin, hsig]
  intro _ _
  refine ⟨by simp, by simp [hnext], fun h => (by cases h), fun j hj => ?_⟩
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
    (hm : RowMatchesInc lwB lwE l nm c inc) (hst : c.state = .SynSent)
    (hstR : row.state ≠ .SynSent)
    (hrcv : Fld.rcv_sync.holds lwB lwE l' nm' row (synAckInc inc a' x m rtt cg urg))
    (hwin : row.recv.edge.val ≤ row.recv.next.val + 1073741824) :
    Fld.unacked_rx_le.holds lwB lwE l' nm' row (synAckInc inc a' x m rtt cg urg) := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto] at hrcv ⊢
  refine TcpLayerTopInv.unackedRxLe_arrival hm.unacked_rx_le (fun _ => hft) (fun h => absurd h hstR)
    (fun h => absurd hst h) x [] (by simp) (fun _ h => by cases h) (fun h => absurd h hstR) ?_
    (fun _ => by have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl; omega)
  intro hftR _
  obtain ⟨rs, h1, h2, -⟩ := hrcv hftR hstR
  exact ⟨rs, by simpa using h1, h2⟩

/-- The match of the ESTABLISHED row `after` that `arrive_text` leaves for a
`<SYN,ACK>` with text and neither URG nor FIN, on the row `offered` of the
steps before the text (`SynAckRowFacts`, its receive side `hrecv`). `after`
writes at most `plainChanged` (`hA`, `hrt`), took the first `k` octets of the
text (`hnext'`, `hlen'`, `hbytes'`), counted at most the segment
unacknowledged, and owes the ACK. `hpos` is the log's reading of the same `k`
octets. -/
theorem synAck_plain_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l es : List (CallsEv Msg)} {nm : Nat} {c offered after : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss edge : U64}
    {cgN : congestion.Congestion} {rttN : fictionet_core.rtt.Tcp} {kact : Bool}
    {bytes : Slice U8} {k : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss)
    (hearly0 : c.early.len = 0#usize)
    (hrfin0 : c.recv.fin = false)
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact
      offered)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false)
    (hrecv : offered.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := edge, irs := irs, urgent := nxt })
    (hearly : offered.early = c.early)
    (hnxt : nxt.val = irs.val + 1)
    (hedgeN : offered.recv.edge.val - nxt.val ≤ 1073741824)
    -- the text stage
    (hA : after = { offered with
      changed := after.changed
      incarnation.ack_owed := after.ack_owed
      incarnation.timers := after.timers
      incarnation.recv := { offered.recv with
        next := after.recv.next, unacknowledged := after.recv.unacknowledged }
      recv_buffer := after.recv_buffer })
    (hrt : after.timers.retransmit = offered.timers.retransmit)
    (hnext' : after.recv.next.val = nxt.val + k)
    (hlen' : after.recv_buffer.len.val = k)
    (hbytes' : ∀ j, j < k →
      ringByteAt lwB after.recv_buffer j = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hunack' : after.recv.unacknowledged.val ≤ 1)
    (hackt' : after.timers.ack = seq.FAR ∨ 0 < after.recv.unacknowledged.val)
    (hao' : after.ack_owed = true)
    (hkf : keptPeerFin after = none)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hph : phase inc.agreed inc.proto = .synSent)
    (hfin0 : ourFinSeq inc.proto = none)
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hurg : x.seg.header.flags.urg = false)
    (hsyn : x.seg.header.flags.syn = true) (hfinx : x.seg.header.flags.fin = false)
    (htaken : x.taken = true) (hq : x.d.queued = [])
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hd : x.seg.data.length < 4294967296)
    (hdata : ∀ j, j < k →
      x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hseqw : x.seg.header.seq = UInt32.ofNat irs.val)
    (hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from seg.window).val)
    (hwin : UInt16.ofNat seg.window.val = x.seg.header.window)
    (hv : ValidTraceUntimed cfgOf secret net 0 a' (inc.proto ++ [.received x]))
    (hest : established a' (inc.proto ++ [.received x]) = true)
    -- SYN-SENT row facts (`SynSentFresh`), named
    (hsig : c.recv_cold.urgent_signaled = false)
    (hnoOwed : owedReplies inc.agreed inc.proto = [])
    -- the nine fields of `synAckNine`, of the row before the text
    (hnine : ∀ f ∈ synAckNine,
      f.holds lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg))
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    RowMatchesInc lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg) := by
  have hsame := plain_part_same hA hrt
  have fr : ∀ f : Fld, (∀ p ∈ f.rowReads, p ∉ plainChanged) →
      f.holds lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg) →
      f.holds lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg) :=
    fun f hdj hf => Fld.row_frame f (fun p hp => hsame p (hdj p hp)) hf
  have hstA : after.state = .Established := by rw [hA]; exact h.state
  have hsendA : after.incarnation.send = offered.incarnation.send := by rw [hA]
  have hrecvA : after.incarnation.recv = { offered.incarnation.recv with
      next := after.recv.next, unacknowledged := after.recv.unacknowledged } := by rw [hA]
  have hcoldA : after.incarnation.recv_cold = offered.incarnation.recv_cold := by rw [hA]
  have hearlyA : after.early = offered.early := by rw [hA]
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have hmaxEq : c.send.max.val = c.send.iss.val + 1 := by omega
  have hackv : ack.val = c.send.iss.val + 1 := by
    have h1 : c.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
    have h2 : ack.val ≤ c.send.max.val := Nat.le_of_not_lt hgood.2
    omega
  have hs : SynSentSnd c inc := synSentSnd_of_match hm hst hsent hmax1 huna0
  have hmw : c.send.max_window.val = 0 := by
    rw [← hs.maxWnd]; exact maxWnd_noProc _ _ hnp
  have hsend := h.send
  have huna : offered.send.una = ack := by
    show offered.incarnation.send.una = ack; rw [hsend]
  have hmx : offered.send.max = c.send.max := by
    show offered.incarnation.send.max = c.incarnation.send.max; rw [hsend]
  have hiss : offered.send.iss = c.send.iss := by
    show offered.incarnation.send.iss = c.incarnation.send.iss; rw [hsend]
  have hfinr : offered.send.fin = c.send.fin := by
    show offered.incarnation.send.fin = c.incarnation.send.fin; rw [hsend]
  have hunamax : offered.send.una = offered.send.max := by
    rw [huna, hmx]
    apply UScalar.eq_of_val_eq
    rw [hackv, hmaxEq]
  have hst' : after.state = .Established ∨ after.state = .CloseWait := Or.inl hstA
  have hlisten : listens inc.log = false := (hm.live_sync hft).2 hst
  have hpf : peerFinSeq a' (inc.proto ++ [.received x]) = none :=
    peerFinSeq_synText hnp htaken hfinx hpos hk hest
  have hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hackw, hs.una, hackv, ofNat_succ]
  have hoff := TcpLayerTopHandshakeSynSentEstKept.ackedStreamOffset_synAck (a' := a') hnp hact hackf
    (by rw [hs.iss, hs.una]) hs.synAcked (by rw [hs.nxt, hs.una]) hak
  have hkept := TcpLayerTopHandshakeSynSentEstKept.synAck_fieldKept (nm := nm) (l := l)
    (es := es) (m := m) (rtt := rtt) (cg := cg) (urg := urg) hnp hact hlisten hfin0
    (Or.inl hpf) hoff
  have hirsA : after.recv.irs = irs := by
    show after.incarnation.recv.irs = irs; rw [hrecvA, hrecv]
  have hfinA : after.recv.fin = false := by
    show after.incarnation.recv.fin = false; rw [hrecvA, hrecv]; exact hrfin0
  have hnextA : after.recv.next.val = after.recv.irs.val + 1 + k := by
    rw [hirsA, hnext', hnxt]
  have hrecvUrg : offered.recv.urgent = offered.recv.next := by
    show offered.incarnation.recv.urgent = offered.incarnation.recv.next
    rw [hrecv]
  have hcold : offered.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by
    have hr := h.recv_cold_rest
    show offered.incarnation.recv_cold.urgent_signaled = c.incarnation.recv_cold.urgent_signaled
    rw [← hr]
  have hsigA : after.recv_cold.urgent_signaled = false := by
    show after.incarnation.recv_cold.urgent_signaled = false
    rw [hcoldA]
    exact hcold.trans hsig
  have hrecvNext : offered.recv.next.val = offered.recv.irs.val + 1 := by
    show offered.incarnation.recv.next.val = offered.incarnation.recv.irs.val + 1
    rw [hrecv]; exact hnxt
  have hnextLe : offered.recv.next.val ≤ after.recv.next.val := by
    rw [hnext']
    show offered.incarnation.recv.next.val ≤ _
    rw [hrecv]; exact Nat.le_add_right _ _
  have hrow : ∀ p, p ∉ TcpLayerTopHandshakeSynSentEstStep.synAckTextChanged → p.Same c after :=
    fun p hp => Part.same_trans p (TcpLayerTopHandshakeSynSentEstMatch.synAck_parts_kept h p hp)
      (hsame p (fun hmem => hp (plainChanged_sub p hmem)))
  have hackA : after.send.iss.val < after.send.una.val ∧ after.send.una.val ≤ after.send.max.val := by
    have := TcpLayerTopHandshakeSynSentEstMatch.synAck_acked h good
    show after.incarnation.send.iss.val < after.incarnation.send.una.val ∧
      after.incarnation.send.una.val ≤ after.incarnation.send.max.val
    rw [hsendA]; exact this
  refine TcpLayerTopHandshakeSynSentEstStep.synAck_rowMatchesInc hm hst hst' hrow ⟨rfl, rfl⟩ hkept
    hackA ?_
  intro f hf
  rw [TcpLayerTopHandshakeSynSentEstStep.synAckNeeds_bare] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact synAck_no_owed_rst hm hnp hact
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_phase_eq hst' hest
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr .repair_sack_sync (by decide) (fun _ => h.repair_sack_sync)
  · exact synAck_live_sync hm hst hst' hact hest
  · exact fr _ (by decide) (synAck_snd_sync hs hnp hact hackf hmaxEq hackv hackw hseqw hw
      (by rw [hmw]; exact Nat.zero_le _) hsend)
  · exact synAck_text_rcv_sync hnp htaken hfinx hpos hk hest hq hsa0 (by rw [hirsA]; exact hseqw)
      hnextA hfinA hkf
  · exact fr _ (by decide) (synAck_rx_ack_window_sync hact hackf h.has_rx_ack_window
      (by show UInt16.ofNat offered.incarnation.last_rx_ack_window.val = _
          rw [h.last_rx_ack_window]; exact hwin))
  · exact fr _ (by decide) (synAck_rx_urgent_sync hnp hurg (by rw [hcold]; exact hsig)
      (by rw [hrecvUrg]; omega))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact ts_sync_of_next_le (fun p hp hne => hsame p (by
        revert hp hne
        cases p <;> decide)) hnextLe (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · intro _ _ active
    have oldEpoch : c.cc.cubic.epoch_active = true := by
      have kept := hrow .cubic (by decide)
      change _ = c.cc.cubic at kept
      rw [← kept]
      exact active
    have previous := (hm.cubic_sync hft (by rw [hst]; intro impossible; cases impossible) oldEpoch).2.2.2.1
    rw [huna0] at previous
    exfalso
    omega
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_owed_sync hnp hact hph hnoOwed hackf hao'
      (sendArm_of_eq (hsame .sendNext (by decide)) (hsame .sendUna (by decide))
        (hsame .sendMax (by decide)) (hsame .sendIss (by decide)) (hsame .resend (by decide))
        (synAck_send_arm h good hsent hmax1 hres0 hnext0))
  · exact fr _ (by decide) (synAck_receive_mss_ok h)
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_text_ack_allowance_sync hunack'
  · exact synAck_ack_owed_read
  · exact synAck_text_ack_timer_unacked hackt'
  · exact fr _ (by decide) (synAck_retrans_sync hunamax)
  · exact fr _ (by decide) (TcpLayerTopFrame.probeAt_advance hm.probe_at_sync hft (by rw [hst]; intro h0; cases h0)
      (TcpLayerTopHandshakeSynSentEstMatch.synAck_parts_kept h .probeAt (by decide))
      (by rw [huna, hackv, huna0]; omega) (by show offered.incarnation.state ≠ _; rw [h.state]; intro h0; cases h0) (fun _ => Or.inl hst))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (synAck_retrans_timer_ge_lastSend hunamax)
  · exact synAck_last_send_rto hs hnp hact hackf hackv hackw
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (synAck_sent_before hs hnp hact hackf hmaxEq hackv hackw hv huna hmx
      hiss)
  · exact fr _ (by decide) (synAck_written_eq hm hst hnp huna0 hackv huna hmx hiss h.send_buffer)
  · exact fr _ (by decide) (synAck_send_buf_bytes hm hst hfin0 huna0 hackv huna hiss hfinr
      h.send_buffer)
  · exact synAck_text_recv_buf_bytes hnp htaken hsyn hfinx hpos hk hkd hd hest hrs hdata hlen'
      hbytes' hfinA hnextA hsigA
  · exact synAck_recv_early_bytes (by rw [hearlyA, hearly]; exact hearly0)
  · exact synAck_early_above_next (by rw [hearlyA, hearly]; exact hearly0)
  · exact synAck_kept_fin_backed hkf
  · exact fr _ (by decide) (synAck_rx_urgent_floor hnp hurg (by rw [hrecvUrg]; omega))
  · exact synAck_crossing_offers hest
  · apply synAck_early_fin_below_edge
    have e : offered.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin :=
      congrArg (·.early_fin) h.recv_cold_rest
    rw [hA]; exact e.trans (synAck_early_fin_far hm hst hrfin0)
  · exact TcpLayerTopHandshakeSynSentEstKept.synAck_syn_ack_ts_stamps hm hst
  · have e : after.recv.edge = offered.recv.edge := by rw [hA]
    exact synAck_unacked_rx_le hm hst (by rw [hstA]; intro h0; cases h0)
      (synAck_text_rcv_sync hnp htaken hfinx hpos hk hest hq hsa0 (by rw [hirsA]; exact hseqw)
        hnextA hfinA hkf)
      (by rw [e]; omega)
  · show StreamClosed _ _ _
    rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries]
    exact StreamClosed.estBurst hnoCong
      (by unfold twLive; simp only [show proj (entries inc.log) = inc.proto from rfl, TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false _ hnp, Bool.false_and])
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false _ hnp)
  · exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by simp [hearlyA, hearly, hearly0])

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
    (hef : after.recv_cold.early_fin = offered.recv_cold.early_fin) :
    ∀ p, p ∉ urgChanged → p.Same offered after := by
  intro p hp
  cases p <;> first
    | exact absurd (by decide) hp
    | exact hrt
    | exact hts
    | exact hef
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
    Fld.rx_urgent_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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
    Fld.rx_urgent_floor.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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

/-- `recv_buf_bytes` as `synAck_text_recv_buf_bytes`, with the urgent signal
and consumed mark given by `hcons`. -/
theorem synAck_text_recv_buf_bytes' {lwB : PoolProofs.Lawful bR bM}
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
    (hcons : row.recv_cold.urgent_signaled = true →
      row.recv_cold.consumed.val = row.recv.irs.val + 1) :
    Fld.recv_buf_bytes.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs,
    rcvdData_synText hnp htaken hfinx hpos hk hest, hlen, hfin]
  intro _ _
  refine ⟨by simp, by simp [hnext], fun h _ => by simp [hcons h], fun j hj => ?_⟩
  simp only [List.length_nil, Nat.zero_add]
  rw [hbytes j hj, ← hdata j hj]
  exact ⟨peerOctets_synText hnp htaken hsyn hfinx hpos hk hkd hd hest j hj,
    acceptedBytes_synText hnp htaken hsyn hfinx hpos hk hkd hest j hj⟩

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
    Fld.rcv_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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
    Fld.recv_buf_bytes.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs,
    rcvdData_synText' hnp htaken hoff hpos hk hest, hlen, hfin]
  intro _ _
  refine ⟨by simp, by simp [hnext], fun h _ => by simp [hcons h], fun j hj => ?_⟩
  simp only [List.length_nil, Nat.zero_add]
  rw [hbytes j hj, ← hdata j hj]
  exact ⟨peerOctets_synText' hnp htaken hsyn hoff hpos hk hkd hd hest j hj,
    acceptedBytes_synText' hnp htaken hsyn hoff hpos hk hkd hest j hj⟩

/-- The match of the ESTABLISHED row `after` that `arrive_text` leaves for a
`<SYN,ACK>` with URG whose FIN, if any, lies outside the positions the log takes
(`hfinx`), text or not, as `synAck_plain_rowMatchesInc`, with RCV.UP `v` octets past SEG.SEQ + 1 (`hupv`, `hurgA`), the user signaled
exactly past offset 0 (`hsigA`) and the consumed mark at SEG.SEQ + 1. -/
theorem synAck_urg_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l es : List (CallsEv Msg)} {nm : Nat} {c offered after : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss edge : U64}
    {cgN : congestion.Congestion} {rttN : fictionet_core.rtt.Tcp} {kact : Bool}
    {bytes : Slice U8} {k : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss)
    (hearly0 : c.early.len = 0#usize)
    (hrfin0 : c.recv.fin = false)
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact
      offered)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false)
    (hrecv : offered.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := edge, irs := irs, urgent := nxt })
    (hearly : offered.early = c.early)
    (hnxt : nxt.val = irs.val + 1)
    (hedgeN : offered.recv.edge.val - nxt.val ≤ 1073741824)
    -- the text stage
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
    -- the urgent pointer (`v` octets past SEG.SEQ + 1)
    {v : Nat}
    (hupv : rcvUpOffset a' (inc.proto ++ [.received x]) = some v)
    (hurgA : after.recv.urgent.val = irs.val + 1 + v)
    (hsigA : after.recv_cold.urgent_signaled = true ↔ 0 < v)
    (hconsA : after.recv_cold.consumed.val = irs.val + 1)
    (hnext' : after.recv.next.val = nxt.val + k)
    (hlen' : after.recv_buffer.len.val = k)
    (hbytes' : ∀ j, j < k →
      ringByteAt lwB after.recv_buffer j = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hunack' : after.recv.unacknowledged.val ≤ 1)
    (hackt' : after.timers.ack = seq.FAR ∨ 0 < after.recv.unacknowledged.val)
    (hao' : after.ack_owed = true)
    (hkf : keptPeerFin after = none)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hph : phase inc.agreed inc.proto = .synSent)
    (hfin0 : ourFinSeq inc.proto = none)
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = true)
    (hfinx : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (htaken : x.taken = true) (hq : x.d.queued = [])
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hd : x.seg.data.length < 4294967296)
    (hdata : ∀ j, j < k →
      x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hseqw : x.seg.header.seq = UInt32.ofNat irs.val)
    (hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from seg.window).val)
    (hwin : UInt16.ofNat seg.window.val = x.seg.header.window)
    (hv : ValidTraceUntimed cfgOf secret net 0 a' (inc.proto ++ [.received x]))
    (hest : established a' (inc.proto ++ [.received x]) = true)
    -- SYN-SENT row facts (`SynSentFresh`), named
    (hnoOwed : owedReplies inc.agreed inc.proto = [])
    -- the nine fields of `synAckNine`, of the row before the text
    (hnine : ∀ f ∈ synAckNine,
      f.holds lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg))
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    RowMatchesInc lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg) := by
  have hsame := urg_part_same hA hrt hts hef
  have fr : ∀ f : Fld, (∀ p ∈ f.rowReads, p ∉ urgChanged) →
      f.holds lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg) →
      f.holds lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg) :=
    fun f hdj hf => Fld.row_frame f (fun p hp => hsame p (hdj p hp)) hf
  have hstA : after.state = .Established := by rw [hA]; exact h.state
  have hsendA : after.incarnation.send = offered.incarnation.send := by rw [hA]
  have hrecvA : after.incarnation.recv = { offered.incarnation.recv with
      next := after.recv.next, unacknowledged := after.recv.unacknowledged,
      urgent := after.recv.urgent } := by rw [hA]
  have hearlyA : after.early = offered.early := by rw [hA]
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have hmaxEq : c.send.max.val = c.send.iss.val + 1 := by omega
  have hackv : ack.val = c.send.iss.val + 1 := by
    have h1 : c.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
    have h2 : ack.val ≤ c.send.max.val := Nat.le_of_not_lt hgood.2
    omega
  have hs : SynSentSnd c inc := synSentSnd_of_match hm hst hsent hmax1 huna0
  have hmw : c.send.max_window.val = 0 := by
    rw [← hs.maxWnd]; exact maxWnd_noProc _ _ hnp
  have hsend := h.send
  have huna : offered.send.una = ack := by
    show offered.incarnation.send.una = ack; rw [hsend]
  have hmx : offered.send.max = c.send.max := by
    show offered.incarnation.send.max = c.incarnation.send.max; rw [hsend]
  have hiss : offered.send.iss = c.send.iss := by
    show offered.incarnation.send.iss = c.incarnation.send.iss; rw [hsend]
  have hfinr : offered.send.fin = c.send.fin := by
    show offered.incarnation.send.fin = c.incarnation.send.fin; rw [hsend]
  have hunamax : offered.send.una = offered.send.max := by
    rw [huna, hmx]
    apply UScalar.eq_of_val_eq
    rw [hackv, hmaxEq]
  have hst' : after.state = .Established ∨ after.state = .CloseWait := Or.inl hstA
  have hlisten : listens inc.log = false := (hm.live_sync hft).2 hst
  have hpf : peerFinSeq a' (inc.proto ++ [.received x]) = none :=
    peerFinSeq_synText' hnp htaken hfinx hpos hk hest
  have hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hackw, hs.una, hackv, ofNat_succ]
  have hoff := TcpLayerTopHandshakeSynSentEstKept.ackedStreamOffset_synAck (a' := a') hnp hact hackf
    (by rw [hs.iss, hs.una]) hs.synAcked (by rw [hs.nxt, hs.una]) hak
  have hkept := TcpLayerTopHandshakeSynSentEstKept.synAck_fieldKept (nm := nm) (l := l)
    (es := es) (m := m) (rtt := rtt) (cg := cg) (urg := urg) hnp hact hlisten hfin0
    (Or.inl hpf) hoff
  have hirsA : after.recv.irs = irs := by
    show after.incarnation.recv.irs = irs; rw [hrecvA, hrecv]
  have hfinA : after.recv.fin = false := by
    show after.incarnation.recv.fin = false; rw [hrecvA, hrecv]; exact hrfin0
  have hnextA : after.recv.next.val = after.recv.irs.val + 1 + k := by
    rw [hirsA, hnext', hnxt]
  have hrecvNext : offered.recv.next.val = offered.recv.irs.val + 1 := by
    show offered.incarnation.recv.next.val = offered.incarnation.recv.irs.val + 1
    rw [hrecv]; exact hnxt
  have hnextLe : offered.recv.next.val ≤ after.recv.next.val := by
    rw [hnext']
    show offered.incarnation.recv.next.val ≤ _
    rw [hrecv]; exact Nat.le_add_right _ _
  have hrow : ∀ p, p ∉ TcpLayerTopHandshakeSynSentEstStep.synAckTextChanged → p.Same c after :=
    fun p hp => Part.same_trans p (TcpLayerTopHandshakeSynSentEstMatch.synAck_parts_kept h p hp)
      (hsame p (fun hmem => hp (urgChanged_sub p hmem)))
  have hackA : after.send.iss.val < after.send.una.val ∧ after.send.una.val ≤ after.send.max.val := by
    have := TcpLayerTopHandshakeSynSentEstMatch.synAck_acked h good
    show after.incarnation.send.iss.val < after.incarnation.send.una.val ∧
      after.incarnation.send.una.val ≤ after.incarnation.send.max.val
    rw [hsendA]; exact this
  refine TcpLayerTopHandshakeSynSentEstStep.synAck_rowMatchesInc hm hst hst' hrow ⟨rfl, rfl⟩ hkept
    hackA ?_
  intro f hf
  rw [TcpLayerTopHandshakeSynSentEstStep.synAckNeeds_bare] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact synAck_no_owed_rst hm hnp hact
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_phase_eq hst' hest
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr .repair_sack_sync (by decide) (fun _ => h.repair_sack_sync)
  · exact synAck_live_sync hm hst hst' hact hest
  · exact fr _ (by decide) (synAck_snd_sync hs hnp hact hackf hmaxEq hackv hackw hseqw hw
      (by rw [hmw]; exact Nat.zero_le _) hsend)
  · exact synAck_textOff_rcv_sync hnp htaken hfinx hpos hk hest hq hsa0 (by rw [hirsA]; exact hseqw)
      hnextA hfinA hkf
  · exact fr _ (by decide) (synAck_rx_ack_window_sync hact hackf h.has_rx_ack_window
      (by show UInt16.ofNat offered.incarnation.last_rx_ack_window.val = _
          rw [h.last_rx_ack_window]; exact hwin))
  · exact synAck_text_rx_urgent_sync hrs hupv (by rw [hirsA]; exact hurgA) hsigA
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact ts_sync_of_next_le (fun p hp hne => hsame p (by
        revert hp hne
        cases p <;> decide)) hnextLe (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · intro _ _ active
    have oldEpoch : c.cc.cubic.epoch_active = true := by
      have kept := hrow .cubic (by decide)
      change _ = c.cc.cubic at kept
      rw [← kept]
      exact active
    have previous := (hm.cubic_sync hft (by rw [hst]; intro impossible; cases impossible) oldEpoch).2.2.2.1
    rw [huna0] at previous
    exfalso
    omega
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_owed_sync hnp hact hph hnoOwed hackf hao'
      (sendArm_of_eq (hsame .sendNext (by decide)) (hsame .sendUna (by decide))
        (hsame .sendMax (by decide)) (hsame .sendIss (by decide)) (hsame .resend (by decide))
        (synAck_send_arm h good hsent hmax1 hres0 hnext0))
  · exact fr _ (by decide) (synAck_receive_mss_ok h)
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_text_ack_allowance_sync hunack'
  · exact synAck_ack_owed_read
  · exact synAck_text_ack_timer_unacked hackt'
  · exact fr _ (by decide) (synAck_retrans_sync hunamax)
  · exact fr _ (by decide) (TcpLayerTopFrame.probeAt_advance hm.probe_at_sync hft (by rw [hst]; intro h0; cases h0)
      (TcpLayerTopHandshakeSynSentEstMatch.synAck_parts_kept h .probeAt (by decide))
      (by rw [huna, hackv, huna0]; omega) (by show offered.incarnation.state ≠ _; rw [h.state]; intro h0; cases h0) (fun _ => Or.inl hst))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (synAck_retrans_timer_ge_lastSend hunamax)
  · exact synAck_last_send_rto hs hnp hact hackf hackv hackw
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (synAck_sent_before hs hnp hact hackf hmaxEq hackv hackw hv huna hmx
      hiss)
  · exact fr _ (by decide) (synAck_written_eq hm hst hnp huna0 hackv huna hmx hiss h.send_buffer)
  · exact fr _ (by decide) (synAck_send_buf_bytes hm hst hfin0 huna0 hackv huna hiss hfinr
      h.send_buffer)
  · exact synAck_textOff_recv_buf_bytes' hnp htaken hsyn hfinx hpos hk hkd hd hest hrs hdata hlen'
      hbytes' hfinA hnextA (fun _ => by rw [hirsA]; exact hconsA)
  · exact synAck_recv_early_bytes (by rw [hearlyA, hearly]; exact hearly0)
  · exact synAck_early_above_next (by rw [hearlyA, hearly]; exact hearly0)
  · exact synAck_kept_fin_backed hkf
  · exact synAck_text_rx_urgent_floor hrs hupv (by rw [hirsA]; omega) hsigA
  · exact synAck_crossing_offers hest
  · apply synAck_early_fin_below_edge
    have e : offered.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin :=
      congrArg (·.early_fin) h.recv_cold_rest
    rw [hef]; exact e.trans (synAck_early_fin_far hm hst hrfin0)
  · exact TcpLayerTopHandshakeSynSentEstKept.synAck_syn_ack_ts_stamps hm hst
  · have e : after.recv.edge = offered.recv.edge := by rw [hA]
    exact synAck_unacked_rx_le hm hst (by rw [hstA]; intro h0; cases h0)
      (synAck_textOff_rcv_sync hnp htaken hfinx hpos hk hest hq hsa0 (by rw [hirsA]; exact hseqw)
        hnextA hfinA hkf)
      (by rw [e]; omega)
  · show StreamClosed _ _ _
    rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries]
    exact StreamClosed.estBurst hnoCong
      (by unfold twLive; simp only [show proj (entries inc.log) = inc.proto from rfl, TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false _ hnp, Bool.false_and])
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false _ hnp)
  · exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by simp [hearlyA, hearly, hearly0])

end

/-! ## A `<SYN,ACK>` whose text and FIN fit the window -/

/-- The parts of a row `arrive_text` and `arrive_fin` write for a `<SYN,ACK>`
with FIN in the window, besides the state. -/
def finChanged : List Part :=
  [.recvNext, .recvUnack, .recvBuffer, .ackOwed, .timersAck, .recvFin, .recvEarly]

theorem finChanged_sub : ∀ p ∈ finChanged,
    p ∈ TcpLayerTopHandshakeSynSentEstStep.synAckTextChanged := by decide

/-- The fields read of the row before the text that carry from ESTABLISHED to
CLOSE-WAIT. -/
def swapFields : List Fld :=
  [.no_pending_obl, .agreed_scaling_sync, .agreed_sack_sync, .snd_sync, .rx_ack_window_sync,
    .agreed_sync, .ts_sync,
    .cong_sync, .ecn_sync, .receive_mss_ok, .alive_sync, .retrans_sync, .probe_at_sync, .rto_sync,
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
    (h : f.holds lwB lwE l nm row inc) :
    f.holds lwB lwE l nm { row with incarnation.state := .CloseWait } inc := by
  simp only [swapFields, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  all_goals
    simp only [Fld.holds, rowCongestionHistory, rowPreviousLoss, rowAvoidanceHistory,
      rowRepairHistory, textStart] at h ⊢
    try unfold ProbeAtSync at h ⊢
    rw [hst] at h
    simpa [HasFourTuple] using h

/-- `ts_sync` carries to a row in CLOSE-WAIT that keeps every part it reads
but RCV.NXT and the state, from an ESTABLISHED row, RCV.NXT only grown. -/
theorem ts_sync_closeWait {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row mid : conn.Conn Bf Rn} {inc : Inc Msg}
    (hs : ∀ p ∈ Fld.rowReads .ts_sync, p ≠ .recvNext → p.Same row mid)
    (hle : row.recv.next.val ≤ mid.recv.next.val) (hst : mid.state = .Established)
    (h : Fld.ts_sync.holds lwB lwE l nm row inc) :
    Fld.ts_sync.holds lwB lwE l nm { mid with incarnation.state := .CloseWait } inc :=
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
    Fld.rcv_sync.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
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
    Fld.recv_buf_bytes.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs,
    rcvdData_synTextFin hnp htaken hfinx hlenx hpos hd hest, hlen, hfin]
  intro _ _
  refine ⟨by simp, by simp only [hnext, ↓reduceIte]; omega, (fun _ hf => by cases hf), fun j hj => ?_⟩
  simp only [List.length_nil, Nat.zero_add]
  rw [hbytes j hj, ← hdata j hj]
  exact ⟨peerOctets_synTextFin hnp htaken hsyn hfinx hdd hlenx hpos hd hest j hj,
    acceptedBytes_synTextFin hnp htaken hsyn hfinx hdd hlenx hpos hd hest j hj⟩

/-- `rx_urgent_sync` once the peer's FIN is taken: no condition. -/
theorem synAck_fin_rx_urgent_sync {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hfin : row.recv.fin = true) :
    Fld.rx_urgent_sync.holds lwB lwE l' nm row inc' := by
  simp only [Fld.holds]
  intro _ _ hf
  rw [hfin] at hf
  cases hf

/-- `rx_urgent_floor` once the peer's FIN is taken: no condition. -/
theorem synAck_fin_rx_urgent_floor {lwB : PoolProofs.Lawful bR bM}
    {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hfin : row.recv.fin = true) :
    Fld.rx_urgent_floor.holds lwB lwE l' nm row inc' := by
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

/-- `synAck_fin_rowMatchesInc` for a `<SYN,ACK>` with URG as well: `mid` may
also have moved RCV.UP, its signal and consumed mark, the reports and the cold
mask (RFC 9293 section 3.10.7.4, sixth check); none of them is read in
CLOSE-WAIT once the FIN is taken. -/
theorem synAck_finUrg_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l es : List (CallsEv Msg)} {nm : Nat} {c offered mid : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss edge : U64}
    {cgN : congestion.Congestion} {rttN : fictionet_core.rtt.Tcp} {kact : Bool}
    {bytes : Slice U8} {d : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss)
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact
      offered)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false)
    (hrecv : offered.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := edge, irs := irs, urgent := nxt })
    (hnxt : nxt.val = irs.val + 1)
    (hedgeN : offered.recv.edge.val - nxt.val ≤ 1073741824)
    -- the text stage
    (hM : mid = { offered with
      changed := true
      incarnation.ack_owed := true
      incarnation.timers := mid.timers
      incarnation.cold_mask := mid.cold_mask
      incarnation.recv := { offered.recv with
        next := mid.recv.next, unacknowledged := mid.recv.unacknowledged, fin := true,
        urgent := mid.recv.urgent }
      incarnation.recv_cold := mid.recv_cold
      incarnation.keep_alive_at := mid.keep_alive_at
      incarnation.user_timeout_at := mid.user_timeout_at
      recv_buffer := mid.recv_buffer
      reports := mid.reports
      early := { offered.early with len := 0#usize, dropped := 0#u64 } })
    (hrt : mid.timers.retransmit = offered.timers.retransmit)
    (hts : mid.recv_cold.ts_recent_at = offered.recv_cold.ts_recent_at)
    (hef : mid.recv_cold.early_fin = offered.recv_cold.early_fin)
    (hnext' : mid.recv.next.val = nxt.val + d + 1)
    (hlen' : mid.recv_buffer.len.val = d)
    (hbytes' : ∀ j, j < d →
      ringByteAt lwB mid.recv_buffer j = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hunack' : mid.recv.unacknowledged.val ≤ 1)
    (hackt' : mid.timers.ack = seq.FAR ∨ 0 < mid.recv.unacknowledged.val)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hph : phase inc.agreed inc.proto = .synSent)
    (hfin0 : ourFinSeq inc.proto = none)
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hac : activeClose a' (inc.proto ++ [.received x]) = false)
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = true) (hfinx : x.seg.header.flags.fin = true)
    (htaken : x.taken = true) (hq : x.d.queued = [])
    (hdd : x.seg.data.length = d) (hlenx : x.seg.segLen = d + 2)
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hdata : ∀ j, j < d →
      x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hseqw : x.seg.header.seq = UInt32.ofNat irs.val)
    (hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from seg.window).val)
    (hwin : UInt16.ofNat seg.window.val = x.seg.header.window)
    (hv : ValidTraceUntimed cfgOf secret net 0 a' (inc.proto ++ [.received x]))
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hnoOwed : owedReplies inc.agreed inc.proto = [])
    -- the nine fields of `synAckNine`, of the row before the text
    (hnine : ∀ f ∈ synAckNine,
      f.holds lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg))
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    RowMatchesInc lwB lwE (l ++ es) nm { mid with incarnation.state := .CloseWait }
      (synAckInc inc a' x m rtt cg urg) := by
  have hmidSt : mid.state = .Established := by rw [hM]; exact h.state
  have hsame : ∀ p, p ∉ finUrgChanged → p.Same offered mid := by
    intro p hp
    cases p <;> first
      | exact absurd (by decide) hp
      | exact hrt
      | exact hts
      | exact hef
      | (rw [hM]; simp [Part.Same, hrt, TcpLayerUser.connSynTimestampOffer])
  have frs : ∀ f : Fld, f ∈ swapFields → (∀ p ∈ f.rowReads, p ∉ finUrgChanged) →
      f.holds lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg) →
      f.holds lwB lwE (l ++ es) nm { mid with incarnation.state := .CloseWait }
        (synAckInc inc a' x m rtt cg urg) :=
    fun f hfs hdj hf => fld_closeWait_of_est f hfs hmidSt
      (Fld.row_frame f (fun p hp => hsame p (hdj p hp)) hf)
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have hmaxEq : c.send.max.val = c.send.iss.val + 1 := by omega
  have hackv : ack.val = c.send.iss.val + 1 := by
    have h1 : c.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
    have h2 : ack.val ≤ c.send.max.val := Nat.le_of_not_lt hgood.2
    omega
  have hs : SynSentSnd c inc := synSentSnd_of_match hm hst hsent hmax1 huna0
  have hmw : c.send.max_window.val = 0 := by
    rw [← hs.maxWnd]; exact maxWnd_noProc _ _ hnp
  have hsend := h.send
  have huna : offered.send.una = ack := by
    show offered.incarnation.send.una = ack; rw [hsend]
  have hmx : offered.send.max = c.send.max := by
    show offered.incarnation.send.max = c.incarnation.send.max; rw [hsend]
  have hiss : offered.send.iss = c.send.iss := by
    show offered.incarnation.send.iss = c.incarnation.send.iss; rw [hsend]
  have hfinr : offered.send.fin = c.send.fin := by
    show offered.incarnation.send.fin = c.incarnation.send.fin; rw [hsend]
  have hunamax : offered.send.una = offered.send.max := by
    rw [huna, hmx]
    apply UScalar.eq_of_val_eq
    rw [hackv, hmaxEq]
  have hst' : ({ mid with incarnation.state := .CloseWait } : conn.Conn Bf Rn).state =
      .Established ∨
      ({ mid with incarnation.state := .CloseWait } : conn.Conn Bf Rn).state = .CloseWait :=
    Or.inr rfl
  have hlisten : listens inc.log = false := (hm.live_sync hft).2 hst
  have hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hackw, hs.una, hackv, ofNat_succ]
  have hoff := TcpLayerTopHandshakeSynSentEstKept.ackedStreamOffset_synAck (a' := a') hnp hact hackf
    (by rw [hs.iss, hs.una]) hs.synAcked (by rw [hs.nxt, hs.una]) hak
  have hkept := TcpLayerTopHandshakeSynSentEstKept.synAck_fieldKept (nm := nm) (l := l)
    (es := es) (m := m) (rtt := rtt) (cg := cg) (urg := urg) hnp hact hlisten hfin0
    (Or.inr hac) hoff
  have hirsM : mid.recv.irs = irs := by
    have : mid.incarnation.recv.irs = offered.incarnation.recv.irs := by rw [hM]
    show mid.incarnation.recv.irs = irs; rw [this, hrecv]
  have hfinM : mid.recv.fin = true := by
    show mid.incarnation.recv.fin = true; rw [hM]
  have hearlyM : mid.early.len = 0#usize := by rw [hM]
  have hnextM : mid.recv.next.val = mid.recv.irs.val + 1 + (d + 1) := by
    rw [hirsM, hnext', hnxt]; omega
  have hnextLe : offered.recv.next.val ≤ mid.recv.next.val := by
    rw [hnext']
    show offered.incarnation.recv.next.val ≤ _
    rw [hrecv]; dsimp only; omega
  have hrow : ∀ p, p ∉ TcpLayerTopHandshakeSynSentEstStep.synAckTextChanged →
      p.Same c { mid with incarnation.state := .CloseWait } := by
    intro p hp
    have h1 := TcpLayerTopHandshakeSynSentEstMatch.synAck_parts_kept h p hp
    have h2 := hsame p (fun hmem => hp (finUrgChanged_sub p hmem))
    have hne : p ≠ .state := fun he => hp (by rw [he]; decide)
    have h3 : p.Same mid { mid with incarnation.state := .CloseWait } := by
      cases p <;> first
        | exact absurd rfl hne
        | simp [Part.Same, TcpLayerUser.connSynTimestampOffer]
    exact Part.same_trans p (Part.same_trans p h1 h2) h3
  have hackA : ({ mid with incarnation.state := .CloseWait } : conn.Conn Bf Rn).send.iss.val <
      ({ mid with incarnation.state := .CloseWait } : conn.Conn Bf Rn).send.una.val ∧
      ({ mid with incarnation.state := .CloseWait } : conn.Conn Bf Rn).send.una.val ≤
      ({ mid with incarnation.state := .CloseWait } : conn.Conn Bf Rn).send.max.val := by
    have := TcpLayerTopHandshakeSynSentEstMatch.synAck_acked h good
    have hsendM : mid.incarnation.send = offered.incarnation.send := by rw [hM]
    show mid.incarnation.send.iss.val < mid.incarnation.send.una.val ∧
      mid.incarnation.send.una.val ≤ mid.incarnation.send.max.val
    rw [hsendM]; exact this
  refine TcpLayerTopHandshakeSynSentEstStep.synAck_rowMatchesInc hm hst hst' hrow ⟨rfl, rfl⟩ hkept
    hackA ?_
  intro f hf
  rw [TcpLayerTopHandshakeSynSentEstStep.synAckNeeds_bare] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact synAck_no_owed_rst hm hnp hact
  · exact frs _ (by decide) (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_phase_eq hst' hest
  · exact frs _ (by decide) (by decide) (hnine _ (by simp [synAckNine]))
  · exact frs _ (by decide) (by decide) (hnine _ (by simp [synAckNine]))
  · exact frs .repair_sack_sync (by decide) (by decide) (fun _ => h.repair_sack_sync)
  · exact synAck_live_sync hm hst hst' hact hest
  · exact frs _ (by decide) (by decide) (synAck_snd_sync hs hnp hact hackf hmaxEq hackv hackw hseqw hw
      (by rw [hmw]; exact Nat.zero_le _) hsend)
  · exact synAck_textFin_rcv_sync hnp htaken hfinx hlenx hpos hd hest hq hsa0
      (by show x.seg.header.seq = UInt32.ofNat mid.recv.irs.val; rw [hirsM]; exact hseqw)
      hnextM hfinM
  · exact frs _ (by decide) (by decide) (synAck_rx_ack_window_sync hact hackf h.has_rx_ack_window
      (by show UInt16.ofNat offered.incarnation.last_rx_ack_window.val = _
          rw [h.last_rx_ack_window]; exact hwin))
  · exact synAck_fin_rx_urgent_sync hfinM
  · exact frs _ (by decide) (by decide) (hnine _ (by simp [synAckNine]))
  · exact ts_sync_closeWait (fun p hp hne => hsame p (by
        revert hp hne
        cases p <;> decide)) hnextLe hmidSt (hnine _ (by simp [synAckNine]))
  · exact frs _ (by decide) (by decide) (hnine _ (by simp [synAckNine]))
  · intro _ _ active
    have oldEpoch : c.cc.cubic.epoch_active = true := by
      have kept := hrow .cubic (by decide)
      change _ = c.cc.cubic at kept
      rw [← kept]
      exact active
    have previous := (hm.cubic_sync hft (by rw [hst]; intro impossible; cases impossible) oldEpoch).2.2.2.1
    rw [huna0] at previous
    exfalso
    omega
  · exact frs _ (by decide) (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_owed_sync hnp hact hph hnoOwed hackf (by show mid.incarnation.ack_owed = true; rw [hM])
      (sendArm_of_eq (hsame .sendNext (by decide)) (hsame .sendUna (by decide))
        (hsame .sendMax (by decide)) (hsame .sendIss (by decide)) (hsame .resend (by decide))
        (synAck_send_arm h good hsent hmax1 hres0 hnext0))
  · exact frs _ (by decide) (by decide) (synAck_receive_mss_ok h)
  · exact frs _ (by decide) (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_text_ack_allowance_sync hunack'
  · exact synAck_ack_owed_read
  · exact synAck_text_ack_timer_unacked hackt'
  · exact frs _ (by decide) (by decide) (synAck_retrans_sync hunamax)
  · exact frs _ (by decide) (by decide) (TcpLayerTopFrame.probeAt_advance hm.probe_at_sync hft (by rw [hst]; intro h0; cases h0)
      (TcpLayerTopHandshakeSynSentEstMatch.synAck_parts_kept h .probeAt (by decide))
      (by rw [huna, hackv, huna0]; omega) (by show offered.incarnation.state ≠ _; rw [h.state]; intro h0; cases h0) (fun _ => Or.inl hst))
  · exact frs _ (by decide) (by decide) (hnine _ (by simp [synAckNine]))
  · exact frs _ (by decide) (by decide) (synAck_retrans_timer_ge_lastSend hunamax)
  · exact synAck_last_send_rto hs hnp hact hackf hackv hackw
  · exact frs _ (by decide) (by decide) (hnine _ (by simp [synAckNine]))
  · exact frs _ (by decide) (by decide) (synAck_sent_before hs hnp hact hackf hmaxEq hackv hackw hv huna
      hmx hiss)
  · exact frs _ (by decide) (by decide) (synAck_written_eq hm hst hnp huna0 hackv huna hmx hiss
      h.send_buffer)
  · exact frs _ (by decide) (by decide) (synAck_send_buf_bytes hm hst hfin0 huna0 hackv huna hiss
      hfinr h.send_buffer)
  · exact synAck_textFin_recv_buf_bytes hnp htaken hsyn hfinx hdd hlenx hpos hd hest hrs hdata
      hlen' hbytes' hfinM hnextM
  · exact synAck_recv_early_bytes hearlyM
  · exact synAck_early_above_next hearlyM
  · exact synAck_kept_fin_backed (keptPeerFin_of_fin hfinM)
  · exact synAck_fin_rx_urgent_floor hfinM
  · exact synAck_crossing_offers hest
  · intro _ hrf
    change mid.recv.fin = false at hrf
    rw [hfinM] at hrf
    cases hrf
  · exact TcpLayerTopHandshakeSynSentEstKept.synAck_syn_ack_ts_stamps hm hst
  · have e : mid.recv.edge = offered.recv.edge := by rw [hM]
    exact synAck_unacked_rx_le hm hst (fun h0 => by cases h0)
      (synAck_textFin_rcv_sync hnp htaken hfinx hlenx hpos hd hest hq hsa0
        (by show x.seg.header.seq = UInt32.ofNat mid.recv.irs.val; rw [hirsM]; exact hseqw)
        hnextM hfinM)
      (by show mid.recv.edge.val ≤ mid.recv.next.val + 1073741824; rw [e]; omega)
  · show StreamClosed _ _ _
    rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries]
    exact StreamClosed.estBurst hnoCong
      (by unfold twLive; simp only [show proj (entries inc.log) = inc.proto from rfl, TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false _ hnp, Bool.false_and])
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false _ hnp)
  · exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by simp [hearlyM])


/-- The match of the CLOSE-WAIT row `after` that `arrive_text` and
`arrive_fin` leave for a `<SYN,ACK>` with `d` octets of text, FIN, no URG, the
text and FIN in the window (RFC 9293 section 3.10.7.4, eighth check: "advance
RCV.NXT over the FIN ... Enter the CLOSE-WAIT state"), on the row `offered`
of the steps before the text. `mid` is `after` in ESTABLISHED: the fields of
`swapFields` come from `offered` through `mid`. -/
theorem synAck_fin_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l es : List (CallsEv Msg)} {nm : Nat} {c offered mid : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss edge : U64}
    {cgN : congestion.Congestion} {rttN : fictionet_core.rtt.Tcp} {kact : Bool}
    {bytes : Slice U8} {d : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss)
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact
      offered)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false)
    (hrecv : offered.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := edge, irs := irs, urgent := nxt })
    (hnxt : nxt.val = irs.val + 1)
    (hedgeN : offered.recv.edge.val - nxt.val ≤ 1073741824)
    -- the text stage
    (hM : mid = { offered with
      changed := true
      incarnation.ack_owed := true
      incarnation.timers := mid.timers
      incarnation.cold_mask := mid.cold_mask
      incarnation.recv := { offered.recv with
        next := mid.recv.next, unacknowledged := mid.recv.unacknowledged, fin := true }
      incarnation.keep_alive_at := mid.keep_alive_at
      incarnation.user_timeout_at := mid.user_timeout_at
      recv_buffer := mid.recv_buffer
      early := { offered.early with len := 0#usize, dropped := 0#u64 } })
    (hrt : mid.timers.retransmit = offered.timers.retransmit)
    (hnext' : mid.recv.next.val = nxt.val + d + 1)
    (hlen' : mid.recv_buffer.len.val = d)
    (hbytes' : ∀ j, j < d →
      ringByteAt lwB mid.recv_buffer j = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hunack' : mid.recv.unacknowledged.val ≤ 1)
    (hackt' : mid.timers.ack = seq.FAR ∨ 0 < mid.recv.unacknowledged.val)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hph : phase inc.agreed inc.proto = .synSent)
    (hfin0 : ourFinSeq inc.proto = none)
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hac : activeClose a' (inc.proto ++ [.received x]) = false)
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = true) (hfinx : x.seg.header.flags.fin = true)
    (htaken : x.taken = true) (hq : x.d.queued = [])
    (hdd : x.seg.data.length = d) (hlenx : x.seg.segLen = d + 2)
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hdata : ∀ j, j < d →
      x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hseqw : x.seg.header.seq = UInt32.ofNat irs.val)
    (hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from seg.window).val)
    (hwin : UInt16.ofNat seg.window.val = x.seg.header.window)
    (hv : ValidTraceUntimed cfgOf secret net 0 a' (inc.proto ++ [.received x]))
    (hest : established a' (inc.proto ++ [.received x]) = true)
    (hnoOwed : owedReplies inc.agreed inc.proto = [])
    -- the nine fields of `synAckNine`, of the row before the text
    (hnine : ∀ f ∈ synAckNine,
      f.holds lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg))
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    RowMatchesInc lwB lwE (l ++ es) nm { mid with incarnation.state := .CloseWait }
      (synAckInc inc a' x m rtt cg urg) := by
  exact synAck_finUrg_rowMatchesInc (hnoCong := hnoCong) hm hst hsent hmax1 huna0 h good hrecv hnxt hedgeN
    (by rw [hM]) hrt (by rw [hM]) (by rw [hM]) hnext' hlen' hbytes' hunack' hackt' hnp hph hfin0
    hrs hsa0 hac hact hackf hsyn hfinx htaken hq hdd hlenx hpos hd hdata hackw hseqw hw hwin hv
    hest hnoOwed hnine (hres0 := hres0) (hnext0 := hnext0)
end


/-! ## A FIN outside the window -/

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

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
    Fld.recv_buf_bytes.holds lwB lwE l' nm row (synAckInc inc a' x m rtt cg urg) := by
  simp only [Fld.holds, synAckInc_agreed, synAckInc_proto, synAckInc_entries,
    TcpLayerTopHandshakeEstRxTrace.receivedStream_estBurst, hrs,
    rcvdData_synText' hnp htaken hoff hpos hk hest, hlen, hfin, hsig]
  intro _ _
  refine ⟨by simp, by simp [hnext], fun h => (by cases h), fun j hj => ?_⟩
  simp only [List.length_nil, Nat.zero_add]
  rw [hbytes j hj, ← hdata j hj]
  exact ⟨peerOctets_synText' hnp htaken hsyn hoff hpos hk hkd hd hest j hj,
    acceptedBytes_synText' hnp htaken hsyn hoff hpos hk hkd hest j hj⟩

/-- As `synAck_plain_rowMatchesInc`, for a `<SYN,ACK>` whose FIN, if any, lies
outside the positions the log takes (`hoff`).  The match of the ESTABLISHED row `after` that `arrive_text` leaves for a
`<SYN,ACK>` with text and neither URG nor FIN, on the row `offered` of the
steps before the text (`SynAckRowFacts`, its receive side `hrecv`). `after`
writes at most `plainChanged` (`hA`, `hrt`), took the first `k` octets of the
text (`hnext'`, `hlen'`, `hbytes'`), counted at most the segment
unacknowledged, and owes the ACK. `hpos` is the log's reading of the same `k`
octets. -/
theorem synAck_plainOff_rowMatchesInc {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l es : List (CallsEv Msg)} {nm : Nat} {c offered after : conn.Conn Bf Rn} {inc : Inc Msg}
    {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {shift : U8} {ack irs nxt ours smss edge : U64}
    {cgN : congestion.Congestion} {rttN : fictionet_core.rtt.Tcp} {kact : Bool}
    {bytes : Slice U8} {k : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .SynSent)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (huna0 : c.send.una = c.send.iss)
    (hearly0 : c.early.len = 0#usize)
    (hrfin0 : c.recv.fin = false)
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact
      offered)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false)
    (hrecv : offered.incarnation.recv = { c.incarnation.recv with
      next := nxt, edge := edge, irs := irs, urgent := nxt })
    (hearly : offered.early = c.early)
    (hnxt : nxt.val = irs.val + 1)
    (hedgeN : offered.recv.edge.val - nxt.val ≤ 1073741824)
    -- the text stage
    (hA : after = { offered with
      changed := after.changed
      incarnation.ack_owed := after.ack_owed
      incarnation.timers := after.timers
      incarnation.recv := { offered.recv with
        next := after.recv.next, unacknowledged := after.recv.unacknowledged }
      recv_buffer := after.recv_buffer })
    (hrt : after.timers.retransmit = offered.timers.retransmit)
    (hnext' : after.recv.next.val = nxt.val + k)
    (hlen' : after.recv_buffer.len.val = k)
    (hbytes' : ∀ j, j < k →
      ringByteAt lwB after.recv_buffer j = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hunack' : after.recv.unacknowledged.val ≤ 1)
    (hackt' : after.timers.ack = seq.FAR ∨ 0 < after.recv.unacknowledged.val)
    (hao' : after.ack_owed = true)
    (hkf : keptPeerFin after = none)
    -- the log before the `<SYN,ACK>`
    (hnp : NoProc inc.proto)
    (hph : phase inc.agreed inc.proto = .synSent)
    (hfin0 : ourFinSeq inc.proto = none)
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    -- the processed `<SYN,ACK>`
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hurg : x.seg.header.flags.urg = false)
    (hsyn : x.seg.header.flags.syn = true)
    (htaken : x.taken = true) (hq : x.d.queued = [])
    (hnofin : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (hpos : receivePositions a' inc.proto x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hd : x.seg.data.length < 4294967296)
    (hdata : ∀ j, j < k →
      x.seg.data.getD j 0 = UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val)
    (hackw : x.seg.header.ack = UInt32.ofNat ack.val)
    (hseqw : x.seg.header.seq = UInt32.ofNat irs.val)
    (hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from seg.window).val)
    (hwin : UInt16.ofNat seg.window.val = x.seg.header.window)
    (hv : ValidTraceUntimed cfgOf secret net 0 a' (inc.proto ++ [.received x]))
    (hest : established a' (inc.proto ++ [.received x]) = true)
    -- SYN-SENT row facts (`SynSentFresh`), named
    (hsig : c.recv_cold.urgent_signaled = false)
    (hnoOwed : owedReplies inc.agreed inc.proto = [])
    -- the nine fields of `synAckNine`, of the row before the text
    (hnine : ∀ f ∈ synAckNine,
      f.holds lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg))
    (hres0 : c.incarnation.resend = conn.Resend.No) (hnext0 : c.send.next.val ≤ c.send.max.val) :
    RowMatchesInc lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg) := by
  have hsame := plain_part_same hA hrt
  have fr : ∀ f : Fld, (∀ p ∈ f.rowReads, p ∉ plainChanged) →
      f.holds lwB lwE (l ++ es) nm offered (synAckInc inc a' x m rtt cg urg) →
      f.holds lwB lwE (l ++ es) nm after (synAckInc inc a' x m rtt cg urg) :=
    fun f hdj hf => Fld.row_frame f (fun p hp => hsame p (hdj p hp)) hf
  have hstA : after.state = .Established := by rw [hA]; exact h.state
  have hsendA : after.incarnation.send = offered.incarnation.send := by rw [hA]
  have hrecvA : after.incarnation.recv = { offered.incarnation.recv with
      next := after.recv.next, unacknowledged := after.recv.unacknowledged } := by rw [hA]
  have hcoldA : after.incarnation.recv_cold = offered.incarnation.recv_cold := by rw [hA]
  have hearlyA : after.early = offered.early := by rw [hA]
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have hmaxEq : c.send.max.val = c.send.iss.val + 1 := by omega
  have hackv : ack.val = c.send.iss.val + 1 := by
    have h1 : c.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
    have h2 : ack.val ≤ c.send.max.val := Nat.le_of_not_lt hgood.2
    omega
  have hs : SynSentSnd c inc := synSentSnd_of_match hm hst hsent hmax1 huna0
  have hmw : c.send.max_window.val = 0 := by
    rw [← hs.maxWnd]; exact maxWnd_noProc _ _ hnp
  have hsend := h.send
  have huna : offered.send.una = ack := by
    show offered.incarnation.send.una = ack; rw [hsend]
  have hmx : offered.send.max = c.send.max := by
    show offered.incarnation.send.max = c.incarnation.send.max; rw [hsend]
  have hiss : offered.send.iss = c.send.iss := by
    show offered.incarnation.send.iss = c.incarnation.send.iss; rw [hsend]
  have hfinr : offered.send.fin = c.send.fin := by
    show offered.incarnation.send.fin = c.incarnation.send.fin; rw [hsend]
  have hunamax : offered.send.una = offered.send.max := by
    rw [huna, hmx]
    apply UScalar.eq_of_val_eq
    rw [hackv, hmaxEq]
  have hst' : after.state = .Established ∨ after.state = .CloseWait := Or.inl hstA
  have hlisten : listens inc.log = false := (hm.live_sync hft).2 hst
  have hpf : peerFinSeq a' (inc.proto ++ [.received x]) = none :=
    peerFinSeq_synText' hnp htaken hnofin hpos hk hest
  have hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hackw, hs.una, hackv, ofNat_succ]
  have hoff := TcpLayerTopHandshakeSynSentEstKept.ackedStreamOffset_synAck (a' := a') hnp hact hackf
    (by rw [hs.iss, hs.una]) hs.synAcked (by rw [hs.nxt, hs.una]) hak
  have hkept := TcpLayerTopHandshakeSynSentEstKept.synAck_fieldKept (nm := nm) (l := l)
    (es := es) (m := m) (rtt := rtt) (cg := cg) (urg := urg) hnp hact hlisten hfin0
    (Or.inl hpf) hoff
  have hirsA : after.recv.irs = irs := by
    show after.incarnation.recv.irs = irs; rw [hrecvA, hrecv]
  have hfinA : after.recv.fin = false := by
    show after.incarnation.recv.fin = false; rw [hrecvA, hrecv]; exact hrfin0
  have hnextA : after.recv.next.val = after.recv.irs.val + 1 + k := by
    rw [hirsA, hnext', hnxt]
  have hrecvUrg : offered.recv.urgent = offered.recv.next := by
    show offered.incarnation.recv.urgent = offered.incarnation.recv.next
    rw [hrecv]
  have hcold : offered.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled := by
    have hr := h.recv_cold_rest
    show offered.incarnation.recv_cold.urgent_signaled = c.incarnation.recv_cold.urgent_signaled
    rw [← hr]
  have hsigA : after.recv_cold.urgent_signaled = false := by
    show after.incarnation.recv_cold.urgent_signaled = false
    rw [hcoldA]
    exact hcold.trans hsig
  have hrecvNext : offered.recv.next.val = offered.recv.irs.val + 1 := by
    show offered.incarnation.recv.next.val = offered.incarnation.recv.irs.val + 1
    rw [hrecv]; exact hnxt
  have hnextLe : offered.recv.next.val ≤ after.recv.next.val := by
    rw [hnext']
    show offered.incarnation.recv.next.val ≤ _
    rw [hrecv]; exact Nat.le_add_right _ _
  have hrow : ∀ p, p ∉ TcpLayerTopHandshakeSynSentEstStep.synAckTextChanged → p.Same c after :=
    fun p hp => Part.same_trans p (TcpLayerTopHandshakeSynSentEstMatch.synAck_parts_kept h p hp)
      (hsame p (fun hmem => hp (plainChanged_sub p hmem)))
  have hackA : after.send.iss.val < after.send.una.val ∧ after.send.una.val ≤ after.send.max.val := by
    have := TcpLayerTopHandshakeSynSentEstMatch.synAck_acked h good
    show after.incarnation.send.iss.val < after.incarnation.send.una.val ∧
      after.incarnation.send.una.val ≤ after.incarnation.send.max.val
    rw [hsendA]; exact this
  refine TcpLayerTopHandshakeSynSentEstStep.synAck_rowMatchesInc hm hst hst' hrow ⟨rfl, rfl⟩ hkept
    hackA ?_
  intro f hf
  rw [TcpLayerTopHandshakeSynSentEstStep.synAckNeeds_bare] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact synAck_no_owed_rst hm hnp hact
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_phase_eq hst' hest
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr .repair_sack_sync (by decide) (fun _ => h.repair_sack_sync)
  · exact synAck_live_sync hm hst hst' hact hest
  · exact fr _ (by decide) (synAck_snd_sync hs hnp hact hackf hmaxEq hackv hackw hseqw hw
      (by rw [hmw]; exact Nat.zero_le _) hsend)
  · exact synAck_textOff_rcv_sync hnp htaken hnofin hpos hk hest hq hsa0 (by rw [hirsA]; exact hseqw)
      hnextA hfinA hkf
  · exact fr _ (by decide) (synAck_rx_ack_window_sync hact hackf h.has_rx_ack_window
      (by show UInt16.ofNat offered.incarnation.last_rx_ack_window.val = _
          rw [h.last_rx_ack_window]; exact hwin))
  · exact fr _ (by decide) (synAck_rx_urgent_sync hnp hurg (by rw [hcold]; exact hsig)
      (by rw [hrecvUrg]; omega))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact ts_sync_of_next_le (fun p hp hne => hsame p (by
        revert hp hne
        cases p <;> decide)) hnextLe (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · intro _ _ active
    have oldEpoch : c.cc.cubic.epoch_active = true := by
      have kept := hrow .cubic (by decide)
      change _ = c.cc.cubic at kept
      rw [← kept]
      exact active
    have previous := (hm.cubic_sync hft (by rw [hst]; intro impossible; cases impossible) oldEpoch).2.2.2.1
    rw [huna0] at previous
    exfalso
    omega
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_owed_sync hnp hact hph hnoOwed hackf hao'
      (sendArm_of_eq (hsame .sendNext (by decide)) (hsame .sendUna (by decide))
        (hsame .sendMax (by decide)) (hsame .sendIss (by decide)) (hsame .resend (by decide))
        (synAck_send_arm h good hsent hmax1 hres0 hnext0))
  · exact fr _ (by decide) (synAck_receive_mss_ok h)
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact synAck_text_ack_allowance_sync hunack'
  · exact synAck_ack_owed_read
  · exact synAck_text_ack_timer_unacked hackt'
  · exact fr _ (by decide) (synAck_retrans_sync hunamax)
  · exact fr _ (by decide) (TcpLayerTopFrame.probeAt_advance hm.probe_at_sync hft (by rw [hst]; intro h0; cases h0)
      (TcpLayerTopHandshakeSynSentEstMatch.synAck_parts_kept h .probeAt (by decide))
      (by rw [huna, hackv, huna0]; omega) (by show offered.incarnation.state ≠ _; rw [h.state]; intro h0; cases h0) (fun _ => Or.inl hst))
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (synAck_retrans_timer_ge_lastSend hunamax)
  · exact synAck_last_send_rto hs hnp hact hackf hackv hackw
  · exact fr _ (by decide) (hnine _ (by simp [synAckNine]))
  · exact fr _ (by decide) (synAck_sent_before hs hnp hact hackf hmaxEq hackv hackw hv huna hmx
      hiss)
  · exact fr _ (by decide) (synAck_written_eq hm hst hnp huna0 hackv huna hmx hiss h.send_buffer)
  · exact fr _ (by decide) (synAck_send_buf_bytes hm hst hfin0 huna0 hackv huna hiss hfinr
      h.send_buffer)
  · exact synAck_textOff_recv_buf_bytes hnp htaken hsyn hnofin hpos hk hkd hd hest hrs hdata hlen'
      hbytes' hfinA hnextA hsigA
  · exact synAck_recv_early_bytes (by rw [hearlyA, hearly]; exact hearly0)
  · exact synAck_early_above_next (by rw [hearlyA, hearly]; exact hearly0)
  · exact synAck_kept_fin_backed hkf
  · exact fr _ (by decide) (synAck_rx_urgent_floor hnp hurg (by rw [hrecvUrg]; omega))
  · exact synAck_crossing_offers hest
  · apply synAck_early_fin_below_edge
    have e : offered.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin :=
      congrArg (·.early_fin) h.recv_cold_rest
    rw [hA]; exact e.trans (synAck_early_fin_far hm hst hrfin0)
  · exact TcpLayerTopHandshakeSynSentEstKept.synAck_syn_ack_ts_stamps hm hst
  · have e : after.recv.edge = offered.recv.edge := by rw [hA]
    exact synAck_unacked_rx_le hm hst (by rw [hstA]; intro h0; cases h0)
      (synAck_textOff_rcv_sync hnp htaken hnofin hpos hk hest hq hsa0 (by rw [hirsA]; exact hseqw)
        hnextA hfinA hkf)
      (by rw [e]; omega)
  · show StreamClosed _ _ _
    rw [TcpLayerTopHandshakeSynSentEstKept.synAckInc_entries]
    exact StreamClosed.estBurst hnoCong
      (by unfold twLive; simp only [show proj (entries inc.log) = inc.proto from rfl, TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false _ hnp, Bool.false_and])
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false _ hnp)
  · exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by simp [hearlyA, hearly, hearly0])

end

end TcpLayerTopHandshakeSynSentEstTextRow

#print axioms TcpLayerTopHandshakeSynSentEstTextRow.plain_part_same
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.ts_sync_of_next_le
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_text_rcv_sync
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_text_recv_buf_bytes
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_plain_rowMatchesInc
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_textOff_recv_buf_bytes'
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_urg_rowMatchesInc
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.fld_closeWait_of_est
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_finUrg_rowMatchesInc
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_fin_rowMatchesInc
#print axioms TcpLayerTopHandshakeSynSentEstTextRow.synAck_plainOff_rowMatchesInc
