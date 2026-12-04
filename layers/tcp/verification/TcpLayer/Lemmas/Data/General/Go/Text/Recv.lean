import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Text.Spec
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.Proc.RecvOk
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.CwndReduced
import TcpLayer.Lemmas.Close.Arrive.Rfc
/-! # The decision of a processed open-row segment, and the burst after it (`TcpLayerTopDataGeneralGoTextRecv`)

`recvOk_go`: on an open row (`OpenEnv`) a segment that passed the ACK
check is processed with the CE mark honoured when ECN is on
(`ceHon := ce && ecnOn c`, the run's `ece_owed`), the out-of-order positions
`q` and the RTT sample `samp` the run chose. Its decision meets `RecvOk`
given the classifier's `ActionOk` (`Outcome.ackStage`), the text stage's
`ReceiveQueueOk` (`text_open_accept`, `text_after_fin`) and the sample's
facts `RttmOk` reads (`rttmOk_open`).

`rx_clauses_procInc`: the receive-side clauses the text stage gives for the
row against `p ++ [.received x]` hold for any row with the same receive
fields against the record's last log after the whole burst
(`procInc inc (.received x m :: rest)`): the burst's other entries (an RTT
sample, an urgent report, a congestion step, `cwndReduced`, a loss
detection) change neither the receive state, nor the peer's octets, nor the
windows, nor what the user received.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoLog

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextRecv

/-- ECN is on for the row. -/
def ecnOn {B E : Type} (c : conn.Conn B E) : Bool :=
  match c.agreed.ecn with | .On => true | .Off => false

/-! ## `RecvOk` of the processed decision -/

theorem recvOk_go {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (hrecv : Received net bts (.accept arv.segment)) (ht : t = c.now.val)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (ce : Bool) (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hreq : ecnRequired p = true → c.agreed.ecn = .On)
    (q : List UInt32) (samp : Option UInt32)
    (hact : ActionOk (tcpLocalConfigOf rb key) a p
      (openRx c t bts arv .process (ce && ecnOn c) q samp))
    (hrq : ReceiveQueueOk a p (openRx c t bts arv .process (ce && ecnOn c) q samp))
    (hsamp : ∀ sample, samp = some sample →
      tsOkNow a p = true ∧
      acksNew a p (openRx c t bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf rb key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort t - v.2) :
    RecvOk net (tcpLocalConfigOf rb key) a p (openRx c t bts arv .process (ce && ecnOn c) q samp) := by
  set x := openRx c t bts arv .process (ce && ecnOn c) q samp
  have hseg : x.seg = arv.segment := rfl
  have hhs : isHandshakeSyn p x = false := by
    unfold isHandshakeSyn Segment.isInitialSyn Segment.isSynAck
    rw [hseg]
    simp [hsyn]
  have hrttm : RttmOk net (tcpLocalConfigOf rb key) a p x := by
    apply TcpLayerTopDataProcRecvOk.rttmOk_open net _ a p x (by rw [hseg]; exact hsyn)
    intro sample hs
    obtain ⟨hts, han, v, hv, htv, hsv⟩ := hsamp sample hs
    exact ⟨rfl, hack, hrst, hts, han, v, hv, htv, hsv⟩
  refine recvOk_open net rb key a p c t bts arv .process (ce && ecnOn c) q samp rs hrecv env.phase
    env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync env.lr_le ht env.rcv env.rcv_next
    (env.in_window _) env.wnd_bound hhs hdisc ?_ hact hrq hrttm ?_ ?_
  · intro hm
    exact absurd (by simp [rxVerd, hm]) hv2
  · intro h
    simp only [Bool.and_eq_true] at h
    exact ⟨hce h.1, hrst⟩
  · intro hc hacc _ _ hr
    have he := hreq hr
    rw [hce_back hc hacc he]
    simp [ecnOn, he]

/-! ## The burst after the arrival -/

/-- The receive observers do not move across `cwndReduced` events. -/
theorem obs_append_cwnd (a : Agreed) (q0 evs : List Event)
    (h : ∀ e ∈ evs, ∃ t, e = .cwndReduced t) :
    receiveState a (q0 ++ evs) = receiveState a q0 ∧
    peerFinSeq a (q0 ++ evs) = peerFinSeq a q0 ∧
    rcvdData a (q0 ++ evs) = rcvdData a q0 ∧
    recvOctets a (q0 ++ evs) = recvOctets a q0 ∧
    acceptedBytes a (q0 ++ evs) = acceptedBytes a q0 ∧
    rcvUpOffset a (q0 ++ evs) = rcvUpOffset a q0 ∧
    sentAcks a (q0 ++ evs) = sentAcks a q0 := by
  induction evs using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    obtain ⟨t, ht⟩ := h e (List.mem_append_right _ (List.mem_singleton_self e))
    have ih' := ih (fun e' he => h e' (List.mem_append_left _ he))
    have hc := TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs a (q0 ++ es) t
    rw [ht, ← List.append_assoc]
    exact ⟨hc.receive_state.trans ih'.1, hc.peer_fin_seq.trans ih'.2.1, hc.received_data.trans ih'.2.2.1,
      hc.recv_octets.trans ih'.2.2.2.1, hc.accepted_bytes.trans ih'.2.2.2.2.1,
      hc.rcv_up_offset.trans ih'.2.2.2.2.2.1, hc.sent_acks.trans ih'.2.2.2.2.2.2⟩


/-- The events of a burst after its `.received` entry are `cwndReduced`s. -/
theorem proj_burst_cwnd (rest : List (Entry Msg)) (hrest : ∀ e ∈ rest, BurstEntry e)
    (hnr : ∀ e ∈ rest, ∀ y m, e ≠ .received y m) :
    ∀ e ∈ proj rest, ∃ t, e = .cwndReduced t := by
  intro e he
  obtain ⟨a, ha, hae⟩ := List.mem_filterMap.mp he
  rcases hrest a ha with ⟨y, m, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨t, rfl⟩ |
      ⟨_, _, rfl⟩
  · exact absurd rfl (hnr _ ha y m)
  · simp [Entry.event?] at hae
  · simp [Entry.event?] at hae
  · simp [Entry.event?] at hae
  · simp only [Entry.event?, Option.some.injEq] at hae
    exact ⟨t, hae.symm⟩
  · simp [Entry.event?] at hae


/-- Burst entries are not RECEIVE calls: what the user received is kept. -/
theorem receivedStream_append_burst (tr es : List (Entry Msg)) (hes : ∀ e ∈ es, BurstEntry e) :
    receivedStream (tr ++ es) = receivedStream tr := by
  induction es generalizing tr with
  | nil => simp
  | cons e rest ih =>
    rw [show tr ++ e :: rest = (tr ++ [e]) ++ rest by simp,
      ih (tr ++ [e]) (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))]
    rcases hes e List.mem_cons_self with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [receivedStream]

theorem receivedStream_burst (tr rest : List (Entry Msg)) (x : Rx) (m : RecvMore)
    (hrest : ∀ e ∈ rest, BurstEntry e) :
    receivedStream (tr ++ Entry.received x m :: rest) = receivedStream tr := by
  apply receivedStream_append_burst
  intro e he
  rcases List.mem_cons.mp he with rfl | he'
  · exact Or.inl ⟨x, m, rfl⟩
  · exact hrest e he'

theorem procInc_proto (inc : Inc Msg) (x : Rx) (m : RecvMore) (rest : List (Entry Msg)) :
    (procInc inc (Entry.received x m :: rest)).proto = inc.proto ++ [.received x] ++ proj rest := by
  show proj (entries (procInc inc (Entry.received x m :: rest)).log) =
    proj (entries inc.log) ++ [Event.received x] ++ proj rest
  rw [procInc_entries, TcpProtoSpec.SendStream.proj_append, List.append_assoc]
  rfl


/-- Processing a receive and its reaction entries preserves the text
stage's cursor, buffer and held-octet clauses in the updated record. -/
theorem rx_payload_procInc {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c6 c' : conn.Conn B E} {inc : Inc Msg} {x : Rx} {m : RecvMore} {rest : List (Entry Msg)}
    (hrest : ∀ e ∈ rest, BurstEntry e) (hnr : ∀ e ∈ rest, ∀ y m', e ≠ .received y m')
    (hrecv : c'.recv = c6.recv) (hcold : c'.recv_cold = c6.recv_cold)
    (hbuf : c'.recv_buffer = c6.recv_buffer) (hearly : c'.early = c6.early)
    (h1 : RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]))
    (h2 : RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length)
    (h3 : RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x])) :
    let inc' := procInc inc (Entry.received x m :: rest)
    RcvSyncAt lwE c' inc'.agreed inc'.proto ∧
    RecvBufAt lwB c' inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length ∧
    RecvEarlyAt lwB lwE c' inc'.agreed inc'.proto := by
  intro inc'
  have hp : inc'.proto = inc.proto ++ [.received x] ++ proj rest := procInc_proto inc x m rest
  have ha : inc'.agreed = inc.agreed := rfl
  have hdl : (receivedStream (entries inc'.log)).length = (receivedStream (entries inc.log)).length := by
    show (receivedStream (entries (procInc inc (Entry.received x m :: rest)).log)).length = _
    rw [procInc_entries, receivedStream_burst _ _ x m hrest]
  obtain ⟨o1, o2, o3, o4, o5, _, o7⟩ :=
    obs_append_cwnd inc.agreed (inc.proto ++ [.received x]) (proj rest)
      (proj_burst_cwnd rest hrest hnr)
  have octets : peerOctets inc.agreed (inc.proto ++ [.received x] ++ proj rest) =
      peerOctets inc.agreed (inc.proto ++ [.received x]) := by unfold peerOctets; rw [o4]
  rw [hp, ha, hdl]
  unfold RcvSyncAt RecvBufAt RecvEarlyAt at *
  simp only [keptPeerFin] at h1 ⊢
  rw [hrecv, hcold, hbuf, hearly, o1, o2, o3, o4, octets, o5, o7]
  exact ⟨h1, h2, h3⟩

/-- The receive-side clauses carry from the row the text stage left, against
the log with the arrival, to a row with the same receive fields against the
record's last log after the burst. -/
theorem rx_clauses_procInc {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c6 c' : conn.Conn B E} {inc : Inc Msg} {x : Rx} {m : RecvMore} {rest : List (Entry Msg)}
    (hrest : ∀ e ∈ rest, BurstEntry e) (hnr : ∀ e ∈ rest, ∀ y m', e ≠ .received y m')
    (hrecv : c'.recv = c6.recv) (hcold : c'.recv_cold = c6.recv_cold)
    (hbuf : c'.recv_buffer = c6.recv_buffer) (hearly : c'.early = c6.early)
    (h1 : RcvSyncAt lwE c6 inc.agreed (inc.proto ++ [.received x]))
    (h2 : RecvBufAt lwB c6 inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length)
    (h3 : RecvEarlyAt lwB lwE c6 inc.agreed (inc.proto ++ [.received x]))
    (h4 : RxUrgentAt c6 inc.agreed (inc.proto ++ [.received x])
      (receivedStream (entries inc.log)).length) :
    let inc' := procInc inc (Entry.received x m :: rest)
    RcvSyncAt lwE c' inc'.agreed inc'.proto ∧
    RecvBufAt lwB c' inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length ∧
    RecvEarlyAt lwB lwE c' inc'.agreed inc'.proto ∧
    RxUrgentAt c' inc'.agreed inc'.proto (receivedStream (entries inc'.log)).length := by
  intro inc'
  obtain ⟨sync, buffer, early⟩ := rx_payload_procInc hrest hnr hrecv hcold hbuf hearly h1 h2 h3
  refine ⟨sync, buffer, early, ?_⟩
  have hp : inc'.proto = inc.proto ++ [.received x] ++ proj rest := procInc_proto inc x m rest
  have ha : inc'.agreed = inc.agreed := rfl
  have hdl : (receivedStream (entries inc'.log)).length = (receivedStream (entries inc.log)).length := by
    show (receivedStream (entries (procInc inc (Entry.received x m :: rest)).log)).length = _
    rw [procInc_entries, receivedStream_burst _ _ x m hrest]
  obtain ⟨_, _, _, _, _, urgent, _⟩ :=
    obs_append_cwnd inc.agreed (inc.proto ++ [.received x]) (proj rest)
      (proj_burst_cwnd rest hrest hnr)
  rw [hp, ha, hdl]
  unfold RxUrgentAt at h4 ⊢
  simpa only [hrecv, hcold, urgent] using h4

/-- A completed peer FIN on a row with no local FIN leaves the processed
record synchronized, with the close flags that match the CLOSE-WAIT row. -/
theorem completed_fin_procInc_state {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c final : conn.Conn B E}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {rest : List (Entry Msg)}
    (matched : RowMatchesInc lwB lwE l nm c inc) (establishedRow : c.state = .Established)
    (noLocalFin : c.send.fin = .None)
    (wire : ∀ t, Entry.wire (.closeRequested t) ∉ entries inc.log)
    (afterEstablished : established inc.agreed (inc.proto ++ [.received x]) = true)
    (closed : final.state = .CloseWait)
    (burst : ∀ e ∈ rest, BurstEntry e) (noReceive : ∀ e ∈ rest, ∀ r m', e ≠ .received r m') :
    let inc' := procInc inc (Entry.received x m :: rest)
    phase inc'.agreed inc'.proto = rowPhase final ∧
    timeWait inc'.agreed inc'.proto = false ∧
    closing inc'.agreed inc'.proto = false ∧
    lastAck inc'.agreed inc'.proto = false ∧
    ourFinAcked inc'.agreed inc'.proto = false := by
  have connected : HasFourTuple c.state := by rw [establishedRow]; trivial
  have noFin := (matched.fin_sent_iff connected).2 (Or.inl noLocalFin)
  have noClose := matched.no_close_requested_of_fin_none connected noLocalFin wire
  have initial := TcpLayerTopCloseArriveRfc.arrive_fin_to_closeWait inc.agreed inc.proto x noFin noClose
  let head := inc.proto ++ [.received x]
  have stays : ∀ es : List Event, (∀ e ∈ es, ∃ t, e = .cwndReduced t) →
      established inc.agreed (head ++ es) = true ∧
      timeWait inc.agreed (head ++ es) = false ∧
      closing inc.agreed (head ++ es) = false ∧
      lastAck inc.agreed (head ++ es) = false ∧
      ourFinAcked inc.agreed (head ++ es) = false := by
    intro es
    induction es using List.reverseRecOn with
    | nil =>
      intro _
      simpa only [List.append_nil, head] using And.intro afterEstablished initial
    | append_singleton prior event ih =>
      intro reactions
      obtain ⟨t, rfl⟩ := reactions event (List.mem_append_right _ (List.mem_singleton_self _))
      have previous := ih (fun e member => reactions e (List.mem_append_left _ member))
      have obs := TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed (head ++ prior) t
      rw [← List.append_assoc, obs.established, obs.time_wait, obs.closing, obs.last_ack, obs.our_fin_acked]
      exact previous
  intro inc'
  have hp : inc'.proto = head ++ proj rest := procInc_proto inc x m rest
  have ha : inc'.agreed = inc.agreed := rfl
  obtain ⟨after, tw, cl, la, fin⟩ := stays (proj rest) (proj_burst_cwnd rest burst noReceive)
  rw [hp, ha]
  exact ⟨by simp [phase, after, rowPhase, closed], tw, cl, la, fin⟩

#print axioms completed_fin_procInc_state

#print axioms rx_payload_procInc

#print axioms recvOk_go
#print axioms rx_clauses_procInc

end TcpLayerTopDataGeneralGoTextRecv
