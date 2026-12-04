import TcpLayer.Lemmas.Data.General.Proc.Host
import TcpLayer.Lemmas.Data.General.Go.TakesText
import TcpLayer.Lemmas.Data.General.Classify.Run
import TcpLayer.Lemmas.Data.General.OpenBranch
import TcpLayer.Lemmas.Data.General.Go.Text.Open
import TcpLayer.Lemmas.Data.General.Go.Text.Recv
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.Arrive.Ack
import TcpLayer.Lemmas.Data.Proc.Burst
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.User.Helpers
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Handshake.Reclaim
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.Arrive.Prep
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Specs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Calls
import TcpLayer.Lemmas.Close.Arrive.Untaken
import TcpLayer.Lemmas.Data.General.Go.Text.Zero
import TcpLayer.Lemmas.Data.General.Go.Text.Bounds
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.Go.Recv.Host
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Acks
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.ValidTrace
/-! # TcpLayerTopDataGeneralGo: the slice's endpoint log and host reading with SEG.ACK = SND.UNA, and GoStep on the slice for ProcRowOk (one module: the urgent steps restate the reads' match) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

/-! The crossed-handshake settlement an ACK may bring (`CrossingAckCompatible`): the
lowest stage that reads it is the slice's endpoint log below. -/

namespace TcpLayerTopDataGeneralGoAdvReact

/-- An ACK that first settles crossed SYN options agrees with both sides'
offers already present in the trace. -/
def CrossingAckCompatible (a : Agreed) (p : List Event) (x : Rx) : Prop :=
  crossingSyns p = true → crossingOptionsSettled p = false →
  crossingAckSeen (p ++ [.received x]) = true →
  (windowScaleSeen p = false → a.rcvShift = 0 ∧ a.sndShift = 0) ∧
    ((!((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
        (ourSyns p).any (fun o => !o.tsValues.isEmpty))) = true → a.tsOk = false)

theorem crossingAckCompatible_of_settled {a : Agreed} {p : List Event} {x : Rx}
    (settled : crossingSyns p = true → crossingOptionsSettled p = true) :
    CrossingAckCompatible a p x := by
  intro crossed unsettled _
  rw [settled crossed] at unsettled
  cases unsettled

/-- Append a processed non-SYN receive that can first settle crossed SYN options. -/
theorem validTraceUntimed_snoc_process_open_compatible {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (hnar : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hla : lastAck a p = true → ourFinAcked a p = false)
    (hntw : timeWait a p = false)
    (hports : ConnectionPortsOk (p ++ [.received x]))
    (hcap_none : (cfgOf secret).maxSndWndCap = none)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ x.t)
    (hno_syn : x.seg.header.flags.syn = false)
    (hcompat : CrossingAckCompatible a p x)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  have agreed := TcpLayerTopCloseArriveTwRfc.agreedOk_snoc_tw_nonSyn hno_syn
    (TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed hvalid) hcompat
  have event : EventOk net (cfgOf secret) a (p, .received x) :=
    ⟨agreed, hend,
      (fun h => by rw [hnar] at h; cases h),
      (fun h => by rw [hnpa] at h; cases h),
      (fun h acked => by rw [hla h] at acked; cases acked),
      (fun h => by rw [hntw] at h; cases h),
      hrecv⟩
  exact TcpLayerTopDataRfcRx.validTraceUntimed_snoc_received hvalid hports
    (fun cap someCap => by rw [hcap_none] at someCap; cases someCap) htime event

#print axioms validTraceUntimed_snoc_process_open_compatible

/-- Read negotiation from the matched row (any synchronized state with a
four-tuple) when the incoming ACK first settles a crossed handshake. The disabled send shift is the native
agreement readback for a peer that did not offer scaling. -/
theorem crossing_settlement_options {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state) (notSynSent : row.state ≠ .SynSent)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (sendShiftOff : row.agreed.scaling = .Off → row.agreed.send_shift.val = 0)
    (crossed : crossingSyns inc.proto = true)
    (unsettled : crossingOptionsSettled inc.proto = false) :
    (windowScaleSeen inc.proto = false → inc.agreed.rcvShift = 0 ∧ inc.agreed.sndShift = 0) ∧
      ((!((peerSyns inc.proto).any (fun o => !o.tsValues.isEmpty) &&
          (ourSyns inc.proto).any (fun o => !o.tsValues.isEmpty))) = true →
        inc.agreed.tsOk = false) := by
  obtain ⟨_, recvShift, sendShift, stamps, _, settled⟩ := matched.agreed_sync four notSynSent
  have notEstablished : established inc.agreed inc.proto = false := by
    cases state : established inc.agreed inc.proto
    · rfl
    · have contradiction := settled state crossed
      rw [unsettled] at contradiction
      cases contradiction
  obtain ⟨ourScale, bothStamps⟩ := offers notEstablished crossed unsettled
  constructor
  · intro noScale
    have scalingOff : row.agreed.scaling = .Off := by
      cases scale : row.agreed.scaling with
      | Off => rfl
      | On =>
        have peerScale :=
          TcpLayerTopInv.any_of_peerWsOffered ((matched.agreed_scaling_sync four notSynSent).1.mp scale)
        simp [windowScaleSeen, ourScale, peerScale] at noScale
    have recvZero := rows.receive_shift_sync i row slot four
    rw [scalingOff] at recvZero
    cases state : row.state <;> simp [HasFourTuple, state] at four notSynSent
    all_goals exact ⟨recvShift.trans (by simpa [state] using recvZero), sendShift.trans (sendShiftOff scalingOff)⟩
  · intro noStamps
    cases enabled : row.agreed.stamps with
    | Off => simpa [enabled] using stamps
    | On =>
      obtain ⟨peer, ours⟩ := bothStamps enabled
      simp [peer, ours] at noStamps

#print axioms crossing_settlement_options

end TcpLayerTopDataGeneralGoAdvReact

namespace TcpLayerTopDataGeneralGo

open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible crossingAckCompatible_of_settled
  validTraceUntimed_snoc_process_open_compatible crossing_settlement_options)

/-- **`CrossingAckCompatible` on a row that takes text**: the crossed handshake is settled on an
established log (ISS < SND.UNA), and read off the row at SND.UNA = ISS (the FIN-WAIT-1 row a
CLOSE in SYN-RECEIVED left; `crossing_settlement_options`). -/
theorem crossingAckCompatible_of_row {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState} {x : Rx}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s i c)
    (four : HasFourTuple c.state) (notSynSent : c.state ≠ .SynSent)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (sendShiftOff : c.send.una = c.send.iss → c.agreed.scaling = .Off →
      c.agreed.send_shift.val = 0) :
    CrossingAckCompatible inc.agreed inc.proto x := by
  intro hcross hunset _
  by_cases hu : c.send.una = c.send.iss
  · exact crossing_settlement_options rows slot four notSynSent hm (hm.crossing_offers four)
      (sendShiftOff hu) hcross hunset
  · have hiu : c.send.iss.val < c.send.una.val := by
      have hle := env.iss_le_una
      have hne : c.send.una.val ≠ c.send.iss.val := fun e => hu (UScalar.eq_of_val_eq e)
      omega
    have hss := hm.snd_sync four (Nat.lt_of_lt_of_le hiu env.una_le_max)
    have hest : established inc.agreed inc.proto = true := by
      unfold established
      rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
    have hset := (hm.agreed_sync four notSynSent).2.2.2.2.2 hest hcross
    rw [hset] at hunset
    cases hunset

section SliceTrace
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
/-- `CrossingAckCompatible` past our SYN (ISS < SND.UNA): the log is established, so a crossed
handshake is already settled. -/
theorem crossingAckCompatible_of_iss_lt {lwB : PoolProofs.Lawful iR iM}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E}
    {inc : Inc Msg} {rs : ReceiveState} {x : Rx}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs) (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hiu : c.send.iss.val < c.send.una.val) :
    CrossingAckCompatible inc.agreed inc.proto x := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnss : c.state ≠ .SynSent := by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  exact crossingAckCompatible_of_settled ((hm.agreed_sync hft hnss).2.2.2.2.2 hestL)


/-- `CrossingAckCompatible` on a row that takes text under `TextIss`: SND.UNA = ISS only outside
ESTABLISHED (`RowsInv.syn_una_iss_sync`), so our SYN is acknowledged and the log established. -/
theorem crossingAckCompatible_of_textIss {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    (rows : RowsInv mem laws config key s cs l) (slot : SlotSome mem s i c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i c) c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c) (x : Rx) :
    CrossingAckCompatible inc.agreed inc.proto x := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hlt | hge
    · exact hlt
    · by_cases he : c.state = .Established
      · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
        rcases (rows.syn_una_iss_sync i c slot hft).2 heq with h0 | h0 | h0 | h0 <;>
          rw [he] at h0 <;> cases h0
      · exact absurd (hkiss he) (by omega)
  exact crossingAckCompatible_of_iss_lt env hm hest hiu

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveAckSyncSpec
  TcpLayerTopCloseArriveUnaSpec in
open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopDataGeneralGoLog
  TcpLayerTopDataGeneralGoAckObs TcpLayerTopFrame in
open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveUnaSpec
  TcpLayerTopDataGeneralGoLog TcpLayerTopFrame in

/-- On an open row, no position the log calls outstanding lies below SND.UNA. -/
theorem not_lt32_una_of_outstanding (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) (y : UInt32)
    (hout : outstanding (sndState a p) y = true) : lt32 y (sndState a p).una = false := by
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat (sndState a p)
    c.send.una.val c.send.max.val y env.snd_una env.snd_nxt env.una_le_max
    (by have := env.flight_le; omega) hout
  rw [env.snd_una, TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
  have := env.flight_le
  simp only [decide_eq_false_iff_not, not_and, Nat.not_lt]
  intro h0
  omega

private theorem entry_time_le_proj {tr : List (Entry Msg)} {t : Nat}
    (ht : ∀ e ∈ tr, e.time ≤ t) : ∀ ev ∈ proj tr, ev.time ≤ t :=
  TcpLayerTopHandshakeReclaim.entry_time_le_of_proj ht

/-- The actual receive and optional urgent report satisfy the endpoint rules
when the arrival acknowledges no new octet. The urgent evidence identifies
the report queued by the receive stage. -/
theorem go_slice_trace_urgent (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) 
    (hcompat : CrossingAckCompatible inc.agreed inc.proto x)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) :
    EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ Entry.received x m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) inc.start.isReopened := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hnla : lastAck inc.agreed inc.proto = false := by
    have h := (hm.state_sync hft).2.2.1
    rcases hest with e | e | e <;> rw [e] at h <;> exact h
  have hV := validTraceUntimed_snoc_process_open_compatible htr.2.2.2.2.1
    hm.not_ended hm.not_awaiting_rst hm.not_pending_abort
    (fun h => by change lastAck inc.agreed inc.proto = true at h; rw [hnla] at h; cases h)
    env.time_wait hports rfl
    (fun last hl => entry_time_le_proj htime last (List.mem_of_getLast? hl)) hsyn hcompat hrecv
  have huna := sndState_una_snoc_rx_at_una inc.agreed inc.proto x hnoadv
  have hnoy : ∀ y, outstanding (sndState inc.agreed inc.proto) y = true →
      lt32 y (sndState inc.agreed (inc.proto ++ [Event.received x])).una = true → False := by
    intro y hout hlt
    rw [huna, not_lt32_una_of_outstanding lwB lwE env y hout] at hlt
    cases hlt
  have hburst := TcpLayerTopDataProcBurst.proc_rx_react_burst_ok (optRtt := none) (optUrg := optUrg)
    (optCong := none) (emitCwndRed := false) htr hm.no_pending_obl hact hsyn
    (fun h => by
      have impossible : timeWait inc.agreed inc.proto = true := h
      rw [env.time_wait] at impossible
      cases impossible)
    hchallenge hm.not_ended htime hV
    hlocal hret hm.no_abort_call
    (fun h => by
      have h2 : phase inc.agreed inc.proto = .start := h
      rw [env.phase] at h2; cases h2)
    (fun _ _ _ hi _ _ ⟨y, _, hout, hlt⟩ => (hnoy y (by have h := hout _ hi (Nat.le_refl _); rwa [List.take_of_length_le (Nat.le_refl _)] at h) hlt).elim)
    (fun _ _ _ _ _ _ _ _ _ _ hi _ _ ⟨y, _, hout, hlt⟩ => (hnoy y (by have h := hout _ hi (Nat.le_refl _); rwa [List.take_of_length_le (Nat.le_refl _)] at h) hlt).elim)
    (fun _ h => by cases h) hurg_ok (fun _ h => by cases h) (fun h => by cases h)
    hurg_new ?_ (fun _ _ _ _ _ _ _ ⟨y, _, hout, hlt⟩ => (hnoy y hout hlt).elim)
  · simpa [TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd] using hburst
  · intro h
    unfold repairs at h
    have han : acksNew inc.agreed inc.proto x = false := by
      unfold acksNew; rw [huna]; exact TcpProtoSpec.SendStream.lt32_self _
    split at h
    · simp only [Bool.and_eq_true] at h
      exact absurd h.2 (by rw [show proj (entries inc.log) = inc.proto from rfl, han]; decide)
    · cases h

/-- The endpoint log of the slice's record after the arrival, when SEG.ACK
does not advance SND.UNA (SEG.ACK = SND.UNA or an old ACK: no octet newly acknowledged, so no RTT sample, congestion step or
loss reaction is owed) and the segment carries no URG: the record's last log
with `.received x m` appended meets the untimed endpoint rules and has no
pending endpoint obligation. The decision's `RecvOk` is `go_slice_recv`'s;
`hports`, `hlocal` and `hret` are what the take path furnishes about the
arrival's ports, the local address and IP options. -/
theorem go_slice_trace (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg : x.seg.header.flags.urg = false)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) :
    EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
        (entries inc.log ++ [Entry.received x m]) inc.start.isReopened ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed
        (entries inc.log ++ [Entry.received x m]) inc.start.isReopened := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have h := go_slice_trace_urgent (optUrg := none) rb key net lwB lwE env hm (Or.inl hest)
    (crossingAckCompatible_of_iss_lt env hm (Or.inl hest) hiu) htr
    hrecv hact hsyn hchallenge (fun n hn => by cases hn) (by
      intro _ _ uOff hu
      simp [rxUrgentOffset, rxUrgent, hurg] at hu) hnoadv hports htime hlocal hret
  simpa [TcpLayerTopDataProcBurst.optEntry] using h

#print axioms go_slice_trace_urgent

/-- The host reads the receive and the same optional urgent report whose
endpoint evidence justifies the reaction burst. -/
theorem go_slice_reads_urgent (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair)) :
    let rest : List (CallsEv Msg) := match optUrg with
      | none => []
      | some n => [.queueReport nm x.t (.urgent n)]
    let es : List (Entry Msg) := TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
    HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: rest))
      (Function.update cs nm
        (init ++ [TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es)])) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  dsimp only
  let rest : List (CallsEv Msg) := match optUrg with
    | none => []
    | some n => [.queueReport nm x.t (.urgent n)]
  let es : List (Entry Msg) := TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
  have hmem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 nm hm.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc hmem
  have htr' := go_slice_trace_urgent rb key net lwB lwE env hm (Or.inl hest)
    (crossingAckCompatible_of_iss_lt env hm (Or.inl hest) hiu) htr hrecv hact hsyn hchallenge hurg_ok hurg_new hnoadv
    hports htime hlocal hret
  have hes : ∀ e ∈ es, TcpLayerTopDataGeneralGoReads.ReactEntry e ∧ e.time = x.t := by
    cases optUrg with
    | none => simp [es]
    | some n =>
      intro e he
      simp only [es, TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at he
      subst e
      exact ⟨Or.inr (Or.inl ⟨x.t, .urgent n, rfl⟩), rfl⟩
  have hrest : toHostLog rest =
      es.map fun e => HostEv.conn nm (TcpLayerTopDataGeneralGoReads.reactTag e) := by
    cases optUrg <;>
      simp [rest, es, toHostLog,
        TcpLayerTopDataGeneralGoReads.reactTag]
  have h := TcpLayerTopDataGeneralGoReads.hostReads_proc_burst (rest := rest) (es := es) hR
    hm.in_names hcs hm.not_ended (by rw [env.phase]; intro hh; cases hh) htimeH hact
    hes hrest hfits hdispatch
    (fun n hn => by rw [hnet] at hn; obtain rfl := Option.some.inj hn; exact htr'.1)
  refine ⟨?_, htr'.2⟩
  cases optUrg <;> simpa only [rest, es] using h

/-- `ProcOut.reads` for the slice with SEG.ACK at or below SND.UNA and no URG: the
host still reads its events after `procEv nm inc.pair x m` with no
reaction, the record's last log becoming `procInc inc [.received x m]`.
`hnet` ties the decision's network to the record's pair, `hfits` and
`hdispatch` are the take path's demultiplexing of the arrival to this TCB,
and `htimeH` bounds the host log's times by the arrival's. -/
theorem go_slice_reads (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {x : Rx} {m : RecvMore}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg : x.seg.header.flags.urg = false)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair)) :
    HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig
      (toHostLog (l ++ [procEv nm inc.pair x m]))
      (Function.update cs nm (init ++ [TcpLayerTopDataGeneralGoLog.procInc inc [Entry.received x m]])) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [Entry.received x m]) inc.start.isReopened := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have h := go_slice_reads_urgent (optUrg := none) rb key net lwB lwE hR hcs env hm hest hiu
    hnet hrecv hact hsyn hchallenge (fun n hn => by cases hn) (by
      intro _ _ uOff hu
      simp [rxUrgentOffset, rxUrgent, hurg] at hu) hnoadv hports htimeH hlocal hret hfits hdispatch
  simpa [TcpLayerTopDataProcBurst.optEntry] using h

#print axioms go_slice_reads_urgent

end SliceTrace

/-! ## `GoStep`'s conclusion on the slice, but for `ProcRowOk` and the ACK deadlines -/

section SliceOut

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv

open TcpLayerTopDataGeneralGoLog (procInc)

open TcpLayerSackInv (boardOf)

open TcpLayerTopDataRunsMem (boardSeqs)

/-- The actual receive stages and final row determine the optional urgent
report in both the host log and the endpoint log. This composes the existing
receive certificate with its text report and host-reading certificates. -/
theorem goStep_slice_urgent_reads {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair)) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n));
      let rest : List (CallsEv Msg) := match optUrg with
        | none => []
        | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)];
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l') (Function.update cs (slotRecordId at_ c) (init ++ [inc'])) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (optUrg = none → c'.reports = c.reports ∧
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      (∀ n, optUrg = some n → UrgentSet c c' n) ∧
      RxUrgentAt c' inc.agreed (inc.proto ++ [.received x])
        (receivedStream (entries inc.log)).length ∧
      c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
      (c'.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v →
          v ≤ (receivedStream (entries inc.log)).length) ∧
      ArriveTextOpenPost (bufLaw laws) (runsLaw laws) c5 c6 sg bytes ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hsui := (hRows.syn_una_iss_sync at_ c hslot hft).2
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest
      hrfin hnoKept hfin0 hverd hce_back hbytes hdata samp hsamp
  have hearly : c'.early = c6.early := by
    by_cases h6c : c6.state = .Closed
    · rw [hcl h6c]
    · obtain ⟨u, -, hu⟩ := hncl h6c; rw [hu]
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x optUrg es rest inc' l'
  let t := (tcpHostForm config.receive_bytes key).clock l now
  have hrecvx := hx.1
  have hxt : x.t = t := hnow
  -- `SND.ISS < SND.UNA` on an ESTABLISHED row.
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hlt | hge
    · exact hlt
    · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  -- The host's times are at most the call's clock.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ t := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hxt]; omega
  obtain ⟨hurg_ok, hurg_new, hnone, hsome, hur, hlo, hsignal⟩ :=
    go_slice_text_urgent (bufLaw laws) (runsLaw laws) (c' := c') env hmatch0 (Or.inl hest) hrfin hk
      (TcpLayerTopDataGeneralGoTextUrg.urgentPost_of_open hx.2.2.2.2.2) hseg hurgp rfl (phase_synchronized_of_established hx.2.2.2.2.1) rfl
      (fun h => by obtain ⟨u, -, hu⟩ := hncl h; rw [hu])
  obtain ⟨hreads, hnp⟩ := go_slice_reads_urgent config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) hR hcs_nm env hmatch0 hest hiu hnet hrecvx rfl hsyn
    (by constructor <;> intro suppressed <;> cases suppressed) hurg_ok hurg_new (by rw [env.snd_una]; exact hnoadv)
    (hports _) htimeH hlocal hret hfits hdispatch
  refine ⟨hrecvx, ?_, ?_, hnone, hsome, hur, hlo, hsignal, hx.2.2.2.2.2, hncl⟩
  · cases optUrg <;> simpa only [es, rest] using hreads
  · rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact hnp

#print axioms goStep_slice_urgent_reads

/-- `GoStep`'s conclusion on the ESTABLISHED, accepted, pre-FIN slice whose
segment carries no URG and whose SEG.ACK is SND.UNA (no octet newly
acknowledged): the processed decision meets `RecvOk`, and the run's row `c'`
with the record's new last log `procInc inc [.received x m]` (no reaction,
no report) meets every clause of `ProcOut` but two, which it takes: the
per-slot clauses of the row (`ProcRowOk`) and the record's ACK deadlines
(`acks`). The branch is `hest`, `hrfin`, `hfin`, `hverd`, `hurg` and `hak`;
`hce_back`, `hbytes`, `hdata`, `hnet`, `hports`, `hlocal`, `hret`,
`hfits` and `hdispatch` are what `Tcp.take` furnishes and `GoStep` does not
carry. -/
theorem goStep_slice {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    (hkeep : c'.agreed.stamps = .Off → c.karn.active = true → c'.karn.active = true) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧ StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let inc' := procInc inc [Entry.received x m];
      let t := (tcpHostForm config.receive_bytes key).clock l now;
      let l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m];
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (((tcpHostForm config.receive_bytes key).Recoverable l t →
        AckDeadlinesOkCalls l' (slotRecordId at_ c) inc'.agreed inc'.proto ∧
          ∀ idx r, inc'.proto[idx]? = some (.received r) →
            needsAck inc'.agreed (inc'.proto.take idx) r = true →
            r.t + ackDelayMs ≤ t →
            (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
              tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
            AckDeferredBelow l' (slotRecordId at_ c) r) →
      ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      ProcOut mem laws config key s' cs l t at_ c c' init inc x m [] inc' none) := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hsui := (hRows.syn_una_iss_sync at_ c hslot hft).2
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest
      hrfin hnoKept hfin0 hverd hce_back hbytes hdata samp hsamp
  have hearly : c'.early = c6.early := by
    by_cases h6c : c6.state = .Closed
    · rw [hcl h6c]
    · obtain ⟨u, -, hu⟩ := hncl h6c; rw [hu]
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x inc' t l'
  have hrecvx := hx.1
  have hxt : x.t = t := hnow
  -- `SND.ISS < SND.UNA` on an ESTABLISHED row.
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hlt | hge
    · exact hlt
    · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  -- The host's times are at most the call's clock.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ t := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hxt]; omega
  have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hseg.flags]; exact hurg
  obtain ⟨hgen, hends, hst', hncl', hnls, hnow', hdef, hrep, hadv⟩ :=
    go_slice_row (bufLaw laws) (runsLaw laws) (t := t) hk hest hx.2.2.2.2.2 hurg' hncl (by rw [hnow])
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hreads, hnp⟩ := go_slice_reads config.receive_bytes key net (bufLaw laws) (runsLaw laws) hR
    hcs_nm env hmatch0 hest hiu hnet hrecvx rfl hsyn
    (by constructor <;> intro suppressed <;> cases suppressed) hurg
    (by rw [env.snd_una]; exact hnoadv) (hports _) htimeH hlocal hret
    hfits hdispatch
  have hnp' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened := by
    rw [show inc' = procInc inc [Entry.received x m] from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact hnp
  refine ⟨hrecvx, hnp', fun hacks hok est => ?_⟩
  refine
    { time := hxt
      rest_internal := fun e he => by cases he
      rest_reports := fun e he => by cases he
      rest_urgent := fun n hn => by cases hn
      reads := hreads
      carried := rfl
      syns := ?_
      acks := hacks
      gen := hgen
      ends := hends
      not_closed := hncl'
      not_listen := hnls
      now_le := hnow'
      deferred := hdef
      reports_none := fun _ => hrep
      reports_some := fun n hn => by cases hn
      advice := hadv
      ok := hok
      agreed := fun _ => rfl
      burst := burst_of_procInc inc x m (es := []) (fun _ he => nomatch he)
      rto_est := est
      karn_settle := TcpLayerTopDataGeneralGo.karn_settle_of_keep hkeep
      loss_una := TcpLayerTopDataGeneralGo.loss_una_of_procInc (fun _ _ h => nomatch h) }
  have hp : inc'.proto = inc.proto ++ [.received x] := by
    rw [show inc' = procInc inc (Entry.received x m :: []) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto]
    simp [proj]
  rw [hp]
  exact TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet _ _
    (fun e he => by
      rw [List.mem_singleton] at he; subst he
      exact ⟨rfl, fun r hr => by cases hr; exact hsyn⟩)
    (hRows.all_syns_ws _ hmatch0.in_names inc hmem)

end SliceOut

section SliceUrgentOut

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv

open TcpLayerTopDataGeneralGoLog (procInc)

open TcpLayerSackInv (boardOf)

open TcpLayerTopDataRunsMem (boardSeqs)

/-- The actual optional urgent report satisfies the host's processed-row
contract once the ordinary post-row invariant is established. -/
theorem goStep_slice_urgent {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (hkeep : c'.agreed.stamps = .Off → c.karn.active = true → c'.karn.active = true) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n));
      let rest : List (CallsEv Msg) := match optUrg with
        | none => []
        | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)];
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
        ProcOut mem laws config key s' cs l
          ((tcpHostForm config.receive_bytes key).clock l now)
          at_ c c' init inc x m rest inc' optUrg) := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  obtain ⟨c5, c6, h6, hk, hearly, hread⟩ := goStep_slice_urgent_reads
    hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun
    hest hrfin hnoKept hfin0 hverd hurgp hnoadv hce_back hbytes hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x optUrg es rest inc' l'
  obtain ⟨hrecvx, hreads, hnp, hnone, hsome, _, _, _, hpost, htail⟩ := hread
  have hst6 : c6.state = .Established := by rw [hpost.1]; exact (hk.2.2.2.1.eq_of_ne (by rw [hest]; intro e; cases e)).trans hest
  obtain ⟨u, _, hfinal⟩ := htail (by rw [hst6]; intro h; cases h)
  have gen : c'.generation = c.generation := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.1
  have ends : c'.ends = c.ends := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.1
  have state : c'.state = .Established := by rw [hfinal]; exact hst6
  have clk : c'.now = c.now := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.2.1
  have adv : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
    rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.2.2.2.2.1
  have defbit : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have takepost := hpost.2.2.2.2.2.2.2
    dsimp only [TakeTextBytesPost] at takepost
    have postmask := takepost.2.2.2.2.2.2.2.2.2.1
    rw [hfinal]
    exact postmask.trans hk.2.2.2.2.2.2.2.2.2.1
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have proto : inc'.proto = inc.proto ++ [.received x] := by
    rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto]
    have erased : ∀ o : Option Nat, proj (TcpLayerTopDataProcBurst.optEntry o
        (fun n => Entry.report (Message := Msg) x.t (.urgent n))) = [] := by
      intro o; cases o <;> rfl
    rw [erased, List.append_nil]
  refine ⟨hrecvx, hnp, fun hok est => ?_⟩
  refine
    { time := hnow
      rest_internal := ?_
      rest_reports := ?_
      rest_urgent := ?_
      reads := hreads
      carried := rfl
      syns := ?_
      acks := by
        have ha := go_slice_acks_urgent (x := x) (m := m) (optUrg := optUrg)
          hrel hR hRows hcs_nm hmatch0 hnow hfresh
        cases hopt : optUrg <;> simpa only [es, rest, inc', hopt] using ha
      gen := gen
      ends := ends
      not_closed := by rw [state]; intro h; cases h
      not_listen := by rw [state]; intro h; cases h
      now_le := by rw [clk]; exact Nat.le_of_eq hnow
      deferred := defbit
      reports_none := fun hn => (hnone hn).2
      reports_some := hsome
      advice := adv
      ok := hok
      agreed := fun _ => rfl
      burst := burst_of_procInc inc x m (reactEntry_optUrgent optUrg x.t)
      rto_est := est
      karn_settle := TcpLayerTopDataGeneralGo.karn_settle_of_keep hkeep
      loss_una := TcpLayerTopDataGeneralGo.loss_una_of_procInc (fun _ _ h => by
        change _ ∈ TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) at h
        cases hopt : optUrg <;> simp [hopt, TcpLayerTopDataProcBurst.optEntry] at h) }
  · intro e he
    cases hopt : optUrg with
    | none => simp [rest, hopt] at he
    | some n =>
      simp only [rest, hopt, List.mem_singleton] at he
      subst e
      exact Or.inr (Or.inl ⟨.urgent n, rfl⟩)
  · intro e he r hr
    cases hopt : optUrg with
    | none => simp [rest, hopt] at he
    | some n =>
      simp only [rest, hopt, List.mem_singleton] at he
      subst e
      cases he
      exact ⟨n, rfl, rfl⟩
  · intro n hn
    cases hopt : optUrg with
    | none => rw [hopt] at hn; cases hn
    | some k =>
      rw [hopt] at hn
      obtain rfl := Option.some.inj hn
      simp [rest, hopt]
  · rw [proto]
    exact TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet _ _
      (fun e he => by
        rw [List.mem_singleton] at he; subst he
        exact ⟨rfl, fun r hr => by cases hr; exact hsyn⟩)
      (hRows.all_syns_ws _ hmatch0.in_names inc hmem)

#print axioms goStep_slice_urgent

end SliceUrgentOut

section SliceFresh

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv

open TcpLayerTopDataGeneralGoLog (procInc)

open TcpLayerSackInv (boardOf)

open TcpLayerTopDataRunsMem (boardSeqs)

open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

/-- `goStep_slice` with the ACK deadlines discharged by `go_slice_acks`
from the strict historic timing premise `hfresh` of the record's log before
the arrival: the slice's run meets `ProcOut` given the row's `ProcRowOk`. -/
theorem goStep_slice_fresh {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (hkeep : c'.agreed.stamps = .Off → c.karn.active = true → c'.karn.active = true) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧ StageKeep c c5 ∧ c'.early = c6.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)) samp;
      let inc' := procInc inc [Entry.received x m];
      let t := (tcpHostForm config.receive_bytes key).clock l now;
      let l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m];
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
      ProcOut mem laws config key s' cs l t at_ c c' init inc x m [] inc' none) := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  obtain ⟨c5, c6, h6, hk, he, hx⟩ := goStep_slice hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hnoKept hfin0 hverd hurg hnoadv hce_back hbytes hdata hnet m hlocal hret samp hsamp hports hfits hdispatch hkeep
  refine ⟨c5, c6, h6, hk, he, ?_⟩
  intro x inc' t l'
  exact ⟨hx.1, hx.2.1,
    fun hok est => hx.2.2 (go_slice_acks hrel hR hRows hcs_nm hmatch0 hnow hfresh) hok est⟩

end SliceFresh

end TcpLayerTopDataGeneralGo
