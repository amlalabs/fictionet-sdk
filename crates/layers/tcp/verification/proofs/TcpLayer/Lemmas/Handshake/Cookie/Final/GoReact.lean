import TcpLayer.Lemmas.Handshake.Cookie.Final.Facts
import TcpLayer.Lemmas.Handshake.Cookie.Path.AckGo
import TcpLayer.Lemmas.Handshake.Cookie.Host2.React
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Receive
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.SlotWf
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.LogClauses
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Host
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.SynRecvGoCongNative
import TcpLayer.Lemmas.Data.General.Go.Urgent
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

/-!
# The go step's reactions on the row a cookie confirmation seats

RFC 4987 section 3.6 with RFC 9293 section 3.10.7.4: the seated row `c`
(`cookieSynAckSent seatedRow sent`, SYN-RECEIVED) takes the confirming <ACK>
on the SYN-RECEIVED go path. The go step logs the <ACK>'s own reactions as
`SynRecvGoStep` does: an RTT sample (`rttOf c ..`), an urgent report
(`urgentReport c c' sg`), the first congestion record (the processed row's
congestion state) and a window cut (`eceCut c sg`). On the seated row:

* `seated_no_sample`, `seated_rtt_none`: no RTT sample. The rebuilt <SYN,ACK> was not timed
  (Karn's timer is off, `Run.karnOff`) and the connection agreed no
  Timestamps, so `ackRttSample` has nothing (RFC 6298 section 3, RFC 4987
  section 3.6).
* `seated_no_cut`: no window cut. The connection agreed no ECN (the rebuilt
  <SYN> carries no ECE or CWR), so `handle_ece` is never called (RFC 3168
  section 6.1.2).
* `seated_urgent`: the urgent report's justification on the log before the
  <ACK> (the listener's log and the rebuilt pair), as `cookie_react` reads it
  (`UrgentOk`): `go_urgent_report_log` on the seated row's match
  (`seated_butKarn`), RFC 9293 section 3.10.7.4, sixth check.
* `seated_record`: the first congestion record is valid after the arrival
  and the report (RFC 5681 sections 2 and 3.1): the log was never established
  before the <ACK>, so it holds no congestion record; the record's window is
  at most the initial window of its SMSS (the ACK stage keeps SMSS and does not
  grow cwnd, `synRecv_go_cong_native`; `accept_syn` opens cwnd at IW); the SYN
  and SYN,ACK were each sent once (`synLost` is false); and SMSS is within the
  cap (`smssCap`: SendMSS is the cookie's MSS, the path limit the opening one,
  no Timestamps, no source route).

`AdvReactionOk` is not used here: its last clause asks an RTT sample for every
once-sent segment the ACK acknowledges, read on the log with the rebuilt
<SYN,ACK>, which owes none (deviation 5).

Native check (`cookie_seat_fact.rs`, 300,000 runs):
210,698 seated confirmations; no RTT estimate; ECN off and no reduction;
every <ACK> with URG (70,058) queues the urgent report with the remaining
count SEG.UP (= `uOff - consumed`, nothing consumed, SEG.SEQ = RCV.NXT), none
without; the first record has cwnd = IW(SMSS) (2,144 to 17,880), ssthresh at
its initial value 65535 * 2^14, SMSS the send MSS (536 to 8,940) within
min(peer MSS, 1460 / 1220) on the standalone takes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerCookieSeatedPremises
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataProcBurst (optEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieFinal

variable {M Bf Rn Rw Ow : Type}

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}

/-- **No RTT sample on the seated row**: the rebuilt <SYN,ACK> was not timed,
the packet table holds no packet at the SYN, and no Timestamps were agreed. -/
theorem seated_no_sample
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent)
    (stamps : Option (U32 × U32)) (ack : U64) (tv : U32) :
    TcpLayerTopCloseArriveAckSpec.ackRttSample mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) stamps
      (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.send.una ack tv = none := by
  have karn : (TcpEffect.cookieSynAckSent seatedRow sent eff).karn.active = false := run.karnOff
  have noStamps : (TcpEffect.cookieSynAckSent seatedRow sent eff).incarnation.agreed.stamps = .Off := by
    obtain ⟨start, -, -, heq⟩ := run.closed
    rw [heq]
    exact run.acceptedFacts.stamps
  have wf := (TcpLayerCookieSeatedPremises.seated_slotWfWith run (matched := True) fun _ => trivial).1
  have facts := run.seatedFacts
  have connected := wf.connected (by rw [facts.state]; trivial)
  have once := TcpLayerFlight.flight_sent_once_syn wf.flight.bounds (Nat.le_of_lt connected.max_lt_limit)
    (Nat.le_of_eq (congrArg UScalar.val facts.una)) ack
    (TcpEffect.sendingFinAt (TcpEffect.cookieSynAckSent seatedRow sent eff).send.fin)
  unfold TcpLayerTopCloseArriveAckSpec.ackRttSample
  rw [TcpLayerTopCloseArriveAckSpec.ownSentAt_of_resent _ _ once]
  simp [karn, noStamps]

/-- The receive's RTT reaction on the seated row: none (`seated_no_sample`). -/
theorem seated_rtt_none
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent)
    (stamps : Option (U32 × U32)) (ack : U64) (tv : U32) :
    TcpLayerTopDataGeneralGoRttInputs.rttOf (runsLaw laws) (TcpEffect.cookieSynAckSent seatedRow sent eff) stamps
      ack tv = none := by
  unfold TcpLayerTopDataGeneralGoRttInputs.rttOf
  split
  · rw [seated_no_sample run]; rfl
  · rfl

/-- **No window cut on the seated row**: the connection agreed no ECN. -/
theorem seated_no_cut
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent)
    (seg : arrive.Seg) :
    decide (TcpLayerTopDataGeneralGoSameAckFields.eceCut
      (TcpEffect.cookieSynAckSent seatedRow sent eff) seg) = false := by
  have off := (run.seatedFacts).ecn
  refine decide_eq_false (fun cut => ?_)
  have block := cut.1
  simp [TcpLayerTopDataGeneralGoSameAckFields.eceBlock, TcpLayerTopDataGeneralGoTextRecv.ecnOn,
    off] at block

end

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff free : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {seatedRow c' : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}
  {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
  {ce : Bool} {reply : arrive.Reply}

/-- **The urgent report's justification** on the log before the <ACK> (the
listener's log and the rebuilt pair), for the report the go step queues on
the seated row: `go_urgent_report_log` on the seated row's match. `hnxt` is
the record's decision on the <ACK> (RCV.NXT, the seated row's). -/
theorem seated_urgent
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (localPort : ends.local_port = row.ends.local_port)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c'))
    (hnxt : y.d.rcvNxt = UInt32.ofNat (TcpEffect.cookieSynAckSent seatedRow sent eff).recv.next.val) :
    TcpLayerCookieHost2.UrgentOk a (entries inc.log ++ [.received r rm, .sent s sm]) y
      (TcpLayerTopDataGeneralGoTextUrg.urgentReport (TcpEffect.cookieSynAckSent seatedRow sent eff) c'
        sg) := by
  obtain ⟨st0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept
      run.seatIss run.synAckEnd
  obtain ⟨wf, -⟩ := seated_slotWfWith run (matched := True) (fun _ => trivial)
  have recv := seated_receive run
  obtain ⟨-, hverd, ⟨hrst, hsyn, hack⟩, ack, -, -, -, -, -, hlift, hadv, hmax, hlow, -⟩ :=
    TcpLayerCookieSeatedAck.seated_ack_go run.listening run.accept run.seatIss run.synAckEnd op.acked rfl wf
      bits op.ackSeg sack sackLen
  obtain ⟨-, -, -, -, -, hrem⟩ :=
    TcpLayerTopHandshakeSynRecvGoHost.synRecv_go_host st0 wf recv.hrfin recv.hnoKept op.ackSeg
      hrst (TcpLayerOldSyn.past_of_no_syn hsyn) hack hverd hbytes hlift hadv hmax hlow hrun
  have hm := seated_butKarn run op localPort
  have hst : (TcpEffect.cookieSynAckSent seatedRow sent eff).state = .SynReceived := st0
  have hft : HasFourTuple (TcpEffect.cookieSynAckSent seatedRow sent eff).state := by
    rw [hst]; trivial
  have hnss : (TcpEffect.cookieSynAckSent seatedRow sent eff).state ≠ .SynSent := by
    rw [hst]; intro h; cases h
  have sh := op.shape
  have hph : phase (seatInc inc p a r rm s sm).agreed (seatInc inc p a r rm s sm).proto ≠ .synSent := by
    show phase a (seatInc inc p a r rm s sm).proto ≠ .synSent
    rw [op.proto, TcpLayerCookieTrace.phase_rs a sh]; intro h; cases h
  have hest : phase (seatInc inc p a r rm s sm).agreed
      ((seatInc inc p a r rm s sm).proto ++ [.received y]) = .synchronized := by
    show phase a ((seatInc inc p a r rm s sm).proto ++ [.received y]) = .synchronized
    rw [op.proto]; exact TcpLayerCookieTrace.phase_rsy a sh op.ackTaken
  have urg := (TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws) (c6 := c')
    hm hft hnss hph recv.hrfin op.ackSeg hest hnxt hrem).1
  intro n some
  have h := urg n some
  rw [← seatInc_entries]
  exact h

/-- A received segment without <SYN> is no lost SYN or SYN,ACK (RFC 5681
section 3.1, `synLost`). -/
theorem synLost_snoc_rx (p : List Event) (x : Rx) (hsyn : x.seg.header.flags.syn = false) :
    synLost (p ++ [.received x]) = synLost p := by
  have hinit : x.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hsyn]
  have hsa : x.seg.isSynAck = false := by simp [Segment.isSynAck, hsyn]
  unfold synLost
  rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, TcpLayerTopDataRfcRx.rxs_snoc_received,
    List.filter_append, List.filter_append]
  simp [hinit, hsa]

/-- The protocol log of the cookie connection's log after the <ACK> and an
optional urgent report: the rebuilt pair and the <ACK>. -/
theorem proj_open {tr : List (Entry Msg)} (clean : ∀ e ∈ tr, TcpLayerCookieTrace.ListenEntry e)
    (ym : RecvMore) (optUrg : Option Nat) :
    proj (tr ++ [.received r rm, .sent s sm] ++ Entry.received y ym ::
        optEntry optUrg (fun n => Entry.report y.t (.urgent n))) =
      [.received r, .sent s, .received y] := by
  rw [List.append_assoc, TcpLayerCookieTrace.proj_listen_append clean]
  cases optUrg <;> rfl

/-- **The first congestion record is valid** after the <ACK> and its urgent
report (RFC 5681 sections 2 and 3.1), for the record the go step logs on the
seated row: the processed row's congestion state. The rebuilt <SYN> and the
<ACK> carry no return route (`synRoute`, `ackRoute`). -/
theorem seated_record
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c'))
    (synRoute : r.arrival.returnRoute = none) (ackRoute : y.arrival.returnRoute = none)
    (rb : Usize) (ym : RecvMore) (optUrg : Option Nat) :
    CongestionRecordOk (tcpLocalConfigOf rb deviceMtu key) net a
      (entries inc.log ++ [.received r rm, .sent s sm] ++ Entry.received y ym ::
        optEntry optUrg (fun n => Entry.report y.t (.urgent n)))
      ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ := by
  obtain ⟨st0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept
      run.seatIss run.synAckEnd
  obtain ⟨wf, -⟩ := seated_slotWfWith run (matched := True) (fun _ => trivial)
  have recv := seated_receive run
  have f := run.seatedFacts
  obtain ⟨-, hverd, ⟨hrst, hsyn, hack⟩, -, -, -, -, -, c2, -, -, -, -, -, -, -, -, -, -, hgo, -⟩ :=
    TcpLayerCookieSeatedAck.seated_ack_go run.listening run.accept run.seatIss run.synAckEnd op.acked rfl wf
      bits op.ackSeg sack sackLen
  have nat := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_native st0 wf recv.hlo recv.hwnd
    recv.hruns recv.hroom recv.hnot op.ackSeg hrst (TcpLayerOldSyn.past_of_no_syn hsyn) hack hverd recv.hrfin recv.hnoKept hbytes
    hgo hrun (by rw [f.recovery]; intro h; cases h) f.prevLoss f.una (Nat.le_of_eq f.max)
  have sh := op.shape
  have clean : ∀ e ∈ entries inc.log, TcpLayerCookieTrace.ListenEntry e := fun e he =>
    TcpLayerCookieTrace.listenEntry_of_listenEntryOk (op.clean.2.2.1 e he)
  set T : List (Entry Msg) := entries inc.log ++ [.received r rm, .sent s sm] ++
    Entry.received y ym :: optEntry optUrg (fun n => Entry.report y.t (.urgent n)) with hT
  have hproj : proj T = [.received r, .sent s, .received y] := proj_open clean ym optUrg
  -- no congestion record before the record
  have hnone : congestionNow T = none := by
    refine TcpLayerCookieTrace.congestionNow_none T (fun t c he => ?_) (fun t c he => ?_)
    · rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact clean _ he
        · simp at he
      · rcases List.mem_cons.mp he with he | he
        · cases he
        · cases optUrg <;> simp [optEntry] at he
    · rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact clean _ he
        · simp at he
      · rcases List.mem_cons.mp he with he | he
        · cases he
        · cases optUrg <;> simp [optEntry] at he
  -- the window: IW of SMSS, the SYN and SYN,ACK each sent once
  have hmss : c'.congestion.mss.val = (TcpEffect.cookieSynAckSent seatedRow sent eff).congestion.mss.val :=
    congrArg UScalar.val nat.mss
  have hiw : c'.congestion.cwnd.val ≤ initialWindow c'.congestion.mss.val := by
    rw [hmss, ← f.cwnd]; exact nat.cwnd_le
  have hlost : synLost [Event.received r, .sent s, .received y] = false := by
    rw [show [Event.received r, .sent s, .received y] = [Event.received r, .sent s] ++ [.received y]
      from rfl, synLost_snoc_rx _ _ sh.y_syn]
    exact SeatedFacts.synLost_rs sh
  -- SMSS within the cap: SendMSS the cookie's MSS, the opening path limit, no options
  obtain ⟨start, -, -, heq⟩ := run.closed
  have acc := run.acceptedFacts
  have mssEq : (TcpEffect.cookieSynAckSent seatedRow sent eff).congestion.mss.val =
      accepted.agreed.send_mss.val := by
    rw [f.congMss, heq]; rfl
  have capNative := acc.sendMss
  rw [acc.stamps] at capNative
  have hc : c'.congestion.mss.val = accepted.agreed.send_mss.val := hmss.trans mssEq
  have hver : net.version = (match ends.network with | .V4 _ _ => IpVersion.v4 | .V6 _ _ => .v6) := by
    have hnet := op.network
    rw [← op.pair] at hnet
    unfold endsToPair at hnet
    cases hn : ends.network <;> simp only [hn, network, Option.some.injEq] at hnet <;>
      subst hnet <;> rfl
  have hroutes : returnRoutes T = [] := by
    unfold returnRoutes
    rw [List.filterMap_eq_nil_iff]
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · have hl := clean e he
        cases e with
        | received x' m' => exact hl.elim
        | _ => rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · simp [synRoute]
        · rfl
    · rcases List.mem_cons.mp he with rfl | he
      · simp [ackRoute]
      · cases optUrg <;> simp [optEntry] at he
        subst he; rfl
  have huser : userRoute T = none := by
    unfold userRoute lastCall
    rw [(List.filterMap_eq_nil_iff).mpr]
    · rfl
    intro e he
    rw [List.mem_reverse] at he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · have hl := clean e he
        cases e with
        | user t c => cases c <;> simp_all [TcpLayerCookieTrace.ListenEntry, UserCall.isSetting]
        | _ => rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rfl
    · rcases List.mem_cons.mp he with rfl | he
      · rfl
      · cases optUrg <;> simp [optEntry] at he
        subst he; rfl
  have hfloor : routeOptionFloor net T = 0 := by
    simp [routeOptionFloor, hroutes, huser]
  have hpath : pathLimit ((tcpLocalConfigOf rb deviceMtu key).pathVersion net.version)
      [Event.received r, .sent s, .received y] =
      pathLimit ((tcpLocalConfigOf rb deviceMtu key).pathVersion net.version) [] := by
    rw [← TcpLayerTopRowPath.pathLimit_append_quiet _ [] [Event.received r, .sent s, .received y]
      (fun e he t n => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> exact ⟨nofun, nofun⟩)]
    rfl
  have hnil := TcpLayerTopRowPath.cfgPath_nil (deviceMtu := deviceMtu) rb key net.version
  unfold TcpLayerTopRowPath.cfgPath at hnil
  have hsend : sendMssNow net.version a [Event.received r, .sent s, .received y] =
      flooredMss peerMss.val := by
    unfold sendMssNow
    rw [TcpLayerCookieTrace.peerSyn_rsy sh]
    simp [op.agreedMss]
  have hts : tsOkNow a [Event.received r, .sent s, .received y] = false := by
    simp [tsOkNow, op.agreedTs]
  refine ⟨?_, ?_, fun pc h => by rw [hnone] at h; cases h⟩
  · rw [hnone]
    show established a (proj T) = true ∧ _ ∧ (synLost (proj T) = true → _)
    rw [hproj, hlost]
    exact ⟨TcpLayerCookieTrace.established_rsy a sh op.ackTaken, hiw, fun h => by cases h⟩
  · show c'.congestion.mss.val ≤ smssCap (tcpLocalConfigOf rb deviceMtu key) net a T
    unfold smssCap effSndMss
    rw [hproj, hsend, hpath, hts, hfloor, hnil, hver, hc]
    unfold fixedHeaderLen flooredMss minSendMss
    have add := TcpLayerDeviceMms.deviceMss_add_twenty ends.network deviceMtu
    revert capNative add
    cases ends.network <;> simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerDeviceMms.nativeVersion] <;>
      intro h add <;> omega

#print axioms seated_no_sample
#print axioms seated_rtt_none
#print axioms seated_no_cut
#print axioms seated_urgent
#print axioms seated_record

end

end TcpLayerCookieFinal
