import TcpLayerTopHandshakeSynRecvUnsentClassify
import TcpLayerTopHandshakeSynRecvDispatchOutcome
import TcpLayerTopHandshakeSynRecvFrontNow
import TcpLayerTopHandshakeArriveDispatch
import TcpLayerTopCloseArriveCommon

/-! # The arms of a SYN-RECEIVED arrival before this end's SYN,ACK has gone (`TcpLayerTopHandshakeSynRecvUnsentArms`)

`unsent_of_outcome`: a transport segment to a SYN-RECEIVED row with no timer
due (`SynRecvFront`) whose SYN,ACK has not gone, taken by the row, whose run
the reading `TcpLayerTopHandshakeSynRecvUnsentClassify.classify_unsent` gives
as an `UnsentOutcome`, meets `ArriveObl`, each outcome by its arm. The
receiver's decision is the one on the row read with Timestamps off
(`offRow`), since Timestamps are not in force before the SYN,ACK:

* `nonProc`: `unsent_arm_nonProc`, the shared non-processing step
  `TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel`;
* `reset`: `unsent_arm_reset`, `TcpLayerTopDataArriveRst.arrive_reset_step_rel`;
* `toListenPassive`, `toListenRestore`: the SYN-RECEIVED arms
  `arm_toListen_passive` and `arm_toListen_restore`, which take any decision;
* `replyRst0`: `unsent_arm_replyRst0`, the reset `<SEQ=0><CTL=RST>` queued
  with `owe_with_ts` and the step `unsent_replyRst_step_rel`
  (`TcpLayerTopHandshakeConnRstStep.connRst_step_rel` with the row as it
  was), when the reset ring has room;
* `replyRst0` with the ring full: `unsent_arm_replyRst0_full`. The take's
  `row_would_owe_reset` lifts SEG.ACK = 0 near SND.UNA = ISS and, for an ISS
  seated by `prepare` (`seat_syn_iss`), may answer `false`; the row then takes
  the segment and `owe_with_ts` drops the reset. The row is as it was and
  nothing is queued, so the segment, a control-only `<ACK>` in SYN-RECEIVED,
  is offered back: `ArriveObl`'s second disjunct, as in `synRecv_arm_untaken`.

`tsSync_unsent`: after a received segment the timestamp state still matches
the row's timestamp fields (only its last-segment time moved,
`tsState_snoc_unsent`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify (NonProcRow owing)
open TcpLayerTopHandshakeSynRecvClassifyEnv (refusedRow)
open TcpLayerTopHandshakeSynRecvArmOtherRx
open TcpLayerTopHandshakeSynRecvArmRstItem
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx)
open TcpLayerTopDataKept TcpLayerTopDataRelOnTime
open TcpLayerTopHandshakeSynRecvUnsentRfc TcpLayerTopHandshakeSynRecvUnsentEnv
open TcpLayerTopHandshakeSynRecvUnsentClassify

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeSynRecvUnsentArms

open TcpLayerArrive (ok_inj)

/-! ## Shared facts -/

/-- After a received segment on a SYN-RECEIVED log with no SYN of ours, the
timestamp state matches the row's timestamp fields, for any clock at or past
the row's. -/
theorem tsSync_unsent {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hsr : row.state = .SynReceived)
    (hsyns : ourSyns inc.proto = []) (x : Rx) (n : Nat) (hn : row.now.val ≤ n)
    (hon : row.agreed.stamps = conn.Stamps.On) :
    ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
      tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
      tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
      tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
      (tc.st.tsRecentValid = false →
        TcpProtoSpec.tsIdleLimitMs < n - row.recv_cold.ts_recent_at.val) ∧
      row.last_ack_sent.val ≤ row.recv.next.val ∧
      row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824 := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hph : phase inc.agreed inc.proto = .synReceived := by
    rw [hm.phase_eq]; unfold rowPhase; rw [hsr]
  intro tc htc
  rw [tsState_snoc_unsent _ _ _ (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph) hsyns]
    at htc
  cases h0 : tsState inc.agreed inc.proto with
  | none => rw [h0] at htc; cases htc
  | some tc0 =>
    rw [h0] at htc
    obtain rfl := Option.some.inj htc
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := (hm.ts_sync hft hon).2.2.2.2.2.2 tc0 h0
    exact ⟨a1, a2, a3, fun hv => by have := a4 hv; omega, a5, a6⟩

/-- The withheld challenge flag of the decision read with Timestamps off is
justified by the native result on the row and the current challenge window. -/
theorem challengeArrivalOk_off {B E M : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (bytes : Bytes) (arrival : Arrival) (act : RxAction)
    (queued : List UInt32) (throttled : Bool)
    (localConfig : LocalConfig) (endpoint : EndpointConfig) (agreed : Agreed) (trace : List (Entry M))
    (limit : row.settings.challenge_limit.val = challengeLimitNow endpoint trace)
    (interval : row.settings.challenge_interval_ms.val = challengeIntervalNow endpoint trace)
    (count : row.incarnation.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince localConfig agreed trace row.incarnation.challenge.window_ms.val)
    (withheld : throttled = true → ∃ challenged,
      conn.Conn.owe_challenge_ack iR iM eR eM row = ok challenged ∧
      challenged.incarnation.ack_owed = false) :
    ChallengeArrivalOk localConfig endpoint agreed trace
      (openRxWithThrottle (offRow row) row.now.val bytes arrival act false queued none throttled) := by
  apply TcpLayerTopCloseArriveSyncSpec.native_challenge_arrival_ok (c := row) rfl limit interval count rfl
  intro suppressed
  obtain ⟨challenged, run, noAck⟩ := withheld suppressed
  obtain ⟨actual, read, sent, challenge, frame, _, _, _, available, _⟩ :=
    TcpLayerTopCloseArriveSyncSpec.owe_challenge_ack_window_spec iR iM eR eM row
  rw [run] at read
  obtain rfl := Result.ok_injective read
  rw [frame] at noAck
  have notSent : sent = false := by
    cases sent with
    | false => rfl
    | true => cases noAck
  exact available.symm.trans notSent

variable {M Bf Rn Rw Ow Ls : Type}

/-! ## A segment the unsent row drops -/

theorem unsent_arm_nonProc_taken {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow Ls} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow Ls),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    {c' : conn.Conn Bf Rn} {rs : ReceiveState}
    (uenv : UnsentEnv { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    (act : RxAction) (throttled : Bool)
    (hact : act = .dropSilent ∨ act = .replyAck)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log)
      (openRxWithThrottle (offRow { row with now := eff }) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRxWithThrottle (offRow { row with now := eff }) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled))
    (hrow : NonProcRow { row with now := eff } c')
    (hece : c'.ecn.ece_owed = (row.ecn.ece_owed || false))
    (hreply : act = .replyAck → c'.owes = true ∧ c'.ack_owed = true) :
    TcpLayerTopCloseArriveCommon.TimeWaitTaken mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
  have hle : row.now.val ≤ eff.val := by
    have := hRel.clock_inv.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
      c' = owing { row with now := eff } ak ow ch ece cm := ⟨_, _, _, _, _, hrow.eq⟩
  have htk := synRecv_take_none F hsr wr hrw hnot hopen (by
    show row.state ≠ .Listen; rw [hsr]; intro h0; cases h0)
  have harr := htake_arr _ _ htk
  obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
    synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows hft hm hloc_eq hret hbelow_eq
      hnet_pair act false rs.queued none
  have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel
    (x := openRxWithThrottle (offRow { row with now := eff }) eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled)
    (m := segIn.ip)
    (s' := { ({ s2 with rows := back2 (some (owing { row with now := eff } ak ow ch ece cm)) } :
      Tcp M Bf Rn Rw Ow Ls) with
        reports_owed := (owing { row with now := eff } ak ow ch ece cm).reports.pending || s2.reports_owed })
    hRel hR hRows hNB hDue hslot hft (by rw [hsr]; intro h0; cases h0)
    (by rw [uenv.phase]; intro h0; cases h0) hcs_nm hm (hact.symm)
    (crossingSynAck_unsent _ _ uenv.syns)
    (fun rs' hrs' => by rw [uenv.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
    hxt hb hfits hretR hdisp hchallenge
    (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
    (by show s2.clock.val = max now.val s.clock.val; rw [F.clock2]; exact F.eff_eq)
    F.owed F.owed_start F.owed_len F.key_eq F.turn
    (by
      show (row.reports.pending || s2.reports_owed) = s.reports_owed
      rw [F.reports_owed]
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false =>
          have := hRel.host_queue.reports_owed_sound hro at_ row hslot
          rw [hp] at this; cases this)
    F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl
    hrow.challenge_le
    (by show eff.val ≤ s2.clock.val; rw [F.clock2])
    hle hrow.deferred hrow.cold hrow.owes_mono hrow.ack_mono
    (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2)
    (fun hst => tsSync_unsent hm hsr uenv.syns _ eff.val hle hst) ?hece
  case hece =>
    show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
    rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
    simp only [openRxWithThrottle, openRx]
    have hece' : ece = (row.ecn.ece_owed || false) := hece
    have hbeq : (act == .process) = false := by simpa using hne
    simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
    rw [hece', Bool.or_false]
    exact (hm.ecn_sync hft).2.2.2.1
  obtain ⟨hR1, hAt, hOT⟩ := H
  exact ⟨_, _, harr, hR1, hAt, hOT⟩

/-- The taken step supplies the public arrival obligation. -/
theorem unsent_arm_nonProc {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow Ls} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow Ls),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    {c' : conn.Conn Bf Rn} {rs : ReceiveState}
    (uenv : UnsentEnv { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    (act : RxAction) (throttled : Bool)
    (hact : act = .dropSilent ∨ act = .replyAck)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log)
      (openRxWithThrottle (offRow { row with now := eff }) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRxWithThrottle (offRow { row with now := eff }) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival act false rs.queued none throttled))
    (hrow : NonProcRow { row with now := eff } c')
    (hece : c'.ecn.ece_owed = (row.ecn.ece_owed || false))
    (hreply : act = .replyAck → c'.owes = true ∧ c'.ack_owed = true) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) :=
    (@unsent_arm_nonProc_taken M Bf Rn Rw Ow Ls mem laws config key s l h now proto dg srcA dstA net bytes syns ce
    segIn decoded seg at_ row eff s0 s2 back2 sg ends cs init inc F hRel hR hRows hNB
    hDue hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot c'
    rs uenv hopen act throttled hact hchallenge hrecvN hrow hece hreply).toArriveObl


/-! ## A reset at RCV.NXT on an actively opened unsent row -/

theorem unsent_arm_reset_taken {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow Ls} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow Ls),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    {rs : ReceiveState} {m : U8} {rs' : conn.ReopenState}
    (uenv : UnsentEnv { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, refusedRow { row with now := eff } m rs'))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx (offRow { row with now := eff }) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival .reset false rs.queued none))
    (hcold : ColdMaskSound (refusedRow { row with now := eff } m rs'))
    (hm0 : (m.val &&& conn.COLD_DEFERRED.val) = 0) :
    TcpLayerTopCloseArriveCommon.TimeWaitTaken mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne_cl : row.state ≠ .Closed := by rw [hsr]; intro h0; cases h0
  have hlive : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
  have hwf := hRows.slot_wf at_ row hslot
  have htk := synRecv_take_none F hsr wr hrw hnot hopen (by
    show conn.State.Closed ≠ .Listen; intro h0; cases h0)
  have harr := htake_arr _ _ htk
  obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
    synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows hft hm hloc_eq hret hbelow_eq
      hnet_pair .reset false rs.queued none
  obtain ⟨hR1, hAt, hOT⟩ := TcpLayerTopDataArriveRst.arrive_reset_step_rel
    (x := openRx (offRow { row with now := eff }) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
      .reset false rs.queued none)
    (m := segIn.ip)
    (row' := refusedRow { row with now := eff } m rs')
    (s' := { ({ s2 with rows := back2 (some (refusedRow { row with now := eff } m rs')) } :
      Tcp M Bf Rn Rw Ow Ls) with
        reports_owed := (refusedRow { row with now := eff } m rs').reports.pending || s2.reports_owed })
    hRel hR hRows hNB hDue hslot hft (by rw [hsr]; intro h0; cases h0)
    (by rw [uenv.phase]; intro h0; cases h0) hcs_nm hm rfl
    hxt hb hfits hretR hdisp (by simp [ChallengeArrivalOk, openRx])
    (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
    (by show s2.clock.val = max now.val s.clock.val; rw [F.clock2]; exact F.eff_eq)
    F.owed F.owed_start F.owed_len F.key_eq F.turn rfl
    F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
    rfl rfl
    (by show (match row.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true) = false
        rw [hlive])
    rfl
    (fun h0 => hRel.host_queue.advice_owed_sound h0 at_ row hslot)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    uenv.challenge_le rfl (Or.inr ⟨rfl, rfl⟩)
    (by unfold resetReport; rw [uenv.phase]; rfl) rfl rfl rfl
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.recv_ring)
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.send_ring)
    rfl rfl rfl rfl rfl rfl hm0 hcold
    (by show eff.val ≤ s2.clock.val; rw [F.clock2])
  exact ⟨_, _, harr, hR1, hAt, hOT⟩

/-- The taken step supplies the public arrival obligation. -/
theorem unsent_arm_reset {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow Ls} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow Ls),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    {rs : ReceiveState} {m : U8} {rs' : conn.ReopenState}
    (uenv : UnsentEnv { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, refusedRow { row with now := eff } m rs'))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx (offRow { row with now := eff }) eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival .reset false rs.queued none))
    (hcold : ColdMaskSound (refusedRow { row with now := eff } m rs'))
    (hm0 : (m.val &&& conn.COLD_DEFERRED.val) = 0) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) :=
    (@unsent_arm_reset_taken M Bf Rn Rw Ow Ls mem laws config key s l h now proto dg srcA dstA net bytes syns ce
    segIn decoded seg at_ row eff s0 s2 back2 sg ends cs init inc F hRel hR hRows hNB
    hDue hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot rs m
    rs' uenv hopen hrecvN hcold hm0).toArriveObl


/-! ## SEG.ACK = 0 before the SYN,ACK: `<SEQ=0><CTL=RST>` -/

/-- `TcpLayerTopHandshakeConnRstStep.connRst_step_rel` for a SYN-RECEIVED row
that answers a reset and stays as it was. -/
theorem unsent_replyRst_step_rel
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {stamp : Option UInt32} {more : SendMore}
    {item : Owed} {tsval : UInt32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hnet : network inc.pair = some net)
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (htsval : stamp.isSome = true →
      tsval = (tcpLocalConfigOf config.receive_bytes key).tsValue net x.seg.header.dstPort
        x.seg.header.srcPort ((tcpHostForm config.receive_bytes key).clock l now) ∨
        (tsval = 0 ∧ tsOkNow inc.agreed inc.proto = false))
    (htsClock : stamp.isSome = true → tsval ≠ 0 →
      TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0 (bytesSent inc.proto) mslMs)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (hts_sync' : row.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row.last_ack_sent.val ∧
        tc.lastRecordMs = row.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < n'.val - row.recv_cold.ts_recent_at.val) ∧
        row.last_ack_sent.val ≤ row.recv.next.val ∧
        row.recv.edge.val - row.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true)
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) %
      ((owedLaw laws).view s.owed).length]? = some item)
    (hitem : OwedItemMatches item (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (replyRstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp
        (TcpLayerTopHandshakeSynRecvRstObs.rstHeld inc.agreed (inc.proto ++ [.received x]))
        (tsval := tsval)) more))
    (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row with now := n' })) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let tx := replyRstTx net x.seg t stamp
      (TcpLayerTopHandshakeSynRecvRstObs.rstHeld inc.agreed (inc.proto ++ [.received x]))
      (tsval := tsval)
    let ev : CallsEv Msg := .connRstOwe t (slotRecordId at_ row) inc.pair x m tx more
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t tx ev
  set hold := TcpLayerTopHandshakeSynRecvRstObs.rstHeld inc.agreed (inc.proto ++ [.received x])
    with hhold_def
  have hclk := hrel.clock_inv
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hph : phase inc.agreed inc.proto ≠ .start := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rw [hst]; simp
  have ht_val : t = max now.val s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val := hclk.clock_eq.symm
    change max now.val ((tcpHostForm config.receive_bytes key).latest l) = max now.val s.clock.val
    rw [hlat]
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hss := hmatch0.state_sync hft
  have hntw : timeWait inc.agreed inc.proto = false := by rw [hss.1, hst]
  have hnla : lastAck inc.agreed inc.proto = false := by rw [hss.2.2.1, hst]
  have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
  have hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 :=
    ⟨hwf0.iss_le_una, Nat.le_trans hwf0.una_le_next hwf0.next_le_max, (span_of_room hwf0.send_room)⟩
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro hiss_some
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hmatch0.unsent_syn_no_syns hft heq_im).1
      rw [hnone] at hiss_some; cases hiss_some
  have htime_L : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ t :=
    fun e he te hte => Nat.le_trans (hclk.host_time_le e he te hte) hnow_le_t
  have hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y := TcpLayerTopHandshakeSynRecvRstObs.rstHeld_ok _ _
  obtain ⟨-, -, hno', -⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx
    (stamp := stamp) (hold := hold) (more := more) (tsval := tsval)
    hR hmatch0.in_names hcs_nm hnet htime_L hxt hmatch0.not_ended hmatch0.not_awaiting_rst
    hmatch0.not_pending_abort hnla hntw hmatch0.no_abort_call hmatch0.no_pending_obl hph hflt
    hmatch0.path_room
    (by cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen]) rfl
    hchallenge hrecv hact (fun h0 => by rw [hack] at h0; cases h0) htsval htsClock hnc hfits
    hretRoute hdispatch hhold hmore_loc hipf
  rw [TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg t stamp hold hack tsval] at hno'
  have hrn : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.rcvNxt = rs.next := by
    intro rs hrs
    have hsy : synced inc.agreed inc.proto = true := by
      unfold synced; rw [hmatch0.phase_eq]; unfold rowPhase; rw [hst]
    have hro := (hrecv.2.2.2.2.2.2.2.2.2.2 hsy).2.1
    unfold RcvNxtOk at hro; rw [hrs] at hro; exact hro
  have hmatch' := TcpLayerTopHandshakeSynRecvRstMatch.rowMatchesInc_connRst_synRecv
    (bufLaw laws) (runsLaw laws) (row := { row with now := n' }) (net := net) (t := t) (stamp := stamp)
    (more := more)
    hst (TcpLayerTopTimersTickRfc.rmi_now_bump hmatch0 hn) hact hack hnc hq hrn hflt_row
    (TcpLayerTopHandshakeSynRecvRstMatch.rstHeld_covers _ _) hno' hts_sync' hece_sync'
  rw [← TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg
    ((tcpHostForm config.receive_bytes key).clock l now) stamp hold hack tsval] at hitem
  rw [← TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg t stamp hold hack tsval] at hmatch'
  have step := TcpLayerTopHandshakeConnRstStep.connRst_step_rel_rstTx (ow := row.owes)
    hrel hR hRows hNB hDue hslot (Or.inr hst) hcs_nm hmatch0 hph hnet hact
    (fun h0 => by rw [hack] at h0; cases h0) htsval htsClock hnc hxt hb hfits
    hretRoute hdispatch hchallenge hrecv hhold hmore_loc hipf hs'_clk hs'_start hs'_cap hs'_len hs'_lt
    hs'_old hs'_new hitem hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other n' hn hn' hs'_at
    id hmatch'
  simpa only [TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg (hack := hack) (tsval := tsval)]
    using step

theorem unsent_arm_replyRst0_taken {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow Ls} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {netR : Network} {rs : ReceiveState}
    (hrel : TcpTopRel mem laws config key s l h)
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hsr : row.state = .SynReceived)
    (hslot : SlotSome mem s at_ row)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsyns : syns_of dg = ok syns)
    (hce : ce_of net dg = ok ce)
    (hunicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hbelow : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hroute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (hseg_ack : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hnetR : network inc.pair = some netR)
    (uenv : UnsentEnv { row with now := eff } inc.agreed inc.proto rs)
    (hack0 : sg.ack = 0#u32)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.Reset 0#u32, { row with now := eff }))
    (hrecv : RecvOk netR (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx (offRow { row with now := eff }) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyRst false rs.queued none))
    (hack : seg.header.flags.ack = true) :
    TcpLayerTopCloseArriveCommon.TimeWaitTaken mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  rw [← hack0] at hopen
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hclk := hrel.clock_inv
  have heff_le : s.clock.val ≤ eff.val := by rw [F.eff_eq]; exact Nat.le_max_right _ _
  have hn : row.now.val ≤ eff.val := Nat.le_trans (hclk.row_now_le at_ row hslot) heff_le
  have hpair : (arrOf srcA dstA segIn seg).pair = inc.pair := F.pair_eq.trans (hm.pair_eq hft)
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  let c1' : conn.Conn Bf Rn := { row with now := eff }
  let s3 : Tcp M Bf Rn Rw Ow Ls := { s2 with rows := back2 (some c1') }
  let s3' : Tcp M Bf Rn Rw Ow Ls := { s3 with reports_owed := c1'.reports.pending || s3.reports_owed }
  have hcap_pos : 0 < ((owedLaw laws).view s3'.owed).length := by
    show 0 < ((owedLaw laws).view s2.owed).length
    rw [F.owed]; exact hclk.owed_cap_pos
  have hcap_ok : ((owedLaw laws).view s3'.owed).length ≤ Usize.max / 2 := by
    show ((owedLaw laws).view s2.owed).length ≤ Usize.max / 2
    rw [F.owed]; exact hclk.owed_cap_ok
  have hstart_lt : s3'.owed_start.val < ((owedLaw laws).view s3'.owed).length := by
    show s2.owed_start.val < ((owedLaw laws).view s2.owed).length
    rw [F.owed, F.owed_start]; exact hclk.owed_start_lt
  have hlen_lt : s3'.owed_len.val < ((owedLaw laws).view s3'.owed).length := by
    show s2.owed_len.val < ((owedLaw laws).view s2.owed).length
    rw [F.owed, F.owed_len]; exact hroom
  obtain ⟨s4, howe, rowsEq, keyEq, turnEq, _, _, reportsEq, adviceEq, maskEq, atEq, startEq,
    hcap4, _, hsome4⟩ :=
    TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws s3' hcap_pos hcap_ok hstart_lt hlen_lt ends
      (.Reset sg.ack) (row.tos &&& 252#u8) row.hop_limit present
      (TcpLayerTopCloseSpec.resetTimestampValue c1') ecr
  have hsome4' := hsome4 (fun h0 => by cases h0)
  dsimp only at hsome4'
  obtain ⟨hlen4, hold4, item, hnew4, hie, hit, hih, hip, hiv, hiec, hseqf⟩ := hsome4'
  obtain ⟨hiseq, hiack, hifl⟩ := hseqf
  have hnot_full : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ false = true) :=
    fun h0 => by cases h0.2
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false := by
    intro h0
    exfalso
    have h1 := congrArg UScalar.val h0
    rw [Slice.len_val, F.owed, F.owed_len] at h1
    omega
  have hmarksR : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1' (row.tos &&& 252#u8) row.hop_limit := by
    have hst1 : c1'.incarnation.state = .SynReceived := hsr
    refine ⟨fun h0 => ?_, fun _ => ⟨tx_tos_rst_spec _ _ _ _ c1', rfl⟩⟩
    rw [hst1] at h0
    rcases h0 with h0 | h0 <;> cases h0
  have hsettle : TcpLayerTopHandshakeSynRecvTake.SettleStep mem s3 at_ { row with now := eff } c1' s3 :=
    ⟨fun h0 => absurd h0.2 (by show row.state ≠ .Listen; rw [hsr]; intro h1; cases h1), fun _ => rfl⟩
  have htake := ((SynRecvFront.take_spec F hsr false present ecr hmarks hrw).2 hnot_full
    (.Reset sg.ack) c1' (row.tos &&& 252#u8) row.hop_limit s3 hopen hmarksR hsettle).2 s4
    (fun h0 => by cases h0) howe
  have harr : (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s4) :=
    TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce mem s s4 now proto dg haddr hnet_of
      hbytes hsyns hce (by rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact htake)
      hunicast
  have h4clk : s4.clock = eff := (owe_with_ts_clock howe).trans F.clock2
  have h4rows : s4.rows = back2 (some c1') := rowsEq
  have h4start : s4.owed_start = s.owed_start := startEq.trans F.owed_start
  have h4key : s4.key = s.key := keyEq.trans F.key_eq
  have h4turn : s4.turn = s.turn := turnEq.trans F.turn
  have h4adv : s4.advice_owed = s.advice_owed := adviceEq.trans F.advice_owed
  have h4dm : s4.deferred_mask = s.deferred_mask := maskEq.trans F.deferred_mask
  have h4da : s4.deferred_at = s.deferred_at := atEq.trans F.deferred_at
  have h4rep : s4.reports_owed = s.reports_owed := by
    rw [reportsEq]
    show (row.reports.pending || s2.reports_owed) = s.reports_owed
    rw [F.reports_owed]
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s.reports_owed with
      | true => rfl
      | false =>
        have := hrel.host_queue.reports_owed_sound hro at_ row hslot
        rw [hp] at this; cases this
  have hview : (owedLaw laws).view s3'.owed = (owedLaw laws).view s.owed := by
    show (owedLaw laws).view s2.owed = (owedLaw laws).view s.owed
    rw [F.owed]
  have hstart3 : s3'.owed_start = s.owed_start := F.owed_start
  have hlen3 : s3'.owed_len = s.owed_len := F.owed_len
  rw [hview, hstart3, hlen3] at hold4 hnew4
  rw [hview] at hcap4
  rw [hlen3] at hlen4
  let x : Rx := openRx (offRow { row with now := eff }) eff.val segIn.bytes
    (arrOf srcA dstA segIn seg).arrival .replyRst false rs.queued none
  have hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now := F.clock_eq.symm
  have hb : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input segIn.ip)) := by
    rw [hbelow, ← hpair, show x.input segIn.ip = segIn from
      TcpLayerTopHandshakeSynRecvArmOtherRx.input_arrOf _ _ _ _ _ _ _ _ _ _ F.source_eq]; rfl
  have hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      segIn.ip.localAddress = inc.pair.localSocket.address := by
    rw [← hpair]; exact ⟨rfl, rfl, hloc_eq⟩
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair) := by
    have hd := (F.dispatch cs hR hRows).1
    rw [hpair] at hd
    exact hd
  have hq : ∀ rs', receiveState inc.agreed inc.proto = some rs' → x.d.queued = rs'.queued := by
    intro rs' h0
    rw [uenv.rcv] at h0
    obtain rfl := Option.some.inj h0
    rfl
  have hece : eceOn (inc.proto ++ [.received x]) = true ↔ row.ecn.ece_owed = true := by
    have h0 : eceOn (inc.proto ++ [.received x]) = eceOn inc.proto := by
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      have hce0 : x.d.ceHonored = false := rfl
      have hpr : (x.d.action == RxAction.process) = false := rfl
      simp only [hce0, hpr, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [h0]
    exact (hm.ecn_sync hft).2.2.2.1
  have htsv := TcpLayerTopHandshakeSynRecvArmRstItem.resetTsval_ok (c := c1')
    (t := (tcpHostForm config.receive_bytes key).clock l now)
    hRows hslot hm hft (by rw [hsr]; intro h0; cases h0) hnetR hfits.1 hfits.2.1 rfl rfl rfl
    F.clock_eq.symm
  have hitem := TcpLayerTopHandshakeSynRecvArmRstItem.owedItem_replyRst_ts item x segIn.ip
    ((tcpHostForm config.receive_bytes key).clock l now)
    present ecr (TcpLayerTopHandshakeSynRecvRstObs.rstHeld inc.agreed (inc.proto ++ [.received x]))
    hm hft hnetR (by rw [hie]; exact F.row_ends.symm) hit hih hip hiv hiec
    (by
      show seg.header.ack = UInt32.ofNat item.seq.val
      rw [hseg_ack, hiseq, F.sg_fields.2.1])
    hiack hifl hfits.1 hfits.2.1
  have hipf := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
    inc.pair.localSocket.address (entries inc.log ++ [.received x segIn.ip])
  have hstep := unsent_replyRst_step_rel
    (s' := s4) (x := x) (m := segIn.ip) (stamp := rstStamp present ecr)
    (more := rstMore inc x segIn.ip) (item := item) (b := .Upward (.Transport proto dg))
    (tsval := UInt32.ofNat (TcpLayerTopCloseSpec.resetTimestampValue c1').val)
    hrel hR hRows hNB hDue hslot hsr hcs_nm hm hnetR rfl hack (fun _ => htsv.1.imp id fun h0 => ⟨h0.1, h0.2 _⟩) (fun _ => htsv.2)
    (crossingSynAck_unsent _ _ uenv.syns) hq
    hxt hb hfits hroute hdispatch (by simp [x, ChallengeArrivalOk, openRx]) hrecv eff hn
    (Nat.le_of_eq (by rw [h4clk])) (fun hst => tsSync_unsent hm hsr uenv.syns x eff.val hn hst) hece rfl
    hipf
    (by rw [h4clk]; exact F.eff_eq) h4start hcap4 hlen4 hroom hold4 hnew4 hitem
    h4key h4turn h4rep h4adv h4dm h4da
    (by rw [h4rows]; exact F.back_count c1') (fun j hj => by rw [h4rows]; exact F.back_other c1' j hj)
    (by rw [h4rows]; exact F.back_at c1')
  obtain ⟨hrel4, hat4, hon4⟩ := hstep
  exact ⟨s4, _, harr, hrel4, hat4, hon4⟩

/-- The taken step supplies the public arrival obligation. -/
theorem unsent_arm_replyRst0 {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow Ls} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {netR : Network} {rs : ReceiveState}
    (hrel : TcpTopRel mem laws config key s l h)
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hsr : row.state = .SynReceived)
    (hslot : SlotSome mem s at_ row)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hnet_of : network_of srcA dstA = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsyns : syns_of dg = ok syns)
    (hce : ce_of net dg = ok ce)
    (hunicast : (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hbelow : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hroute : segIn.facts.returnRoute.isSome → segIn.ip.ipOptions.any ipOptionUnderstood)
    (hseg_ack : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val)
    (hroom : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hnetR : network inc.pair = some netR)
    (uenv : UnsentEnv { row with now := eff } inc.agreed inc.proto rs)
    (hack0 : sg.ack = 0#u32)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.Reset 0#u32, { row with now := eff }))
    (hrecv : RecvOk netR (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx (offRow { row with now := eff }) eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyRst false rs.queued none))
    (hack : seg.header.flags.ack = true) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) :=
    (@unsent_arm_replyRst0_taken M Bf Rn Rw Ow Ls mem laws config key s l h now proto dg srcA dstA net bytes syns ce
    segIn decoded seg at_ row eff s0 s2 back2 sg ends cs init inc netR rs hrel F hsr
    hslot haddr hnet_of hbytes hsyns hce hunicast hbelow hloc_eq hroute hseg_ack hroom
    hR hRows hNB hDue hcs_nm hm hnetR uenv hack0 hopen hrecv hack).toArriveObl


/-- `owe_with_ts` on a full reset ring writes back the ring as it was. -/
theorem owe_with_ts_full {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow Ls)
    (hfull : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (ends : conn.Ends) (reply : arrive.Reply) (tos : U8) (hop : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32) :
    ∃ o, Tcp.owe_with_ts mem s ends reply tos hop ts_present ts_val ts_ecr = ok { s with owed := o } ∧
      (owedLaw laws).view o = (owedLaw laws).view s.owed := by
  unfold Tcp.owe_with_ts
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  have hge : s.owed_len >= Slice.len ((owedLaw laws).view s.owed) := by
    rw [hfull]
  simp only [hmut, bind_ok, uncurry_apply_pair, hge, ↓reduceIte]
  exact ⟨_, rfl, hback _ rfl⟩

/-- SEG.ACK = 0 before the SYN,ACK with the reset ring full and the take's
check answering `false`: the row takes the segment, answers
`<SEQ=0><CTL=RST>` and stays as it was, and the full ring drops the reset.
The segment is offered back. -/
theorem unsent_arm_replyRst0_full {mem : memory.Memory M Bf Rn Rw Ow Ls}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow Ls} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (hfull : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed))
    (hwr : Tcp.row_would_owe_reset mem s2 at_ sg = ok false)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hflags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow Ls),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hrstF : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hackF : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.Reset 0#u32, { row with now := eff })) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hclk := hRel.clock_inv
  have hle : row.now.val ≤ eff.val := by
    have := hclk.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  let c1' : conn.Conn Bf Rn := { row with now := eff }
  let s3 : Tcp M Bf Rn Rw Ow Ls := { s2 with rows := back2 (some c1') }
  let s3' : Tcp M Bf Rn Rw Ow Ls := { s3 with reports_owed := c1'.reports.pending || s3.reports_owed }
  -- The take: the row's step, then the full ring drops the reset.
  have hnot_full : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ false = true) :=
    fun h0 => by cases h0.2
  have hmarksR : TcpLayerTopHandshakeSynRecvTake.ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1' (row.tos &&& 252#u8) row.hop_limit := by
    have hst1 : c1'.incarnation.state = .SynReceived := hsr
    refine ⟨fun h0 => ?_, fun _ => ⟨tx_tos_rst_spec _ _ _ _ c1', rfl⟩⟩
    rw [hst1] at h0
    rcases h0 with h0 | h0 <;> cases h0
  have hsettle : TcpLayerTopHandshakeSynRecvTake.SettleStep mem s3 at_ { row with now := eff } c1' s3 :=
    ⟨fun h0 => absurd h0.2 (by show row.state ≠ .Listen; rw [hsr]; intro h1; cases h1), fun _ => rfl⟩
  have hfull3 : s3'.owed_len = Slice.len ((owedLaw laws).view s3'.owed) := hfull
  obtain ⟨o, howe, hview⟩ := owe_with_ts_full laws s3' hfull3 ends (.Reset 0#u32) (row.tos &&& 252#u8)
    row.hop_limit present (TcpLayerTopCloseSpec.resetTimestampValue c1') ecr
  have htake := ((SynRecvFront.take_spec F hsr false present ecr hmarks (fun _ => hwr)).2 hnot_full
    (.Reset 0#u32) c1' (row.tos &&& 252#u8) row.hop_limit s3 hopen hmarksR hsettle).2
    { s3' with owed := o } (fun h0 => by cases h0) howe
  have harr := htake_arr _ _ htake
  -- The host owes resets.
  have hlen_eq : s.owed_len.val = ((owedLaw laws).view s.owed).length := by
    have hv := congrArg UScalar.val hfull
    rw [Slice.len_val, F.owed_len, F.owed] at hv
    exact hv
  have howes_prep : OwesPrepare (tcpTakes mem) s now :=
    hprep (by rw [hlen_eq]; exact hclk.owed_cap_pos)
  -- Only the control path reads the segment: an <ACK> with no RST in SYN-RECEIVED.
  have hctrl : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
    rw [hbelow_eq]
    obtain ⟨cs, reads, rows, _, _⟩ := hRel.witness
    obtain ⟨inc, last, rowMatches, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows hslot hft
    have current := TcpLayerTopHandshakeArriveDispatch.current_of_active_row reads last rowMatches
    have pair : (arrOf srcA dstA segIn seg).pair = inc.pair :=
      F.pair_eq.trans (rowMatches.pair_eq hft)
    have parsed : parseHeader segIn.bytes = seg.header := by
      rw [hbytes_eq]
      exact hrec_raw.2.2.2.2.2.1.symm
    have decodeFlags : seg.header.flags = Flags.ofNat sg.flags.val := hflags
    have localAddr : inc.pair.localSocket.address = tcpToAddr dstA := by rw [← pair]; rfl
    have remoteAddr : inc.pair.remoteSocket.address = tcpToAddr srcA := by rw [← pair]; rfl
    have localPort : inc.pair.localSocket.port = (parseHeader segIn.bytes).dstPort := by
      rw [← pair, parsed]; rfl
    have remotePort : inc.pair.remoteSocket.port = (parseHeader segIn.bytes).srcPort := by
      rw [← pair, parsed]; rfl
    have phaseEq : phase inc.agreed inc.proto = .synReceived := by
      rw [rowMatches.phase_eq, rowPhase, hsr]
    exact ⟨cs, reads, Or.inr (Or.inr
      ⟨by rw [parsed, decodeFlags]; exact hrstF, _, rowMatches.in_names, inc, inc.log, current,
        rowMatches.not_ended, localAddr, remoteAddr, localPort, remotePort,
        Or.inl ⟨Or.inr (Or.inl phaseEq), by rw [parsed, decodeFlags]; exact hackF⟩⟩)⟩
  -- The log gains a clock tick; the host is `s` at clock `eff` with the row's clock moved.
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let ev : CallsEv Msg := .clockTick t
  have heff : eff.val = max s.clock.val now.val := by rw [F.eff_eq, Nat.max_comm]
  obtain ⟨hRel1, hAt, hOT⟩ := TcpLayerTopHandshakeSpecs.step_noop_event
    (xs := [.offered (.Upward (.Transport proto dg))]) now eff ev hRel heff
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ hc => by simp [ev] at hc)
    (unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]))
    (by simp [ev, CallsEv.below, tookBelow])
    (by simp [ev, CallsEv.above, tookAbove])
    (by simp [ev, CallsEv.up, ups])
    (by simp [ev, CallsEv.down, downs])
  have hrep : s3'.reports_owed = s.reports_owed := by
    show (row.reports.pending || s2.reports_owed) = s.reports_owed
    rw [F.reports_owed]
    cases hp : row.reports.pending with
    | false => rfl
    | true =>
      cases hro : s.reports_owed with
      | true => rfl
      | false =>
        have := hRel.host_queue.reports_owed_sound hro at_ row hslot
        rw [hp] at this; cases this
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem { s with clock := eff } s3' at_ c1' :=
    { clock := F.clock2, owed := F.owed, owed_start := F.owed_start, owed_len := F.owed_len,
      key_eq := F.key_eq, turn := F.turn, deferred_mask := F.deferred_mask,
      deferred_at := F.deferred_at, count := F.back_count c1', other := F.back_other c1',
      at_row := F.back_at c1' }
  have hRel3 := TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump hRel1 hslot hup
    hrep F.advice_owed hle (Nat.le_refl _)
  have hRel4 := TcpLayerTopHandshakeArriveDispatch.tcpTopRel_of_owed_view_eq
    (s0 := { s3' with owed := o }) (s := s3') hview rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun _ => rfl) hRel3
  exact ⟨.Done, _, harr, trivial, Or.inr ⟨rfl, howes_prep, hctrl, [ev], hRel4, hAt, hOT⟩⟩

#print axioms tsSync_unsent
#print axioms challengeArrivalOk_off
#print axioms unsent_arm_nonProc
#print axioms unsent_arm_reset
#print axioms unsent_replyRst_step_rel
#print axioms unsent_arm_replyRst0
#print axioms unsent_arm_replyRst0_full

end TcpLayerTopHandshakeSynRecvUnsentArms
