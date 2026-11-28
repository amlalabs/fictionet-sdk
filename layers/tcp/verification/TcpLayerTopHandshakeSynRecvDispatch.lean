import TcpLayerTopHandshakeSynRecvDispatchOutcome
import TcpLayerTopCloseArriveCommon
import TcpLayerTopHandshakeSynRecvFrontStep
import TcpLayerTopHandshakeSynRecvArmOtherUntaken
import TcpLayerTopHandshakeSynRecvOpen
import TcpLayerTopHandshakeArriveBase
import TcpLayerCalls
import TcpLayerTopHandshakeSynRecvEnv
import TcpLayerTopHandshakeSynRecvTotal
import TcpLayerTopHandshakeSynRecvAwaitedAgree
import TcpLayerTopRowReads

/-! # The SYN-RECEIVED arrival with no timer due (`arrive_handshake_synReceived`, WIP)

`synRecv_dispatch_crossing`: a decoded transport segment that `find_for` sends to a
SYN-RECEIVED row whose timers are not due at the stepped clock meets
`ArriveObl`:

* `synRecv_front` steps the clock, finds the row, moves its clock to `eff`
  and reads the arrival (`SynRecvFront`);
* `take_spec`: when the reset ring is full and the row would owe a reset, the
  segment is not taken (`synRecv_arm_untaken`);
* otherwise the row runs `arrive_open_with`, which on a row not awaiting a
  crossing SYN,ACK is `arrive_open_general_with`
  (`arrive_open_with_synReceived_spec`), the classifier reads the run
  (`classify_synReceived`) and `synRecv_of_outcome` takes the outcome. A
  crossing mark needs an awaited crossing, so it does not happen there.
* on a row awaiting the crossing SYN,ACK (a simultaneous open, RFC 9293
  section 3.10.7.4, RFC 7323 sections 2.2 and 3.2) `arrive_open_with` is
  `arrive_open_general_with` followed by `crossing_syn_ack`
  (`arrive_open_with_awaited_run`). An outcome that did not mark the row
  leaves it unmarked (`outcome_unmarked`), so `crossing_syn_ack` gives it back
  and `synRecv_of_outcome` takes the outcome; a marked run
  (`CrossingTimestampOutcome`) goes to `SynRecvCrossingArm`.

Premises past `synRecv_front`'s and the arrival's own reading (`haddr`,
`hbytes`, `hce`, `hce_eq`, `hbelow_eq`, `hloc_eq`, `hret`, `hprep`, as
the LISTEN and untaken dispatches take them) that are not yet proved
and stand here as named premises until they land: the classifier's row facts
the invariant does not carry (`hsent`, `hco`), `hnc` (an actively opened row
not awaiting a crossing SYN,ACK has taken the peer's SYN,ACK: its log's
`peerSyns` holds one) and `hproc` for the process arm. On an awaited row:
`hagree` (the log's first processed initial SYN of the peer carries the row's
IRS and our first initial SYN its ISS, so a crossing SYN,ACK of the log meets
the native marking tests, `native_tests_of_crossingSynAck`), `hreopened` (a row reopened from
TIME-WAIT awaits no crossing SYN,ACK), `hkeeps` (`GeneralKeepsAwaited`) and
`hcrossing` (the marked arm). The selected row and decoder give the native receive
result. The saved incarnation supplies the path MTU bounds for TIME-WAIT
restoration.

`synRecv_dispatch` retains the inactive-crossing interface for ordinary arrivals.

The segment the host form reads is the one `decode_received_rfc_with_options`
names for the octets (`takeSeg`): it is accepted, its header is the decoded
fields, and the row's `seg_of` reads it (`SegRel`, `segRel_of_take`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvDispatch

open TcpLayerArrive (ok_inj)

/-- The marked arm: on a row awaiting the crossing SYN,ACK, a run of
`arrive_open_general_with` that marked it (`CrossingTimestampOutcome`), then
`crossing_syn_ack` taking its options, meets `ArriveObl`. -/
def SynRecvCrossingArmWith
    (result : ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow), TcpStorageLaws mem →
      memory.Config → Std.Array U8 32#usize → Tcp M Bf Rn Rw Ow →
      List (CallsEv Msg) → List LayerEv → U64 → Bl → Prop) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c1 c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool},
    SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends →
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l →
    NotBeforeInv mem laws s cs l →
    DueInv mem laws s cs l →
    SlotSome mem s at_ row →
    row.state = .SynReceived →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    TcpLayerTopRowReads.RowReads row inc →
    fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA) →
    network_of srcA dstA = ok (some net) →
    fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
    syns_of dg = ok syns →
    ce_of net dg = ok ce →
    segIn.facts.ce = ce →
    (dg.directed_broadcast || (match dg.link with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false →
    seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val →
    segIn.ip.localAddress = tcpToAddr dstA →
    segIn.facts.returnRoute = none →
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) →
    (∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net))) →
    (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
    ∀ wr : Bool,
    (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) →
    ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs →
    SegRel sg seg →
    TcpSegmentRfc.Rep decoded.options seg.options →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (reply, c') →
    (ce' = true → ce = true) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c1) →
    CrossingTimestampOutcome { row with now := eff } c1 sg (arrOf srcA dstA segIn seg).arrival reply →
    arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg decoded.options.window_scale = ok c' →
    (row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val) →
    result mem laws config key s l h now (.Upward (.Transport proto dg))

abbrev SynRecvCrossingArm : Prop := SynRecvCrossingArmWith (@ArriveObl)

abbrev SynRecvCrossingTaken : Prop :=
  SynRecvCrossingArmWith (@TcpLayerTopCloseArriveCommon.TimeWaitTaken)

theorem synRecv_dispatch_crossing {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (cs : Nat → List (Inc Msg))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    -- `synRecv_front`'s premises.
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hwake : ¬ (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hsource_eq : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    -- The datagram and the layer's reading of it.
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hce : ce_of net dg = ok ce)
    (hce_eq : segIn.facts.ce = ce)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    -- Not yet proved (see the module comment).
    -- The classifier's row facts (`synRecvEnv_of_slot`) past the invariant: the <SYN,ACK>
    -- was sent, and `CrossingOffers` holds after a simultaneous open.
    (hsent : row.send.iss.val < row.send.max.val)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hco : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    -- An actively opened row not awaiting a crossing SYN,ACK has taken the peer's SYN,ACK.
    (hnc : row.incarnation.send_cold.crossing ≠ .Awaited → ∀ inc : Inc Msg,
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      passiveOpen inc.proto = false → (peerSyns inc.proto).any (·.isSynAck) = true)
    (hproc : SynRecvProcArm)
    -- A row awaiting the crossing SYN,ACK (see the module comment).
    (hagree : row.incarnation.send_cold.crossing = .Awaited → ∀ inc : Inc Msg,
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      passiveOpen inc.proto = false →
      TcpLayerTopHandshakeSynRecvAwaitedAgree.PeerSynIrs row inc.proto ∧
      TcpLayerTopHandshakeSynRecvAwaitedAgree.OurSynIss row inc.proto)
    (hreopened : row.reopen.from_tw = true → row.incarnation.send_cold.crossing ≠ .Awaited)
    (hkeeps : row.incarnation.send_cold.crossing = .Awaited →
      TcpLayerTopHandshakeSynRecvAwaited.GeneralKeepsAwaited)
    (hcrossing : row.incarnation.send_cold.crossing = .Awaited → SynRecvCrossingArm)
    -- The row reads of a row awaiting the crossing SYN,ACK against its last log.
    (hreads : row.incarnation.send_cold.crossing = .Awaited → ∀ inc : Inc Msg,
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (hchallenge : ∀ inc : Inc Msg,
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log) row.incarnation.challenge.window_ms.val) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  set seg := TcpLayerTopDataGeneralGoHost.takeSeg hdec with hseg_def
  have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
  have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg) := by
    have h1 := hspec.1
    revert h1
    cases net <;> exact id
  have hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val } := hspec.2.1
  obtain ⟨eff, s0, s2, back2, sg, ends, F⟩ := TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front now dg
    srcA dstA net bytes syns ce segIn decoded seg at_ row hRel hnet_of hdec hsyns hign hfind hslot hsr
    hwake hrec_raw hseg_hdr hbytes_eq hsource_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  -- The host answers `Done` with the take's state.
  have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
    intro r s' ht
    refine TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce (r := r) mem s s' now proto dg haddr
      hnet_of hbytes hsyns hce ?_ (hbcast_eq.symm.trans hnot_broadcast)
    rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht
  -- The record's last log.
  obtain ⟨inc, hgl, hm, -⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hgl
  -- The row's reset check, read when the ring is full.
  have hwf := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have huna : row.send.una.val < 2 ^ 62 := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
    have hmax_lt := hwf.2.2.2.2.1
    have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf.2.2.1 hwf.2.2.2.1
    omega
  obtain ⟨wr, hwr_ok⟩ : ∃ wr, Tcp.row_would_owe_reset mem s2 at_ sg = ok wr := by
    obtain ⟨b, hb, _⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_row_would_owe_reset_spec
        mem s2 at_ { row with now := eff } sg F.at2 hsr huna
    exact ⟨b, hb⟩
  have hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr := fun _ => hwr_ok
  by_cases hU : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true
  · obtain ⟨hfull, rfl⟩ := hU
    exact TcpLayerTopHandshakeSynRecvArmOtherUntaken.synRecv_arm_untaken F hRel hslot hsr hprep hfull
      hwr_ok hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr
  · -- The row takes the segment: its run, read by the classifier.
    have heff := F.eff_eq
    have hn : row.now.val ≤ eff.val := by
      rw [heff]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
    obtain ⟨rs, env⟩ := TcpLayerTopHandshakeSynRecvEnv.synRecvEnv_of_slot hRows hR hslot hsr hgl hm
      hsent (hco cs inc hR hRows hgl hm) eff hn
    have hsr1 : ({ row with now := eff } : conn.Conn Bf Rn).state = .SynReceived := hsr
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
    obtain ⟨reply, c', hopen⟩ :=
      TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
        { row with now := eff } decoded sg bytes ends ce eff hsr1 timedSlot F.text_fit F.text_limit
    obtain ⟨hseq, hack, hflags, hwin, _, _, htext, hstamp⟩ := F.sg_fields
    have hrep := (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
    have hseg := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg bytes seg
      (netOf net) hrec_raw hseg_hdr hrep
      hseq hack hflags hwin htext hstamp F.text_limit
    have hrecvR : Received (netSwap (netOf net)) segIn.bytes
        (.accept (arrOf srcA dstA segIn seg).arrival.segment) := by
      rw [hbytes_eq]; exact received_swap _ _ _ hrec_raw
    have hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false := by
      rw [F.disc, Bool.false_or]
      have localUnicast := (Bool.or_eq_false_iff.mp (hbcast_eq.symm.trans hnot_broadcast)).2
      rw [localUnicast, Bool.and_false]
    have hack_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val := by
      rw [hseg_hdr]
    by_cases pending : row.incarnation.send_cold.crossing = .Awaited
    · -- Awaiting the crossing SYN,ACK: `arrive_open_general_with`, then `crossing_syn_ack`.
      obtain ⟨sack, sackLen, ce', hrun, hce'⟩ :=
        TcpLayerTopHandshakeSynRecvAwaited.arrive_open_with_awaited_run
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst) (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
          (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst) (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
          { row with now := eff } decoded sg bytes ends ce eff hsr1 pending
      have hsplit := hopen
      rw [hrun] at hsplit
      obtain ⟨c1, hgen, hfin⟩ := TcpLayerTopHandshakeSynRecvAwaited.awaited_split hsplit
      -- A crossing SYN,ACK of the log meets the native marking tests.
      have hncA : ∀ x : Rx, x.arrival = (arrOf srcA dstA segIn seg).arrival →
          x.d.verdict = rxVerd { row with now := eff } (arrOf srcA dstA segIn seg).arrival.segment →
          x.d.action = .replyAck → c1.ack_owed = true → crossingSynAck inc.proto x = true →
          ({ row with now := eff } : conn.Conn Bf Rn).send_cold.crossing = .Awaited ∧
          seq.wire ({ row with now := eff } : conn.Conn Bf Rn).recv.irs = ok sg.seq ∧
          (∃ ack, seq.lift_seq ({ row with now := eff } : conn.Conn Bf Rn).send.iss sg.ack = ok ack ∧
            ({ row with now := eff } : conn.Conn Bf Rn).send.iss < ack ∧
            ack ≤ ({ row with now := eff } : conn.Conn Bf Rn).send.max) := by
        intro x hx _ _ _ hcs
        cases passive : passiveOpen inc.proto with
        | true =>
          rw [TcpLayerTopHandshakeSynRecvEndNextArrive.crossingSynAck_false_of_passiveOpen _ _ passive] at hcs
          cases hcs
        | false =>
          have hsx : SegRel sg x.seg := by
            show SegRel sg x.arrival.segment
            rw [hx]; exact hseg
          obtain ⟨peerIrs, ourIss⟩ := hagree pending inc hgl hm passive
          have hun := congrArg UScalar.val env.una_iss
          have hiu := env.send_iss_una
          have hun' := env.send_una_nxt
          have hnm := env.send_nxt_max
          have hsp := env.send_span
          obtain ⟨peer, cover⟩ :=
            TcpLayerTopHandshakeSynRecvAwaitedAgree.native_tests_of_crossingSynAck
              { row with now := eff } inc.proto sg x hsx hcs (by omega) env.send_max_lim (by omega)
              peerIrs ourIss
          exact ⟨pending, peer, cover⟩
      rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
        (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival hseg rfl hrecvR hdisc hsent hncA hgen with
        ⟨classified, -⟩ | crossing
      · -- Not marked: `crossing_syn_ack` gives the row back.
        have unmarked := TcpLayerTopHandshakeSynRecvAwaited.outcome_unmarked
          (arv := (arrOf srcA dstA segIn seg).arrival) hseg hsr1 pending
          hreopened (hkeeps pending) hgen classified
        have final := TcpLayerTopHandshakeSynRecvAwaited.unmarked_final hfin unmarked
        rw [final] at hopen
        exact TcpLayerTopHandshakeSynRecvDispatchOutcome.synRecv_of_outcome F hRel hR hRows hNB hDue hslot
          hsr sendMax hcs_nm hm haddr hnet_of hbytes hsyns hce hce_eq (hbcast_eq.symm.trans hnot_broadcast) hack_hdr
          hloc_eq hret hbelow_eq hnet_pair htake_arr
          wr hrw hU env hseg hopen hce' hgen classified hproc (hchallenge inc hgl hm)
      · -- Marked: `crossing_syn_ack` takes the SYN,ACK's options.
        exact hcrossing pending F hRel hR hRows hNB hDue hslot hsr hcs_nm hm (hreads pending inc hgl hm)
          haddr hnet_of hbytes hsyns hce hce_eq
          (hbcast_eq.symm.trans hnot_broadcast) hack_hdr hloc_eq hret hbelow_eq hnet_pair htake_arr
          wr hrw hU env hseg hrep hopen hce' hgen crossing hfin (hchallenge inc hgl hm)
    · obtain ⟨sack, sackLen, ce', hgen_eq, hce'⟩ :=
        TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { row with now := eff } decoded sg bytes ends ce eff hsr1 pending
      have hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sackLen ce' =
            ok (reply, c') := by rw [← hgen_eq]; exact hopen
      have ordinary : ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival →
          crossingSynAck inc.proto y = false := by
        intro y _
        cases passive : passiveOpen inc.proto with
        | true => exact TcpLayerTopHandshakeSynRecvEndNextArrive.crossingSynAck_false_of_passiveOpen _ _ passive
        | false =>
          rw [TcpProtoSpec.Progress.crossingSynAck_eq_peerSyns, hnc pending inc hgl hm passive]
          simp
      rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
        (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env eff.val segIn.bytes
        (arrOf srcA dstA segIn seg).arrival hseg rfl hrecvR hdisc hsent
        (fun y hy _ _ _ hcs => absurd hcs (by rw [ordinary y hy]; decide)) hgen with
        ⟨classified, -⟩ | crossing
      · exact TcpLayerTopHandshakeSynRecvDispatchOutcome.synRecv_of_outcome F hRel hR hRows hNB hDue hslot
          hsr sendMax hcs_nm hm haddr hnet_of hbytes hsyns hce hce_eq (hbcast_eq.symm.trans hnot_broadcast) hack_hdr
          hloc_eq hret hbelow_eq hnet_pair htake_arr
          wr hrw hU env hseg hopen hce' hgen classified hproc (hchallenge inc hgl hm)
      · exact (pending crossing.awaited).elim

/-- The ordinary dispatcher keeps its interface for a selected row that is
not awaiting a crossing SYN acknowledgment. -/
theorem synRecv_dispatch {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    -- `synRecv_front`'s premises.
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (inactive : row.incarnation.send_cold.crossing ≠ .Awaited)
    (hwake : ¬ (row.timers.wake.val ≤ max now.val s.clock.val ∧ row.timers.wake < seq.FAR))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hsource_eq : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      (dg.directed_broadcast ||
        (match dg.link with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      (!dg.source_directed_broadcast &&
        !dg.source_anycast &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    -- The datagram and the layer's reading of it.
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hce : ce_of net dg = ok ce)
    (hce_eq : segIn.facts.ce = ce)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hprep : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    -- Not yet proved (see the module comment).
    -- The classifier's row facts (`synRecvEnv_of_slot`) past the invariant: the <SYN,ACK>
    -- was sent, and `CrossingOffers` holds after a simultaneous open.
    (hsent : row.send.iss.val < row.send.max.val)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hco : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    -- An actively opened row not awaiting a crossing SYN,ACK has taken the peer's SYN,ACK.
    (hnc : ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      passiveOpen inc.proto = false → (peerSyns inc.proto).any (·.isSynAck) = true)
    (hproc : SynRecvProcArm)
    (hchallenge : ∀ inc : Inc Msg,
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
      row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log) row.incarnation.challenge.window_ms.val) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hR, hRows, hNB, hDue⟩ := hRel.witness
  exact synRecv_dispatch_crossing now proto dg srcA dstA net bytes syns ce segIn decoded at_ row hRel
    cs hR hRows hNB hDue
    hnet_of hdec hsyns hign hfind hslot hsr hwake hbytes_eq hsource_eq hnot_broadcast hbcast_eq hsrcv_eq
    hnet_pair haddr hbytes hce hce_eq hbelow_eq hloc_eq hret hprep hsent sendMax hco (fun _ inc _ => hnc inc) hproc
    (fun pending => (inactive pending).elim) (fun _ => inactive)
    (fun pending => (inactive pending).elim) (fun pending => (inactive pending).elim)
    (hreads := fun pending => (inactive pending).elim)
    (fun inc _ matched => hchallenge inc matched)

#print axioms synRecv_dispatch_crossing
#print axioms synRecv_dispatch

end TcpLayerTopHandshakeSynRecvDispatch
