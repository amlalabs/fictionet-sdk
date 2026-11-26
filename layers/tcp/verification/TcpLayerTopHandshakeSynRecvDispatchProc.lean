import TcpLayerTopHandshakeSynRecvFront
import TcpLayerTopHandshakeSynRecvClassify
import TcpLayerTopHandshakeArriveBase
import TcpLayerTopHandshakeSynRecvArmOtherRx
import TcpLayerTopDataGeneralGo

/-! # The process arm of the SYN-RECEIVED arrival, as a statement

`SynRecvProcArm`: a transport segment to a SYN-RECEIVED row with no timer
due (`SynRecvFront`), taken by the row (the reset ring has room or the row
would owe no reset), whose run of `arrive_open_with` on the row after its
clock step the classifier reads as `Outcome.process` (an acceptable <ACK>
past SND.UNA, RFC 9293 §3.10.7.4 fifth check: ESTABLISHED, or FIN-WAIT-1 with
a FIN queued, then the sixth check on). When the native reply is `None`, the
caller supplies the row's reaction record and post-row relation. The native
take and the common process step supply the host result. Reset-producing
outcomes still take a host continuation.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx
open TcpLayerTopDataGeneralGo TcpLayerTopHandshakeSynRecvArmOtherRx

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvDispatchProc

/-- The row's process facts suffice for the host step when the native receive
owes no reset. The same translated writeback produces the row and the host's
report flag. -/
theorem synRecv_process_none_of_out {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row c' : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    {rest : List (CallsEv Msg)} {urg : Option Nat}
    (front : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInv mem laws config key s cs l)
    (before : NotBeforeInv mem laws s cs l) (due : DueInv mem laws s cs l)
    (slot : SlotSome mem s at_ row) (state : row.state = .SynReceived)
    (record : cs (slotRecordId at_ row) = init ++ [inc])
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (localAddress : segIn.ip.localAddress = tcpToAddr dstA)
    (returnRoute : segIn.facts.returnRoute = none)
    (read : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (pairNetwork : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (take : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (reset : Bool)
    (wouldReset : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok reset)
    (canTake : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ reset = true))
    (run : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (.None, c'))
    (out : ProcOut mem laws config key
      { s2 with rows := back2 (some c'), reports_owed := c'.reports.pending || s2.reports_owed }
      cs l ((tcpHostForm config.receive_bytes key).clock l now) at_ row c' init inc
      (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .process ceHon q samp) segIn.ip rest inc' urg) :
    ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  have tuple : HasFourTuple row.state := by rw [state]; trivial
  have received := take _ _ (synRecv_take_none front state reset wouldReset canTake run out.not_listen)
  obtain ⟨_, reading, _, _, _, _⟩ :=
    synRecv_rx_facts front reads rows tuple matched localAddress returnRoute read pairNetwork
      .process ceHon q samp
  obtain ⟨related, atEvents, onTime⟩ := arrive_process_step_rel_of_out
    rel reads rows before due slot tuple record matched reading out
    (by show s2.clock.val = max now.val s.clock.val; rw [front.clock2]; exact front.eff_eq)
    front.owed front.owed_start front.owed_len front.key_eq front.turn
    (by
      show (c'.reports.pending || s2.reports_owed) = _
      rw [front.reports_owed]
      have same : (s.reports_owed || row.reports.pending) = s.reports_owed := by
        cases hs : s.reports_owed with
        | true => rfl
        | false => rw [rel.host_queue.reports_owed_sound hs at_ row slot]; rfl
      rw [same, Bool.or_comm])
    front.advice_owed front.deferred_mask front.deferred_at
    (front.back_count _) (front.back_other _) (front.back_at _)
  exact ⟨.Done, _, received, trivial, Or.inl ⟨_, related, atEvents, onTime,
    (by intro impossible; cases impossible), (by intro _ impossible; cases impossible)⟩⟩

#print axioms synRecv_process_none_of_out

/-- The process arm of the SYN-RECEIVED arrival (see the module comment). -/
def SynRecvProcArm : Prop :=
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
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8},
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
    (∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → crossingSynAck inc.proto y = false) →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (reply, c') →
    -- `Outcome.process` on the row after its clock step.
    (rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs) →
    (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
    (∀ ceHon q samp,
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp)) →
    (∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
      seq.lift_seq row.send.una sg.ack = ok ack ∧
      row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val ∧
      row.send.una.val - row.send.max_window.val ≤ ack.val ∧
      w.val = sg.window.val * 2 ^ row.agreed.send_shift.val ∧
      mw.val = max row.send.max_window.val w.val ∧
      seq.lift_seq row.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm) ∧
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm)
        sg sack sack_len = ok (step, c2) ∧
      (step ≠ .Go → reply = TcpLayerTopDataGeneralOpenBranch.stepReply step ∧
        c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
      (step = .Go → reply = .None)) →
    match reply with
    | .None => ∃ (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
        (rest : List (CallsEv Msg)) (inc' : Inc Msg) (urg : Option Nat),
        ProcOut mem laws config key
          { s2 with rows := back2 (some c'), reports_owed := c'.reports.pending || s2.reports_owed }
          cs l ((tcpHostForm config.receive_bytes key).clock l now) at_ row c' init inc
          (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
            .process ceHon q samp) segIn.ip rest inc' urg
    | .Reset _ | .ResetAck _ =>
        ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg))

end TcpLayerTopHandshakeSynRecvDispatchProc
