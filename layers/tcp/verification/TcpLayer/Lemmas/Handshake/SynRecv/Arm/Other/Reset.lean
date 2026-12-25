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
import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepRel
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Waited

/-! # Phase 1 (`Handshake`): an actively opened SYN-RECEIVED row takes a reset

RFC 9293 §3.10.7.4 (second check, SYN-RECEIVED): "If this connection was
initiated with an active OPEN (i.e., came from SYN-SENT state), then the
connection was refused; signal the user 'connection refused'. ... enter the
CLOSED state and delete the TCB". `classify_synReceived`'s `reset` outcome:
`arrive.Conn.reset` closes the row (`refusedRow`) and owes the "connection
refused" report; no reply.

`synRecv_arm_reset` concludes `ArriveObl` by its first disjunct, through the
shared reset step `TcpLayerTopDataArriveRst.arrive_reset_step_rel` (the log
gains `.received x m` and the queued `.refused` report). Its premises past the
front's are the classifier's: the row's facts (`SynRecvEnv`) and the `reset`
outcome.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeArriveBase
open TcpLayerTopDataGeneralRx
open TcpLayerTopHandshakeSynRecvClassifyEnv TcpLayerTopHandshakeSynRecvArmOtherRx

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmOtherReset

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A reset at RCV.NXT on an actively opened SYN-RECEIVED row: `ArriveObl` by
its first disjunct. -/
theorem synRecv_arm_reset {mem : memory.Memory M Bf Rn Rw Ow}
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
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    -- The reset ring has room or the row would owe no reset.
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    -- The row's step and the classifier's `reset` outcome.
    {rs : ReceiveState} {m : U8} {rs' : conn.ReopenState}
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (.None, refusedRow { row with now := eff } m rs'))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .reset false rs.queued none))
    (hcold : ColdMaskSound (refusedRow { row with now := eff } m rs'))
    (hm0 : (m.val &&& conn.COLD_DEFERRED.val) = 0) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hne_cl : row.state ≠ .Closed := by rw [hsr]; intro h0; cases h0
  have hlive : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
  have hwf := hRows.slot_wf at_ row hslot
  -- The take writes the closed row back.
  obtain ⟨sfT, htk, hobsT⟩ := synRecv_take_none F hsr wr hrw hnot hopen
  rw [waitedRow_syn (row := refusedRow { row with now := eff } m rs')
    ((hRows.syn_una_iss_sync at_ row hslot hft).1 (Or.inr hsr))] at hobsT
  have harr := htake_arr _ _ htk
  -- The decision's host-side facts.
  obtain ⟨hxt, hb, hfits, hretR, hdisp, hnet⟩ :=
    synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows hft hm hloc_eq hret hbelow_eq
      hnet_pair .reset false rs.queued none
  have hF_gen := F.generation
  have hF_ck := F.cookies2
  have hF_am := F.cookie_ack_mtu2
  have hF_dev := F.device_mtu2
  obtain ⟨hR1, hAt, hOT⟩ := TcpLayerTopDataArriveRst.arrive_reset_step_rel
    (x := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival .reset false
      rs.queued none)
    (m := segIn.ip)
    (row' := refusedRow { row with now := eff } m rs')
    (s' := { ({ s2 with rows := back2 (some (refusedRow { row with now := eff } m rs')) } :
      Tcp M Bf Rn Rw Ow) with
        reports_owed := (refusedRow { row with now := eff } m rs').reports.pending || s2.reports_owed })
    hRel hR hRows hNB hDue hslot hft (by rw [hsr]; intro h0; cases h0)
    (by rw [env.phase]; intro h0; cases h0) hcs_nm hm rfl
    hxt hb hfits hretR hdisp (by simp [ChallengeArrivalOk, openRx, TcpLayerTopDataGeneralRx.rxReplyPaced])
    (fun net' hnet' => by rw [hnet] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
    (by show s2.clock.val = max (callTime now) s.clock.val; rw [F.clock2]; exact F.eff_eq)
    F.owed F.owed_start F.owed_len F.key_eq F.turn rfl
    F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
    rfl rfl
    (by show (match row.reset with | .None => false | .Owed _ _ _ _ _ _ _ => true) = false
        rw [hlive])
    rfl
    (fun h0 => hRel.host_queue.advice_owed_sound h0 at_ row hslot)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    env.challenge_le rfl (Or.inr ⟨rfl, rfl⟩)
    (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
    hwf.recv_ring
    (TcpLayerTopHandshakeSynRecvEndNextListenSlot.ringWf_clear _ _ hwf.send_ring)
    rfl rfl rfl rfl rfl rfl hm0 hcold
    (by show eff.val ≤ s2.clock.val; rw [F.clock2])
  refine ⟨.Done, _, harr, trivial, Or.inl ⟨_, (TcpLayerFlow.tcpTopRel_of_flowsObs hobsT (hR1)), hAt, hOT, ?_, ?_⟩⟩
  · intro h0; cases h0
  · intro _ h0; cases h0

#print axioms synRecv_arm_reset

end TcpLayerTopHandshakeSynRecvArmOtherReset
