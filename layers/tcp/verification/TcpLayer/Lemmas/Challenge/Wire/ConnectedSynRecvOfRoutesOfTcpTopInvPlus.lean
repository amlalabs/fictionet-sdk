import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.Arrive.Prep.TargetsRowDispatchTcb
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Untaken
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.ClassifySynReceived
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Connected
import TcpLayer.Lemmas.Handshake.SynRecv.Dispatch.Outcome
import TcpLayer.Lemmas.Handshake.SynRecv.Dispatch.Proc
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Handshake.SynRecv.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynRecv.Front.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.Total
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataRfcRx (challengeCountSince)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerTopCloseArriveCommon (dgCeBit dgArrival)
open TcpLayerTopHandshakeArriveBase (netOf netSwap received_swap)
open TcpLayerTopHandshakeSynRecvFront (arrOf)
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome)
open TcpLayerTopHandshakeSynRecvDispatchProc (SynRecvProcArm)
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerStepClock (effNow)
open TcpLayerTickRowForTake (TickRun)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopChallengeWire

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section CoreReadback

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Extract the RFC 5961 challenge window count bound from `RowReads` on any
four-tuple row. -/
theorem challengeCount_of_rowReads {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (reads : RowReads deviceMtu row inc) (four : HasFourTuple row.state) :
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  (reads.challenge_sync four).2 rb key

/-- Full 3-conjunct challenge-ACK triple (`challenge_limit`, `challenge_interval_ms`,
and `challenge.count ≤ challengeCountSince`) from `RowMatchesInc` and `RowReads`. -/
theorem challengeTriple_of_rowReads
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {L : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (hm : RowMatchesInc deviceMtu lwB lwE L nm row inc)
    (reads : RowReads deviceMtu row inc) (four : HasFourTuple row.state) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val :=
  ⟨hm.settings_reads.2.1, hm.settings_reads.2.2.1,
    challengeCount_of_rowReads rb key reads four⟩

/-- Moving a row's clock forward preserves `RowReads` against the same incarnation. -/
theorem rowReads_of_now_bump {row : conn.Conn Bf Rn} {inc : Inc Msg} {now' : U64}
    (reads : RowReads deviceMtu row inc) (hle : row.now.val ≤ now'.val) :
    RowReads deviceMtu { row with now := now' } inc :=
  TcpLayerTopRowReads.RowReads.frame reads [] (by parts_same) [] (by xparts_same)
    TcpLayerTopRowReads.RObs.all (TcpLayerTopRowReads.RObs.kept_of_eq rfl _)
    TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) (by reads_rest)

/-- Extract `RowReads row inc` from `RecordsInv` for an occupied slot and its
last incarnation. -/
theorem rowReads_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrec : RecordsInv deviceMtu laws s cs) (slot : SlotSome mem s i row)
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    RowReads deviceMtu row inc :=
  ((hrec.records i row slot).last inc last).2.1

/-- Extract the full 3-conjunct challenge triple from `RowsInvPlus`, `SlotSome`,
`getLast? = some inc`, and `RowMatchesInc` (or from `rowsPlus.rows.slot_wf` automatically). -/
theorem challengeTriple_of_rowsInvPlus {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row)
    (four : HasFourTuple row.state)
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤
      challengeCountSince (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val := by
  obtain ⟨inc0, last0, hm0, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rowsPlus.1 slot four
  rw [last] at last0
  obtain rfl := Option.some.inj last0
  exact challengeTriple_of_rowReads config.receive_bytes key hm0
    (rowsPlus.reads slot last) four

/-- Extract `CrossingTaken` (`(peerSyns inc.proto).any (·.isSynAck) = true`) from
`RowReads` on a `SynReceived` row that sent an initial SYN and has `crossing ≠ .Awaited`. -/
theorem crossingTaken_of_rowReads {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : RowReads deviceMtu row inc) (hsr : row.state = .SynReceived)
    (hawaited : row.incarnation.send_cold.crossing ≠ .Awaited)
    (initial : (ourSyns inc.proto).any (·.isInitialSyn) = true) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  reads.crossing_taken hsr initial hawaited

/-- Extract `CrossingTaken` from `RecordsInv` on a `SynReceived` slot that sent an initial SYN. -/
theorem crossingTaken_of_recordsInv {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrec : RecordsInv deviceMtu laws s cs) (slot : SlotSome mem s i row)
    (hsr : row.state = .SynReceived)
    (hawaited : row.incarnation.send_cold.crossing ≠ .Awaited)
    (last : (cs (slotRecordId i row)).getLast? = some inc)
    (initial : (ourSyns inc.proto).any (·.isInitialSyn) = true) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  crossingTaken_of_rowReads (rowReads_of_recordsInv hrec slot last) hsr hawaited initial

/-- Extract `CrossingTaken` from `RowsInvPlus` on a `SynReceived` slot that sent an initial SYN. -/
theorem crossingTaken_of_rowsInvPlus {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row)
    (hsr : row.state = .SynReceived)
    (hawaited : row.incarnation.send_cold.crossing ≠ .Awaited)
    (last : (cs (slotRecordId i row)).getLast? = some inc)
    (initial : (ourSyns inc.proto).any (·.isInitialSyn) = true) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  crossingTaken_of_recordsInv rowsPlus.2 slot hsr hawaited last initial

end CoreReadback

section SynRecvDischarges

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Discharge `synRecv_dispatch`'s `hchallenge` on the active incarnation in `cs`
from `RowsInvPlus`. -/
theorem synRecv_hchallenge_of_rowsInvPlus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (slot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (last : (cs (slotRecordId at_ row)).getLast? = some inc) :
    row.settings.challenge_limit.val = challengeLimitNow tcpEndpointConfig (entries inc.log) ∧
    row.settings.challenge_interval_ms.val = challengeIntervalNow tcpEndpointConfig (entries inc.log) ∧
    row.incarnation.challenge.count.val ≤ challengeCountSince
      (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed (entries inc.log)
      row.incarnation.challenge.window_ms.val :=
  challengeTriple_of_rowsInvPlus rowsPlus slot (by rw [hsr]; trivial) last

/-- Discharge `synRecv_dispatch`'s `hnc` on the active incarnation in `cs` from
`RowsInvPlus`. -/
theorem synRecv_hnc_of_rowsInvPlus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (slot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (inactive : row.incarnation.send_cold.crossing ≠ .Awaited)
    (last : (cs (slotRecordId at_ row)).getLast? = some inc)
    (initial : (ourSyns inc.proto).any (·.isInitialSyn) = true) :
    (peerSyns inc.proto).any (·.isSynAck) = true :=
  crossingTaken_of_rowsInvPlus rowsPlus slot hsr inactive last initial

/-- **`synRecv_dispatch` over `RowsInvPlus`**, discharging BOTH `hchallenge` and `hnc`
unconditionally from `RowsInvPlus.reads` (`challenge_sync` and `crossing_taken`). -/
theorem synRecv_dispatch_of_rowsInvPlus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (inactive : row.incarnation.send_cold.crossing ≠ .Awaited)
    (hwake : ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hsource_eq : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hce : TcpEffect.dgCe dg = ce)
    (hce_eq : segIn.facts.ce = ce)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (hsent : row.send.iss.val < row.send.max.val)
    (hco : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (hproc : (SynRecvProcArm cookieKey deviceMtu)) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  have hRows := hRowsPlus.1
  set seg := TcpLayerTopDataGeneralGoHost.takeSeg hdec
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
  obtain ⟨eff, s0, s2, back2, sg, ends, F⟩ :=
    TcpLayerTopHandshakeSynRecvFrontStep.synRecv_front now dg srcA dstA net bytes syns ce segIn
      decoded seg at_ row hRel hnet_of hdec hsyns hign hfind hslot hsr hwake hrec_raw hseg_hdr
      hbytes_eq hsource_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s') := by
    intro r s' ht
    -- The take at the device MTU answers as `take_with_ce` for this quiet SYN-RECEIVED row.
    have target : TargetsRow mem s (.Upward (.Transport proto dg)) at_ row
        ((decoded.fields.flags.val &&& arrive.FIN.val) != 0) :=
      ⟨proto, dg, srcA, dstA, net, bytes, decoded, syns, rfl, haddr, hnet_of, hbytes, hdec, hsyns,
        hign, hfind, hslot, rfl⟩
    have route := TcpLayerArriveSynMtu.ceRoute_of_row hRel target
      (by rw [show row.incarnation.state = row.state from rfl, hsr]; exact nofun)
      (by rw [show row.incarnation.state = row.state from rfl, hsr]; exact nofun)
      (by rw [show row.incarnation.state = row.state from rfl, hsr]; exact nofun)
      (by rw [F.clock_eq, F.eff_eq]; exact hwake)
      ⟨by rw [hsr]; exact nofun, Or.inl (by rw [hsr]; exact nofun)⟩
    exact TcpLayerArriveSynMtu.takes_arrive_of_ceRoute route haddr hnet_of hbytes hsyns hce
      (by rw [TcpLayerTopHandshakeSynRecvArmRst.take_with_ce_spec]; exact ht)
      (hbcast_eq.symm.trans hnot_broadcast)
  obtain ⟨inc, hgl, hm, -⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hgl
  have hwf := (hRows.slot_wf at_ row hslot).connected hft
  have huna : row.send.una.val < 2 ^ 62 := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    have hmax_lt := hwf.max_lt_limit
    have : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf.una_le_next hwf.next_le_max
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
  · have heff := F.eff_eq
    have hn : row.now.val ≤ eff.val := by
      rw [heff]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
    obtain ⟨rs, env⟩ := TcpLayerTopHandshakeSynRecvEnv.synRecvEnv_of_slot hRows hR hRel.no_wire_close hslot hsr hgl hm
      hsent (hco cs inc hR hRows hgl hm) eff hn
    have hsr1 : ({ row with now := eff } : conn.Conn Bf Rn).state = .SynReceived := hsr
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
    obtain ⟨reply, c', hopen⟩ :=
      TcpLayerTopHandshakeSynRecvTotal.arrive_open_with_syn_received_total_spec
        { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) hsr1 timedSlot F.text_fit F.text_limit
    obtain ⟨sack, sackLen, ce', hgen_eq, hce', hceOn⟩ :=
      TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) hsr1 inactive
    have hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sackLen ce' =
          ok (reply, c') := by rw [← hgen_eq]; exact hopen
    obtain ⟨hseq, hack, hflags, hwin, hurg, _, htext, hstamp⟩ := F.sg_fields
    have hseg := TcpLayerTopHandshakeSynRecvFrontStep.segRel_of_front_fields decoded sg bytes seg
      (netOf net) hrec_raw hseg_hdr (TcpLayerTopDataGeneralGoHost.takeSeg_spec hdec).2
      hseq hack hflags hwin hurg htext hstamp F.text_limit
    have hrecvR : Received (netSwap (netOf net)) segIn.bytes
        (.accept (arrOf srcA dstA segIn seg).arrival.segment) := by
      rw [hbytes_eq]; exact received_swap _ _ _ hrec_raw
    have hdisc : (discardsSyn (arrOf srcA dstA segIn seg).arrival ||
        ((arrOf srcA dstA segIn seg).arrival.segment.header.flags.syn &&
          (netSwap (netOf net)).localGroup)) = false := by
      rw [F.disc, Bool.false_or]
      have localUnicast := (Bool.or_eq_false_iff.mp (hbcast_eq.symm.trans hnot_broadcast)).2
      rw [localUnicast, Bool.and_false]
    have ordinary : ∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival →
        crossingSynAck inc.proto y = false := by
      intro y _
      cases initial : (ourSyns inc.proto).any (·.isInitialSyn) with
      | false => exact TcpLayerTopRowReads.crossingSynAck_false_of_no_initialSyn y initial
      | true =>
        rw [TcpProtoSpec.Progress.crossingSynAck_eq_peerSyns,
          synRecv_hnc_of_rowsInvPlus hRowsPlus hslot hsr inactive hgl initial]
        simp
    rcases TcpLayerTopHandshakeSynRecvClassify.classify_synReceived config.receive_bytes key
      (netSwap (netOf net)) (bufLaw laws) (runsLaw laws) env eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival hseg rfl hrecvR hdisc hsent
      (fun y hy _ _ _ cross => absurd cross (by rw [ordinary y hy]; decide)) hgen
      (by have := TcpLayerStepClock.callTime_lt_far now; have := hRel.clock_inv.clock_lt_far; show eff.val < seq.FAR.val; rw [F.eff_eq]; omega) with
      ⟨classified, -⟩ | crossing
    · have hack_hdr : seg.header.ack = UInt32.ofNat decoded.fields.acknowledgment.val := by
        rw [hseg_hdr]
      exact TcpLayerTopHandshakeSynRecvDispatchOutcome.synRecv_of_outcome F hRel hR hRowsPlus hNB hDue hslot
        hsr (((hRowsPlus.2.records at_ row hslot).last inc hgl).2.1.synrecv_max hsr)
        hcs_nm hm haddr hnet_of hbytes hsyns hce hce_eq (hbcast_eq.symm.trans hnot_broadcast) hack_hdr
        hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hU env hseg hopen hce' hceOn hgen
        classified hproc (synRecv_hchallenge_of_rowsInvPlus hRowsPlus hslot hsr hgl)
    · exact (inactive crossing.awaited).elim

/-- **`synRecv_dispatch` over `TcpTopInvPlus`**, discharging BOTH `hchallenge` and
`hnc` unconditionally. -/
theorem synRecv_dispatch_of_tcpTopInvPlus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hRelPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ row) (hsr : row.state = .SynReceived)
    (inactive : row.incarnation.send_cold.crossing ≠ .Awaited)
    (hwake : ¬ (row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR))
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hsource_eq : segIn.facts.sourceUnspecified = unspecifiedSource (tcpToAddr srcA))
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hce : TcpEffect.dgCe dg = ce)
    (hce_eq : segIn.facts.ce = ce)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hprep : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (hsent : row.send.iss.val < row.send.max.val)
    (hco : ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (hproc : (SynRecvProcArm cookieKey deviceMtu)) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  obtain ⟨cs, hR, hRowsPlus, hNB, hDue⟩ := hRelPlus.witness
  exact synRecv_dispatch_of_rowsInvPlus now proto dg srcA dstA net bytes syns ce segIn decoded
    at_ row hRelPlus.toRel hR hRowsPlus hNB hDue hnet_of hdec hsyns hign hfind hslot hsr
    inactive hwake hbytes_eq hsource_eq hnot_broadcast hbcast_eq hsrcv_eq hnet_pair haddr hbytes
    hce hce_eq hbelow_eq hloc_eq hret hprep hsent hco hproc

/-- **`connected_synRecv_of_routes` over `TcpTopInvPlus`**, discharging BOTH
`hchallenge` and `hnc` unconditionally from `TcpTopInvPlus`. -/
theorem connected_synRecv_of_routes_of_tcpTopInvPlus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (relPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepare : 0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now))
    (unsent : SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.send.max.val ≤ row.send.iss.val))
    (due : SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR))
    (awaited : SynRecvRoute mem laws config key cookieKey deviceMtu s l h now
      (fun row => row.incarnation.send_cold.crossing = .Awaited))
    (hco : ∀ (at_ : Usize) (row : conn.Conn Bf Rn), SlotSome mem s at_ row → row.state = .SynReceived →
      ∀ (cs : Nat → List (Inc Msg)) (inc : Inc Msg),
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      (cs (slotRecordId at_ row)).getLast? = some inc →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (hproc : (SynRecvProcArm cookieKey deviceMtu)) :
    ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
      (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
      (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded)
      (sy : Syns) (slot : Usize) (row : conn.Conn Bf Rn),
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      ((match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup) = false →
      syns_of dg = ok sy →
      syn_ignored decoded.fields.flags sy net = ok false →
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some slot) →
      SlotSome mem s slot row → row.state = .SynReceived →
      TcpEffect.V6Device net deviceMtu →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  intro proto dg src dst net bytes decoded sy slot row addresses network datagram decode unicast
    syns ignore find selected state v6ev
  by_cases sent : row.send.iss.val < row.send.max.val
  case neg =>
    exact unsent proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state (Nat.le_of_not_gt sent) v6ev
  by_cases wake : row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR
  · exact due proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state wake v6ev
  by_cases pending : row.incarnation.send_cold.crossing = .Awaited
  · exact awaited proto dg src dst net bytes decoded sy slot row addresses network datagram decode
      unicast syns ignore find selected state pending v6ev
  obtain ⟨actualSrc, actualDst, actualNet, actualBytes, actualSy, ce, input, addrRead, netRead,
    dataRead, synsRead, ceRead, inputBytes, inputLocal, broadcast, sourceValid, pairNet, below,
    _, _⟩ := TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (addrRead.symm.trans addresses))
  subst actualSrc actualDst
  have netEq := Option.some.inj (TcpLayerArrive.ok_inj (netRead.symm.trans network))
  have bytesEq := TcpLayerArrive.ok_inj (dataRead.symm.trans datagram)
  have synEq := TcpLayerArrive.ok_inj (synsRead.symm.trans syns)
  subst actualNet actualBytes actualSy
  let metadata : CallsBelow Msg → Prop
    | .host (.segment source _ item) =>
        item.facts.returnRoute = none ∧
        item.facts.sourceUnspecified = unspecifiedSource source ∧
        item.facts.ce =
          (decide (dg.traffic_class.val % 4 = 3))
    | _ => True
  have inputMetadata : metadata (.host (.segment (tcpToAddr src) (tcpToAddr dst) input)) := by
    rw [← below]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨returnRoute, sourceMatch, ceInput⟩ := inputMetadata
  have ceEq : input.facts.ce = ce := by rw [ceInput]; exact ceRead
  exact synRecv_dispatch_of_tcpTopInvPlus now proto dg src dst net bytes sy ce
    input decoded slot row relPlus network decode syns ignore find selected state pending wake
    inputBytes sourceMatch (broadcast.trans unicast) broadcast sourceValid pairNet addresses
    datagram ceRead ceEq below inputLocal returnRoute prepare sent (hco slot row selected state)
    hproc

end SynRecvDischarges

#print axioms challengeCount_of_rowReads
#print axioms challengeTriple_of_rowReads
#print axioms rowReads_of_now_bump
#print axioms rowReads_of_recordsInv
#print axioms challengeTriple_of_rowsInvPlus
#print axioms crossingTaken_of_rowReads
#print axioms crossingTaken_of_recordsInv
#print axioms crossingTaken_of_rowsInvPlus
#print axioms synRecv_hchallenge_of_rowsInvPlus
#print axioms synRecv_hnc_of_rowsInvPlus
#print axioms synRecv_dispatch_of_rowsInvPlus
#print axioms synRecv_dispatch_of_tcpTopInvPlus
#print axioms connected_synRecv_of_routes_of_tcpTopInvPlus
end TcpLayerTopChallengeWire
