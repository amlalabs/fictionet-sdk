import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Folded.ArriveSynSentQuietOfStampsOff
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.ArriveSynSentUnsentCrossingTaken
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.ArriveSynSentUnsentZeroMssBareTaken
import TcpLayer.Lemmas.Handshake.SynSent.Process.PathRoomOkOfPlus
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.ArriveSynSentQuietPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerArrive (ok_inj)
open TcpLayerTopHandshakeArriveBase (netOf)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSpecs (step_noop_event_with)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentPlusJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 5: Unified quiet unsent `SYN-SENT` dispatchers -/

variable {M Bf Rn Rw Ow : Type}

theorem arrive_synSent_unsent_quiet_taken_of_room
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (room : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sy : Syns} {slot : Usize} {row : conn.Conn Bf Rn}
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (network : network_of src dst = ok (some net))
    (datagram : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (syns : syns_of dg = ok sy)
    (admitted : syn_ignored decoded.fields.flags sy net = ok false)
    (find : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (selected : SlotSome mem s slot row) (state : row.state = .SynSent)
    (notSent : row.send.max.val ≤ row.send.iss.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR)) :
    TcpLayerTopRowsInvPlusArriveSynSent.TakenArriveOblPlus mem laws config key cookieKey deviceMtu s l h now
      (.Upward (.Transport proto dg)) := by
  let hasFin := ((decoded.fields.flags.val &&& arrive.FIN.val) != 0)
  have target : TargetsRow mem s (.Upward (.Transport proto dg)) slot row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addresses, network, datagram, decode,
      syns, admitted, find, selected, rfl⟩
  have sameDecoded : ∀ {P : fictionet_proto_tcp.segment.Decoded → Prop}, P decoded →
      ∀ {proto' dg' src' dst' net' bytes' decoded'},
      (.Upward (.Transport proto dg) : Bl) = .Upward (.Transport proto' dg') →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') →
      network_of src' dst' = ok (some net') →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes' →
      fictionet_proto_tcp.segment.decode_received net' bytes' = ok (.Ok decoded') →
      P decoded' := by
    intro P hp _ dg' _ _ _ _ decoded' transport addresses' network' datagram' decode'
    have sameDatagram : dg' = dg := by cases transport; rfl
    subst dg'
    rw [addresses] at addresses'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addresses')
    rw [network] at network'; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network')
    rw [datagram] at datagram'; obtain rfl := TcpLayerArrive.ok_inj datagram'
    rw [decode] at decode'
    have sameDecode : decoded = decoded' := by cases TcpLayerArrive.ok_inj decode'; rfl
    subst decoded'
    exact hp
  have invalidAck (ack : U64) : ((ack <= row.send.iss) || (ack > row.send.max)) = true := by
    apply Bool.or_eq_true_iff.mpr
    by_cases below : ack.val ≤ row.send.iss.val
    · exact Or.inl (decide_eq_true below)
    · exact Or.inr (decide_eq_true (show row.send.max.val < ack.val by omega))
  by_cases rst : ((decoded.fields.flags &&& arrive.RST) != 0#u8) = true
  · exact TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus H target state
      (Or.inr (Or.inr rfl)) quiet (sameDecoded (P := fun dec =>
        SynSentQuietOutcome laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row
          dec.fields.flags dec.fields.acknowledgment (decodedStamps dec) .dropSilent)
        ⟨.inr rst, fun _ ack _ => by rw [invalidAck ack, Bool.true_or, rst]⟩)
  have noRst := Bool.eq_false_iff.mpr rst
  by_cases ack : ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true
  · exact TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus H target state
      (Or.inr (Or.inl rfl)) quiet (sameDecoded (P := fun dec =>
        SynSentQuietOutcome laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row
          dec.fields.flags dec.fields.acknowledgment (decodedStamps dec) .replyRst)
        ⟨⟨ack, noRst, fun n _ => by rw [invalidAck n, Bool.true_or]⟩, room⟩)
  have noAck := Bool.eq_false_iff.mpr ack
  by_cases syn : ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true
  · obtain ⟨v, mssRead⟩ := TcpLayerTopHandshakeSynSentProcess.send_mss_for_total
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row decoded.options.mss (core.option.Option.is_some decoded.options.timestamps)
    by_cases zero : v = 0#u64
    · subst zero
      exact arrive_synSent_unsent_zeroMss_bare_taken H target state notSent quiet
        (sameDecoded ⟨noAck, noRst, syn, mssRead, room⟩)
    · exact arrive_synSent_unsent_crossing_taken H target state notSent quiet
        (sameDecoded ⟨noAck, noRst, syn, v, mssRead, zero⟩)
  · exact TcpLayerTopRowsInvPlusArriveSynSent.arrive_synSent_quiet_taken_plus H target state
      (Or.inr (Or.inr rfl)) quiet (sameDecoded (P := fun dec =>
        SynSentQuietOutcome laws s ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) row
          dec.fields.flags dec.fields.acknowledgment (decodedStamps dec) .dropSilent)
        ⟨.inl (Bool.eq_false_iff.mpr syn), fun ackSet => absurd ackSet ack⟩)

end TcpLayerTopHandshakeSynSentPlusJoin
