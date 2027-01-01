import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Fin.LastAckUnacked
import TcpLayer.Lemmas.Close.Arrive.LastAck.Burst
import TcpLayer.Lemmas.Close.Arrive.LastAck.Log
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveLastAckLog TcpLayerTopCloseArriveLastAckBurst

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingLastAck

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopHandshakeSynRecvTake (StampMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)

/-! # Phase 3 (close): arrivals on a CLOSING or LAST-ACK row

RFC 9293 §3.10.7.4, fifth check, LAST-ACK STATE: "The only thing that can
arrive in this state is an acknowledgment of our FIN. If our FIN is now
acknowledged, delete the TCB, enter the CLOSED state, and return."

The stored row's clock is only at or below the host clock
(`ClockInv.row_now_le`); the native take steps it to the arrival's clock
first (`tick_row_for_take`, no timer due). `openEnv_now` moves the open-row
facts to the ticked row.
-/

/-- The quiet tick's clock step lands on the arrival's clock. -/
theorem step_now {B E : Type} {row : conn.Conn B E} {now1 : U64} (hle : row.now.val ≤ now1.val) :
    (if now1 > row.now then now1 else row.now) = now1 := by
  split
  · rfl
  · rename_i hng
    have : ¬ (row.now.val < now1.val) := hng
    exact UScalar.eq_of_val_eq (by omega)

/-- The open-row facts hold on the row with its clock stepped forward. -/
theorem openEnv_now {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState} {n : U64}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwE c a p rs) (hle : c.now.val ≤ n.val)
    (hfar : n.val < seq.FAR.val) :
    TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu lwB lwE { c with now := n } a p rs :=
  { env with
    clock_far := hfar
    probe_late := fun owed => (env.probe_late owed).trans_le hle
    ts_sync := fun on tc htc => by
      obtain ⟨h1, h2, h3, h4⟩ := env.ts_sync on tc htc
      refine ⟨h1, h2, h3, fun hv => ?_⟩
      have := h4 hv
      change TcpProtoSpec.tsIdleLimitMs < n.val - c.recv_cold.ts_recent_at.val
      omega }

variable {M Bf Rn Rw Ow : Type}

/-! ## The LAST-ACK arrival that acknowledges our FIN, from the selected row -/

/-- The arrival clock: the host clock stepped to `now`. -/
def arrivalClock (s : Tcp M Bf Rn Rw Ow) (now : U64) : U64 :=
  if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock

/-- `b` is the transport datagram `dg` from `src` to `dst` on `net`, whose
octets `bytes` decode to `decoded` and the native segment `sg`. -/
def DecodedArrival (b : Bl) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) : Prop :=
  (∃ proto, b = .Upward (.Transport proto dg)) ∧
  fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
  network_of src dst = ok (some net) ∧
  fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
  fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
  arrive.seg_of decoded (Slice.len bytes) = ok sg

/-- Whether the native open-row arrival reads the decoded SACK blocks and
the CE mark (`arrive_open_with`). -/
def sackUsed {B E : Type} (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (ce : Bool) : Bool :=
  ((match row.agreed.sack with | .On => true | .Off => false) &&
    decide (decoded.options.sack_len > 0#u8) && ((sg.flags &&& arrive.ACK) != 0#u8)) ||
    (ce && (match row.agreed.ecn with | .On => true | .Off => false))

/-- The native LAST-ACK run on the row ticked to the arrival clock `now1`:
no RST, no missing timestamp, the preceding checks pass, no SYN, an ACK in
range that takes SND.UNA past our FIN, and the open-row arrival returns. -/
def FinAckedRun (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (bytes : Slice U8) (ce : Bool) (now1 : U64) : Prop :=
  (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false ∧
  TcpLayerTopDataGeneralOpenBranch.ChecksPass
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := now1 } sg ∧
  (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false ∧
  (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true ∧
  ∃ (ack : U64) (reply : arrive.Reply) (final : conn.Conn Bf Rn),
    seq.lift_seq row.send.una sg.ack = ok ack ∧
    TcpEffect.AckInside row ack ∧
    (∃ at' : U64, row.send.fin = conn.Fin.Sent at' ∧
      at'.val < (if row.send.una.val < ack.val then ack.val else row.send.una.val)) ∧
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := now1 } sg bytes
      (if sackUsed row decoded sg ce then decoded.options.sack
       else Array.repeat 4#usize { left := 0#u32, right := 0#u32 })
      (if sackUsed row decoded sg ce then decoded.options.sack_len else 0#u8)
      (if sackUsed row decoded sg ce then ce else false) = ok (reply, final)

/-- The endpoint log of the arrival: the received entry `x` and the ACK's
reaction entries `rsE` at its time keep the endpoint trace at every prefix,
with nothing pending at the end. -/
def FinAckedLog (deviceMtu : Aeneas.Std.U32) (rb : Usize) (key : Std.Array U8 32#usize)
    (net : fictionet_proto_tcp.segment.Network) (dst : fictionet_core.addresses.Address)
    (diffserv : Nat) (inc : Inc Msg) (x : Rx) (rsE : List (Entry Msg))
    (offer : Nat → List (Option Bool)) (handed : Bool) (cookie : Bool := false) : Prop :=
  (∀ e ∈ rsE, IsAckReact e ∧ e.time = x.t) ∧
  (∀ k, k ≤ rsE.length →
    EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key (netSwap (TcpSegmentRfc.netOf net)) 0
      tcpEndpointConfig inc.agreed
      (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [], diffserv := diffserv } :: rsE.take k)
      inc.start.isReopened offer handed cookie) ∧
  NoPendingEndpointObligations tcpEndpointConfig inc.agreed
    (entries inc.log ++ .received x { localAddress := toAddr dst, ipOptions := [], diffserv := diffserv } :: rsE)
    inc.start.isReopened (inc.own.any Ev.isRebuilt)

/-- The segment facts of a decoded arrival (a copy of the TIME-WAIT
module's private `decode_received_seg_facts`). -/
theorem decode_received_seg_facts {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok seg) :
    ∃ segSpec : TcpProtoSpec.Segment,
      Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec) ∧
      segSpec.header.flags = TcpProtoSpec.Flags.ofNat seg.flags.val ∧
      segSpec.header.ack = UInt32.ofNat seg.ack.val ∧
      segSpec.header.srcPort = UInt16.ofNat decoded.fields.source_port.val ∧
      segSpec.header.dstPort = UInt16.ofNat decoded.fields.destination_port.val := by
  have h := TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec
  dsimp only at h
  obtain ⟨sS, hrec, hhdr, _⟩ := h
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨seg0, hseg0, _, hak, hfl, _, _, _, _, _⟩ := seg_of_spec decoded bytes h4do
  rw [hseg] at hseg0; obtain rfl := Result.ok_injective hseg0
  have hrec' : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept sS) := by
    cases net <;> exact hrec
  exact ⟨sS, received_netSwap hrec', by rw [hhdr, hfl], by rw [hhdr, hak], by rw [hhdr], by rw [hhdr]⟩

end TcpLayerTopCloseArriveClosingLastAck
