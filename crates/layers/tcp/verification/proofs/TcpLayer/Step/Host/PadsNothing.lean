import TcpLayer.Effect.Tcp.FindFor
import FictionetLayerTcp
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import TcpProtoSpec.Lookup
import TcpProtoSpec.Endpoint
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpSerialEquivalence
import TcpSegment
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Queue.ChooseFirst
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.OwedAt
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Effect.Tcp.LayerPrepare

open Aeneas Aeneas.Std Result
open TcpLayerArrive (bind_ok_inv)
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerHost

/-- The network of a connection a segment over `n` (the peer's address the
source, this host's the destination) is for, as `rfc/tcp` names it: this
host's address first (`Network.localAddress`). A notation, so the
statements name no definition of this package (the acceptance test's
check 2). -/
local notation "connNet " n:max => (match n with
  | fictionet_proto_tcp.segment.Network.V4 src dst =>
    TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
  | fictionet_proto_tcp.segment.Network.V6 src dst =>
    TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src) : TcpProtoSpec.Network)

local notation "sourceAddress " n:max => (match n with
  | fictionet_proto_tcp.segment.Network.V4 src _ => AddressesRoutes.Address.v4 src.bv
  | fictionet_proto_tcp.segment.Network.V6 src _ => AddressesRoutes.Address.v6 src.bv)

/-- What IP hands up with the segment `seg` in the datagram `d` over `n`, as
`rfc/tcp`'s `Arrival` (`StackBoundary.Arrival`) reads it: addressed to a
broadcast or multicast address when IP says the destination is a directed
broadcast, the frame was not sent to this host alone, or this host's
address is a group (`Network.localGroup`); its source valid when it is no
directed broadcast, no IPv6 anycast address and no group
(`Network.remoteGroup`). The TCP model reads the datagram record the same
way (`engines/tcp/model`, `dgArrival`). -/
local notation "arrivalOf " dg:max nn:max sg:max =>
  ({ segment := sg
     broadcastDestination := fictionet_interface_datagrams.Datagram.directed_broadcast dg ||
       (match fictionet_interface_datagrams.Datagram.link dg with
         | fictionet_interface_packets.LinkCast.Unicast => false
         | _ => true) || TcpProtoSpec.Network.localGroup (connNet nn)
     sourceValid := (match (generalizing := false) fictionet_interface_datagrams.Datagram.source_class dg with | .Broadcast | .Anycast => false | _ => true) &&
       !TcpProtoSpec.Network.remoteGroup (connNet nn)
     sourceUnspecified := TcpProtoSpec.unspecifiedSource (sourceAddress nn) } : TcpProtoSpec.Arrival)

section room
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)

/-- The TCP layer's two traits. -/
local notation "tcpTakes " a:max =>
  Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple
    a

/-- Whenever the host owes at least one closed-port reset (`s.owed_len > 0`)
it is the replies' turn and no deferrals are pending (`s.deferred_mask = 0`), `prepare` immediately
answers that reset (`OwesPrepare`). -/
theorem owes_prepare_while_owed (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (ring : TcpLayerTopInv.OwedRing lw s) (owing : 0 < s.owed_len.val)
    (turn : s.reply_last = false) (hdef : s.deferred_mask = 0#u8) :
    Machines.Calls.OwesPrepare (tcpTakes mem) s now := by
  obtain ⟨o, read⟩ := ring.some 0
  let chosen : Tcp M Bf Rn Rw Ow :=
    { s with clock := TcpLayerStepClock.effNow s now, prepared := .Reset }
  have reply : TcpLayerTopInv.ChosenReply lw chosen o :=
    .first (s := chosen) (by dsimp only [chosen]; rw [hdef]; simp) owing read
  obtain ⟨_, request⟩ := send_of_owed_ok o (TcpEffect.wireLen o)
  exact ⟨_, chosen, (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr
    (.reset (TcpLayerQueue.choose_len_first ring owing turn hdef read now) rfl
      (TcpEffect.Tcp.owed_at_chosen (s := chosen) ⟨ring.start_lt, ring.len_le⟩ reply) request)⟩

/-- The call form's Form 2 Option C room rule (`MeetsRfc.arrive`'s second case)
for TCP: while the host holds as many closed-port resets as its owed arena has
places, an unmatched (no-row) decoded non-ignored segment is left untaken
(`Arrived.Untaken`, only `clock` stepped to `max clock now`) while `prepare`
owes an output (`OwesPrepare`), whereas open rows continue taking segments. -/
theorem untaken_while_owed {mtu : U32} (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (traffic : U8) (now : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (ring : TcpLayerTopInv.OwedRing lw s)
    (hfull : s.owed_len.val = (lw.view s.owed).length)
    (turn : s.reply_last = false) (hdef : s.deferred_mask = 0#u8)
    (hdec : fictionet_proto_tcp.segment.decode_received n bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags syns n = ok false)
    (hfind : Tcp.find_for mem s n decoded.fields.source_port decoded.fields.destination_port = ok none)
    (noKey : s.cookies = none := by cookie_none) :
    TcpEffect.takeGeneral mem s n bytes syns traffic now mtu =
      ok (.Untaken, if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
      Machines.Calls.OwesPrepare (tcpTakes mem) s now := by
  have heq : s.owed_len = Slice.len (lw.view s.owed) :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hfull)
  have hfind1 : Tcp.find_for mem (TcpLayerStepClock.stepped s now) n decoded.fields.source_port
      decoded.fields.destination_port = ok none := by
    rw [TcpLayerStepClock.stepped_eq]
    exact TcpLayerFindFor.find_for_same hfind rfl
  have hview : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref (TcpLayerStepClock.stepped s now).owed =
      ok (lw.view s.owed) := by
    rw [TcpLayerStepClock.stepped_eq]; exact lw.as_ref _
  have hfull1 : (TcpLayerStepClock.stepped s now).owed_len = Slice.len (lw.view s.owed) := by
    rw [TcpLayerStepClock.stepped_eq]; exact heq
  refine ⟨TcpLayerTakeGeneral.of_run mem
      (.kept (TcpLayerStepClock.step_clock_eq mem s now) hdec hsg hign
        (.untaken hfind1 (TcpLayerCookie.cookie_overflow_no_key mem _ _ _ _ _
          (by rw [TcpLayerStepClock.stepped_eq]; exact noKey)) hview hfull1)),
    owes_prepare_while_owed mem lw s now ring (hfull ▸ Nat.zero_lt_of_lt ring.start_lt) turn hdef⟩

/-- TCP pads nothing: its `header` answers no header, so no least length
(`PadsNothing`, which the whole-stack joins take of each layer above the
link). -/
theorem pads_nothing : Machines.Calls.PadsNothing (tcpTakes mem) (fun _ => True) := by
  intro s prepared rq hd _ h
  simp [Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.header] at h

end room

#print axioms untaken_while_owed
#print axioms pads_nothing

end TcpLayerHost
