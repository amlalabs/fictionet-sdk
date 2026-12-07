import FictionetLayerTcp
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import TcpProtoSpec.Lookup
import TcpProtoSpec.Endpoint
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import TcpSerialEquivalence
import TcpSegment
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.SendOf
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.Tcp.LayerHeader
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.ChooseLen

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
     sourceValid := !fictionet_interface_datagrams.Datagram.source_directed_broadcast dg &&
       !fictionet_interface_datagrams.Datagram.source_anycast dg &&
       !TcpProtoSpec.Network.remoteGroup (connNet nn)
     sourceUnspecified := TcpProtoSpec.unspecifiedSource (sourceAddress nn) } : TcpProtoSpec.Arrival)

section room
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)

/-- The TCP layer's two traits. -/
local notation "tcpTakes " a:max =>
  Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
    a

theorem send_of_ok (n : fictionet_proto_tcp.segment.Network) (len : Usize) :
    ∃ r, send_of n len = ok r := by
  obtain ⟨p, hp⟩ := length_ok len
  cases n with
  | V4 s d => exact ⟨_, by simp only [TcpEffect.send_of_eq, TcpEffect.send_of_with_eq]; simp only [addresses_of_v4, hp, bind_ok]; rfl⟩
  | V6 s d => exact ⟨_, by simp only [TcpEffect.send_of_eq, TcpEffect.send_of_with_eq]; simp only [addresses_of_v6, hp, bind_ok]; rfl⟩

/-- Whenever the host owes at least one closed-port reset (`s.owed_len > 0`)
and no deferrals are pending (`s.deferred_mask = 0`), `prepare` immediately
answers that reset (`OwesPrepare`). -/
theorem owes_prepare_while_owed (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (hq : TcpLayerQueue.HostOk lw s) (hpos_val : 0 < s.owed_len.val)
    (hdef : s.deferred_mask = 0#u8) :
    Machines.Calls.OwesPrepare (tcpTakes mem) s now := by
  have hpos : s.owed_len > 0#usize := by
    show (0#usize).val < s.owed_len.val
    simp; omega
  obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view s.owed) s.owed_start hq.1)
  let s1 : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
  have hsc : Tcp.step_clock mem s (TcpLayerStepClock.clockAt now) = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, s1) := by
    rw [TcpLayerStepClock.step_clock_ite, TcpLayerStepClock.clockAt_clockAt]
    by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp [s1, hgt]
  have hs1_owed : s1.owed = s.owed := by dsimp [s1]; split <;> rfl
  have hs1_start : s1.owed_start = s.owed_start := by dsimp [s1]; split <;> rfl
  have hs1_len : s1.owed_len = s.owed_len := by dsimp [s1]; split <;> rfl
  have hs1_def : s1.deferred_mask = s.deferred_mask := by dsimp [s1]; split <;> rfl
  have hmask0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by rewrite [DEFERRED_OWED_eq]; decide
  cases hts : o.ts_present with
  | false =>
    obtain ⟨r, hr⟩ := send_of_owed_ok o fictionet_proto_tcp.segment.FIXED_LEN
    have hc : Tcp.choose_len mem s now =
        ok (some fictionet_proto_tcp.segment.FIXED_LEN,
          { s1 with prepared := Prepared.Reset }) := by
      simp only [TcpEffect.Tcp.choose_len_eq]
      rw [TcpLayerStepClock.clock_at_eq, bind_ok]
      simp only [hpos, hdef, hsc, hs1_def, hs1_len, hs1_owed, hs1_start, hmask0, lw.as_ref, ho, hts,
        lift, bind_ok, uncurry_apply_pair, decide_true, Bool.true_or, ↓reduceIte,
        bne_self_eq_false, Bool.false_eq_true]
    refine ⟨{ len := fictionet_proto_tcp.segment.FIXED_LEN, requested := r, least := 0#usize },
      { s1 with prepared := Prepared.Reset }, ?_⟩
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
    simp only [TcpEffect.Tcp.layer_prepare_eq]
    rw [hc, bind_ok]
    simp [hs1_owed, hs1_start, lw.as_ref, ho, hr]
  | true =>
    obtain ⟨len32, hadd, -⟩ := ok_of_spec (Usize.add_spec
      (x := fictionet_proto_tcp.segment.FIXED_LEN) (y := 12#usize)
      (by unfold fictionet_proto_tcp.segment.FIXED_LEN; scalar_tac))
    obtain ⟨r, hr⟩ := send_of_owed_ok o len32
    have hc : Tcp.choose_len mem s now =
        ok (some len32, { s1 with prepared := Prepared.Reset }) := by
      simp only [TcpEffect.Tcp.choose_len_eq]
      rw [TcpLayerStepClock.clock_at_eq, bind_ok]
      simp only [hpos, hdef, hsc, hs1_def, hs1_len, hs1_owed, hs1_start, hmask0, lw.as_ref, ho, hts,
        hadd, lift, bind_ok, uncurry_apply_pair, decide_true, Bool.true_or, ↓reduceIte,
        bne_self_eq_false, Bool.false_eq_true]
    refine ⟨{ len := len32, requested := r, least := 0#usize },
      { s1 with prepared := Prepared.Reset }, ?_⟩
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
    simp only [TcpEffect.Tcp.layer_prepare_eq]
    rw [hc, bind_ok]
    simp [hs1_owed, hs1_start, lw.as_ref, ho, hr]

/-- The call form's Form 2 Option C room rule (`MeetsRfc.arrive`'s second case)
for TCP: while the host holds as many closed-port resets as its owed arena has
places, an unmatched (no-row) decoded non-ignored segment is left untaken
(`Arrived.Untaken`, only `clock` stepped to `max clock now`) while `prepare`
owes an output (`OwesPrepare`), whereas open rows continue taking segments. -/
theorem untaken_while_owed (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (hq : TcpLayerQueue.HostOk lw s)
    (hfull : s.owed_len.val = (lw.view s.owed).length)
    (hdef : s.deferred_mask = 0#u8)
    (hdec : fictionet_proto_tcp.segment.decode_received n bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags syns n = ok false)
    (hfind : Tcp.find_for mem s n decoded.fields.source_port decoded.fields.destination_port = ok none) :
    Tcp.take_general mem s n bytes syns ce now =
      ok (.Untaken, if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
      Machines.Calls.OwesPrepare (tcpTakes mem) s now := by
  have heq : s.owed_len = Slice.len (lw.view s.owed) :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact hfull)
  have hfind1 : Tcp.find_for mem (TcpLayerStepClock.stepped s now) n decoded.fields.source_port
      decoded.fields.destination_port = ok none := by
    rw [TcpLayerStepClock.stepped_eq]; exact hfind
  have hview : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref (TcpLayerStepClock.stepped s now).owed =
      ok (lw.view s.owed) := by
    rw [TcpLayerStepClock.stepped_eq]; exact lw.as_ref _
  have hfull1 : (TcpLayerStepClock.stepped s now).owed_len = Slice.len (lw.view s.owed) := by
    rw [TcpLayerStepClock.stepped_eq]; exact heq
  refine ⟨TcpLayerTakeGeneral.of_run mem
      (.kept (TcpLayerStepClock.step_clock_eq mem s now) hdec hsg hign (.untaken hfind1 hview hfull1)),
    owes_prepare_while_owed mem lw s now hq (by have := hq.1; omega) hdef⟩

/-- TCP pads nothing: its `header` answers no header, so no least length
(`PadsNothing`, which the whole-stack joins take of each layer above the
link). -/
theorem pads_nothing : Machines.Calls.PadsNothing (tcpTakes mem) (fun _ => True) := by
  intro s rq hd _ h
  simp [TcpEffect.Tcp.layer_header_eq] at h

end room

#print axioms untaken_while_owed
#print axioms pads_nothing

end TcpLayerHost
