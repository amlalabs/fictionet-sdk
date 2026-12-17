import StackProofs.Top.Glue.PollClosingSweep
import StackProofs.Top.Glue.PollEntryPrefixPull
import UdpLayer.Effect.Unsendable

/-! Read the network and UDP pull guards at the clock used by the closing sweep. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (networkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "UdpHost" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- An empty upward ring and future Link deadlines make the network pull an
exact no-op at the timestamp the native TCP sweep uses. -/
theorem closing_network_pull_idle
    {s : iface.InterfaceOf R MB} {ss : Sockets} {control : Control} {joined : Layers}
    (related : RelatedByRows rowOps s ss control joined)
    (noUp : s.stack.link.owed_up_len = 0#usize)
    (ndEarly : ss.tcp.now < s.stack.link.due)
    (arpEarly : ss.tcp.now < s.stack.link.arp_due) :
    (networkTakes R MB).pull joined.lower ss.tcp.now = ok (.Nothing, joined.lower) := by
  have lower := congrArg (fun j : Layers => j.lower) related.2
  rw [lower]
  exact network_pull_nothing_of_link_pull
    (LinkEffect.pull_fast _ s.stack.link ss.tcp.now noUp ndEarly arpEarly)

/-- The extra UDP pull need not find an empty table. It keeps the UDP state
when the sender scan keeps it and finds no head or an eligible head. -/
theorem closing_udp_pull_idle
    {host : UdpHost} {now : U64} {selected : Option Usize}
    (noError : host.send_error = none)
    (sender : if host.deferred_at = core.num.U64.MAX
      then fictionet_layer_udp.Udp.next_sender UdpMem host = ok selected
      else fictionet_layer_udp.Udp.next_sender_maybe_deferred UdpMem host now = ok (selected, host))
    (headReady : ∀ i, selected = some i → ∃ m,
      fictionet_layer_udp.Udp.first UdpMem host i = ok m ∧
      ∀ entry, m = some entry →
        fictionet_layer_udp.Udp.queued_is_sendable UdpMem host entry = ok true) :
    (udpLayerTakes UdpMem).pull host now = ok (.Nothing, host) := by
  dsimp only [udpLayerTakes,
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple]
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
  rw [noError]
  have scan : (if host.deferred_at = core.num.U64.MAX then do
      let selected ← fictionet_layer_udp.Udp.next_sender UdpMem host
      ok (host, selected)
    else do
      let (selected, next) ← fictionet_layer_udp.Udp.next_sender_maybe_deferred UdpMem host now
      ok (next, selected)) = ok (host, selected) := by
    by_cases hMax : host.deferred_at = core.num.U64.MAX <;> simp [hMax] at sender ⊢ <;> simp [sender]
  rw [scan, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  cases selected with
  | none => rfl
  | some i =>
    obtain ⟨m, read, ready⟩ := headReady i rfl
    dsimp only
    rw [read, Std.bind_ok]
    cases m with
    | none => rfl
    | some entry =>
      have eligible := ready entry rfl
      unfold fictionet_layer_udp.Udp.queued_is_sendable at eligible
      obtain ⟨acquiring, source, eligible⟩ := Library.bind_ok_inv eligible
      cases acquiring
      · simp at eligible
        simp [source, eligible]
      · simp at eligible

#print axioms closing_network_pull_idle
#print axioms closing_udp_pull_idle

end StackGlue.Poll
