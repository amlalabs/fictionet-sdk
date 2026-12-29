import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.BindUdp
import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollPublicPollJoinStackLimit
import StackProofs.Top.Glue.PollStandardStackCopy
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSync
import StackProofs.Top.Glue.PollPublicPollJoinSocketsUdpRan
import StackProofs.Top.Glue.PollPublicPollJoinSocketsRooms

/-! # The step of UDP taking the interface's settings

The slow sync does it among other things, with the stack's copy of the addresses. A UDP bind does it alone, before it
binds, with the addresses IP holds. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

/-- What a step from `before` shows in which UDP alone took the settings of `stack`. -/
def UdpTookLogged (stack : stackOn! p.link p.R p.MB) (before : p.State) (m last : PublicModel p) : Prop :=
  ∃ run log, SlowSyncRun stack before.sockets.udp.udp.size4_max before.sockets.udp.udp.size6_max run ∧
    PublicTransportsLogged m last [] [] run log ∧ UdpSilentLog log

theorem PublicPollAt.udpTook (at_ : PublicPollAt p before m) {next : p.UdpTable} {stack : stackOn! p.link p.R p.MB}
    (synced : PublicSynced p (before.withUdp next) m ∨
      before.sockets.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    (aged : UdpTableAged p.udp before.sockets.udp next) (entries : next.entries = before.sockets.udp.entries)
    (took : PublicUdpTook m stack before.sockets.udp.udp next.udp [] m.udp []) :
    PublicPollRan p before (before.withUdp next) m (PublicNoDevice before (before.withUdp next))
      (fun last => PublicBookStill m last ∧ UdpTookLogged stack before m last) := by
  obtain ⟨_, _, _, _, _, _, _, _, done, logged, shown, ⟨_, rfl, silent⟩, _⟩ := took
  exact (at_.udpRan synced (items := []) (fun _ no => nomatch no) done logged
    (aged.steady.occupied at_.udp.carrier.table p.storage.udpLayer.rows)
    (aged.rooms p.storage.udpEntries at_.udp.rooms)
    (fun marks => marks.elim id fun ⟨_, no⟩ => (List.not_mem_nil no).elim)
    (.of_entries entries fun _ => rfl)).weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, _, _, shown, h.2, silent⟩

/-- With IP's addresses read again, the interface has ones UDP can have, and the sizes of its MTU. -/
theorem PublicPollAt.reread (at_ : PublicPollAt p before m) {read : p.Iface}
    (reread : StackEffect.AddressesReread before.ifaceState read) :
    StackUdpSourcesValid read.stack ∧ PayloadsAt m.base.mtu.val read.stack.sizes := by
  obtain ⟨sources, addresses, first, all, rfl⟩ := reread
  obtain ⟨_, copy, sameSources, sameAddresses, _⟩ := stack_copied_of_address_reads _ sources addresses first all
  exact ⟨(IpNativeUnifiedRel.stack_copied_udpSourcesValid (source := unlimitedStack before.ifaceState.stack)
    at_.lower.lower.ip (copied_unlimited copy).1).of_cache_eq sameSources.symm sameAddresses.symm,
    at_.lower.sizesCopied⟩

/-- The copy alone. -/
theorem PublicPollAt.copyToUdp (at_ : PublicPollAt p before m) {read : p.Iface}
    (reread : StackEffect.AddressesReread before.ifaceState read) {next : p.UdpTable}
    (run : iface.InterfaceOf.copy_to_udp p.link.mem p.udp read before.sockets.udp read.stack.sources read.stack.addresses =
      ok next) :
    PublicPollRan p before (before.withUdp next) m (PublicNoDevice before (before.withUdp next))
      (fun last => PublicBookStill m last ∧ UdpTookLogged read.stack before m last) := by
  obtain ⟨_, _, _, on⟩ := at_.udpSince
  obtain ⟨valid, payloads⟩ := at_.reread reread
  have took := on.copied valid payloads run
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, sizes⟩ := took
  refine at_.udpTook (at_.synced.imp_left fun synced => ⟨synced.1, ?_⟩) (udpCopy_aged p.storage.udpLayer run) ?_ took
  · change PayloadsAt _ (udpSizes next.udp); rw [sizes]; exact payloads
  · obtain ⟨_, _, _, _, rfl⟩ := copy_to_udp_iff.1 run; rfl

#print axioms PublicPollAt.udpTook
#print axioms PublicPollAt.reread
#print axioms PublicPollAt.copyToUdp

end StackGlue.Poll
