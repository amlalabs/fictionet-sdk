import StackProofs.Effect.BindUdp
import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollPublicPollJoinStackLimit
import StackProofs.Top.Glue.PollStandardStackCopy
import StackProofs.Top.Glue.PollPublicPollJoinSocketsSync
import StackProofs.Top.Glue.PollPublicPollJoinSocketsUdpRan
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept

/-! # The step of UDP taking the interface's settings

The slow sync does it among other things, with the stack's copy of the addresses. A UDP bind does it alone, before it
binds, with the addresses IP holds. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p}

/-- What a step shows in which UDP alone took the settings of `stack`. -/
def UdpTookLogged (stack : stackOn! p.link p.ip) (m last : PublicModel p) : Prop :=
  ∃ run log, SlowSyncRun stack run ∧
    PublicTransportsLogged m last [] [] run log ∧ UdpSilentLog log

theorem PublicPollAt.udpTook (at_ : PublicPollAt p before m) {next : p.UdpTable} {stack : stackOn! p.link p.ip}
    (synced : PublicSynced p (before.withUdp next) m ∨
      before.sockets.config_gen &&& ~~~9223372036854775808#u64 = 0#u64)
    (aged : UdpTableAged p.udp before.sockets.udp next) (entries : next.entries = before.sockets.udp.entries)
    (took : PublicUdpTook m stack next.udp [] m.udp []) :
    PublicPollRan p before (before.withUdp next) m (PublicNoDevice before (before.withUdp next))
      (fun last => PublicBookStill m last ∧ UdpTookLogged stack m last) := by
  obtain ⟨_, _, _, _, _, _, _, _, done, logged, shown, _, rfl, silent⟩ := took
  exact (at_.udpRan synced (items := []) (fun _ no => nomatch no) done logged
    (aged.steady.occupied at_.udp.carrier.table p.storage.udpLayer.rows)
    (at_.udp.rooms.aged p.storage.udpEntries aged)
    (fun marks => marks.elim id fun ⟨_, no, _⟩ => (List.not_mem_nil no).elim)
    (.of_entries entries fun _ => rfl)).weaken (fun _ h => h) fun _ _ _ h => ⟨h.1.toPublicBookStill, _, _, shown, h.2, silent⟩

/-- With IP's addresses read again, the interface has ones UDP can have. -/
theorem PublicPollAt.reread (at_ : PublicPollAt p before m) {read : p.Iface}
    (reread : StackEffect.AddressesReread before.ifaceState read) :
    StackUdpSourcesValid read.stack := by
  obtain ⟨sources, addresses, first, all, rfl⟩ := reread
  obtain ⟨_, copy, sameSources, sameAddresses, _⟩ := stack_copied_of_address_reads _ sources addresses first all
  exact (IpNativeUnifiedRel.stack_copied_udpSourcesValid (source := unlimitedStack before.ifaceState.stack)
    at_.lower.lower.ip (copied_unlimited copy).1).of_cache_eq sameSources.symm sameAddresses.symm

/-- The copy alone. -/
theorem PublicPollAt.copyToUdp (at_ : PublicPollAt p before m) {read : p.Iface}
    (reread : StackEffect.AddressesReread before.ifaceState read) {next : p.UdpTable}
    (run : iface.InterfaceOf.copy_to_udp p.link.mem p.ip.mem p.udp before.sockets.udp read.stack.sources read.stack.addresses =
      ok next) :
    PublicPollRan p before (before.withUdp next) m (PublicNoDevice before (before.withUdp next))
      (fun last => PublicBookStill m last ∧ UdpTookLogged read.stack m last) := by
  obtain ⟨_, _, _, on⟩ := at_.udpSince
  refine at_.udpTook at_.synced (udpCopy_aged p.storage.udpLayer run) ?_ (on.copied (at_.reread reread) run)
  obtain ⟨_, _, _, _, rfl⟩ := copy_to_udp_iff.1 run; rfl

#print axioms PublicPollAt.udpTook
#print axioms PublicPollAt.reread
#print axioms PublicPollAt.copyToUdp

end StackGlue.Poll
