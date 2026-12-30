import StackProofs.Top.Glue.PollReportMarks
import StackProofs.Top.Glue.PollPublicPollJoinSteps
import FictionetStack.Groups.sockets_udp_UdpSockets_acquiring_loop
import FictionetStack.Groups.sockets_upper_SocketSet_refresh_ipv4_bootstrap

/-! # The law of `refresh_ipv4_bootstrap`: it writes one bit of the set's generation -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A step that writes nothing of either table. -/
theorem PublicSynced.sameTables {before : p.State} {m : PublicModel p} {next : p.Sockets}
    (synced : PublicSynced p before m) (tcp : next.tcp = before.sockets.tcp) (udp : next.udp = before.sockets.udp) :
    PublicSynced p (before.withSockets next) m := by
  unfold PublicSynced
  change next.tcp.host.device_mtu = _ ∧ PayloadsAt _ (udpSizes next.udp.udp)
  rw [tcp, udp]; exact synced

theorem PublicPollAt.sameTables {before : p.State} {m : PublicModel p} {next : p.Sockets}
    (at_ : PublicPollAt p before m) (synced : PublicSynced p before m) (tcp : next.tcp = before.sockets.tcp)
    (udp : next.udp = before.sockets.udp) : PublicPollAt p (before.withSockets next) m where
  lower := { at_.lower with }
  tcp := tcp ▸ at_.tcp
  udp := by
    obtain ⟨⟨⟨logged, rows⟩, table, eligible, aligned⟩, sends, ledger, rooms, queues, order⟩ := at_.udp
    refine ⟨⟨⟨logged, ?_⟩, ?_, ?_, aligned⟩, ?_, ?_, ?_, ?_, order⟩
    · rw [udp]; exact rows
    · rw [udp]; exact table
    · rw [udp]; exact eligible
    · rw [udp]; exact sends
    · rw [udp]; exact ledger
    · rw [udp]; exact rooms
    · rw [udp]; exact queues
  crossed := at_.crossed
  synced := .inl (synced.sameTables tcp udp)
  linkLeft := at_.linkLeft

theorem public_bootstrap_read_law (p : PublicProfile) : PublicBootstrapReadLaw p := by
  intro before active next run m at_ synced
  have fields : next.tcp = before.sockets.tcp ∧ next.udp = before.sockets.udp := by
    unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨rfl, rfl⟩
  refine ⟨m, [], .refl m, ⟨rfl, rfl⟩, rfl, (fun _ here => nomatch here), (fun _ here => nomatch here), (fun _ here => nomatch here), rfl,
    .of_none rfl rfl (refresh_ipv4_bootstrap_kept run) (.same (congrArg (·.host) fields.1)),
      .same rfl rfl rfl rfl (congrArg (·.host.micros) fields.1), at_.sameTables synced fields.1 fields.2,
      synced.sameTables fields.1 fields.2, .same⟩

#print axioms PublicPollAt.sameTables
#print axioms public_bootstrap_read_law

end StackGlue.Poll
