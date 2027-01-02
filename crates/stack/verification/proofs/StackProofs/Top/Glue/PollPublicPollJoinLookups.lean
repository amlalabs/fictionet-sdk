import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Top.Glue.PollNativeUnifiedIpControl
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicPollJoinSocketsFull
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollPublicPollJoinSocketsUdpRan
import StackProofs.Top.Glue.PollPublicPollJoinStackQuiet
import StackProofs.Top.Glue.PollPublicPollJoinSteps
import StackProofs.Top.Glue.PollPublicPollJoinUdpQuiet
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeUpper
import StackProofs.Top.Glue.SocketDispatch

/-! # The turn of the lookups

At the end of a phase IP and the sockets may be told that they may send. Each layer keeps its history. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

private theorem ip_told {ip : StackEffect.StackIp p.ip} (lookups : Lookups)
    (bare : before.ifaceState.stack.link.medium = .Ip → before.ifaceState.stack.lookups = .Last → lookups = .Last)
    (told : ip = before.ifaceState.stack.ip ∨
      (StackDriven.Prepare.ipTakes p.ip).LayerInst.unblocked before.ifaceState.stack.ip = ok ip) :
    PublicSyncedStep p PublicNoneSent before
      (before.withStack { before.ifaceState.stack with ip, lookups }) := by
  intro m at_ synced
  obtain ⟨host, reached⟩ : ip.host = before.ifaceState.stack.ip.host ∧
      IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart ip m.ipLog m.ipEvents := by
    obtain rfl | run := told
    · exact ⟨rfl, at_.lower.lower.ip⟩
    · obtain ⟨_, ran, next⟩ := at_.lower.lower.ip.unblocked
      obtain rfl := Library.ok_inj (run.symm.trans ran)
      exact ⟨ip_unblocked_keeps_now run, next⟩
  have alone : LowerAlone [] [] := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  refine .lower_alone (owed := ⟨ip⟩) (applied := m.applied) (target := m.linkTarget) (le := []) (ie := []) at_ ?_
      (by rw [List.append_nil]; exact id) alone
    rfl rfl rfl rfl (List.forall_mem_nil _) (List.forall_mem_nil _)
    (by rw [List.append_nil]; exact .refl _ _) (by rw [List.append_nil]; exact .refl _ _) nofun
    ⟨synced, (ipOwedOutputs_append _ _).trans (List.append_nil _), alone.unasked rfl⟩
  have ready := at_.lower.ready
  refine { at_.lower with
    lower := ?_
    ready := ⟨ready.linkDue, ready.linkClock, by change ip.host.now.val ≤ _; rw [host]; exact ready.ipClock⟩
    sources := { at_.lower.sources with }, bare := fun ip => bare ip (at_.lower.bare ip),
    anyIpCopied := at_.lower.anyIpCopied.trans (by rw [host])
    installed := at_.lower.installed.of_same (by
      change SameSettled _ ip; unfold SameSettled; rw [host]; exact .refl _), owed := ⟨rfl⟩
    held := at_.lower.held.same_link rfl (by simp only [liveAddrs4, host]) (by simp only [givenGateways, host])
      (configured6 := by simp only [ipConfiguredCidrs6, host])
    arp := at_.lower.arp.frame rfl (List.append_nil _) rfl }
  simp only [PublicModel.lowerWent, List.append_nil]
  rcases at_.lower.lower with staged | aligned
  · exact .inl ⟨staged.link, staged.targetTime, reached, by change ip.host.now.val ≤ _; rw [host]; exact staged.clock⟩
  · exact .inr ⟨aligned.link, reached, by change ip.host.now.val ≤ _; rw [host]; exact aligned.clock⟩

private theorem tcp_told {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
    (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked
      p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host = ok host) :
    PublicSyncedStep p PublicBookStill before
      (before.withTcp { before.sockets.tcp with due_at := 0#u64, input := true, touched := true, host }) := by
  intro m at_ synced
  obtain ⟨_, ran, after, stood, listeners⟩ := (tcp_since_meets_rfc (memoryOf := fun _ => none)
    (laws := p.storage.tcpLayer) (config := m.base.tcpCfg) (key := m.base.tcpKey) (cookieKey := m.base.cookieKey)
    (deviceMtu := m.base.mtu)).unblocked ⟨at_.tcpLive synced, .refl, .refl (at_.tcpLive synced).1.1⟩
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  exact at_.tcpAlone synced (es := []) (by rw [List.append_nil]; exact after.1)
    (by rw [List.append_nil]; exact .refl _ _) after.2.2.2 stood listeners (Or.imp_right (.imp_left fun _ => rfl))

private theorem udp_told {next : p.UdpTable} (run : sockets.udp.UdpSockets.unblock p.udp before.sockets.udp = ok next) :
    PublicSyncedStep p PublicBookStill before (before.withUdp next) := by
  intro m at_ synced
  rw [socket_udp_unblock_eq] at run
  obtain ⟨layer, told, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  obtain ⟨_, _, _, since⟩ := PublicPollAt.udpSince at_
  obtain ⟨_, ran, after⟩ := since.unblocked
  obtain rfl := Library.ok_inj (told.symm.trans ran)
  have aged : UdpTableAged p.udp before.sockets.udp { before.sockets.udp with udp := layer } :=
    .of_rows rfl rfl rfl (unblocked_aged p.storage.udpLayer.rows told)
  exact (PublicPollAt.udpStep at_
    (next := { before.sockets.udp with udp := layer }) synced (items := [])
    (List.forall_mem_nil _) after (List.append_nil _).symm
    (aged.steady.occupied at_.udp.carrier.table p.storage.udpLayer.rows)
    (at_.udp.rooms.aged p.storage.udpEntries aged)
    (fun marks => marks.elim id fun ⟨_, no, _⟩ => (List.not_mem_nil no).elim)
    (.of_entries rfl fun _ => rfl)).weaken (fun _ h => h) fun _ _ _ h => ⟨h.1, h.2.1.toPublicBookStill⟩

theorem public_lookups_law (p : PublicProfile) : PublicLookupsLaw p := by
  intro before after turn
  cases turn with
  | turn lookups stays => exact ip_told lookups (fun _ last => stays.elim (·.trans last) (·.2)) (.inl rfl)
  | told lookups off heard above =>
    obtain ⟨_, _, tcp, udp, rfl⟩ := StackEffect.socket_unblocked_ran above
    exact .then .trans (ip_told lookups (fun _ last => absurd last off) (.inr heard))
        (.then .trans (.sent (tcp_told tcp)) (.sent (udp_told udp)))

end StackGlue.Poll
