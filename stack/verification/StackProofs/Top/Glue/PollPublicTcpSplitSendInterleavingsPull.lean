import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsTable
import StackProofs.Top.Glue.PollPublicMixedLifecyclePollFrameBase
import StackProofs.Effect.Stack.ConfigGen

/-! # What a poll does to a room before it asks the device

The clock, the sync of the sockets, the records the link owes and the pull of the
transports keep a room that stands: they change no send buffer and no poll count. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst

theorem socketSet_unblocked_frame (laws : TcpStorageLaws TcpMem) (slot : Usize) {before after : Socks}
    (run : (socketUpper tcp udp).unblocked before = ok after) : TcpSlotFrame tcp slot before.tcp after.tcp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp before = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked sockets.upper.SocketSet.unblocked_cold
    sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  obtain ⟨_, unblocked, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact .of_host (tcpUnblocked_kept laws slot unblocked) rfl rfl id (fun _ => rfl)

theorem socketSet_failed_v6_frame (laws : TcpStorageLaws TcpMem) (slot : Usize) {before after : Socks}
    {now hop : U64} (run : (socketUpper tcp udp).failed_v6 before now hop = ok after) :
    TcpSlotFrame tcp slot before.tcp after.tcp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp before now hop = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 sockets.upper.SocketSet.report_failed_v6 at run
  obtain ⟨_, failed, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := out
  obtain rfl := Library.ok_inj run
  exact .of_host (tcpFailedV6_kept laws slot failed) rfl rfl id id

theorem socketSet_pull_transports_frame (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut)
    (slot : Usize) {before after : Socks} {now : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before now = ok after) :
    TcpSlotFrame tcp slot before.tcp after.tcp := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨found, pulled⟩, pull, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨marked, mark, run⟩ := Library.bind_ok_inv run
  have kept : TcpSlotFrame tcp slot before.tcp marked := by
    refine (tcpSockets_pull_reports_frame laws law slot pull).trans ?_
    cases found with
    | true => obtain rfl := Library.ok_inj mark; exact .of_host (.of_rows rfl) rfl rfl id (fun _ => rfl)
    | false => obtain rfl := Library.ok_inj mark; exact .refl slot _
  obtain ⟨quiet, _, run⟩ := Library.bind_ok_inv run
  cases quiet with
  | true => obtain rfl := Library.ok_inj run; exact kept
  | false =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact kept

theorem sync_sockets_slow_frame (laws : TcpStorageLaws TcpMem) (slot : Usize) {s : iface.InterfaceOf R MB}
    {before after : Socks} (run : iface.InterfaceOf.sync_sockets_slow tcp udp s before = ok after) :
    TcpSlotFrame tcp slot before.tcp after.tcp := by
  unfold iface.InterfaceOf.sync_sockets_slow at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, mtu, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj mtu
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  have last := socketSet_unblocked_frame (udp := udp) laws slot run
  refine TcpSlotFrame.trans ?_ last
  exact .of_host (.of_rows rfl) rfl rfl id id

theorem refresh_ipv4_bootstrap_tcp {before after : Socks} {active : Bool}
    (run : sockets.upper.SocketSet.refresh_ipv4_bootstrap tcp udp before = ok (active, after)) :
    after.tcp = before.tcp := by
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  rfl

theorem prepare_sockets_bootstrap_frame (laws : TcpStorageLaws TcpMem) (slot : Usize) {s : iface.InterfaceOf R MB}
    {before after : Socks} {active : Bool}
    (run : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s before = ok (active, after)) :
    TcpSlotFrame tcp slot before.tcp after.tcp := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at run
  simp only [StackEffect.config_gen_eq] at run
  rw [Std.bind_ok] at run
  obtain ⟨needs, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, synced, run⟩ := Library.bind_ok_inv run
  rw [refresh_ipv4_bootstrap_tcp run]
  cases needs with
  | false => obtain rfl := Library.ok_inj synced; exact .refl slot _
  | true => exact sync_sockets_slow_frame laws slot synced

theorem drain_link_up_frame (laws : TcpStorageLaws TcpMem) (slot : Usize) {st st' : Stack R MB}
    {before after : Socks} (run : Stack.drain_link_up (socketUpper tcp udp) st before = ok (st', after)) :
    TcpSlotFrame tcp slot before.tcp after.tcp := by
  have drained : ∀ {start ip out tick} {b : Socks},
      StackEffect.DrainRun (R := R) (MB := MB) (socketUpper tcp udp) tick start ip b out →
      TcpSlotFrame tcp slot b.tcp out.2.2.tcp := by
    intro start ip out tick b drain
    induction drain with
    | stop => exact .refl slot _
    | taken _ told _ ih => exact (socketSet_unblocked_frame laws slot told).trans ih
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
      have first := match failure, handed with
        | none, h => by cases Library.ok_inj h; exact TcpSlotFrame.refl slot _
        | some _, h => socketSet_failed_v6_frame laws slot h
      exact (first.trans (socketSet_unblocked_frame laws slot told)).trans ih
  unfold Stack.drain_link_up at run
  obtain ⟨⟨link, ip, last⟩, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  exact drained ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) st.link st.ip before st.last_now
    (link, ip, after)).1 loop)

theorem pull_phase_frame (laws : TcpStorageLaws TcpMem) (law : SliceLawful EntriesRef EntriesMut) (slot : Usize)
    {s s' : iface.InterfaceOf R MB} {before after : Socks} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase tcp udp s before = ok (quiet, s', after)) :
    TcpSlotFrame tcp slot before.tcp after.tcp := by
  have maintained : ∀ {changed} {st : Stack R MB} {mid : Socks},
      Stack.poll_maintenance_now (socketUpper tcp udp) s.stack before = ok (changed, st, mid) →
      TcpSlotFrame tcp slot before.tcp mid.tcp := by
    intro changed st mid ran
    rw [poll_maintenance_now_eq] at ran
    obtain ⟨⟨_, _⟩, drain, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, pull, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    have same := Library.ok_inj ran
    simp only [Prod.mk.injEq] at same
    obtain ⟨_, _, rfl⟩ := same
    refine TcpSlotFrame.trans ?_ (socketSet_pull_transports_frame laws law slot pull)
    split at drain
    · exact drain_link_up_frame laws slot drain
    · cases (Library.ok_pair_inj drain).2; exact .refl slot _
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, mid⟩, maintenance, _⟩ := Library.bind_ok_inv native
  have kept := maintained maintenance
  rw [pull_phase_eq tcp udp s before maintenance] at run
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, _, rfl⟩ := run
    exact kept
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needs, _, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      exact kept
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      exact kept.trans (sync_sockets_slow_frame laws slot sync)

end StackGlue.Poll
