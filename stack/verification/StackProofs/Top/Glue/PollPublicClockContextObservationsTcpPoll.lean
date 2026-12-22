import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpRestPrepare
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicMixedLifecyclePollFrameBase
import StackProofs.Top.Glue.PollRankLower
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Time.MaxInstantMs

/-! # The TCP half of the socket set through a poll, up to egress

`TcpSocketsPolled` is what every phase of a poll keeps: the number of named
sockets, the tags and states of the entries, and a resting host while no socket
is named and no arrival marked the layer pending. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

section

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- What a phase of a poll keeps of the TCP sockets. -/
structure TcpSocketsPolled (tcp : sockets.TcpMemory TM TE B G C O) (before after : TcpSocks) : Prop where
  count : after.count = before.count
  entries : TcpEntriesMetaEq tcp before after
  rest : before.count = 0#usize → after.pending = false → before.pending = false ∧
    (TcpHostIdle tcp.fictionet_layer_tcpmemoryMemoryInst before.host →
      TcpHostIdle tcp.fictionet_layer_tcpmemoryMemoryInst after.host)

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem TcpSocketsPolled.refl (ts : TcpSocks) : TcpSocketsPolled tcp ts ts :=
  ⟨rfl, .refl tcp ts, fun _ pending => ⟨pending, id⟩⟩

theorem TcpSocketsPolled.of_eq {before after : TcpSocks} (same : after = before) :
    TcpSocketsPolled tcp before after := by
  subst same; exact .refl _

theorem TcpSocketsPolled.trans {a b c : TcpSocks} (first : TcpSocketsPolled tcp a b)
    (second : TcpSocketsPolled tcp b c) : TcpSocketsPolled tcp a c := by
  refine ⟨second.count.trans first.count, first.entries.trans second.entries, fun none pending => ?_⟩
  obtain ⟨mid, last⟩ := second.rest (first.count.trans none) pending
  obtain ⟨start, next⟩ := first.rest none mid
  exact ⟨start, fun idle => last (next idle)⟩

/-- A change of the host and of the marks alone. -/
theorem TcpSocketsPolled.of_host {before after : TcpSocks} (count : after.count = before.count)
    (entries : after.entries = before.entries) (pending : after.pending = before.pending)
    (rest : TcpHostIdle tcp.fictionet_layer_tcpmemoryMemoryInst before.host →
      TcpHostIdle tcp.fictionet_layer_tcpmemoryMemoryInst after.host) : TcpSocketsPolled tcp before after :=
  ⟨count, fun es read => ⟨es, entries ▸ read, rfl, fun _ _ _ h1 h2 => by
    cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩,
    fun _ none => ⟨pending ▸ none, rest⟩⟩

/-- A time the facade can give is in the lower half of the clock's range. -/
theorem stack_time_low {now : U64} (bound : now ≤ facade.MAX_INSTANT_MS) :
    now.val < fictionet_layer_tcp.seq.FAR.val / 2 := by
  have le : now.val ≤ facade.MAX_INSTANT_MS.val := bound
  have max : facade.MAX_INSTANT_MS.val = 9223372036854775 := by simp only [StackTime.max_instant_ms_eq]; rfl
  rw [fictionet_layer_tcp.seq.FAR_val]
  omega

variable (tcpRows : RowsLawful
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpRows

theorem unblocked_cold_tcp_polled {ss after : Socks}
    (run : sockets.upper.SocketSet.unblocked_cold tcp udp ss = ok after) :
    TcpSocketsPolled tcp ss.tcp after.tcp := by
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  obtain ⟨host, cleared, run⟩ := Library.bind_ok_inv run
  pop run
  cases Library.ok_inj run
  exact .of_host rfl rfl rfl fun idle => idle.unblocked tcpRows cleared

theorem sync_sockets_slow_tcp_polled {s : iface.InterfaceOf R MB} {ss after : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok after) :
    TcpSocketsPolled tcp ss.tcp after.tcp := by
  unfold iface.InterfaceOf.sync_sockets_slow at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  pop run; pop run; pop run; pop run; pop run
  obtain ⟨host, mtu, run⟩ := Library.bind_ok_inv run
  pop run; pop run; pop run
  exact (TcpSocketsPolled.of_host (before := ss.tcp) (after := { ss.tcp with host }) rfl rfl rfl
    fun idle => idle.set_device_mtu mtu).trans (unblocked_cold_tcp_polled tcpRows run)

theorem prepare_sockets_bootstrap_tcp_polled {s : iface.InterfaceOf R MB} {ss next : Socks} {active : Bool}
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, next)) :
    TcpSocketsPolled tcp ss.tcp next.tcp := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at ran
  simp only [StackEffect.config_gen_eq] at ran
  rw [Std.bind_ok] at ran
  obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨mid, synced, ran⟩ := Library.bind_ok_inv ran
  have step : TcpSocketsPolled tcp ss.tcp mid.tcp := by
    cases needs with
    | false => cases Library.ok_inj synced; exact .refl _
    | true => exact sync_sockets_slow_tcp_polled tcpRows synced
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at ran
  pop ran; pop ran
  cases (Library.ok_pair_inj ran).2
  exact step

omit tcpRows in
/-- An arrival for TCP marks the layer pending when no socket is named. -/
theorem socket_arrive_tcp_polled {ss after : Socks} {tick : U64} {record answer}
    (run : (socketUpper tcp udp).arrive ss tick record = ok (answer, after)) :
    TcpSocketsPolled tcp ss.tcp after.tcp := by
  have cold : ∀ {u1 : Socks} {rec1 ans1},
      sockets.upper.SocketSet.arrive_udp_cold tcp udp ss tick rec1 = ok (ans1, u1) → u1.tcp = ss.tcp := by
    intro u1 rec1 ans1 run
    unfold sockets.upper.SocketSet.arrive_udp_cold at run
    obtain ⟨⟨a, u⟩, _, run⟩ := Library.bind_ok_inv run
    cases a with
    | Done | Held | Refused => cases (Library.ok_pair_inj run).2; rfl
    | Up rep =>
      cases rep <;> try (cases (Library.ok_pair_inj run).2; rfl)
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      rfl
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp ss tick record = ok (answer, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
  pop run; split at run
  · unfold sockets.tcp.TcpSockets.mark_input at run
    rw [Std.bind_ok] at run
    obtain ⟨pending, mark, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨a, host⟩, _, run⟩ := Library.bind_ok_inv run
    have marked : ss.tcp.count = 0#usize → pending = true := by
      intro none
      simp only [none, ↓reduceIte] at mark
      exact (Library.ok_inj mark).symm
    have shape : after.tcp.count = ss.tcp.count ∧ after.tcp.entries = ss.tcp.entries ∧ after.tcp.pending = pending := by
      cases a <;> (cases (Library.ok_pair_inj run).2; exact ⟨rfl, rfl, rfl⟩)
    refine ⟨shape.1, fun es read => ⟨es, shape.2.1 ▸ read, rfl, fun _ _ _ h1 h2 => by
      cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩, fun none quiet => ?_⟩
    rw [shape.2.2, marked none] at quiet
    cases quiet
  · split at run
    · cases record with
      | ProbeDue => exact .of_eq (cold run)
      | Upward r =>
        cases r with
        | Error _ _ => exact .of_eq (cold run)
        | Transport _ _ =>
          unfold sockets.upper.SocketSet.arrive_udp at run
          obtain ⟨⟨_, acquiring⟩, _, run⟩ := Library.bind_ok_inv run
          cases acquiring with
          | true => exact .of_eq (cold run)
          | false =>
            obtain ⟨⟨a, u⟩, _, run⟩ := Library.bind_ok_inv run
            cases a <;> (cases (Library.ok_pair_inj run).2; exact .refl _)
    · cases (Library.ok_pair_inj run).2; exact .refl _

theorem socket_unblocked_tcp_polled {ss after : Socks} (run : (socketUpper tcp udp).unblocked ss = ok after) :
    TcpSocketsPolled tcp ss.tcp after.tcp :=
  unblocked_cold_tcp_polled tcpRows run

omit tcpRows in
theorem socket_learned_tcp_polled {ss after : Socks} {lesson}
    (run : (socketUpper tcp udp).too_big_taken ss = ok (lesson, after)) :
    TcpSocketsPolled tcp ss.tcp after.tcp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp ss = ok (lesson, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
  obtain ⟨⟨first, host⟩, learned, run⟩ := Library.bind_ok_inv run
  have step : TcpSocketsPolled tcp ss.tcp { ss.tcp with host } :=
    .of_host rfl rfl rfl fun idle => idle.learned learned
  cases first with
  | some => cases (Library.ok_pair_inj run).2; exact step
  | none =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2; exact step

theorem socket_failed_v6_tcp_polled {ss after : Socks} {now hop : U64}
    (run : (socketUpper tcp udp).failed_v6 ss now hop = ok after) :
    TcpSocketsPolled tcp ss.tcp after.tcp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp ss now hop = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 sockets.upper.SocketSet.report_failed_v6 at run
  obtain ⟨host, failed, run⟩ := Library.bind_ok_inv run
  pop run
  obtain ⟨out, _, run⟩ := Library.bind_ok_inv run
  have shape : after.tcp = { ss.tcp with host } := by
    rcases out with ⟨i, t1, i1, i2, i3, i4, t2, i5, i6, o, i7, a, i8, i9, bm, o1, t3, i10, i11, i12, i13, i14, b⟩
    exact congrArg sockets.SocketSet.tcp (Library.ok_inj run).symm
  rw [shape]
  exact .of_host rfl rfl rfl fun idle => idle.failed_v6 tcpRows failed

end

end StackGlue.Poll
