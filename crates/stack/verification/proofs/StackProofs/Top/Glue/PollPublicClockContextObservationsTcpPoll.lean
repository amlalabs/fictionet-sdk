import StackProofs.Top.Glue.PollReceiveUpperEffects
import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicMixedLifecycleTableInv
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.PollRankLower
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Effect.Time.MaxInstantMs
import TcpLayer.Top.Calls.NumbersFrom
import TcpLayer.Top.Calls.OverBack
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Wake.NeverCalls

/-! # The TCP half of the socket set through a poll, up to egress

`TcpSocketsPolled` is what every phase of a poll keeps: the number of named
sockets, the tags and states of the entries, on lawful storage who
holds every row of the host and the start of its receive ring (`RunsKept`) and that each number it chooses is the
clock's from that time on (`NumbersFrom`), a resting host while no socket is named and no arrival
marked the layer pending, and a table clock at the time the stack's clock reads. No
phase takes the marks `pending` and `touched` back, and one that marks nothing ends no
connection. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines (callTime)
open Machines.Storage StackEffect.StorageSliceVec
open TcpLayerTopInv (TcpStorageLaws)
open TcpLayerTopJoin (RunsKept)
open TcpTop (Counted NumbersFrom OverBack TcpHostSound)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

section

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

variable {tcp : sockets.TcpMemory TM TE B G C O}
local notation "tcpWake" =>
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake tcp.fictionet_layer_tcpmemoryMemoryInst

variable (tcp) in
/-- What a phase of a poll keeps of the TCP sockets, with the stack's clock at `reads`. -/
structure TcpSocketsPolled (reads : U64) (before after : TcpSocks) : Prop where
  count : after.count = before.count
  entries : TcpEntriesMetaEq tcp before after
  numbers : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst →
    RunsKept tcp.fictionet_layer_tcpmemoryMemoryInst before.host after.host
  chosen : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst →
    Counted tcp.fictionet_layer_tcpmemoryMemoryInst before.host →
      NumbersFrom tcp.fictionet_layer_tcpmemoryMemoryInst (callTime reads) before.host after.host
  pending : after.pending = false → before.pending = false
  rest : before.count = 0#usize → after.pending = false →
    TcpHostSound tcp.fictionet_layer_tcpmemoryMemoryInst before.host ∧ tcpWake before.host = ok core.num.U64.MAX →
      TcpHostSound tcp.fictionet_layer_tcpmemoryMemoryInst after.host ∧ tcpWake after.host = ok core.num.U64.MAX
  clock : before.now = reads → after.now = reads
  untouched : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst → after.touched = false →
    before.touched = false ∧ OverBack tcp.fictionet_layer_tcpmemoryMemoryInst before.host after.host

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {reads : U64}

theorem TcpSocketsPolled.refl (ts : TcpSocks) : TcpSocketsPolled tcp reads ts ts :=
  ⟨rfl, .refl tcp ts, fun _ => .refl _, fun _ _ => .refl _, id, fun _ _ => id, id, fun _ same => ⟨same, .refl _⟩⟩

theorem TcpSocketsPolled.of_eq {before after : TcpSocks} (same : after = before) :
    TcpSocketsPolled tcp reads before after := by
  subst same; exact .refl _

theorem TcpSocketsPolled.trans {a b c : TcpSocks} (first : TcpSocketsPolled tcp reads a b)
    (second : TcpSocketsPolled tcp reads b c) : TcpSocketsPolled tcp reads a c := by
  refine ⟨second.count.trans first.count, first.entries.trans second.entries,
    fun laws => (first.numbers laws).trans (second.numbers laws),
    fun laws counted => have early := first.chosen laws counted; early.trans (second.chosen laws (early.counted counted)),
    fun quiet => first.pending (second.pending quiet),
    fun none quiet idle => second.rest (first.count.trans none) quiet (first.rest none (second.pending quiet) idle),
    fun at_ => second.clock (first.clock at_), fun laws same => ?_⟩
  obtain ⟨same, late⟩ := second.untouched laws same
  obtain ⟨same, early⟩ := first.untouched laws same
  exact ⟨same, early.trans late⟩

/-- A change of the host and of the marks alone. -/
theorem TcpSocketsPolled.of_host {before after : TcpSocks} (count : after.count = before.count)
    (entries : after.entries = before.entries) (pending : after.pending = before.pending)
    (numbers : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst →
      RunsKept tcp.fictionet_layer_tcpmemoryMemoryInst before.host after.host)
    (chosen : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst →
      Counted tcp.fictionet_layer_tcpmemoryMemoryInst before.host →
        NumbersFrom tcp.fictionet_layer_tcpmemoryMemoryInst (callTime reads) before.host after.host)
    (clock : before.now = reads → after.now = reads)
    (rest : TcpHostSound tcp.fictionet_layer_tcpmemoryMemoryInst before.host ∧ tcpWake before.host = ok core.num.U64.MAX →
      TcpHostSound tcp.fictionet_layer_tcpmemoryMemoryInst after.host ∧ tcpWake after.host = ok core.num.U64.MAX)
    (untouched : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst → after.touched = false →
      before.touched = false ∧ OverBack tcp.fictionet_layer_tcpmemoryMemoryInst before.host after.host) :
    TcpSocketsPolled tcp reads before after :=
  ⟨count, fun es read => ⟨es, entries ▸ read, rfl, fun _ _ _ h1 h2 => by
    cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩,
    numbers, chosen, fun quiet => pending ▸ quiet, fun _ _ => rest, clock, untouched⟩

/-- What a phase that marks the table does, seen from the same table marked. -/
theorem TcpSocketsPolled.of_touched {before after : TcpSocks}
    (step : TcpSocketsPolled tcp reads before { after with touched := true }) :
    TcpSocketsPolled tcp reads { before with touched := true } { after with touched := true } :=
  { step with untouched := fun _ same => nomatch same }

/-- A call of the poll is made no earlier than the poll's time. -/
theorem callTime_mono {early late : U64} (le : early.val ≤ late.val) : callTime early ≤ callTime late :=
  min_le_min_right _ le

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
    TcpSocketsPolled tcp reads ss.tcp after.tcp := by
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  obtain ⟨host, cleared, run⟩ := Library.bind_ok_inv run
  pop run
  cases Library.ok_inj run
  exact .of_host rfl rfl rfl (.of_unblocked · cleared) (.of_unblocked · · cleared) id (TcpTop.never_wakes_unblocked tcpRows · cleared)
    fun _ same => nomatch same

theorem sync_sockets_slow_tcp_polled {s : ifaceOn! lm im} {ss after : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s ss = ok after) :
    TcpSocketsPolled tcp reads ss.tcp after.tcp := by
  obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.1 run
  exact (TcpSocketsPolled.of_host (before := ss.tcp)
    (after := { ss.tcp with host := { ss.tcp.host with device_mtu := s.cx.device_ip_mtu } }) rfl rfl rfl
    (fun _ => .of_device_mtu rfl) (fun _ _ => .of_rows rfl) id
    (TcpTop.never_wakes_set_device_mtu tcpRows · rfl) fun _ same => ⟨same, .of_device_mtu rfl⟩).trans
      (unblocked_cold_tcp_polled tcpRows sync.unblocked)

theorem prepare_sockets_bootstrap_tcp_polled {s : ifaceOn! lm im} {ss next : Socks} {active : Bool}
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap lm.mem im.mem tcp udp s ss = ok (active, next)) :
    TcpSocketsPolled tcp reads ss.tcp next.tcp := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at ran
  simp only [StackEffect.config_gen_eq] at ran
  rw [Std.bind_ok] at ran
  obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨mid, synced, ran⟩ := Library.bind_ok_inv ran
  have step : TcpSocketsPolled tcp reads ss.tcp mid.tcp := by
    cases needs with
    | false => cases Library.ok_inj synced; exact .refl _
    | true => exact sync_sockets_slow_tcp_polled tcpRows synced
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at ran
  pop ran; pop ran
  cases (Library.ok_pair_inj ran).2
  exact step

omit tcpRows in
/-- An arrival for TCP marks the layer pending when no socket is named. -/
theorem socket_arrive_tcp_polled {ss after : Socks} {tick : U64} {record answer} (at_ : reads.val ≤ tick.val)
    (run : (socketUpper tcp udp).arrive ss tick record = ok (answer, after)) :
    TcpSocketsPolled tcp reads ss.tcp after.tcp := by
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
    obtain ⟨⟨a, host⟩, arrives, run⟩ := Library.bind_ok_inv run
    have marked : ss.tcp.count = 0#usize → pending = true := by
      intro none
      simp only [none, ↓reduceIte] at mark
      exact (Library.ok_inj mark).symm
    have kept : pending = false → ss.tcp.pending = false := by
      rintro rfl
      split at mark
      · cases Library.ok_inj mark
      · exact Library.ok_inj mark
    have shape : after.tcp.count = ss.tcp.count ∧ after.tcp.entries = ss.tcp.entries ∧ after.tcp.pending = pending ∧
        after.tcp.host = host ∧ after.tcp.now = ss.tcp.now ∧ after.tcp.touched = true := by
      cases a <;> (cases (Library.ok_pair_inj run).2; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    refine ⟨shape.1, fun es read => ⟨es, shape.2.1 ▸ read, rfl, fun _ _ _ h1 h2 => by
      cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩,
      fun laws => shape.2.2.2.1 ▸ .of_arrive laws arrives,
      fun laws _ => shape.2.2.2.1 ▸ .of_arrive laws (callTime_mono at_) arrives, fun quiet => kept (shape.2.2.1 ▸ quiet),
      fun none quiet => ?_, shape.2.2.2.2.1.trans, fun _ same => by rw [shape.2.2.2.2.2] at same; cases same⟩
    rw [shape.2.2.1, marked none] at quiet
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
    TcpSocketsPolled tcp reads ss.tcp after.tcp :=
  unblocked_cold_tcp_polled tcpRows run

theorem socket_learned_tcp_polled {ss after : Socks} {lesson}
    (run : (socketUpper tcp udp).too_big_taken ss = ok (lesson, after)) :
    TcpSocketsPolled tcp reads ss.tcp after.tcp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp ss = ok (lesson, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
  obtain ⟨⟨first, host⟩, learned, run⟩ := Library.bind_ok_inv run
  have step : TcpSocketsPolled tcp reads ss.tcp { ss.tcp with host } :=
    .of_host rfl rfl rfl (fun _ => .of_learned learned) (fun _ _ => .of_learned learned) id (TcpTop.never_wakes_learned tcpRows · learned) fun _ same =>
      ⟨same, .of_learned learned⟩
  cases first with
  | some => cases (Library.ok_pair_inj run).2; exact step
  | none =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2; exact step

/-- Whatever the sockets hear of a packet. -/
theorem socket_heard_tcp_polled {ss after : Socks} {tick : U64} (at_ : reads.val ≤ tick.val)
    (run : ReceiveUpperRun (socketUpper tcp udp) tick ss after) :
    TcpSocketsPolled tcp reads ss.tcp after.tcp := by
  induction run with
  | same => exact .refl _
  | unblock run => exact socket_unblocked_tcp_polled tcpRows run
  | arrive run => exact socket_arrive_tcp_polled at_ run
  | learn run => exact socket_learned_tcp_polled tcpRows run
  | trans _ _ first next => exact first.trans next

theorem socket_failed_v6_tcp_polled {ss after : Socks} {now : U64} {hop : U128}
    (run : (socketUpper tcp udp).failed_v6 ss now hop = ok after) :
    TcpSocketsPolled tcp reads ss.tcp after.tcp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp ss now hop = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 sockets.upper.SocketSet.report_failed_v6 at run
  obtain ⟨host, failed, run⟩ := Library.bind_ok_inv run
  pop run
  obtain ⟨out, _, run⟩ := Library.bind_ok_inv run
  have shape : after.tcp = { ss.tcp with host } := by
    rcases out with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    exact congrArg sockets.SocketSet.tcp (Library.ok_inj run).symm
  rw [shape]
  exact .of_host rfl rfl rfl (fun laws => .of_failed laws (now := now) failed)
    (fun laws _ => .of_failed laws (now := now) failed) id
    (TcpTop.never_wakes_failed_v6 tcpRows · failed) fun laws same => ⟨same, .of_failed laws (now := now) failed⟩

end

end StackGlue.Poll
