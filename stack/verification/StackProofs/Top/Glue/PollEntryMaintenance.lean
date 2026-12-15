import StackProofs.Top.Glue.PollEntryLiveDrain
import StackProofs.Top.Glue.PollEntryLiveArrive
import StackProofs.Top.Glue.PollEntryTcpReports
import StackProofs.Top.Glue.PollEntrySync

/-! Native socket maintenance combines the optional link drain with TCP
report delivery and either a skipped or a complete UDP pull. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P D A : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P D A}
  {ss after : sockets.SocketSet TM UM TE B G C O UE U P D A}
  (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
  (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
  (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)

local notation "upperOps" => socketUpper tcp udp
local notation "Layers" => Joined R MB TM UM B G C O U P D A

local notation "mem" => udp.fictionet_layer_udpmemoryMemoryInst

include udpRows entries in
/-- Native maintenance carries the UDP queue facts through reports and size refresh even
if the TCP cache represents a deferred transport. -/
theorem PrefixUdp.maintenance_ready {s : iface.InterfaceOf R MB} {out : Stack R MB} {changed}
    (live : PrefixUdp mem ss.udp.count ss.udp.udp)
    (run : Stack.poll_maintenance_now upperOps s.stack ss = ok (changed, out, after)) :
    PrefixUdp mem after.udp.count after.udp.udp := by
  rw [poll_maintenance_now_eq] at run
  obtain ⟨⟨lower, middle⟩, branch, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, pull, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  have eq := Library.ok_inj run
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  have ready : PrefixUdp mem middle.udp.count middle.udp.udp := by
    split at branch
    · exact PrefixUdp.drain_link_ready udpRows entries live branch
    · cases (Library.ok_pair_inj branch).2
      exact live
  unfold sockets.upper.SocketSet.pull_transports at pull
  obtain ⟨_, _, pull⟩ := Library.bind_ok_inv pull
  obtain ⟨_, _, pull⟩ := Library.bind_ok_inv pull
  obtain ⟨quiet, _, pull⟩ := Library.bind_ok_inv pull
  cases quiet with
  | true =>
    cases Library.ok_inj pull
    exact ready
  | false =>
    obtain ⟨_, pulled, pull⟩ := Library.bind_ok_inv pull
    cases Library.ok_inj pull
    exact ready.pull_all_ready udpRows pulled

include udpRows entries in
/-- The native pull phase carries UDP readiness through an optional configuration refresh. -/
theorem PrefixUdp.pull_phase_ready {s s' : iface.InterfaceOf R MB} {udpEmpty : Bool}
    (live : PrefixUdp mem ss.udp.count ss.udp.udp)
    (run : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, s', after)) :
    PrefixUdp mem after.udp.count after.udp.udp := by
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, middle⟩, maintained, _⟩ := Library.bind_ok_inv native
  have ready := PrefixUdp.maintenance_ready udpRows entries (s := s) live maintained
  rw [pull_phase_eq tcp udp s ss maintained] at run
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, _, rfl⟩ := run
    exact ready
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needs, _, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      exact ready
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨_, synced, run⟩ := Library.bind_ok_inv run
      have result := Library.ok_inj run
      simp only [Prod.mk.injEq] at result
      obtain ⟨_, _, rfl⟩ := result
      obtain ⟨kept, count, _, _, _, _, _, _⟩ := sync_socket_fields udpRows ready synced
      exact count.symm ▸ kept

include tcpRows udpRows

theorem PrefixSockets.pull {now}
    (live : PrefixSockets tcp udp now ss)
    (run : sockets.upper.SocketSet.pull_transports tcp udp ss now = ok after) :
    PrefixSockets tcp udp now after := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨b, ts⟩, reports, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts', marked, run⟩ := Library.bind_ok_inv run
  obtain ⟨quiet, _, run⟩ := Library.bind_ok_inv run
  have cache : ∀ tick : U64, now.val ≤ tick.val → tick ≤ facade.MAX_INSTANT_MS →
      TcpDueCacheOk tcp ts' tick := by
    intro tick later legal
    have kept := tcp_pull_reports_cache tcp tcpRows (live.cache tick later legal) later reports
    split at marked <;> (cases Library.ok_inj marked; exact kept)
  cases quiet with
  | true =>
    cases Library.ok_inj run
    exact ⟨cache, live.ready⟩
  | false =>
    obtain ⟨_, pull, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨cache, PrefixUdp.pull_all_ready udpRows live.ready pull⟩

include entries

theorem PrefixSockets.maintenance {s : iface.InterfaceOf R MB} {out : Stack R MB} {changed}
    (live : PrefixSockets tcp udp s.stack.last_now ss)
    (run : Stack.poll_maintenance_now upperOps s.stack ss = ok (changed, out, after))
    (clock : out.last_now = s.stack.last_now) :
    PrefixSockets tcp udp out.last_now after := by
  rw [poll_maintenance_now_eq] at run
  obtain ⟨⟨lower, middle⟩, branch, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, pull, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, sync, run⟩ := Library.bind_ok_inv run
  have eq := Library.ok_inj run
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  have same := (sync6_related { s with stack := lower } middle sync
    (control := ⟨.First, .Nothing, .Nothing⟩) rfl).2.2.2.1
  rw [same]
  apply PrefixSockets.pull tcpRows udpRows _ pull
  rw [← same, clock]
  split at branch
  · exact PrefixSockets.drain udpRows entries live branch
  · cases (Library.ok_pair_inj branch).2
    exact live

/-- The reach and time fields are the conclusions already obtained when
the prefix replays maintenance into the joined history. -/
theorem PrefixLive.maintenance {layers : Layers → Prop} {s : iface.InterfaceOf R MB}
    {out : Stack R MB} {changed control joined}
    (live : PrefixLive tcp udp layers s ss control joined)
    (run : Stack.poll_maintenance_now upperOps s.stack ss = ok (changed, out, after))
    (reached : layers (joinedView { s with stack := out } after control))
    (clock : out.last_now = s.stack.last_now) :
    PrefixLive tcp udp layers { s with stack := out } after control
      (joinedView { s with stack := out } after control) := by
  have before : PrefixSockets tcp udp s.stack.last_now ss :=
    ⟨live.cache, live.udpCount, live.udpNoNamed⟩
  have result := PrefixSockets.maintenance tcpRows udpRows entries (s := s) before run clock
  exact ⟨rfl, reached, result.cache, result.ready.readable, result.ready.empty⟩

omit tcpRows udpRows entries in
private theorem PrefixLive.replayed {layers : Layers → Prop}
    {s out : iface.InterfaceOf R MB} {control joined}
    (live : PrefixLive tcp udp layers s ss control joined)
    (reached : layers (joinedView out ss control))
    (clock : out.stack.last_now = s.stack.last_now) :
    PrefixLive tcp udp layers out ss control (joinedView out ss control) := by
  refine ⟨rfl, reached, ?_, live.udpCount, live.udpNoNamed⟩
  intro tick later
  exact live.cache tick (by rwa [clock] at later)

/-- The common entry invariant supplies all scheduling and bookkeeping
fields for both ordinary polls and polls acquiring an IPv4 address. -/
theorem PrefixLive.of_operations {Q X : Type} {api : Api Layers Q X} {initial : Layers}
    (replay : PrefixReplay tcp udp api initial)
    (operations : PrefixOperations tcp udp api initial
      (PrefixLive tcp udp (PollReach tcp udp api initial))) :
    PrefixConfigBridge tcp udp api initial (PrefixLive tcp udp (PollReach tcp udp api initial)) :=
  PrefixLive.bridge {
    toPrefixReplay := replay
    routesApplied := fun s out set ctrl joined prior rel live run => by
      obtain ⟨reach, medium⟩ := operations.routesApplied s out set ctrl joined prior rel live run
      obtain ⟨_, _, applied, _⟩ := routes_due_related s set run rel
      exact ⟨reach, medium, live.replayed reach (applied rfl).2.1⟩
    syncSocketsSlow := fun s set out ctrl joined prior rel live run => by
      have reach := operations.syncSocketsSlow s set out ctrl joined prior rel live run
      exact ⟨reach, PrefixLive.sync udpRows live run reach⟩
    setAcquiring4 := fun s out set active ctrl joined prior rel live run => by
      have reach := operations.setAcquiring4 s out set active ctrl joined prior rel live run
      obtain ⟨write, _⟩ := set_acquiring4_related s set active rel
      cases Library.ok_inj (run.symm.trans write)
      exact ⟨reach, live.replayed reach rfl⟩
    udpEntriesLaw := entries
    liveArrive := fun _ _ _ _ _ _ _ _ _ _ live run step related =>
      PrefixLive.arrive udpRows entries live run step related
    liveMaint := fun _ _ _ _ _ _ _ _ live run reached clock =>
      PrefixLive.maintenance tcpRows udpRows entries live run reached clock
  }

#print axioms PrefixLive.of_operations
#print axioms PrefixSockets.pull
#print axioms PrefixSockets.maintenance
#print axioms PrefixUdp.maintenance_ready
#print axioms PrefixUdp.pull_phase_ready
#print axioms PrefixLive.maintenance

end StackGlue.Poll
