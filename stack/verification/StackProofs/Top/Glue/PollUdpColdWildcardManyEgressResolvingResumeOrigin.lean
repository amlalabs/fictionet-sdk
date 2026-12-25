import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingResumeCalls
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingTable

/-! # Where a report or a lookup token of the egress loop came from

A report of the loop was handed up by one of its native calls. A wildcard that
waits for a token at the end either waited for it through every call, or started
to at one of them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Seen" => ColdWildcardResolvingSeen R MB D TM UM TE UE B G C O U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {ready turnReady : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Prop}
variable {Round : Bool → EgressState R MB D TM UM TE UE B G C O U P Rows Addr → Bool → ColdWildcardResolvingHistory →
  EgressAdvance (EgressState R MB D TM UM TE UE B G C O U P Rows Addr) → ColdWildcardResolvingHistory → List Ab → Prop}
variable {Pull : EgressState R MB D TM UM TE UE B G C O U P Rows Addr → ColdWildcardResolvingHistory →
  sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → ColdWildcardResolvingHistory → List Ab → Prop}

/-- `occ` is the first entry of its row and waits for the lookup `hop`. -/
def ColdWildcardResolvingHistory.WaitsFor (history : ColdWildcardResolvingHistory)
    (occ : ColdWildcardOccurrence) (hop : U64) : Prop :=
  history.lookups occ.slot = .resolving hop ∧ ∃ t ∈ history.base.tracked, t.occ = occ ∧ t.pos = 0

/-- The token is the one in the native row. -/
theorem ColdWildcardResolvingHistory.At.native_token {history : ColdWildcardResolvingHistory} {set : Sockets}
    {occ : ColdWildcardOccurrence} {hop : U64}
    (at_ : history.At udp c₀ facts₀ n set) (waits : history.WaitsFor occ hop) :
    ∃ sock, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      set.udp.udp.rows occ.slot = ok (some sock) ∧ sock.wait_v6 = .Resolving hop := by
  obtain ⟨look, t, tracked, rfl, _⟩ := waits
  obtain ⟨_, _, _, _, state⟩ := at_
  obtain ⟨_, sock, row⟩ := state.body.present t tracked
  have wait := state.body.waiting (by rw [look]; intro h; cases h) row
  rw [look] at wait
  exact ⟨sock, row, wait⟩

/-- Every report came from a round after which the scheduler went on or stopped,
or from a pull before a resume. A lower drain and the wait of held text report
nothing. -/
theorem ColdWildcardResolvingCalls.report_from {a b : EgressLoopAt} {s out : State} {h h' : ColdWildcardResolvingHistory}
    {calls : List Seen} {report : Ab}
    (run : ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
      a s h calls b out h') (handed : report ∈ calls.flatMap (·.reports)) :
    ∃ seen ∈ calls, report ∈ seen.reports ∧
      ((∃ before result, seen.place = .turns before ∧
          egressRound isIp udpEmpty tcpIdle driver now tcp udp seen.start before = ok result ∧
          Round tcpIdle seen.start before seen.history result seen.final seen.reports) ∨
        (seen.place = .pull ∧ udpPulled udp seen.start = ok seen.out.sockets ∧
          Pull seen.start seen.history seen.out.sockets seen.final seen.reports)) := by
  obtain ⟨seen, member, handed⟩ := List.mem_flatMap.mp handed
  refine ⟨seen, member, handed, ?_⟩
  cases (run.each seen member).1 with
  | drain | full | textWaits => cases handed
  | next run round => exact .inl ⟨_, _, rfl, run, round⟩
  | stop run round => exact .inl ⟨_, _, rfl, run, round⟩
  | pull run pull => exact .inr ⟨rfl, run, pull⟩

/-- A token at the end was there all along, or one call started the wait and
every later call kept it. -/
theorem ColdWildcardResolvingCalls.token_from {a b : EgressLoopAt} {s out : State} {h h' : ColdWildcardResolvingHistory}
    {calls : List Seen} {occ : ColdWildcardOccurrence} {hop : U64}
    (run : ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
      a s h calls b out h') (waits : h'.WaitsFor occ hop) :
    (h.WaitsFor occ hop ∧ ∀ seen ∈ calls, seen.final.WaitsFor occ hop) ∨
      ∃ earlier seen later, calls = earlier ++ seen :: later ∧ seen.place ≠ .ended ∧
        (∀ changed, seen.place ≠ .drain changed) ∧
        ¬ seen.history.WaitsFor occ hop ∧ seen.final.WaitsFor occ hop ∧ ∀ r ∈ later, r.final.WaitsFor occ hop := by
  induction run with
  | done => exact .inl ⟨waits, fun _ h => by cases h⟩
  | @step seen rest _ _ _ call _ _ ih =>
    obtain ⟨here, others⟩ | ⟨earlier, s, later, rfl, split⟩ := ih waits
    · by_cases old : seen.history.WaitsFor occ hop
      · exact .inl ⟨old, List.forall_mem_cons.mpr ⟨here, others⟩⟩
      · refine .inr ⟨[], seen, rest, rfl, ?_, ?_, old, here, others⟩
        · cases call <;> exact fun h => by cases h
        · cases call with
          | drain | full | textWaits => exact (old here).elim
          | next | stop | pull => exact fun _ h => by cases h
    · exact .inr ⟨seen :: earlier, s, later, rfl, split⟩

/-- A token at the start is still there after every call, or one call ended the
wait and every earlier call kept it. -/
theorem ColdWildcardResolvingCalls.token_to {a b : EgressLoopAt} {s out : State} {h h' : ColdWildcardResolvingHistory}
    {calls : List Seen} {occ : ColdWildcardOccurrence} {hop : U64}
    (run : ColdWildcardResolvingCalls driver now tcp udp isIp udpEmpty tcpIdle c₀ facts₀ n ready turnReady Round Pull
      a s h calls b out h') (waits : h.WaitsFor occ hop) :
    (h'.WaitsFor occ hop ∧ ∀ seen ∈ calls, seen.final.WaitsFor occ hop) ∨
      ∃ earlier seen later, calls = earlier ++ seen :: later ∧ seen.place ≠ .ended ∧
        (∀ changed, seen.place ≠ .drain changed) ∧
        (∀ r ∈ earlier, r.final.WaitsFor occ hop) ∧ seen.history.WaitsFor occ hop ∧ ¬ seen.final.WaitsFor occ hop := by
  induction run with
  | done => exact .inl ⟨waits, fun _ h => by cases h⟩
  | @step seen rest _ _ _ call _ _ ih =>
    by_cases here : seen.final.WaitsFor occ hop
    · obtain ⟨last, others⟩ | ⟨earlier, s, later, rfl, a, b, before, split⟩ := ih here
      · exact .inl ⟨last, List.forall_mem_cons.mpr ⟨here, others⟩⟩
      · exact .inr ⟨seen :: earlier, s, later, rfl, a, b, List.forall_mem_cons.mpr ⟨here, before⟩, split⟩
    · refine .inr ⟨[], seen, rest, rfl, ?_, ?_, (fun _ h => by cases h), waits, here⟩
      · cases call <;> exact fun h => by cases h
      · cases call with
        | drain | full | textWaits => exact (here waits).elim
        | next | stop | pull => exact fun _ h => by cases h

#print axioms ColdWildcardResolvingHistory.At.native_token
#print axioms ColdWildcardResolvingCalls.report_from
#print axioms ColdWildcardResolvingCalls.token_from
#print axioms ColdWildcardResolvingCalls.token_to

end StackGlue.Poll
