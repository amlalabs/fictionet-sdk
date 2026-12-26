import StackProofs.Top.Glue.PollCachedGuards
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollHistoryAssemblyCore

/-! Receipts for the native egress actions between transport turns. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage
open StackDriven.Prepare (networkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private abbrev EgressRelated (point : Point) :=
  RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined

/-- The quiet branch has both eligibility checks false. A skipped check
records its cache flag, while a performed check records its actual result. -/
theorem egress_quiet_guards {ready : State} {udpEmpty tcpIdle due waits : Bool}
    (eligibility : EgressEligibility tcp udp ready udpEmpty tcpIdle due waits)
    (quiet : (due || waits) = false) :
    (tcpIdle = true ∨ ready.ifaceState.stack.last_now < ready.sockets.tcp.due_at) ∧
    (udpEmpty = true ∨ ready.sockets.udp.udp.send_error.isSome = true ∨
      sockets.udp.UdpSockets.waiting udp ready.sockets.udp = ok false) := by
  have dueFalse : due = false := by cases due <;> simp_all only [Bool.true_or, Bool.true_eq_false]
  have waitsFalse : waits = false := by simpa only [dueFalse, Bool.false_or] using quiet
  constructor
  · cases tcpIdle with
    | true => exact .inl rfl
    | false =>
      have dueRun := eligibility.tcpDue
      simp only [Bool.false_eq_true, ↓reduceIte, dueFalse, sockets.tcp.TcpSockets.egress_due,
        ok.injEq, decide_eq_false_iff_not, not_le] at dueRun
      exact .inr dueRun
  · cases udpEmpty with
    | true => exact .inl rfl
    | false =>
      cases hErr : ready.sockets.udp.udp.send_error with
      | some _ => exact .inr (.inl (by simp only [Option.isSome_some]))
      | none =>
        have waitingRun := eligibility.udpWaiting
        simp only [Bool.false_eq_true, ↓reduceIte, waitsFalse, hErr, core.option.Option.is_none,
          Option.isNone_none] at waitingRun
        exact .inr (.inr waitingRun)

/-- Close a quiet round after an idle lower step by completing the joined
prepare. The UDP prepare's empty reservation is already in the native state. -/
theorem egress_quiet_after_lower_idle {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {pre post : Point}
    (rowsLaw : RowsLawful rowOps)
    (reached : PollReach tcp udp api initial pre.joined)
    (idle : LowerCall driver now Tcp Udp pre .Nothing none post)
    (socketsEq : post.concrete.sockets = pre.concrete.sockets)
    (preRelated : EgressRelated (tcp := tcp) pre)
    (postRelated : EgressRelated (tcp := tcp) post)
    (tcpReservation : pre.concrete.sockets.tcp.host.prepared = .Nothing)
    (tcpQuiet : TcpQuietReason Tcp pre.concrete.sockets.tcp.host pre.concrete.ifaceState.stack.last_now)
    (udpIdle : (udpLayer Udp).prepare pre.concrete.sockets.udp.udp pre.concrete.ifaceState.stack.last_now =
      ok (none, pre.concrete.sockets.udp.udp)) :
    ∃ joined,
      PollReach tcp udp api initial joined ∧
      RelatedByRows rowOps post.concrete.ifaceState post.concrete.sockets
        { pre.control with networkPending := post.control.networkPending, transportPending := .Nothing }
        joined := by
  cases idle with
  | idle _ prepared upper _ _ =>
    have nextLower := congrArg (fun state : Layers => state.lower) postRelated.2
    rw [nextLower] at prepared
    have turn := congrArg (fun pair => pair.turn) upper
    rw [congrArg (fun state : Layers => state.upper.turn) postRelated.2,
      congrArg (fun state : Layers => state.upper.turn) preRelated.2] at turn
    obtain ⟨joined, prepare, kept⟩ := prepare_after_quiet_tcp rowsLaw preRelated
      prepared turn tcpReservation tcpQuiet udpIdle
    refine ⟨joined, Reach.prepare reached prepare, ?_⟩
    rw [socketsEq]
    cases pre
    exact kept

#print axioms egress_quiet_guards
#print axioms egress_quiet_after_lower_idle

end StackGlue.Poll
