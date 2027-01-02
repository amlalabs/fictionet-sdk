import TcpLayer.Top.CallForm.ClosedQueue
import TcpLayer.Top.CallForm.TopRel

/-! # The log of a host whose rows are all closed, one event on

Such a host logs on its own a clock tick, or a reply that leaves the queue. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec.HostCalls
open TcpLayerTopInv (ChosenReply)

set_option autoImplicit false

namespace TcpLayerTop

/-- The events such a host logs on its own at `t`. -/
inductive OwnEvent (t : Nat) : CallsEv Msg → Prop
  | tick : OwnEvent t (.clockTick t)
  | sent (a : TcpProtoSpec.HostForm.Arriving) (diffserv : Nat) (seg : TcpProtoSpec.Segment)
      (octets : TcpProtoSpec.Bytes) : OwnEvent t (.sendReply t a diffserv seg octets)
  | unsent (a : TcpProtoSpec.HostForm.Arriving) (diffserv : Nat) (seg : TcpProtoSpec.Segment)
      (octets : TcpProtoSpec.Bytes) (reason : IpRefusal) :
      OwnEvent t (.unsentReply t a diffserv seg octets reason)
  | dropped : OwnEvent t (.droppedReply t)

variable {M Bf Rn Rw Ow Secret : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst}
  {cfgOf : Secret → TcpProtoSpec.HostForm.NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : TcpProtoSpec.EndpointConfig}
  {cap : Nat} {n : Usize} {s₀ s s' : Tcp M Bf Rn Rw Ow} {rowsOk : Rw → Prop}
  {q left : List QueuedReply} {l : List (CallsEv Msg)} {e : CallsEv Msg} {now : U64}
  {h xs : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Empty Empty Nr)}

theorem OwnEvent.at_ {t : Nat} (own : OwnEvent t e) :
    (form Msg cfgOf secret tolPpm cfg).At t [e] := by
  intro _ here _ time
  obtain rfl := List.mem_singleton.mp here
  cases own <;> cases time <;> rfl

theorem ClosedHost.recoverable
    (host : ClosedHost mem lw cap n s₀ (form Msg cfgOf secret tolPpm cfg) tcpReadingN rowsOk q s l h)
    (t : Nat) : (form Msg cfgOf secret tolPpm cfg).Recoverable l t :=
  topRel_recoverable cfgOf secret tolPpm cfg host.noConn host.owed host.pending host.ordered
    (.of_kept host.kept) t

/-- With no reply owed nothing is left to do. -/
theorem ClosedHost.finished
    (host : ClosedHost mem lw cap n s₀ (form Msg cfgOf secret tolPpm cfg) tcpReadingN rowsOk [] s l h) :
    (form Msg cfgOf secret tolPpm cfg).Finished l := by
  obtain ⟨cs, reads, -⟩ := hostFinished_of_noConn cfgOf secret tolPpm cfg host.noConn host.ordered
  have names := names_nil_of_noConn host.noConn
  have refusals : RefusalRules cfgOf secret tolPpm cfg l := .of_kept host.kept
  exact ⟨⟨cs, reads, refusals.runs host.noConn cs, fun _ named => by simp [names] at named, fun _ named => by simp [names] at named⟩,
    host.owed, host.pending, host.ordered,
    unmatchedIcmp_of_noConn host.noConn, hostThrottle_of_noConn host.noConn, refusals.2⟩

/-- A call that logs one event of its own steps the relation when the host's queue follows the
log's. -/
theorem ClosedHost.step
    (host : ClosedHost mem lw cap n s₀ (form Msg cfgOf secret tolPpm cfg) tcpReadingN rowsOk q s l h)
    (own : OwnEvent ((form Msg cfgOf secret tolPpm cfg).clock l now) e)
    (owed : owedStep { replies := q, aborts := [] } e = some { replies := left, aborts := [] })
    (quiet : tookBelow tcpReadingN h xs = e.below ∧ tookAbove tcpReadingN h xs = [] ∧ ups xs = [])
    (down : List.Forall₂ (tcpReadingN).down (downs xs) e.down)
    (rows : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s'.rows)
    (rowsHold : rowsOk s'.rows) (reports : s'.reports_owed = false) (putOff : OwedPutOff s')
    (queue : QueueMatch lw cap s' left) (clock : s'.clock.val ≤ max (callTime now) s.clock.val) :
    ClosedHost mem lw cap n s₀ (form Msg cfgOf secret tolPpm cfg) tcpReadingN rowsOk left s'
      (l ++ [e]) (h ++ xs) := by
  have time : e.time = some ((form Msg cfgOf secret tolPpm cfg).clock l now) := by cases own <;> rfl
  have owed' : owedState (l ++ [e]) = some { replies := left, aborts := [] } := by
    have before := host.owed
    unfold owedState at before ⊢
    rw [owedFrom_append, before]
    simp [owedFrom, owed]
  have pending : pendingReports (l ++ [e]) = some [] := by
    have before := host.pending
    unfold pendingReports at before ⊢
    rw [pendingReportsFrom_append, before]
    cases own <;> rfl
  have noConn : HostNoConnOk (toHostLog (l ++ [e])) := by
    rw [toHostLog_append]
    cases own <;> simpa [toHostLog] using host.noConn
  have ordered := nonDecreasing_snoc cfgOf secret tolPpm cfg host.ordered time (Nat.le_max_right _ _)
  have refusals := (RefusalRules.of_kept host.kept).append (d := [e])
    (by cases own <;> size_quiet) (by cases own <;> call_quiet)
  obtain ⟨below, above, up⟩ := quiet
  exact
    { rows, reports, putOff, queue, owed := owed', pending, ordered, noConn, rowsHold
      clock := TcpLayerTopClock.clock_step _ host.clock clock time
      kept := kept_step cfgOf secret tolPpm cfg host.kept
        (topRel_allowed cfgOf secret tolPpm cfg noConn owed' pending ordered refusals)
        (by simpa using below.symm) (by rw [above]; cases own <;> rfl)
        (by rw [up]; cases own <;> exact .nil) (by simpa using down) }

/-- `s'` is `s` after the chosen reply left it: only the queue, whose turn it is and what was prepared differ. -/
def ReplyLeft (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst) (s s' : Tcp M Bf Rn Rw Ow) : Prop :=
  ∃ owed start len, TcpEffect.OwedTaken lw s owed start len ∧
    s' = { s with owed := owed, owed_start := start, owed_len := len, reply_last := true, prepared := .Nothing }

/-- A reply that left the queue is one event of the log. -/
theorem ClosedHost.replyLeft
    (host : ClosedHost mem lw cap n s₀ (form Msg cfgOf secret tolPpm cfg) tcpReadingN rowsOk q s l h)
    (below : (TcpEffect.chosenOwed s).val < s.owed_len.val) (gone : ReplyLeft lw s s')
    (own : OwnEvent ((form Msg cfgOf secret tolPpm cfg).clock l now) e)
    (owed : owedStep { replies := q, aborts := [] } e =
      some { replies := q.eraseIdx (TcpEffect.chosenOwed s).val, aborts := [] })
    (quiet : tookBelow tcpReadingN h xs = e.below ∧ tookAbove tcpReadingN h xs = [] ∧ ups xs = [])
    (down : List.Forall₂ (tcpReadingN).down (downs xs) e.down) :
    topRel mem lw cap n s₀ (form Msg cfgOf secret tolPpm cfg) tcpReadingN rowsOk s'
      (l ++ [e]) (h ++ xs) := by
  obtain ⟨_, _, len, taken, rfl⟩ := gone
  refine ⟨_, host.step own owed quiet down host.rows host.rowsHold host.reports
    (host.putOff.imp id fun ⟨mask, _, early⟩ => ⟨mask, ?_, early⟩)
    ((host.queue.taken below taken).frame rfl rfl rfl) (Nat.le_max_right _ _)⟩
  have later := TcpEffect.chosenOwed_pos (s := s)
    (by rw [mask, DEFERRED_OWED_eq]; decide)
  have := taken.fewer
  dsimp only
  omega

end TcpLayerTop
