import UdpLayer.Effect.Arrive
import UdpLayer.Effect.Deferred
import UdpLayer.Effect.Emit
import UdpLayer.Effect.Prepare
import UdpLayer.Effect.Unblocked
import UdpLayer.Effect.Unsent
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.Lookup
import UdpLayer.Top.QueueFailedV6
import UdpLayer.Top.CheckSources
import UdpLayer.Top.PullWork
import UdpLayer.Top.RowsAged

/-! # The calls that queue nothing to send

Each ages UDP (`UdpAged`), from any table: the rows need their law, and a call that reads the queues need not know that
they read back. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp Machines.Storage
open UdpEffect UdpLayerSim UdpQueue
open Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal
  (prepare emit unsent deferred unblocked waiting_for_v6 failed_v6)

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {s s' : Udp X M P R AD} {now : U64}

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple

/-- The socket a report of `pull` is about. -/
def reportAt : Ab → Option Usize
  | .IpResult at_ _ => at_
  | .Unsent at_ _ _ => some at_
  | _ => none

theorem first_waits {i : Usize} {m : Meta} (first : Udp.first mem s i = ok (some m)) : UdpRowWaits mem s i := by
  cases (first_effect mem s i _).1 first with
  | socket read next => exact ⟨_, read, fun none_ => by simpa [none_] using at_some _ _ _ _ next⟩

variable (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
include rows

theorem take_aged {d answer} (run : TakeRun mem s d (answer, s')) : UdpAged mem s s' := by
  have queued {at_ d octets p port specific} (run : QueueArrivalRun mem s at_ d octets p port specific s') : UdpAged mem s s' := by
    cases run with
    | empty _ row => exact .of_rows (.write rows row .none)
    | queued _ row push => exact .of_rows (.write rows row (.some ⟨⟨rfl, rfl, rfl, .refl _⟩, id, .pushed push,
      fun metas payloads => match push with
        | .mk _ push => push_parts_sizes metas payloads _ (queue_push_parts_of_run push)⟩))
  cases run with
  | matched _ _ _ row => exact queued row
  | acquiring_branch _ took =>
    cases took with
    | matched _ _ _ row => cases row with | mk _ row => exact queued row
    | _ => exact .refl _
  | _ => exact .refl _

theorem arrive_aged {below up} (run : (UdpTakes mem).arrive s now below = ok (up, s')) : UdpAged mem s s' := by
  cases (arrive_effect mem s now below _).mp run with
  | transport took => exact take_aged rows took
  | error _ _ | probe_due => exact .same rfl

private theorem cleared_aged (run : Udp.clear_deferred mem s = ok s') : UdpAged mem s s' := by
  obtain ⟨_, is⟩ := clear_deferred_writes run
  have each := clear_deferred_each (rows_ok rows) run
  subst is
  exact .of_rows (each.mono fun _ _ is => by rw [is]; exact .of_tx (.refl _))

theorem unblocked_aged (run : unblocked mem s = ok s') : UdpAged mem s s' := by
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · obtain rfl := Library.ok_inj ((unblocked_quiet mem quiet).symm.trans run)
    exact .refl _
  · exact cleared_aged rows ((unblocked_held mem quiet).symm.trans run)

private theorem turn_aged {turn} (next : NextTurn mem s now turn s') : UdpAged mem s s' := by
  rcases retry_at_run next.retried with ⟨rfl, -⟩ | cleared
  · exact .refl _
  · exact cleared_aged rows cleared

/-- `prepare` ages UDP, and the datagram it offers is queued on the row it chose. -/
theorem prepare_aged {header} (run : prepare mem s now = ok (header, s')) :
    UdpAged mem s s' ∧ (header.isSome → UdpRowWaits mem s' s'.chosen) := by
  cases prepares_of_prepare mem run with
  | owed => exact ⟨.same rfl, nofun⟩
  | idle _ turn | empty _ turn | unfit _ turn => exact ⟨(turn_aged rows turn).trans (.same rfl), nofun⟩
  | ready _ turn first => exact ⟨(turn_aged rows turn).trans (.same rfl), fun _ => first_waits first⟩

theorem deferred_aged (run : deferred mem s now = ok s') : UdpAged mem s s' := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred at run
  rcases deferred_chosen_run mem run with ⟨_, _, _, -, row, one, rfl⟩ | rfl
  · refine .of_rows (.write rows row ?_)
    cases one with
    | empty => exact .none
    | socket more => exact .some (by rw [more.others]; exact .of_tx (.refl _))
  · exact .same rfl

theorem waiting_for_v6_aged {hop : U128} (run : waiting_for_v6 mem s hop = ok s') : UdpAged mem s s' := by
  rcases waiting_for_v6_run mem (rows_ok rows) run with rfl | ⟨_, _, _, row, marked, rfl⟩
  · exact .refl _
  · exact .of_rows (.write rows row (.some (.of_tx (.marked marked))))

private theorem refuse_aged {at_} (run : Udp.refuse mem s at_ = ok s') : UdpAged mem s s' := by
  cases (refuse_effect mem s at_ s').mp run with
  | absent row => exact .of_rows (.write rows row .none)
  | dropped row drop => exact .of_rows (.write rows row (.some (.of_tx (.removed drop))))

theorem emit_aged {out out'} (run : emit mem s now out = ok (s', out')) : UdpAged mem s s' := by
  obtain ⟨_, _, rfl, left_, _⟩ := emit_run mem run
  cases left_ with
  | @kept slot _ row _ => exact .of_rows (.write rows row (by cases slot <;> [exact .none; exact .some (.refl _)]))
  | sent row taken => exact .of_rows (.write rows row (.some (.of_tx (.removed taken))))

theorem unsent_rows_aged {why} (run : unsent mem s now why = ok s') : UdpRowsAged mem s.rows s'.rows := by
  obtain ⟨_, _, _, _, refused, _, rfl⟩ := (unsent_effect ..).1 run
  exact (refuse_aged (s := { s with chosen := core.num.Usize.MAX }) rows refused).rows

/-- The datagram refused was queued on the row chosen. -/
theorem unsent_aged {why} (waits : UdpRowWaits mem s s.chosen) (run : unsent mem s now why = ok s') : UdpAged mem s s' := by
  have aged := unsent_rows_aged rows run
  obtain ⟨_, _, _, _, _, _, rfl⟩ := (unsent_effect ..).1 run
  exact .owes aged waits

/-- The report slot is filled with the refusal of a datagram whose lookup failed. -/
private theorem refill_aged (run : Udp.queue_failed_v6 mem s = ok s') : UdpAged mem s s' := by
  rcases queue_failed_v6_run mem (rows_ok rows) run with rfl | ⟨at_, _, _, _, _, _, row, queued, removed, _, rfl⟩
  · exact .refl _
  · obtain ⟨_, _, access⟩ := (rows_ok rows).law.agree s.rows at_
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (access.row_mut.symm.trans row)
    exact .owes (.write rows row (.some (.of_tx (.removed removed)))) ⟨_, access.row, queued⟩

theorem failed_v6_aged {hop : U128} (run : failed_v6 mem s now hop = ok s') : UdpAged mem s s' := by
  obtain ⟨_, table, marks, run⟩ := failed_v6_run mem run
  have marked : UdpRowsAged mem s.rows table := failed_v6_each mem (rows_ok rows) .refl .trans
    (fun _ _ failed => by rw [failed.others]; exact .of_tx (.failed failed.marked)) marks
  exact (UdpAged.of_rows (b := { s with rows := table }) marked).trans (refill_aged rows run)

theorem check_sources_aged (run : Udp.check_sources mem s = ok s') : UdpAged mem s s' := by
  obtain ⟨_, _, rfl, each⟩ := check_sources_each (rows_ok rows) (E := UdpRowPolled mem) .refl .trans .checked run
  exact .of_rows each

/-- `pull` ages UDP, and reports nothing of an idle row. -/
theorem pull_aged {answer} (run : (UdpTakes mem).pull s now = ok (answer, s')) :
    UdpAged mem s s' ∧ ∀ up, answer = .Up up → ∀ i, UdpRowIdle mem s i → reportAt up ≠ some i := by
  cases pulls_of_pull mem run with
  | owed owes refill =>
    refine ⟨.trans (b := { s with send_error := none }) (.of_unowed (.refl _) nofun) (refill_aged rows refill), ?_⟩
    rintro _ ⟨⟩ i idle is
    exact idle.unowed (by rw [owes]; rfl) (Option.some.inj is)
  | idle _ turn | empty _ turn | ready _ turn => exact ⟨turn_aged rows turn, nofun⟩
  | @judged at_ _ s1 _ _ _ turn first _ verdict =>
    have turned := turn_aged rows turn
    cases verdict with
    | empty _ => exact ⟨turned, nofun⟩
    | @checked m held s2 _ _ drop recheck =>
      have dropped : UdpAged mem s1 s2 := by
        cases drop with
        | kept => exact .refl _
        | dropped refused => exact refuse_aged rows refused
      refine ⟨turned.trans (dropped.trans (.of_rows ?_)), fun up is i idle here => ?_⟩
      · cases recheck with
        | none row => exact .write rows row .none
        | some row check => exact .write rows row (.some (.checked check))
      · cases held with
        | true => cases is
        | false =>
          cases is
          exact (first_waits first).not_idle (turned.idle i idle |> (Option.some.inj here ▸ ·))

#print axioms arrive_aged
#print axioms prepare_aged
#print axioms unsent_aged
#print axioms failed_v6_aged
#print axioms check_sources_aged
#print axioms pull_aged

end UdpLayerTop
