import TcpLayer.Top.Join.DebtsNamed
import TcpLayer.Top.Join.NamesKept
import TcpLayer.Top.Join.SettleRel

/-! # A row that no OPEN named holds nothing

A row with no generation is CLOSED and not released, owes no reset, and has no report to pull and nothing unread. It
follows from what the host's relation says already: a row in any other state holds a name an OPEN gave, and a reset, a
report or a RELEASE is that of a connection of the log, whose name has a generation. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpEffect

/-- No OPEN has named the row since it was made or settled: it has no generation, and it is CLOSED,
not released, owes no reset, and has no report to pull and nothing unread. -/
structure Unopened {B E : Type} (row : conn.Conn B E) : Prop where
  generation : row.generation = 0#u64
  closed : row.incarnation.state = .Closed
  owned : row.orphaned = false
  reset : row.reset = .None
  reports : row.reports.pending = false
  unread : row.recv_buffer.len = 0#usize

end TcpEffect

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow}

/-- A row with no generation is unopened. -/
def RowsUnopened (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → row.generation = 0#u64 → TcpEffect.Unopened row

/-- `RowsUnopened` on a host whose lookups were waited for by connections of the log. -/
theorem unopened_of_inv {l : List (CallsEv Msg)} {h : List LayerEv} {waits : Nat → Option Nat}
    (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (trace : ResolutionTrace (resolutions l) waits)
    (named : ∀ i row, SlotSome mem s i row → RowNamed l i row)
    (waited : ∀ nm token, .resolution (.waiting token (some nm)) ∈ l → nm ∈ names (toHostLog l)) :
    RowsUnopened mem s := by
  intro i row slot unnamed
  obtain ⟨_, _, rows, _⟩ := inv.witness
  have absent : slotRecordId i row ∉ names (toHostLog l) := fun member => by
    have positive := (rows.1.gen_mono i row.generation member).1
    rw [unnamed] at positive
    exact absurd positive (by decide)
  have closed : row.incarnation.state = .Closed := by
    by_contra live
    have wf := rows.1.slot_wf i row slot
    have numbered : 0 < row.generation.val := by
      by_cases listens : row.state = .Listen
      · obtain ⟨_, _, _, numbered⟩ := (wf.listener listens).2
        exact numbered
      · obtain ⟨_, _, _, numbered⟩ := (wf.connected (by
          have live : row.state ≠ .Closed := live
          cases state : row.state <;> simp_all [HasFourTuple])).matched
        exact numbered
    rw [unnamed] at numbered
    exact absurd numbered (by decide)
  refine ⟨unnamed, closed, ?_, ?_, ?_, ((rows.2.ends i row slot).fresh closed unnamed).1⟩
  · by_contra gone
    obtain ⟨_, member, _⟩ := (named i row slot).released.mp (Bool.eq_true_of_not_eq_false gone)
    rw [subLog_nil_of_not_mem_names absent] at member
    cases member
  · obtain ⟨_, read, _, _, _, _, holds⟩ := inv.host_queue.owed_match
    cases reset : row.reset with
    | None => rfl
    | Owed ends seqNo tos hop present value echo =>
      obtain ⟨_, member, _⟩ := holds i row ends seqNo tos hop present value echo slot reset
      exact (absent (abort_named read member)).elim
  · obtain ⟨_, read, _, slots, listed⟩ := inv.host_queue.pending_reports_match
    by_contra pending
    obtain ⟨r, member⟩ := List.exists_mem_of_ne_nil _ ((slots i row slot).mp (Bool.eq_true_of_not_eq_false pending))
    exact absent (report_named read trace waited (.inl ((listed _ r).mpr ⟨i, row, slot, rfl, member⟩)))

theorem OpenResolutionRelOf.unopened {settled : Nat → Nat → Prop} {l : List (CallsEv Msg)} {h : List LayerEv}
    (related : OpenResolutionRelOf mem laws config key cookieKey deviceMtu settled s l h) : RowsUnopened mem s := by
  obtain ⟨inv, names, _, trace, _, _, held, -⟩ := related
  exact unopened_of_inv inv trace names.rows held.named

/-- At every state the host's relation holds of, a row with no generation is unopened. -/
theorem OpenResolutionRelWithSettle.unopened {log : List TcpSettleEv} {h : List LayerEvSettle}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) : RowsUnopened mem s := by
  obtain ⟨_, _, base⟩ := related
  exact base.unopened

end TcpLayerTopJoin
