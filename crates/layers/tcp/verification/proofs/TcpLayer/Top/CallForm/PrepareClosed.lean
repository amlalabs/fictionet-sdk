import TcpLayer.Effect.Tcp.ChooseOwing
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Timers.Deferred.Settled
import TcpLayer.Top.CallForm.ClosedQueue
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Top.CallForm.SendOfOwedFacts
import TcpLayer.Top.CallForm.TopRel

/-! # `prepare`, `unblocked` and `wake` of a host whose rows are all closed

`prepare` offers the first reset that no unresolved address holds back, or nothing while every
reset waits. `unblocked` clears what was put off. `wake` is `FAR` when nothing is owed and
`FAR - 1` when every reset waits at the host's own clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerStepClock (effNow)
open TcpLayerTopInv (OwedRing ChosenReply)
open TcpEffect (chosenOwed wireLen)

set_option autoImplicit false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst}
  {n : Usize} {s s' : Tcp M Bf Rn Rw Ow}

/-- What the queue answers: the chosen reset's length, or nothing while every one waits. -/
inductive QueueAnswer (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst) (s : Tcp M Bf Rn Rw Ow) : Option Usize → Prop
  | reply {o : Owed} (chosen : ChosenReply lw s o) (prepared : s.prepared = .Reset) :
      QueueAnswer lw s (some (wireLen o))
  | waits (all : s.owed_len.val ≤ (chosenOwed s).val) : QueueAnswer lw s none

private theorem next_owed_answers (ring : OwedRing lw s) :
    ∃ answer behind prepared, Tcp.next_owed mem s =
        ok (answer, { s with owed_behind := behind, prepared := prepared }) ∧
      QueueAnswer lw { s with owed_behind := behind, prepared := prepared } answer := by
  obtain ⟨answer, _, run⟩ := TcpEffect.Tcp.next_owed_total ring
  have means := TcpEffect.Tcp.next_owed_run run
  cases answer with
  | none =>
    cases means with
    | wait _ all => exact ⟨_, _, _, run, .waits (Nat.le_of_not_gt all)⟩
  | some =>
    obtain ⟨_, chosen, same⟩ := means.reply ring
    cases means
    exact ⟨_, _, _, run, same ▸ .reply chosen rfl⟩

/-- With closed rows the choice is the queue's. -/
private theorem chooseOwing_closed
    (lawful : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (ring : OwedRing lw s) (eff : U64) :
    ∃ answer table behind prepared,
      TcpEffect.Tcp.chooseOwing mem s eff = ok (answer,
        { s with rows := table, owed_behind := behind, prepared := prepared }) ∧
      QueueAnswer lw { s with rows := table, owed_behind := behind, prepared := prepared } answer ∧
      ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n table ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
  obtain ⟨answer, behind, prepared, first, means⟩ := next_owed_answers ring
  rcases TcpEffect.Tcp.chooseOwing_next (eff := eff) first with choice | choice <;> rw [choice]
  · exact ⟨_, s.rows, _, _, rfl, means, closed, fun _ => rfl⟩
  · obtain ⟨table, walk, closed', reads⟩ := choose_rows_cold_closed (lw := lw) lawful
      { s with owed_behind := behind, prepared := prepared } n eff answer.isSome closed ⟨ring.start_lt, ring.len_le⟩
    obtain ⟨answer, _, _, again, means⟩ := next_owed_answers (mem := mem) (lw := lw)
      (s := { s with rows := table, owed_behind := behind, prepared := prepared })
      ⟨ring.start_lt, ring.len_le⟩
    exact ⟨answer, table, _, _, by rw [TcpEffect.Tcp.chooseAfterRows, walk, bind_ok]; exact again,
      means, closed', reads⟩

/-- Clearing what was put off touches no closed row. -/
private theorem clear_deferred_closed
    (alone : s.deferred_mask = 0#u8 ∨ s.deferred_mask = DEFERRED_OWED) :
    Tcp.clear_deferred mem s = ok { s with deferred_mask := 0#u8, deferred_at := seq.FAR } := by
  have none_ : s.deferred_mask &&& DEFERRED_ROWS = 0#u8 := by
    rcases alone with mask | mask <;> rw [mask] <;>
      first | (rw [DEFERRED_OWED_eq, DEFERRED_ROWS_eq]; decide) | (rw [DEFERRED_ROWS_eq]; decide)
  rw [TcpEffect.Tcp.clear_deferred_eq, none_]
  simp only [lift, bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

/-- `prepare` at `now` left `s'` of `s`: the same rows and queue, and of what was put off only
that of this time. -/
structure ClosedPrepared (mem : memory.Memory M Bf Rn Rw Ow) (n : Usize) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) (s' : Tcp M Bf Rn Rw Ow) : Prop where
  rows : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s'.rows
  reads : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j
  owed : s'.owed = s.owed
  start : s'.owed_start = s.owed_start
  len : s'.owed_len = s.owed_len
  reports : s'.reports_owed = s.reports_owed
  clock : s'.clock.val ≤ max (callTime now) s.clock.val
  putOff : OwedPutOff s'
  fresh : s'.deferred_mask ≠ 0#u8 →
    s'.deferred_at = s'.clock ∧ s.deferred_mask ≠ 0#u8 ∧ s.deferred_at = effNow s now

/-- What `prepare` offers: the header of the chosen reset, or nothing while every one waits. -/
inductive ClosedOffer (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst) (now : U64) (s : Tcp M Bf Rn Rw Ow) :
    Option (fictionet_core.layer.Header Rd) → Prop
  | reply {o : Owed} {requested : Rd} (chosen : ChosenReply lw s o) (prepared : s.prepared = .Reset)
      (reset : o.syn_mss = 0#u16) (request : send_of_owed o (owedLen o) = ok requested)
      (settled : effNow s now = s.clock) :
      ClosedOffer lw now s (some { len := owedLen o, requested, least := 0#usize })
  | waits (all : s.owed_len.val ≤ (chosenOwed s).val) : ClosedOffer lw now s none

private theorem prepare_closed_idle
    (lawful : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (free : s.deferred_mask = 0#u8) (none_ : s.owed_len = 0#usize) (now : U64) :
    ∃ s', Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (none, s') ∧ ClosedPrepared mem n s now s' := by
  obtain ⟨table, walk, closed', reads⟩ :=
    choose_len_loop1_closed_or_empty lawful n (TcpLayerStepClock.clockAt now) s closed
  refine ⟨{ s with rows := table, prepared := .Nothing },
    (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.quiet ?_), closed', reads,
    rfl, rfl, rfl, rfl, Nat.le_max_right _ _, .inl free, fun some_ => absurd free some_⟩
  rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, bind_ok,
    ite_eq_right (by simp [none_, free]), closed.1, bind_ok]
  exact walk

private theorem prepare_closed_owing {cap : Nat} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (lawful : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (queued : QueueMatch lw cap s q) (putOff : OwedPutOff s) (some_ : 0 < s.owed_len.val) (now : U64) :
    ∃ offer s', Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (offer, s') ∧ ClosedPrepared mem n s now s' ∧ ClosedOffer lw now s' offer := by
  obtain ⟨s₁, -, settled, native⟩ :=
    TcpLayerTopTimersDeferred.choose_len_owing lawful now some_ closed.1
  obtain ⟨mask, at_, rfl, putOff', fresh⟩ : ∃ mask at_,
      s₁ = { s with clock := effNow s now, deferred_mask := mask, deferred_at := at_ } ∧
      OwedPutOff ({ s with clock := effNow s now, deferred_mask := mask, deferred_at := at_ } :
        Tcp M Bf Rn Rw Ow) ∧
      (mask ≠ 0#u8 → at_ = effNow s now ∧ s.deferred_mask ≠ 0#u8 ∧ s.deferred_at = effNow s now) := by
    rcases settled with ⟨rfl, same⟩ | ⟨clear, -⟩
    · exact ⟨_, _, rfl, putOff, fun waits => ⟨same waits, waits, same waits⟩⟩
    · rw [TcpLayerStepClock.stepped_eq] at clear
      have cleared := clear.symm.trans (clear_deferred_closed (by exact putOff.imp id And.left))
      exact ⟨_, _, Library.ok_inj cleared, .inl rfl, fun waits => absurd rfl waits⟩
  obtain ⟨answer, table, behind, prepared, choice, means, closed', reads⟩ :=
    chooseOwing_closed (lw := lw) lawful (s := { s with
      clock := effNow s now, deferred_mask := mask, deferred_at := at_ }) closed
      ⟨queued.ring.start_lt, queued.ring.len_le⟩ (effNow s now)
  have clock := TcpLayerStepClock.effNow_val s now
  have ready : ClosedPrepared mem n s now { s with
      clock := effNow s now, deferred_mask := mask, deferred_at := at_, rows := table,
      owed_behind := behind, prepared := prepared } :=
    ⟨closed', reads, rfl, rfl, rfl, rfl, clock.le, putOff', fresh⟩
  cases means with
  | waits all =>
    exact ⟨_, _, (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.quiet (native.trans choice)),
      ready, .waits all⟩
  | @reply o chosen selected =>
    have queued' := queued.frame ready.owed ready.start ready.len
    obtain ⟨_, _, _, _, -, same⟩ := queued'.item chosen.below chosen.read
    obtain ⟨requested, request, -⟩ := send_of_owed_facts o
    have length_ : wireLen o = owedLen o := Library.ok_inj
      ((TcpEffect.owed_wire_len_eq o).symm.trans (owed_wire_len_owedLen o same.reset))
    rw [length_] at choice
    refine ⟨_, _, (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr
      (.reset (native.trans choice) selected (TcpEffect.Tcp.owed_at_chosen queued'.ring chosen) request),
      ready, .reply chosen selected same.reset request (UScalar.eq_of_val_eq ?_)⟩
    rw [TcpLayerStepClock.effNow_val]
    dsimp only
    omega

/-- `prepare` answers on every host whose rows are all closed. -/
theorem prepare_closed {cap : Nat} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (lawful : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (queued : QueueMatch lw cap s q) (putOff : OwedPutOff s) (now : U64) :
    ∃ offer s', Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now =
      ok (offer, s') ∧ ClosedPrepared mem n s now s' ∧ ClosedOffer lw now s' offer := by
  rcases Nat.eq_zero_or_pos s.owed_len.val with none_ | some_
  · have free := putOff.resolve_right fun ⟨_, some_, _⟩ => by omega
    obtain ⟨s', run, ready⟩ :=
      prepare_closed_idle lawful closed free (UScalar.eq_of_val_eq none_) now
    exact ⟨none, s', run, ready, .waits (by rw [ready.len, none_]; exact Nat.zero_le _)⟩
  · exact prepare_closed_owing lawful closed queued putOff some_ now

/-- With a reset owed, `prepare` offers one unless a reset was put off at this time. -/
theorem ClosedOffer.isSome {now : U64} {offer : Option (fictionet_core.layer.Header Rd)}
    (offers : ClosedOffer lw now s' offer) (ready : ClosedPrepared mem n s now s')
    (some_ : 0 < s.owed_len.val) (passed : s.deferred_mask = 0#u8 ∨ s.deferred_at ≠ effNow s now) :
    offer.isSome := by
  cases offers with
  | reply => rfl
  | waits all =>
    have free : s'.deferred_mask = 0#u8 := Classical.byContradiction fun waits =>
      have ⟨_, before, at_⟩ := ready.fresh waits
      passed.elim before (absurd at_)
    exact absurd (congrArg UScalar.val ((TcpEffect.owed_none_of_free free all).symm.trans ready.len))
      (by simp; omega)

/-- `unblocked` clears a deferred owed reply. -/
theorem unblocked_owed (s : Tcp M Bf Rn Rw Ow) (mask : s.deferred_mask = DEFERRED_OWED) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s =
      ok { s with deferred_mask := 0#u8, deferred_at := seq.FAR } := by
  rw [TcpEffect.Tcp.layer_unblocked_eq,
    ite_eq_left (by rw [mask, DEFERRED_OWED_eq]; decide)]
  exact clear_deferred_closed (.inr mask)

/-- `unblocked` clears what was put off. -/
theorem unblocked_closed (putOff : OwedPutOff s) :
    ∃ at_, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s =
      ok { s with deferred_mask := 0#u8, deferred_at := at_ } := by
  rcases putOff with free | ⟨mask, -⟩
  · refine ⟨s.deferred_at, ?_⟩
    rw [TcpEffect.Tcp.layer_unblocked_eq, ite_eq_right (by simp [free]), ← free]
  · exact ⟨_, unblocked_owed s mask⟩

/-- With a reset owed `prepare` offers one, at once or after `unblocked`. -/
theorem owes_or_held_closed {cap : Nat} {q : List TcpProtoSpec.HostCalls.QueuedReply}
    (lawful : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (queued : QueueMatch lw cap s q) (putOff : OwedPutOff s) (some_ : 0 < s.owed_len.val) (now : U64) :
    OwesPrepare (TcpLayerTopInv.tcpTakes mem) s now ∨
      HeldBack (TcpLayerTopInv.tcpTakes mem) s now := by
  by_cases passed : s.deferred_mask = 0#u8 ∨ s.deferred_at ≠ effNow s now
  · obtain ⟨_, _, run, ready, offers⟩ := prepare_closed lawful closed queued putOff now
    obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp (offers.isSome ready some_ passed)
    exact .inl ⟨_, _, run⟩
  · obtain ⟨at_, clear⟩ := unblocked_closed (mem := mem) putOff
    obtain ⟨_, _, run, ready, offers⟩ := prepare_closed lawful
      (s := { s with deferred_mask := 0#u8, deferred_at := at_ }) closed
      (queued.frame rfl rfl rfl) (.inl rfl) now
    obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp (offers.isSome ready some_ (.inl rfl))
    exact .inr ⟨_, clear, _, _, run⟩

/-- With all rows closed and no owed or deferred work, `wake` answers `FAR`. -/
theorem wake_closed_idle {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (owed : s.owed_len = 0#usize) (deferred : s.deferred_mask = 0#u8) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok seq.FAR := by
  rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq,
    ite_eq_right (show ¬ chosenOwed s < s.owed_len by rw [owed]; exact Nat.not_lt_zero _),
    ite_eq_right (show ¬ (s.deferred_mask != 0#u8) = true by simp [deferred]), closed.1, bind_ok]
  exact earliest_loop_closed hRows s n closed n.val 0#usize (by simp)

/-- While every owed reset waits, `wake` answers, and it is `FAR - 1` for what was put off at the
host's own clock. -/
theorem wake_closed_waiting
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (lawful : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (putOff : OwedPutOff s) (some_ : 0 < s.owed_len.val)
    (all : s.owed_len.val ≤ (chosenOwed s).val) :
    s.deferred_mask ≠ 0#u8 ∧
      ∃ w, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok w ∧
        (s.deferred_at = s.clock → w.val = seq.FAR.val - 1) := by
  have waits : s.deferred_mask ≠ 0#u8 := fun free => by
    rw [TcpEffect.owed_none_of_free free all] at some_
    exact absurd some_ (by simp)
  obtain ⟨w, run, at_⟩ := earliest_deferred_closed lawful s n closed some_
    (putOff.resolve_left waits).1 _ (lw.as_ref s.owed)
  refine ⟨waits, w, ?_, fun same => at_ same.symm⟩
  rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq,
    ite_eq_right (show ¬ chosenOwed s < s.owed_len from Nat.not_lt.mpr all),
    ite_eq_left (bne_iff_ne.mpr waits)]
  exact run

/-- `wake` answers on every host whose rows are all closed. -/
theorem wake_closed
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (lawful : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (putOff : OwedPutOff s) :
    ∃ w, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok w := by
  rcases Nat.eq_zero_or_pos s.owed_len.val with none_ | some_
  · exact ⟨_, wake_closed_idle lawful s n closed (UScalar.eq_of_val_eq none_)
      (putOff.resolve_right fun ⟨_, some_, _⟩ => by omega)⟩
  · by_cases ready : chosenOwed s < s.owed_len
    · exact ⟨0#u64, by rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq, ite_eq_left ready]⟩
    · obtain ⟨-, w, run, -⟩ :=
        wake_closed_waiting lw lawful closed putOff some_ (Nat.le_of_not_gt ready)
      exact ⟨w, run⟩

end TcpLayerTop
