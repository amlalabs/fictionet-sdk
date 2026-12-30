import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Lemmas.Late.UserTimeoutAhead
import TcpLayer.Lemmas.NoHangs.WakeBound
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Lemmas.Timers.Quiet.ProgressClause4Quiet
import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.NamesSettle

/-! # A host with nothing to do until a time

`RestsAt mem s t`: at `t` the host owes nothing that could go, and no timer is over. A `prepare` that offers
no segment leaves it (`prepare_none_rests`). A step that gives no work (`GivesNoWork`), like clearing a place or
pulling a report by `t`, keeps it. The wake is then after `t` (`RestsAt.wake_later`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopTimersProgress (choose_len_facts prepare_none_inv)
open TcpLayerTopTimersWakeStep (isDefRow)
open TcpLayerTopTimersQuiet (FullRing)
open TcpLayerTopStart (reset_closed_in_place_spec)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s next : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle} {t : Nat}

/-- A row at rest at `t` in the host `s`: it owes nothing, or it is CLOSED and its reset waits behind a full
ring whose head the layer below put off; and its timers are after `t`, unless it is put off itself. -/
def RowRests (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (t : Nat) (row : conn.Conn Bf Rn) : Prop :=
  (row.owes = false ∨
    (row.incarnation.state = .Closed ∧ (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧ FullRing mem s)) ∧
  (¬ isDefRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row → t < row.incarnation.timers.wake.val)

/-- The host is at rest at `t`: what it owes was put off by the layer below at `t`, when no user timeout was
reached, and every row rests. -/
structure RestsAt (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (t : Nat) : Prop where
  far : t < seq.FAR.val
  owed : s.owed_len.val ≤ (TcpEffect.chosenOwed s).val
  putOff : s.deferred_mask ≠ 0#u8 → s.clock.val = t ∧ s.deferred_at = s.clock
  timeouts : s.deferred_mask ≠ 0#u8 → ∀ i row, SlotSome mem s i row → t < row.incarnation.user_timeout_at.val
  rows : ∀ i row, SlotSome mem s i row → RowRests mem s t row

/-- What rests at `t` rests at every time since the host's clock. -/
theorem RestsAt.earlier (rests : RestsAt mem s t) {u : Nat} (clock : s.clock.val ≤ u) (before : u ≤ t) : RestsAt mem s u where
  far := before.trans_lt rests.far
  owed := rests.owed
  putOff some_ := have ⟨same, at_⟩ := rests.putOff some_; ⟨by omega, at_⟩
  timeouts some_ i row slot := before.trans_lt (rests.timeouts some_ i row slot)
  rows i row slot := (rests.rows i row slot).imp_right fun later free => before.trans_lt (later free)

/-- A step that gives the host no work: it keeps the owed ring and the marks of what is put off, and each row
keeps its debts and its connection, or is an empty row. -/
structure GivesNoWork (mem : memory.Memory M Bf Rn Rw Ow) (s next : Tcp M Bf Rn Rw Ow) : Prop where
  owed : next.owed = s.owed := by rfl
  length : next.owed_len = s.owed_len := by rfl
  behind : next.owed_behind = s.owed_behind := by rfl
  mask : next.deferred_mask = s.deferred_mask := by rfl
  at_ : next.deferred_at = s.deferred_at := by rfl
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by rfl
  rows : ∀ i row, SlotSome mem next i row →
    (row.owes = false ∧ row.reset = .None ∧ row.incarnation.timers.wake = seq.FAR ∧
        row.incarnation.user_timeout_at = seq.FAR) ∨
      ∃ old, SlotSome mem s i old ∧ row.owes = old.owes ∧ row.reset = old.reset ∧ row.incarnation = old.incarnation

/-- A step that gives no work keeps the host at rest. -/
theorem RestsAt.frame (rests : RestsAt mem s t) (step : GivesNoWork mem s next)
    (clock : s.deferred_mask ≠ 0#u8 → next.clock = s.clock) : RestsAt mem next t where
  far := rests.far
  owed := by rw [step.length, TcpEffect.chosenOwed_congr (by rw [step.mask]) step.behind]; exact rests.owed
  putOff := by
    rw [step.mask, step.at_]
    intro some_
    rw [clock some_]
    exact rests.putOff some_
  timeouts := by
    rw [step.mask]
    intro some_ i row slot
    rcases step.rows i row slot with ⟨_, _, _, far⟩ | ⟨old, prior, _, _, same⟩
    · rw [far]; exact rests.far
    · rw [same]; exact rests.timeouts some_ i old prior
  rows i row slot := by
    rcases step.rows i row slot with ⟨idle, _, later, _⟩ | ⟨old, prior, owes, _, same⟩
    · exact ⟨.inl idle, fun _ => by rw [later]; exact rests.far⟩
    · have := rests.rows i old prior
      unfold RowRests FullRing isDefRow at this ⊢
      rw [owes, same, step.mask, step.owed, step.length]
      exact this

/-- After a `prepare` that offers no segment the host is at rest, at a time no earlier than that of the call. -/
theorem prepare_none_rests (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64}
    (quiet : (tcpTakes mem).LayerInst.prepare s now = ok (none, next)) (early : now.val < U64.max) :
    ∃ t, now.val ≤ t ∧ RestsAt mem next t := by
  obtain ⟨_, _, base⟩ := rel
  have before := base.1.toRel
  obtain ⟨_, _, rows, _, _⟩ := before.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  have far := before.clock_inv.clock_lt_far
  obtain ⟨-, -, -, none_⟩ := choose_len_facts mem laws.rows s _ now none count counted far
    (prepare_none_inv mem laws.rows s _ now count counted far quiet)
  obtain ⟨-, owed, putOff, -, -⟩ := none_ rfl
  obtain ⟨_, _, _, again, after, _⟩ := (TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus mem laws.buf laws.runs laws.rows
    laws.owed config key).prepare now base.1
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (quiet.symm.trans again)
  have time := max_lt far (TcpLayerStepClock.callTime_lt_far now)
  refine ⟨max s.clock.val (callTime now), by unfold callTime; omega, time, owed, putOff,
    fun some_ i row slot => (putOff some_).1 ▸ TcpLayerLetGo.no_user_timeout_reached before quiet after.toRel slot,
    fun i row slot => ?_⟩
  obtain ⟨owes, later⟩ := TcpLayerTopTimersQuiet.prepare_none_quiet_of_tick mem now before quiet i row slot
  exact ⟨owes.imp_right fun ⟨_, closed, _, mask, full⟩ => ⟨closed, mask, full⟩,
    fun free => (later (absurd · free)).1 time⟩

/-- A host at rest at `t` wakes after `t`, and so after every time `u` up to it. -/
theorem RestsAt.wake_later (rests : RestsAt mem s t)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {u : Nat} (upTo : u ≤ t)
    (early : u < U64.max - 1) {w : U64}
    (wake : (tcpTakes mem).LayerInst.wake s = ok w) : u < w.val := by
  obtain ⟨_, _, base⟩ := rel
  obtain ⟨_, _, rows, _, _⟩ := base.1.toRel.witness
  obtain ⟨count, counted, _⟩ := rows.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = _ at wake
  rw [TcpEffect.Tcp.layer_wake_eq] at wake
  have := TcpLayerNoHangs.wake_bound mem (laws := laws) s count t counted rests.far rests.owed rests.putOff
    (fun j row inside found =>
      TcpLayerTopTimersPlan.planOf_total mem laws config key rows ⟨count, counted, inside, found⟩)
    (fun j row inside found free => (rests.rows j row ⟨count, counted, inside, found⟩).imp_right (· free))
    (fun some_ j row inside found => (rests.putOff some_).1 ▸ rests.timeouts some_ j row ⟨count, counted, inside, found⟩) wake
  have := U64.max_eq
  have := seq.FAR_val
  omega

/-- Clearing a place gives no work: a reset still owed there would have no room in the ring. -/
theorem settle_gives_no_work (laws : TcpStorageLaws mem) {at_ : Usize} {did : Bool}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (idle : ∀ row, SlotSome mem s at_ row → row.incarnation.state = .Closed → row.reset = .None ∨ FullRing mem s)
    (run : Tcp.settle mem s at_ = ok (did, next)) : GivesNoWork mem s next ∧ next.clock = s.clock := by
  rcases settle_rows laws counted run with ⟨-, rfl, -⟩ | ⟨rfl, -, row, read, shut, told, over⟩
  · exact ⟨{ rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩ }, rfl⟩
  have slot : SlotSome mem s at_ row := slotSome_of_read laws counted read
  have none_ : row.reset = .None := by
    by_contra some_
    obtain ⟨ring, taken, room⟩ := over.resolve_left some_
    rcases idle row slot shut with none_ | ⟨ring', taken', full⟩
    · exact some_ none_
    · obtain rfl := Library.ok_inj (taken.symm.trans taken')
      exact absurd room (Nat.not_lt.mpr full)
  have shut : row.incarnation.state = .Closed := shut
  rw [TcpEffect.Tcp.settle_eq, read] at run
  simp only [bind_ok, shut, told, none_, not_true_eq_false, Bool.false_eq_true, decide_false, Bool.or_self,
    ↓reduceIte] at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨prepared, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨o, back⟩, select, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    obtain ⟨entry, _, seen, again⟩ := laws.rows.1 s.rows at_
    obtain rfl : entry = none := congrArg Prod.fst (Library.ok_inj (again.symm.trans select))
    cases Library.ok_inj (read.symm.trans seen)
  | some old =>
    obtain ⟨fresh, reset, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨-, idle, -, -, -, timers, empty, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, timeout,
      -⟩ := reset_closed_in_place_spec _ _ _ _ _ _ reset
    have timers : fresh.incarnation.timers = conn.Timers.NONE := timers
    refine ⟨{ count := (laws.rows.2.1 s.rows at_ old back select fresh).1, rows := fun i found put => ?_ }, rfl⟩
    obtain ⟨others, here, -⟩ := slot_write laws select (after := { s with rows := back (some fresh), prepared }) rfl
    by_cases chosen : i = at_
    · subst chosen
      obtain ⟨rfl, -⟩ := here found put
      exact .inl ⟨idle, empty, by rw [timers, conn.Timers.NONE_eq], timeout⟩
    · exact .inr ⟨found, (others i found chosen).mp put, rfl, rfl, rfl⟩

/-- Clearing a place keeps the host at rest. -/
theorem RestsAt.settle (rests : RestsAt mem s t)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {at_ : Usize} {did : Bool}
    (run : Tcp.settle mem s at_ = ok (did, next)) : RestsAt mem next t := by
  obtain ⟨_, _, base⟩ := rel
  obtain ⟨_, _, held, _, due⟩ := base.1.toRel.witness
  obtain ⟨count, counted, _⟩ := held.count_ok
  obtain ⟨step, clock⟩ := settle_gives_no_work laws ⟨count, counted⟩ (fun row slot _ =>
    (rests.rows at_ row slot).1.imp
      (fun idle => by_contra fun some_ => by rw [due.pending_reset_tracked at_ row slot some_] at idle; cases idle)
      (·.2.2)) run
  exact rests.frame step fun _ => clock

/-- Pulling a report gives no work, and steps the clock to the time of the call. -/
theorem pull_gives_no_work (laws : TcpStorageLaws mem) {now : U64}
    {up : _} (run : (tcpTakes mem).pull s now = ok (up, next)) :
    GivesNoWork mem s next ∧ (next.clock = s.clock ∨ s.clock.val < callTime now) := by
  have spec := TcpLayerTopClosePull.takes_pull_spec mem s now
  change (tcpTakes mem).pull s now = _ at spec
  rw [spec] at run
  split at run
  swap
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    refine ⟨{ rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩ }, ?_⟩
    obtain ⟨least, most⟩ := TcpLayerTopClosePull.quietClock_between s now
    exact or_iff_not_imp_right.mpr fun reached => UScalar.eq_of_val_eq (by dsimp only; omega)
  obtain ⟨mid, stepped, clock, rows, owed, length, behind, mask, at_⟩ : ∃ mid : Tcp M Bf Rn Rw Ow,
      (if s.clock.val < (TcpLayerStepClock.clockAt now).val then
        { s with clock := TcpLayerStepClock.clockAt now } else s) = mid ∧
      (mid.clock = s.clock ∨ s.clock.val < callTime now) ∧ mid.rows = s.rows ∧ mid.owed = s.owed ∧
      mid.owed_len = s.owed_len ∧ mid.owed_behind = s.owed_behind ∧
        mid.deferred_mask = s.deferred_mask ∧ mid.deferred_at = s.deferred_at := by
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i later
      exact ⟨.inr (by rw [← TcpLayerStepClock.clockAt_val]; exact later), rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [stepped] at run
  obtain ⟨count, counted⟩ : ∃ count,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count := by
    have native := run
    rw [TcpEffect.Tcp.pull_report_eq, rows] at native
    obtain ⟨count, counted, _⟩ := Library.bind_ok_inv native
    exact ⟨count, counted⟩
  obtain ⟨_, table, _, pulled, out⟩ := TcpLayerTopClosePull.pull_report_spec mem laws.rows mid count
    (by rw [rows]; exact counted)
  rw [pulled] at run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  rw [rows] at out
  -- The rows the walk passed over keep all but the mark of a report.
  have skimmed {after : Rw} {hi : Nat} (walk : TcpLayerTopClosePull.Skimmed mem s.rows after 0 hi) {i : Usize}
      {row : conn.Conn Bf Rn}
      (found : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after i = ok (some row)) :
      ∃ old, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some old) ∧
        row.owes = old.owes ∧ row.reset = old.reset ∧ row.incarnation = old.incarnation := by
    by_cases inside : i.val < hi
    · obtain ⟨o, prior, -, late⟩ := (walk.2 i).1 (Nat.zero_le _) inside
      rw [late] at found
      cases o with
      | none => simp [TcpLayerTopClosePull.skim] at found
      | some old =>
        refine ⟨old, prior, ?_⟩
        simp only [TcpLayerTopClosePull.skim] at found
        split_ifs at found <;> (obtain rfl := Option.some.inj (Library.ok_inj found); exact ⟨rfl, rfl, rfl⟩)
    · exact ⟨row, ((walk.2 i).2 fun both => inside both.2).symm.trans found, rfl, rfl, rfl⟩
  have total : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count table =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := by
    rcases out with ⟨-, -, walk⟩ | ⟨_, _, _, _, _, -, -, walk, -, -, -, -, total, -⟩
    · exact walk.1
    · exact total.trans walk.1
  refine ⟨⟨owed, length, behind, mask, at_, total, fun i row ⟨n, some_, inside, found⟩ => .inr ?_⟩, clock⟩
  suffices same : ∃ old, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some old) ∧
      row.owes = old.owes ∧ row.reset = old.reset ∧ row.incarnation = old.incarnation by
    obtain ⟨old, prior, kept⟩ := same
    exact ⟨old, ⟨n, total.symm.trans some_, inside, prior⟩, kept⟩
  rcases out with ⟨-, -, walk⟩ | ⟨j, r, _, reports, _, -, -, walk, prior, -, -, -, -, reads, -⟩
  · exact skimmed walk found
  · have found := (reads i).symm.trans found
    split at found
    · rename_i here
      subst here
      obtain rfl := Option.some.inj (Library.ok_inj found)
      exact ⟨r, prior, rfl, rfl, rfl⟩
    · exact skimmed walk found

/-- What TCP answers when it is asked for a report. -/
abbrev pull (mem : memory.Memory M Bf Rn Rw Ow) := (tcpTakes mem).pull

/-- Pulling a report by `t` keeps the host at rest. -/
theorem RestsAt.pull (laws : TcpStorageLaws mem) (rests : RestsAt mem s t) {now : U64} (by_ : now.val ≤ t)
    {up : _} (run : pull mem s now = ok (up, next)) : RestsAt mem next t := by
  obtain ⟨step, clock⟩ := pull_gives_no_work laws run
  refine rests.frame step fun some_ => clock.resolve_right fun later => ?_
  have := (rests.putOff some_).1
  have := TcpLayerStepClock.callTime_le now
  omega

#print axioms RestsAt.wake_later
#print axioms RestsAt.settle
#print axioms RestsAt.pull

end TcpTop
