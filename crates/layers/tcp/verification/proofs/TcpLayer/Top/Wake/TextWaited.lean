import RfcFormTcpHeldEveryReading
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitEmpty
import TcpLayer.Lemmas.Late.Rest.Resting
import TcpLayer.Lemmas.Late.RowBefore
import TcpLayer.Lemmas.Late.SeenBefore
import TcpLayer.Lemmas.Late.WaitedBefore
import TcpLayer.Lemmas.Late.Window.Open
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Top.Join.PlacesAfter
import TcpLayer.Top.Join.RowsKept
import TcpLayer.Top.Wake.TextSince

/-! # Text that waited through a call

`WaitedOn` says that the text of a connection waited through every entry that a call added to the log. Then the row
of the connection had nothing in flight before the call (`Stands`) and has nothing in flight after it, with text that
waits (`TextRests`). A call that keeps the time of such a row keeps `TextSince`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerRtoWhole TcpLayerEcnEcho TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {nm since : Nat}

/-- The connection `nm` is open after the log `l ++ es`, and its text waited after `l` and after every entry since. -/
def WaitedOn (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (l es : List TcpSettleEv) (nm : Nat) : Prop :=
  ∃ cs : Nat → List (Inc Msg), HostReads (tcpNamedConfigOf (config.after (l ++ es)).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey) ∧
    nm ∈ names (toHostLog (project (l ++ es))) ∧
    ∃ (c : Inc Msg) (before after : List (Ev Msg)),
      current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, before) ∧
      current (cs nm) (subLog nm (toHostLog (project (l ++ es)))).length = some (c, after) ∧
      ended (proj (entries after)) = false ∧
      (∃ option : List Nat → Nat, (∀ v vs, option (v :: vs) = v) ∧
        TookScale option c.agreed (proj (entries after))) ∧
      StoodFrom (TextWaits c.agreed) (entries after) (entries before).length

/-- What a reading of the log `l` saw of the connection, and its text waited from there on. The connection was open, so it
is still the one of its record. -/
theorem WaitedOn.of_seen (rel₀ : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {cs cs₀ : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf (config.after (l ++ es)).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey))
    (named : nm ∈ names (toHostLog (project (l ++ es)))) {c c₀ : Inc Msg} {log log₀ : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project (l ++ es)))).length = some (c, log))
    (live : ended (proj (entries log)) = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option c.agreed (proj (entries log)))
    (reads₀ : HostReads (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs₀ (tcpCookieTags cookieKey))
    (named₀ : nm ∈ names (toHostLog (project l)))
    (then_ : current (cs₀ nm) (subLog nm (toHostLog (project l))).length = some (c₀, log₀)) {k : Nat}
    (same : entries log₀ = (entries log).take k) (stood : StoodFrom (TextWaits c.agreed) (entries log) k) :
    WaitedOn config key cookieKey deviceMtu l es nm := by
  obtain ⟨-, _, inv₀, -⟩ := rel₀
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨own₀, ownReads₀, rows₀, -⟩ := inv₀.witness
  obtain ⟨own, ownReads, rows, -⟩ := inv.witness
  replace reads₀ := (sameFor_after config l es deviceMtu).reads reads₀
  replace ownReads₀ := (sameFor_after config l es deviceMtu).reads ownReads₀
  obtain ⟨member, rfl⟩ := open_now reads named now_
  obtain ⟨member₀, rfl⟩ := open_now reads₀ named₀ then_
  have waits := stood.2 k le_rfl stood.1
  rw [← same] at waits
  have live₀ : ended c₀.proto = false := by
    refine TcpLayerTopRecoverable.ended_prefix_false _ (proj ((entries c.log).drop k)) ?_
    rwa [Conn.proto, same, ← SendStream.proj_append, List.take_append_drop]
  have join : subLog nm (toHostLog (project (l ++ es))) =
      subLog nm (toHostLog (project l)) ++ subLog nm (toHostLog (project es)) := by
    rw [project_append, toHostLog_append, Uniq.subLog_append]
  have stays := TcpLayerReceiveGives.stays_of_logged reads inv.toRel.only_logged nm
  have clean := Uniq.listenClean_every_reading (ownReads.1 _ named) (reads.1 _ named)
    (rows.rows.reopen_no_syn_data _ named) (rows.rows.listen_start_clean _ named)
  have clean₀ := Uniq.listenClean_every_reading (ownReads₀.1 _ named₀) (reads₀.1 _ named₀)
    (rows₀.rows.reopen_no_syn_data _ named₀) (rows₀.rows.listen_start_clean _ named₀)
  obtain ⟨before, began, size⟩ := TcpLayerLate.seen_before (reads₀.1 _ named₀) (join ▸ reads.1 _ named) (join ▸ stays)
    clean₀ clean (inv₀.toRel.opened.first _) (join ▸ inv.toRel.opened.first _)
    (Uniq.passiveFirst_of_hostRules reads₀.2 _) (join ▸ Uniq.passiveFirst_of_hostRules reads.2 _)
    (Uniq.activeNoPassiveIcmp_of_hostReads reads₀ named₀ (inv₀.toRel.opened.first _))
    (join ▸ Uniq.activeNoPassiveIcmp_of_hostReads reads named (inv.toRel.opened.first _))
    (inv₀.toRel.opened.timer _) (join ▸ inv.toRel.opened.timer _)
    (TcpLayerTopTimersFinished.getLast?_of_not_ended (reads₀.1 _ named₀).2.1 member₀ live₀)
    (TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 _ named).2.1 member live) live
    (fun none_ => by simpa [queued, written, none_] using stood.now.2.1) waits.1.1 (same ▸ List.take_prefix _ _)
  obtain ⟨-, rest, whole⟩ := Uniq.current_mem _ _ _ _ began
  rw [same, List.length_take, Nat.min_eq_left stood.1] at size
  exact ⟨cs, reads, named, c, before, c.log, began, now_, live, ⟨option, first, took⟩,
    by rw [← whole, Uniq.entries_append, List.length_append]; exact Nat.le_add_right _ _,
    fun j low => stood.2 j (size.trans low)⟩

/-- What waited through two calls waited through each of them. -/
theorem WaitedOn.split {e₁ e₂ : List TcpSettleEv} (waited : WaitedOn config key cookieKey deviceMtu l (e₁ ++ e₂) nm)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s (l ++ e₁) h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ (e₁ ++ e₂)) h') :
    WaitedOn config key cookieKey deviceMtu l e₁ nm ∧ WaitedOn config key cookieKey deviceMtu (l ++ e₁) e₂ nm := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨-, _, inv', -⟩ := rel'
  obtain ⟨cs, reads, named, c, start, _, began, now_, live, ⟨option, first, took⟩, stood⟩ := waited
  obtain ⟨member, rfl⟩ := open_now reads named now_
  have last := TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 _ named).2.1 member live
  have inside : (subLog nm (toHostLog (project l))).length ≤ (subLog nm (toHostLog (project (l ++ e₁)))).length := by
    rw [project_append, toHostLog_append, TcpLayerTopRecoverable.subLog_append, List.length_append]
    exact Nat.le_add_right _ _
  obtain ⟨middle, mid_, more, grew⟩ := TcpLayerLate.current_grows (reads.1 _ named).2.1 last live began inside
  obtain ⟨-, rest, whole⟩ := Uniq.current_mem _ _ _ _ mid_
  have early : (entries start).length ≤ (entries middle).length := by
    rw [← grew, Uniq.entries_append, List.length_append]; exact Nat.le_add_right _ _
  have late : (entries middle).length ≤ (entries c.log).length := by
    rw [← whole, Uniq.entries_append, List.length_append]; exact Nat.le_add_right _ _
  have stood₁ : StoodFrom (TextWaits c.agreed) (entries middle) (entries start).length :=
    StoodFrom.of_append (es := entries rest) (by rwa [← Uniq.entries_append, whole]) early
  rw [← List.append_assoc] at reads named now_
  refine ⟨?_, cs, reads, named, c, middle, c.log, mid_, now_, live, ⟨option, first, took⟩,
    late, fun j low => stood.2 j (early.trans low)⟩
  rw [← List.append_assoc, project_append] at inv'
  rw [project_append] at reads named
  obtain ⟨own, reads₀, rows, -⟩ := inv.witness
  obtain ⟨own', reads', rows', -⟩ := inv'.witness
  obtain ⟨c₀, start₀, named₀, began₀, now₀, live₀, took₀, stood₀⟩ := TcpLayerLate.waited_before
    (sameFor_after config (l ++ e₁) e₂ deviceMtu) inv.toRel reads₀
    rows.rows inv'.toRel reads' rows'.rows reads named member live stood.now.1.1 first took mid_ inside began stood₁
  exact ⟨own, reads₀, named₀, c₀, start₀, c₀.log, began₀, now₀, live₀, ⟨option, first, took₀⟩, stood₀⟩

/-- A connection that rests before an open window has nothing in flight in its row, and text there rests. -/
private theorem row_rests {l : List (CallsEv Msg)} {own : Nat → List (Inc Msg)}
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l) (notBefore : NotBeforeInv deviceMtu mem laws s own l)
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg} (active : ActiveRowInc deviceMtu mem laws s own l i row inc)
    (four : HasFourTuple row.state) (rested : RestedWith false inc.agreed (entries inc.log)) :
    Stands (runsLaw laws) row ∧ (row.send_buffer.len ≠ 0#usize → TextRests row) := by
  have wf := (rows.slot_wf _ _ active.1).connected four
  obtain ⟨past, idle, -⟩ := TcpLayerNothingLeft.row_acked active.2.2.2 four wf
    ((Bool.and_eq_true _ _).mp rested.1.1).2 rested.1.2
  have opening := not_established_of_opening active.2.2.2
  have open_ : TcpEffect.Opened row.incarnation.state ∨ row.incarnation.state = .TimeWait := by
    cases state : row.incarnation.state with
    | Closed => exact (active.2.1 state).elim
    | Listen => exact (opening (.inl state) rested.1.1).elim
    | SynSent => exact (opening (.inr (.inl state)) rested.1.1).elim
    | SynReceived => exact (opening (.inr (.inr state)) rested.1.1).elim
    | _ => simp [TcpEffect.Opened]
  refine ⟨⟨open_, past, idle, (rows.slot_wf _ _ active.1).sack_board⟩, fun text => ?_⟩
  have live : row.state ≠ .TimeWait := fun over =>
    text (TcpLayerTopCloseArriveCommon.timeWait_empty reads rows notBefore active.1 over)
  exact {
    opened := open_.resolve_right live
    acked := past
    una := idle
    next := UScalar.eq_of_val_eq (Nat.le_antisymm (wf.next_le_max.trans_eq (congrArg UScalar.val idle).symm) wf.una_le_next)
    text := Nat.pos_of_ne_zero fun none_ => text (UScalar.eq_of_val_eq none_)
    window := rested.window active.2.2.2 four wf live }

/-- The row of the connection before the call. -/
theorem WaitedOn.before (waited : WaitedOn config key cookieKey deviceMtu l es nm)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {i : Usize} {old : conn.Conn Bf Rn}
    (slot : SlotSome mem s i old) (called : slotRecordId i old = nm) :
    Stands (runsLaw laws) old ∧ (old.send_buffer.len ≠ 0#usize → TextRests old) := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨-, _, inv', -⟩ := rel'
  obtain ⟨cs, reads, named, c, _, _, before_, now_, live, ⟨option, first, took⟩, stood⟩ := waited
  have waited := stood.2 _ le_rfl stood.1
  obtain ⟨member, rfl⟩ := open_now reads named now_
  rw [project_append] at reads named inv' now_
  obtain ⟨-, _, whole⟩ := Uniq.current_mem _ _ _ _ before_
  rw [← whole, Uniq.entries_append, List.take_left' rfl] at waited
  obtain ⟨own, reads₀, rows, notBefore, -⟩ := inv.witness
  obtain ⟨own', reads', rows', -, -⟩ := inv'.witness
  obtain ⟨_, _, inc₀, active, called₀, four, rested⟩ :=
    TcpLayerLate.row_before (sameFor_after config l es deviceMtu) reads₀ rows.rows inv'.toRel reads' rows'.rows reads named member live stood.now.1.1 first took
      before_ ⟨⟨waited.1.1, waited.1.2.1⟩, waited.2.2⟩
  obtain rfl := TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff (called₀.trans called.symm)
  obtain rfl := SlotSome.unique slot active.1
  exact row_rests reads₀ rows.rows notBefore active four rested

/-- The row of the connection after the call. -/
theorem WaitedOn.after (waited : WaitedOn config key cookieKey deviceMtu l es nm)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') :
    ∃ i row, SlotSome mem s' i row ∧ slotRecordId i row = nm ∧ TextRests row := by
  obtain ⟨-, _, inv, -⟩ := rel'
  obtain ⟨cs, reads, named, c, _, _, -, now_, live, ⟨option, first, took⟩, stood⟩ := waited
  obtain ⟨member, rfl⟩ := open_now reads named now_
  obtain ⟨own, reads₀, rows, notBefore, -⟩ := inv.witness
  obtain ⟨i, row, inc, active, called, four, text, -⟩ :=
    text_row inv.toRel reads₀ rows.rows reads named member live first took stood.now
  have held := (TcpLayerNothingLeft.all_acked rows.rows active four
    ((Bool.and_eq_true _ _).mp text.1.1).2 text.1.2.1).2.2
  refine ⟨i, row, active.1, called, (row_rests reads₀ rows.rows notBefore active four
    ⟨⟨text.1.1, text.1.2.1⟩, text.2.2⟩).2 fun none_ => ?_⟩
  exact (text.2.1.trans_eq (held.trans (congrArg UScalar.val none_))).false

/-- A call keeps `TextSince` when the row whose text waited through it still counts from the same time. -/
theorem TextSince.of_rows (from_ : TextSince mem s nm since)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm)
    (step : ∀ i old row, SlotSome mem s i old → SlotSome mem s' i row → slotRecordId i old = nm →
      slotRecordId i row = nm → TextRests row → TextFrom old since → TextFrom row since) :
    TextSince mem s' nm since := by
  obtain ⟨i, old, slot, called, from_⟩ := from_
  obtain ⟨_, row, slot', called', rests⟩ := waited.after rel'
  obtain rfl := TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff (called'.trans called.symm)
  exact ⟨_, row, slot', called', step _ old row slot slot' called called' rests from_⟩

/-- A call that keeps the time of each row whose text rests. -/
theorem TextSince.of_resting (from_ : TextSince mem s nm since)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) (kept : RowsRel mem (fun _ => Resting) s s') :
    TextSince mem s' nm since := by
  refine from_.of_rows rel' waited fun i old row slot slot' _ _ rests => ?_
  obtain ⟨_, prior, kept⟩ := kept.back i row slot'
  obtain rfl := SlotSome.unique slot prior
  exact (kept rests).2 since

end TcpTop
