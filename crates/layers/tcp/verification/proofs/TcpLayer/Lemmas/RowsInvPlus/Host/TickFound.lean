import LayerOnTime
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.RowsInvPlus.Host.DueRow
import TcpLayer.Lemmas.RowsInvPlus.Host.Lives
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SlotUpdate
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Calm
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Due
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Ecn
import TcpLayer.Lemmas.Timers.Quiet.ResetPrepared
import TcpLayer.Top.Join.WaitersHeld

/-! # The due timers of the row that a segment is for, before the segment is answered

They log nothing, or no reply and no reset and the row lives on, or the row's record is one that a timer may end.
A reset that the row owes afterwards is one of a keep-alive that gives up. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusPrepare TcpLayerTickRowForTake
open TcpLayerTopCloseArriveCommon TcpLayerTopTimersProgressWrap
open TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusHost

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s t : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv} {found : Option Usize} {now : U64}

/-- The row found holds a connection whose record a timer may end. -/
def FoundMayEnd (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow)
    (l : List (CallsEv Msg)) (found : Option Usize) : Prop :=
  ∃ i row cs, found = some i ∧ SlotSome mem s i row ∧ HasFourTuple row.state ∧
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey) ∧ RowsInv mem laws config key cookieKey deviceMtu s cs l ∧
    RowMayEnd laws deviceMtu cs l i row

/-- The row found holds a connection in `s`, and in `t` it still does, after its due timers. -/
def FoundLives (mem : memory.Memory M Bf Rn Rw Ow) (s t : Tcp M Bf Rn Rw Ow) (found : Option Usize) (now : U64) : Prop :=
  ∃ i row row1, found = some i ∧ SlotSome mem s i row ∧ HasFourTuple row.state ∧ SlotSome mem t i row1 ∧
    row1.ends = row.ends ∧ Lives row1 now

/-- What the due timers of the row found left behind. -/
structure Ticked (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (s t : Tcp M Bf Rn Rw Ow)
    (l es : List (CallsEv Msg)) (h : List LayerEv) (found : Option Usize) : Prop where
  rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu t (l ++ es) h
  at_ : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val es
  fine : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es s.clock.val s.clock.val
  clock : t.clock = s.clock
  owed : t.owed = s.owed
  owed_len : t.owed_len = s.owed_len
  owes : ∀ i row, SlotSome mem t i row → row.reset ≠ .None → OwesReset mem s s.clock
  record : FoundMayEnd mem laws config key cookieKey deviceMtu s l found ∨
    owedState (l ++ es) = owedState l ∧ (es = [] ∨ FoundLives mem s t found s.clock)
  retired : RetiresWaits mem s t es

private theorem ticked_quiet (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu t l h) (clock : t.clock = s.clock)
    (owed : t.owed = s.owed) (owed_len : t.owed_len = s.owed_len)
    (owes : ∀ i row, SlotSome mem t i row → row.reset ≠ .None → OwesReset mem s s.clock)
    (retired : RetiresWaits mem s t []) :
    Ticked mem laws config key cookieKey deviceMtu s t l [] h found where
  rel := (List.append_nil l).symm ▸ rel
  at_ := fun _ there => absurd there List.not_mem_nil
  fine := fun fine => (List.append_nil l).symm ▸ fine
  clock
  owed
  owed_len
  owes
  record := .inr ⟨by rw [List.append_nil], .inl rfl⟩
  retired

/-- The row that the segment is for runs its due timers. -/
theorem step_tick_found (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key cookieKey deviceMtu) (found : Option Usize) :
    ∃ t es, TcpEffect.tickFound mem s s.clock found = ok t ∧
      Ticked mem laws config key cookieKey deviceMtu s t l es h found := by
  match found with
  | none => exact ⟨s, [], rfl, ticked_quiet H rfl rfl rfl
      (fun i row slot reset => ⟨i, row, slot, .inl reset⟩) (.of_stable (.of_rows (fun _ _ => rfl) rfl))⟩
  | some i =>
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  obtain ⟨count, counted, -⟩ := rows.1.count_ok
  obtain ⟨_ | row, back, read, mutable⟩ := laws.rows.1 s.rows i
  · refine ⟨s, [], ?_, ticked_quiet H rfl rfl rfl
      (fun i row slot reset => ⟨i, row, slot, .inl reset⟩) (.of_stable (.of_rows (fun _ _ => rfl) rfl))⟩
    simp only [TcpEffect.tickFound, (tick_row_for_take_effect mem s i s.clock _ _).mpr (.vacant mutable), bind_ok,
      uncurry_apply_pair, laws.rows.2.2.2 s.rows i _ mutable]
  have inside : i.val < count.val := by
    by_contra outside
    cases Library.ok_inj ((laws.rows.2.2.1 s.rows count i counted (Nat.le_of_not_lt outside)).symm.trans read)
  have slot : SlotSome mem s i row := ⟨count, counted, inside, read⟩
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs H.clock_inv H.host_queue rows.1 notBefore due slot
  -- The other rows are as they were, and this one owes no reset but one of its keep-alive.
  have owes {row1 : conn.Conn Bf Rn} (one : row1.reset = row.reset ∨ TcpLayerTopTimersTickReset.GivesUp row s.clock)
      (j : Usize) (other : conn.Conn Bf Rn)
      (slot' : SlotSome mem (raiseFlags row1 { s with rows := back (some row1) }) j other) (reset : other.reset ≠ .None) :
      OwesReset mem s s.clock := by
    rcases (TcpLayerTopTimersTickFrame.slot_cases (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) mutable) slot
      j other).mp slot' with ⟨rfl, rfl⟩ | ⟨-, before⟩
    · exact ⟨_, row, slot, one.imp (fun same none_ => reset (same.trans none_)) id⟩
    · exact ⟨_, _, before, .inl reset⟩
  have retiredOfWrite {row1 : conn.Conn Bf Rn} {events : List (CallsEv Msg)}
      (ended : SlotSome mem (raiseFlags row1 { s with rows := back (some row1) }) i row1 →
        row1.incarnation.state ≠ .Closed → row1.incarnation.wait_v6 ≠ row.incarnation.wait_v6 →
          ReturnedToListen (slotRecordId i row) events) :
      RetiresWaits mem s (raiseFlags row1 { s with rows := back (some row1) }) events := by
    intro j old current earlier later id live changed
    rcases (TcpLayerTopTimersTickFrame.slot_cases (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) mutable) slot
      j current).mp later with ⟨rfl, rfl⟩ | ⟨-, same⟩
    · obtain rfl := SlotSome.unique slot earlier
      exact .inl (id.symm ▸ ended later live changed)
    · obtain rfl := SlotSome.unique earlier same
      exact (changed rfl).elim
  by_cases reached : TcpLayerTopTimersTickEarly.TickDue row s.clock
  · obtain ⟨row1, back', closed, _, tick, mutable', run, -, rfl⟩ :=
      TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s s.clock inv slot reached
    cases Library.ok_inj (mutable.symm.trans mutable')
    have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv reached
    have owes := owes ((TcpLayerTopTimersTickReset.tick_reset (TcpLayerTopTimersTickCloseRow.tick_premises inv four)
      tick).symm.imp And.right And.left)
    have ran : TcpEffect.tickFound mem s s.clock (some i) = ok (raiseFlags row1 { s with rows := back (some row1) }) := by
      simp only [TcpEffect.tickFound, run, bind_ok, uncurry_apply_pair]
    have retired {events} (logged : TcpLayerTopTimersTickRelOut.TickReturnLogged mem
        (raiseFlags row1 { s with rows := back (some row1) }) i (slotRecordId i row) s.clock events) :
        RetiresWaits mem s (raiseFlags row1 { s with rows := back (some row1) }) events := by
      refine retiredOfWrite fun selected live changed => ?_
      have listens := ((TcpEffect.tick_marker tick).resolve_left changed).resolve_left live
      obtain ⟨tag, member, event⟩ := logged row1 selected listens
      exact ⟨tag, member, by rw [event]; exact .timeout _⟩
    by_cases ends : RowMayEnd laws deviceMtu cs l i row
    · obtain ⟨-, es, returned, rel, at_, -, cs', reads', rows', notBefore', due', -, fine⟩ := tick_row_due_records_plus H.toRel reads
        rows notBefore due slot run reached (rows.2.records i row slot).orphan_deadline fun _ => deferred
      exact ⟨_, es, ran, ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs', reads', rows', notBefore', due'⟩, rel.only_logged,
        rel.opened⟩, at_, fine, rfl, rfl, rfl, owes, .inl ⟨i, row, cs, rfl, slot, four, reads, rows.1, ends⟩,
        retired returned⟩
    have stays : closed = false := Bool.eq_false_iff.mpr fun closes => ends <|
      rowMayEnd_of_closed H.toRel reads rows slot four (closes ▸ run)
    have open_ : row.state ≠ .TimeWait := fun waits => ends (rowMayEnd_of_timeWait four waits)
    have lives (out : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey deviceMtu s l h i row s.clock
        closed (raiseFlags row1 { s with rows := back (some row1) })) (state : IsLiveState row.state)
        (wake : row.timers.wake.val ≤ s.clock.val ∧ row.timers.wake.val < seq.FAR.val) (same : row1.ends = row.ends) :
        FoundLives mem s (raiseFlags row1 { s with rows := back (some row1) }) (some i) s.clock := by
      obtain ⟨_, _, _, _, _, _, row', slot', closes, states⟩ := out
      rcases (TcpLayerTopTimersTickFrame.slot_cases (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) mutable) slot
        i row').mp slot' with ⟨-, rfl⟩ | ⟨other, -⟩
      swap
      · exact absurd rfl other
      refine ⟨i, row, _, rfl, slot, four, slot', same, lives_of_tick inv state wake tick (states.resolve_right ?_)⟩
      rintro (gone | ⟨half, -⟩)
      · cases stays.symm.trans (closes.mpr gone)
      · rw [half] at state
        exact state.elim id nofun
    rcases due_row_cases H.toRel reads rows notBefore due slot reached with plain | ⟨release, first⟩ | may
    · by_cases opening : row.state = .SynSent ∨ row.state = .SynReceived
      · -- A row that waits for the acknowledgment of its SYN probes no window.
        have calm : TcpLayerTopTimersTickCalm.TickCalm row s.clock := ⟨plain, fun _ _ ⟨_, _, past, _⟩ =>
          Nat.ne_of_gt past (congrArg UScalar.val ((inv.syn_una_iss_sync four).1 opening))⟩
        obtain ⟨_, rel, rows', notBefore', due'⟩ := tick_row_out_calm_plus H.toRel reads rows notBefore due rfl slot
          reached (calm.withNow _) run
        have main := TcpLayerTopTimersTickCalm.tick_calm_main inv four rfl calm tick
        have state := (TcpLayerTopTimersTickCalm.slotInv_plain_main inv four rfl main).2.1
        have selected := TcpLayerTopTimersTickRelOut.slotSome_of_slotUpdate
          (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) mutable) slot
        have stable := retired (events := []) fun _ there listens => by
          obtain rfl := SlotSome.unique selected there
          exact (TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft four (state.symm.trans listens)).elim
        exact ⟨_, [], ran, ticked_quiet ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs, reads, rows', notBefore', due'⟩,
          rel.only_logged, rel.opened⟩ rfl rfl rfl owes stable⟩
      · obtain ⟨out, es, returned, rel, at_, -, cs', reads', rows', notBefore', due', -, fine, owed⟩ := tick_row_out_plain_plus
          H.toRel reads rows notBefore due rfl slot reached plain run
        exact ⟨_, es, ran, ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs', reads', rows', notBefore', due'⟩,
          rel.only_logged, rel.opened⟩, at_, fine, rfl, rfl, rfl, owes, .inr ⟨owed stays, .inr (lives out
            (isLiveState_of_four four open_ opening) (TcpLayerTopTimersTickRelCalm.finite_wake_before_close inv reached
              plain.timeWait plain.orphan) (ends_of_plain_tick inv four plain tick))⟩, retired returned⟩
    · obtain ⟨out, es, returned, rel, at_, -, fine, -, cs', reads', rows', notBefore', due', -, owed⟩ :=
        tick_row_out_ecn_release_plus H.toRel reads rows notBefore due rfl slot mutable release first
          ((TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s.clock).trans tick) run
      have opening : ¬ (row.state = .SynSent ∨ row.state = .SynReceived) := fun is => Bool.false_ne_true <|
        ((TcpLayerTopTimersTickRecordInputs.ecnRelease_reads_of_rowsInvPlus rows slot release first).1
          (is.imp_right .inl) ((inv.syn_una_iss_sync four).1 is)).1.symm.trans release.timer_held
      exact ⟨_, es, ran, ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs', reads', rows', notBefore', due'⟩, rel.only_logged,
        rel.opened⟩, at_, fine, rfl, rfl, rfl, owes, .inr ⟨owed stays, .inr (lives out
          (isLiveState_of_four four open_ opening) release.wake_due (ends_of_release inv release first tick))⟩,
        retired returned⟩
    · exact absurd may ends
  · have run := tick_row_for_take_spec mem s i s.clock row _ back mutable
      (tickRun_quiet _ _ _ _ row s.clock (fun wake => reached (.inl wake)) fun far => reached (.inr (.inr far)))
    have now : (if s.clock > row.now then s.clock else row.now) = s.clock := by
      have := H.clock_inv.row_now_le i row slot
      split
      · rfl
      · scalar_tac
    rw [now] at run
    have kept := rel_row_now_bump_plus H.toRel reads rows notBefore due slot
      (TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) mutable)
      (fun owed => by simp [raiseFlags, owed]) (fun owed => by simp [raiseFlags, owed])
      (H.clock_inv.row_now_le i row slot) rfl
    exact ⟨_, [], by simp only [TcpEffect.tickFound, run, bind_ok, uncurry_apply_pair],
      ticked_quiet kept rfl rfl rfl (owes (.inl rfl))
        (retiredOfWrite fun _ _ changed => (changed rfl).elim)⟩

end TcpLayerTopRowsInvPlusHost
