import TcpLayer.Top.Join.ResolutionDeferred
import TcpLayer.Top.Join.ResolutionHost.Frame
import TcpLayer.Effect.Tcp.LayerThenGrows
import TcpLayer.Top.Join.RowsGrown
import TcpLayer.Top.Join.RowsKeptHost
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sent
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareEmitBurstLt
import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRow
import TcpLayer.Top.Join.SentHolder

/-! An emit, and a refusal that loses the prepared segment, keep who holds the row of the segment and
end its wait. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerStepClock (effNow)
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstHost

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem}

/-- After the segment chosen in `chosen` went or was refused: the row is held as it was, or it is the row
of that segment, whoever held it holds it, its connection is the same, and it waits for nothing. -/
def SegmentDone {B E : Type} (chosen : Prepared) (i : Usize) (old row : conn.Conn B E) : Prop :=
  (SameHolder old row ∧ row.incarnation.wait_v6 = old.incarnation.wait_v6) ∨ (chosen = .Row i ∧ HeldAs old row ∧
    TcpEffect.PairKept (fun _ => False) (TcpEffect.pairOf row) (TcpEffect.pairOf old) ∧ row.incarnation.wait_v6 = 0#u128)

theorem SegmentDone.held {B E : Type} {chosen : Prepared} {i : Usize} {old row : conn.Conn B E}
    (done : SegmentDone chosen i old row) : HeldAs old row :=
  done.elim (·.1.toHeldAs) (·.2.1)

theorem SegmentDone.pair {B E : Type} {chosen : Prepared} {i : Usize} {old row : conn.Conn B E}
    (done : SegmentDone chosen i old row) :
    TcpEffect.PairKept (fun _ => False) (TcpEffect.pairOf row) (TcpEffect.pairOf old) :=
  done.elim (·.1.pair) (·.2.2.1)

theorem SegmentDone.trans {B E : Type} {chosen : Prepared} {i : Usize} {a b c : conn.Conn B E}
    (first : SegmentDone chosen i a b) (second : SegmentDone chosen i b c) : SegmentDone chosen i a c := by
  rcases second with ⟨same, mark⟩ | ⟨here, held, pair, none_⟩
  · exact first.imp (fun ⟨earlier, oldMark⟩ => ⟨earlier.trans same, mark.trans oldMark⟩) fun ⟨here, held, pair, none_⟩ =>
      ⟨here, held.trans same.toHeldAs, same.pair.trans pair same.closed, mark.trans none_⟩
  · exact .inr ⟨here, first.held.trans held, pair.trans first.pair held.closed, none_⟩

private theorem RowsRel.then_grown {picked chosen : Prepared} {before middle after : Tcp M Bf Rn Rw Ow}
    (first : RowsRel mem (SegmentDone chosen) before middle) (laws : TcpStorageLaws mem)
    (run : Tcp.grow_sent mem middle picked = ok after) : RowsRel mem (SegmentDone chosen) before after :=
  first.comp (.of_grow_sent laws run) fun _ _ _ _ early ⟨_, _, _, same⟩ =>
    early.trans (.inl (same ▸ ⟨.of_rehoused, rfl⟩))

theorem WaiterKept.of_done {chosen : Prepared} {before after : Tcp M Bf Rn Rw Ow}
    (rows : RowsRel mem (SegmentDone chosen) before after) : WaiterKept mem before after := by
  intro i row present marked
  obtain ⟨old, slot, ⟨same, mark⟩ | ⟨_, _, _, gone⟩⟩ := rows.back i row present
  · exact ⟨old, slot, same.generation, mark⟩
  · exact (marked gone).elim

/-- The write of the segment that `prepare` chose at the same time leaves each row, but `sent` writes the row of that segment. -/
theorem RowsRel.of_written
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {before prepared after : Tcp M Bf Rn Rw Ow}
    {events : List (CallsEv Msg)} {history : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {out out' : Slice U8}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before events history)
    (prep : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, prepared))
    (len : out.length = hd.len.val)
    (run : Tcp.write_chosen mem prepared now out = ok (after, out')) :
    RowsRel mem (fun i old row => row = old ∨ prepared.prepared = .Row i ∧ ∃ time,
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock time old)
        prepared.built time = ok row) prepared after := by
  obtain ⟨_, _, chosen⟩ := prepare_retry_flight_spec now rel prep
  rcases chosen hd rfl with reset | ⟨i, row, selected, present, ready⟩
  · exact .of_rows (fun _ _ => .inl rfl) (write_chosen_reset_progress mem prepared after now out out' reset run).rows
  · obtain ⟨_, _, _, observed⟩ := present
    obtain ⟨_, sentRow, read, _, sent, _, write, _⟩ :=
      write_chosen_row_spec mem laws.rows prepared after now out out' i row selected observed
        (fun written bytes native => write_ok_of_built _ _ _ _ row prepared.built.plan
          prepared.built out bytes written ready.cold_tx_sound ready.tx_ok ready.built_ok
          (by rw [len, ready.len_eq]) native) run
    exact .of_write laws read write (fun _ _ => .inl rfl) (.inr ⟨selected, _, sent⟩)

/-- The rows after an emit of the segment that `prepare` chose at the same time. -/
theorem RowsRel.of_emit
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {before prepared after : Tcp M Bf Rn Rw Ow}
    {events : List (CallsEv Msg)} {history : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {out out' : Slice U8}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before events history)
    (prep : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, prepared))
    (len : out.length = hd.len.val)
    (run : (tcpTakes mem).LayerInst.emit prepared now out = ok (after, out')) :
    RowsRel mem (SegmentDone prepared.prepared) prepared after := by
  obtain ⟨_, write, grow⟩ := TcpEffect.Tcp.layer_emit_ok.mp run
  refine RowsRel.then_grown ?_ laws grow
  exact (RowsRel.of_written rel prep len write).mono fun _ _ _ => .imp (fun same => same ▸ ⟨.refl _, rfl⟩)
    fun ⟨selected, _, sent⟩ =>
      have pair := pairKept_of_sent sent
      ⟨selected, { (HeldFront.of_sent sent).toHeldAs with }, ⟨pair.live, pair.owes⟩, TcpLayerSentFrame.sent_ends_wait sent⟩

/-- What a refusal that loses the segment chosen in `s` makes of each row: nothing, a lower send MSS, or, of the row of that
segment, the row that `sent` leaves, with the marks of the refusal, taken back as `unsent` takes it back. -/
def RefusedSent (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (i : Usize) (old row : conn.Conn Bf Rn) :
    Prop :=
  row = old ∨
  (∃ cap, icmp.Conn.limit_segment mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst old (.Segment cap) 0#u16 0#u16 = ok row) ∨
  s.prepared = .Row i ∧ ∃ (marks : TcpLayerSentFrame.SendFields) (sent : conn.Conn Bf Rn),
    output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built s.clock =
      ok sent ∧
    row = unsentAfterSent (planOccupies s.built.plan) (marks.sent.row sent)

/-- `unsent_chosen` on the host with its chosen row marked. -/
private theorem RowsRel.of_unsent_marked (laws : TcpStorageLaws mem) {before marked after : Tcp M Bf Rn Rw Ow}
    {now : U64} {i : Usize} {row : conn.Conn Bf Rn} (marks : TcpLayerSentFrame.SendFields)
    (selected : before.prepared = .Row i) (selected' : marked.prepared = .Row i) (built : marked.built = before.built)
    (settled : effNow marked now = before.clock) (rowNow : row.now = before.clock)
    (observed : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i = ok (some row))
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count marked.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows)
    (reads : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row marked.rows j =
      if j = i then ok (some (marks.row row)) else
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows j)
    (run : Tcp.unsent_chosen mem marked now = ok after) : RowsRel mem (RefusedSent mem before) before after := by
  obtain ⟨back, _, edit, sent, _, write, _⟩ :=
    unsent_chosen_row_spec mem laws.rows marked after now i _ selected' ((reads i).trans (ite_eq_left rfl)) run
  rw [settled, built, rowAtClock_same (row := marks.row row) rowNow] at sent
  obtain ⟨sentRow, native, rfl⟩ := TcpLayerSentFrame.sent_of_fields marks sent
  obtain ⟨count', reads'⟩ := laws.rows.2.1 marked.rows i _ back edit
    (unsentAfterSent (planOccupies marked.built.plan) (marks.sent.row sentRow))
  refine .of_reads (fun _ _ => .inl rfl) (by rw [write]; exact count'.trans count) fun j => ?_
  rw [write]
  by_cases here : j = i
  · subst here
    exact .inr ⟨row, _, observed, (reads' j).trans (ite_eq_left rfl),
      .inr (.inr ⟨selected, marks, sentRow, native, by rw [built]⟩)⟩
  · exact .inl ((reads' j).trans ((ite_eq_right here).trans ((reads j).trans (ite_eq_right here))))

section refused

variable {config : TcpHostConfig} {key : Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {before prepared after : Tcp M Bf Rn Rw Ow} {events suffix : List (CallsEv Msg)} {history : List LayerEv}
  {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {why : fictionet_interface_datagrams.SendRefusal}

/-- The rows after a refusal that loses the segment that `prepare` chose at the same time. -/
theorem RowsRel.of_refused (lost : ¬ TcpEffect.PutsOff prepared why)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before events history)
    (prep : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, prepared))
    (nextRel : TcpTopRel mem laws config key cookieKey deviceMtu prepared (events ++ suffix) history)
    (run : TcpEffect.Tcp.refusedChosen mem prepared now why = ok after) :
    RowsRel mem (RefusedSent mem prepared) prepared after := by
  obtain ⟨_, _, readChosen⟩ := prepare_retry_flight_spec now rel prep
  rcases readChosen hd rfl with reset | ⟨i, row, selected, present, ready⟩
  · have native : Tcp.unsent_chosen mem prepared now = ok after :=
      (TcpEffect.Tcp.refused_not_row mem prepared now why fun _ row => nomatch reset.symm.trans row).symm.trans run
    exact .of_rows (fun _ _ => .inl rfl) (unsent_chosen_reset_progress mem prepared after now reset native).rows
  have rowNow := (TcpLayerTopTimersRowEmit.ChosenRow.of_prepare now hd i rel prep selected nextRel row present).rowNow
  have settled := (TcpLayerTopTimersRowTwLive.prepare_row_tw_live rel prep selected).1
  have ⟨_, _, _, observed⟩ := present
  obtain ⟨_, back, read, edit⟩ := laws.read_row_mut prepared.rows i
  obtain rfl := Library.ok_inj (read.symm.trans observed)
  have marked (marks : TcpLayerSentFrame.SendFields) := laws.rows.2.1 prepared.rows i row back edit (marks.row row)
  cases why with
  | Arguments | NoRoute => exact (lost ⟨⟨i, selected⟩, by simp⟩).elim
  | LocalNetwork =>
    refine .of_unsent_marked laws {} selected selected rfl settled rowNow observed rfl (fun j => ?_) run
    split
    · rename_i here; rw [here]; exact observed
    · rfl
  | AddressUnreachable6 =>
    let marks : TcpLayerSentFrame.SendFields :=
      { waitToken := some 0#u128, softError := some .ADDRESS_UNREACHABLE6, markChanged := true
        reports := some (TcpEffect.failedResolutionRow row).reports }
    exact .of_unsent_marked laws marks selected
      (marked := { prepared with
        rows := back (some (marks.row row))
        reports_owed := prepared.reports_owed || (TcpEffect.failedResolutionRow row).reports.pending })
      selected rfl settled rowNow observed (marked marks).1 (marked marks).2
      ((TcpEffect.Tcp.refused_unreachable_row mem prepared now selected edit).symm.trans run)
  | TooLarge limit =>
    obtain ⟨checked, limitRun, _, action⟩ := too_large_chosen_row_readback selected edit run
    split at action
    · obtain ⟨⟨_, _⟩, clock, action⟩ := Library.bind_ok_inv action
      simp only [uncurry_apply_pair] at action
      obtain rfl := Library.ok_inj action
      rw [TcpLayerStepClock.step_clock_eq] at clock
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj clock
      exact .of_write laws edit (row := checked) (by unfold TcpLayerStepClock.stepped; split <;> rfl)
        (fun _ _ => .inl rfl) (.inr (.inl ⟨limit, limitRun⟩))
    · rename_i same
      obtain ⟨_, _, rows, _⟩ := nextRel.witness
      obtain ⟨_, _, matched, _⟩ := ((rows.slot_wf i row present).connected ready.live).matched
      obtain ⟨pathMss, rfl⟩ := TcpEffect.limit_segment_kept limitRun same (matched.smss_le_send_mss ready.live)
      exact .of_unsent_marked laws { pathMss := some pathMss } selected
        (marked := { prepared with rows := back (some { row with incarnation.send_cold.path_mss := pathMss }) })
        selected rfl settled rowNow observed (marked { pathMss := some pathMss }).1
        (marked { pathMss := some pathMss }).2 action

theorem RefusedSent.refused {s : Tcp M Bf Rn Rw Ow} {i : Usize} {old row : conn.Conn Bf Rn}
    (sent : RefusedSent mem s i old row) : SegmentDone s.prepared i old row := by
  rcases sent with rfl | ⟨_, limited⟩ | ⟨selected, _, _, sent, rfl⟩
  · exact .inl ⟨.refl _, rfl⟩
  · obtain ⟨_, _, _, _, rfl, _⟩ := segment_limit_written limited
    exact .inl ⟨.of_waiter (by keeps_row), rfl⟩
  · have pair := pairKept_of_sent sent
    exact .inr ⟨selected, { HeldFront.of_sent sent with }, ⟨pair.live, pair.owes⟩, rfl⟩

/-- The rows after a refusal of the segment that `prepare` chose at the same time. -/
theorem RowsRel.of_unsent
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before events history)
    (prep : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, prepared))
    (nextRel : TcpTopRel mem laws config key cookieKey deviceMtu prepared (events ++ suffix) history)
    (run : (tcpTakes mem).LayerInst.unsent prepared now why = ok after) :
    RowsRel mem (SegmentDone prepared.prepared) prepared after := by
  obtain ⟨_, refuse, grow⟩ := TcpEffect.Tcp.layer_unsent_ok.mp run
  refine RowsRel.then_grown ?_ laws grow
  by_cases waits : TcpEffect.PutsOff prepared why
  · exact (RowsRel.of_prepared_deferred rel prep
      ((TcpEffect.Tcp.refused_puts_off waits).symm.trans refuse)).mono fun _ _ _ => .inl
  · exact (RowsRel.of_refused waits rel prep nextRel refuse).mono fun _ _ _ => RefusedSent.refused

end refused

#print axioms RowsRel.of_emit

end TcpLayerTopJoin
