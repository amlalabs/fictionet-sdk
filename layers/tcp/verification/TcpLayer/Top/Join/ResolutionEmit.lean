import TcpLayer.Effect.Output.SentShut
import TcpLayer.Top.Join.RowsKeptHost
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sent
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareEmitBurstLt

/-! A successful emit keeps who holds its row, with its waiter. Refusal of the
prepared segment clears that row's waiter. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerStepClock (effNow)
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstHost

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem}

/-- A commit of a row whose send side is over leaves it over. -/
private theorem SendShut.commit {row next : conn.Conn Bf Rn} {built : output.Built} {clock now : U64}
    (post : TcpLayerTopTimersRowEmit.SentCorePreserved (rowAtClock clock row) next)
    (sent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock clock row) built now = ok next)
    (over : TcpEffect.SendShut row) : TcpEffect.SendShut next :=
  TcpEffect.sent_shut post.state_step sent (by unfold rowAtClock; exact over)

/-- A row that sends a segment is not CLOSED. -/
private theorem not_closed {row : conn.Conn Bf Rn} (live : HasFourTuple row.state) :
    row.incarnation.state ≠ .Closed := fun closed => by
  change HasFourTuple row.incarnation.state at live
  rw [closed] at live
  exact live

/-- A commit of a CLOSED row leaves it CLOSED. -/
private theorem closed_commit {row next : conn.Conn Bf Rn} {clock : U64}
    (post : TcpLayerTopTimersRowEmit.SentCorePreserved (rowAtClock clock row) next)
    (over : row.incarnation.state = .Closed) : next.incarnation.state = .Closed := by
  have was : (rowAtClock clock row).incarnation.state = .Closed := by unfold rowAtClock; exact over
  rcases post.state_step with same | ⟨from_, _⟩ | ⟨from_, _⟩ | ⟨from_, _⟩
  · exact same.trans was
  all_goals exact nomatch from_.symm.trans was

/-- A row that sends a segment does not come to LISTEN. -/
private theorem past_listen_commit {row next : conn.Conn Bf Rn} {clock : U64} (live : HasFourTuple row.state)
    (post : TcpLayerTopTimersRowEmit.SentCorePreserved (rowAtClock clock row) next) : TcpEffect.ListenEmpty next :=
  fun listening => by
    have past : (rowAtClock clock row).incarnation.state ≠ .Listen := by
      unfold rowAtClock
      intro was
      change HasFourTuple row.incarnation.state at live
      rw [was] at live
      exact live
    rcases post.state_step with same | ⟨_, to_⟩ | ⟨_, to_⟩ | ⟨_, to_⟩
    · exact (past (same.symm.trans listening)).elim
    all_goals exact nomatch to_.symm.trans listening

theorem RowsKept.of_emit
    {config : memory.Config} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {before prepared after : Tcp M Bf Rn Rw Ow} {origin : Tcp M Bf Rn Rw Ow}
    {events suffix : List (CallsEv Msg)} {history : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8}
    (held : RowsKept mem origin prepared)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before events history)
    (prep : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, prepared))
    (nextRel : TcpTopRel mem laws config key cookieKey deviceMtu prepared (events ++ suffix) history)
    (len : out.length = hd.len.val)
    (run : (tcpTakes mem).LayerInst.emit prepared now out = ok (after, out')) :
    RowsKept mem origin after := by
  change Tcp.write_chosen mem prepared now out = ok (after, out') at run
  obtain ⟨_, _, chosen⟩ := prepare_retry_flight_spec now rel prep
  rcases chosen hd rfl with reset | ⟨i, row, selected, present, ready⟩
  · exact held.of_same_rows (write_chosen_reset_progress mem prepared after now out out' reset run).rows
  · have keepSlot := present
    obtain ⟨_, _, _, observed⟩ := present
    obtain ⟨_, sentRow, read, _, sent, _, write, _⟩ :=
      write_chosen_row_spec mem laws.rows prepared after now out out' i row selected observed
        (fun written bytes native => write_ok_of_built _ _ _ _ row prepared.built.plan
          prepared.built out bytes written ready.cold_tx_sound ready.tx_ok ready.built_ok
          (by rw [len, ready.len_eq]) native) run
    have flight : RowFlightWf (runsLaw laws) row := by
      obtain ⟨_, _, rows, _⟩ := nextRel.witness
      exact (rows.slot_wf i row keepSlot).planning.bounds
    have post := (TcpLayerTopTimersRowEmit.prepared_sent_post_of_run now hd rel prep
      nextRel selected keepSlot flight sent).1
    have token := TcpLayerSentFrame.sent_keeps_waiter sent
    have kept : SameHolder row sentRow :=
      ⟨⟨post.generation_eq, post.orphaned_eq, SendShut.commit (mem := mem) post sent,
        closed_commit post, fun over => (not_closed ready.live over).elim,
        fun _ => past_listen_commit ready.live post⟩, .inr token⟩
    exact held.of_row_write laws read write kept

/-- What the commit of the prepared row `row` keeps of who holds it. -/
private abbrev CommitKeeps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (row : conn.Conn Bf Rn) : Prop :=
  ∀ next, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (rowAtClock (effNow s now) { row with incarnation.wait_v6 := 0#u64 }) s.built (effNow s now) =
        ok next → HeldAs row next

/-- After a refusal of the segment chosen in `chosen`: the row is held as it was, or it is the row
of that segment, whoever held it holds it, and it waits for nothing. -/
def RefusedRow {B E : Type} (chosen : Prepared) (i : Usize) (old row : conn.Conn B E) : Prop :=
  SameHolder old row ∨ (chosen = .Row i ∧ HeldAs old row ∧ row.incarnation.wait_v6 = 0#u64)

theorem RefusedRow.held {B E : Type} {chosen : Prepared} {i : Usize} {old row : conn.Conn B E}
    (refused : RefusedRow chosen i old row) : HeldAs old row :=
  refused.elim (·.toHeldAs) (·.2.1)

theorem RefusedRow.trans {B E : Type} {chosen : Prepared} {i : Usize} {a b c : conn.Conn B E}
    (first : RefusedRow chosen i a b) (second : RefusedRow chosen i b c) : RefusedRow chosen i a c := by
  rcases second with same | ⟨here, held, none_⟩
  · refine first.imp (·.trans same) fun ⟨here, held, none_⟩ => ⟨here, held.trans same.toHeldAs, ?_⟩
    exact same.marker.elim (·.2) (·.trans none_)
  · exact .inr ⟨here, first.held.trans held, none_⟩

include laws in
private theorem RowsRel.of_unsent_chosen
    {before after : Tcp M Bf Rn Rw Ow} {now : U64}
    (chosen : before.prepared = .Reset ∨ ∃ i row, before.prepared = .Row i ∧ SlotSome mem before i row ∧
      HasFourTuple row.state ∧ CommitKeeps mem before now row)
    (run : Tcp.unsent_chosen mem before now = ok after) :
    RowsRel mem (RefusedRow before.prepared) before after := by
  rcases chosen with reset | ⟨i, row, selected, present, live, commit⟩
  · exact (RowsKept.of_rows (unsent_chosen_reset_progress mem before after now reset run).rows).mono
      fun _ _ _ => .inl
  · obtain ⟨_, _, _, observed⟩ := present
    obtain ⟨_, sentRow, read, sent, _, write, _⟩ :=
      unsent_chosen_row_spec mem laws.rows before after now i row selected observed run
    have token : sentRow.incarnation.wait_v6 = 0#u64 := TcpLayerSentFrame.sent_keeps_waiter sent
    have ⟨generation, orphaned, shut, closed, _, listening⟩ := commit sentRow sent
    exact .of_write laws read write (fun _ row => .inl (.refl row))
      (.inr ⟨selected, ⟨generation, orphaned, shut, closed,
        fun over => (not_closed live over).elim, listening⟩, token⟩)

private theorem slot_after_write
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize} {row next : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (laws : TcpStorageLaws mem) (present : SlotSome mem before i row)
    (edit : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows i =
      ok (some row, back))
    (write : after.rows = back (some next)) : SlotSome mem after i next := by
  obtain ⟨count, counted, inside, _⟩ := present
  obtain ⟨newCount, readBack⟩ := laws.write_row_mut before.rows i row back edit next
  refine ⟨count, ?_, inside, ?_⟩
  · rw [write]; exact newCount.trans counted
  · rw [write, readBack i, ite_eq_left rfl]

theorem RowsRel.of_unsent
    {config : memory.Config} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {before prepared after : Tcp M Bf Rn Rw Ow}
    {events suffix : List (CallsEv Msg)} {history : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before events history)
    (prep : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, prepared))
    (nextRel : TcpTopRel mem laws config key cookieKey deviceMtu prepared (events ++ suffix) history)
    (run : (tcpTakes mem).LayerInst.unsent prepared now why = ok after) :
    RowsRel mem (RefusedRow prepared.prepared) prepared after := by
  obtain ⟨_, _, readChosen⟩ := prepare_retry_flight_spec now rel prep
  have chosen := readChosen hd rfl
  -- A commit of the prepared row, with other resolution fields or path MSS, keeps its holder.
  have commits : ∀ {i row}, prepared.prepared = .Row i → SlotSome mem prepared i row → HasFourTuple row.state →
      ∀ pathMss soft changed reports next, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (rowAtClock (effNow prepared now) { row with incarnation.send_cold.path_mss := pathMss, incarnation.wait_v6 := 0#u64, incarnation.soft_error := soft, changed, reports })
        prepared.built (effNow prepared now) = ok next → HeldAs row next := by
    intro i row selected present live pathMss soft changed reports next sent
    have post := (TcpLayerTopTimersRowEmit.prepared_sent_post_of_run_resolution_fields now hd rel prep
      nextRel selected present (by
        obtain ⟨_, _, rows, _⟩ := nextRel.witness
        exact (rows.slot_wf i row present).planning.bounds) pathMss 0#u64 soft changed reports sent).1
    exact ⟨post.generation_eq, post.orphaned_eq, fun over => SendShut.commit (mem := mem) post sent over,
      fun over => closed_commit post over, fun over => (not_closed live over).elim,
      fun _ => past_listen_commit (row := { row with
        incarnation.send_cold.path_mss := pathMss, incarnation.wait_v6 := 0#u64,
        incarnation.soft_error := soft, changed, reports }) live post⟩
  have ready : prepared.prepared = .Reset ∨
      ∃ i row, prepared.prepared = .Row i ∧ SlotSome mem prepared i row ∧ HasFourTuple row.state := by
    rcases chosen with reset | ⟨i, row, selected, present, ready⟩
    · exact Or.inl reset
    · exact Or.inr ⟨i, row, selected, present, ready.live⟩
  cases why with
  | Arguments | NoRoute | LocalNetwork =>
    refine .of_unsent_chosen (laws := laws) (ready.imp_right ?_) run
    rintro ⟨i, row, selected, present, live⟩
    exact ⟨i, row, selected, present, live,
      commits selected present live row.incarnation.send_cold.path_mss row.incarnation.soft_error row.changed
        row.reports⟩
  | AddressUnreachable6 =>
    rcases ready with reset | ⟨i, row, selected, present, live⟩
    · have native := (TcpEffect.Tcp.layer_unsent_not_row mem prepared now .AddressUnreachable6
        (fun _ conflict => by rw [reset] at conflict; cases conflict)).symm.trans run
      exact .of_unsent_chosen (laws := laws) (Or.inl reset) native
    · obtain ⟨_, back, read, edit⟩ := laws.read_row_mut prepared.rows i
      have atRow := present
      obtain ⟨_, _, _, observed⟩ := atRow
      obtain rfl := Library.ok_inj (read.symm.trans observed)
      let next := TcpEffect.failedResolutionRow row
      let marked : Tcp M Bf Rn Rw Ow :=
        { prepared with rows := back (some next), reports_owed := prepared.reports_owed || next.reports.pending }
      have marks : RowsRel mem (RefusedRow prepared.prepared) prepared marked :=
        .of_write laws edit rfl (fun _ row => .inl (.refl row))
          (.inr ⟨selected, ⟨rfl, rfl, id, id, fun _ => id, id⟩, rfl⟩)
      have slot : SlotSome mem marked i next := slot_after_write laws present edit rfl
      have native : Tcp.unsent_chosen mem marked now = ok after :=
        (TcpEffect.Tcp.layer_unsent_unreachable_row mem prepared now selected edit).symm.trans run
      exact marks.comp (RowsRel.of_unsent_chosen (laws := laws) (Or.inr ⟨i, next, selected, slot, live,
        fun last sent => by
          have ⟨generation, orphaned, shut, closed, _, listening⟩ :=
            commits selected present live _ _ _ _ last sent
          exact ⟨generation, orphaned, shut, closed, fun over => (not_closed live over).elim,
            listening⟩⟩) native) fun _ _ _ _ => .trans
  | TooLarge limit =>
    change Tcp.too_large_chosen mem prepared now (.Segment limit) = ok after at run
    rcases ready with reset | ⟨i, row, selected, present, live⟩
    · rw [TcpEffect.Tcp.too_large_chosen_eq, reset] at run
      exact .of_unsent_chosen (laws := laws) (Or.inl reset) run
    · obtain ⟨_, back, read, edit⟩ := laws.read_row_mut prepared.rows i
      have atRow := present
      obtain ⟨_, _, _, observed⟩ := atRow
      obtain rfl := Library.ok_inj (read.symm.trans observed)
      obtain ⟨checked, limitRun, _, action⟩ := too_large_chosen_row_readback selected edit run
      have kept : TcpEffect.Keeps checked row := by
        obtain ⟨_, _, _, _, shaped, _⟩ := segment_limit_written limitRun
        rw [shaped]
        keeps_row
      split at action
      · obtain ⟨⟨_, _⟩, clock, action⟩ := Library.bind_ok_inv action
        simp only [uncurry_apply_pair] at action
        obtain rfl := Library.ok_inj action
        exact ((RowsKept.of_write laws edit rfl (.of_waiter kept)).of_step_clock clock).mono fun _ _ _ => .inl
      · rename_i same
        obtain ⟨_, _, rows, _⟩ := nextRel.witness
        obtain ⟨_, _, matched, _⟩ := ((rows.slot_wf i row present).connected live).matched
        obtain ⟨pathMss, rfl⟩ := TcpEffect.limit_segment_kept limitRun same (matched.smss_le_send_mss live)
        let limited : Tcp M Bf Rn Rw Ow :=
          { prepared with rows := back (some { row with incarnation.send_cold.path_mss := pathMss }) }
        have marks : RowsKept mem prepared limited := .of_write laws edit rfl (.of_waiter kept)
        have slot : SlotSome mem limited i { row with incarnation.send_cold.path_mss := pathMss } := slot_after_write laws present edit rfl
        exact marks.comp (RowsRel.of_unsent_chosen (laws := laws) (Or.inr ⟨i, _, selected, slot, live,
          fun last sent => by
            have ⟨generation, orphaned, shut, closed, _, listening⟩ :=
              commits selected present live pathMss row.incarnation.soft_error row.changed row.reports last sent
            exact ⟨generation, orphaned, shut, closed, fun over => (not_closed live over).elim, listening⟩⟩) action)
          fun _ _ _ _ first => .trans (.inl first)

#print axioms RowsKept.of_emit

end TcpLayerTopJoin
