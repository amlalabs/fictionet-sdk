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
      ⟨post.generation_eq, post.orphaned_eq, .inr token, SendShut.commit (mem := mem) post sent⟩
    exact held.of_row_write laws read write kept

/-- What the commit of the prepared row `row` keeps of who holds it. -/
private abbrev CommitKeeps (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (row : conn.Conn Bf Rn) : Prop :=
  ∀ next, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (rowAtClock (effNow s now) { row with incarnation.wait_v6 := 0#u64 }) s.built (effNow s now) =
        ok next → next.generation = row.generation ∧ next.orphaned = row.orphaned ∧
          (TcpEffect.SendShut row → TcpEffect.SendShut next)

include laws in
private theorem RowsKept.of_unsent_chosen
    {before after : Tcp M Bf Rn Rw Ow} {origin : Tcp M Bf Rn Rw Ow} {now : U64}
    (held : RowsKept mem origin before)
    (chosen : before.prepared = .Reset ∨ ∃ i row, before.prepared = .Row i ∧ SlotSome mem before i row ∧
      CommitKeeps mem before now row)
    (run : Tcp.unsent_chosen mem before now = ok after) :
    RowsKept mem origin after := by
  rcases chosen with reset | ⟨i, row, selected, present, commit⟩
  · exact held.of_same_rows (unsent_chosen_reset_progress mem before after now reset run).rows
  · obtain ⟨_, _, _, observed⟩ := present
    obtain ⟨_, sentRow, read, sent, _, write, _⟩ :=
      unsent_chosen_row_spec mem laws.rows before after now i row selected observed run
    have token : sentRow.incarnation.wait_v6 = 0#u64 := TcpLayerSentFrame.sent_keeps_waiter sent
    obtain ⟨generation, orphaned, over⟩ := commit sentRow sent
    exact held.of_row_write laws read write ⟨generation, orphaned, .inl token, over⟩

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

theorem RowsKept.of_unsent
    {config : memory.Config} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {before prepared after : Tcp M Bf Rn Rw Ow} {origin : Tcp M Bf Rn Rw Ow}
    {events suffix : List (CallsEv Msg)} {history : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (held : RowsKept mem origin prepared)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu before events history)
    (prep : (tcpTakes mem).LayerInst.prepare before now = ok (some hd, prepared))
    (nextRel : TcpTopRel mem laws config key cookieKey deviceMtu prepared (events ++ suffix) history)
    (run : (tcpTakes mem).LayerInst.unsent prepared now why = ok after) :
    RowsKept mem origin after := by
  obtain ⟨_, _, readChosen⟩ := prepare_retry_flight_spec now rel prep
  have chosen := readChosen hd rfl
  -- A commit of the prepared row, with other resolution fields or path MSS, keeps its holder.
  have commits : ∀ {i row}, prepared.prepared = .Row i → SlotSome mem prepared i row →
      ∀ pathMss soft changed reports next, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (rowAtClock (effNow prepared now) { row with incarnation.send_cold.path_mss := pathMss, incarnation.wait_v6 := 0#u64, incarnation.soft_error := soft, changed, reports })
        prepared.built (effNow prepared now) = ok next →
      next.generation = row.generation ∧ next.orphaned = row.orphaned ∧
        (TcpEffect.SendShut row → TcpEffect.SendShut next) := by
    intro i row selected present pathMss soft changed reports next sent
    have post := (TcpLayerTopTimersRowEmit.prepared_sent_post_of_run_resolution_fields now hd rel prep
      nextRel selected present (by
        obtain ⟨_, _, rows, _⟩ := nextRel.witness
        exact (rows.slot_wf i row present).planning.bounds) pathMss 0#u64 soft changed reports sent).1
    exact ⟨post.generation_eq, post.orphaned_eq, fun over => SendShut.commit (mem := mem) post sent over⟩
  have ready : prepared.prepared = .Reset ∨
      ∃ i row, prepared.prepared = .Row i ∧ SlotSome mem prepared i row ∧ HasFourTuple row.state := by
    rcases chosen with reset | ⟨i, row, selected, present, ready⟩
    · exact Or.inl reset
    · exact Or.inr ⟨i, row, selected, present, ready.live⟩
  cases why with
  | Arguments | NoRoute | LocalNetwork =>
    refine held.of_unsent_chosen (laws := laws) (ready.imp_right ?_) run
    rintro ⟨i, row, selected, present, _⟩
    exact ⟨i, row, selected, present,
      commits selected present row.incarnation.send_cold.path_mss row.incarnation.soft_error row.changed row.reports⟩
  | AddressUnreachable6 =>
    rcases ready with reset | ⟨i, row, selected, present, live⟩
    · have native := (TcpEffect.Tcp.layer_unsent_not_row mem prepared now .AddressUnreachable6
        (fun _ conflict => by rw [reset] at conflict; cases conflict)).symm.trans run
      exact held.of_unsent_chosen (laws := laws) (Or.inl reset) native
    · obtain ⟨_, back, read, edit⟩ := laws.read_row_mut prepared.rows i
      have atRow := present
      obtain ⟨_, _, _, observed⟩ := atRow
      obtain rfl := Library.ok_inj (read.symm.trans observed)
      let next := TcpEffect.failedResolutionRow row
      let marked : Tcp M Bf Rn Rw Ow :=
        { prepared with rows := back (some next), reports_owed := prepared.reports_owed || next.reports.pending }
      have marks : RowsKept mem origin marked :=
        held.of_row_write laws edit rfl ⟨rfl, rfl, .inl rfl, id⟩
      have slot : SlotSome mem marked i next := slot_after_write laws present edit rfl
      have native : Tcp.unsent_chosen mem marked now = ok after :=
        (TcpEffect.Tcp.layer_unsent_unreachable_row mem prepared now selected edit).symm.trans run
      exact marks.of_unsent_chosen (laws := laws) (Or.inr ⟨i, next, selected, slot,
        commits selected present _ _ _ _⟩) native
  | TooLarge limit =>
    change Tcp.too_large_chosen mem prepared now (.Segment limit) = ok after at run
    rcases ready with reset | ⟨i, row, selected, present, live⟩
    · rw [TcpEffect.Tcp.too_large_chosen_eq, reset] at run
      exact held.of_unsent_chosen (laws := laws) (Or.inl reset) run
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
        exact (held.of_row_write laws edit rfl (.of_waiter kept)).of_step_clock clock
      · rename_i same
        obtain ⟨_, _, rows, _⟩ := nextRel.witness
        obtain ⟨_, _, matched, _⟩ := ((rows.slot_wf i row present).connected live).matched
        obtain ⟨pathMss, rfl⟩ := TcpEffect.limit_segment_kept limitRun same (matched.smss_le_send_mss live)
        let limited : Tcp M Bf Rn Rw Ow := 
          { prepared with rows := back (some { row with incarnation.send_cold.path_mss := pathMss }) }
        have marks : RowsKept mem origin limited :=
          held.of_row_write laws edit rfl (.of_waiter kept)
        have slot : SlotSome mem limited i { row with incarnation.send_cold.path_mss := pathMss } := slot_after_write laws present edit rfl
        exact marks.of_unsent_chosen (laws := laws) (Or.inr ⟨i, _, selected, slot,
          commits selected present pathMss row.incarnation.soft_error row.changed row.reports⟩) action

#print axioms RowsKept.of_emit
#print axioms RowsKept.of_unsent

end TcpLayerTopJoin
