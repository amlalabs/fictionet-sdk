import TcpLayer.Top.CallForm.TcpMeetsRfc
import TcpLayer.Top.CallForm.PrepareClosed
import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Lemmas.Timers.Chosen

/-! With all rows closed, an offered TCP reply is an owed reset. The
resolution callback before deferral leaves the reset and its state alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false

namespace TcpLayerTop

open scoped TcpLayerTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- Preparing with closed rows preserves every row read and can only offer an owed reset. -/
theorem prepare_closed_effect
    (rows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    {s offered : Tcp M Bf Rn Rw Ow} {n : Usize} {cap : Nat} {queue : List TcpProtoSpec.HostCalls.QueuedReply}
    {now : U64} {reply : Option (fictionet_core.layer.Header Rd)}
    (closed : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (onlyOwed : s.deferred_mask = 0#u8 ∨ (s.deferred_mask = DEFERRED_OWED ∧ 0 < s.owed_len.val))
    (queued : QueueMatch lw cap s queue)
    (prepared : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem s now = ok (reply, offered)) :
    (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row offered.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
    (∀ hd, reply = some hd → offered.prepared = .Reset ∧ offered.owed_len > 0#usize) := by
  cases queue with
  | nil =>
    have empty : s.owed_len = 0#usize := UScalar.eq_of_val_eq (by simpa using queued.q_len)
    have free : s.deferred_mask = 0#u8 := onlyOwed.resolve_right (fun ⟨_, positive⟩ => by
      rw [empty] at positive
      exact (Nat.lt_irrefl 0 positive))
    obtain ⟨table, loop, _, reads⟩ := choose_len_loop1_closed_or_empty rows n (TcpLayerStepClock.clockAt now) s closed
    have noSend : Tcp.choose_len mem s now = ok (none, { s with rows := table, prepared := .Nothing }) := by
      rw [TcpEffect.Tcp.choose_len_eq, TcpLayerStepClock.clock_at_eq, bind_ok]
      have test : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := by
        rw [empty, free]
        decide
      simp only [test, Bool.false_eq_true, ↓reduceIte, closed.1, bind_ok]
      exact loop
    rw [TcpEffect.Tcp.layer_prepare_eq, noSend, bind_ok, uncurry_apply_pair] at prepared
    obtain ⟨output, state⟩ := Library.ok_pair_inj prepared
    exact ⟨by rw [← state]; exact reads,
      fun _ offeredReply => by cases output.trans offeredReply⟩
  | cons head tail =>
    have positive : s.owed_len > 0#usize := by have length := queued.q_len; simp at length; scalar_tac
    have start : s.owed_start.val < (lw.view s.owed).length := by
      rw [queued.cap_eq]
      exact queued.start_lt
    obtain ⟨reply, read, _⟩ := TcpLayerScoreboard.ok_of_spec (Slice.index_usize_spec (lw.view s.owed) s.owed_start start)
    let instant := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
    by_cases held : s.deferred_mask = DEFERRED_OWED ∧ s.deferred_at = instant ∧ instant.val < seq.FAR.val - 1
    · obtain ⟨table, noSend, _, reads⟩ := prepare_closed_held rows s n now closed positive held.1 held.2.1 held.2.2
      rw [noSend] at prepared
      obtain ⟨output, state⟩ := Library.ok_pair_inj prepared
      exact ⟨by rw [← state]; exact reads,
        fun _ offeredReply => by cases output.trans offeredReply⟩
    have reset := queued.head_syn_mss (by scalar_tac) read
    obtain ⟨table, mask, deadline, chosen, _, _, reads⟩ :=
      choose_len_closed_owed rows lw s n now reply closed positive read (onlyOwed.imp id And.left)
        (fun mask clock => Nat.le_of_not_gt (fun before => held ⟨mask, clock, before⟩)) reset
    rw [TcpEffect.Tcp.layer_prepare_eq, chosen, bind_ok, uncurry_apply_pair] at prepared
    dsimp only at prepared
    obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
    obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
    obtain ⟨_, _, returned⟩ := Library.bind_ok_inv prepared
    rw [← (Library.ok_pair_inj returned).2]
    exact ⟨reads, fun _ _ => ⟨rfl, by dsimp only; split <;> exact positive⟩⟩

/-- An offered reset can be marked and deferred with its exact native
state and with the waiting event recorded in the joined history. -/
theorem closed_waiting
    (rows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst}
    {n : Usize} {cap : Nat} {initial : Tcp M Bf Rn Rw Ow}
    {r : Rfc (TcpProtoSpec.HostCalls.CallsEv Msg) (TcpProtoSpec.HostCalls.CallsBelow Msg)
      TcpProtoSpec.HostForm.Up TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down}
    {rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
      (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf)}
    {rowsOk : Rw → Prop}
    (readWaiting : ∀ token, rd.waiting token = none)
    {start offered deferred : Tcp M Bf Rn Rw Ow} {now : U64} {hd : fictionet_core.layer.Header Rd}
    {h₀ h} (token : U64)
    (initialRel : ∃ l, topRel mem lw cap n initial r rd rowsOk start l h₀)
    (prepared : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem start now = ok (some hd, offered))
    (defer : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem offered now =
      ok deferred)
    (deferredRel : ∃ l, topRel mem lw cap n initial r rd rowsOk deferred l (h ++ [.deferred (callTime now)])) :
    ∃ marked next,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem offered token =
        ok marked ∧
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem marked now =
        ok next ∧
      ∃ l, topRel mem lw cap n initial r rd rowsOk next l (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  obtain ⟨_, _, closed, _, onlyOwed, queued, _⟩ := initialRel
  have reset := ((prepare_closed_effect rows lw closed onlyOwed queued prepared).2 hd rfl).1
  obtain ⟨log, q, closed', reports, mask, queue, owed, pending, ordered, noConn, clock, rowFacts, kept⟩ := deferredRel
  refine ⟨offered, deferred, ?_, defer, log, q, closed', reports, mask, queue, owed, pending, ordered,
    noConn, clock, rowFacts, kept.allowed, ?_, ?_, ?_, ?_⟩
  · unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
    rw [reset]
  · simpa [tookBelow_append, tookBelow, readWaiting] using kept.below
  · simpa [tookAbove_append, tookAbove] using kept.above
  · simpa using kept.up
  · simpa using kept.down

/-- Defer the reset already selected by prepare. The relation supplied
at this call determines the RFC log that receives the deferral. -/
theorem closed_deferred_reset {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst}
    {n : Usize} {cap : Nat} {initial s : Tcp M Bf Rn Rw Ow} {rowsOk : Rw → Prop} {l h}
    (initialClock : initial.clock.val < seq.FAR.val - 1) (now : U64)
    (reset : s.prepared = .Reset) (owed : s.owed_len > 0#usize)
    (related : topRel mem lw cap n initial
      (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg) tcpReadingN rowsOk s l h) :
    ∃ next log, (TcpLayerTopInv.tcpTakes mem).LayerInst.deferred s now = ok next ∧
      topRel mem lw cap n initial (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg)
        tcpReadingN rowsOk next log (h ++ [.deferred (callTime now)]) := by
  let r := TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg
  let t := r.clock l now
  let clocked := TcpLayerStepClock.stepped s now
  obtain ⟨queue, closed, reportFlag, mask, queueMatch, owedLog, reports, ordered, noConn,
    clock, rowFacts, kept⟩ := related
  have steppedRows : clocked.rows = s.rows := by unfold clocked TcpLayerStepClock.stepped; split <;> rfl
  have steppedReports : clocked.reports_owed = s.reports_owed := by
    unfold clocked TcpLayerStepClock.stepped
    split <;> rfl
  have steppedMatch : QueueMatch lw cap clocked queue := by
    unfold clocked TcpLayerStepClock.stepped
    split
    · exact queueMatch.frame rfl rfl rfl
    · exact queueMatch
  have farClock : clocked.clock.val ≤ max (callTime now) s.clock.val := by
    rw [show clocked.clock = TcpLayerStepClock.effNow s now from TcpLayerStepClock.stepped_clock _ _,
      TcpLayerStepClock.effNow_val]
  have later : r.latest l ≤ t := Nat.le_max_right _ _
  by_cases below : (TcpLayerStepClock.effNow s now).val < seq.FAR.val - 1
  · let event : TcpProtoSpec.HostCalls.CallsEv Msg := .clockTick t
    have flag : s.deferred_mask ||| DEFERRED_OWED = DEFERRED_OWED := by
      rcases mask with zero | ⟨owedOnly, _⟩
      · rw [zero, DEFERRED_OWED_eq]
        decide
      · rw [owedOnly, DEFERRED_OWED_eq]
        decide
    have run := TcpLayerTopTimersChosen.deferred_chosen_reset mem s now reset below
    rw [flag] at run
    obtain ⟨owed', reports', ordered', noConn'⟩ :=
      tick_keeps cfgOf secret tolPpm cfg t later noConn owedLog reports ordered
    have recorded := kept_step cfgOf secret tolPpm cfg (xs := []) kept
      (topRel_allowed cfgOf secret tolPpm cfg noConn' owed' reports' ordered')
      (by simp [TcpProtoSpec.HostCalls.CallsEv.below, tookBelow])
      (by simp [TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
      (by simp [TcpProtoSpec.HostCalls.CallsEv.up, ups])
      (by simp [TcpProtoSpec.HostCalls.CallsEv.down, downs])
    rw [List.append_nil] at recorded
    have positive : 0 < clocked.owed_len.val := by
      unfold clocked TcpLayerStepClock.stepped
      split <;> exact owed
    refine ⟨_, l ++ [event], run, queue, steppedRows.symm ▸ closed, steppedReports.trans reportFlag,
      Or.inr ⟨rfl, positive⟩, steppedMatch.frame rfl rfl rfl, owed', reports', ordered', noConn',
      TcpLayerTopClock.clock_step r clock farClock rfl, steppedRows.symm ▸ rowFacts,
      recorded.deferred (fun _ => rfl)⟩
  · cases queue with
    | nil =>
      have empty : s.owed_len.val = 0 := by simpa using queueMatch.q_len
      exact (Nat.ne_of_gt (show 0 < s.owed_len.val from owed)) empty |>.elim
    | cons head rest =>
      have first := steppedMatch.entry 0 (by simp)
      obtain ⟨a, segment, octets, shape, -, -, -, -⟩ := first
      simp only [List.getElem_cons_zero] at shape
      subst head
      obtain ⟨o, after, took, _, _, _, _, remaining, rows, report, cleared⟩ :=
        take_owed_pop_spec lw steppedMatch
      have steppedPrepared : clocked.prepared = .Reset := by
        unfold clocked TcpLayerStepClock.stepped
        split <;> exact reset
      have run : Tcp.deferred_chosen mem s now = ok { after with prepared := .Nothing } := by
        rw [TcpLayerTopTimersChosen.deferred_chosen_reset_ceiling mem s now reset (Nat.le_of_not_gt below),
          TcpEffect.Tcp.unsent_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok]
        unfold clocked at steppedPrepared took
        simp only [uncurry_apply_pair, steppedPrepared, took, bind_ok]
      have ceiling : t = 18446744073709551614 := TcpLayerTopClock.clock_ceiling r clock initialClock
        (Nat.le_trans (Nat.le_of_not_gt below) (by rw [TcpLayerStepClock.effNow_val]))
      let event : TcpProtoSpec.HostCalls.CallsEv Msg := .droppedReply t
      have owed' : TcpProtoSpec.HostCalls.owedState (l ++ [event]) = some { replies := rest, aborts := [] } := by
        unfold TcpProtoSpec.HostCalls.owedState at owedLog ⊢
        rw [TcpProtoSpec.HostCalls.owedFrom_append, owedLog]
        simp [TcpProtoSpec.HostCalls.owedFrom, TcpProtoSpec.HostCalls.owedStep, event, ceiling]
      have reports' : TcpProtoSpec.HostCalls.pendingReports (l ++ [event]) = some [] := by
        unfold TcpProtoSpec.HostCalls.pendingReports at reports ⊢
        rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, reports]
        rfl
      have ordered' := nonDecreasing_snoc cfgOf secret tolPpm cfg
        ordered (e := event) rfl later
      have noConn' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [event])) := by
        simpa [TcpProtoSpec.HostCalls.toHostLog_append, TcpProtoSpec.HostCalls.toHostLog, event] using noConn
      have recorded := kept_step cfgOf secret tolPpm cfg (xs := []) kept
        (topRel_allowed cfgOf secret tolPpm cfg noConn' owed' reports' ordered')
        (by simp [event, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow])
        (by simp [event, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
        (by simp [event, TcpProtoSpec.HostCalls.CallsEv.up, ups])
        (by simp [event, TcpProtoSpec.HostCalls.CallsEv.down, downs])
      rw [List.append_nil] at recorded
      have clearedMask : clocked.deferred_mask &&& ~~~DEFERRED_OWED = 0#u8 := by
        have original : s.deferred_mask &&& ~~~DEFERRED_OWED = 0#u8 := by
          rcases mask with zero | ⟨owedOnly, _⟩
          · rw [zero, DEFERRED_OWED_eq]; decide
          · rw [owedOnly, DEFERRED_OWED_eq]; decide
        unfold clocked TcpLayerStepClock.stepped
        split <;> exact original
      have afterClock := TcpLayerTopClock.take_owed_clock mem clocked took
      have keepsRows := rows.trans steppedRows
      exact ⟨_, l ++ [event], run, rest, keepsRows.symm ▸ closed,
        report.trans (steppedReports.trans reportFlag), Or.inl (cleared.trans clearedMask),
        remaining.frame rfl rfl rfl, owed', reports', ordered', noConn',
        TcpLayerTopClock.clock_step r clock (afterClock ▸ farClock) rfl,
        keepsRows.symm ▸ rowFacts, recorded.deferred (fun _ => rfl)⟩

/-- The pair's selected reset carries a wait receipt but has no connection
row to mark. Its own ordinary deferral supplies the relation at the current
history, regardless of the history at the earlier prepare. -/
theorem closed_waiting_from_ready {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (rows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst}
    {n : Usize} {cap : Nat} {initial start offered deferred : Tcp M Bf Rn Rw Ow}
    {rowsOk : Rw → Prop} {h₀ h} {now : U64} {hd : fictionet_core.layer.Header Rd}
    (initialClock : initial.clock.val < seq.FAR.val - 1) (token : U64) :
    let r := TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg
    let Rel := topRel mem lw cap n initial r tcpReadingN rowsOk
    (∃ log, Rel start log h₀) →
    (TcpLayerTopInv.tcpTakes mem).LayerInst.prepare start now = ok (some hd, offered) →
    (∃ log, Rel offered log h) →
    (TcpLayerTopInv.tcpTakes mem).LayerInst.deferred offered now = ok deferred →
    ∃ marked next,
      (TcpLayerTopInv.tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (TcpLayerTopInv.tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      ∃ log, Rel next log (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  intro r Rel before prepare ready deferredCall
  have earlier := before
  obtain ⟨_, _, closed, _, mask, queued, _⟩ := earlier
  obtain ⟨reset, owed⟩ := (prepare_closed_effect rows lw closed mask queued prepare).2 hd rfl
  obtain ⟨log, afterPrepare⟩ := ready
  obtain ⟨next, log', run, related⟩ :=
    closed_deferred_reset cfgOf secret tolPpm cfg initialClock now reset owed afterPrepare
  obtain rfl := Library.ok_inj (deferredCall.symm.trans run)
  exact closed_waiting rows (fun _ => rfl) token before prepare deferredCall ⟨log', related⟩

/-- A delivered nonzero token cannot mark a closed, untagged row. The
quiet relation and the empty waiter markers survive the callback. -/
theorem closed_failed
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst}
    {n : Usize} {cap : Nat} {initial : Tcp M Bf Rn Rw Ow}
    {r : Rfc (TcpProtoSpec.HostCalls.CallsEv Msg) (TcpProtoSpec.HostCalls.CallsBelow Msg)
      TcpProtoSpec.HostForm.Up TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down}
    {rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
      (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf)}
    (readFailed : ∀ token, rd.failed token = none)
    {s : Tcp M Bf Rn Rw Ow} {l h} (now token : U64) (nonzero : token ≠ 0#u64)
    (related : topRel mem lw cap n initial r rd (RowsUntagged mem) s l h)
:
    ∃ next, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s now token =
      ok next ∧ topRel mem lw cap n initial r rd (RowsUntagged mem) next l (h ++ [.failed token.val]) := by
  obtain ⟨q, closed, reports, mask, queue, owed, pending, ordered, noConn, clock, rowFacts, kept⟩ := related
  obtain ⟨next, run, frame, count, read⟩ := TcpEffect.failed_v6_no_waiter mem rows s now token closed.1
    (fun i row present matched => nonzero (matched.symm.trans (rowFacts i row present).1))
  refine ⟨next, run, ?_⟩
  refine ⟨q, ⟨count, fun i row inside present => closed.2 i row inside ((read i).symm.trans present)⟩,
    ?_, ?_, queue.frame ?_ ?_ ?_, owed, pending, ordered, noConn, ?_, rowFacts.of_reads read, kept.allowed, ?_, ?_, ?_, ?_⟩
  · rw [frame]; exact reports
  · rw [frame]; exact mask
  · rw [frame]
  · rw [frame]
  · rw [frame]
  · rw [frame]; exact clock
  · simpa [tookBelow_append, tookBelow, readFailed] using kept.below
  · simpa [tookAbove_append, tookAbove] using kept.above
  · simpa using kept.up
  · simpa using kept.down

/-- The quiet producer exposes the failure callback on the same
relation as its ordinary layer calls. -/
theorem tcp_meets_rfc_quiet_resolving {Secret : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (s₀ : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hOwed : lawfulOwedN mem)
    (hRows : rowsOkN mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hlen : s₀.owed_len = 0#usize)
    (hcap : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.owed = ok places →
      s₀.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max)
    (hrep : s₀.reports_owed = false)
    (hdef : s₀.deferred_mask = 0#u8)
    (hclock : s₀.clock.val < seq.FAR.val - 1)
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₀.rows = ok n)
    (hclosed : ∀ i row, i.val < n.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.rows i = ok (some row) →
      row.incarnation.state = .Closed ∧ row.owes = false ∧ row.incarnation.timers.wake = seq.FAR)
    (initialWaiters : RowsUntagged mem s₀.rows) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        (Api.none (Tcp M Bf Rn Rw Ow))
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm cfg)
        tcpReadingN
        TcpProtoSpec.maxIpPayload
        tcpBackN
        (fun _ _ => False)
        Rel ∧
      (∀ s l h, Rel s l h → Rel { s with too_big := none } l h) ∧
      ∀ {s l h} (now token : U64), token ≠ 0#u64 → Rel s l h →
        ∃ next, (TcpLayerTopInv.tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
          Rel next l (h ++ [.failed token.val]) := by
  obtain ⟨Rel, starts, meets, learns, _, rfl⟩ :=
    tcp_meets_rfc_quiet_of_rows mem cfgOf secret tolPpm cfg s₀ n hOwed hRows hlen hcap
      hrep hdef hclock hn hclosed (RowsUntagged mem) initialWaiters RowsUntagged.of_reads
  exact ⟨_, starts, meets, learns, fun now token nonzero related =>
    closed_failed hRows (fun _ => rfl) now token nonzero related⟩

#print axioms prepare_closed_effect
#print axioms closed_waiting
#print axioms closed_deferred_reset
#print axioms closed_waiting_from_ready
#print axioms closed_failed
#print axioms tcp_meets_rfc_quiet_resolving

end TcpLayerTop
