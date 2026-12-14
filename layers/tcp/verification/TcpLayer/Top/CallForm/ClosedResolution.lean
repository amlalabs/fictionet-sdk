import TcpLayer.Top.CallForm.TcpMeetsRfc
import TcpLayer.Top.CallForm.PrepareClosed
import TcpLayer.Effect.Tcp.ResolutionFailure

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
    (∀ hd, reply = some hd → offered.prepared = .Reset) := by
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
    exact ⟨reads, fun _ _ => rfl⟩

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
  have reset := (prepare_closed_effect rows lw closed onlyOwed queued prepared).2 hd rfl
  obtain ⟨log, q, closed', reports, mask, queue, owed, pending, ordered, noConn, clock, rowFacts, kept⟩ := deferredRel
  refine ⟨offered, deferred, ?_, defer, log, q, closed', reports, mask, queue, owed, pending, ordered,
    noConn, clock, rowFacts, kept.allowed, ?_, ?_, ?_, ?_⟩
  · unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
    rw [reset]
  · simpa [tookBelow_append, tookBelow, readWaiting] using kept.below
  · simpa [tookAbove_append, tookAbove] using kept.above
  · simpa using kept.up
  · simpa using kept.down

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
    (fun i row present matched => nonzero (matched.symm.trans (rowFacts i row present)))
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
#print axioms closed_failed
#print axioms tcp_meets_rfc_quiet_resolving

end TcpLayerTop
