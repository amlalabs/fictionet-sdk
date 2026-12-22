import StackProofs.Top.Glue.TransportReportDrain
import StackProofs.Top.Glue.SocketUdpLoops
import FictionetStack.Groups.sockets_udp_UdpSockets_rows
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_all

/-! # Draining UDP reports in the typed socket set

Each report comes from the transport pair. The set keeps UDP's complete
writeback, and notes each refusal of a socket's datagram in that socket's entry. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc

set_option autoImplicit false

namespace StackGlue

variable {T B G C O X E U P D A : Type}

section
variable (mem : memory.Memory X U P D A)

/-- A fresh row marked deferred now cannot be the writeback of a quiet
pull. Such a pull either keeps the rows and clock or clears deferrals. -/
private theorem quiet_defer_turn
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n i : Usize} {q : Udp.Host.Run} {ups : List Up'} {now : U64}
    {u chosen next : Udp X U P D A}
    (sel : SelectSenderOut mem c u q ups n now chosen (some i))
    (kept : SelectKept mem u next n now)
    (defer : Udp.deferred_chosen mem { chosen with chosen := i } now = ok next) :
    next.turn = u.turn := by
  obtain ⟨_, sock, read, _⟩ := sel.found
  unfold Udp.deferred_chosen at defer
  simp only [sel.sim.count, Std.bind_ok] at defer
  split at defer
  · rename_i active
    have beforeMax : now ≠ core.num.U64.MAX := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at active
      exact ne_of_lt active.2
    obtain ⟨o, back, access⟩ := rows.law.agree chosen.rows i
    have value := access.row
    rw [read, Result.ok.injEq] at value
    subst o
    have mark := (rows.law.write chosen.rows i sock back access.row_mut
      { sock with deferred := true }).rows i
    rw [ite_eq_left rfl] at mark
    simp only [access.row_mut, Std.bind_ok, Std.uncurry_apply_pair] at defer
    obtain ⟨_, _, put⟩ := Library.bind_ok_inv defer
    have marked : next.deferred_at = now ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows i =
          ok (some { sock with deferred := true }) := by
      split at put <;> obtain rfl := Library.ok_inj put <;> exact ⟨rfl, mark⟩
    obtain ⟨whenSet, written⟩ := marked
    rcases kept with ⟨keptRows, stamp⟩ | ⟨_, _, cleared, _⟩
    · have current := whenSet.symm.trans stamp
      rcases sel.kept with ⟨sameRows, sameTime⟩ | ⟨_, old, _⟩
      · rw [keptRows, ← sameRows, read, Result.ok.injEq, Option.some.injEq] at written
        have deferred : sock.deferred = true := congrArg Socket.deferred written
        have none := sel.fresh i rfl sock read deferred
        exact (beforeMax (current.trans (sameTime.symm.trans none))).elim
      · exact (old current).elim
    · exact (beforeMax (whenSet.symm.trans cleared)).elim
  · obtain rfl := Library.ok_inj defer
    exact sel.turn

private theorem quiet_unsendable_turn
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n i : Usize} {q : Udp.Host.Run} {ups : List Up'} {now : U64}
    {u chosen next : Udp X U P D A}
    (sel : SelectSenderOut mem c u q ups n now chosen (some i))
    (kept : SelectKept mem u next n now) {p : layer.Pulled Ab}
    (run : UnsendableRun mem chosen i now p next) (silent : p = .Nothing) :
    next.turn = u.turn := by
  cases run with
  | deferred _ defer => exact quiet_defer_turn mem rows sel kept defer
  | checked _ drop _ =>
    cases drop with
    | kept => exact sel.turn
    | dropped =>
      simp only [answerOf, Bool.false_eq_true, ↓reduceIte] at silent
      split at silent <;> cases silent

/-- The extra turn check in the multiple-row loop succeeds at the first
quiet pull on a state in the UDP simulation. -/
private theorem quiet_pull_turn
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {q : Udp.Host.Run} {ups : List Up'} {now : U64}
    {u next : Udp X U P D A} (sim : Sim mem c u q ups n)
    (kept : SelectKept mem u next n now)
    (read : Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      mem u now = ok (.Nothing, next)) : next.turn = u.turn := by
  cases he : u.send_error with
  | some why =>
    have ip : u.send_error_at ≠ UNFIT := by
      rcases sim.config.send_error with none | other
      · rw [he] at none
        cases none
      · exact other
    have run := pull_ip_refusal_effect mem u now he ip
    obtain ⟨_, _, report⟩ := Library.bind_ok_inv (run.symm.trans read)
    cases (congrArg Prod.fst (Library.ok_inj report))
  | none =>
    obtain ⟨chosen, index, sel⟩ := select_sender_spec mem rows sim now
    unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at read
    simp only [he, sel.sel, Std.bind_ok, Std.uncurry_apply_pair] at read
    have finish (h : ok ((layer.Pulled.Nothing : layer.Pulled Ab), chosen) =
        ok (.Nothing, next)) : next.turn = u.turn := by
      obtain rfl := congrArg Prod.snd (Library.ok_inj h)
      exact sel.turn
    cases index with
    | none => exact finish read
    | some i =>
      obtain ⟨head, _, rest⟩ := Library.bind_ok_inv read
      cases head with
      | none => exact finish rest
      | some m =>
        obtain ⟨_, _, tail⟩ := Library.bind_ok_inv rest
        obtain ⟨ready, _, answer⟩ := Library.bind_ok_inv tail
        cases ready with
        | true => exact finish answer
        | false =>
          exact quiet_unsendable_turn mem rows sel kept (unsendable_to_run mem answer) rfl

end

variable (udp : sockets.UdpMemory X E U P D A)

open sockets.udp.UdpSockets

private theorem socket_udp_loops_eq
    (stored : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (host : fictionet_layer_tcp.Tcp T B G C O) (quiet : host.reports_owed = false)
    (now : U64) (turn holder : layer.Turn)
    (law : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf c)
    (s : sockets.udp.UdpSockets X E U P D A) {q : Udp.Host.Run} {ups : List Up'}
    (sim : Sim udp.fictionet_layer_udpmemoryMemoryInst c s.udp q ups n) :
    ∃ s' reports after,
      SocketUdpLoops udp s now s' ∧ UdpSetAfter udp s s' s'.udp reports ∧
      UdpReportSuffix tcp udp.fictionet_layer_udpmemoryMemoryInst now turn holder
        ⟨host, s.udp⟩ reports ⟨host, s'.udp⟩ ∧
      Sim udp.fictionet_layer_udpmemoryMemoryInst c s'.udp after
        (ups ++ reports.map (fun x => .record x)) n := by
  suffices ∀ rank (state : sockets.udp.UdpSockets X E U P D A)
      (run : Udp.Host.Run) (log : List Up'),
      2 * run.sending.length + run.errors.length = rank →
      Sim udp.fictionet_layer_udpmemoryMemoryInst c state.udp run log n →
      ∃ s' reports after,
        SocketUdpLoops udp state now s' ∧ UdpSetAfter udp state s' s'.udp reports ∧
        UdpReportSuffix tcp udp.fictionet_layer_udpmemoryMemoryInst now turn holder
          ⟨host, state.udp⟩ reports ⟨host, s'.udp⟩ ∧
        Sim udp.fictionet_layer_udpmemoryMemoryInst c s'.udp after
          (log ++ reports.map (fun x => .record x)) n by
    exact this _ s q ups rfl sim
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro state run log rankEq related
    obtain ⟨p, next, result, _, nextRun, step⟩ :=
      pull_sim udp.fictionet_layer_udpmemoryMemoryInst law rows related now facts sendFacts
    have call : Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        udp.fictionet_layer_udpmemoryMemoryInst state.udp now = ok (p, next) := result
    have pair := pair_pulls_udp_when_tcp_quiet tcp udp.fictionet_layer_udpmemoryMemoryInst
      now turn holder (s := ⟨host, state.udp⟩) quiet result
    obtain ⟨mid, once, noted⟩ := pull_once_of_pull stored state call
    have reads := noted.udp_eq
    cases p with
    | Nothing =>
      have sameTurn := quiet_pull_turn _ rows related (step.nothing rfl) call
      refine ⟨mid, [], nextRun, .stop once (by rw [reads]; exact sameTurn), by rw [reads]; exact noted,
        .done (by rw [reads]; exact pair), by rw [reads]; exact step.sim⟩
    | Taken => exact False.elim (step.not_taken rfl)
    | Up report =>
      have smaller := step.shrinks report rfl
      rw [rankEq] at smaller
      obtain ⟨last, rest, after, loops, others, trace, finalSim⟩ :=
        ih _ smaller mid nextRun (log ++ [.record report]) rfl (by rw [reads]; exact step.sim)
      rw [reads] at trace
      refine ⟨last, report :: rest, after, .next once loops, noted.trans others, .step pair trace, ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using finalSim

private theorem queued_sendable_returns
    (mem : memory.Memory X U P D A)
    {c : Cfg} {n : Usize} {q : Udp.Host.Run} {ups : List Up'} {u : Udp X U P D A}
    (sim : Sim mem c u q ups n) (m : Meta) :
    ∃ b, Udp.queued_is_sendable mem u m = ok b := by
  have source : unspecified_source mem m u.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
    rw [← UdpLayerMemory.with_boot mem sim.boot.mode]
    exact unspecified_source_spec mem c.boot m u.bootstrap sim.bootstrapMode
  obtain ⟨b, ready, _⟩ := sendable_spec mem u m
  simp only [Udp.queued_is_sendable, source, Std.bind_ok, ready]
  split <;> exact ⟨_, rfl⟩

/-- A single-row poll can omit the pull only for a head on which
the translated layer returns nothing and writes back the same state. -/
private theorem socket_udp_single
    (rowLaw : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {q : Udp.Host.Run} {ups : List Up'} {now : U64}
    {s s' : sockets.udp.UdpSockets X E U P D A}
    (sim : Sim udp.fictionet_layer_udpmemoryMemoryInst c s.udp q ups 1#usize)
    (loops : SocketUdpLoops udp s now s') :
    pull_single udp s now = ok s' := by
  let mem := udp.fictionet_layer_udpmemoryMemoryInst
  unfold pull_single
  cases err : s.udp.send_error with
  | some _ =>
    simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte, loops.pending]
  | none =>
    simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
    by_cases stamp : s.udp.deferred_at = core.num.U64.MAX
    · rw [ite_eq_left stamp]
      obtain ⟨slot, _, access⟩ := rowLaw.law.agree s.udp.rows 0#usize
      rw [access.row, Std.bind_ok]
      cases slot with
      | none => simp only [loops.noRow]
      | some sock =>
        obtain ⟨_, all, _, _⟩ := sim.rows
        obtain ⟨entries, _, _, view⟩ := (all 0#usize sock (by decide) access.row).tx
        cases entries with
        | nil =>
          have empty : sock.tx.len = 0#usize := UScalar.eq_of_val_eq (by rw [view.view.len]; rfl)
          simp only [Queue.front, empty, ↓reduceIte, Std.bind_ok, loops.noHead]
        | cons head rest =>
          have front := UdpQueue.front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
            mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            mem.coreconvertAsMutSelf_PayloadSliceU8Inst view.view
          obtain ⟨b, checked⟩ := queued_sendable_returns mem sim head
          dsimp only [mem] at front checked
          simp only [front, checked, Std.bind_ok]
          cases b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, loops.notReady]
          | true =>
            have idle := pull_sendable_single mem s.udp now sock head sim.count access.row front
              err stamp checked
            have call : Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
                mem s.udp now = ok (.Nothing, s.udp) := idle
            have stopped := pull_once_unnoted (udp := udp) s call rfl
            rw [(SocketUdpLoops.stop stopped rfl).unique loops]
            simp only [↓reduceIte]
    · rw [ite_eq_right stamp, loops.deferred]

/-- After the TCP reports run out the typed UDP table drains exactly the
pair's UDP suffix, including the last empty pull. The refusals among the reports
are noted in the entries, and every other field outside the UDP host is unchanged. The resulting host still realizes the UDP run with
all reports in the same order. -/
theorem socket_udp_pull_all_eq
    (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
    (host : fictionet_layer_tcp.Tcp T B G C O) (quiet : host.reports_owed = false)
    (now : U64) (turn holder : layer.Turn)
    (stored : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (law : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rowLaw : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf c)
    (s : sockets.udp.UdpSockets X E U P D A) {q : Udp.Host.Run} {ups : List Up'}
    (sim : Sim udp.fictionet_layer_udpmemoryMemoryInst c s.udp q ups n) :
    ∃ s' reports after,
      pull_all udp s now = ok s' ∧ UdpSetAfter udp s s' s'.udp reports ∧
      UdpReportSuffix tcp udp.fictionet_layer_udpmemoryMemoryInst now turn holder
        ⟨host, s.udp⟩ reports ⟨host, s'.udp⟩ ∧
      Sim udp.fictionet_layer_udpmemoryMemoryInst c s'.udp after
        (ups ++ reports.map (fun x => .record x)) n := by
  obtain ⟨s', reports, after, loops, noted, trace, related⟩ :=
    socket_udp_loops_eq udp stored tcp host quiet now turn holder law rowLaw sendFacts s sim
  refine ⟨s', reports, after, ?_, noted, trace, related⟩
  simp only [pull_all, sockets.udp.UdpSockets.rows, sim.count, Std.bind_ok]
  split
  · rename_i one
    subst n
    exact socket_udp_single udp rowLaw sim loops
  · exact loops.heads

#print axioms socket_udp_pull_all_eq

end StackGlue
