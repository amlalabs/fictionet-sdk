import StackProofs.Top.Glue.PollRankUdpCore
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Top.Glue.TransportReportDrain
import FictionetStack.Groups.sockets_udp_UdpSockets_rows

/-! # UDP report drain (`pull_all` and `pullAfterRetry`) totality and rank bound

Proves standalone totality, `UdpLive` preservation, and non-increase (`≤`) of
`udpEgressWork` across `UdpSockets.pull_all` and `pullAfterRetry` without any
TCP quietness assumption. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpLayerNoHangs UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O Meta Payload UdpRows Addresses : Type}

section PullAll

variable (mem : memory.Memory UM Meta Payload UdpRows Addresses)

private theorem quiet_defer_turn
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n i : Usize} {q : Udp.Host.Run} {ups : List Up'} {now : U64}
    {u chosen next : Udp UM Meta Payload UdpRows Addresses}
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
    {u chosen next : Udp UM Meta Payload UdpRows Addresses}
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

private theorem quiet_pull_turn
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {q : Udp.Host.Run} {ups : List Up'} {now : U64}
    {u next : Udp UM Meta Payload UdpRows Addresses} (sim : Sim mem c u q ups n)
    (kept : SelectKept mem u next n now)
    (read : udpPull mem u now = ok (.Nothing, next)) :
    next.turn = u.turn := by
  cases he : u.send_error with
  | some why =>
    have ip : u.send_error_at ≠ UNFIT := by
      rcases sim.config.send_error with none | other
      · rw [he] at none; cases none
      · exact other
    have run := pull_ip_refusal_effect mem u now he ip
    obtain ⟨_, _, report⟩ := Library.bind_ok_inv (run.symm.trans read)
    cases (congrArg Prod.fst (Library.ok_inj report))
  | none =>
    obtain ⟨chosen, index, sel⟩ := select_sender_spec mem rows sim now
    unfold udpPull at read
    dsimp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at read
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

private theorem queued_sendable_returns
    {c : Cfg} {n : Usize} {q : Udp.Host.Run} {ups : List Up'}
    {u : Udp UM Meta Payload UdpRows Addresses}
    (sim : Sim mem c u q ups n) (m : fictionet_layer_udp.Meta) :
    ∃ b, Udp.queued_is_sendable mem u m = ok b := by
  have source : unspecified_source mem m u.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
    rw [← UdpLayerMemory.with_boot mem sim.boot.mode]
    exact unspecified_source_spec mem c.boot m u.bootstrap sim.bootstrapMode
  obtain ⟨b, ready, _⟩ := sendable_spec mem u m
  simp only [Udp.queued_is_sendable, source, Std.bind_ok, ready]
  split <;> exact ⟨_, rfl⟩

end PullAll

section UdpSocketsPull

variable (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)

open sockets.udp.UdpSockets

private structure PullLoopsResult
    (s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses)
    (now : U64) (out : Udp UM Meta Payload UdpRows Addresses) : Prop where
  heads : pull_heads udp s now = ok { s with udp := out }
  noRow : pull_single_loop0 udp s.udp now = ok out
  noHead : pull_single_loop1 udp s.udp now = ok out
  notReady : pull_single_loop2 udp s.udp now = ok out
  deferred : pull_single_loop3 udp s.udp now = ok out
  pending : pull_single_loop4 udp s.udp now = ok out

private theorem pull_loops_stop
    {s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses}
    {now : U64} {out : Udp UM Meta Payload UdpRows Addresses}
    (read : sockets.udp.pull_once udp.fictionet_layer_udpmemoryMemoryInst s.udp now = ok (false, out))
    (turn : out.turn = s.udp.turn) :
    PullLoopsResult udp s now out := by
  constructor
  · unfold pull_heads
    rw [pull_heads_loop.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      ite_eq_left turn]
  · rw [pull_single_loop0.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rw [pull_single_loop1.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rw [pull_single_loop2.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rw [pull_single_loop3.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · rw [pull_single_loop4.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

private theorem pull_loops_continue
    {s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses}
    {now : U64} {next out : Udp UM Meta Payload UdpRows Addresses}
    (read : sockets.udp.pull_once udp.fictionet_layer_udpmemoryMemoryInst s.udp now = ok (true, next))
    (tail : PullLoopsResult udp { s with udp := next } now out) :
    PullLoopsResult udp s now out := by
  constructor
  · unfold pull_heads
    rw [pull_heads_loop.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact tail.heads
  · rw [pull_single_loop0.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact tail.noRow
  · rw [pull_single_loop1.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact tail.noHead
  · rw [pull_single_loop2.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact tail.notReady
  · rw [pull_single_loop3.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact tail.deferred
  · rw [pull_single_loop4.eq_def]
    simp only [read, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact tail.pending

private theorem pull_loops_work_le
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    (s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses) (tick : U64)
    {q : Udp.Host.Run} {ups : List Up'}
    (sim : Sim udp.fictionet_layer_udpmemoryMemoryInst c s.udp q ups n) :
    ∃ out,
      PullLoopsResult udp s tick out ∧
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n out ∧
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n tick out ≤
        udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n tick s.udp := by
  let mem := udp.fictionet_layer_udpmemoryMemoryInst
  suffices ∀ rank (st : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses)
      (run : Udp.Host.Run) (log : List Up'),
      2 * run.sending.length + run.errors.length = rank →
      Sim mem c st.udp run log n →
      ∃ out,
        PullLoopsResult udp st tick out ∧
        UdpLive mem c n out ∧
        udpEgressWork mem n tick out ≤ udpEgressWork mem n tick st.udp by
    exact this _ s q ups rfl sim
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro st run log rankEq related
    obtain ⟨p, next, result, _, nextRun, step⟩ :=
      pull_sim mem hM hRows related tick facts hsendFacts
    have hstep := udp_pull_once_egressWork mem hM hRows facts hsendFacts ⟨run, log, related⟩ result
    cases p with
    | Taken => exact (step.not_taken rfl).elim
    | Nothing =>
      have sameTurn := quiet_pull_turn mem hRows related (step.nothing rfl) result
      refine ⟨next, pull_loops_stop udp ?_ sameTurn, hstep.1, hstep.2.1⟩
      simp only [sockets.udp.pull_once]
      dsimp only [mem] at result
      simp only [result, Std.bind_ok, Std.uncurry_apply_pair]
    | Up report =>
      have smaller := step.shrinks report rfl
      rw [rankEq] at smaller
      obtain ⟨out, loops, liveOut, workLe⟩ :=
        ih _ smaller { st with udp := next } nextRun (log ++ [.record report]) rfl step.sim
      refine ⟨out, pull_loops_continue udp ?_ loops, liveOut, Nat.le_trans workLe hstep.2.1⟩
      simp only [sockets.udp.pull_once]
      dsimp only [mem] at result
      simp only [result, Std.bind_ok, Std.uncurry_apply_pair]

private theorem pull_single_of_loops
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {q : Udp.Host.Run} {ups : List Up'} {tick : U64}
    {s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses}
    {out : Udp UM Meta Payload UdpRows Addresses}
    (sim : Sim udp.fictionet_layer_udpmemoryMemoryInst c s.udp q ups 1#usize)
    (loops : PullLoopsResult udp s tick out) :
    pull_single udp s tick = ok { s with udp := out } := by
  let mem := udp.fictionet_layer_udpmemoryMemoryInst
  unfold pull_single
  cases err : s.udp.send_error with
  | some _ =>
    simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte,
      loops.pending, Std.bind_ok]
  | none =>
    simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
    by_cases stamp : s.udp.deferred_at = core.num.U64.MAX
    · rw [ite_eq_left stamp]
      obtain ⟨slot, _, access⟩ := hRows.law.agree s.udp.rows 0#usize
      rw [access.row, Std.bind_ok]
      cases slot with
      | none => simp only [loops.noRow, Std.bind_ok]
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
          | false => simp only [Bool.false_eq_true, ↓reduceIte, loops.notReady, Std.bind_ok]
          | true =>
            have idle := pull_sendable_single mem s.udp tick sock head sim.count
              access.row front err stamp checked
            dsimp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at idle
            have stopped : sockets.udp.pull_once mem s.udp tick = ok (false, s.udp) := by
              simp only [sockets.udp.pull_once, idle, Std.bind_ok, Std.uncurry_apply_pair]
            have unchanged := pull_loops_stop udp (s := s) stopped rfl
            have value := Library.ok_inj (loops.noRow.symm.trans unchanged.noRow)
            subst out
            rfl
    · rw [ite_eq_right stamp, loops.deferred, Std.bind_ok]

/-- `UdpSockets.pull_all` terminates on every `UdpLive` state, keeps all
non-`udp` fields intact, preserves `UdpLive`, and never raises `udpEgressWork`. -/
theorem udp_pull_all_total_and_egressWork_le
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    (us : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses) (tick : U64)
    (live : UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n us.udp) :
    ∃ out,
      pull_all udp us tick = ok { us with udp := out } ∧
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n out ∧
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n tick out ≤
        udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n tick us.udp := by
  obtain ⟨q, ups, sim⟩ := live
  obtain ⟨out, loops, liveOut, workLe⟩ :=
    pull_loops_work_le udp hM hRows hsendFacts us tick sim
  refine ⟨out, ?_, liveOut, workLe⟩
  simp only [pull_all, sockets.udp.UdpSockets.rows, sim.count, Std.bind_ok]
  split
  · rename_i one
    subst n
    exact pull_single_of_loops udp hRows sim loops
  · exact loops.heads

/-- Deterministic corollary for any returned `UdpSockets.pull_all`. -/
theorem udp_pull_all_egressWork_le
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    {us us' : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses} {tick : U64}
    (live : UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n us.udp)
    (pulled : pull_all udp us tick = ok us') :
    us' = { us with udp := us'.udp } ∧
    UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n us'.udp ∧
    udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n tick us'.udp ≤
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n tick us.udp := by
  obtain ⟨out, ran, liveOut, workLe⟩ :=
    udp_pull_all_total_and_egressWork_le udp hM hRows hsendFacts us tick live
  have eq := Library.ok_inj (pulled.symm.trans ran)
  subst eq
  exact ⟨rfl, liveOut, workLe⟩

/-- `pullAfterRetry` terminates on every `UdpLive` state, keeps `sockets.tcp`
and all other `SocketSet` fields intact, preserves `UdpLive`, and never raises
`udpEgressWork` (discharging `EgressCalls.pull` and the `pull` obligation of
`poll_egress_rank_of_transport_work`). -/
theorem pullAfterRetry_total_and_egressWork_le
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    (start : EgressState R MB D TM UM TE UE B G C O Meta Payload UdpRows Addresses)
    (live : UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n start.sockets.udp.udp) :
    ∃ ready,
      pullAfterRetry udp start = ok ready ∧
      ready.tcp = start.sockets.tcp ∧
      ready.config_gen = start.sockets.config_gen ∧
      UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n ready.udp.udp ∧
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n start.ifaceState.stack.last_now
          ready.udp.udp ≤
        udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n start.ifaceState.stack.last_now
          start.sockets.udp.udp := by
  unfold pullAfterRetry tx.Stack.tcp_first Stack.impl.last_now
  cases start.ifaceState.stack.turn with
  | First =>
    obtain ⟨out, ran, liveOut, workLe⟩ :=
      udp_pull_all_total_and_egressWork_le udp hM hRows hsendFacts
        start.sockets.udp start.ifaceState.stack.last_now live
    refine ⟨{ start.sockets with udp := { start.sockets.udp with udp := out } }, ?_,
      rfl, rfl, liveOut, workLe⟩
    simp only [Std.bind_ok, ↓reduceIte, ran]
  | Second =>
    refine ⟨start.sockets, ?_, rfl, rfl, live, Nat.le_refl _⟩
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- Deterministic corollary for any returned `pullAfterRetry`. -/
theorem pullAfterRetry_egressWork_le
    (hM : Lawful udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {n : Usize} {facts : Udp.Host.Facts} (hsendFacts : facts.sendFacts = sendFactsOf c)
    {start : EgressState R MB D TM UM TE UE B G C O Meta Payload UdpRows Addresses}
    {ready : sockets.SocketSet TM UM TE B G C O UE Meta Payload UdpRows Addresses}
    (live : UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n start.sockets.udp.udp)
    (pulled : pullAfterRetry udp start = ok ready) :
    ready.tcp = start.sockets.tcp ∧
    ready.config_gen = start.sockets.config_gen ∧
    UdpLive udp.fictionet_layer_udpmemoryMemoryInst c n ready.udp.udp ∧
    udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n start.ifaceState.stack.last_now
        ready.udp.udp ≤
      udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n start.ifaceState.stack.last_now
        start.sockets.udp.udp := by
  obtain ⟨ready', ran, htcp, hgen, liveOut, workLe⟩ :=
    pullAfterRetry_total_and_egressWork_le udp hM hRows hsendFacts start live
  have eq := Library.ok_inj (pulled.symm.trans ran)
  subst eq
  exact ⟨htcp, hgen, liveOut, workLe⟩

end UdpSocketsPull

#print axioms udp_pull_all_total_and_egressWork_le
#print axioms udp_pull_all_egressWork_le
#print axioms pullAfterRetry_total_and_egressWork_le
#print axioms pullAfterRetry_egressWork_le

end StackGlue.Poll
