import StackProofs.Top.Glue.PollEntryUdpErrors
import StackProofs.Top.Glue.PollLiveEgress
import StackProofs.Top.Glue.PollEgressUdpCalls

/-! UDP report draining keeps the readable table and the scheduler's
empty-queue and reservation guards. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
variable {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "UdpSockets" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "ops" => mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem udp_pull_heads_count {before after : UdpSockets} {tick : U64}
    (run : sockets.udp.UdpSockets.pull_heads udp before tick = ok after) :
    after.count = before.count := by
  unfold sockets.udp.UdpSockets.pull_heads at run
  obtain ⟨result, ran, rest⟩ := Library.bind_ok_inv run
  have stays : ∀ (u : UdpSockets) res, sockets.udp.UdpSockets.pull_heads_loop udp u tick = ok res →
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = u.count := by
    apply sockets.udp.UdpSockets.pull_heads_loop.fixpoint_induct udp tick
      (motive := fun loop => ∀ u res, loop u = ok res →
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = u.count)
    · exact Loop.answers_admissible1 _
    · intro loop ih u res ran
      obtain ⟨⟨more, u'⟩, _, ran⟩ := Library.bind_ok_inv ran
      cases more with
      | true => exact ih { u with udp := u' } res ran
      | false =>
        change (if u'.turn = u.udp.turn then _ else _) = ok res at ran
        split at ran
        · cases Library.ok_inj ran
          rfl
        · exact ih { u with udp := u' } res ran
  have counted := stays before result ran
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := result
  cases Library.ok_inj rest
  exact counted

/-- The native facade keeps the number of named UDP sockets when it
drains reports, in both the one-row path and the general loop. -/
theorem udp_pull_all_preserves_count {before after : UdpSockets} {tick : U64}
    (run : sockets.udp.UdpSockets.pull_all udp before tick = ok after) :
    after.count = before.count := by
  unfold sockets.udp.UdpSockets.pull_all at run
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv run
  split at ran
  · unfold sockets.udp.UdpSockets.pull_single at ran
    dsimp only at ran
    split at ran
    · split at ran
      · obtain ⟨row, _, ran⟩ := Library.bind_ok_inv ran
        cases row with
        | none =>
          obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
          cases Library.ok_inj ran
          rfl
        | some sock =>
          obtain ⟨head, _, ran⟩ := Library.bind_ok_inv ran
          cases head with
          | none =>
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            cases Library.ok_inj ran
            rfl
          | some packet =>
            obtain ⟨sendable, _, ran⟩ := Library.bind_ok_inv ran
            cases sendable with
            | true =>
              cases Library.ok_inj ran
              rfl
            | false =>
              obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
              cases Library.ok_inj ran
              rfl
      · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
        cases Library.ok_inj ran
        rfl
    · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      rfl
  · exact udp_pull_heads_count ran

namespace PrefixUdp

variable {named : Usize}

private def ChosenFrame (before after : Udp) : Prop :=
  after.chosen = before.chosen ∨ after.chosen = core.num.Usize.MAX

private theorem ChosenFrame.trans {first middle last : Udp}
    (left : ChosenFrame first middle) (right : ChosenFrame middle last) :
    ChosenFrame first last := by
  rcases right with same | clear
  · rcases left with same' | clear'
    · exact Or.inl (same.trans same')
    · exact Or.inr (same.trans clear')
  · exact Or.inr clear

private theorem write_same_length {before : Udp} (law : RowsLawful ops) (live : PrefixUdp mem named before)
    {i : Usize} {old next : fictionet_layer_udp.Socket U P} {back : Option (fictionet_layer_udp.Socket U P) → Rows}
    (row : (ops).row_mut before.rows i = ok (some old, back)) (length : next.tx.len = old.tx.len) :
    PrefixUdp mem named { before with rows := back (some next) } := by
  obtain ⟨seen, _, read, mutable⟩ := law.1 before.rows i
  have same := (Library.ok_pair_inj (mutable.symm.trans row)).1
  subst seen
  obtain ⟨count, writes⟩ := law.2.1 _ _ _ _ row next
  refine ⟨?_, ?_⟩
  · obtain ⟨n, counted⟩ := live.readable
    exact ⟨n, count.trans counted⟩
  · intro n counted empty index sock within found
    have oldCount := count.symm.trans counted
    have atRow := (writes index).symm.trans found
    split at atRow
    · rename_i same
      subst index
      cases Option.some.inj (Library.ok_inj atRow)
      exact length.trans (live.empty n oldCount empty i old within read)
    · exact live.empty n oldCount empty index sock within atRow

private theorem checked_source_keeps_tx {s next : fictionet_layer_udp.Socket U P}
    {s4 : U32} {s6 : U128} {addresses : Addr}
    (run : fictionet_layer_udp.Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst s s4 s6 addresses = ok next) :
    next.tx.len = s.tx.len := by
  unfold fictionet_layer_udp.Socket.check_source at run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨q, ran, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  unfold fictionet_layer_udp.Queue.check_sources at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  rfl

private theorem recheck {before : Udp} (law : RowsLawful ops) (live : PrefixUdp mem named before)
    {i : Usize} {rows : Rows} (run : UdpLayerSim.Rechecked mem before i rows) :
    PrefixUdp mem named { before with rows } := by
  cases run with
  | none row =>
    rw [law.2.2.2 _ _ _ row]
    exact live
  | some row checked =>
    exact write_same_length law live row (checked_source_keeps_tx (mem := mem) checked)

private theorem defer_selected {before after : Udp} (law : RowsLawful ops) (live : PrefixUdp mem named before)
    {i : Usize} {anchor tick : U64}
    (deferral : before.deferred_at = anchor ∨ before.deferred_at = core.num.U64.MAX ∨ before.deferred_at = tick)
    (run : fictionet_layer_udp.Udp.deferred_chosen mem { before with chosen := i } tick = ok after) :
    PrefixUdp mem named after ∧
      (after.deferred_at = anchor ∨ after.deferred_at = core.num.U64.MAX ∨ after.deferred_at = tick) ∧
      ChosenFrame before after := by
  unfold fictionet_layer_udp.Udp.deferred_chosen at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨⟨row, back⟩, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨rows, written, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have kept : PrefixUdp mem named { before with rows } := by
      cases row with
      | none =>
        cases Library.ok_inj written
        rw [law.2.2.2 _ _ _ read]
        exact live
      | some sock =>
        cases Library.ok_inj written
        exact write_same_length law live read rfl
    split at run <;>
      (cases Library.ok_inj run; exact ⟨⟨kept.readable, kept.empty⟩, Or.inr (Or.inr rfl), Or.inr rfl⟩)
  · cases Library.ok_inj run
    exact ⟨⟨live.readable, live.empty⟩, deferral, Or.inr rfl⟩

private theorem select_maybe_deferred {before after : Udp} (law : RowsLawful ops) (live : PrefixUdp mem named before)
    {anchor tick : U64} {slot : Option Usize}
    (finite : before.deferred_at ≠ core.num.U64.MAX)
    (deferral : before.deferred_at = anchor ∨ before.deferred_at = core.num.U64.MAX ∨ before.deferred_at = tick)
    (run : fictionet_layer_udp.Udp.next_sender_maybe_deferred mem before tick = ok (slot, after)) :
    PrefixUdp mem named after ∧
      (after.deferred_at = anchor ∨ after.deferred_at = core.num.U64.MAX ∨ after.deferred_at = tick) ∧
      ChosenFrame before after := by
  unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred at run
  split at run
  · obtain ⟨cleared, clear, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    have same := (Library.ok_pair_inj run).2
    subst after
    have noDeferral : cleared.deferred_at = core.num.U64.MAX := by
      unfold fictionet_layer_udp.Udp.clear_deferred at clear
      obtain ⟨_, _, clear⟩ := Library.bind_ok_inv clear
      obtain ⟨_, _, clear⟩ := Library.bind_ok_inv clear
      cases Library.ok_inj clear
      rfl
    have unblocked : (udpLayerTakes mem).LayerInst.unblocked before = ok cleared := by
      change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
        mem before = ok cleared
      unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      simpa [finite] using clear
    obtain ⟨kept, chosen⟩ := live.unblocked law unblocked
    exact ⟨kept, Or.inr (Or.inl noDeferral), Or.inl chosen⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact ⟨live, deferral, Or.inl rfl⟩

private theorem unsendable {before after : Udp} (law : RowsLawful ops) (live : PrefixUdp mem named before)
    {i : Usize} {anchor tick : U64} {report : layer.Pulled UdpLayerSim.Ab}
    (deferral : before.deferred_at = anchor ∨ before.deferred_at = core.num.U64.MAX ∨ before.deferred_at = tick)
    (run : fictionet_layer_udp.Udp.unsendable mem before i tick = ok (report, after)) :
    PrefixUdp mem named after ∧
      (after.deferred_at = anchor ∨ after.deferred_at = core.num.U64.MAX ∨ after.deferred_at = tick) ∧
      ChosenFrame before after := by
  have seen : ∃ p, UdpLayerSim.UnsendableRun mem before i tick p after :=
    ⟨report, UdpLayerSim.unsendable_to_run mem run⟩
  clear run
  obtain ⟨_, effect⟩ := seen
  cases effect with
  | deferred _ defer => exact defer_selected law live deferral defer
  | checked _ drop checked =>
    cases drop with
    | kept => exact ⟨recheck law live checked, deferral, Or.inl rfl⟩
    | dropped refused =>
      obtain ⟨kept, time, chosen⟩ := live.refuse law refused
      exact ⟨recheck law kept checked, by rw [time]; exact deferral, Or.inl chosen⟩

private theorem pull_no_error {before after : Udp} (law : RowsLawful ops) (live : PrefixUdp mem named before)
    {anchor tick : U64} {report : layer.Pulled UdpLayerSim.Ab}
    (deferral : before.deferred_at = anchor ∨ before.deferred_at = core.num.U64.MAX ∨ before.deferred_at = tick)
    (empty : before.send_error = none)
    (run : (udpLayerTakes mem).pull before tick = ok (report, after)) :
    PrefixUdp mem named after ∧
      (after.deferred_at = anchor ∨ after.deferred_at = core.num.U64.MAX ∨ after.deferred_at = tick) ∧
      ChosenFrame before after := by
  change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
    mem before tick = ok (report, after) at run
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at run
  rw [empty] at run
  obtain ⟨⟨selected, index⟩, read, run⟩ := Library.bind_ok_inv run
  have kept : PrefixUdp mem named selected ∧
      (selected.deferred_at = anchor ∨ selected.deferred_at = core.num.U64.MAX ∨ selected.deferred_at = tick) ∧
      ChosenFrame before selected := by
    split at read
    · obtain ⟨_, _, read⟩ := Library.bind_ok_inv read
      cases (Library.ok_pair_inj read).1
      exact ⟨live, deferral, Or.inl rfl⟩
    · rename_i finite
      obtain ⟨⟨slot, mid⟩, select, read⟩ := Library.bind_ok_inv read
      cases (Library.ok_pair_inj read).1
      exact select_maybe_deferred law live finite deferral select
  cases index with
  | none =>
    cases (Library.ok_pair_inj run).2
    exact kept
  | some slot =>
    obtain ⟨head, _, run⟩ := Library.bind_ok_inv run
    cases head with
    | none =>
      cases (Library.ok_pair_inj run).2
      exact kept
    | some packet =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases (Library.ok_pair_inj run).2
        exact kept
      · obtain ⟨live, time, chosen⟩ := unsendable law kept.1 kept.2.1 run
        exact ⟨live, time, kept.2.2.trans chosen⟩

private theorem pull_step {before after : Udp} {anchor tick : U64} {report : layer.Pulled UdpLayerSim.Ab}
    (law : RowsLawful ops) (live : PrefixUdp mem named before)
    (deferral : before.deferred_at = anchor ∨ before.deferred_at = core.num.U64.MAX ∨ before.deferred_at = tick)
    (run : (udpLayerTakes mem).pull before tick = ok (report, after)) :
    PrefixUdp mem named after ∧
      (after.deferred_at = anchor ∨ after.deferred_at = core.num.U64.MAX ∨ after.deferred_at = tick) ∧
      ChosenFrame before after := by
  cases pending : before.send_error with
  | none => exact pull_no_error law live deferral pending run
  | some why =>
    obtain ⟨kept, time, chosen⟩ := live.pull_error law pending run
    exact ⟨kept, by rw [time]; exact deferral, Or.inl chosen⟩

private theorem pull_run {before after : Udp} {anchor tick : U64}
    (law : RowsLawful ops)
    (live : PrefixUdp mem named before)
    (deferral : before.deferred_at = anchor ∨ before.deferred_at = core.num.U64.MAX ∨ before.deferred_at = tick)
    (steps : UdpPullRun mem tick before after) :
    PrefixUdp mem named after ∧
      (after.deferred_at = anchor ∨ after.deferred_at = core.num.U64.MAX ∨ after.deferred_at = tick) ∧
      ChosenFrame before after := by
  induction steps with
  | nil _ => exact ⟨live, deferral, Or.inl rfl⟩
  | single step => exact pull_step law live deferral step
  | cons step _ ih =>
    obtain ⟨kept, time, chosen⟩ := pull_step law live deferral step
    obtain ⟨after, time', chosen'⟩ := ih kept time
    exact ⟨after, time', chosen.trans chosen'⟩

/-- Every native report pull preserves the table and the scheduler's
same-clock deferral range, including retry-driven refills and unsendable heads. -/
theorem pull_all {before after : UdpSockets} {tick : U64}
    (law : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (live : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst before.count before.udp)
    (deferral : before.udp.deferred_at = core.num.U64.MAX ∨ before.udp.deferred_at = tick)
    (run : sockets.udp.UdpSockets.pull_all udp before tick = ok after) :
    PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst after.count after.udp ∧
      (after.udp.deferred_at = core.num.U64.MAX ∨ after.udp.deferred_at = tick) ∧
      (after.udp.chosen = before.udp.chosen ∨ after.udp.chosen = core.num.Usize.MAX) := by
  obtain ⟨steps, _⟩ := udp_pull_all_to_run udp run
  rw [udp_pull_all_preserves_count run]
  obtain ⟨kept, range, chosen⟩ := pull_run (anchor := core.num.U64.MAX) law live (Or.inr deferral) steps
  exact ⟨kept, range.elim Or.inl id, chosen⟩

/-- An entry drain also preserves the scheduler's UDP facts when the
old timestamp still has a deferral. -/
theorem pull_all_ready {before after : UdpSockets} {tick : U64}
    (law : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (live : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst before.count before.udp)
    (run : sockets.udp.UdpSockets.pull_all udp before tick = ok after) :
    PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst after.count after.udp := by
  obtain ⟨steps, _⟩ := udp_pull_all_to_run udp run
  rw [udp_pull_all_preserves_count run]
  exact (pull_run law live (Or.inl rfl) steps).1

end PrefixUdp

/-- A retry drain can process a refusal or defer a sender, but never
makes an empty UDP transmit queue nonempty. -/
theorem udp_pull_all_preserves_waiting_false {before after : UdpSockets} {tick : U64}
    (law : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (live : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst before.count before.udp)
    (deferral : before.udp.deferred_at = core.num.U64.MAX ∨ before.udp.deferred_at = tick)
    (quiet : sockets.udp.UdpSockets.waiting udp before = ok false)
    (run : sockets.udp.UdpSockets.pull_all udp before tick = ok after) :
    sockets.udp.UdpSockets.waiting udp after = ok false := by
  let mem := udp.fictionet_layer_udpmemoryMemoryInst
  obtain ⟨count, counted⟩ := live.readable
  have empty := (udp_waiting_false_iff udp law before counted (live.empty count counted)).2.mp quiet
  have allEmpty : PrefixUdp mem 0#usize before.udp := by
    refine ⟨live.readable, fun n read _ => ?_⟩
    cases Library.ok_inj (counted.symm.trans read)
    exact empty
  obtain ⟨steps, _⟩ := udp_pull_all_to_run udp run
  have stillEmpty := (PrefixUdp.pull_run (anchor := core.num.U64.MAX) law allEmpty (Or.inr deferral) steps).1
  obtain ⟨afterCount, countedAfter⟩ := stillEmpty.readable
  have kept := (live.pull_all law deferral run).1
  exact (udp_waiting_false_iff udp law after countedAfter (kept.empty afterCount countedAfter)).2.mpr
    (stillEmpty.empty afterCount countedAfter rfl)

variable {R MB : Usize} {D TM TE B G C O : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}

theorem EgressQuietFacts.pull_all {ready : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {next : UdpSockets} {udpEmpty tcpIdle : Bool}
    (law : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (facts : EgressQuietFacts tcp udp udpEmpty tcpIdle ready)
    (run : sockets.udp.UdpSockets.pull_all udp ready.sockets.udp ready.ifaceState.stack.last_now = ok next) :
    EgressQuietFacts tcp udp udpEmpty tcpIdle { ready with sockets := { ready.sockets with udp := next } } := by
  have live : PrefixUdp udp.fictionet_layer_udpmemoryMemoryInst ready.sockets.udp.count ready.sockets.udp.udp :=
    ⟨facts.udpCount, facts.udpNoNamed⟩
  obtain ⟨kept, time, chosen⟩ := live.pull_all law facts.udpDeferred run
  exact ⟨facts.tcpCache, facts.skippedTcp, fun empty => udp_pull_all_preserves_waiting_false
    law live facts.udpDeferred (facts.skippedUdp empty) run, kept.readable, kept.empty, time,
    chosen.elim (fun same => same.trans facts.udpUnchosen) id⟩

local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- The addressed retry drain supplies both the joined call history and
the scheduler facts for the exact returned UDP socket state. -/
theorem egress_udp_pull_all_quiet {Q A : Type}
    {tcpApi : Machines.Calls.Api (fictionet_layer_tcp.Tcp TM B G C O) Q A}
    {point : Point} {next : UdpSockets} {udpEmpty tcpIdle : Bool}
    (law : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (before : LiveEgressPoint tcp (EgressQuietFacts tcp udp udpEmpty tcpIdle) point)
    (run : sockets.udp.UdpSockets.pull_all udp point.concrete.sockets.udp
      point.concrete.ifaceState.stack.last_now = ok next) :
    ∃ control joined,
      PollReach tcp udp (pollUdpCallsApi udp tcpApi) point.joined joined ∧
      LiveEgressPoint tcp (EgressQuietFacts tcp udp udpEmpty tcpIdle)
        ⟨{ point.concrete with sockets := { point.concrete.sockets with udp := next } }, control, joined⟩ := by
  obtain ⟨reached, related⟩ := egress_udp_pull_all_reaches_addressed (tcpApi := tcpApi) before.1 run
  exact ⟨_, _, reached, related, before.2.pull_all law run⟩

/-- Moving the drain ahead of an already executed idle lower call retains
the scheduler facts at both points. -/
theorem egress_udp_pull_after_idle_quiet {Q A : Type}
    {tcpApi : Machines.Calls.Api (fictionet_layer_tcp.Tcp TM B G C O) Q A}
    {driver : device.Device D} {now : time.Instant} {pre post : Point}
    {next : UdpSockets} {udpEmpty tcpIdle : Bool}
    (law : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (idle : LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst pre .Nothing none post)
    (socketsEq : post.concrete.sockets = pre.concrete.sockets)
    (preLive : LiveEgressPoint tcp (EgressQuietFacts tcp udp udpEmpty tcpIdle) pre)
    (postLive : LiveEgressPoint tcp (EgressQuietFacts tcp udp udpEmpty tcpIdle) post)
    (run : sockets.udp.UdpSockets.pull_all udp post.concrete.sockets.udp
      post.concrete.ifaceState.stack.last_now = ok next) :
    ∃ pre' post',
      PollReach tcp udp (pollUdpCallsApi udp tcpApi) pre.joined pre'.joined ∧
      LowerCall driver now tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst pre' .Nothing none post' ∧
      pre'.concrete = { pre.concrete with sockets := { pre.concrete.sockets with udp := next } } ∧
      post'.concrete = { post.concrete with sockets := { post.concrete.sockets with udp := next } } ∧
      post'.concrete.sockets = pre'.concrete.sockets ∧
      LiveEgressPoint tcp (EgressQuietFacts tcp udp udpEmpty tcpIdle) pre' ∧
      LiveEgressPoint tcp (EgressQuietFacts tcp udp udpEmpty tcpIdle) post' := by
  obtain ⟨pre', post', reached, idle', preConcrete, postConcrete, same, hpre, hpost⟩ :=
    egress_udp_pull_after_idle_addressed (tcpApi := tcpApi) idle socketsEq preLive.1 postLive.1 run
  have runBefore := run
  rw [socketsEq, idle.idle_keeps_last_now] at runBefore
  have beforeFacts := preLive.2.pull_all law runBefore
  have afterFacts := postLive.2.pull_all law run
  exact ⟨pre', post', reached, idle', preConcrete, postConcrete, same,
    ⟨hpre, preConcrete.symm ▸ beforeFacts⟩, ⟨hpost, postConcrete.symm ▸ afterFacts⟩⟩

#print axioms udp_pull_all_preserves_count
#print axioms PrefixUdp.pull_all
#print axioms PrefixUdp.pull_all_ready
#print axioms udp_pull_all_preserves_waiting_false
#print axioms EgressQuietFacts.pull_all
#print axioms egress_udp_pull_all_quiet
#print axioms egress_udp_pull_after_idle_quiet

end StackGlue.Poll
