import StackProofs.Top.Glue.PollReturnsUdpPullOnce
import StackProofs.Top.Glue.PollReturnsSteps
import StackProofs.Top.Glue.SocketUdpDrains
import FictionetStack.Groups.sockets_udp_UdpSockets_rows
import FictionetStack.Groups.sockets_upper_SocketSet_pull_transports
import FictionetStack.Groups.sockets_udp_UdpSockets_pull_all
import FictionetStack.Groups.sockets_SocketSet_Insts_Fictionet_stackUpper_pull

/-! # The reports of both transports are taken, and the poll goes on

UDP's `pull_all` pulls until a pull answers nothing and keeps the turn. Each pull before that leaves
less to pull at this clock. `waiting` reads each row once. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev memOf (udp : sockets.UdpMemory UM UE U P Rows Addr) := udp.fictionet_layer_udpmemoryMemoryInst

open sockets.udp.UdpSockets

/-- The five loops of `pull_single`, which are one loop in Rust. -/
private structure SingleLoops (udp : sockets.UdpMemory UM UE U P Rows Addr) (us : UdpSocks) (now : U64) (out : UdpSocks) :
    Prop where
  zero : pull_single_loop0 udp us now = ok out
  one : pull_single_loop1 udp us now = ok out
  two : pull_single_loop2 udp us now = ok out
  three : pull_single_loop3 udp us now = ok out
  four : pull_single_loop4 udp us now = ok out

private theorem single_loops_return (storage : StackEffect.StorageSliceVec.UdpStorageLaws (memOf udp))
    (entries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {n : Usize} (now : U64) :
    ∀ {us : UdpSocks}, UdpTableReads (memOf udp) n us.udp → ∃ out, SingleLoops udp us now out ∧
      UdpTableReads (memOf udp) n out.udp ∧
      udpEgressWork (memOf udp) n now out.udp ≤ udpEgressWork (memOf udp) n now us.udp := by
  intro us
  induction rank : udpEgressWork (memOf udp) n now us.udp using Nat.strong_induction_on generalizing us with
  | _ rank ih =>
    intro table
    obtain ⟨had, next, once, left⟩ := udp_pull_once_returns storage entries table now
    have most_ := left.most
    rw [rank] at most_
    cases had with
    | false =>
      refine ⟨next, ⟨?_, ?_, ?_, ?_, ?_⟩, left.table, most_⟩
      · rw [pull_single_loop0.eq_def]; simp only [once, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      · rw [pull_single_loop1.eq_def]; simp only [once, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      · rw [pull_single_loop2.eq_def]; simp only [once, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      · rw [pull_single_loop3.eq_def]; simp only [once, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      · rw [pull_single_loop4.eq_def]; simp only [once, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    | true =>
      obtain less | ⟨no, _⟩ := left.ends
      swap
      · cases no
      obtain ⟨out, loops, reads, most⟩ := ih _ (by rw [← rank]; exact less) rfl left.table
      refine ⟨out, ⟨?_, ?_, ?_, ?_, ?_⟩, reads, Nat.le_trans most most_⟩
      · rw [pull_single_loop0.eq_def]; simp only [once, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]; exact loops.zero
      · rw [pull_single_loop1.eq_def]; simp only [once, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]; exact loops.one
      · rw [pull_single_loop2.eq_def]; simp only [once, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]; exact loops.two
      · rw [pull_single_loop3.eq_def]; simp only [once, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]; exact loops.three
      · rw [pull_single_loop4.eq_def]; simp only [once, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]; exact loops.four

private theorem heads_return (storage : StackEffect.StorageSliceVec.UdpStorageLaws (memOf udp))
    (entries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {n : Usize} (now : U64) :
    ∀ {us : UdpSocks}, UdpTableReads (memOf udp) n us.udp →
      ∃ out, pull_heads udp us now = ok out ∧ UdpTableReads (memOf udp) n out.udp ∧
        udpEgressWork (memOf udp) n now out.udp ≤ udpEgressWork (memOf udp) n now us.udp := by
  intro us
  induction rank : udpEgressWork (memOf udp) n now us.udp using Nat.strong_induction_on generalizing us with
  | _ rank ih =>
    intro table
    obtain ⟨had, next, once, left⟩ := udp_pull_once_returns storage entries table now
    have most_ := left.most
    rw [rank] at most_
    have again : udpEgressWork (memOf udp) n now next.udp < udpEgressWork (memOf udp) n now us.udp →
        ∃ out, pull_heads udp next now = ok out ∧ UdpTableReads (memOf udp) n out.udp ∧
          udpEgressWork (memOf udp) n now out.udp ≤ udpEgressWork (memOf udp) n now next.udp := fun less =>
      ih _ (by rw [← rank]; exact less) rfl left.table
    cases had with
    | true =>
      obtain less | ⟨no, _⟩ := left.ends
      swap
      · cases no
      obtain ⟨out, run, reads, most⟩ := again less
      refine ⟨out, ?_, reads, Nat.le_trans most most_⟩
      unfold pull_heads at run ⊢
      rw [pull_heads_loop.eq_def]
      simp only [once, Std.bind_ok, uncurry_apply_pair, ↓reduceIte]
      exact run
    | false =>
      by_cases turn : next.udp.turn = us.udp.turn
      · refine ⟨next, ?_, left.table, most_⟩
        unfold pull_heads
        rw [pull_heads_loop.eq_def]
        simp only [once, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, turn]
        rw [← turn]
      · obtain less | ⟨_, yes⟩ := left.ends
        swap
        · exact absurd yes turn
        obtain ⟨out, run, reads, most⟩ := again less
        refine ⟨out, ?_, reads, Nat.le_trans most most_⟩
        unfold pull_heads at run ⊢
        rw [pull_heads_loop.eq_def]
        simp only [once, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, turn]
        exact run

private theorem queued_sendable_returns {n : Usize} {u : UdpState} (table : UdpTableReads (memOf udp) n u)
    (m : fictionet_layer_udp.Meta) : ∃ b, Udp.queued_is_sendable (memOf udp) u m = ok b := by
  obtain ⟨boot, mode, at_⟩ := table.bootstrap
  have source : unspecified_source (memOf udp) m u.bootstrap = ok (unspecOf m.entry && acquiringOf boot) := by
    rw [← UdpLayerMemory.with_boot (memOf udp) mode]
    exact unspecified_source_spec (memOf udp) boot m u.bootstrap at_
  obtain ⟨b, ready, _⟩ := sendable_spec (memOf udp) u m
  simp only [Udp.queued_is_sendable, source, Std.bind_ok, ready]
  split <;> exact ⟨_, rfl⟩

/-- UDP's reports, taken until it answers nothing. IP's refusals are noted in the entries. -/
theorem udp_pull_all_returns (storage : StackEffect.StorageSliceVec.UdpStorageLaws (memOf udp))
    (entries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {n : Usize} {us : UdpSocks}
    (table : UdpTableReads (memOf udp) n us.udp) (now : U64) :
    ∃ out, pull_all udp us now = ok out ∧ UdpSetPulled udp now us out ∧ UdpTableReads (memOf udp) n out.udp ∧
      udpEgressWork (memOf udp) n now out.udp ≤ udpEgressWork (memOf udp) n now us.udp := by
  suffices returns : ∃ out, pull_all udp us now = ok out ∧ UdpTableReads (memOf udp) n out.udp ∧
      udpEgressWork (memOf udp) n now out.udp ≤ udpEgressWork (memOf udp) n now us.udp from
    let ⟨out, run, reads⟩ := returns; ⟨out, run, pull_all_pulled run, reads⟩
  unfold pull_all sockets.udp.UdpSockets.rows
  rw [show (memOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.count us.udp.rows = ok n from table.count, Std.bind_ok]
  split
  swap
  · exact heads_return storage entries now table
  rename_i one
  obtain ⟨out, loops, reads⟩ := single_loops_return storage entries now table
  unfold pull_single
  dsimp only
  cases core.option.Option.is_none us.udp.send_error with
  | false => exact ⟨out, by simp only [Bool.false_eq_true, ↓reduceIte, loops.four], reads⟩
  | true =>
  by_cases idle : us.udp.deferred_at = core.num.U64.MAX
  swap
  · exact ⟨out, by simp only [↓reduceIte, idle, loops.three], reads⟩
  simp only [↓reduceIte, idle]
  obtain ⟨found, _, acc⟩ := (udpRowsOkOfLawful storage.rows).law.agree us.udp.rows 0#usize
  rw [acc.row, Std.bind_ok]
  cases found with
  | none => exact ⟨out, by simp only [loops.zero], reads⟩
  | some sock =>
    obtain ⟨es, met, pay, view⟩ := table.views 0#usize sock (by rw [one]; decide) acc.row
    cases es with
    | nil =>
      have empty : sock.tx.len = 0#usize := UScalar.eq_of_val_eq (by rw [view.len]; rfl)
      exact ⟨out, by simp only [Queue.front, empty, ↓reduceIte, Std.bind_ok, loops.one], reads⟩
    | cons head rest =>
      obtain ⟨b, checked⟩ := queued_sendable_returns table head
      have front := front_view _ (memOf udp).coreconvertAsMutSelf_MetaSliceMetaInst _
        (memOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst view
      simp only [front, checked, Std.bind_ok]
      cases b with
      | true => exact ⟨us, by simp, table, Nat.le_refl _⟩
      | false => exact ⟨out, by simp only [Bool.false_eq_true, ↓reduceIte, loops.two], reads⟩

theorem udp_waiting_returns (storage : StackEffect.StorageSliceVec.UdpStorageLaws (memOf udp)) {n : Usize} {us : UdpSocks}
    (table : UdpTableReads (memOf udp) n us.udp) : ∃ waits, waiting udp us = ok waits := by
  have length : ∀ at_, ∃ len, tx_len udp us at_ = ok len := by
    intro at_
    obtain ⟨found, _, acc⟩ := (udpRowsOkOfLawful storage.rows).law.agree us.udp.rows at_
    unfold tx_len
    rw [acc.row, Std.bind_ok]
    cases found <;> exact ⟨_, rfl⟩
  have rows : sockets.udp.UdpSockets.rows udp us = ok n := table.count
  have first : ∀ (left : Nat) (at_ : Usize), n.val - at_.val = left →
      ∃ found, first_waiting_loop udp us n at_ = ok found := by
    intro left
    induction left with
    | zero =>
      intro at_ none_
      have stop : ¬ at_ < n := by scalar_tac
      exact ⟨_, by rw [first_waiting_loop.eq_def, ite_eq_right stop]⟩
    | succ left ih =>
      intro at_ some_
      have more : at_ < n := by scalar_tac
      obtain ⟨len, read⟩ := length at_
      rw [first_waiting_loop.eq_def, ite_eq_left more, read, Std.bind_ok]
      split
      · exact ⟨_, rfl⟩
      · obtain ⟨next, adds, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [adds, Std.bind_ok]
        exact ih next (by scalar_tac)
  unfold waiting
  split
  · exact ⟨_, rfl⟩
  rw [rows, Std.bind_ok]
  split
  · obtain ⟨len, read⟩ := length 0#usize
    rw [read, Std.bind_ok]
    exact ⟨_, rfl⟩
  · obtain ⟨found, loop⟩ := first _ 0#usize rfl
    unfold first_waiting
    rw [rows, Std.bind_ok, loop, Std.bind_ok]
    exact ⟨_, rfl⟩

variable (p : PublicProfile)

theorem udp_pull_returns_tables : UdpPullReturns p := fun now tables => by
  obtain ⟨_, run, _, reads, _⟩ := udp_pull_all_returns p.storage.udpLayer p.storage.udpEntries tables.udp now
  exact ⟨_, run, reads⟩

theorem udp_waiting_returns_tables : UdpWaitingReturns p := fun tables =>
  udp_waiting_returns p.storage.udpLayer tables.udp

/-- At one clock the pull leaves UDP no more to do. -/
theorem udp_pull_work_falls : UdpPullWorkFalls p := fun {_ tick us us'} _ table run => by
  obtain ⟨_, ran, _, _, most⟩ := udp_pull_all_returns p.storage.udpLayer p.storage.udpEntries (us := us) table tick
  obtain rfl := Library.ok_inj (ran.symm.trans run)
  exact most

theorem reports_pull_returns : ReportsPullReturns p := fun {m ss} now tables => by
  obtain ⟨pulled, after, run, live⟩ := tables.tcp.pull_reports now
  obtain ⟨tcp, sets, kept⟩ : ∃ tcp : p.TcpTable, (if pulled then ok { after with touched := true, reported := true } else ok after) = ok tcp ∧
      TcpTableLive p m tcp := by
    cases pulled with
    | true => exact ⟨_, rfl, live.of_host rfl⟩
    | false => exact ⟨_, rfl, live⟩
  obtain ⟨waits, reads⟩ := udp_waiting_returns p.storage.udpLayer tables.udp
  obtain ⟨_, all, _, udp, _⟩ := udp_pull_all_returns p.storage.udpLayer p.storage.udpEntries tables.udp now
  obtain ⟨quiet, asks⟩ : ∃ quiet, (if core.option.Option.is_none ss.udp.udp.send_error then do
      let b ← sockets.udp.UdpSockets.waiting p.udp ss.udp
      ok (decide ¬ b = true) else ok false) = ok quiet := by
    split
    · rw [reads, Std.bind_ok]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  unfold sockets.upper.SocketSet.pull_transports
  simp only [run, Std.bind_ok, uncurry_apply_pair, sets]
  erw [asks]
  simp only [Std.bind_ok]
  split
  · exact ⟨_, rfl, kept, tables.udp⟩
  · rw [all, Std.bind_ok]
    exact ⟨_, rfl, kept, udp⟩

#print axioms udp_pull_returns_tables
#print axioms udp_waiting_returns_tables
#print axioms udp_pull_work_falls
#print axioms reports_pull_returns

end StackGlue.Poll
