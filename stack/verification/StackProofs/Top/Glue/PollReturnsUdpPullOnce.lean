import StackProofs.Top.Glue.PollReturnsUdpWork
import UdpLayer.Top.PullIdle
import UdpLayer.Top.PullSettles
import UdpLayer.Top.UnsendableDropped

/-! # One pull of UDP, from any table that reads back

It returns, the table reads back again, and either less is left to pull at this clock or the pull
answered nothing and kept the turn, which ends every loop of pulls. A datagram that waits for its
source passes its socket's turn and gives no answer; the socket is then out of this clock's round,
so the rows still in it get fewer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple

private abbrev rowsPl (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What one pull leaves. -/
structure UdpPulledOnce (mem : memory.Memory UM U P Rows Addr) (n : Usize) (now : U64) (u : UdpState) (had : Bool)
    (next : UdpState) : Prop where
  table : UdpTableReads mem n next
  most : udpEgressWork mem n now next ≤ udpEgressWork mem n now u
  ends : udpEgressWork mem n now next < udpEgressWork mem n now u ∨ had = false ∧ next.turn = u.turn

/-- The sockets' sources checked again: the same datagrams, each in its place. -/
private theorem rechecked_keeps (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst) (laws : RowsOk (rowsPl mem)) {n i : Usize} {u : UdpState}
    (table : UdpTableReads mem n u) (inside : i.val < n.val) {t : Rows} (again : Rechecked mem u i t) :
    UdpTableReads mem n { u with rows := t } ∧ burst mem n { u with rows := t } = burst mem n u ∧
      ∀ now, free mem n now { u with rows := t } ≤ free mem n now u := by
  cases again with
  | none place => rw [laws.none_back u.rows i _ place]; exact ⟨table, rfl, fun _ => Nat.le_refl _⟩
  | @some back sock sock' place check =>
    obtain ⟨o, back', acc⟩ := laws.law.agree u.rows i
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (acc.row_mut.symm.trans place)
    obtain ⟨es, met, pay, view⟩ := table.views i sock inside acc.row
    obtain ⟨a, addresses⟩ := table.addresses
    obtain ⟨found, _, _, out⟩ := check_source_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst
      metas sock view u.source4 u.source6 u.addresses a addresses
    obtain rfl := Library.ok_inj (out.call.symm.trans check)
    have wrote := laws.law.write u.rows i sock back' acc.row_mut found
    refine ⟨⟨wrote.count.trans table.count, fun j sk lt row => ?_, table.addresses, table.bootstrap⟩,
      UdpSameLengths.burst laws fun j lt => ?_, fun now => udp_free_le fun j sk lt row some_ round => ?_⟩
    · by_cases alike : j = i
      · subst alike
        obtain rfl := Option.some.inj (Library.ok_inj (((wrote.rows j).trans (ite_eq_left rfl)).symm.trans row))
        exact ⟨_, _, _, out.view⟩
      · exact table.views j sk lt (((wrote.rows j).trans (ite_eq_right alike)).symm.trans row)
    · by_cases alike : j = i
      · subst alike
        refine ⟨fun none_ => (by cases Library.ok_inj (acc.row.symm.trans none_)), fun sk row => ?_⟩
        obtain rfl := Option.some.inj (Library.ok_inj (acc.row.symm.trans row))
        exact ⟨_, (wrote.rows j).trans (ite_eq_left rfl), out.tx_len⟩
      · have kept := (wrote.rows j).trans (ite_eq_right alike)
        exact ⟨fun none_ => kept.trans none_, fun sk row => ⟨sk, kept.trans row, rfl⟩⟩
    · by_cases alike : j = i
      · subst alike
        obtain rfl := Option.some.inj (Library.ok_inj (((wrote.rows j).trans (ite_eq_left rfl)).symm.trans row))
        exact ⟨sock, acc.row, by rw [← out.tx_len]; exact some_, by rw [← out.deferred]; exact round⟩
      · exact ⟨sk, ((wrote.rows j).trans (ite_eq_right alike)).symm.trans row, some_, round⟩

/-- A socket that waits for its source passes the turn, and leaves this clock's round. -/
private theorem deferral_keeps (laws : RowsOk (rowsPl mem)) {n i : Usize} {u s1 next : UdpState} {now : U64}
    (table : UdpTableReads mem n u) (select : UdpSelectRun mem n u now s1 (some i)) (free_ : u.send_error = none)
    (defer : Udp.deferred_chosen mem { s1 with chosen := i } now = ok next) :
    UdpPulledOnce mem n now u false next := by
  by_cases early : now < core.num.U64.MAX
  · obtain ⟨reads, less⟩ := (udp_select_chosen laws early table free_ select).deferred_lowers laws early defer
    exact ⟨reads, Nat.le_of_lt less, .inl less⟩
  · have run : Udp.deferred_chosen mem { s1 with chosen := i } now = ok { s1 with chosen := core.num.Usize.MAX } := by
      unfold Udp.deferred_chosen
      simp [show mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s1.rows = ok n from select.count, early]
    obtain rfl := Library.ok_inj (run.symm.trans defer)
    have reads := udp_kept_reads laws table select.count select.frame select.rows
    exact ⟨⟨reads.count, reads.views, reads.addresses, reads.bootstrap⟩,
      show udpEgressWork mem n now s1 ≤ _ from udp_select_work_le laws table free_ select, .inr ⟨rfl, (udp_select_keeps laws table.count select).1⟩⟩

/-- One pull, by UDP itself. -/
theorem udp_pull_lowers (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst) (laws : RowsOk (rowsPl mem)) {n : Usize} {u : UdpState}
    (table : UdpTableReads mem n u) (now : U64) :
    ∃ p next, (UdpTakes mem).pull u now = ok (p, next) ∧ UdpPulledOnce mem n now u (pullAnswers p) next := by
  cases owed : u.send_error with
  | some why =>
    obtain ⟨p, next, run, scanned⟩ := pull_owed_returns laws table owed now
    suffices less : udpEgressWork mem n now next < udpEgressWork mem n now u from
      ⟨p, next, run, scanned.table, Nat.le_of_lt less, .inl less⟩
    refine lex_lt ?_ (free_le mem n now next)
    have one : errs u = 1 := by unfold errs; rw [owed]
    have most := errs_le next
    rcases scanned.fewer with ⟨none_, equal⟩ | less
    · have zero : errs next = 0 := by unfold errs; rw [none_]
      omega
    · omega
  | none =>
    obtain ⟨p, next, pull⟩ := udp_pull_returns metas laws table now
    obtain ⟨s1, r, select⟩ := udp_select_run laws table.count now
    obtain ⟨turn, _⟩ := udp_select_keeps laws table.count select
    have table1 := udp_kept_reads laws table select.count select.frame select.rows
    have burst1 := UdpSameLengths.burst laws (udp_kept_lengths select.rows)
    have none1 : s1.send_error = none := by
      have frame := select.frame
      unfold UdpPullFrame at frame
      rw [frame]; exact owed
    refine ⟨p, next, pull, ?_⟩
    have quiet : UdpPulledOnce mem n now u false s1 :=
      ⟨table1, udp_select_work_le laws table owed select, .inr ⟨rfl, turn⟩⟩
    obtain ⟨sel, turn', chose, left⟩ := udpPull_idle_cases (mem := mem) owed pull
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (select.run.symm.trans chose)
    obtain ⟨rfl, rfl, _⟩ | ⟨i, m, rfl, first, _, verdict⟩ := left
    · exact quiet
    obtain ⟨inside, sock, read, queued⟩ := select.chosen i rfl
    obtain ⟨rfl, _, _, _, defer⟩ | ⟨held, notLocal, s2, t, rfl, _, drop, again, rfl⟩ :=
      udp_unsendable_head ((first_copy_ok mem _ _ _).mpr first) verdict
    · exact deferral_keeps laws table select owed defer
    cases drop with
    | kept =>
      obtain ⟨rest, equal, fewer⟩ := rechecked_keeps metas laws table1 inside again
      refine ⟨rest, Nat.le_trans ?_ (udp_select_work_le laws table owed select), .inr ⟨rfl, turn⟩⟩
      unfold udpEgressWork
      rw [equal]
      exact Nat.add_le_add_left (fewer now) _
    | dropped refuse =>
      obtain ⟨rows', refused, after, fewer⟩ := udp_refuse_returns laws table1 inside read queued
      obtain rfl := Library.ok_inj (refused.symm.trans refuse)
      obtain ⟨rest, equal, _⟩ := rechecked_keeps metas laws after inside again
      suffices less : udpEgressWork mem n now { s1 with rows := t } < udpEgressWork mem n now u from
        ⟨rest, Nat.le_of_lt less, .inl less⟩
      refine lex_lt ?_ (free_le mem n now _)
      have zero : errs ({ s1 with rows := t } : UdpState) = 0 := by unfold errs; rw [none1]
      have zero' : errs u = 0 := by unfold errs; rw [owed]
      change 2 * burst mem n { s1 with rows := t } + errs ({ s1 with rows := t } : UdpState) < _
      have equal' : burst mem n { s1 with rows := t } = burst mem n { s1 with rows := rows' } := equal
      omega

/-- A pull that answers nothing leaves less to pull at this clock, or leaves UDP settled. -/
theorem udp_pull_quiet_settles (storage : StackEffect.StorageSliceVec.UdpStorageLaws mem) {n : Usize} {u next : UdpState} {now : U64}
    (table : UdpTableReads mem n u) (early : now < core.num.U64.MAX) (pull : (UdpTakes mem).pull u now = ok (.Nothing, next))
    (firsts : FirstsOutbound mem next) :
    udpEgressWork mem n now next < udpEgressWork mem n now u ∨ UdpSettled mem now next := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨s1, r, select⟩ := udp_select_run laws table.count now
  have table1 := udp_kept_reads laws table select.count select.frame select.rows
  obtain settled | ⟨i, _, turn, defer⟩ := udp_pull_settles storage.metas storage.rows table.addresses (fun s2 turn sock next_ row => by
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (select.run.symm.trans next_.select)
    exact table1.views turn sock (select.chosen turn rfl).1 row) pull firsts
  · exact .inr settled
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (select.run.symm.trans turn.select)
    have free_ : u.send_error = none := by
      cases owed : u.send_error with
      | none => rfl
      | some why =>
        obtain ⟨_, _, run, _⟩ := pull_owed_returns laws table owed now
        cases pulls_of_pull mem pull with
        | idle free _ | empty free _ _ | ready free _ _ _ | judged free _ _ _ _ => rw [owed] at free; cases free
    exact .inl ((udp_select_chosen laws early table free_ select).deferred_lowers laws early defer).2

/-- One pull of the socket set. -/
theorem udp_pull_once_returns {UE : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : StackEffect.StorageSliceVec.UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {n : Usize}
    {us : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (table : UdpTableReads udp.fictionet_layer_udpmemoryMemoryInst n us.udp) (now : U64) :
    ∃ had next, sockets.udp.UdpSockets.pull_once udp us now = ok (had, next) ∧
      UdpPulledOnce udp.fictionet_layer_udpmemoryMemoryInst n now us.udp had next.udp ∧
      (had = false → now < core.num.U64.MAX → FirstsOutbound udp.fictionet_layer_udpmemoryMemoryInst next.udp →
        udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n now next.udp <
            udpEgressWork udp.fictionet_layer_udpmemoryMemoryInst n now us.udp ∨
          UdpSettled udp.fictionet_layer_udpmemoryMemoryInst now next.udp) := by
  obtain ⟨p, out, pull, left⟩ := udp_pull_lowers (Lawful.of_chain storage.metas) (udpRowsOkOfLawful storage.rows) table now
  obtain ⟨next, once, after⟩ := pull_once_of_pull entries us pull
  refine ⟨_, next, once, by rw [after.udp_eq]; exact left, fun quiet early firsts => ?_⟩
  obtain rfl : p = .Nothing := by cases p <;> first | rfl | cases quiet
  rw [after.udp_eq] at firsts ⊢
  exact udp_pull_quiet_settles storage table early pull firsts

#print axioms udp_pull_lowers
#print axioms udp_pull_quiet_settles
#print axioms udp_pull_once_returns

end StackGlue.Poll
