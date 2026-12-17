import StackProofs.Top.Glue.PollReturnsUdpWork

/-! # A prepared datagram lowers what UDP has left to do

`prepare` chooses a socket and leaves the work as it was or less. After it the datagram is written,
or refused, or put off, or waits for an IPv6 lookup, and each of the four leaves less. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
local notation "UdpState" => Udp UM U P Rows Addr

private abbrev rowsPw (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A returned `prepare`: the selection behind it, and for a unit the datagram it is of. -/
private theorem prepare_inv (laws : RowsOk (rowsPw mem)) {n : Usize} {u v : UdpState} {now : U64}
    {o : Option (layer.Header Rd)} (table : UdpTableReads mem n u)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now = ok (o, v)) :
    (o = none ∧ (v = { u with chosen := core.num.Usize.MAX } ∨ u.send_error = none ∧ ∃ s1 r, UdpSelectRun mem n u now s1 r ∧
      v = { s1 with chosen := core.num.Usize.MAX })) ∨
    ∃ hd s1 i m, o = some hd ∧ u.send_error = none ∧ UdpSelectRun mem n u now s1 (some i) ∧ v = { s1 with chosen := i } ∧
      Udp.first mem s1 i = ok (some m) ∧ HEADER + m.len = ok hd.len := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  obtain ⟨_, owed⟩ | owed : (∃ why, u.send_error = some why) ∨ u.send_error = none := by
    cases u.send_error with
    | some why => exact .inl ⟨why, rfl⟩
    | none => exact .inr rfl
  · simp only [owed] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .inl ⟨rfl, .inl (by rw [owed])⟩
  · obtain ⟨s1, r, select⟩ := udp_select_run laws table.count now
    simp only [owed] at run
    rw [select.run] at run
    simp only [Std.bind_ok, uncurry_apply_pair] at run
    have nothing : ok (none, { s1 with chosen := core.num.Usize.MAX }) = ok (o, v) → o = none ∧
        (v = { u with chosen := core.num.Usize.MAX } ∨ u.send_error = none ∧ ∃ s1 r, UdpSelectRun mem n u now s1 r ∧
          v = { s1 with chosen := core.num.Usize.MAX }) := by
      intro equal
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj equal
      exact ⟨rfl, .inr ⟨owed, s1, r, select, rfl⟩⟩
    cases r with
    | none => exact .inl (nothing run)
    | some i =>
      obtain ⟨head, first, run⟩ := Library.bind_ok_inv run
      cases head with
      | none => exact .inl (nothing run)
      | some m =>
        obtain ⟨zero, _, run⟩ := Library.bind_ok_inv run
        have found : ∀ {hd : layer.Header Rd}, HEADER + m.len = ok hd.len → ok (some hd, { s1 with chosen := i }) = ok (o, v) →
            ∃ hd s1 i m, o = some hd ∧ u.send_error = none ∧ UdpSelectRun mem n u now s1 (some i) ∧ v = { s1 with chosen := i } ∧
              Udp.first mem s1 i = ok (some m) ∧ HEADER + m.len = ok hd.len := by
          intro hd long equal
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj equal
          exact ⟨hd, s1, i, m, rfl, owed, select, rfl, first, long⟩
        cases zero with
        | true =>
          simp only [↓reduceIte, Udp.prepare_unspecified] at run
          obtain ⟨may, _, run⟩ := Library.bind_ok_inv run
          cases may with
          | false => exact .inl (nothing run)
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨len, long, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            exact .inr (found (hd := ⟨len, _, _⟩) long run)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨may, _, run⟩ := Library.bind_ok_inv run
          cases may with
          | false => exact .inl (nothing run)
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨len, long, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            exact .inr (found (hd := ⟨len, _, _⟩) long run)

theorem udp_prepare_work_le (laws : RowsOk (rowsPw mem)) {n : Usize} {u v : UdpState} {now : U64}
    {o : Option (layer.Header Rd)} (table : UdpTableReads mem n u)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now = ok (o, v)) :
    UdpTableReads mem n v ∧ udpEgressWork mem n now v ≤ udpEgressWork mem n now u := by
  have from_ : ∀ {s1 r at_}, u.send_error = none → UdpSelectRun mem n u now s1 r →
      UdpTableReads mem n { s1 with chosen := at_ } ∧
        udpEgressWork mem n now { s1 with chosen := at_ } ≤ udpEgressWork mem n now u := by
    intro s1 r at_ quiet select
    have reads := udp_kept_reads laws table select.count select.frame select.rows
    exact ⟨⟨reads.count, reads.views, reads.addresses, reads.bootstrap⟩,
      show udpEgressWork mem n now s1 ≤ _ from udp_select_work_le laws table quiet select⟩
  rcases prepare_inv laws table run with ⟨_, rfl | ⟨quiet, _, _, select, rfl⟩⟩ | ⟨_, _, _, _, _, quiet, select, rfl, _⟩
  · exact ⟨⟨table.count, table.views, table.addresses, table.bootstrap⟩, Nat.le_refl (udpEgressWork mem n now u)⟩
  · exact from_ quiet select
  · exact from_ quiet select

/-- The socket and the datagram behind a prepared unit. -/
private theorem prepared_chosen (laws : RowsOk (rowsPw mem)) {n : Usize} {u v : UdpState} {now : U64}
    {hd : layer.Header Rd} (early : now.val < U64.max) (table : UdpTableReads mem n u)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now = ok (some hd, v)) :
    ∃ i m, UdpChosen mem n now u v i ∧ Udp.first mem v i = ok (some m) ∧ HEADER + m.len = ok hd.len := by
  have early' : now < core.num.U64.MAX := by
    change now.val < core.num.U64.MAX.val
    simpa [core.num.U64.MAX, U64.max_eq, U64.rMax] using early
  rcases prepare_inv laws table run with ⟨no, _⟩ | ⟨_, s1, i, m, is, quiet, select, rfl, first, long⟩
  · cases no
  · obtain rfl := Option.some.inj is
    exact ⟨i, m, udp_select_chosen laws early' table quiet select, first, long⟩

theorem udp_deferred_work_lt (laws : RowsOk (rowsPw mem)) {n : Usize} {u v next : UdpState} {now : U64}
    {hd : layer.Header Rd} (table : UdpTableReads mem n u) (early : now.val < U64.max)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now = ok (some hd, v))
    (defer : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem v now = ok next) :
    UdpTableReads mem n next ∧ udpEgressWork mem n now next < udpEgressWork mem n now u := by
  obtain ⟨i, _, chosen, _⟩ := prepared_chosen laws early table run
  exact chosen.deferred_lowers laws (by
    change now.val < core.num.U64.MAX.val
    simpa [core.num.U64.MAX, U64.max_eq, U64.rMax] using early) defer

theorem udp_waiting_v6_deferred_work_lt (laws : RowsOk (rowsPw mem)) {n : Usize} {u v marked next : UdpState}
    {now hop : U64} {hd : layer.Header Rd} (table : UdpTableReads mem n u) (early : now.val < U64.max)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now = ok (some hd, v))
    (waits : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem v hop = ok marked)
    (defer : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem marked now = ok next) :
    UdpTableReads mem n next ∧ udpEgressWork mem n now next < udpEgressWork mem n now u := by
  obtain ⟨i, _, chosen, _⟩ := prepared_chosen laws early table run
  exact (chosen.waits laws waits).deferred_lowers laws (by
    change now.val < core.num.U64.MAX.val
    simpa [core.num.U64.MAX, U64.max_eq, U64.rMax] using early) defer

theorem udp_unsent_work_lt (laws : RowsOk (rowsPw mem)) {n : Usize} {u v next : UdpState} {now : U64}
    {hd : layer.Header Rd} {why : Nr} (table : UdpTableReads mem n u) (early : now.val < U64.max)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now = ok (some hd, v))
    (refuse : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem v now why = ok next) :
    UdpTableReads mem n next ∧ udpEgressWork mem n now next < udpEgressWork mem n now u := by
  obtain ⟨i, _, chosen, _⟩ := prepared_chosen laws early table run
  obtain ⟨sock, read, queued, _⟩ := chosen.queued
  have at_ := chosen.chosen
  have reads : UdpTableReads mem n { v with chosen := core.num.Usize.MAX } :=
    ⟨chosen.table.count, chosen.table.views, chosen.table.addresses, chosen.table.bootstrap⟩
  obtain ⟨rows, refused, after, fewer⟩ := udp_refuse_returns laws reads chosen.inside read queued
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at refuse
  rw [at_, refused, Std.bind_ok] at refuse
  obtain ⟨_, _, refuse⟩ := Library.bind_ok_inv refuse
  obtain rfl := Library.ok_inj refuse
  exact ⟨⟨after.count, after.views, after.addresses, after.bootstrap⟩, chosen.lowers fewer⟩

/-- A written datagram is taken off its queue. -/
theorem udp_emit_work_lt (laws : RowsOk (rowsPw mem)) {n : Usize} {u v next : UdpState} {now : U64}
    {hd : layer.Header Rd} {out out' : Slice U8} (table : UdpTableReads mem n u) (early : now.val < U64.max)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now = ok (some hd, v))
    (size : out.length = hd.len.val)
    (emit : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem v now out = ok (next, out')) :
    UdpTableReads mem n next ∧ udpEgressWork mem n now next < udpEgressWork mem n now u := by
  obtain ⟨i, m, chosen, first, long⟩ := prepared_chosen laws early table run
  obtain ⟨sock, read, queued, _⟩ := chosen.queued
  obtain ⟨o, back, acc⟩ := laws.law.agree v.rows i
  obtain rfl := Library.ok_inj (acc.row.symm.trans read)
  have at_ := chosen.chosen
  obtain ⟨es, met, pay, view⟩ := chosen.table.views i sock chosen.inside read
  have front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) := by
    unfold Udp.first at first
    rw [show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row v.rows i = ok (some sock) from read, Std.bind_ok] at first
    exact first
  have whole : Slice.len out = hd.len := UScalar.eq_of_val_eq ((Slice.len_val out).trans size)
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit at emit
  obtain ⟨_, _, emit⟩ := Library.bind_ok_inv emit
  rw [at_, show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut v.rows i = _ from acc.row_mut, Std.bind_ok,
    uncurry_apply_pair] at emit
  dsimp only at emit
  rw [front, Std.bind_ok] at emit
  dsimp only at emit
  rw [long, Std.bind_ok, whole] at emit
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at emit
  obtain ⟨_, _, emit⟩ := Library.bind_ok_inv emit
  obtain ⟨_, _, emit⟩ := Library.bind_ok_inv emit
  obtain ⟨_, _, emit⟩ := Library.bind_ok_inv emit
  obtain ⟨⟨wait, _⟩, _, emit⟩ := Library.bind_ok_inv emit
  simp only [uncurry_apply_pair] at emit
  obtain ⟨_, _, emit⟩ := Library.bind_ok_inv emit
  obtain ⟨tx, pops, emit⟩ := Library.bind_ok_inv emit
  obtain ⟨_, _, emit⟩ := Library.bind_ok_inv emit
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj emit
  cases es with
  | nil => exact (queued (UScalar.eq_of_val_eq (by simpa using view.len))).elim
  | cons e rest =>
    obtain ⟨tx', pop, view'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
    have pops' : Queue.pop mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok tx := by
      rw [← pops]
      simp [Queue.pop, queued]
    obtain rfl := Library.ok_inj (pops'.symm.trans pop)
    -- the queue is the one a refusal leaves; only the wait for a lookup may differ
    obtain ⟨rows, refused, after, fewer⟩ := udp_refuse_returns laws chosen.table chosen.inside read queued
    have dropped := Library.ok_inj ((refuse_spec mem v i sock back acc.row_mut tx pop).symm.trans refused)
    have rowsIs : back (some { sock with tx, wait_v6 := .None }) = rows := congrArg (·.rows) dropped
    subst rowsIs
    have one := laws.law.write v.rows i sock back acc.row_mut { sock with tx, wait_v6 := .None }
    have two := laws.law.write v.rows i sock back acc.row_mut { sock with wait_v6 := wait, tx }
    have here := (two.rows i).trans (ite_eq_left rfl)
    have here1 := (one.rows i).trans (ite_eq_left rfl)
    have others : ∀ j, j ≠ i → (rowsPw mem).row (back (some { sock with wait_v6 := wait, tx })) j =
        (rowsPw mem).row v.rows j := fun j other => (two.rows j).trans (ite_eq_right other)
    have others1 : ∀ j, j ≠ i → (rowsPw mem).row (back (some { sock with tx, wait_v6 := .None })) j =
        (rowsPw mem).row v.rows j := fun j other => (one.rows j).trans (ite_eq_right other)
    refine ⟨⟨two.count.trans chosen.table.count, fun j sk lt row => ?_, chosen.table.addresses, chosen.table.bootstrap⟩,
      chosen.lowers (Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) fewer)⟩
    · by_cases alike : j = i
      · subst alike
        obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
        exact ⟨_, _, _, view'⟩
      · exact chosen.table.views j sk lt ((others j alike).symm.trans row)
    · refine UdpSameLengths.burst laws (u := { v with rows := back (some { sock with tx, wait_v6 := .None }) })
        fun j lt => ?_
      by_cases alike : j = i
      · subst alike
        refine ⟨fun none_ => (by cases Library.ok_inj (here1.symm.trans none_)), fun sk row => ?_⟩
        obtain rfl := Option.some.inj (Library.ok_inj (here1.symm.trans row))
        exact ⟨_, here, rfl⟩
      · have moved := (others j alike).trans (others1 j alike).symm
        exact ⟨fun none_ => moved.trans none_, fun sk row => ⟨sk, moved.trans row, rfl⟩⟩

#print axioms udp_prepare_work_le
#print axioms udp_unsent_work_lt
#print axioms udp_emit_work_lt

end StackGlue.Poll
