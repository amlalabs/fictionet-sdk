import StackProofs.Top.Glue.PollPublicPollJoinUdpReturns
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.SocketUdpDrains
import UdpLayer.Lemmas.NoHangs.Measure

/-! # The drain of UDP's refusals ends

A sync pulls until UDP owes no refusal. Each pull takes the refusal that is owed, and a new one
takes a datagram off a send queue. So the octets' queues get shorter, and the drain ends. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple

private abbrev rowsDr (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem rowTxLen_some {n : Usize} {u : UdpState} {i : Usize} {sock : Socket U P} (inside : i.val < n.val)
    (read : (rowsDr mem).row u.rows i = ok (some sock)) : rowTxLen mem n u i.val = sock.tx.len.val := by
  classical
  unfold rowTxLen
  simp only [inside, ↓reduceDIte, idx_of_val]
  have some_ : ∃ sock, (rowsDr mem).row u.rows i = ok (some sock) := ⟨sock, read⟩
  rw [dite_eq_left some_]
  exact congrArg (fun s : Socket U P => s.tx.len.val)
    (Option.some.inj (Library.ok_inj ((Classical.choose_spec some_).symm.trans read)))

open Classical in
private theorem rowTxLen_same {n : Usize} {u v : UdpState} {j : Nat}
    (alike : ∀ inside : j < n.val, (rowsDr mem).row v.rows (idx n j inside) = (rowsDr mem).row u.rows (idx n j inside)) :
    rowTxLen mem n v j = rowTxLen mem n u j := by
  have read : ∀ r₁ r₂ : Result (Option (Socket U P)), r₁ = r₂ →
      (if h : ∃ sock, r₁ = ok (some sock) then (Classical.choose h).tx.len.val else 0) =
        if h : ∃ sock, r₂ = ok (some sock) then (Classical.choose h).tx.len.val else 0 := by
    rintro _ _ rfl; rfl
  unfold rowTxLen
  split
  · rename_i inside
    exact read _ _ (alike inside)
  · rfl

private theorem sum_lt_of_one {l : List Nat} {f g : Nat → Nat} {at_ : Nat} (mem_ : at_ ∈ l)
    (le : ∀ j ∈ l, g j ≤ f j) (lt : g at_ < f at_) : (l.map g).sum < (l.map f).sum :=
  List.sum_lt_sum g f le ⟨at_, mem_, lt⟩

/-- A datagram taken off the head of a send queue. -/
theorem udp_refuse_returns (rows : RowsOk (rowsDr mem)) {n i : Usize} {u : UdpState} (table : UdpTableReads mem n u)
    {sock : Socket U P} (inside : i.val < n.val) (read : (rowsDr mem).row u.rows i = ok (some sock))
    (queued : sock.tx.len ≠ 0#usize) :
    ∃ next, Udp.refuse mem u i = ok { u with rows := next } ∧ UdpTableReads mem n { u with rows := next } ∧
      burst mem n { u with rows := next } < burst mem n u := by
  obtain ⟨o, back, acc⟩ := rows.law.agree u.rows i
  obtain rfl := Library.ok_inj (acc.row.symm.trans read)
  obtain ⟨es, met, pay, view⟩ := table.views i sock inside read
  cases es with
  | nil => exact (queued (UScalar.eq_of_val_eq (by simpa using view.len))).elim
  | cons m rest =>
    obtain ⟨tx, pop, view'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
    have wrote := rows.law.write u.rows i sock back acc.row_mut { sock with tx, wait_v6 := .None }
    have shorter : tx.len.val < sock.tx.len.val := by rw [view.len, view'.len]; simp
    have others : ∀ j, j ≠ i → (rowsDr mem).row (back (some { sock with tx, wait_v6 := .None })) j =
        (rowsDr mem).row u.rows j := fun j other => (wrote.rows j).trans (ite_eq_right other)
    have here : (rowsDr mem).row (back (some { sock with tx, wait_v6 := .None })) i =
        ok (some { sock with tx, wait_v6 := .None }) := (wrote.rows i).trans (ite_eq_left rfl)
    refine ⟨back (some { sock with tx, wait_v6 := .None }), refuse_spec mem u i sock back acc.row_mut tx pop,
      ⟨wrote.count.trans table.count, fun j sk lt row => ?_, table.addresses, table.bootstrap⟩, ?_⟩
    · by_cases alike : j = i
      · subst alike
        obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
        exact ⟨_, _, _, view'⟩
      · exact table.views j sk lt ((others j alike).symm.trans row)
    · have less : rowTxLen mem n { u with rows := back (some { sock with tx, wait_v6 := .None }) } i.val <
          rowTxLen mem n u i.val := by
        rw [rowTxLen_some inside here, rowTxLen_some inside read]
        exact shorter
      refine sum_lt_of_one (List.mem_range.mpr inside) (fun j _ => ?_) less
      by_cases alike : j = i.val
      · subst alike; exact Nat.le_of_lt less
      · exact Nat.le_of_eq (rowTxLen_same fun lt => others _ fun eq => alike (by rw [← eq, idx_val]))

/-- What a scan for a datagram to refuse leaves: nothing new, or a refusal and one datagram fewer. -/
structure UdpScanned (mem : memory.Memory UM U P Rows Addr) (n : Usize) (u next : UdpState) : Prop where
  table : UdpTableReads mem n next
  fewer : next.send_error = none ∧ burst mem n next = burst mem n u ∨ burst mem n next < burst mem n u

/-- The state read by the two scans: rows, limits and queues, never the refusal slot. -/
private theorem burst_rows {n : Usize} {u v : UdpState} (alike : v.rows = u.rows) : burst mem n v = burst mem n u := by
  unfold burst
  congr 1
  refine List.map_congr_left fun j _ => rowTxLen_same fun _ => by rw [alike]

theorem udp_queue_failed_scanned (rows : RowsOk (rowsDr mem)) {n : Usize} {u : UdpState}
    (table : UdpTableReads mem n u) (free : u.send_error = none) :
    ∃ next, Udp.queue_failed_v6 mem u = ok next ∧ UdpScanned mem n u next := by
  obtain ⟨next, run⟩ := udp_queue_failed_returns rows table
  refine ⟨next, run, ?_⟩
  cases queue_failed_resolution_effect mem _ next n table.count run with
  | unchanged => exact ⟨table, .inl ⟨free, rfl⟩⟩
  | @queued i sock popped inside read _ nonempty refuse =>
    obtain ⟨rows', refused, after, fewer⟩ := udp_refuse_returns rows table inside read nonempty
    obtain rfl := Library.ok_inj (refused.symm.trans refuse)
    exact ⟨⟨after.count, after.views, after.addresses, after.bootstrap⟩, .inr ((burst_rows rfl).trans_lt fewer)⟩

/-- One pull of an owed refusal, by UDP itself. -/
theorem pull_owed_returns (rows : RowsOk (rowsDr mem)) {n : Usize} {u : UdpState}
    (table : UdpTableReads mem n u) {why : fictionet_interface_datagrams.SendRefusal} (owed : u.send_error = some why)
    (now : U64) : ∃ p next, (UdpTakes mem).pull u now = ok (p, next) ∧ UdpScanned mem n u next := by
  have cleared : UdpTableReads mem n { u with send_error := none } :=
    ⟨table.count, table.views, table.addresses, table.bootstrap⟩
  have alike : burst mem n { u with send_error := none } = burst mem n u := burst_rows rfl
  obtain ⟨next, fails, scanned⟩ := udp_queue_failed_scanned rows cleared rfl
  exact ⟨_, next, (pull_ip_refusal_effect mem u now owed).trans (by rw [fails, Std.bind_ok]), scanned.table, alike ▸ scanned.fewer⟩

/-- From any table, the drain reaches a state that owes nothing. -/
theorem udp_send_error_drain_returns (rows : RowsOk (rowsDr mem)) {n : Usize} (now : U64) {u : UdpState}
    (table : UdpTableReads mem n u) :
    ∃ reports last, UdpRefusalPulls mem now u reports last ∧ UdpTableReads mem n last ∧ last.send_error = none := by
  generalize size : burst mem n u = k
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    cases owed : u.send_error with
    | none => exact ⟨_, u, .done owed, table, owed⟩
    | some why =>
      obtain ⟨_, next, pull, after, fewer⟩ := pull_owed_returns rows table owed now
      rcases fewer with ⟨free, _⟩ | less
      · exact ⟨_, next, .step owed pull (.done free), after, free⟩
      · obtain ⟨_, last, rest, done⟩ := ih _ (by omega) after rfl
        exact ⟨_, last, .step owed pull rest, done⟩

#print axioms udp_send_error_drain_returns

end StackGlue.Poll
