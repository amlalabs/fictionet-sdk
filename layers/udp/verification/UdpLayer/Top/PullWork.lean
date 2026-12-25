import UdpLayer.Effect.ResolutionWaiting
import UdpLayer.Lemmas.Memory
import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Top.CheckSources
import UdpLayer.Top.Pull
import UdpLayer.Top.PullSettles

/-! # One pull or egress step of UDP, from any table that reads back

From any table whose rows, send queues, address list and bootstrap mode read back (`TableReads`),
`check_sources` keeps `TableReads`, `pull` returns and keeps `TableReads` without raising `pullWork`
(lowering `pullWork`, or answering `Nothing` and keeping `turn`), a quiet pull before the end of
time lowers `pullWork` or leaves UDP settled, `prepare` keeps `TableReads` without raising
`pullWork`, and `deferred`, `waiting_for_v6` + `deferred`, `unsent`, and `emit` on a prepared unit
each keep `TableReads` and strictly lower `pullWork`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type}

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple

private abbrev rowsInst (mem : memory.Memory X M P R AD) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What a pull reads of a UDP table: `n` rows, a FIFO view of each occupied send queue, a readable
address list, and a bootstrap mode matching the memory. -/
structure TableReads (mem : memory.Memory X M P R AD) (n : Usize) (s : Udp X M P R AD) : Prop where
  count : (rowsInst mem).count s.rows = ok n
  views : ∀ i sock, i.val < n.val → (rowsInst mem).row s.rows i = ok (some sock) →
    ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay
  addresses : ∃ a, UdpEffect.ReadsAs mem.AddressListInst s.addresses a
  bootstrap : ∃ b, mem.BOOTSTRAP = ok b ∧ s.bootstrap.mode = b

/-- What UDP has left to pull at `now`: queued datagrams, a pending send error, and rows still in
this clock's round. -/
noncomputable def pullWork (mem : memory.Memory X M P R AD) (n : Usize) (now : U64) (s : Udp X M P R AD) : Nat :=
  (n.val + 1) * (2 * burst mem n s + errs s) + free mem n now s

section

variable {mem : memory.Memory X M P R AD}

private theorem rowsOkOfLawful (rows : Machines.Storage.RowsLawful (rowsInst mem)) : RowsOk (rowsInst mem) :=
  ⟨.of_chain _ ⟨rows.1, rows.2.1⟩, rows.2.2.1, rows.2.2.2⟩

open Classical in
private theorem rowTxLen_of_row {n : Usize} {u : Udp X M P R AD} {j : Nat} (inside : j < n.val)
    {o : Option (Socket M P)} (read : (rowsInst mem).row u.rows (idx n j inside) = ok o) :
    rowTxLen mem n u j = (o.map fun sock => sock.tx.len.val).getD 0 := by
  unfold rowTxLen
  rw [dite_eq_left inside]
  cases o with
  | none =>
    rw [dite_eq_right (by
      rintro ⟨_, some_⟩
      have here : (rowsInst mem).row u.rows (idx n j inside) = ok (some _) := some_
      cases Library.ok_inj (read.symm.trans here))]
    rfl
  | some sock =>
    have some_ : ∃ sock, (rowsInst mem).row u.rows (idx n j inside) = ok (some sock) := ⟨sock, read⟩
    rw [dite_eq_left some_]
    exact congrArg (fun s : Socket M P => s.tx.len.val)
      (Option.some.inj (Library.ok_inj ((Classical.choose_spec some_).symm.trans read)))

open Classical in
private theorem rowTxLen_same {n : Usize} {u v : Udp X M P R AD} {j : Nat}
    (alike : ∀ inside : j < n.val, (rowsInst mem).row v.rows (idx n j inside) = (rowsInst mem).row u.rows (idx n j inside)) :
    rowTxLen mem n v j = rowTxLen mem n u j := by
  have read : ∀ r₁ r₂ : Result (Option (Socket M P)), r₁ = r₂ →
      (if h : ∃ sock, r₁ = ok (some sock) then (Classical.choose h).tx.len.val else 0) =
        if h : ∃ sock, r₂ = ok (some sock) then (Classical.choose h).tx.len.val else 0 := by
    rintro _ _ rfl; rfl
  unfold rowTxLen
  split
  · rename_i inside
    exact read _ _ (alike inside)
  · rfl

private theorem burst_of_rows {n : Usize} {u v : Udp X M P R AD} (alike : v.rows = u.rows) :
    burst mem n v = burst mem n u := by
  unfold burst
  congr 1
  exact List.map_congr_left fun j _ => rowTxLen_same fun _ => by rw [alike]

private theorem burst_of_same_len (laws : RowsOk (rowsInst mem)) {n : Usize} {u v : Udp X M P R AD}
    (equal : ∀ i : Usize, i.val < n.val →
      ((rowsInst mem).row u.rows i = ok none → (rowsInst mem).row v.rows i = ok none) ∧
      ∀ sock, (rowsInst mem).row u.rows i = ok (some sock) →
        ∃ sock', (rowsInst mem).row v.rows i = ok (some sock') ∧ sock'.tx.len = sock.tx.len) :
    burst mem n v = burst mem n u := by
  unfold burst
  congr 1
  refine List.map_congr_left fun j listed => ?_
  have inside := List.mem_range.mp listed
  obtain ⟨o, _, acc⟩ := laws.law.agree u.rows (idx n j inside)
  obtain ⟨none_, some_⟩ := equal (idx n j inside) (by rw [idx_val]; exact inside)
  rw [rowTxLen_of_row inside acc.row]
  cases o with
  | none => rw [rowTxLen_of_row inside (none_ acc.row)]
  | some sock =>
    obtain ⟨sock', read, len⟩ := some_ sock acc.row
    rw [rowTxLen_of_row inside read]
    exact congrArg UScalar.val len

private theorem free_le_of_step {n : Usize} {now : U64} {u v : Udp X M P R AD}
    (was : ∀ (j : Usize) sk, j.val < n.val → (rowsInst mem).row v.rows j = ok (some sk) → sk.tx.len ≠ 0#usize →
      ¬ (sk.deferred = true ∧ v.deferred_at = now) → ∃ old, (rowsInst mem).row u.rows j = ok (some old) ∧
        old.tx.len ≠ 0#usize ∧ ¬ (old.deferred = true ∧ u.deferred_at = now)) :
    free mem n now v ≤ free mem n now u := by
  refine free_le_of_imp mem fun j => ?_
  rintro ⟨inside, sk, row, some_, round⟩
  obtain ⟨old, row', some', round'⟩ := was _ sk (by rw [idx_val]; exact inside) row some_ round
  exact ⟨inside, old, row', some', round'⟩

/-- What one sender selection leaves from any readable table. -/
private structure SelectOut (n : Usize) (u s1 : Udp X M P R AD) (now : U64) (r : Option Usize) : Prop where
  turn : NextTurn mem u now r s1
  table : TableReads mem n s1
  sameTurn : s1.turn = u.turn
  sameErr : s1.send_error = u.send_error
  sameAddrs : s1.addresses = u.addresses
  sameBoot : s1.bootstrap = u.bootstrap
  sameBurst : burst mem n s1 = burst mem n u
  freeLe : free mem n now s1 ≤ free mem n now u
  chosen : ∀ i, r = some i → i.val < n.val ∧ ∃ sock, (rowsInst mem).row s1.rows i = ok (some sock) ∧
    sock.tx.len ≠ 0#usize ∧ (now < core.num.U64.MAX → ¬ (sock.deferred = true ∧ s1.deferred_at = now))

private theorem select_out (laws : RowsOk (rowsInst mem)) {n : Usize} {u : Udp X M P R AD}
    (table : TableReads mem n u) (now : U64) : ∃ s1 r, SelectOut (mem := mem) n u s1 now r := by
  have reads : ∀ i, ∃ o, (rowsInst mem).row u.rows i = ok o := fun i =>
    let ⟨o, _, acc⟩ := laws.law.agree u.rows i; ⟨o, acc.row⟩
  by_cases idle : u.deferred_at = core.num.U64.MAX
  · obtain ⟨r, found, meets⟩ := next_sender_spec mem u n table.count reads
    refine ⟨u, r, .all idle found, table, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, ?_⟩
    rintro i rfl
    obtain ⟨sock, row, queued⟩ := meets.queued
    exact ⟨meets.below, sock, row, queued, fun early ⟨_, at_⟩ =>
      absurd (at_.symm.trans idle) (ne_of_lt early)⟩
  · by_cases current : now = u.deferred_at
    · obtain ⟨r, found, meets⟩ := next_sender_deferred_spec mem u n table.count reads
      have step : Udp.next_sender_maybe_deferred mem u now = ok (r, u) := by
        unfold Udp.next_sender_maybe_deferred
        rw [ite_eq_right (by simp [current]), found, Std.bind_ok]
      refine ⟨u, r, .some_wait idle step, table, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, ?_⟩
      rintro i rfl
      obtain ⟨inside, sock, row, queued, fresh⟩ := meets
      exact ⟨inside, sock, row, queued, fun _ ⟨yes, _⟩ => by rw [fresh] at yes; cases yes⟩
    · obtain ⟨rows', cleared⟩ := clear_deferred_loop_spec mem laws n n.val 0#usize u.rows (by simp) (by simp) table.count
      let s1 : Udp X M P R AD := { u with rows := rows', deferred_at := core.num.U64.MAX }
      have clearRun : Udp.clear_deferred mem u = ok s1 := by
        unfold Udp.clear_deferred
        rw [table.count, Std.bind_ok, cleared.loop, Std.bind_ok]
      have reads1 : ∀ i, ∃ o, (rowsInst mem).row s1.rows i = ok o := fun i =>
        let ⟨o, _, acc⟩ := laws.law.agree s1.rows i; ⟨o, acc.row⟩
      obtain ⟨r, found, meets⟩ := next_sender_spec mem s1 n cleared.row_count reads1
      have step : Udp.next_sender_maybe_deferred mem u now = ok (r, s1) := by
        unfold Udp.next_sender_maybe_deferred
        rw [ite_eq_left (by simpa using current), clearRun, Std.bind_ok, found, Std.bind_ok]
      have kept : ∀ i : Usize, i.val < n.val →
          ((rowsInst mem).row u.rows i = ok none → (rowsInst mem).row s1.rows i = ok none) ∧
          ∀ sock, (rowsInst mem).row u.rows i = ok (some sock) →
            (rowsInst mem).row s1.rows i = ok (some { sock with deferred := false }) :=
        fun i inside => cleared.after i (by simp) inside
      have table1 : TableReads mem n s1 := by
        refine ⟨cleared.row_count, fun i sock inside row => ?_, table.addresses, table.bootstrap⟩
        obtain ⟨o, _, acc⟩ := laws.law.agree u.rows i
        cases o with
        | none => cases Library.ok_inj (((kept i inside).1 acc.row).symm.trans row)
        | some old =>
          obtain rfl := Option.some.inj (Library.ok_inj (((kept i inside).2 old acc.row).symm.trans row))
          exact table.views i old inside acc.row
      have burst1 : burst mem n s1 = burst mem n u :=
        burst_of_same_len laws fun i inside =>
          ⟨(kept i inside).1, fun sock row => ⟨_, (kept i inside).2 sock row, rfl⟩⟩
      have free1 : free mem n now s1 ≤ free mem n now u := by
        refine free_le_of_step fun j sk inside row queued _ => ?_
        obtain ⟨o, _, acc⟩ := laws.law.agree u.rows j
        cases o with
        | none => cases Library.ok_inj (((kept j inside).1 acc.row).symm.trans row)
        | some old =>
          obtain rfl := Option.some.inj (Library.ok_inj (((kept j inside).2 old acc.row).symm.trans row))
          exact ⟨old, acc.row, queued, fun ⟨_, at_⟩ => current at_.symm⟩
      refine ⟨s1, r, .some_wait idle step, table1, rfl, rfl, rfl, rfl, burst1, free1, ?_⟩
      rintro i rfl
      obtain ⟨sock, row, queued⟩ := meets.queued
      exact ⟨meets.below, sock, row, queued, fun early ⟨_, at_⟩ =>
        absurd at_.symm (ne_of_lt early)⟩

private theorem refuse_step (laws : RowsOk (rowsInst mem)) {n i : Usize} {u : Udp X M P R AD}
    (table : TableReads mem n u) {sock : Socket M P} (inside : i.val < n.val)
    (read : (rowsInst mem).row u.rows i = ok (some sock)) (queued : sock.tx.len ≠ 0#usize) :
    ∃ rows', Udp.refuse mem u i = ok { u with rows := rows' } ∧ TableReads mem n { u with rows := rows' } ∧
      burst mem n { u with rows := rows' } < burst mem n u := by
  obtain ⟨o, back, acc⟩ := laws.law.agree u.rows i
  obtain rfl := Library.ok_inj (acc.row.symm.trans read)
  obtain ⟨es, met, pay, view⟩ := table.views i sock inside read
  cases es with
  | nil => exact (queued (UScalar.eq_of_val_eq (by simpa using view.len))).elim
  | cons m rest =>
    obtain ⟨tx, pop, view'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
    have wrote := laws.law.write u.rows i sock back acc.row_mut { sock with tx, wait_v6 := .None }
    have shorter : tx.len.val < sock.tx.len.val := by rw [view.len, view'.len]; simp
    have others : ∀ j, j ≠ i → (rowsInst mem).row (back (some { sock with tx, wait_v6 := .None })) j =
        (rowsInst mem).row u.rows j := fun j other => (wrote.rows j).trans (ite_eq_right other)
    have here : (rowsInst mem).row (back (some { sock with tx, wait_v6 := .None })) i =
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
        rw [rowTxLen_of_row inside (by rw [idx_of_val]; exact here),
          rowTxLen_of_row inside (by rw [idx_of_val]; exact read)]
        exact shorter
      refine List.sum_lt_sum _ _ (fun j _ => ?_) ⟨i.val, List.mem_range.mpr inside, less⟩
      by_cases alike : j = i.val
      · subst alike; exact Nat.le_of_lt less
      · exact Nat.le_of_eq (rowTxLen_same fun lt => others _ fun eq => alike (by rw [← eq, idx_val]))

private theorem rechecked_step (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst) (laws : RowsOk (rowsInst mem)) {n i : Usize} {u : Udp X M P R AD}
    (table : TableReads mem n u) (inside : i.val < n.val) :
    ∃ t, Rechecked mem u i t ∧ TableReads mem n { u with rows := t } ∧
      burst mem n { u with rows := t } = burst mem n u ∧
      ∀ now, free mem n now { u with rows := t } ≤ free mem n now u := by
  obtain ⟨o, back, acc⟩ := laws.law.agree u.rows i
  cases o with
  | none =>
    refine ⟨back none, .none acc.row_mut, ?_, ?_, ?_⟩
    · rw [laws.none_back u.rows i back acc.row_mut]; exact table
    · rw [laws.none_back u.rows i back acc.row_mut]
    · rw [laws.none_back u.rows i back acc.row_mut]; exact fun _ => Nat.le_refl _
  | some sock =>
    obtain ⟨es, met, pay, view⟩ := table.views i sock inside acc.row
    obtain ⟨a, addresses⟩ := table.addresses
    obtain ⟨found, _, _, out⟩ := check_source_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst
      metas sock view u.source4 u.source6 u.addresses a addresses
    have wrote := laws.law.write u.rows i sock back acc.row_mut found
    refine ⟨back (some found), .some acc.row_mut out.call,
      ⟨wrote.count.trans table.count, fun j sk lt row => ?_, table.addresses, table.bootstrap⟩,
      burst_of_same_len laws fun j lt => ?_, fun now => free_le_of_step fun j sk lt row some_ round => ?_⟩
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

private theorem deferred_chosen_step (laws : RowsOk (rowsInst mem)) {n i : Usize} {u s1 : Udp X M P R AD} {now : U64}
    (sel : SelectOut (mem := mem) n u s1 now (some i)) (free_ : u.send_error = none) :
    ∃ next, Udp.deferred_chosen mem { s1 with chosen := i } now = ok next ∧ TableReads mem n next ∧
      pullWork mem n now next ≤ pullWork mem n now u ∧
      (now < core.num.U64.MAX → pullWork mem n now next < pullWork mem n now u) ∧
      (¬ now < core.num.U64.MAX → next.turn = u.turn) := by
  have err1 : s1.send_error = none := sel.sameErr.trans free_
  have errsEq : errs s1 = errs u := by unfold errs; rw [err1, free_]
  obtain ⟨inside, sock, read, queued, fresh⟩ := sel.chosen i rfl
  by_cases early : now < core.num.U64.MAX
  · obtain ⟨o, back, acc⟩ := laws.law.agree s1.rows i
    obtain rfl := Library.ok_inj (acc.row.symm.trans read)
    have wrote := laws.law.write s1.rows i sock back acc.row_mut { sock with deferred := true }
    obtain ⟨i1, adds, _⟩ := usize_succ i n inside
    have lt : i < n := inside
    let next : Udp X M P R AD := { s1 with
      rows := back (some { sock with deferred := true })
      turn := if i1 < n then i1 else 0#usize
      chosen := core.num.Usize.MAX
      deferred_at := now }
    have run : Udp.deferred_chosen mem { s1 with chosen := i } now = ok next := by
      unfold Udp.deferred_chosen
      simp only [show (rowsInst mem).count s1.rows = ok n from sel.table.count, Std.bind_ok,
        lt, early, decide_true, Bool.and_self, ↓reduceIte, acc.row_mut, uncurry_apply_pair, adds]
      by_cases hn : i1 < n <;> simp [hn, next]
    have here : (rowsInst mem).row next.rows i = ok (some { sock with deferred := true }) :=
      (wrote.rows i).trans (ite_eq_left rfl)
    have others : ∀ j, j ≠ i → (rowsInst mem).row next.rows j = (rowsInst mem).row s1.rows j := fun j other =>
      (wrote.rows j).trans (ite_eq_right other)
    have nextReads : TableReads mem n next := by
      refine ⟨wrote.count.trans sel.table.count, fun j sk lt row => ?_, sel.table.addresses, sel.table.bootstrap⟩
      by_cases alike : j = i
      · subst alike
        obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
        exact sel.table.views j sock lt read
      · exact sel.table.views j sk lt ((others j alike).symm.trans row)
    have sameBurst : burst mem n next = burst mem n u := by
      refine (burst_of_same_len laws fun j _ => ?_).trans sel.sameBurst
      by_cases alike : j = i
      · subst alike
        refine ⟨fun none_ => (by cases Library.ok_inj (read.symm.trans none_)), fun sk row => ?_⟩
        obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans row))
        exact ⟨_, here, rfl⟩
      · exact ⟨fun none_ => (others j alike).trans none_, fun sk row => ⟨sk, (others j alike).trans row, rfl⟩⟩
    have fewer : free mem n now next < free mem n now s1 := by
      refine free_lt mem (j := i.val) (fun j => ?_) ⟨inside, sock, by rw [idx_of_val]; exact read, queued, fresh early⟩ ?_
      · rintro ⟨lt, sk, row, some_, out⟩
        have marked : sk.deferred ≠ true := fun yes => out ⟨yes, rfl⟩
        by_cases alike : idx n j lt = i
        · rw [alike] at row
          obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
          exact absurd rfl marked
        · exact ⟨lt, sk, (others _ alike).symm.trans row, some_, fun ⟨yes, _⟩ => marked yes⟩
      · rintro ⟨_, sk, row, _, out⟩
        rw [idx_of_val] at row
        obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
        exact out ⟨rfl, rfl⟩
    have less : pullWork mem n now next < pullWork mem n now u := by
      unfold pullWork
      rw [sameBurst, show errs next = errs u by unfold errs; rw [show next.send_error = none from err1, free_]]
      have := sel.freeLe
      omega
    exact ⟨next, run, nextReads, Nat.le_of_lt less, fun _ => less, fun no => absurd early no⟩
  · let next : Udp X M P R AD := { s1 with chosen := core.num.Usize.MAX }
    have run : Udp.deferred_chosen mem { s1 with chosen := i } now = ok next := by
      unfold Udp.deferred_chosen
      simp [show (rowsInst mem).count s1.rows = ok n from sel.table.count, early, next]
    have workLe : pullWork mem n now next ≤ pullWork mem n now u := by
      unfold pullWork
      rw [burst_of_rows (u := s1) (v := next) rfl, sel.sameBurst,
        show errs next = errs u from errsEq]
      exact Nat.add_le_add_left sel.freeLe _
    exact ⟨next, run, ⟨sel.table.count, sel.table.views, sel.table.addresses, sel.table.bootstrap⟩,
      workLe, fun yes => absurd yes early, fun _ => sel.sameTurn⟩

private theorem queue_failed_step (laws : RowsOk (rowsInst mem)) {n : Usize} {u : Udp X M P R AD}
    (table : TableReads mem n u) (free_ : u.send_error = none) :
    ∃ next, Udp.queue_failed_v6 mem u = ok next ∧ TableReads mem n next ∧
      (next.send_error = none ∧ burst mem n next = burst mem n u ∨ burst mem n next < burst mem n u) := by
  have loop : ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      ∃ out, Udp.queue_failed_v6_loop mem u.rows u.turn u.chosen u.source4 u.source6 u.addresses u.size4_max
        u.size6_max u.send_error u.send_error_at u.ephemeral_key u.ephemeral_binds u.deferred_at u.bootstrap
        u.too_big u.config n at_ = ok out := by
    intro k
    induction k with
    | zero =>
      intro at_ left le
      have stop : ¬ at_ < n := by scalar_tac
      exact ⟨_, by rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_right stop]⟩
    | succ k ih =>
      intro at_ left le
      have more : at_ < n := by scalar_tac
      obtain ⟨at1, added, _⟩ := usize_succ at_ n (by scalar_tac)
      obtain ⟨out, rest⟩ := ih at1 (by omega) (by omega)
      obtain ⟨o, _, acc⟩ := laws.law.agree u.rows at_
      rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_left more, acc.row, Std.bind_ok]
      cases o with
      | none => exact ⟨out, by simp only [added, Std.bind_ok, rest]⟩
      | some sock =>
        by_cases queued : sock.tx.len = 0#usize
        · cases wait : sock.wait_v6 <;> exact ⟨out, by simp [wait, queued, added, rest]⟩
        · obtain ⟨_, refused, _⟩ := refuse_step laws table (by scalar_tac) acc.row queued
          cases wait : sock.wait_v6 with
          | Failed => exact ⟨_, by simp [wait, queued, refused]; rfl⟩
          | _ => exact ⟨out, by simp [wait, added, rest]⟩
  obtain ⟨out, loopRun⟩ := loop n.val 0#usize (by simp) (by simp)
  have run : ∃ next, Udp.queue_failed_v6 mem u = ok next := by
    unfold Udp.queue_failed_v6
    rw [free_] at loopRun ⊢
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, table.count,
      Std.bind_ok, loopRun]
    exact ⟨_, rfl⟩
  obtain ⟨next, run⟩ := run
  refine ⟨next, run, ?_⟩
  cases queue_failed_resolution_effect mem u next n table.count run with
  | unchanged => exact ⟨table, .inl ⟨free_, rfl⟩⟩
  | @queued i sock popped inside read _ nonempty refuse =>
    obtain ⟨rows', refused, after, fewer⟩ := refuse_step laws table inside read nonempty
    obtain rfl := Library.ok_inj (refused.symm.trans refuse)
    exact ⟨⟨after.count, after.views, after.addresses, after.bootstrap⟩, .inr ((burst_of_rows rfl).trans_lt fewer)⟩

private theorem awaits_returns (u : Udp X M P R AD) (m : Meta) : ∃ b, Udp.awaits_source mem u m = ok b := by
  obtain ⟨b, fit, _⟩ := fits_family_ok m.remote m.len u.size4_max u.size6_max
  unfold Udp.awaits_source
  rcases m.local with a | a <;> rcases remote : m.remote with r | r <;> rw [remote] at fit <;>
    simp [lift, fit]

private theorem held_returns {u : Udp X M P R AD} {a : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst u.addresses a) (m : Meta) :
    ∃ b, Udp.held_source mem u m = ok b := by
  obtain ⟨b, fit, _⟩ := fits_family_ok m.remote m.len u.size4_max u.size6_max
  obtain ⟨_, _, same_, _⟩ := named_reads m
  unfold Udp.held_source
  rw [same_, Std.bind_ok, UdpEffect.check_eq reads, Std.bind_ok, fit]
  cases UdpEffect.checkOf u.source4 u.source6 a m.local <;> simp

/-- One pull of UDP returns, keeps the table readable, and never raises `pullWork`; it lowers
`pullWork`, or answers `Nothing` and keeps `turn`. -/
theorem udp_pull_work
    (metas : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : Machines.Storage.RowsLawful (rowsInst mem))
    {n : Usize} {s : Udp X M P R AD} (table : TableReads mem n s) (now : U64) :
    ∃ p next, (UdpTakes mem).pull s now = ok (p, next) ∧ TableReads mem n next ∧
      pullWork mem n now next ≤ pullWork mem n now s ∧
      (pullWork mem n now next < pullWork mem n now s ∨ p = .Nothing ∧ next.turn = s.turn) := by
  have laws := rowsOkOfLawful rows
  have metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst :=
    Lawful.of_chain metas
  cases owed : s.send_error with
  | some why =>
    have cleared : TableReads mem n { s with send_error := none } :=
      ⟨table.count, table.views, table.addresses, table.bootstrap⟩
    obtain ⟨next, fails, after, fewer⟩ := queue_failed_step laws cleared rfl
    have run : (UdpTakes mem).pull s now =
        ok (.Up (.IpResult (some s.send_error_at) (.Refused why)), next) :=
      (pull_ip_refusal_effect mem s now owed).trans (by rw [fails, Std.bind_ok])
    have sameBurst : burst mem n { s with send_error := none } = burst mem n s := burst_of_rows rfl
    have less : pullWork mem n now next < pullWork mem n now s := by
      refine lex_lt ?_ (free_le mem n now next)
      have one : errs s = 1 := by unfold errs; rw [owed]
      have most := errs_le next
      rcases fewer with ⟨none_, equal⟩ | dropped
      · have zero : errs next = 0 := by unfold errs; rw [none_]
        rw [sameBurst] at equal
        omega
      · rw [sameBurst] at dropped
        omega
    exact ⟨_, next, run, after, Nat.le_of_lt less, .inl less⟩
  | none =>
    obtain ⟨s1, r, sel⟩ := select_out laws table now
    have err1 : s1.send_error = none := sel.sameErr.trans owed
    have work1 : pullWork mem n now s1 ≤ pullWork mem n now s := by
      unfold pullWork
      rw [sel.sameBurst, show errs s1 = errs s by unfold errs; rw [err1, owed]]
      exact Nat.add_le_add_left sel.freeLe _
    cases r with
    | none =>
      exact ⟨.Nothing, s1, pull_of_pulls mem (.idle owed sel.turn), sel.table, work1, .inr ⟨rfl, sel.sameTurn⟩⟩
    | some i =>
      obtain ⟨inside, sock, read, queued, _⟩ := sel.chosen i rfl
      obtain ⟨es, met, pay, view⟩ := sel.table.views i sock inside read
      cases es with
      | nil => exact (queued (UScalar.eq_of_val_eq (by simpa using view.len))).elim
      | cons m rest =>
        have front := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
        have first : Udp.first mem s1 i = ok (some m) := (first_effect mem _ _ _).mpr (.socket read front)
        have copied := (first_copy_ok mem _ _ _).mpr first
        obtain ⟨boot, mode, at_⟩ := sel.table.bootstrap
        have unspecified_ : unspecified_source mem m s1.bootstrap = ok (unspecOf m.entry && acquiringOf boot) := by
          rw [← UdpLayerMemory.with_boot mem mode]; exact unspecified_source_spec mem boot m s1.bootstrap at_
        obtain ⟨can, canGo⟩ : ∃ can, CanGo mem s1 m can := by
          cases which : unspecOf m.entry && acquiringOf boot with
          | true =>
            obtain ⟨b, run, _⟩ := sendable_unspecified_spec mem boot s1 at_ m n sel.table.count fun j =>
              let ⟨o, _, acc⟩ := laws.law.agree s1.rows j; ⟨o, acc.row⟩
            rw [UdpLayerMemory.with_boot mem mode] at run
            exact ⟨b, .acquiring (unspecified_.trans (by rw [which])) run⟩
          | false =>
            obtain ⟨b, run, _⟩ := sendable_spec mem s1 m
            exact ⟨b, .sourced (unspecified_.trans (by rw [which])) run⟩
        cases can with
        | true =>
          exact ⟨.Nothing, s1, pull_of_pulls mem (.ready owed sel.turn first canGo), sel.table, work1,
            .inr ⟨rfl, sel.sameTurn⟩⟩
        | false =>
          obtain ⟨fits, fit', _⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
          have ends : ∀ held notLocal, Verdict mem s1 i m held false notLocal →
              ∃ p next, (UdpTakes mem).pull s now = ok (p, next) ∧ TableReads mem n next ∧
                pullWork mem n now next ≤ pullWork mem n now s ∧
                (pullWork mem n now next < pullWork mem n now s ∨ p = .Nothing ∧ next.turn = s.turn) := by
            intro held notLocal verdict
            cases held with
            | true =>
              obtain ⟨t, again, after, sameBurst, freeLe⟩ := rechecked_step metaLaw laws sel.table inside
              have run := pull_of_pulls mem (.judged owed sel.turn first canGo (.checked verdict .kept again))
              have ans : answerOf i m true notLocal = .Nothing := rfl
              have workLe : pullWork mem n now { s1 with rows := t } ≤ pullWork mem n now s := by
                refine Nat.le_trans ?_ work1
                unfold pullWork
                rw [sameBurst]
                exact Nat.add_le_add_left (freeLe now) _
              exact ⟨_, { s1 with rows := t }, run, after, workLe, .inr ⟨ans, sel.sameTurn⟩⟩
            | false =>
              obtain ⟨rows', refused, midReads, fewer⟩ := refuse_step laws sel.table inside read queued
              obtain ⟨t, again, after, sameBurst, _⟩ := rechecked_step metaLaw laws midReads inside
              have run := pull_of_pulls mem (.judged owed sel.turn first canGo (.checked verdict (.dropped refused) again))
              have less : pullWork mem n now { s1 with rows := t } < pullWork mem n now s := by
                refine lex_lt ?_ (free_le mem n now _)
                have zero : errs ({ s1 with rows := t } : Udp X M P R AD) = 0 := by unfold errs; rw [err1]
                have zero' : errs s = 0 := by unfold errs; rw [owed]
                have burstEq : burst mem n ({ s1 with rows := t } : Udp X M P R AD) =
                    burst mem n { s1 with rows := rows' } := sameBurst
                have burst1 := sel.sameBurst
                omega
              exact ⟨_, { s1 with rows := t }, run, after, Nat.le_of_lt less, .inl less⟩
          cases which : unspecOf m.entry && acquiringOf boot with
          | true => exact ends _ _ (.unspecified copied (unspecified_.trans (by rw [which])) fit')
          | false =>
            obtain ⟨a, addresses⟩ := sel.table.addresses
            obtain ⟨held, isHeld⟩ := held_returns addresses m
            obtain ⟨waits, isWaiting⟩ := awaits_returns s1 m
            have verdict := Verdict.specified copied (unspecified_.trans (by rw [which])) isHeld isWaiting fit'
            cases waits with
            | false => exact ends _ _ verdict
            | true =>
              obtain ⟨next, defer, after, workLe, earlyLt, lateTurn⟩ := deferred_chosen_step laws sel owed
              have run := pull_of_pulls mem (.judged owed sel.turn first canGo (.deferred verdict defer))
              by_cases early : now < core.num.U64.MAX
              · exact ⟨.Nothing, next, run, after, workLe, .inl (earlyLt early)⟩
              · exact ⟨.Nothing, next, run, after, workLe, .inr ⟨rfl, lateTurn early⟩⟩

/-- A pull that answers `Nothing` before the end of time either lowers `pullWork` or leaves UDP
settled. -/
theorem udp_pull_quiet_lowers_or_settles
    (metas : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : Machines.Storage.RowsLawful (rowsInst mem))
    {n : Usize} {s next : Udp X M P R AD} {now : U64}
    (table : TableReads mem n s) (early : now < core.num.U64.MAX)
    (run : (UdpTakes mem).pull s now = ok (.Nothing, next))
    (firsts : FirstsOutbound mem next) :
    pullWork mem n now next < pullWork mem n now s ∨ UdpSettled mem now next := by
  have laws := rowsOkOfLawful rows
  obtain ⟨s1, r, sel⟩ := select_out laws table now
  obtain settled | ⟨i, s2, turn, defer⟩ := udp_pull_settles metas rows table.addresses (fun s2 turn sock next_ row => by
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((sel.turn.select mem).symm.trans (next_.select mem))
    exact sel.table.views turn sock (sel.chosen turn rfl).1 row) run firsts
  · exact .inr settled
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((sel.turn.select mem).symm.trans (turn.select mem))
    have free_ : s.send_error = none := (udp_pull_nothing_no_error mem run).1
    obtain ⟨next', defer', _, _, earlyLt, _⟩ := deferred_chosen_step laws sel free_
    obtain rfl := Library.ok_inj (defer'.symm.trans defer)
    exact .inl (earlyLt early)

/-- `check_sources` returns from any readable table and keeps it readable. -/
theorem udp_check_sources_reads
    (metas : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : Machines.Storage.RowsLawful (rowsInst mem))
    {n : Usize} {s : Udp X M P R AD} (table : TableReads mem n s) :
    ∃ next, Udp.check_sources mem s = ok next ∧ TableReads mem n next := by
  have laws := rowsOkOfLawful rows
  obtain ⟨a, reads⟩ := table.addresses
  obtain ⟨outRows, run, checked⟩ := udp_check_sources (.of_chain metas) laws table.count reads table.views
  refine ⟨_, run, checked.count, fun i sock' lt read => ?_, table.addresses, table.bootstrap⟩
  obtain ⟨old, _, acc⟩ := laws.law.agree s.rows i
  cases old with
  | none => cases Library.ok_inj ((checked.empty i (by simp) lt acc.row).symm.trans read)
  | some sock =>
    obtain ⟨es, met, pay, view⟩ := table.views i sock lt acc.row
    obtain ⟨new, es', met', read', out⟩ := checked.row i sock es met pay (by simp) lt acc.row view
    obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans read))
    exact ⟨es', met', pay, out.view⟩

private theorem prepare_inv (laws : RowsOk (rowsInst mem)) {n : Usize} {u v : Udp X M P R AD} {now : U64}
    {o : Option (fictionet_core.layer.Header Rd)} (table : TableReads mem n u)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem u now = ok (o, v)) :
    (o = none ∧ (v = { u with chosen := core.num.Usize.MAX } ∨
      u.send_error = none ∧ ∃ s1 r, SelectOut (mem := mem) n u s1 now r ∧
        v = { s1 with chosen := core.num.Usize.MAX })) ∨
    ∃ hd s1 i m, o = some hd ∧ u.send_error = none ∧ SelectOut (mem := mem) n u s1 now (some i) ∧
      v = { s1 with chosen := i } ∧ Udp.first mem s1 i = ok (some m) ∧ HEADER + m.len = ok hd.len := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  obtain owed | ⟨why, owed⟩ : u.send_error = none ∨ ∃ why, u.send_error = some why := by
    cases u.send_error <;> simp
  · obtain ⟨s1, r, sel⟩ := select_out laws table now
    simp only [owed] at run
    rw [sel.turn.select mem] at run
    simp only [Std.bind_ok, uncurry_apply_pair] at run
    have nothing : ok (none, { s1 with chosen := core.num.Usize.MAX }) = ok (o, v) → o = none ∧
        (v = { u with chosen := core.num.Usize.MAX } ∨
          u.send_error = none ∧ ∃ s1 r, SelectOut (mem := mem) n u s1 now r ∧
            v = { s1 with chosen := core.num.Usize.MAX }) := by
      intro equal
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj equal
      exact ⟨rfl, .inr ⟨owed, s1, r, sel, rfl⟩⟩
    cases r with
    | none => exact .inl (nothing run)
    | some i =>
      obtain ⟨head, first, run⟩ := Library.bind_ok_inv run
      cases head with
      | none => exact .inl (nothing run)
      | some m =>
        obtain ⟨zero, _, run⟩ := Library.bind_ok_inv run
        have found : ∀ {hd : fictionet_core.layer.Header Rd}, HEADER + m.len = ok hd.len →
            ok (some hd, { s1 with chosen := i }) = ok (o, v) →
            ∃ hd s1 i m, o = some hd ∧ u.send_error = none ∧ SelectOut (mem := mem) n u s1 now (some i) ∧
              v = { s1 with chosen := i } ∧ Udp.first mem s1 i = ok (some m) ∧ HEADER + m.len = ok hd.len := by
          intro hd long equal
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj equal
          exact ⟨hd, s1, i, m, rfl, owed, sel, rfl, first, long⟩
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
  · simp only [owed] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .inl ⟨rfl, .inl (by rw [owed])⟩

/-- `prepare` keeps a readable table and never raises `pullWork`. -/
theorem udp_prepare_work_le
    (rows : Machines.Storage.RowsLawful (rowsInst mem))
    {n : Usize} {s v : Udp X M P R AD} {now : U64} {o : Option (fictionet_core.layer.Header Rd)}
    (table : TableReads mem n s)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (o, v)) :
    TableReads mem n v ∧ pullWork mem n now v ≤ pullWork mem n now s := by
  have laws := rowsOkOfLawful rows
  have fromSel : ∀ {s1 r at_}, s.send_error = none → SelectOut (mem := mem) n s s1 now r →
      TableReads mem n { s1 with chosen := at_ } ∧
        pullWork mem n now { s1 with chosen := at_ } ≤ pullWork mem n now s := by
    intro s1 r at_ quiet sel
    have err1 : s1.send_error = none := sel.sameErr.trans quiet
    refine ⟨⟨sel.table.count, sel.table.views, sel.table.addresses, sel.table.bootstrap⟩, ?_⟩
    unfold pullWork
    rw [burst_of_rows (u := s1) (v := { s1 with chosen := at_ }) rfl, sel.sameBurst,
      show errs ({ s1 with chosen := at_ } : Udp X M P R AD) = errs s by unfold errs; rw [err1, quiet]]
    exact Nat.add_le_add_left sel.freeLe _
  rcases prepare_inv laws table run with ⟨_, rfl | ⟨quiet, _, _, sel, rfl⟩⟩ | ⟨_, _, _, _, _, quiet, sel, rfl, _⟩
  · exact ⟨⟨table.count, table.views, table.addresses, table.bootstrap⟩, Nat.le_refl _⟩
  · exact fromSel quiet sel
  · exact fromSel quiet sel

/-- Deferring a prepared datagram before the end of time keeps the table readable and lowers `pullWork`. -/
theorem udp_deferred_work_lt
    (rows : Machines.Storage.RowsLawful (rowsInst mem))
    {n : Usize} {s v next : Udp X M P R AD} {now : U64} {hd : fictionet_core.layer.Header Rd}
    (table : TableReads mem n s) (early : now.val < U64.max)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (some hd, v))
    (defer : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem v now = ok next) :
    TableReads mem n next ∧ pullWork mem n now next < pullWork mem n now s := by
  have laws := rowsOkOfLawful rows
  have early' : now < core.num.U64.MAX := by
    change now.val < core.num.U64.MAX.val
    simpa [core.num.U64.MAX, U64.max_eq, U64.rMax] using early
  rcases prepare_inv laws table run with ⟨no, _⟩ | ⟨_, s1, i, _, _, quiet, sel, rfl, _⟩
  · cases no
  · obtain ⟨next', defer', after, _, earlyLt, _⟩ := deferred_chosen_step laws sel quiet
    obtain rfl := Library.ok_inj (defer'.symm.trans defer)
    exact ⟨after, earlyLt early'⟩

/-- Marking a prepared datagram as waiting for IPv6 lookup and then deferring it before the end of
time keeps the table readable and lowers `pullWork`. -/
theorem udp_waiting_v6_deferred_work_lt
    (rows : Machines.Storage.RowsLawful (rowsInst mem))
    {n : Usize} {s v marked next : Udp X M P R AD} {now hop : U64} {hd : fictionet_core.layer.Header Rd}
    (table : TableReads mem n s) (early : now.val < U64.max)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (some hd, v))
    (waits : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem v hop = ok marked)
    (defer : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem marked now = ok next) :
    TableReads mem n next ∧ pullWork mem n now next < pullWork mem n now s := by
  have laws := rowsOkOfLawful rows
  have early' : now < core.num.U64.MAX := by
    change now.val < core.num.U64.MAX.val
    simpa [core.num.U64.MAX, U64.max_eq, U64.rMax] using early
  rcases prepare_inv laws table run with ⟨no, _⟩ | ⟨_, s1, i, _, _, quiet, sel, rfl, _⟩
  · cases no
  · obtain ⟨inside, sock, read, queued, fresh⟩ := sel.chosen i rfl
    obtain ⟨marked', waitRun, effect⟩ := waiting_for_v6_effect mem laws { s1 with chosen := i } hop
    obtain rfl := Library.ok_inj (waits.symm.trans waitRun)
    rcases effect with ⟨rfl, _⟩ | ⟨sock', selected, fields, count, rowsEq⟩
    · obtain ⟨next', defer', after, _, earlyLt, _⟩ := deferred_chosen_step laws sel quiet
      obtain rfl := Library.ok_inj (defer'.symm.trans defer)
      exact ⟨after, earlyLt early'⟩
    · obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans selected))
      have here : (rowsInst mem).row marked.rows i = ok (some { sock with wait_v6 := .Resolving hop }) := by
        simpa [queued] using rowsEq i
      have others : ∀ j, j ≠ i → (rowsInst mem).row marked.rows j = (rowsInst mem).row s1.rows j :=
        fun j ne => (rowsEq j).trans (ite_eq_right ne)
      have deferredAt : marked.deferred_at = s1.deferred_at := by rw [fields]
      have markedReads : TableReads mem n marked := by
        refine ⟨count.trans sel.table.count, fun j sk lt row => ?_, by rw [fields]; exact sel.table.addresses,
          by rw [fields]; exact sel.table.bootstrap⟩
        by_cases alike : j = i
        · subst alike
          obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
          exact sel.table.views j sock lt read
        · exact sel.table.views j sk lt ((others j alike).symm.trans row)
      have markedBurst : burst mem n marked = burst mem n s := by
        refine (burst_of_same_len laws fun j _ => ?_).trans sel.sameBurst
        by_cases alike : j = i
        · subst alike
          refine ⟨fun none_ => (by cases Library.ok_inj (read.symm.trans none_)), fun sk row => ?_⟩
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans row))
          exact ⟨_, here, rfl⟩
        · exact ⟨fun none_ => (others j alike).trans none_, fun sk row => ⟨sk, (others j alike).trans row, rfl⟩⟩
      have markedFree : free mem n now marked ≤ free mem n now s := by
        refine (free_le_of_step fun j sk lt row some_ out => ?_).trans sel.freeLe
        by_cases alike : j = i
        · subst alike
          obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
          exact ⟨sock, read, some_, by rw [← deferredAt]; exact out⟩
        · exact ⟨sk, (others j alike).symm.trans row, some_, by rw [← deferredAt]; exact out⟩
      have markedChosen : marked.chosen = i := by rw [fields]
      have err1 : marked.send_error = none := (by rw [fields] : marked.send_error = s1.send_error).trans (sel.sameErr.trans quiet)
      obtain ⟨o, back, acc⟩ := laws.law.agree marked.rows i
      obtain rfl := Library.ok_inj (acc.row.symm.trans here)
      have wrote := laws.law.write marked.rows i _ back acc.row_mut { sock with wait_v6 := .Resolving hop, deferred := true }
      obtain ⟨i1, adds, _⟩ := usize_succ i n inside
      have lt : i < n := inside
      let last : Udp X M P R AD := { marked with
        rows := back (some { sock with wait_v6 := .Resolving hop, deferred := true })
        turn := if i1 < n then i1 else 0#usize
        chosen := core.num.Usize.MAX
        deferred_at := now }
      have deferRun : Udp.deferred_chosen mem marked now = ok last := by
        unfold Udp.deferred_chosen
        simp only [show (rowsInst mem).count marked.rows = ok n from markedReads.count, Std.bind_ok,
          markedChosen, lt, early', decide_true, Bool.and_self, ↓reduceIte, acc.row_mut, uncurry_apply_pair, adds]
        by_cases hn : i1 < n <;> simp [hn, last]
      obtain rfl := Library.ok_inj (deferRun.symm.trans defer)
      have here' : (rowsInst mem).row last.rows i = ok (some { sock with wait_v6 := .Resolving hop, deferred := true }) :=
        (wrote.rows i).trans (ite_eq_left rfl)
      have others' : ∀ j, j ≠ i → (rowsInst mem).row last.rows j = (rowsInst mem).row marked.rows j :=
        fun j ne => (wrote.rows j).trans (ite_eq_right ne)
      have lastReads : TableReads mem n last := by
        refine ⟨wrote.count.trans markedReads.count, fun j sk lt row => ?_, markedReads.addresses, markedReads.bootstrap⟩
        by_cases alike : j = i
        · subst alike
          obtain rfl := Option.some.inj (Library.ok_inj (here'.symm.trans row))
          exact sel.table.views j sock lt read
        · exact markedReads.views j sk lt ((others' j alike).symm.trans row)
      have lastBurst : burst mem n last = burst mem n s := by
        refine (burst_of_same_len laws fun j _ => ?_).trans markedBurst
        by_cases alike : j = i
        · subst alike
          refine ⟨fun none_ => (by cases Library.ok_inj (here.symm.trans none_)), fun sk row => ?_⟩
          obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
          exact ⟨_, here', rfl⟩
        · exact ⟨fun none_ => (others' j alike).trans none_, fun sk row => ⟨sk, (others' j alike).trans row, rfl⟩⟩
      have fewer : free mem n now last < free mem n now marked := by
        refine free_lt mem (j := i.val) (fun j => ?_)
          ⟨inside, { sock with wait_v6 := .Resolving hop }, by rw [idx_of_val]; exact here, queued,
            by rw [deferredAt]; exact fresh early'⟩ ?_
        · rintro ⟨lt, sk, row, some_, out⟩
          have mark : sk.deferred ≠ true := fun yes => out ⟨yes, rfl⟩
          by_cases alike : idx n j lt = i
          · rw [alike] at row
            obtain rfl := Option.some.inj (Library.ok_inj (here'.symm.trans row))
            exact absurd rfl mark
          · exact ⟨lt, sk, (others' _ alike).symm.trans row, some_, fun ⟨yes, _⟩ => mark yes⟩
        · rintro ⟨_, sk, row, _, out⟩
          rw [idx_of_val] at row
          obtain rfl := Option.some.inj (Library.ok_inj (here'.symm.trans row))
          exact out ⟨rfl, rfl⟩
      refine ⟨lastReads, ?_⟩
      unfold pullWork
      rw [lastBurst, show errs last = errs s by unfold errs; rw [show last.send_error = none from err1, quiet]]
      omega

/-- Refusing a prepared datagram (`unsent`) keeps the table readable and lowers `pullWork`. -/
theorem udp_unsent_work_lt
    (rows : Machines.Storage.RowsLawful (rowsInst mem))
    {n : Usize} {s v next : Udp X M P R AD} {now : U64} {hd : fictionet_core.layer.Header Rd} {why : Nr}
    (table : TableReads mem n s)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (some hd, v))
    (refuse : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem v now why = ok next) :
    TableReads mem n next ∧ pullWork mem n now next < pullWork mem n now s := by
  have laws := rowsOkOfLawful rows
  rcases prepare_inv laws table run with ⟨no, _⟩ | ⟨_, s1, i, _, _, quiet, sel, rfl, _⟩
  · cases no
  · obtain ⟨inside, sock, read, queued, _⟩ := sel.chosen i rfl
    let s1m : Udp X M P R AD := { s1 with chosen := core.num.Usize.MAX }
    have reads : TableReads mem n s1m :=
      ⟨sel.table.count, sel.table.views, sel.table.addresses, sel.table.bootstrap⟩
    obtain ⟨rows', refused, after, fewer⟩ := refuse_step laws reads inside read queued
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent at refuse
    dsimp only at refuse
    rw [show Udp.refuse mem { s1 with chosen := core.num.Usize.MAX } i = ok { s1m with rows := rows' } from refused,
      Std.bind_ok] at refuse
    obtain ⟨_, _, refuse⟩ := Library.bind_ok_inv refuse
    have nextEq := Library.ok_inj refuse
    refine ⟨⟨by rw [← nextEq]; exact after.count,
      fun j sk lt row => after.views j sk lt (by rw [← nextEq] at row; exact row),
      by rw [← nextEq]; exact after.addresses, by rw [← nextEq]; exact after.bootstrap⟩, ?_⟩
    refine lex_lt ?_ (free_le mem n now _)
    have burstEq : burst mem n next = burst mem n { s1m with rows := rows' } :=
      burst_of_rows (by rw [← nextEq])
    have burst1 : burst mem n s1m = burst mem n s :=
      (burst_of_rows (u := s1) rfl).trans sel.sameBurst
    have errNext : errs next = 1 := by unfold errs; rw [show next.send_error = some why by rw [← nextEq]]
    have errS : errs s = 0 := by unfold errs; rw [quiet]
    omega

/-- Emitting a prepared datagram keeps the table readable and lowers `pullWork`. -/
theorem udp_emit_work_lt
    (rows : Machines.Storage.RowsLawful (rowsInst mem))
    {n : Usize} {s v next : Udp X M P R AD} {now : U64} {hd : fictionet_core.layer.Header Rd} {out out' : Slice U8}
    (table : TableReads mem n s)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (some hd, v))
    (size : out.length = hd.len.val)
    (emit : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem v now out = ok (next, out')) :
    TableReads mem n next ∧ pullWork mem n now next < pullWork mem n now s := by
  have laws := rowsOkOfLawful rows
  rcases prepare_inv laws table run with ⟨no, _⟩ | ⟨_, s1, i, m, is, quiet, sel, rfl, first, long⟩
  · cases no
  · obtain rfl := Option.some.inj is
    obtain ⟨inside, sock, read, queued, _⟩ := sel.chosen i rfl
    obtain ⟨o, back, acc⟩ := laws.law.agree s1.rows i
    obtain rfl := Library.ok_inj (acc.row.symm.trans read)
    obtain ⟨es, met, pay, view⟩ := sel.table.views i sock inside read
    have front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) := by
      unfold Udp.first at first
      rw [show (rowsInst mem).row s1.rows i = ok (some sock) from read, Std.bind_ok] at first
      exact first
    have whole : Slice.len out = hd.len := UScalar.eq_of_val_eq ((Slice.len_val out).trans size)
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit at emit
    dsimp only at emit
    obtain ⟨_, _, emit⟩ := Library.bind_ok_inv emit
    rw [show (rowsInst mem).row_mut s1.rows i = _ from acc.row_mut, Std.bind_ok, uncurry_apply_pair] at emit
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
    obtain ⟨nextEq, _⟩ := Library.ok_pair_inj emit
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
      obtain ⟨rows', refused, after, fewer⟩ := refuse_step laws sel.table inside read queued
      have dropped := Library.ok_inj ((refuse_spec mem s1 i sock back acc.row_mut tx pop).symm.trans refused)
      have rowsIs : back (some { sock with tx, wait_v6 := .None }) = rows' := congrArg (·.rows) dropped
      subst rowsIs
      have one := laws.law.write s1.rows i sock back acc.row_mut { sock with tx, wait_v6 := .None }
      have two := laws.law.write s1.rows i sock back acc.row_mut { sock with wait_v6 := wait, tx }
      have here := (two.rows i).trans (ite_eq_left rfl)
      have here1 := (one.rows i).trans (ite_eq_left rfl)
      have others : ∀ j, j ≠ i → (rowsInst mem).row (back (some { sock with wait_v6 := wait, tx })) j =
          (rowsInst mem).row s1.rows j := fun j ne => (two.rows j).trans (ite_eq_right ne)
      have others1 : ∀ j, j ≠ i → (rowsInst mem).row (back (some { sock with tx, wait_v6 := .None })) j =
          (rowsInst mem).row s1.rows j := fun j ne => (one.rows j).trans (ite_eq_right ne)
      have sameBurst : burst mem n { s1 with rows := back (some { sock with wait_v6 := wait, tx }) } =
          burst mem n { s1 with rows := back (some { sock with tx, wait_v6 := .None }) } := by
        refine burst_of_same_len laws fun j lt => ?_
        by_cases alike : j = i
        · subst alike
          refine ⟨fun none_ => (by cases Library.ok_inj (here1.symm.trans none_)), fun sk row => ?_⟩
          obtain rfl := Option.some.inj (Library.ok_inj (here1.symm.trans row))
          exact ⟨_, here, rfl⟩
        · have moved := (others j alike).trans (others1 j alike).symm
          exact ⟨fun none_ => moved.trans none_, fun sk row => ⟨sk, moved.trans row, rfl⟩⟩
      refine ⟨⟨by rw [← nextEq]; exact two.count.trans sel.table.count, fun j sk lt row => ?_,
        by rw [← nextEq]; exact sel.table.addresses, by rw [← nextEq]; exact sel.table.bootstrap⟩, ?_⟩
      · rw [← nextEq] at row
        by_cases alike : j = i
        · subst alike
          obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
          exact ⟨_, _, _, view'⟩
        · exact sel.table.views j sk lt ((others j alike).symm.trans row)
      · refine lex_lt ?_ (free_le mem n now _)
        have burstEq : burst mem n next = burst mem n { s1 with rows := back (some { sock with tx, wait_v6 := .None }) } :=
          (burst_of_rows (by rw [← nextEq])).trans sameBurst
        have burst1 := sel.sameBurst
        have errNext : errs next = 0 := by
          unfold errs
          rw [show next.send_error = none from (by rw [← nextEq] : next.send_error = s1.send_error).trans (sel.sameErr.trans quiet)]
        have errS : errs s = 0 := by unfold errs; rw [quiet]
        omega

end

#print axioms udp_pull_work
#print axioms udp_pull_quiet_lowers_or_settles
#print axioms udp_check_sources_reads
#print axioms udp_prepare_work_le
#print axioms udp_deferred_work_lt
#print axioms udp_waiting_v6_deferred_work_lt
#print axioms udp_unsent_work_lt
#print axioms udp_emit_work_lt

end UdpLayerTop
