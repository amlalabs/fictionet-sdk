import StackProofs.Top.Glue.PollReturnsUdpDrain
import StackProofs.Top.Glue.PollRankUdpCore

/-! # What UDP has left to do at one clock, over any table that reads back

`udpEgressWork` counts the datagrams queued, a refusal owed, and the sockets still in this clock's
round. The choice of a socket does not raise it. Once a socket is chosen, its datagram goes or is
taken back, or the socket leaves the round, and each of these lowers it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
local notation "UdpState" => Udp UM U P Rows Addr

private abbrev rowsPl (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

open Classical in
private theorem rowTxLen_of_row {n : Usize} {u : UdpState} {j : Nat} (inside : j < n.val) {o : Option (Socket U P)}
    (read : (rowsPl mem).row u.rows (idx n j inside) = ok o) :
    rowTxLen mem n u j = (o.map fun sock => sock.tx.len.val).getD 0 := by
  unfold rowTxLen
  rw [dite_eq_left inside]
  cases o with
  | none =>
    rw [dite_eq_right (by
      rintro ⟨_, some_⟩
      have here : (rowsPl mem).row u.rows (idx n j inside) = ok (some _) := some_
      cases Library.ok_inj (read.symm.trans here))]
    rfl
  | some sock =>
    have some_ : ∃ sock, (rowsPl mem).row u.rows (idx n j inside) = ok (some sock) := ⟨sock, read⟩
    rw [dite_eq_left some_]
    exact congrArg (fun s : Socket U P => s.tx.len.val)
      (Option.some.inj (Library.ok_inj ((Classical.choose_spec some_).symm.trans read)))

/-- Rows whose send queues hold as many datagrams as before. -/
def UdpSameLengths (mem : memory.Memory UM U P Rows Addr) (n : Usize) (u v : UdpState) : Prop :=
  ∀ i : Usize, i.val < n.val →
    ((rowsPl mem).row u.rows i = ok none → (rowsPl mem).row v.rows i = ok none) ∧
    ∀ sock, (rowsPl mem).row u.rows i = ok (some sock) →
      ∃ sock', (rowsPl mem).row v.rows i = ok (some sock') ∧ sock'.tx.len = sock.tx.len

theorem UdpSameLengths.burst (laws : RowsOk (rowsPl mem)) {n : Usize} {u v : UdpState}
    (equal : UdpSameLengths mem n u v) : burst mem n v = burst mem n u := by
  unfold UdpLayerNoHangs.burst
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

theorem udp_kept_lengths {n : Usize} {u v : UdpState}
    (kept : ∀ i : Usize, i.val < n.val → UdpRowKept mem u.rows v.rows i) : UdpSameLengths mem n u v :=
  fun i inside => ⟨(kept i inside).1, fun sock read => by
    obtain ⟨d, there⟩ := (kept i inside).2 sock read
    exact ⟨_, there, rfl⟩⟩

theorem udp_kept_reads (laws : RowsOk (rowsPl mem)) {n : Usize} {u v : UdpState} (table : UdpTableReads mem n u)
    (count : (rowsPl mem).count v.rows = ok n) (frame : UdpPullFrame u v)
    (kept : ∀ i : Usize, i.val < n.val → UdpRowKept mem u.rows v.rows i) : UdpTableReads mem n v := by
  unfold UdpPullFrame at frame
  refine ⟨count, fun i sock inside read => ?_, by rw [frame]; exact table.addresses,
    by rw [frame]; exact table.bootstrap⟩
  obtain ⟨o, _, acc⟩ := laws.law.agree u.rows i
  cases o with
  | none => cases Library.ok_inj (((kept i inside).1 acc.row).symm.trans read)
  | some old =>
    obtain ⟨d, here⟩ := (kept i inside).2 old acc.row
    obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans read))
    exact table.views i old inside acc.row

/-- The selection keeps the turn. At the clock of the deferrals it keeps the whole state, and
chooses a socket that is not deferred. -/
theorem udp_select_keeps (laws : RowsOk (rowsPl mem)) {n : Usize} {u s1 : UdpState} {now : U64} {r : Option Usize}
    (count : (rowsPl mem).count u.rows = ok n) (select : UdpSelectRun mem n u now s1 r) :
    s1.turn = u.turn ∧ (u.deferred_at = now → s1 = u ∧ (now ≠ core.num.U64.MAX → ∀ i, r = some i →
      ∃ sock, (rowsPl mem).row u.rows i = ok (some sock) ∧ sock.deferred = false)) := by
  have run := select.run
  by_cases idle : u.deferred_at = core.num.U64.MAX
  · rw [ite_eq_left idle] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
    exact ⟨rfl, fun at_ => ⟨rfl, fun other => absurd (at_.symm.trans idle) other⟩⟩
  · rw [ite_eq_right idle] at run
    obtain ⟨⟨_, _⟩, next, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    unfold Udp.next_sender_maybe_deferred at next
    by_cases current : now = u.deferred_at
    · rw [ite_eq_right (by simp [current])] at next
      obtain ⟨found, scan, next⟩ := Library.bind_ok_inv next
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj next
      refine ⟨rfl, fun _ => ⟨rfl, ?_⟩⟩
      rintro _ i rfl
      unfold Udp.next_sender_deferred at scan
      rw [show mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n from count, Std.bind_ok] at scan
      obtain ⟨first, start, scan⟩ := Library.bind_ok_inv scan
      obtain ⟨_, again, chosen⟩ := next_sender_deferred_loop_spec mem u.rows n first.val (fun i =>
        let ⟨o, _, acc⟩ := laws.law.agree u.rows i; ⟨o, acc.row⟩) n.val first 0#usize (by simp) (by simp) (by
          intro some_
          have below : first.val < n.val := by
            split at start
            · rename_i less; obtain rfl := Library.ok_inj start; exact less
            · obtain rfl := Library.ok_inj start; exact some_
          simp [Nat.mod_eq_of_lt below])
      obtain rfl := Library.ok_inj (again.symm.trans scan)
      obtain ⟨_, sock, read, _, free_⟩ := chosen
      exact ⟨sock, read, free_⟩
    · rw [ite_eq_left (by simpa using current)] at next
      obtain ⟨cleared, clears, next⟩ := Library.bind_ok_inv next
      obtain ⟨_, _, next⟩ := Library.bind_ok_inv next
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj next
      unfold Udp.clear_deferred at clears
      obtain ⟨_, _, clears⟩ := Library.bind_ok_inv clears
      obtain ⟨_, _, clears⟩ := Library.bind_ok_inv clears
      obtain rfl := Library.ok_inj clears
      exact ⟨rfl, fun at_ => absurd at_.symm current⟩

/-- A socket still in the round after a step was in it before. -/
theorem udp_free_le {n : Usize} {now : U64} {u v : UdpState}
    (was : ∀ (j : Usize) sk, j.val < n.val → (rowsPl mem).row v.rows j = ok (some sk) → sk.tx.len ≠ 0#usize →
      ¬ (sk.deferred = true ∧ v.deferred_at = now) → ∃ old, (rowsPl mem).row u.rows j = ok (some old) ∧
        old.tx.len ≠ 0#usize ∧ ¬ (old.deferred = true ∧ u.deferred_at = now)) :
    free mem n now v ≤ free mem n now u := by
  refine free_le_of_imp mem fun j => ?_
  rintro ⟨inside, sk, row, some_, round⟩
  obtain ⟨old, row', some', round'⟩ := was _ sk (by rw [idx_val]; exact inside) row some_ round
  exact ⟨inside, old, row', some', round'⟩

theorem udp_select_free_le (laws : RowsOk (rowsPl mem)) {n : Usize} {u s1 : UdpState} {now : U64} {r : Option Usize}
    (count : (rowsPl mem).count u.rows = ok n) (select : UdpSelectRun mem n u now s1 r) :
    free mem n now s1 ≤ free mem n now u := by
  obtain ⟨_, current⟩ := udp_select_keeps laws count select
  refine udp_free_le fun j sk inside row some_ round => ?_
  obtain ⟨o, _, acc⟩ := laws.law.agree u.rows j
  cases o with
  | none => cases Library.ok_inj (((select.rows j inside).1 acc.row).symm.trans row)
  | some old =>
    obtain ⟨d, there⟩ := (select.rows j inside).2 old acc.row
    obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans row))
    refine ⟨old, acc.row, some_, fun ⟨yes, at_⟩ => ?_⟩
    obtain ⟨equal, _⟩ := current at_
    subst equal
    have alike := Option.some.inj (Library.ok_inj (there.symm.trans acc.row))
    exact round ⟨by rw [alike]; exact yes, at_⟩

theorem udp_select_work_le (laws : RowsOk (rowsPl mem)) {n : Usize} {u s1 : UdpState} {now : U64} {r : Option Usize}
    (table : UdpTableReads mem n u) (quiet : u.send_error = none) (select : UdpSelectRun mem n u now s1 r) :
    udpEgressWork mem n now s1 ≤ udpEgressWork mem n now u := by
  have frame := select.frame
  unfold UdpPullFrame at frame
  have quiet1 : s1.send_error = none := by rw [frame]; exact quiet
  unfold udpEgressWork
  rw [UdpSameLengths.burst laws (udp_kept_lengths select.rows),
    show errs s1 = errs u by unfold errs; rw [quiet1, quiet]]
  exact Nat.add_le_add_left (udp_select_free_le laws table.count select) _

/-- `v` is `u` with the socket `i` chosen: it has a datagram, and it is in this clock's round. -/
structure UdpChosen (mem : memory.Memory UM U P Rows Addr) (n : Usize) (now : U64) (u v : UdpState) (i : Usize) : Prop where
  table : UdpTableReads mem n v
  chosen : v.chosen = i
  quiet : v.send_error = none
  before : u.send_error = none
  datagrams : burst mem n v = burst mem n u
  round : free mem n now v ≤ free mem n now u
  inside : i.val < n.val
  queued : ∃ sock, (rowsPl mem).row v.rows i = ok (some sock) ∧ sock.tx.len ≠ 0#usize ∧
    ¬ (sock.deferred = true ∧ v.deferred_at = now)

theorem udp_select_chosen (laws : RowsOk (rowsPl mem)) {n i : Usize} {u s1 : UdpState} {now : U64}
    (early : now < core.num.U64.MAX) (table : UdpTableReads mem n u) (quiet : u.send_error = none)
    (select : UdpSelectRun mem n u now s1 (some i)) : UdpChosen mem n now u { s1 with chosen := i } i := by
  have notMax : now ≠ core.num.U64.MAX := fun eq => by rw [eq] at early; exact absurd early (lt_irrefl _)
  obtain ⟨inside, sock, read, queued⟩ := select.chosen i rfl
  obtain ⟨_, current⟩ := udp_select_keeps laws table.count select
  have reads := udp_kept_reads laws table select.count select.frame select.rows
  have rounds : free mem n now { s1 with chosen := i } ≤ free mem n now u :=
    show free mem n now s1 ≤ _ from udp_select_free_le laws table.count select
  have frame := select.frame
  unfold UdpPullFrame at frame
  refine ⟨⟨reads.count, reads.views, reads.addresses, reads.bootstrap⟩, rfl, by rw [frame]; exact quiet, quiet,
    UdpSameLengths.burst laws (udp_kept_lengths select.rows), rounds, inside,
    sock, read, queued, ?_⟩
  rintro ⟨yes, at_⟩
  by_cases same_ : u.deferred_at = now
  · obtain ⟨equal, waits⟩ := current same_
    subst equal
    obtain ⟨other, row, no⟩ := waits notMax i rfl
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans row))
    rw [no] at yes; cases yes
  · -- the clock moved, so the deferrals were cleared
    have at_ : s1.deferred_at = now := at_
    have run := select.run
    by_cases idle : u.deferred_at = core.num.U64.MAX
    · rw [ite_eq_left idle] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
      exact same_ at_
    · rw [ite_eq_right idle] at run
      obtain ⟨⟨_, _⟩, next, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      unfold Udp.next_sender_maybe_deferred at next
      rw [ite_eq_left (by simpa using fun eq : now = u.deferred_at => same_ eq.symm)] at next
      obtain ⟨_, clears, next⟩ := Library.bind_ok_inv next
      obtain ⟨_, _, next⟩ := Library.bind_ok_inv next
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj next
      unfold Udp.clear_deferred at clears
      obtain ⟨_, _, clears⟩ := Library.bind_ok_inv clears
      obtain ⟨_, _, clears⟩ := Library.bind_ok_inv clears
      obtain rfl := Library.ok_inj clears
      exact notMax at_.symm

/-- The chosen socket leaves this clock's round. -/
theorem UdpChosen.deferred_lowers (laws : RowsOk (rowsPl mem)) {n i : Usize} {u v next : UdpState} {now : U64}
    (chosen : UdpChosen mem n now u v i) (early : now < core.num.U64.MAX)
    (defer : Udp.deferred_chosen mem v now = ok next) :
    UdpTableReads mem n next ∧ udpEgressWork mem n now next < udpEgressWork mem n now u := by
  obtain ⟨table, at_, quiet, before, burst_, free_, inside, sock, read, queued, round⟩ := chosen
  obtain ⟨o, back, acc⟩ := laws.law.agree v.rows i
  obtain rfl := Library.ok_inj (acc.row.symm.trans read)
  have wrote := laws.law.write v.rows i sock back acc.row_mut { sock with deferred := true }
  obtain ⟨i1, adds, _⟩ := usize_succ i n inside
  have lt : i < n := inside
  let last : UdpState := { v with
    rows := back (some { sock with deferred := true })
    turn := if i1 < n then i1 else 0#usize, chosen := core.num.Usize.MAX, deferred_at := now }
  have run : Udp.deferred_chosen mem v now = ok last := by
    unfold Udp.deferred_chosen
    simp only [show mem.fictionet_corelayerRowsSelf_RowsSocketInst.count v.rows = ok n from table.count, Std.bind_ok,
      at_, lt, early, decide_true, Bool.and_self, ↓reduceIte, acc.row_mut, uncurry_apply_pair, adds]
    by_cases hn : i1 < n <;> simp [hn, last]
  obtain rfl := Library.ok_inj (run.symm.trans defer)
  have here : (rowsPl mem).row last.rows i = ok (some { sock with deferred := true }) :=
    (wrote.rows i).trans (ite_eq_left rfl)
  have others : ∀ j, j ≠ i → (rowsPl mem).row last.rows j = (rowsPl mem).row v.rows j := fun j other =>
    (wrote.rows j).trans (ite_eq_right other)
  have kept : ∀ j : Usize, j.val < n.val → UdpRowKept mem v.rows last.rows j := fun j _ => by
    by_cases alike : j = i
    · subst alike
      refine ⟨fun none_ => (by cases Library.ok_inj (read.symm.trans none_)), fun sk row => ⟨true, ?_⟩⟩
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans row))
      exact here
    · exact ⟨fun none_ => (others j alike).trans none_, fun sk row => ⟨sk.deferred, (others j alike).trans row⟩⟩
  have fewer : free mem n now last < free mem n now v := by
    refine free_lt mem (j := i.val) (fun j => ?_) ⟨inside, sock, by rw [idx_of_val]; exact read, queued, round⟩ ?_
    · rintro ⟨inside, sk, row, some_, out⟩
      have marked : sk.deferred ≠ true := fun yes => out ⟨yes, rfl⟩
      by_cases alike : idx n j inside = i
      · rw [alike] at row
        obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
        exact absurd rfl marked
      · exact ⟨inside, sk, (others _ alike).symm.trans row, some_, fun ⟨yes, _⟩ => marked yes⟩
    · rintro ⟨_, sk, row, _, out⟩
      rw [idx_of_val] at row
      obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
      exact out ⟨rfl, rfl⟩
  refine ⟨udp_kept_reads laws table (wrote.count.trans table.count) rfl kept, ?_⟩
  have equal : burst mem n last = burst mem n u := (UdpSameLengths.burst laws (udp_kept_lengths kept)).trans burst_
  unfold udpEgressWork
  rw [equal, show errs last = errs u by unfold errs; rw [show last.send_error = none from quiet, before]]
  omega

/-- The chosen socket waits for an IPv6 lookup, and is still chosen. -/
theorem UdpChosen.waits (laws : RowsOk (rowsPl mem)) {n i : Usize} {u v next : UdpState} {now hop : U64}
    (chosen : UdpChosen mem n now u v i)
    (waits : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem v hop = ok next) :
    UdpChosen mem n now u next i := by
  obtain ⟨table, at_, quiet, before, burst_, free_, inside, sock, read, queued, round⟩ := chosen
  obtain ⟨_, run, effect⟩ := waiting_for_v6_effect mem laws v hop
  obtain rfl := Library.ok_inj (waits.symm.trans run)
  rcases effect with ⟨rfl, _⟩ | ⟨sock', selected, fields, count, rows⟩
  · exact ⟨table, at_, quiet, before, burst_, free_, inside, sock, read, queued, round⟩
  rw [at_] at selected rows
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans selected))
  rw [ite_eq_right queued] at rows
  have deferredAt : next.deferred_at = v.deferred_at := by rw [fields]
  have here : (rowsPl mem).row next.rows i = ok (some { sock with wait_v6 := .Resolving hop }) :=
    (rows i).trans (ite_eq_left rfl)
  have others : ∀ j, j ≠ i → (rowsPl mem).row next.rows j = (rowsPl mem).row v.rows j := fun j other =>
    (rows j).trans (ite_eq_right other)
  refine ⟨⟨count.trans table.count, fun j sk lt row => ?_, by rw [fields]; exact table.addresses,
    by rw [fields]; exact table.bootstrap⟩, by rw [fields]; exact at_, by rw [fields]; exact quiet, before,
    (UdpSameLengths.burst laws fun j _ => ?_).trans burst_, (udp_free_le fun j sk lt row some_ out => ?_).trans free_,
    inside, _, here, queued, by rw [deferredAt]; exact round⟩
  · by_cases alike : j = i
    · subst alike
      obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row))
      exact table.views j sock lt read
    · exact table.views j sk lt ((others j alike).symm.trans row)
  · by_cases alike : j = i
    · subst alike
      refine ⟨fun none_ => (by cases Library.ok_inj (read.symm.trans none_)), fun sk row => ?_⟩
      obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans row))
      exact ⟨_, here, rfl⟩
    · exact ⟨fun none_ => (others j alike).trans none_, fun sk row => ⟨sk, (others j alike).trans row, rfl⟩⟩
  · by_cases alike : j = i
    · subst alike
      exact ⟨sock, read, queued, round⟩
    · exact ⟨sk, (others j alike).symm.trans row, some_, by rw [← deferredAt]; exact out⟩

/-- One datagram fewer, whatever else the round is, and a refusal owed or not. -/
theorem UdpChosen.lowers {n i : Usize} {u v next : UdpState} {now : U64} (chosen : UdpChosen mem n now u v i)
    (fewer : burst mem n next < burst mem n v) : udpEgressWork mem n now next < udpEgressWork mem n now u := by
  refine lex_lt ?_ (free_le mem n now next)
  have := chosen.datagrams
  have := errs_le next
  omega

#print axioms udp_select_chosen
#print axioms UdpChosen.deferred_lowers
#print axioms UdpChosen.waits

end StackGlue.Poll
