import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedFirst
import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop
import StackProofs.Top.Glue.PollEntryPrefixPullRuns

/-! # The native reports of one failed IPv6 lookup, row by row

`Udp.failed_v6` marks every row that waits for the lookup. The pulls after it
hand up the refusal that was owed already, then one `AddressUnreachable6` for
each marked row that holds a packet, from the first row to the last. Each of
those rows loses its first entry. This reads the native code only, so the first
entry of a row may stand for any kind of send. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The report that IP refused the first entry of row `i` for `why`. -/
abbrev udpRefusalReport (i : Usize) (why : fictionet_interface_datagrams.SendRefusal) : Ab :=
  .IpResult (some i) (.Refused why)

section UdpFailedRows

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem
private abbrev uRowsWn (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `found` lists, from the first to the last, the rows below `n` that hold an
entry and whose IPv6 wait satisfies `wait`. -/
structure UdpRowsWhere (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (n : Usize)
    (wait : WaitV6 → Prop) (found : List Usize) : Prop where
  ordered : found.Pairwise fun i j => i.val < j.val
  mem_iff : ∀ i, i ∈ found ↔ i.val < n.val ∧
    ∃ sock, (uRowsWn mem).row rows i = ok (some sock) ∧ sock.tx.len ≠ 0#usize ∧ wait sock.wait_v6

/-- The wait of a row whose first entry leaves when the lookup `token` fails. An
older failed lookup may still hold an entry while another report is owed. -/
abbrev udpLookupLost (token : U64) (wait : WaitV6) : Prop := wait = .Failed ∨ wait = .Resolving token

namespace UdpRowsWhere

variable {mem : memory.Memory UM U P Rows Addr} {rows rows' : Rows} {n : Usize} {wait wait' : WaitV6 → Prop}
  {found found' : List Usize}

theorem empty (none_ : ∀ i sock, i.val < n.val → (uRowsWn mem).row rows i = ok (some sock) →
    sock.tx.len ≠ 0#usize → ¬ wait sock.wait_v6) : UdpRowsWhere mem rows n wait [] :=
  ⟨.nil, fun i => ⟨fun h => (by cases h), fun ⟨inside, sock, read, nonempty, waits⟩ =>
    (none_ i sock inside read nonempty waits).elim⟩⟩

/-- The first such row, then the ones left once it waits for nothing. -/
theorem cons {i : Usize} {sock sock' : Socket U P} (tail : UdpRowsWhere mem rows' n wait found)
    (inside : i.val < n.val) (read : (uRowsWn mem).row rows i = ok (some sock))
    (nonempty : sock.tx.len ≠ 0#usize) (waits : wait sock.wait_v6)
    (first : ∀ j sk, j.val < i.val → (uRowsWn mem).row rows j = ok (some sk) →
      sk.tx.len ≠ 0#usize → ¬ wait sk.wait_v6)
    (at_ : (uRowsWn mem).row rows' i = ok (some sock')) (settled : ¬ wait sock'.wait_v6)
    (other : ∀ j, j ≠ i → (uRowsWn mem).row rows' j = (uRowsWn mem).row rows j) :
    UdpRowsWhere mem rows n wait (i :: found) := by
  have notHere : i ∉ found := fun h => by
    obtain ⟨_, sk, read', _, waits'⟩ := (tail.mem_iff i).mp h
    obtain rfl := Option.some.inj (Library.ok_inj (at_.symm.trans read'))
    exact settled waits'
  refine ⟨List.pairwise_cons.mpr ⟨fun j hj => ?_, tail.ordered⟩, fun j => ?_⟩
  · obtain ⟨_, sk, read', nonempty', waits'⟩ := (tail.mem_iff j).mp hj
    have ne : j ≠ i := fun h => notHere (h ▸ hj)
    rw [other j ne] at read'
    have : j.val ≠ i.val := fun h => ne (UScalar.eq_of_val_eq h)
    by_contra le
    exact first j sk (by omega) read' nonempty' waits'
  · rw [List.mem_cons]
    by_cases h : j = i
    · subst h; exact ⟨fun _ => ⟨inside, sock, read, nonempty, waits⟩, fun _ => .inl rfl⟩
    · rw [tail.mem_iff j, other j h]
      exact ⟨fun hj => hj.resolve_left h, .inr⟩

theorem unique (left : UdpRowsWhere mem rows n wait found) (right : UdpRowsWhere mem rows n wait found') :
    found = found' := by
  have nodup : ∀ {l : List Usize}, l.Pairwise (fun i j => i.val < j.val) → l.Nodup := fun h =>
    h.imp fun lt eq => by rw [eq] at lt; exact lt_irrefl _ lt
  have perm := (List.perm_ext_iff_of_nodup (nodup left.ordered) (nodup right.ordered)).mpr fun i =>
    (left.mem_iff i).trans (right.mem_iff i).symm
  exact perm.eq_of_pairwise (fun a b _ _ ab ba => by omega) left.ordered right.ordered

/-- Every table has such a list. -/
theorem exists_list (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (n : Usize) (wait : WaitV6 → Prop) :
    ∃ found, UdpRowsWhere mem rows n wait found := by
  classical
  suffices ∀ k, k ≤ n.val → ∃ found : List Usize, found.Pairwise (fun i j => i.val < j.val) ∧
      ∀ i, i ∈ found ↔ i.val < k ∧ ∃ sock, (uRowsWn mem).row rows i = ok (some sock) ∧
        sock.tx.len ≠ 0#usize ∧ wait sock.wait_v6 by
    obtain ⟨found, ordered, mem_iff⟩ := this n.val le_rfl
    exact ⟨found, ordered, mem_iff⟩
  intro k
  induction k with
  | zero => exact fun _ => ⟨[], .nil, fun i => by simp⟩
  | succ k ih =>
    intro inside
    obtain ⟨found, ordered, mem_iff⟩ := ih (by omega)
    let here : Usize := UScalar.ofNatCore k (by have := n.hBounds; omega)
    have value : here.val = k := UScalar.ofNatCore_val_eq _
    have atHere : ∀ i : Usize, i.val = k → i = here := fun i h => UScalar.eq_of_val_eq (h.trans value.symm)
    by_cases holds : ∃ sock, (uRowsWn mem).row rows here = ok (some sock) ∧ sock.tx.len ≠ 0#usize ∧ wait sock.wait_v6
    · refine ⟨found ++ [here], List.pairwise_append.mpr ⟨ordered, List.pairwise_singleton _ _, ?_⟩, fun i => ?_⟩
      · intro i hi j hj
        rw [List.mem_singleton.mp hj, value]; exact ((mem_iff i).mp hi).1
      · rw [List.mem_append, List.mem_singleton, mem_iff i]
        constructor
        · rintro (⟨below, sock⟩ | rfl)
          · exact ⟨by omega, sock⟩
          · exact ⟨by omega, holds⟩
        · rintro ⟨below, sock⟩
          by_cases last : i.val = k
          · exact .inr (atHere i last)
          · exact .inl ⟨by omega, sock⟩
    · refine ⟨found, ordered, fun i => (mem_iff i).trans ⟨fun h => ⟨by omega, h.2⟩, fun ⟨below, sock⟩ => ?_⟩⟩
      by_cases last : i.val = k
      · exact (holds (atHere i last ▸ sock)).elim
      · exact ⟨by omega, sock⟩

theorem nodup (list : UdpRowsWhere mem rows n wait found) : found.Nodup :=
  list.ordered.imp fun lt eq => by rw [eq] at lt; exact lt_irrefl _ lt

/-- The rows before the marks, from the rows after them. -/
theorem before_marks {token : U64} (marks : UdpEverySocket mem (markResolutionFailed token) rows rows')
    (after : UdpRowsWhere mem rows' n (· = .Failed) found) :
    UdpRowsWhere mem rows n (udpLookupLost token) found := by
  refine ⟨after.ordered, fun i => (after.mem_iff i).trans (and_congr_right fun _ => ⟨?_, ?_⟩)⟩
  · rintro ⟨sock, read, nonempty, waits⟩
    obtain ⟨old, here, rfl⟩ := marks.back read
    exact ⟨old, here, nonempty, markResolutionFailed_eq_failed.mp waits⟩
  · rintro ⟨sock, read, nonempty, waits⟩
    exact ⟨_, marks.fwd read, nonempty, markResolutionFailed_eq_failed.mpr waits⟩

end UdpRowsWhere

/-- `out` is `s` after the lookup `token` failed and every report was handed up:
each row of `failed` lost its first entry and waits for nothing. -/
structure UdpFailedHeadsGone (mem : memory.Memory UM U P Rows Addr) (token : U64) (s out : UdpState)
    (failed : List Usize) : Prop where
  fields : out = { s with rows := out.rows, send_error := none, send_error_at := out.send_error_at }
  count : (uRowsWn mem).count out.rows = (uRowsWn mem).count s.rows
  gone : ∀ i ∈ failed, ∃ sock tx', (uRowsWn mem).row s.rows i = ok (some sock) ∧
    (uRowsWn mem).row out.rows i = ok (some { sock with tx := tx', wait_v6 := .None }) ∧
    ∀ m es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx (m :: es) met pay →
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        tx' es met pay
  other : ∀ j, j ∉ failed → (uRowsWn mem).row out.rows j = do
    let place ← (uRowsWn mem).row s.rows j
    ok (place.map (markResolutionFailed token))

/-- The entry of row `i` left, read without saying what its queue holds. -/
private structure HeadLeft (mem : memory.Memory UM U P Rows Addr) (before after : Rows) (i : Usize)
    (sock : Socket U P) (tx' : Queue U P) : Prop where
  count : (uRowsWn mem).count after = (uRowsWn mem).count before
  at_ : (uRowsWn mem).row after i = ok (some { sock with tx := tx', wait_v6 := .None })
  other : ∀ j, j ≠ i → (uRowsWn mem).row after j = (uRowsWn mem).row before j
  view : ∀ m es met pay,
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: es) met pay →
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' es met pay

private theorem refuse_head_left {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsWn mem))
    {s s' : UdpState} {i : Usize} {sock : Socket U P}
    (read : (uRowsWn mem).row s.rows i = ok (some sock)) (run : Udp.refuse mem s i = ok s') :
    s' = { s with rows := s'.rows } ∧ ∃ tx', HeadLeft mem s.rows s'.rows i sock tx' := by
  unfold Udp.refuse at run
  obtain ⟨⟨o, back⟩, hMut, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, hRead, hMut'⟩ := rows.law.agree s.rows i
  cases (Library.ok_pair_inj (hMut'.symm.trans hMut)).1
  rw [read] at hRead; obtain rfl := (Library.ok_inj hRead).symm
  obtain ⟨tx', hPop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have written := rows.law.write s.rows i sock back hMut { sock with tx := tx', wait_v6 := .None }
  refine ⟨rfl, tx', written.count, by simpa using written.rows i, fun j hj => by simpa [hj] using written.rows j,
    fun m es met pay view => ?_⟩
  obtain ⟨popped, hPop', after⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  exact Library.ok_inj (hPop'.symm.trans hPop) ▸ after

/-- One scan with the report slot empty: no row has failed, or the first one that
has loses its first entry and its report is owed. -/
private theorem queue_failed_once {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsWn mem))
    {s next : UdpState} {n : Usize} (count : (uRowsWn mem).count s.rows = ok n) (free : s.send_error = none)
    (run : Udp.queue_failed_v6 mem s = ok next) :
    (next = s ∧ UdpRowsWhere mem s.rows n (· = .Failed) []) ∨
    ∃ i sock tx', i.val < n.val ∧ (uRowsWn mem).row s.rows i = ok (some sock) ∧
      next = { s with rows := next.rows, send_error := some .AddressUnreachable6, send_error_at := i } ∧
      HeadLeft mem s.rows next.rows i sock tx' ∧
      ∀ rest, UdpRowsWhere mem next.rows n (· = .Failed) rest →
        UdpRowsWhere mem s.rows n (· = .Failed) (i :: rest) := by
  have readback := queue_failed_resolution_readback mem s next n count run
  have first := queue_failed_first mem free run
  cases readback.1 with
  | unchanged => exact .inl ⟨rfl, .empty fun i sock inside read => readback.2 free i sock inside read⟩
  | @queued i sock popped inside read failed nonempty refuse =>
    obtain ⟨fields, tx', left⟩ := refuse_head_left rows read refuse
    refine .inr ⟨i, sock, tx', inside, read, ?_, left, fun rest tail => ?_⟩
    · conv_lhs => rw [fields]
    · exact tail.cons inside read nonempty failed (fun j sk below => first (by simp) j sk below) left.at_
        (by simp) left.other

/-- `out` is `u` after its owed report and those of `failed` were handed up. -/
private structure HeadsLeft (mem : memory.Memory UM U P Rows Addr) (u out : UdpState)
    (failed : List Usize) : Prop where
  fields : out = { u with rows := out.rows, send_error := none, send_error_at := out.send_error_at }
  count : (uRowsWn mem).count out.rows = (uRowsWn mem).count u.rows
  gone : ∀ i ∈ failed, ∃ sock tx', (uRowsWn mem).row u.rows i = ok (some sock) ∧
    (uRowsWn mem).row out.rows i = ok (some { sock with tx := tx', wait_v6 := .None }) ∧
    ∀ m es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx (m :: es) met pay →
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        tx' es met pay
  other : ∀ j, j ∉ failed → (uRowsWn mem).row out.rows j = (uRowsWn mem).row u.rows j

private theorem HeadsLeft.cons {mem : memory.Memory UM U P Rows Addr} {u mid out : UdpState} {i : Usize}
    {sock : Socket U P} {tx' : Queue U P} {rest : List Usize} (tail : HeadsLeft mem mid out rest)
    (fields : mid = { u with
      rows := mid.rows, send_error := mid.send_error, send_error_at := mid.send_error_at })
    (read : (uRowsWn mem).row u.rows i = ok (some sock)) (left : HeadLeft mem u.rows mid.rows i sock tx')
    (notLater : i ∉ rest) : HeadsLeft mem u out (i :: rest) := by
  refine ⟨?_, tail.count.trans left.count, fun j hj => ?_, fun j hj => ?_⟩
  · have := tail.fields
    rw [fields] at this
    exact this
  · rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨sock, tx', read, (tail.other j notLater).trans left.at_, left.view⟩
    · have ne : j ≠ i := fun h => notLater (h ▸ hj)
      rw [← left.other j ne]; exact tail.gone j hj
  · rw [List.mem_cons, not_or] at hj
    exact (tail.other j hj.2).trans (left.other j hj.1)

/-- The pulls from a state that owes a report for a row. -/
private theorem drain_reports {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsWn mem))
    {u out : UdpState} {n : Usize} {now : U64} (drain : UdpSendErrorDrain mem now u out) :
    ∀ {why}, (uRowsWn mem).count u.rows = ok n → u.send_error = some why → u.send_error_at ≠ UNFIT →
    ∃ failed, UdpRowsWhere mem u.rows n (· = .Failed) failed ∧
      UdpSendErrorDrainReports mem now u out
        (udpRefusalReport u.send_error_at why :: failed.map fun i => udpRefusalReport i .AddressUnreachable6) ∧
      HeadsLeft mem u out failed := by
  induction drain with
  | done free => intro why _ owed; rw [free] at owed; cases owed
  | @step u mid out _ _ _ once rest ih =>
    intro why count owed atRow
    obtain ⟨_, pull⟩ : ∃ p, (udpLayerTakes mem).pull _ _ = ok (p, _) := ⟨_, once⟩
    have ran := pull
    rw [pull_ip_refusal_effect mem u now owed atRow] at ran
    obtain ⟨_, scan, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    rcases queue_failed_once rows (s := { u with send_error := none }) count rfl scan with
      ⟨rfl, none_⟩ | ⟨i, sock, tx', inside, read, fields, left, list⟩
    · cases rest with
      | step owed' => cases owed'
      | done free =>
        exact ⟨[], none_, .ipRefusal owed atRow pull (.done free), rfl, rfl,
          fun _ h => (by cases h), fun _ _ => rfl⟩
    · have owed' : _ = some fictionet_interface_datagrams.SendRefusal.AddressUnreachable6 :=
        congrArg (·.send_error) fields
      have slot : _ = i := congrArg (·.send_error_at) fields
      obtain ⟨failed, tail, reports, heads⟩ := ih (left.count.trans count) owed' (by
        rw [slot]; exact ne_unfit inside)
      rw [slot] at reports
      have notLater : i ∉ failed := fun h => by
        obtain ⟨_, sk, read', _, waits⟩ := (tail.mem_iff i).mp h
        obtain rfl := Option.some.inj (Library.ok_inj (left.at_.symm.trans read'))
        cases waits
      refine ⟨i :: failed, list _ tail, .ipRefusal owed atRow pull reports,
        heads.cons ?_ read left notLater⟩
      rw [fields]

theorem udp_failed_v6_reports_of_run {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsWn mem))
    {s marked out : UdpState} {n : Usize} {now token : U64}
    (count : (uRowsWn mem).count s.rows = ok n)
    (atRow : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (run : (UdpLayer mem).failed_v6 s now token = ok marked)
    (drain : UdpSendErrorDrain mem now marked out) :
    ∃ failed, UdpRowsWhere mem s.rows n (udpLookupLost token) failed ∧
      UdpSendErrorDrainReports mem now marked out
        (s.send_error.toList.map (udpRefusalReport s.send_error_at) ++
          failed.map fun i => udpRefusalReport i .AddressUnreachable6) ∧
      UdpFailedHeadsGone mem token s out failed := by
  obtain ⟨after, marks, scan⟩ := udp_failed_v6_marks rows count run
  have counted : (uRowsWn mem).count after = ok n := marks.count.trans count
  -- The rows lose their first entries after the marks.
  have gone : ∀ {failed}, HeadsLeft mem { s with rows := after } out failed →
      UdpFailedHeadsGone mem token s out failed := fun heads =>
    { fields := heads.fields, count := heads.count.trans marks.count
      gone := fun i hi => by
        obtain ⟨_, tx', read, at_, view⟩ := heads.gone i hi
        obtain ⟨old, here, rfl⟩ := marks.back read
        exact ⟨old, tx', here, at_, view⟩
      other := fun j hj => (heads.other j hj).trans (marks.row j) }
  cases owed : s.send_error with
  | some why =>
    have stays : Udp.queue_failed_v6 mem { s with rows := after } = ok { s with rows := after } := by
      simp [Udp.queue_failed_v6, owed, core.option.Option.is_some]
    obtain rfl := Library.ok_inj (stays.symm.trans scan)
    obtain ⟨failed, list, reports, heads⟩ := drain_reports rows drain counted owed
      (atRow.resolve_left (by rw [owed]; simp))
    exact ⟨failed, list.before_marks marks, reports, gone heads⟩
  | none =>
    rcases queue_failed_once rows (s := { s with rows := after }) counted owed scan with
      ⟨rfl, none_⟩ | ⟨i, sock, tx', inside, read, fields, left, list⟩
    · cases drain with
      | step owed' => rw [show _ = none from owed] at owed'; cases owed'
      | done free =>
        refine ⟨[], none_.before_marks marks, .done free, gone ⟨?_, rfl, fun _ h => (by cases h), fun _ _ => rfl⟩⟩
        rw [← owed]
    · have owed' : _ = some fictionet_interface_datagrams.SendRefusal.AddressUnreachable6 :=
        congrArg (·.send_error) fields
      have slot : _ = i := congrArg (·.send_error_at) fields
      obtain ⟨failed, tail, reports, heads⟩ := drain_reports rows drain (left.count.trans counted) owed' (by
        rw [slot]; exact ne_unfit inside)
      rw [slot] at reports
      have notLater : i ∉ failed := fun h => by
        obtain ⟨_, sk, read', _, waits⟩ := (tail.mem_iff i).mp h
        obtain rfl := Option.some.inj (Library.ok_inj (left.at_.symm.trans read'))
        cases waits
      refine ⟨i :: failed, (list _ tail).before_marks marks, reports, gone (heads.cons ?_ read left notLater)⟩
      rw [fields]

end UdpFailedRows

#print axioms udp_failed_v6_reports_of_run

end StackGlue.Poll
