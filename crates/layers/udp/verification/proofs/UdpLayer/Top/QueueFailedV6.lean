import UdpLayer.Lemmas.QueueFailed
import UdpLayer.Lemmas.Sim.Bind

/-! # `Udp::queue_failed_v6`

With the report slot free, it takes one datagram whose IPv6 neighbour lookup
failed out of its send queue and writes the report (`FailedReport`). It reads
and writes the rows and the slot alone (`queue_failed_v6_writes`,
`queue_failed_v6_sources`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `queue_failed_v6` leaves of `s`, whose first `n` rows hold the
sockets. -/
inductive FailedReport (s : Udp X M P R AD) (n : Usize) : Udp X M P R AD → Prop
  /-- A report waits in the slot. -/
  | full (owed : s.send_error ≠ none) : FailedReport s n s
  /-- No datagram's lookup failed. -/
  | none (clean : ∀ (i : Usize) sock es met pay, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay →
      ∀ m ∈ es, m.wait_v6 ≠ .Failed) : FailedReport s n s
  /-- The datagram of socket `at_` with `before` older ones is dropped and reported. -/
  | dropped {at_ before waiting : Usize} {sock : Socket M P} {back : Option (Socket M P) → R}
      {es es' : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8} {tx : Queue M P}
      (free : s.send_error = Option.none) (within : at_.val < n.val)
      (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock))
      (write : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (some sock, back))
      (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
      (failed : es[before.val]?.map Meta.wait_v6 = some .Failed)
      (out : RemoveOut mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx es met pay before tx es' met' pay')
      (fewer : waiting.val = sock.waiting.val - (if before < sock.waiting then 1 else 0)) :
      FailedReport s n { s with rows := back (some { sock with tx, waiting }),
                                send_error := some .AddressUnreachable6, send_error_at := at_ }

private theorem loop_spec (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD} {n : Usize} (free : s.send_error = none)
    (views : ∀ (i : Usize) sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay) :
    ∀ (left : Nat) (at_ : Usize), n.val - at_.val = left →
      (∀ (i : Usize) sock es met pay, i.val < at_.val → i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay →
        ∀ m ∈ es, m.wait_v6 ≠ .Failed) →
      ∃ rows' error error_at, Udp.queue_failed_v6_loop mem s.rows none s.send_error_at n at_ = ok (rows', error, error_at) ∧
        FailedReport mem s n { s with rows := rows', send_error := error, send_error_at := error_at } := by
  intro left
  induction left with
  | zero =>
    intro at_ done before
    have outside : ¬ at_ < n := by scalar_tac
    rw [Udp.queue_failed_v6_loop, ite_eq_right outside]
    refine ⟨_, _, _, rfl, ?_⟩
    rw [← free]
    exact .none fun i sock es met pay inside => before i sock es met pay (by omega) inside
  | succ left ih =>
    intro at_ more before
    have inside : at_ < n := by scalar_tac
    obtain ⟨next, advance, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at value
    obtain ⟨row, back, access⟩ := rows.law.agree s.rows at_
    have onward (here : ∀ sock es met pay, row = some sock →
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay →
        ∀ m ∈ es, m.wait_v6 ≠ .Failed) := ih next (by omega) fun i sock es met pay lower inside' read view => by
      by_cases last : i = at_
      · subst i
        exact here sock es met pay (Library.ok_inj (access.row.symm.trans read)) view
      · have : i.val ≠ at_.val := fun e => last (UScalar.eq_of_val_eq e)
        exact before i sock es met pay (by omega) inside' read view
    rw [Udp.queue_failed_v6_loop, ite_eq_left inside, access.row, Std.bind_ok]
    cases row with
    | none => simpa only [advance, Std.bind_ok] using onward (by simp)
    | some sock =>
      obtain ⟨es, met, pay, view⟩ := views at_ sock inside access.row
      obtain ⟨found, scan, answer⟩ := failed_v6_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
      simp only [scan, Std.bind_ok]
      cases found with
      | none =>
        simp only [advance, Std.bind_ok]
        refine onward fun sock' es' met' pay' e view' => ?_
        obtain rfl := Option.some.inj e
        obtain ⟨rfl, _, _⟩ := view_det view view'
        exact answer
      | some place =>
        have here : place.val < es.length := by
          by_contra past
          simp [List.getElem?_eq_none (Nat.le_of_not_lt past)] at answer
        obtain ⟨tx, es', met', pay', waiting, out, fewer, drop⟩ := drop_send_view
          mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM hP view here
        simp only [access.row_mut, Std.bind_ok, Std.uncurry_apply_pair, drop]
        exact ⟨_, _, _, rfl, .dropped free inside access.row access.row_mut view answer out fewer⟩

/-- `queue_failed_v6` answers, and leaves a `FailedReport`. -/
theorem queue_failed_v6_spec (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD} {n : Usize} (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (views : ∀ (i : Usize) sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay) :
    ∃ s', Udp.queue_failed_v6 mem s = ok s' ∧ FailedReport mem s n s' := by
  cases slot : s.send_error with
  | some reason =>
    exact ⟨s, by simp [Udp.queue_failed_v6, slot, core.option.Option.is_some], .full (by simp [slot])⟩
  | none =>
    obtain ⟨rows', error, error_at, run, out⟩ := loop_spec mem hM hP rows slot views n.val 0#usize (by simp) (by simp)
    exact ⟨_, by simp [Udp.queue_failed_v6, slot, core.option.Option.is_some, count, run], out⟩

private theorem loop_run (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {table : R} {error_at n : Usize} :
    ∀ (left : Nat) (at_ : Usize) {table' error error_at'}, n.val - at_.val = left →
      Udp.queue_failed_v6_loop mem table none error_at n at_ = ok (table', error, error_at') →
      (table' = table ∧ error = none ∧ error_at' = error_at) ∨ ∃ before sock back tx waiting,
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut table error_at' = ok (some sock, back) ∧ sock.tx.len ≠ 0#usize ∧
        Queue.remove mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx before = ok tx ∧
        waiting.val = sock.waiting.val - (if before < sock.waiting then 1 else 0) ∧
        table' = back (some { sock with tx, waiting }) ∧ error = some .AddressUnreachable6 := by
  intro left
  induction left with
  | zero =>
    intro at_ _ _ _ done run
    rw [Udp.queue_failed_v6_loop, ite_eq_right (show ¬ at_ < n by scalar_tac)] at run
    cases Library.ok_inj run
    exact .inl ⟨rfl, rfl, rfl⟩
  | succ left ih =>
    intro at_ _ _ _ more run
    obtain ⟨next, advance, value⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    obtain ⟨row, back, access⟩ := rows.law.agree table at_
    rw [Udp.queue_failed_v6_loop, ite_eq_left (show at_ < n by scalar_tac), access.row, Std.bind_ok] at run
    cases row with
    | none =>
      simp only [advance, Std.bind_ok] at run
      exact ih next (by scalar_tac) run
    | some sock =>
      obtain ⟨found, scan, run⟩ := Library.bind_ok_inv run
      cases found with
      | none =>
        simp only [advance, Std.bind_ok] at run
        exact ih next (by scalar_tac) run
      | some before =>
        simp only [access.row_mut, Std.bind_ok, Std.uncurry_apply_pair] at run
        obtain ⟨_, drop, run⟩ := Library.bind_ok_inv run
        obtain ⟨tx, waiting, removed, fewer, rfl⟩ := drop_send_run _ _ _ _ drop
        cases Library.ok_inj run
        exact .inr ⟨before, sock, back, tx, waiting, access.row_mut, failed_v6_some _ _ _ _ scan, removed, fewer, rfl, rfl⟩

/-- Every run of `queue_failed_v6` changes nothing, or takes one datagram out of a socket's send queue and reports it. -/
theorem queue_failed_v6_run (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : Udp X M P R AD} (run : Udp.queue_failed_v6 mem s = ok s') :
    s' = s ∨ ∃ at_ before sock back tx waiting,
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (some sock, back) ∧ sock.tx.len ≠ 0#usize ∧
      Queue.remove mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx before = ok tx ∧
      waiting.val = sock.waiting.val - (if before < sock.waiting then 1 else 0) ∧
      s' = { s with rows := back (some { sock with tx, waiting }), send_error := some .AddressUnreachable6,
                    send_error_at := at_ } := by
  cases slot : s.send_error with
  | some => exact .inl (Library.ok_inj (run.symm.trans (by simp [Udp.queue_failed_v6, slot, core.option.Option.is_some])))
  | none =>
    simp only [Udp.queue_failed_v6, slot, core.option.Option.is_some] at run
    obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _, _⟩, scan, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    rcases loop_run mem rows _ _ rfl scan with ⟨rfl, rfl, rfl⟩ | ⟨before, sock, back, tx, waiting, row, queued, removed, fewer, rfl, rfl⟩
    · exact .inl (by rw [← slot])
    · exact .inr ⟨_, before, sock, back, tx, waiting, row, queued, removed, fewer, rfl⟩

/-- `queue_failed_v6` writes the rows and the report slot alone. -/
theorem queue_failed_v6_writes {s s' : Udp X M P R AD} (run : Udp.queue_failed_v6 mem s = ok s') :
    ∃ rows send_error send_error_at, s' = { s with rows, send_error, send_error_at } := by
  unfold Udp.queue_failed_v6 at run
  dsimp only at run
  split at run
  · exact ⟨_, _, _, (Library.ok_inj run).symm⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact ⟨_, _, _, (Library.ok_inj run).symm⟩

end UdpLayerSim
