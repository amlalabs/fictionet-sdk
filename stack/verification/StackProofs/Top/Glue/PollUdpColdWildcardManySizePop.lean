import StackProofs.Top.Glue.PollUdpColdWildcardManySizeFrame
import StackProofs.Top.Glue.PollUdpRetainedBundleDrain

/-! # Native `Udp.refuse` on a row with queued cold UDP wildcards

`refuse_takes_head` reads the native call. `ColdWildcardManyBody.pop_wildcard`
and `.pop_ordinary` give the many-wildcard table after it, by whether the head
was a tracked wildcard. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySizePop

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSizePop (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `Udp.refuse` takes the first entry off row `i` and clears its IPv6 wait. -/
structure UdpRefuseHead (mem : memory.Memory UM U P Rows Addr) (s s' : UdpState) (i : Usize)
    (sock : Socket U P) (es : List Meta) (met : Slice Meta) (pay : Slice U8) (tx' : Queue U P) :
    Prop where
  frame : s' = { s with rows := s'.rows }
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    tx' es met pay
  count : (uRowsSizePop mem).count s'.rows = (uRowsSizePop mem).count s.rows
  rowAt : (uRowsSizePop mem).row s'.rows i = ok (some { sock with tx := tx', wait_v6 := .None })
  rowOther : ∀ j, j ≠ i → (uRowsSizePop mem).row s'.rows j = (uRowsSizePop mem).row s.rows j

theorem refuse_takes_head {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsSizePop mem))
    {s s' : UdpState} {i : Usize} {sock : Socket U P} {m : Meta} {es : List Meta}
    {met : Slice Meta} {pay : Slice U8}
    (hRow : (uRowsSizePop mem).row s.rows i = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: es) met pay)
    (run : Udp.refuse mem s i = ok s') :
    ∃ tx', UdpRefuseHead mem s s' i sock es met pay tx' := by
  unfold Udp.refuse at run
  obtain ⟨⟨o, back⟩, hMut, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, hRead, hMut'⟩ := rows.law.agree s.rows i
  cases (Library.ok_pair_inj (hMut'.symm.trans hMut)).1
  rw [hRow] at hRead; obtain rfl := (Library.ok_inj hRead).symm
  obtain ⟨tx', hPop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨popped, hPop', vPop⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  obtain rfl : popped = tx' := Library.ok_inj (hPop'.symm.trans hPop)
  have written := rows.law.write s.rows i sock back hMut { sock with tx := popped, wait_v6 := .None }
  exact ⟨_, rfl, vPop, written.count, by simpa using written.rows i,
    fun j hj => by simpa [hj] using written.rows j⟩

/-- The queue behind its first entry. -/
theorem ColdWildcardManyTxQueue.pop {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {tracked : List ColdWildcardTracked} {i : Usize}
    {tx tx' : Queue U P} {pending pending' : List Udp.Host.PendingSend} {m : Meta} {es : List Meta}
    {met : Slice Meta} {pay : Slice U8}
    (queue : ColdWildcardManyTxQueue mem c ports boots tracked i tx pending (m :: es) met pay)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx' es met pay)
    (ordinary : List.Forall₂ (RetainedSendOf c ports boots pay.val)
      (coldWildcardOrdinaryFrom tracked i 1 es) pending') :
    ColdWildcardManyTxQueue mem c ports boots
      (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) i tx' pending' es met pay := by
  refine ⟨view, queue.cap, fun t ht hSlot => ?_, ?_⟩
  · obtain ⟨m', check, hGet, hCheck, hEntry⟩ :=
      queue.wildcards _ (mem_coldWildcardAfterDrops.mp ht) hSlot
    exact ⟨m', check, by simpa [coldWildcardOneGone, hSlot] using hGet, hCheck, hEntry⟩
  · rw [coldWildcardOrdinaryFrom_afterDrops]
    simpa [coldWildcardOneGone] using ordinary

/-- The wildcard tracked at the front of a row is the row's first entry. -/
theorem ColdWildcardManyTxQueue.head_match {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {ports boots : List Udp.Host.ReceivePort} {tracked : List ColdWildcardTracked} {i : Usize}
    {tx : Queue U P} {pending : List Udp.Host.PendingSend} {m : Meta} {es : List Meta}
    {met : Slice Meta} {pay : Slice U8}
    (queue : ColdWildcardManyTxQueue mem c ports boots tracked i tx pending (m :: es) met pay)
    (occ : ColdWildcardOccurrence) (hOcc : coldWildcardOccAt tracked i 0 = some occ) :
    ∃ check, (check = .Unchecked ∨ check = .Held) ∧ ColdWildcardEntryMatch occ check pay.val m := by
  obtain ⟨t, hFind, rfl⟩ := Option.map_eq_some_iff.mp hOcc
  have hAt := List.find?_some hFind
  simp only [decide_eq_true_eq] at hAt
  obtain ⟨hSlot, hPos⟩ := hAt
  obtain ⟨m', check, hGet, hCheck, hEntry⟩ := queue.wildcards t (List.mem_of_find?_eq_some hFind) hSlot
  rw [hPos] at hGet
  obtain rfl := Option.some.inj hGet
  refine ⟨check, ?_, hEntry⟩
  cases hP : t.phase <;> rw [hP] at hCheck <;> cases hCheck <;> simp

/-- A nonempty row, read as its first entry and the rest. -/
theorem ColdWildcardManyBody.head_queue {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n i : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {sock : Socket U P}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (inside : i.val < n.val) (hRow : (uRowsSizePop mem).row s.rows i = ok (some sock))
    (hLen : sock.tx.len ≠ 0#usize) :
    ∃ m es met pay, ColdWildcardManyTxQueue mem c q.udp.host.ports q.udp.host.bootstrap tracked i
      sock.tx (pendingAtRow i tagged) (m :: es) met pay := by
  obtain ⟨es, met, pay, queue⟩ := (b.fifo i sock inside hRow).tx
  cases es with
  | nil => exact (hLen (UScalar.eq_of_val_eq queue.view.len)).elim
  | cons m es => exact ⟨m, es, met, pay, queue⟩

/-- The first entry of row `i` was a tracked wildcard: the ordinary run stays. -/
theorem ColdWildcardManyBody.pop_wildcard {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n i : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {sock : Socket U P} {tx' : Queue U P}
    {m : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked none)
    (inside : i.val < n.val) (hRow : (uRowsSizePop mem).row s.rows i = ok (some sock))
    (queue : ColdWildcardManyTxQueue mem c q.udp.host.ports q.udp.host.bootstrap tracked i sock.tx
      (pendingAtRow i tagged) (m :: es) met pay)
    (first : coldWildcardAt tracked i 0 = true)
    (taken : UdpRefuseHead mem s s' i sock es met pay tx') (free : s.send_error = none)
    (sea' : Usize) :
    ColdWildcardManyBody mem c { s' with send_error := none, send_error_at := sea' } q ups n tagged
      (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) none := by
  have noErrors : q.udp.errors = [] := by
    have := b.report; rw [ColdWildcardManyReport, free] at this; exact this
  have sameRun : coldWildcardRunWith q tagged q.udp.host.sent [] = q := by
    have agrees := b.agrees
    unfold coldWildcardRunWith
    rw [b.queueMap, show q.pending.map Udp.Host.PendingSend.taken = q.udp.sending from agrees, ← noErrors]
  have ready : ∀ p ∈ pendingAtRow i tagged, p.resolution = .ready := fun p hp =>
    b.tailsReady i p (by rw [first]; exact hp)
  have ordinary := queue.ordinary
  rw [coldWildcardOrdinaryFrom_cons, ite_eq_left first] at ordinary
  have out := b.pop_row (tagged' := tagged) inside hRow taken.count taken.rowAt taken.rowOther
    (fun _ he => he) (fun _ _ => rfl) ready ⟨es, met, pay, queue.pop taken.view ordinary⟩
    none sea' q.udp.host.sent [] rfl (Nat.zero_le _) (Or.inl free.symm)
  rw [sameRun] at out
  rw [taken.frame]
  exact out

/-- The first entry of row `i` was an ordinary packet: it leaves the run, and the
run's report list becomes `errs'`. -/
theorem ColdWildcardManyBody.pop_ordinary {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n i : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {sock : Socket U P} {tx' : Queue U P}
    {m : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked none)
    (inside : i.val < n.val) (hRow : (uRowsSizePop mem).row s.rows i = ok (some sock))
    (queue : ColdWildcardManyTxQueue mem c q.udp.host.ports q.udp.host.bootstrap tracked i sock.tx
      (pendingAtRow i tagged) (m :: es) met pay)
    (first : coldWildcardAt tracked i 0 = false)
    (taken : UdpRefuseHead mem s s' i sock es met pay tx')
    (se' : Option Nr) (sea' : Usize) (sent' : Nat) (errs' : List StackBoundary.SendRefusal)
    (errsEq : errs' = match se' with | none => [] | some f => [ipSendRefusalOf f])
    (bound : errs'.length ≤ sent')
    (phases : se' = s.send_error ∨
      ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld) :
    ∃ earlier packet later,
      tagged = earlier ++ (i, packet) :: later ∧ pendingAtRow i earlier = [] ∧
      HeadResolution sock.wait_v6 packet.resolution ∧
      RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay.val m packet ∧
      ColdWildcardManyBody mem c { s' with send_error := se', send_error_at := sea' }
        (coldWildcardRunWith q (earlier ++ later) sent' errs') ups n (earlier ++ later)
        (coldWildcardAfterDrops (coldWildcardOneGone i) tracked) none := by
  have hLen : sock.tx.len ≠ 0#usize := fun h => by
    have := queue.view.len; rw [h] at this; simp at this
  have head := b.heads i sock inside hRow hLen
  rw [ite_eq_right (by simp [first])] at head
  obtain ⟨packet, hHead, status⟩ := head
  obtain ⟨earlier, later, split, noEarlier, _⟩ := pendingAtRow_head_position hHead
  have hDrop := fun j => pendingAtRow_drop_head (j := j) split noEarlier
  have ordinary := queue.ordinary
  rw [coldWildcardOrdinaryFrom_cons, ite_eq_right (by simp [first])] at ordinary
  cases hPend : pendingAtRow i tagged with
  | nil => rw [hPend] at hHead; cases hHead
  | cons p ps =>
    rw [hPend] at hHead ordinary
    obtain rfl := Option.some.inj hHead
    cases ordinary with
    | cons sent rest =>
      have hAt : pendingAtRow i (earlier ++ later) = ps := by
        rw [hDrop i, ite_eq_left rfl, hPend]; rfl
      refine ⟨earlier, p, later, split, noEarlier, status, sent, ?_⟩
      rw [taken.frame]
      refine b.pop_row inside hRow taken.count taken.rowAt taken.rowOther (fun e he => ?_)
        (fun j hj => by rw [hDrop j, ite_eq_right hj]) (fun p' hp => ?_)
        ⟨es, met, pay, queue.pop taken.view (hAt ▸ rest)⟩ se' sea' sent' errs' errsEq bound phases
      · rw [split]
        rcases List.mem_append.mp he with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      · exact b.tailsReady i p' (by rw [first, hPend]; rw [hAt] at hp; exact hp)

end ColdWildcardManySizePop

#print axioms refuse_takes_head
#print axioms ColdWildcardManyTxQueue.pop
#print axioms ColdWildcardManyTxQueue.head_match
#print axioms ColdWildcardManyBody.head_queue
#print axioms ColdWildcardManyBody.pop_wildcard
#print axioms ColdWildcardManyBody.pop_ordinary

end StackGlue.Poll
