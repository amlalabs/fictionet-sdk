import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardRowCheck
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect

/-! # Frame for the pull steps that keep every queue's length

Sender selection, deferral, and a row's source recheck write rows back without
changing a socket's binding, receive queue, or queue length.
`ColdWildcardBody.with_rows` carries the wildcard body over any such write; the
caller gives only the rows' own queues. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardPullQuietFrame

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `s1` has `s0`'s binding, receive queue, resolution wait, and queue length. -/
structure UdpSocketKept (s0 s1 : Socket U P) : Prop where
  binding : SameSocket s1 s0
  rx : s1.rx = s0.rx
  wait : s1.wait_v6 = s0.wait_v6
  len : s1.tx.len = s0.tx.len

theorem UdpSocketKept.refl (s : Socket U P) : UdpSocketKept s s :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem UdpSocketKept.deferral (s : Socket U P) (d : Bool) : UdpSocketKept s { s with deferred := d } :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- Each place holds a socket as before, and that socket is kept. -/
def UdpRowsKept (mem : memory.Memory UM U P Rows Addr) (n : Usize) (rows rows' : Rows) : Prop :=
  ∀ i, i.val < n.val →
    ((uRowsPf mem).row rows i = ok none → (uRowsPf mem).row rows' i = ok none) ∧
    ∀ s0, (uRowsPf mem).row rows i = ok (some s0) →
      ∃ s1, (uRowsPf mem).row rows' i = ok (some s1) ∧ UdpSocketKept s0 s1

theorem UdpRowsKept.back {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsPf mem))
    {n i : Usize} {rows rows' : Rows} (kept : UdpRowsKept mem n rows rows') (hi : i.val < n.val) :
    ((uRowsPf mem).row rows' i = ok none → (uRowsPf mem).row rows i = ok none) ∧
    ∀ s1, (uRowsPf mem).row rows' i = ok (some s1) →
      ∃ s0, (uRowsPf mem).row rows i = ok (some s0) ∧ UdpSocketKept s0 s1 := by
  obtain ⟨o, _, acc⟩ := laws.law.agree rows i
  cases o with
  | none =>
    refine ⟨fun _ => acc.row, fun s1 h1 => ?_⟩
    rw [(kept i hi).1 acc.row] at h1; cases Library.ok_inj h1
  | some s0 =>
    obtain ⟨s1, hs1, k⟩ := (kept i hi).2 s0 acc.row
    refine ⟨fun h => ?_, fun s1' h1 => ?_⟩
    · rw [hs1] at h; cases Library.ok_inj h
    · obtain rfl := Option.some.inj (Library.ok_inj (hs1.symm.trans h1))
      exact ⟨s0, acc.row, k⟩

theorem RetainedRow.deferral {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {q : Udp.Host.Run}
    {ups : List Up'} {i : Usize} {sock : Socket U P} {pending : List Udp.Host.PendingSend}
    (r : RetainedRow mem c q ups i sock pending) (d : Bool) :
    RetainedRow mem c q ups i { sock with deferred := d } pending :=
  ⟨r.handle, RxQueue.socket r.rx rfl rfl rfl rfl, r.tx⟩

theorem ColdWildcardRow.deferral {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {q : Udp.Host.Run}
    {ups : List Up'} {occ : ColdWildcardOccurrence} {pos : Nat} {sc : SourceCheck}
    {sock : Socket U P} {pending : List Udp.Host.PendingSend}
    (r : ColdWildcardRow mem c q ups occ pos sc sock pending) (d : Bool) :
    ColdWildcardRow mem c q ups occ pos sc { sock with deferred := d } pending :=
  ⟨r.handle, RxQueue.socket r.rx rfl rfl rfl rfl, r.tx⟩

/-- The wildcard's own row, with its check read from the phase. -/
def ColdWildcardQueuedRow (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (q : Udp.Host.Run)
    (ups : List Up') (occ : ColdWildcardOccurrence) (pos : Nat) (phase : ColdWildcardPhase)
    (sock : Socket U P) (pending : List Udp.Host.PendingSend) : Prop :=
  (phase = .unchecked ∧ ColdWildcardRow mem c q ups occ pos .Unchecked sock pending) ∨
  (phase = .syncedHeld ∧ coldWildcardFallbackOk occ.family c.s4 c.s6 = true ∧
    ColdWildcardRow mem c q ups occ pos .Held sock pending)

theorem ColdWildcardBody.queuedRow {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld) {sock : Socket U P}
    (hRow : (uRowsPf mem).row s.rows occ.slot = ok (some sock)) :
    ColdWildcardQueuedRow mem c q.udp ups occ pos phase sock (pendingAtRow occ.slot tagged) := by
  obtain ⟨sock0, h0, hAt⟩ := b.fifoAtSlot
  obtain rfl := Option.some.inj (Library.ok_inj (h0.symm.trans hRow))
  rcases hPhase with rfl | rfl
  · exact Or.inl ⟨rfl, hAt⟩
  · exact Or.inr ⟨rfl, hAt⟩

/-- The wildcard body after a write that keeps every socket (`UdpRowsKept`),
with any sender selection fields. The wildcard's phase may change. -/
theorem ColdWildcardBody.with_rows {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase phase' : ColdWildcardPhase} {rows' : Rows} {deferredAt : U64} {turn chosen : Usize}
    (laws : RowsOk (uRowsPf mem))
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (count : (uRowsPf mem).count rows' = ok n)
    (kept : UdpRowsKept mem n s.rows rows')
    (other : ∀ i s0 s1, i.val < n.val → i ≠ occ.slot → (uRowsPf mem).row s.rows i = ok (some s0) →
      (uRowsPf mem).row rows' i = ok (some s1) →
      RetainedRow mem c q.udp ups i s0 (pendingAtRow i tagged) →
      RetainedRow mem c q.udp ups i s1 (pendingAtRow i tagged))
    (tracked : ∀ s0 s1, (uRowsPf mem).row s.rows occ.slot = ok (some s0) →
      (uRowsPf mem).row rows' occ.slot = ok (some s1) →
      ColdWildcardQueuedRow mem c q.udp ups occ pos phase s0 (pendingAtRow occ.slot tagged) →
      ColdWildcardQueuedRow mem c q.udp ups occ pos phase' s1 (pendingAtRow occ.slot tagged)) :
    ColdWildcardBody mem c { s with rows := rows', deferred_at := deferredAt, turn := turn, chosen := chosen }
      q ups n tagged occ pos phase' := by
  have back := fun {i : Usize} (hi : i.val < n.val) => kept.back laws hi
  obtain ⟨w0, hw0, _⟩ := b.fifoAtSlot
  obtain ⟨w1, hw1, kw⟩ := (kept occ.slot b.slotLt).2 w0 hw0
  have row1 := tracked w0 w1 hw0 hw1 (b.queuedRow hPhase hw0)
  have hPhase' : phase' = .unchecked ∨ phase' = .syncedHeld := row1.imp And.left And.left
  refine
    { b with
      count := count
      slots := (udpSlotCount_replace (uRowsPf mem) b.count count fun i hi => ?_).trans b.slots
      ports := fun p => (b.ports p).trans ?_
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => ?_
      errs := ?_
      boot := boot_congr b.boot rfl
        (fun i s0 hi h0 => let ⟨s1, h1, k⟩ := (kept i hi).2 s0 h0; ⟨s1, h1, k.binding⟩)
        (fun i s1 hi h1 => let ⟨s0, h0, k⟩ := (back hi).2 s1 h1; ⟨s0, h0, k.binding⟩)
      headsOther := fun i s1 hi hNe h1 hLen => ?_
      headAtSlot := fun s1 h1 => ?_
      emptyRow := fun i hi h => b.emptyRow i hi ((back hi).1 h)
      fifoOther := fun i s1 hi hNe h1 => ?_
      fifoAtSlot := ⟨w1, hw1, ?_⟩
      tailsReady := ?_
      tagPresent := fun e he => ?_
      emptyReady := fun i s1 hi h1 h0 => ?_ }
  · exact ⟨fun ⟨s1, h1⟩ => let ⟨s0, h0, _⟩ := (back hi).2 s1 h1; ⟨s0, h0⟩,
      fun ⟨s0, h0⟩ => let ⟨s1, h1, _⟩ := (kept i hi).2 s0 h0; ⟨s1, h1⟩⟩
  · constructor
    · rintro ⟨i, s0, hb, rfl⟩
      obtain ⟨s1, h1, k⟩ := (kept i hb.lt).2 s0 hb.row
      exact ⟨i, s1, ⟨hb.lt, h1, by rw [k.binding.port]; exact hb.bound⟩, k.binding.portOfSock.symm⟩
    · rintro ⟨i, s1, hb, rfl⟩
      obtain ⟨s0, h0, k⟩ := (back hb.lt).2 s1 hb.row
      exact ⟨i, s0, ⟨hb.lt, h0, by rw [← k.binding.port]; exact hb.bound⟩, k.binding.portOfSock⟩
  · obtain ⟨si0, hi0, ki⟩ := (back hi).2 si hRi
    obtain ⟨sj0, hj0, kj⟩ := (back hj).2 sj hRj
    rw [ki.binding.portOfSock, kj.binding.portOfSock]
    exact b.apart i j si0 sj0 hi hj hi0 hj0 (by rw [← ki.binding.port]; exact hPi)
      (by rw [← kj.binding.port]; exact hPj) hNe
  · have errs := b.errs
    rcases hPhase with rfl | rfl <;> rcases hPhase' with rfl | rfl <;> exact errs
  · obtain ⟨s0, h0, k⟩ := (back hi).2 s1 h1
    rw [k.wait]
    exact b.headsOther i s0 hi hNe h0 (by rw [← k.len]; exact hLen)
  · obtain ⟨s0, h0, k⟩ := (back b.slotLt).2 s1 h1
    have head := b.headAtSlot s0 h0
    rcases hPhase with rfl | rfl <;> rcases hPhase' with rfl | rfl <;>
      (dsimp only at head ⊢; rw [k.wait]; exact head)
  · obtain ⟨s0, h0, _⟩ := (back hi).2 s1 h1
    exact other i s0 s1 hi hNe h0 h1 (b.fifoOther i s0 hi hNe h0)
  · rcases row1 with ⟨rfl, r⟩ | ⟨rfl, f, r⟩
    · exact r
    · exact ⟨f, r⟩
  · have ready := b.tailsReady
    rcases hPhase with rfl | rfl <;> rcases hPhase' with rfl | rfl <;> exact ready
  · obtain ⟨hi, s0, h0⟩ := b.tagPresent e he
    obtain ⟨s1, h1, _⟩ := (kept e.1 hi).2 s0 h0
    exact ⟨hi, s1, h1⟩
  · obtain ⟨s0, hs0, k⟩ := (back hi).2 s1 h1
    rw [k.wait]
    exact b.emptyReady i s0 hi hs0 (by rw [← k.len]; exact h0)

/-- The wildcard body after a write that changes deferral marks alone. -/
theorem ColdWildcardBody.with_deferrals {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} {rows' : Rows} {deferredAt : U64} {turn chosen : Usize}
    (laws : RowsOk (uRowsPf mem))
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (count : (uRowsPf mem).count rows' = ok n)
    (kept : ∀ i, i.val < n.val → UdpRowKept mem s.rows rows' i) :
    ColdWildcardBody mem c { s with rows := rows', deferred_at := deferredAt, turn := turn, chosen := chosen }
      q ups n tagged occ pos phase := by
  have mark : ∀ {i s0 s1}, i.val < n.val → (uRowsPf mem).row s.rows i = ok (some s0) →
      (uRowsPf mem).row rows' i = ok (some s1) → ∃ d, s1 = { s0 with deferred := d } := by
    intro i s0 s1 hi h0 h1
    obtain ⟨d, hd⟩ := (kept i hi).2 s0 h0
    exact ⟨d, Option.some.inj (Library.ok_inj (h1.symm.trans hd))⟩
  refine b.with_rows laws hPhase count
    (fun i hi => ⟨(kept i hi).1, fun s0 h0 =>
      let ⟨d, hd⟩ := (kept i hi).2 s0 h0; ⟨_, hd, .deferral s0 d⟩⟩)
    (fun i s0 s1 hi _ h0 h1 r => ?_) (fun s0 s1 h0 h1 r => ?_)
  · obtain ⟨d, rfl⟩ := mark hi h0 h1
    exact r.deferral d
  · obtain ⟨d, rfl⟩ := mark b.slotLt h0 h1
    exact r.imp (fun ⟨e, r⟩ => ⟨e, r.deferral d⟩) (fun ⟨e, f, r⟩ => ⟨e, f, r.deferral d⟩)

/-- Native `Socket.check_source` on one row at the configuration in force: the
wildcard's phase changes only when that row is its own. -/
theorem ColdWildcardBody.socket_check_source_row {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk (uRowsPf mem)) {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize} {sock : Socket U P}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase}
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (inside : i.val < n.val) (hrow : (uRowsPf mem).row s.rows i = ok (some sock))
    {back : Option (Socket U P) → Rows}
    (hrm : (uRowsPf mem).row_mut s.rows i = ok (some sock, back)) :
    ∃ sock', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock s.source4 s.source6
        s.addresses = ok sock' ∧
      (∀ j, j ≠ i → (uRowsPf mem).row (back (some sock')) j = (uRowsPf mem).row s.rows j) ∧
      ColdWildcardBody mem c { s with rows := back (some sock') } q ups n tagged occ pos
        (if i = occ.slot then occ.recheckedPhase c else phase) := by
  have finish : ∀ (sock' : Socket U P) (phase' : ColdWildcardPhase), UdpSocketKept sock sock' →
      (i ≠ occ.slot → phase' = phase ∧ RetainedRow mem c q.udp ups i sock' (pendingAtRow i tagged)) →
      (i = occ.slot → ColdWildcardQueuedRow mem c q.udp ups occ pos phase' sock' (pendingAtRow occ.slot tagged)) →
      (∀ j, j ≠ i → (uRowsPf mem).row (back (some sock')) j = (uRowsPf mem).row s.rows j) ∧
      ColdWildcardBody mem c { s with rows := back (some sock') } q ups n tagged occ pos phase' := by
    intro sock' phase' k onOther onTracked
    have write := laws.law.write s.rows i sock back hrm sock'
    have at' : (uRowsPf mem).row (back (some sock')) i = ok (some sock') := by simpa using write.rows i
    have off : ∀ j, j ≠ i → (uRowsPf mem).row (back (some sock')) j = (uRowsPf mem).row s.rows j :=
      fun j hj => by simpa [hj] using write.rows j
    refine ⟨off, b.with_rows (deferredAt := s.deferred_at) (turn := s.turn) (chosen := s.chosen)
      laws hPhase (write.count.trans b.count) (fun j hj => ?_)
      (fun j s0 s1 hj hNe h0 h1 r => ?_) (fun s0 s1 h0 h1 r => ?_)⟩
    · by_cases e : j = i
      · subst e
        refine ⟨fun h => (by rw [hrow] at h; cases Library.ok_inj h), fun s0 h0 => ?_⟩
        obtain rfl := Option.some.inj (Library.ok_inj (hrow.symm.trans h0))
        exact ⟨sock', at', k⟩
      · rw [off j e]; exact ⟨id, fun s0 h0 => ⟨s0, h0, .refl s0⟩⟩
    · by_cases e : j = i
      · subst e
        obtain rfl := Option.some.inj (Library.ok_inj (at'.symm.trans h1))
        exact (onOther hNe).2
      · rw [off j e, h0] at h1
        obtain rfl := Option.some.inj (Library.ok_inj h1); exact r
    · by_cases e : i = occ.slot
      · rw [← e] at h1
        obtain rfl := Option.some.inj (Library.ok_inj (at'.symm.trans h1))
        exact onTracked e
      · rw [off _ (Ne.symm e), h0] at h1
        obtain rfl := Option.some.inj (Library.ok_inj h1)
        rw [(onOther e).1]; exact r
  by_cases e : i = occ.slot
  · rw [ite_eq_left e]
    subst e
    obtain ⟨sc, hSc, row⟩ : ∃ sc, (sc = SourceCheck.Unchecked ∨ sc = .Held) ∧
        ColdWildcardRow mem c q.udp ups occ pos sc sock (pendingAtRow occ.slot tagged) := by
      rcases b.queuedRow hPhase hrow with ⟨_, r⟩ | ⟨_, _, r⟩
      · exact ⟨_, Or.inl rfl, r⟩
      · exact ⟨_, Or.inr rfl, r⟩
    obtain ⟨sock', hCheck, hPo, hAd, hRe, hRx, _, hBt, hW, hLen, row'⟩ :=
      socket_check_source_cold_wildcard hM b.config.cfg_ok rfl rfl hSc row s.addresses b.config.addresses
    rw [← b.config.source4, ← b.config.source6] at hCheck
    refine ⟨sock', hCheck, finish sock' _ ⟨⟨hPo, hBt, hAd, hRe⟩, hRx, hW, hLen⟩
      (fun h => (h rfl).elim) fun _ => ?_⟩
    unfold ColdWildcardOccurrence.recheckedPhase
    by_cases f : coldWildcardFallbackOk occ.family c.s4 c.s6 = true
    · simp only [f, ↓reduceIte] at row' ⊢; exact Or.inr ⟨rfl, f, row'⟩
    · simp only [f, Bool.false_eq_true, ↓reduceIte] at row' ⊢; exact Or.inl ⟨rfl, row'⟩
  · rw [ite_eq_right e]
    obtain ⟨sock', hCheck, hPo, hAd, hRe, hRx, _, hBt, hW, hLen, row'⟩ :=
      socket_check_source_retained_live hM b.config.cfg_ok rfl rfl (b.fifoOther i sock inside e hrow)
        s.addresses b.config.addresses
    rw [← b.config.source4, ← b.config.source6] at hCheck
    exact ⟨sock', hCheck, finish sock' _ ⟨⟨hPo, hBt, hAd, hRe⟩, hRx, hW, hLen⟩
      (fun _ => ⟨rfl, row'⟩) fun h => (e h).elim⟩

end ColdWildcardPullQuietFrame

#print axioms ColdWildcardBody.with_rows
#print axioms ColdWildcardBody.with_deferrals
#print axioms ColdWildcardBody.socket_check_source_row

end StackGlue.Poll
