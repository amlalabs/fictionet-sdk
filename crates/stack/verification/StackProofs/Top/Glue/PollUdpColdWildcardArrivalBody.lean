import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalShadow

/-! # Replacing everything but the send queues under a queued cold wildcard

`ColdWildcardBody.with_nonTx` is the frame for a step that touches no send
queue: the caller gives the new `UdpNonTxBody` and `SameSendQueues`, and the
tracked occurrence, its position and its phase stay as they were. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardNonTx

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsWcN (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The tracked row in either queued phase, with the source check it carries. -/
theorem ColdWildcardBody.tracked_row {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase) :
    ∃ sock sc, (uRowsWcN mem).row s.rows occ.slot = ok (some sock) ∧
      ColdWildcardRow mem c q.udp ups occ pos sc sock (pendingAtRow occ.slot tagged) := by
  obtain ⟨sock, read, row⟩ := b.fifoAtSlot
  rcases hPhase with rfl | rfl
  · exact ⟨sock, _, read, row⟩
  · exact ⟨sock, _, read, row.2⟩

theorem ColdWildcardBody.toNonTx {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase) :
    UdpNonTxBody mem c s q.udp ups n ∧ UdpTxReads mem c n s.rows := by
  obtain ⟨tracked, sc, trackedRead, trackedRow⟩ := b.tracked_row hPhase
  constructor
  · exact
      { config := b.config, bootstrapMode := b.bootstrapMode, ephemeral := b.ephemeral
        count := b.count, slots := b.slots, ports := b.ports, nodup := b.nodup
        apart := b.apart, heldPorts := b.heldPorts
        errs := by rcases hPhase with rfl | rfl <;> exact b.errs
        sentBound := b.sentBound, far := b.far, boot := b.boot
        emptyRow := fun i hi hN => (b.emptyRow i hi hN).2.2
        row := fun i sock hi hR => by
          by_cases at_ : i = occ.slot
          · subst at_
            obtain rfl := Option.some.inj (Library.ok_inj (trackedRead.symm.trans hR))
            exact ⟨trackedRow.handle, trackedRow.rx⟩
          · exact ⟨(b.fifoOther i sock hi at_ hR).handle, (b.fifoOther i sock hi at_ hR).rx⟩ }
  · intro i sock hi hR
    by_cases at_ : i = occ.slot
    · subst at_
      obtain rfl := Option.some.inj (Library.ok_inj (trackedRead.symm.trans hR))
      obtain ⟨_, _, _, met, pay, tx⟩ := trackedRow.tx
      exact ⟨_, met, pay, tx.view, tx.cap⟩
    · obtain ⟨es, met, pay, tx⟩ := (b.fifoOther i sock hi at_ hR).tx
      exact ⟨es, met, pay, tx.view, tx.cap⟩

/-- Frame for a step that touches no send queue. -/
theorem ColdWildcardBody.with_nonTx {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {udp' : Udp.Host.Run} {ups ups' : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} (hPhase : phase = .unchecked ∨ phase = .syncedHeld)
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (t : UdpNonTxBody mem c s' udp' ups' n)
    (sameTx : SameSendQueues mem s.rows s'.rows) (sameSending : udp'.sending = q.udp.sending) :
    ColdWildcardBody mem c s' { q with udp := udp' } ups' n tagged occ pos phase := by
  have before : ∀ {i sk}, (uRowsWcN mem).row s'.rows i = ok (some sk) →
      ∃ old, (uRowsWcN mem).row s.rows i = ok (some old) ∧ old.tx = sk.tx ∧ old.wait_v6 = sk.wait_v6 := by
    intro i sk read
    rcases sameTx i with ⟨_, none'⟩ | ⟨old, new, readOld, readNew, tx, wait⟩
    · rw [read] at none'; cases Library.ok_inj none'
    · obtain rfl := Option.some.inj (Library.ok_inj (readNew.symm.trans read))
      exact ⟨old, readOld, tx.symm, wait.symm⟩
  have after : ∀ {i old}, (uRowsWcN mem).row s.rows i = ok (some old) →
      ∃ sk, (uRowsWcN mem).row s'.rows i = ok (some sk) ∧ old.tx = sk.tx ∧ old.wait_v6 = sk.wait_v6 := by
    intro i sk read
    rcases sameTx i with ⟨none', _⟩ | ⟨old, new, readOld, readNew, tx, wait⟩
    · rw [read] at none'; cases Library.ok_inj none'
    · obtain rfl := Option.some.inj (Library.ok_inj (readOld.symm.trans read))
      exact ⟨new, readNew, tx.symm, wait.symm⟩
  have noneBefore : ∀ {i}, (uRowsWcN mem).row s'.rows i = ok none → (uRowsWcN mem).row s.rows i = ok none := by
    intro i read
    rcases sameTx i with ⟨none', _⟩ | ⟨_, _, _, readNew, _, _⟩
    · exact none'
    · rw [read] at readNew; cases Library.ok_inj readNew
  have tracked : ∀ {sc old sk}, (uRowsWcN mem).row s'.rows occ.slot = ok (some sk) → old.tx = sk.tx →
      ColdWildcardRow mem c q.udp ups occ pos sc old (pendingAtRow occ.slot tagged) →
      ColdWildcardRow mem c udp' ups' occ pos sc sk (pendingAtRow occ.slot tagged) := by
    intro sc old sk read sameQueue row
    obtain ⟨front, m, rest, met, pay, tx⟩ := row.tx
    have new := t.row occ.slot sk b.slotLt read
    exact ⟨new.handle, new.rx, front, m, rest, met, pay, sameQueue ▸ tx.view, tx.cap, tx.posEq,
      tx.ordinary.imp fun _ _ kept => kept.with_ports_boots, tx.entry⟩
  exact
    { slotLt := b.slotLt, config := t.config, bootstrapMode := t.bootstrapMode, ephemeral := t.ephemeral
      count := t.count, slots := t.slots, ports := t.ports, nodup := t.nodup, apart := t.apart
      heldPorts := t.heldPorts
      errs := by rcases hPhase with rfl | rfl <;> exact t.errs
      sentBound := t.sentBound
      perm := by rw [sameSending]; exact b.perm
      far := t.far, boot := t.boot
      agrees := b.agrees.trans sameSending.symm
      queueMap := b.queueMap
      headsOther := fun i sk hi hNe read some => by
        obtain ⟨old, readOld, tx, wait⟩ := before read
        rw [← wait]; exact b.headsOther i old hi hNe readOld (by rw [tx]; exact some)
      headAtSlot := fun sk read => by
        obtain ⟨old, readOld, _, wait⟩ := before read
        rcases hPhase with rfl | rfl <;> · rw [← wait]; exact b.headAtSlot old readOld
      emptyRow := fun i hi read =>
        ⟨(b.emptyRow i hi (noneBefore read)).1, (b.emptyRow i hi (noneBefore read)).2.1, t.emptyRow i hi read⟩
      fifoOther := fun i sk hi hNe read => by
        obtain ⟨old, readOld, sameQueue, _⟩ := before read
        obtain ⟨es, met, pay, tx⟩ := (b.fifoOther i old hi hNe readOld).tx
        exact ⟨(t.row i sk hi read).handle, (t.row i sk hi read).rx, es, met, pay,
          sameQueue ▸ tx.view, tx.cap, tx.sends.imp fun _ _ kept => kept.with_ports_boots⟩
      fifoAtSlot := by
        obtain ⟨old, readOld, row⟩ := b.fifoAtSlot
        obtain ⟨sk, read, sameQueue, _⟩ := after readOld
        refine ⟨sk, read, ?_⟩
        rcases hPhase with rfl | rfl
        · exact tracked read sameQueue row
        · exact ⟨row.1, tracked read sameQueue row.2⟩
      tailsReady := b.tailsReady
      tagPresent := fun e he => by
        obtain ⟨hi, old, readOld⟩ := b.tagPresent e he
        obtain ⟨sk, read, _⟩ := after readOld
        exact ⟨hi, sk, read⟩
      emptyReady := fun i sk hi read none' => by
        obtain ⟨old, readOld, tx, wait⟩ := before read
        rw [← wait]; exact b.emptyReady i old hi readOld (by rw [tx]; exact none') }

end ColdWildcardNonTx

#print axioms ColdWildcardBody.tracked_row
#print axioms ColdWildcardBody.toNonTx
#print axioms ColdWildcardBody.with_nonTx

end StackGlue.Poll
