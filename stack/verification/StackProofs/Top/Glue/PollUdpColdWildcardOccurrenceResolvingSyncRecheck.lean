import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceResolvingSyncFold
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSync

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpQueue Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev rows (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Keep an occurrence on the same row and byte ring, shifted by the actual
native removals on that row. Its source-check metadata is the native recheck. -/
def ColdWildcardNativeRecheck (mem : memory.Memory UM U P Rows Addr) (live : UdpLiveCfg)
    (u final : UdpState) (old : ColdWildcardTracked) (pos : Nat) : Prop :=
  ∃ sock es met pay m check sock' es' met' m' check',
    (rows mem).row u.rows old.occ.slot = ok (some sock) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay ∧
    es[old.pos]? = some m ∧ ColdWildcardEntryMatch old.occ check pay.val m ∧
    (rows mem).row final.rows old.occ.slot = ok (some sock') ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock'.tx es' met' pay ∧
    es'[pos]? = some m' ∧ QueueRechecked live.s4 live.s6 live.addrs m m' ∧
    ColdWildcardEntryMatch old.occ check' pay.val m'

private theorem recheck_move (live : UdpLiveCfg) (t : ColdWildcardTracked) (pos : Nat)
    (wasQueued : t.phase.queuedCheck.isSome = true) :
    ColdWildcardOccurrenceMove t.occ (.queued t.pos t.phase)
      (some (coldWildcardRecheckEvent live t pos)) (.queued pos (t.rechecked live.s4 live.s6).phase) := by
  by_cases held : coldWildcardFallbackOk t.occ.family live.s4 live.s6 = true
  · simpa [coldWildcardRecheckEvent, ColdWildcardTracked.rechecked, held] using
      (ColdWildcardOccurrenceMove.promoteHeld t.pos pos t.phase live held)
  · have noSource : coldWildcardFallbackOk t.occ.family live.s4 live.s6 = false :=
      Bool.eq_false_of_not_eq_true held
    cases old : t.phase with
    | unchecked =>
        simpa [coldWildcardRecheckEvent, ColdWildcardTracked.rechecked, noSource, old] using
          (ColdWildcardOccurrenceMove.stayUnchecked t.pos pos live noSource)
    | syncedHeld | prepared _ =>
        have oldHeld : t.phase.queuedCheck = some .Held := by simp [old, ColdWildcardPhase.queuedCheck]
        simpa [coldWildcardRecheckEvent, ColdWildcardTracked.rechecked, noSource, old] using
          (ColdWildcardOccurrenceMove.loseFallback t.pos pos t.phase live noSource oldHeld)
    | pendingUnsentRefusal _ => simp [old, ColdWildcardPhase.queuedCheck] at wasQueued

/-- Apply one survivor's recheck to its existing ledger ID. The new FIFO
position comes from the native per-row removal count, and the event comes
from the literal native sync log. -/
theorem ColdWildcardResolvingReports.occurrence_recheck_item
    {mem : memory.Memory UM U P Rows Addr} {now : U64} {limits : Usize × Usize}
    {u uPre uSized uDrained final : UdpState} {live : UdpLiveCfg}
    {owed : List (Ab × Option ColdWildcardOccurrence)} {pre post : List ColdWildcardManyDrop}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    (receipt : ColdWildcardResolvingReports mem now limits u uPre uSized uDrained final live owed pre post tracked lookups)
    {index id : Nat} {t : ColdWildcardTracked} (original : tracked[index]? = some t)
    (survived : index ∉ (coldWildcardSyncRemoved tracked pre post).map (·.index))
    (wasQueued : t.phase.queuedCheck.isSome = true)
    {past : List ColdWildcardOccurrenceAction} {ledger : List ColdWildcardLedgerEntry}
    (prior : ColdWildcardOccurrenceRun past ledger) (settled : ColdWildcardLedgerSizeSettled ledger)
    (read : ledger[id]? = some ⟨t.occ, .queued t.pos t.phase⟩) :
    let pos := t.pos - coldWildcardGone (pre ++ post) t.occ.slot
    let nextEntry : ColdWildcardLedgerEntry := ⟨t.occ, .queued pos (t.rechecked live.s4 live.s6).phase⟩
    let action := ColdWildcardOccurrenceAction.move id (some (coldWildcardRecheckEvent live t pos)) false
    let next := ledger.set id nextEntry
    ColdWildcardNativeRecheck mem live u final t pos ∧
    action.erase = some (coldWildcardRecheckEvent live t pos) ∧ action.terminalId = none ∧
    ColdWildcardOccurrenceRun (past ++ [action]) next ∧ ColdWildcardLedgerSizeSettled next ∧
    next[id]? = some nextEntry ∧ (∀ other, id ≠ other → next[other]? = ledger[other]?) := by
  intro pos nextEntry action next
  have edge : ColdWildcardOccurrenceStep ledger action next :=
    .move read (recheck_move live t pos wasQueued)
  have noDrop : ∀ occ before cfg, action.erase ≠ some (.syncDropUnfit occ before cfg) := by
    intro occ before cfg
    change some (coldWildcardRecheckEvent live t pos) ≠ some (.syncDropUnfit occ before cfg)
    by_cases held : coldWildcardFallbackOk t.occ.family live.s4 live.s6 = true
    · simp [coldWildcardRecheckEvent, held]
    · cases phase : t.phase <;> simp [coldWildcardRecheckEvent, held, phase]
  exact ⟨receipt.kept index t original survived, rfl, rfl, .step prior edge,
    edge.preserve_size_settled settled noDrop, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1,
    fun _ other => List.getElem?_set_ne other⟩

variable {TM TE UE B G C O : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Every old tracked index of an actual reached resolving state has a
physical queued phase. An outstanding refusal is never a queued wildcard. -/
theorem ColdWildcardResolvingHistory.queued_check_at
    {history : ColdWildcardResolvingHistory} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (reached : history.At udp c₀ facts₀ n ss)
    {index : Nat} {t : ColdWildcardTracked} (tracked : history.base.tracked[index]? = some t) :
    t.phase.queuedCheck.isSome = true := by
  obtain ⟨_, _, _, _, state⟩ := reached
  have phase := state.body.queuedPhase t (List.mem_of_getElem? tracked)
  unfold ColdWildcardTracked.QueuedPhase at phase
  cases h : t.phase <;> simp_all [ColdWildcardPhase.queuedCheck]

#print axioms ColdWildcardResolvingReports.occurrence_recheck_item
#print axioms ColdWildcardResolvingHistory.queued_check_at

end StackGlue.Poll
