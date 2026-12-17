import StackProofs.Top.Glue.PollUdpColdWildcardManyState
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalShadow

/-! # Replacing everything but the send queues under any number of wildcards

`ColdWildcardManyBody.with_nonTx` is the frame for a step that touches no send
queue: the caller gives the new `UdpNonTxBody` and `SameSendQueues`. Every
tracked wildcard keeps its row, index, phase, and octets, and a pending local
refusal stays pending. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyNonTx

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsManyN (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The state as the ordinary run sees it: a wildcard's pending local refusal is
no ordinary send error. -/
def coldWildcardOrdinaryState
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (s : UdpState) : UdpState :=
  match refusal with
  | none => s
  | some _ => { s with send_error := none }

theorem coldWildcardOrdinaryState_rows
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (s : UdpState) : (coldWildcardOrdinaryState refusal s).rows = s.rows := by
  cases refusal <;> rfl

theorem coldWildcardOrdinaryState_send_error
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {s s' : UdpState} (sameError : s'.send_error = s.send_error) :
    (coldWildcardOrdinaryState refusal s').send_error = (coldWildcardOrdinaryState refusal s).send_error := by
  cases refusal with
  | none => exact sameError
  | some _ => rfl

/-- The same queued wildcard before and after a step: its row has the same
native send queue, and the entry at its index is its own, octets included. -/
def ColdWildcardTracked.Kept (mem : memory.Memory UM U P Rows Addr) (before after : Rows)
    (t : ColdWildcardTracked) : Prop :=
  ∃ old new es met pay m check,
    (uRowsManyN mem).row before t.occ.slot = ok (some old) ∧
    (uRowsManyN mem).row after t.occ.slot = ok (some new) ∧
    new.tx = old.tx ∧ new.wait_v6 = old.wait_v6 ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      new.tx es met pay ∧
    es[t.pos]? = some m ∧ t.phase.queuedCheck = some check ∧
    ColdWildcardEntryMatch t.occ check pay.val m

theorem ColdWildcardManyBody.toNonTx {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal) :
    UdpNonTxBody mem c (coldWildcardOrdinaryState refusal s) q.udp ups n ∧ UdpTxReads mem c n s.rows := by
  constructor
  · cases refusal with
    | none =>
      exact { b with
        errs := b.report
        emptyRow := fun i hi hN => (b.emptyRow i hi hN).2
        row := fun i sock hi hR => ⟨(b.fifo i sock hi hR).handle, (b.fifo i sock hi hR).rx⟩ }
    | some r =>
      exact { b with
        config := { b.config with send_error := .inl rfl }
        errs := b.report.2.2.1
        emptyRow := fun i hi hN => (b.emptyRow i hi hN).2
        row := fun i sock hi hR => ⟨(b.fifo i sock hi hR).handle, (b.fifo i sock hi hR).rx⟩ }
  · intro i sock hi hR
    obtain ⟨es, met, pay, tx⟩ := (b.fifo i sock hi hR).tx
    exact ⟨es, met, pay, tx.view, tx.cap⟩

theorem sameSendQueues_row_before {mem : memory.Memory UM U P Rows Addr} {r r' : Rows}
    (sameTx : SameSendQueues mem r r') {i : Usize} {sk : Socket U P}
    (read : (uRowsManyN mem).row r' i = ok (some sk)) :
    ∃ old, (uRowsManyN mem).row r i = ok (some old) ∧ old.tx = sk.tx ∧ old.wait_v6 = sk.wait_v6 := by
  rcases sameTx i with ⟨_, none'⟩ | ⟨old, new, readOld, readNew, tx, wait⟩
  · rw [read] at none'; cases Library.ok_inj none'
  · obtain rfl := Option.some.inj (Library.ok_inj (readNew.symm.trans read))
    exact ⟨old, readOld, tx.symm, wait.symm⟩

theorem sameSendQueues_row_after {mem : memory.Memory UM U P Rows Addr} {r r' : Rows}
    (sameTx : SameSendQueues mem r r') {i : Usize} {old : Socket U P}
    (read : (uRowsManyN mem).row r i = ok (some old)) :
    ∃ sk, (uRowsManyN mem).row r' i = ok (some sk) ∧ sk.tx = old.tx ∧ sk.wait_v6 = old.wait_v6 := by
  rcases sameTx i with ⟨none', _⟩ | ⟨old', new, readOld, readNew, tx, wait⟩
  · rw [read] at none'; cases Library.ok_inj none'
  · obtain rfl := Option.some.inj (Library.ok_inj (readOld.symm.trans read))
    exact ⟨new, readNew, tx, wait⟩

theorem sameSendQueues_none_before {mem : memory.Memory UM U P Rows Addr} {r r' : Rows}
    (sameTx : SameSendQueues mem r r') {i : Usize}
    (read : (uRowsManyN mem).row r' i = ok none) : (uRowsManyN mem).row r i = ok none := by
  rcases sameTx i with ⟨none', _⟩ | ⟨_, _, _, readNew, _, _⟩
  · exact none'
  · rw [read] at readNew; cases Library.ok_inj readNew

/-- Equal native send queues keep every tracked wildcard. -/
theorem ColdWildcardManyBody.kept_of_sameTx {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {r' : Rows} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (sameTx : SameSendQueues mem s.rows r') : ∀ w ∈ tracked, w.Kept mem s.rows r' := by
  intro w hw
  obtain ⟨lt, old, read⟩ := b.present w hw
  obtain ⟨new, read', sameQueue, sameWait⟩ := sameSendQueues_row_after sameTx read
  obtain ⟨es, met, pay, tx⟩ := (b.fifo _ old lt read).tx
  obtain ⟨m, check, at_, checked, entry⟩ := tx.wildcards w hw rfl
  exact ⟨old, new, es, met, pay, m, check, read, read', sameQueue, sameWait, sameQueue ▸ tx.view,
    at_, checked, entry⟩

/-- The frame with the new report given. The table facts may come from a state
with another pending send error. -/
private theorem ColdWildcardManyBody.with_nonTx_report {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s s' : UdpState} {q : Udp.Host.RunWithResolution} {udp' : Udp.Host.Run} {ups ups' : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {error : Option fictionet_interface_datagrams.SendRefusal}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (t : UdpNonTxBody mem c { s' with send_error := error } udp' ups' n)
    (sameTx : SameSendQueues mem s.rows s'.rows) (sameSending : udp'.sending = q.udp.sending)
    (sameChosen : s'.chosen = s.chosen)
    (sameError : s'.send_error = s.send_error ∧ s'.send_error_at = s.send_error_at)
    (report : ColdWildcardManyReport mem s' udp'.errors n refusal) :
    ColdWildcardManyBody mem c s' { q with udp := udp' } ups' n tagged tracked refusal :=
  have live : ∀ {i}, (∃ sock, (uRowsManyN mem).row s.rows i = ok (some sock)) →
      ∃ sock, (uRowsManyN mem).row s'.rows i = ok (some sock) := fun ⟨_, read⟩ =>
    let ⟨sk, read', _⟩ := sameSendQueues_row_after sameTx read
    ⟨sk, read'⟩
  { b with
    config := { t.config with send_error := by rw [sameError.1, sameError.2]; exact b.config.send_error }
    bootstrapMode := t.bootstrapMode, ephemeral := t.ephemeral
    count := t.count, slots := t.slots, ports := t.ports, nodup := t.nodup, apart := t.apart
    heldPorts := t.heldPorts, report := report, sentBound := t.sentBound
    perm := by rw [sameSending]; exact b.perm
    far := t.far, boot := t.boot
    agrees := b.agrees.trans sameSending.symm
    queuedPhase := fun w hw => by rw [sameChosen, sameError.1]; exact b.queuedPhase w hw
    present := fun w hw => ⟨(b.present w hw).1, live (b.present w hw).2⟩
    heads := fun i sk hi read some => by
      obtain ⟨old, readOld, tx, wait⟩ := sameSendQueues_row_before sameTx read
      rw [← wait]; exact b.heads i old hi readOld (by rw [tx]; exact some)
    emptyRow := fun i hi read => ⟨(b.emptyRow i hi (sameSendQueues_none_before sameTx read)).1, t.emptyRow i hi read⟩
    fifo := fun i sk hi read => by
      obtain ⟨old, readOld, sameQueue, _⟩ := sameSendQueues_row_before sameTx read
      obtain ⟨es, met, pay, tx⟩ := (b.fifo i old hi readOld).tx
      exact ⟨(t.row i sk hi read).handle, (t.row i sk hi read).rx, es, met, pay, sameQueue ▸ tx.view,
        tx.cap, tx.wildcards, tx.ordinary.imp fun _ _ kept => kept.with_ports_boots⟩
    tagPresent := fun e he => ⟨(b.tagPresent e he).1, live (b.tagPresent e he).2⟩
    emptyReady := fun i sk hi read none' => by
      obtain ⟨old, readOld, tx, wait⟩ := sameSendQueues_row_before sameTx read
      rw [← wait]; exact b.emptyReady i old hi readOld (by rw [tx]; exact none') }

/-- Frame for a step that touches no send queue and no pending send error. -/
theorem ColdWildcardManyBody.with_nonTx {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s s' : UdpState} {q : Udp.Host.RunWithResolution} {udp' : Udp.Host.Run} {ups ups' : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (t : UdpNonTxBody mem c (coldWildcardOrdinaryState refusal s') udp' ups' n)
    (sameTx : SameSendQueues mem s.rows s'.rows) (sameSending : udp'.sending = q.udp.sending)
    (sameChosen : s'.chosen = s.chosen)
    (sameError : s'.send_error = s.send_error ∧ s'.send_error_at = s.send_error_at) :
    ColdWildcardManyBody mem c s' { q with udp := udp' } ups' n tagged tracked refusal ∧
      ∀ w ∈ tracked, w.Kept mem s.rows s'.rows := by
  refine ⟨?_, b.kept_of_sameTx sameTx⟩
  cases refusal with
  | none => exact b.with_nonTx_report (error := s'.send_error) t sameTx sameSending sameChosen sameError t.errs
  | some r =>
    obtain ⟨err, errAt, _, lt, old, read⟩ := b.report
    refine b.with_nonTx_report (error := none) t sameTx sameSending sameChosen sameError
      ⟨sameError.1.trans err, sameError.2.trans errAt, t.errs, lt, ?_⟩
    obtain ⟨sk, read', _⟩ := sameSendQueues_row_after sameTx read
    exact ⟨sk, read'⟩

end ColdWildcardManyNonTx

#print axioms ColdWildcardManyBody.toNonTx
#print axioms ColdWildcardManyBody.with_nonTx

end StackGlue.Poll
