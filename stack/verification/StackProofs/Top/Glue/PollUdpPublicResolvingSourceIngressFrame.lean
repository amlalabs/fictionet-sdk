import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody

/-! # Frame for a step that touches no send queue

The public table outside its send queues is `UdpNonTxBody`. A step that keeps
every send queue and every wait gives that part after it, and the rest of the
table follows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev rowsFr (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The state as the ordinary run sees it: a refusal owed for an entry outside
that run is no ordinary send error. -/
def publicSourceOrdinaryState
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)) (s : UdpState) :
    UdpState :=
  match refusal with
  | none => s
  | some _ => { s with send_error := none }

theorem publicSourceOrdinaryState_rows
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)) (s : UdpState) :
    (publicSourceOrdinaryState refusal s).rows = s.rows := by cases refusal <;> rfl

theorem PublicSourceBody.toNonTx {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) :
    UdpNonTxBody mem c (publicSourceOrdinaryState refusal s) q.udp ups n ∧ UdpTxReads mem c n s.rows := by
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

/-- The frame with the new report given. The table facts may come from a state
with another pending send error. -/
private theorem PublicSourceBody.with_nonTx_report {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s s' : UdpState} {q : Udp.Host.RunWithResolution} {udp' : Udp.Host.Run} {ups ups' : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {error : Option fictionet_interface_datagrams.SendRefusal}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal)
    (t : UdpNonTxBody mem c { s' with send_error := error } udp' ups' n)
    (sameTx : SameSendQueues mem s.rows s'.rows) (sameSending : udp'.sending = q.udp.sending)
    (sameChosen : s'.chosen = s.chosen)
    (sameError : s'.send_error = s.send_error ∧ s'.send_error_at = s.send_error_at)
    (report : PublicSourceReport mem s' udp'.errors n refusal) :
    PublicSourceBody mem c s' { q with udp := udp' } ups' n tagged entries lookups refusal :=
  have live : ∀ {i}, (∃ sock, (rowsFr mem).row s.rows i = ok (some sock)) →
      ∃ sock, (rowsFr mem).row s'.rows i = ok (some sock) := fun ⟨_, read⟩ =>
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
    queuedPhase := fun e he => by rw [sameChosen, sameError.1]; exact b.queuedPhase e he
    present := fun e he => ⟨(b.present e he).1, live (b.present e he).2⟩
    heads := fun i sk hi read some => by
      obtain ⟨old, readOld, tx, wait⟩ := sameSendQueues_row_before sameTx read
      rw [← wait]; exact b.heads i old hi readOld (by rw [tx]; exact some)
    emptyRow := fun i hi read => ⟨(b.emptyRow i hi (sameSendQueues_none_before sameTx read)).1, t.emptyRow i hi read⟩
    fifo := fun i sk hi read => by
      obtain ⟨old, readOld, sameQueue, _⟩ := sameSendQueues_row_before sameTx read
      obtain ⟨es, met, pay, tx⟩ := (b.fifo i old hi readOld).tx
      exact ⟨(t.row i sk hi read).handle, (t.row i sk hi read).rx, es, met, pay, sameQueue ▸ tx.view,
        tx.cap, tx.tracked, tx.ordinary.imp fun _ _ kept => kept.with_ports_boots, tx.plain⟩
    tagPresent := fun e he => ⟨(b.tagPresent e he).1, live (b.tagPresent e he).2⟩
    emptyReady := fun i sk hi read none' => by
      obtain ⟨old, readOld, tx, wait⟩ := sameSendQueues_row_before sameTx read
      rw [← wait]; exact b.emptyReady i old hi readOld (by rw [tx]; exact none') }

/-- Frame for a step that touches no send queue, no wait and no pending send error. -/
theorem PublicSourceBody.with_nonTx {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {udp' : Udp.Host.Run} {ups ups' : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal)
    (t : UdpNonTxBody mem c (publicSourceOrdinaryState refusal s') udp' ups' n)
    (sameTx : SameSendQueues mem s.rows s'.rows) (sameSending : udp'.sending = q.udp.sending)
    (sameChosen : s'.chosen = s.chosen)
    (sameError : s'.send_error = s.send_error ∧ s'.send_error_at = s.send_error_at) :
    PublicSourceBody mem c s' { q with udp := udp' } ups' n tagged entries lookups refusal := by
  cases refusal with
  | none => exact b.with_nonTx_report (error := s'.send_error) t sameTx sameSending sameChosen sameError t.errs
  | some r =>
    obtain ⟨err, errAt, _, lt, old, read⟩ := b.report
    refine b.with_nonTx_report (error := none) t sameTx sameSending sameChosen sameError
      ⟨sameError.1.trans err, sameError.2.trans errAt, t.errs, lt, ?_⟩
    obtain ⟨sk, read', _⟩ := sameSendQueues_row_after sameTx read
    exact ⟨sk, read'⟩

#print axioms PublicSourceBody.toNonTx
#print axioms PublicSourceBody.with_nonTx

end StackGlue.Poll
