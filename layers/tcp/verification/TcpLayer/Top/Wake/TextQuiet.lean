import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Lemmas.Frame.SendHeldHost
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Wake.TextSince

/-! # The calls between two segments keep the time text waits from

None of them sends, takes text or moves a timer that text waits for. So they keep the time of every connection, on
every host. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {nm since : Nat}

/-- A step that keeps who holds each row, and the time of each row. -/
private theorem TextSince.of_rel (from_ : TextSince mem s nm since) (holders : RunsKept mem s s')
    (rel : RowsRel mem (fun _ old row => TextFrom old since → TextFrom row since) s s') : TextSince mem s' nm since := by
  obtain ⟨i, old, slot, called, waits⟩ := from_
  obtain ⟨row, slot', keeps⟩ := rel.forth i old slot
  obtain ⟨_, prior, same⟩ := holders.back i row slot'
  obtain rfl := SlotSome.unique slot prior
  exact ⟨i, row, slot', (same.id_eq i).trans called, keeps waits⟩

/-- Rows that read the same, whatever way they are stored. -/
theorem TextSince.of_rows_agree (from_ : TextSince mem s nm since) {rows : Rw}
    (same : Machines.Storage.RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows s.rows) :
    TextSince mem { s with rows } nm since :=
  let ⟨i, row, ⟨n, counted, inside, read⟩, called, waits⟩ := from_
  ⟨i, row, ⟨n, same.count.trans counted, inside, (same.row i).trans read⟩, called, waits⟩

/-- Octets written in the free room of a send ring. -/
theorem TextSince.of_rows_held {laws : TcpStorageLaws mem} (from_ : TextSince mem s nm since) {rows : Rw}
    (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws s rows) : TextSince mem { s with rows } nm since := by
  obtain ⟨i, _, ⟨n, counted, inside, read⟩, called, waits⟩ := from_
  obtain ⟨_, next, _, rfl, -⟩ := held.fwd i _ read
  exact ⟨i, _, ⟨n, held.count.trans counted, inside, next⟩, called, waits.of_frame id⟩

/-- A row that is no longer put off owes its segment again. -/
private theorem textFrom_walkRow (marked : Bool) (row : conn.Conn Bf Rn) (waits : TextFrom row since) :
    TextFrom (TcpLayerTopTimersDeferred.walkRow marked row) since := by
  unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
  split
  · split
    · exact waits.of_frame fun _ => .inl rfl
    · exact waits
  · exact waits

theorem TextSince.of_unblocked (laws : TcpStorageLaws mem) (from_ : TextSince mem s nm since)
    (run : (tcpTakes mem).LayerInst.unblocked s = ok s') : TextSince mem s' nm since :=
  from_.of_rel (.of_unblocked laws run) (.of_unblocked laws (fun _ => id) textFrom_walkRow run)

theorem TextSince.of_failed (laws : TcpStorageLaws mem) (from_ : TextSince mem s nm since) {now token : U64}
    (run : (tcpTakes mem).LayerInst.failed_v6 s now token = ok s') : TextSince mem s' nm since :=
  have ⟨_, _, ⟨_, counted, _⟩, _⟩ := from_
  from_.of_rel (.of_failed laws run)
    (.of_failed_rows laws (fun _ waits => by split <;> exact waits.of_frame id) counted run)

/-- The mark of the lookup that the segment waits for. -/
theorem TextSince.of_marked (laws : TcpStorageLaws mem) (from_ : TextSince mem s nm since) {token : U64}
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok s') : TextSince mem s' nm since :=
  from_.of_rel (.of_marked laws run) (.of_marked laws (fun _ => id) (fun _ waits => waits.of_frame id) run)

theorem TextSince.of_pull (laws : TcpStorageLaws mem) (from_ : TextSince mem s nm since) {now : U64} {up}
    (run : (tcpTakes mem).pull s now = ok (up, s')) : TextSince mem s' nm since :=
  from_.of_rel (.of_pull laws run) ((RowsRel.of_pull laws run).mono fun _ _ _ ⟨_, same⟩ waits => by
    subst same; exact waits.of_frame id)

theorem TextSince.of_learned (from_ : TextSince mem s nm since) {lesson}
    (run : (tcpLearns mem).learned s = ok (lesson, s')) : TextSince mem s' nm since := by
  rw [learned_eq] at run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  exact from_

theorem TextSince.of_device_mtu (from_ : TextSince mem s nm since) {mtu : U32}
    (run : Tcp.set_device_mtu mem s mtu = ok s') : TextSince mem s' nm since := by
  rw [TcpEffect.Tcp.set_device_mtu_eq] at run
  obtain rfl := Library.ok_inj run
  exact from_

#print axioms TextSince.of_unblocked
#print axioms TextSince.of_failed
#print axioms TextSince.of_marked
#print axioms TextSince.of_pull

end TcpTop
