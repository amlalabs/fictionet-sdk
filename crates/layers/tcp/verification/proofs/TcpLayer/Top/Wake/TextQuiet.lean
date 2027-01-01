import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Lemmas.Frame.SendHeldHost
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Join.SettleWith
import TcpLayer.Top.Wake.TextTimed
import TcpLayer.Effect.Tcp.CallLesson
import TcpLayer.Effect.Tcp.LowerLesson

/-! # The calls between two segments keep the time text waits from

None of them sends, takes text or moves a timer that text waits for. So they keep the time of every connection, on
every host. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {nm since : Nat}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {sizes : Option RowPlaces}

/-- A step that keeps who holds each row, and the time of each row. -/
theorem TextSince.of_same (from_ : TextSince mem s nm since) (holders : RunsKept mem s s')
    (rows : RowsRel mem (fun _ => SameSend) s s') : TextSince mem s' nm since := by
  obtain ⟨i, old, slot, called, waits⟩ := from_
  obtain ⟨row, slot', same⟩ := rows.forth i old slot
  obtain ⟨_, prior, holder⟩ := holders.back i row slot'
  obtain rfl := SlotSome.unique slot prior
  exact ⟨i, row, slot', (holder.id_eq i).trans called, same.kept since waits⟩

theorem TextTimed.of_same (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') (mark : s'.text_untimed = s.text_untimed)
    (rows : RowsRel mem (fun _ => SameSend) s s') : TextTimed mem s' :=
  timed.of_resting rel rel' mark (rows.mono fun _ _ _ => SameSend.resting)

/-- Rows that read the same, whatever way they are stored. -/
theorem TextSince.of_rows_agree (from_ : TextSince mem s nm since) {rows : Rw}
    (same : Machines.Storage.RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows s.rows) :
    TextSince mem { s with rows } nm since :=
  let ⟨i, row, ⟨n, counted, inside, read⟩, called, waits⟩ := from_
  ⟨i, row, ⟨n, same.count.trans counted, inside, (same.row i).trans read⟩, called, waits⟩

theorem TextTimed.of_rows_agree (timed : TextTimed mem s) {rows : Rw}
    (same : Machines.Storage.RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows s.rows) :
    TextTimed mem { s with rows } := fun off i row ⟨n, counted, inside, read⟩ =>
  timed off i row ⟨n, same.count.symm.trans counted, inside, (same.row i).symm.trans read⟩

/-- Octets written in the free room of a send ring. -/
theorem TextSince.of_rows_held (from_ : TextSince mem s nm since) {rows : Rw}
    (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws s rows) : TextSince mem { s with rows } nm since := by
  obtain ⟨i, _, ⟨n, counted, inside, read⟩, called, waits⟩ := from_
  obtain ⟨_, next, _, rfl, -⟩ := held.fwd i _ read
  exact ⟨i, _, ⟨n, held.count.trans counted, inside, next⟩, called, waits.of_frame id⟩

theorem TextTimed.of_rows_held (timed : TextTimed mem s) {rows : Rw}
    (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws s rows) : TextTimed mem { s with rows } := by
  rintro off i _ ⟨n, counted, inside, read⟩ rests
  obtain ⟨old, prior, _, rfl, -⟩ := held.back i _ read
  exact (timed off i old ⟨n, held.count.symm.trans counted, inside, prior⟩
    { rests with }).of_frame id

/-- A row that is no longer put off owes its segment again. -/
private theorem SameSend.of_walkRow (marked : Bool) (row : conn.Conn Bf Rn) :
    SameSend row (TcpLayerTopTimersDeferred.walkRow marked row) := by
  unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
  split
  · split
    · exact { kept := fun _ waits => waits.of_frame fun _ => .inl rfl }
    · exact .refl row
  · exact .refl row

private theorem unblocked_rows (laws : TcpStorageLaws mem) (run : (tcpTakes mem).LayerInst.unblocked s = ok s') :
    RowsRel mem (fun _ => SameSend) s s' := .of_unblocked laws .refl SameSend.of_walkRow run

theorem TextSince.of_unblocked (laws : TcpStorageLaws mem) (from_ : TextSince mem s nm since)
    (run : (tcpTakes mem).LayerInst.unblocked s = ok s') : TextSince mem s' nm since :=
  from_.of_same (.of_unblocked laws run) (unblocked_rows laws run)

theorem TextTimed.of_unblocked (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.unblocked s = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  timed.of_same rel rel' (congrArg Prod.snd (TcpEffect.PathLesson.unblocked_keeps_aside mem run)) (unblocked_rows laws run)

private theorem failed_rows (laws : TcpStorageLaws mem) {count : Usize} {now : U64} {token : U128}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (run : (tcpTakes mem).LayerInst.failed_v6 s now token = ok s') : RowsRel mem (fun _ => SameSend) s s' :=
  .of_failed_rows laws (fun row => by
    split
    · exact { kept := fun _ waits => waits.of_frame id }
    · exact .refl row) counted run

theorem TextSince.of_failed (laws : TcpStorageLaws mem) (from_ : TextSince mem s nm since) {now : U64} {token : U128}
    (run : (tcpTakes mem).LayerInst.failed_v6 s now token = ok s') : TextSince mem s' nm since :=
  have ⟨_, _, ⟨_, counted, _⟩, _⟩ := from_
  from_.of_same (.of_failed laws run) (failed_rows laws counted run)

theorem failed_keeps_mark {now : U64} {token : U128} (run : (tcpTakes mem).LayerInst.failed_v6 s now token = ok s') :
    s'.text_untimed = s.text_untimed :=
  (congrArg Tcp.text_untimed (Library.ok_inj (run.symm.trans (TcpEffect.failed_v6_reads mem (now := now) rfl rfl run))) :)

theorem TextTimed.of_failed (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {now : U64} {token : U128} (run : (tcpTakes mem).LayerInst.failed_v6 s now token = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  have ⟨_, counted⟩ := rows_counted rel
  timed.of_same rel rel' (failed_keeps_mark run) (failed_rows laws counted run)

/-- The mark of the lookup that the segment waits for. -/
theorem marked_rows (laws : TcpStorageLaws mem) {token : U128}
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok s') : RowsRel mem (fun _ => SameSend) s s' :=
  .of_marked laws .refl (fun _ => { kept := fun _ waits => waits.of_frame id }) run

theorem marked_keeps_mark {token : U128} (run : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok s') :
    s'.text_untimed = s.text_untimed := by
  rcases TcpEffect.waiting_v6_effect mem run with rfl | ⟨_, _, _, -, rfl⟩ <;> rfl

theorem TextSince.of_marked (laws : TcpStorageLaws mem) (from_ : TextSince mem s nm since) {token : U128}
    (run : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok s') : TextSince mem s' nm since :=
  from_.of_same (.of_marked laws run) (marked_rows laws run)

theorem TextTimed.of_marked (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {token : U128} (run : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  timed.of_same rel rel' (marked_keeps_mark run) (marked_rows laws run)

private theorem pull_rows (laws : TcpStorageLaws mem) {now : U64} {up}
    (run : (tcpTakes mem).pull s now = ok (up, s')) : RowsRel mem (fun _ => SameSend) s s' :=
  (RowsRel.of_pull laws run).mono fun _ _ _ ⟨_, same⟩ => by
    subst same; exact { kept := fun _ waits => waits.of_frame id }

theorem TextSince.of_pull (laws : TcpStorageLaws mem) (from_ : TextSince mem s nm since) {now : U64} {up}
    (run : (tcpTakes mem).pull s now = ok (up, s')) : TextSince mem s' nm since :=
  from_.of_same (.of_pull laws run) (pull_rows laws run)

theorem pull_keeps_timed {now : U64} {up} (run : (tcpTakes mem).pull s now = ok (up, s')) :
    s'.text_untimed = s.text_untimed := congrArg Prod.snd (TcpEffect.PathLesson.pull_keeps_aside mem run)

theorem settle_keeps_timed (laws : TcpStorageLaws mem) {at_ : Usize} {done : Bool}
    (run : settleWith mem memoryOf s at_ sizes = ok (done, s')) : s'.text_untimed = s.text_untimed := by
  rcases settleWith_cases laws run with ⟨-, rfl, -⟩ | ⟨_, settle, rfl | ⟨-, ⟨_, rfl⟩, -⟩⟩ | ⟨-, -, -, ⟨_, rfl⟩, -⟩
  case inr.inl.inl | inr.inl.inr => exact congrArg Prod.snd (TcpEffect.PathLesson.settle_keeps_aside mem settle)
  all_goals rfl

theorem TextTimed.of_pull (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {now : U64} {up} (run : (tcpTakes mem).pull s now = ok (up, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  timed.of_same rel rel' (pull_keeps_timed run) (pull_rows laws run)

theorem TextSince.of_learned (from_ : TextSince mem s nm since) {lesson}
    (run : (tcpLearns mem).learned s = ok (lesson, s')) : TextSince mem s' nm since := by
  rw [learned_eq] at run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  exact from_

theorem TextTimed.of_learned (timed : TextTimed mem s) {lesson}
    (run : (tcpLearns mem).learned s = ok (lesson, s')) : TextTimed mem s' := by
  rw [learned_eq] at run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  exact timed

theorem TextSince.of_device_mtu (from_ : TextSince mem s nm since) {mtu : U32}
    (run : Tcp.set_device_mtu mem s mtu = ok s') : TextSince mem s' nm since := by
  rw [TcpEffect.Tcp.set_device_mtu_eq] at run
  obtain rfl := Library.ok_inj run
  exact from_

theorem TextTimed.of_device_mtu (timed : TextTimed mem s) {mtu : U32}
    (run : Tcp.set_device_mtu mem s mtu = ok s') : TextTimed mem s' := by
  rw [TcpEffect.Tcp.set_device_mtu_eq] at run
  obtain rfl := Library.ok_inj run
  exact timed

end TcpTop
