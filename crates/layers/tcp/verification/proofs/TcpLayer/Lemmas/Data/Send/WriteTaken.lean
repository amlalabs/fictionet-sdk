import TcpLayer.Effect.User.SendWrittenUrgent
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Lemmas.Data.Ring.RingWriteSteps
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Frame.SendHeld

/-! # A write by place is a SEND of the octets it took

`Ring::write` copies the octets that fit into the free room, then counts them. The row after the copy holds
what it held (`SendHeld`), and the count is the SEND of octets that lie in the free room. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopFrameSendHeld

set_option autoImplicit false

namespace TcpLayerTopDataSend

variable {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem write_taken (law : PoolProofs.Lawful bR bM) {row : conn.Conn B E} (data : Slice U8)
    (wf : RingWf law row.send_buffer) (accepts : TcpEffect.sendRefusal row = none)
    (within : user.Conn.send_past_limit bR bM eR eM row = ok false) :
    ∃ count held copied, ring.Ring.write bR bM row.send_buffer data = ok (count, held) ∧
      count.val = min data.length ((law.view row.send_buffer.storage).length - row.send_buffer.len.val) ∧
      SendHeld law row copied ∧
      user.Conn.send_written_urgent bR bM eR eM copied count false = ok (.Ok (), TcpEffect.plainRow row count held) ∧
      (∀ len : Usize, len.val = copied.send_buffer.len.val + count.val →
        ringBytes law { copied.send_buffer with len } =
          ringBytes law copied.send_buffer ++ data.val.take count.val) ∧
      (count.val = 0 → SendHeld law row (TcpEffect.plainRow row count held)) := by
  obtain ⟨count, held, wrote, taken, same, len, size, octets, before⟩ := ring_write_steps law row.send_buffer data wf
  let copied : conn.Conn B E := { row with send_buffer := { row.send_buffer with storage := held.storage } }
  have kept : SendHeld law row copied :=
    ⟨held.storage, rfl, size, fun k inside => ringByteAt_of_ringBytes law
      (r' := { row.send_buffer with storage := held.storage }) size rfl before inside⟩
  refine ⟨count, held, copied, wrote, taken, kept, ?_, fun grown is => ?_, fun zero => ?_⟩
  · obtain ⟨res, next, ran, -, -, -, -, refused, took⟩ :=
      TcpLayerTopDataUser.user_send_written_spec eR eM law copied count false (kept.ringWf wf)
    have limit : user.Conn.send_past_limit bR bM eR eM copied = ok false := by
      rw [TcpEffect.send_past_limit_eq _ _ _ _ (TcpEffect.capacity_lawful law _)] at within ⊢
      rw [← within]
      exact congrArg (fun cap => ok (TcpEffect.pastLimit row cap))
        (UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.len_val]; exact size))
    have accepted : user.Conn.send_refusal copied = ok none :=
      (TcpEffect.send_refusal_eq copied).trans (congrArg ok accepts)
    have capacity : (law.view copied.send_buffer.storage).length = (law.view row.send_buffer.storage).length := size
    rw [ran]
    cases (TcpEffect.send_written_urgent_effect _ _ _ _ _ _ _ _).mp ran with
    | refused refusal => cases Library.ok_inj (accepted.symm.trans refusal)
    | pastLimit _ past => cases Library.ok_inj (limit.symm.trans past)
    | noRoom _ _ room over =>
      obtain ⟨-, which⟩ := refused _ rfl
      rcases which with refusal | ⟨-, -, past | full⟩
      · cases Library.ok_inj (accepted.symm.trans refusal)
      · obtain ⟨past', ran', below⟩ := TcpLayerTopDataUser.user_send_past_limit_spec eR eM law copied
        have fits := below.mp (Library.ok_inj (ran'.symm.trans limit))
        omega
      · rw [capacity] at full
        change _ - row.send_buffer.len.val < _ at full
        omega
    | taken _ _ _ _ commit =>
      obtain ⟨-, -, -, -, ring_, grown, -⟩ := took rfl
      refine congrArg (fun buffer => ok (_, TcpEffect.plainRow row count buffer)) ?_
      have lenSame : _ = held.len := UScalar.eq_of_val_eq (grown.trans len.symm)
      exact (ring_.trans (by rw [lenSame])).trans same.symm
  · have lenSame : grown = held.len := UScalar.eq_of_val_eq (is.trans len.symm)
    rw [lenSame]
    change ringBytes law { row.send_buffer with storage := held.storage, len := held.len } =
      ringBytes law { row.send_buffer with storage := held.storage } ++ _
    rw [← same, octets, before]
  · have lenSame : held.len = row.send_buffer.len := UScalar.eq_of_val_eq (by omega)
    have none_ : ¬ count > 0#usize := fun some_ => by
      have : 0 < count.val := some_
      omega
    have is : TcpEffect.plainRow row count held = copied := by
      simp only [TcpEffect.plainRow, TcpEffect.sendOwes, none_, decide_false, Bool.or_false, Bool.false_and,
        TcpEffect.rearmedIf, Bool.false_eq_true, ite_false, copied]
      rw [same, lenSame]
    rw [is]
    exact kept

end TcpLayerTopDataSend
