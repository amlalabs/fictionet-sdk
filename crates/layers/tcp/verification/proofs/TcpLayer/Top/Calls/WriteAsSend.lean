import TcpLayer.Effect.User.SendWrittenUrgent
import TcpLayer.Lemmas.Data.Send.SendRoomWrite
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Top.Calls.RingWrites

/-! # A write is its octets in the free room, and then a SEND that counts them -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv (RingWf ringByteAt)
open TcpLayerTopDataRing (ring_write_spec ringBytes ringSlice ringSlice_length)
open TcpLayerTopFrameSendHeld (SendHeld)

set_option autoImplicit false

namespace TcpTop

variable {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `mid` is the row with the octets in its free room, and not counted yet. -/
theorem write_as_send (law : PoolProofs.Lawful bR bM) (inj : BufferAsRefInjective bR) {row mid : conn.Conn B E}
    {data : Slice U8} {buffer : ring.Ring B} {count : Usize} (wf : RingWf law row.send_buffer)
    (open_ : user.Conn.send_refusal row = ok none) (within : user.Conn.send_past_limit bR bM eR eM row = ok false)
    (written : ring.Ring.write bR bM row.send_buffer data = ok (count, buffer)) (some_ : 0 < count.val)
    (filled : mid = { row with send_buffer := { row.send_buffer with storage := buffer.storage } }) :
    SendHeld law row mid ∧ count.val ≤ data.length ∧
      user.Conn.send_written_urgent bR bM eR eM mid count false = ok (.Ok (), TcpEffect.plainRow row count buffer) ∧
      ∀ len : Usize, len.val = mid.send_buffer.len.val + count.val →
        ringBytes law { mid.send_buffer with len } = ringBytes law mid.send_buffer ++ data.val.take count.val := by
  subst filled
  obtain ⟨_, _, _, _, place, commit⟩ := ring_write_pos_eq_free_runs_commit law inj wf some_ written
  rw [place] at commit
  obtain ⟨_, _, again, wf', size, takes, start, length, bytes, _⟩ := ring_write_spec law row.send_buffer data wf
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (written.symm.trans again)
  have capacity := wf.sized.2.1
  have stored : 0 < (law.view row.send_buffer.storage).length := by rw [wf.stored]; omega
  have copied : (law.view buffer.storage).length = (law.view row.send_buffer.storage).length :=
    wf'.stored.trans (size.trans wf.stored.symm)
  have total : (ringBytes law row.send_buffer).length = row.send_buffer.len.val := ringSlice_length _ _ _ stored
  have byte (k : Nat) (inside : k < row.send_buffer.len.val) :
      ringByteAt law { row.send_buffer with storage := buffer.storage } k = ringByteAt law row.send_buffer k := by
    have here := (TcpLayerTopDataUserHelpers.ringByteAt_eq_of_ringBytes_getElem? law buffer wf' (show k < _ by omega)).1
    have before := (TcpLayerTopDataUserHelpers.ringByteAt_eq_of_ringBytes_getElem? law row.send_buffer wf inside).1
    rw [bytes, List.getElem?_append_left (total ▸ inside)] at here
    unfold ringByteAt
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [start] at here
    exact congrArg (fun octet : U8 => UInt8.ofNat octet.val) (Option.some.inj (here.symm.trans before))
  refine ⟨⟨buffer.storage, rfl, copied, byte⟩, by omega, ?_, fun len is => ?_⟩
  · obtain ⟨room, run, value, _⟩ := Library.ok_of_spec (Usize.sub_spec capacity)
    exact TcpEffect.send_written_urgent_of_run _ _ _ _ (.taken open_ within (TcpEffect.room_eq.trans run)
      (fun over => by have : room.val < count.val := over; omega) commit)
  · have whole : ({ row.send_buffer with storage := buffer.storage, len } : ring.Ring B) = buffer := by
      have lens : len = buffer.len := UScalar.eq_of_val_eq (is.trans length.symm)
      have sizes : buffer.size = row.send_buffer.size := UScalar.eq_of_val_eq size
      show ring.Ring.mk buffer.storage row.send_buffer.size row.send_buffer.start len = buffer
      rw [lens, ← start, ← sizes]
    have held : ringBytes law { row.send_buffer with storage := buffer.storage } = ringBytes law row.send_buffer := by
      have cut := TcpLayerTopDataSendRoom.ringSlice_take (law.view buffer.storage).val buffer.start.val
        row.send_buffer.len.val buffer.len.val (by omega)
      rw [show ringSlice (law.view buffer.storage).val buffer.start.val buffer.len.val = _ from bytes,
        List.take_left' total, start] at cut
      exact cut.symm
    rw [whole, held, bytes]

#print axioms write_as_send

end TcpTop
