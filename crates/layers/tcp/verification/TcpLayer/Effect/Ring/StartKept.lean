import TcpLayer.Effect.Ring.CopyIntoFree
import TcpLayer.Effect.Ring.Extend
import TcpLayer.Effect.Ring.Write
import TcpLayer.Effect.Ring.WriteAt

/-! # Text that comes into a ring leaves its start -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {before after : ring.Ring B} {data : Slice U8}

theorem write_at_start {offset : Usize} (run : ring.Ring.write_at iR iM before offset data = ok after) :
    after.start.val = before.start.val := by
  cases (write_at_effect iR iM before offset data after).mp run <;> rfl

theorem copy_into_free_start {sum sum' : fictionet_codec.checksum.Internet}
    (run : ring.Ring.copy_into_free iR iM before sum data = ok (after, sum')) :
    after.start.val = before.start.val := by
  cases (copy_into_free_effect iR iM before sum data _).mp run <;> rfl

theorem write_start {taken : Usize} (run : ring.Ring.write iR iM before data = ok (taken, after)) :
    after.start.val = before.start.val := by
  cases (write_effect iR iM before data _).mp run <;> rfl

theorem extend_start {count : Usize} (run : ring.Ring.extend iR iM before count = ok after) :
    after.start.val = before.start.val := by
  rw [extend_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  rfl

end TcpEffect
