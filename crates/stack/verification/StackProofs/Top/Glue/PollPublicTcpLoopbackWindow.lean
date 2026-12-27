import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoClientQueue
import TcpLayer.Effect.Output.WindowField
import TcpLayer.Effect.Conn.UpdateStep

/-! # The window a loopback endpoint advertises

An endpoint with 8192 octets of receive buffer keeps the right edge it has advertised while its
applications' room grows by less than a full update step. The next segment then advertises the
distance that is left to this edge, whether octets wait in the buffer or not. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

theorem loopback_window_val (window : U16) : (UScalar.cast .U64 window : U64).val = window.val := by
  rw [UScalar.cast_val_eq]
  have small := window.hBounds
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (by decide))

/-- Without window scaling the field is the window. -/
theorem loopback_window_shift_left (window : U16) (shift : U8) (unscaled : shift = 0#u8) :
    core.convert.num.FromU64U16.from window <<< shift = ok (UScalar.cast .U64 window) := by
  subst unscaled
  change ((UScalar.cast .U64 window : U64) <<< (0#u8 : U8)) = _
  obtain ⟨word, run, val, _⟩ := Library.ok_of_spec (U64.ShiftLeft_spec (UScalar.cast .U64 window) 0#u8 (by decide))
  have same : word = UScalar.cast .U64 window := UScalar.eq_of_val_eq (by
    rw [val, show ((0#u8 : U8).val : Nat) = 0 from rfl, Nat.shiftLeft_zero]
    apply Nat.mod_eq_of_lt
    rw [loopback_window_val, U64.size, U64.numBits]
    exact Nat.lt_trans window.hBounds (by decide))
  rwa [same] at run

/-- The window offered with `unread` octets in the buffer and `window` octets left to the edge. -/
theorem loopback_receive_window_kept (row : LoopbackTcpRow) (window : U16) (unread : Usize)
    (recvCap : row.recv_buffer.storage.val.length = 8192) (recvLen : row.recv_buffer.len = unread)
    (recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + window.val)
    (sendMss : row.incarnation.agreed.send_mss = 1460#u64)
    (fits : unread.val ≤ 8192) (small : 8192 - unread.val < window.val + 1460) :
    conn.Conn.window_offered bRef bMut eRef eMut row = ok (UScalar.cast .U64 window) := by
  have wide := loopback_window_val window
  have narrow : window.val < 65536 := window.hBounds
  have read : bRef.as_ref row.recv_buffer.storage = ok row.recv_buffer.storage.slice := rfl
  have cap : row.recv_buffer.storage.slice.len = 8192#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact recvCap)
  have kept : conn.Conn.receive_window bRef bMut eRef eMut row = ok (UScalar.cast .U64 window) := by
    rw [conn.Conn.receive_window_eq, TcpEffect.sub0_eq]
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    rw [Library.u64_saturating_sub_val, recvEdge, wide]
    omega
  obtain ⟨room, sub, roomVal⟩ := Library.ok_of_spec (Usize.sub_spec (x := 8192#usize) (y := unread) fits)
  have roomNat : room.val = 8192 - unread.val := by have := roomVal.1; change room.val = 8192 - unread.val at this; exact this
  have roomRun : conn.Conn.room bRef bMut eRef eMut row = ok (UScalar.cast .U64 room) := by
    rw [conn.Conn.room_eq]
    have ringRoom : ring.Ring.room bRef bMut row.recv_buffer = ok room := by
      unfold ring.Ring.room
      rw [read, Std.bind_ok, cap, recvLen]
      exact sub
    simp only [ringRoom, Std.bind_ok]
  have roomWide : (UScalar.cast .U64 room : U64).val = 8192 - unread.val := by
    rw [UScalar.cast_val_eq, roomNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
  rw [conn.Conn.window_offered_eq, kept, Std.bind_ok, roomRun, Std.bind_ok]
  by_cases same : UScalar.cast .U64 room = (UScalar.cast .U64 window : U64)
  · rw [ite_eq_left same]
  rw [ite_eq_right same]
  have division : core.num.Usize.div_ceil 8192#usize 2#usize = ok 4096#usize := by
    obtain ⟨half, run, val⟩ := Library.ok_of_spec (core.num.Usize.div_ceil.spec 8192#usize 2#usize (by decide))
    have val4096 : (8192 : Nat) ⌈/⌉ 2 = 4096 := by decide
    rwa [show half = 4096#usize from UScalar.eq_of_val_eq (val.trans val4096)] at run
  have step : conn.Conn.update_step bRef bMut eRef eMut row = ok 1460#u64 := by
    rw [conn.Conn.update_step_eq, TcpEffect.capacity_eq read, Std.bind_ok, cap, division, Std.bind_ok]
    have castHalf : (lift (UScalar.cast .U64 4096#usize) : Result U64) = ok 4096#u64 := by
      have eq : UScalar.cast .U64 4096#usize = 4096#u64 :=
        UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
      rw [eq]
      rfl
    rw [castHalf, Std.bind_ok, sendMss, TcpEffect.min64_eq]
    rfl
  obtain ⟨bound, boundRun, boundVal⟩ := Library.ok_of_spec
    (U64.add_spec (x := UScalar.cast .U64 window) (y := 1460#u64) (by rw [wide, U64.max_eq]; change window.val + 1460 ≤ _; omega))
  have below : ¬ (UScalar.cast .U64 room : U64) ≥ bound := by
    change ¬ bound.val ≤ (UScalar.cast .U64 room : U64).val
    rw [roomWide, boundVal, wide]
    change ¬ window.val + 1460 ≤ 8192 - unread.val
    omega
  rw [step, Std.bind_ok, boundRun, Std.bind_ok, ite_eq_right below]

/-- The window field of a segment sent without window scaling. -/
theorem loopback_receive_window_field (row : LoopbackTcpRow) (flags : U8) (window : U16) (unread : Usize)
    (recvCap : row.recv_buffer.storage.val.length = 8192) (recvLen : row.recv_buffer.len = unread)
    (recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + window.val)
    (sendMss : row.incarnation.agreed.send_mss = 1460#u64)
    (shift : row.incarnation.agreed.receive_shift = 0#u8) (notSyn : flags &&& arrive.SYN = 0#u8)
    (fits : unread.val ≤ 8192) (small : 8192 - unread.val < window.val + 1460) :
    output.Conn.window_field bRef bMut eRef eMut row flags = ok window := by
  have wide := loopback_window_val window
  have narrow : window.val < 65536 := window.hBounds
  have back : UScalar.cast .U16 (UScalar.cast .U64 window : U64) = window := UScalar.eq_of_val_eq (by
    rw [UScalar.cast_val_eq, wide]
    exact Nat.mod_eq_of_lt narrow)
  have scale : ((UScalar.cast .U64 window : U64) >>> (0#u8 : U8)) = ok (UScalar.cast .U64 window) := by
    obtain ⟨v, run, val, _⟩ := Library.ok_of_spec (U64.ShiftRight_spec (UScalar.cast .U64 window) 0#u8 (by decide))
    rwa [show v = UScalar.cast .U64 window from UScalar.eq_of_val_eq (by simpa using val)] at run
  have clamp : seq.min64 (UScalar.cast .U64 window) 65535#u64 = ok (UScalar.cast .U64 window) := by
    rw [TcpEffect.min64_eq]
    congr 1
    have : (UScalar.cast .U64 window : U64).val ≤ (65535#u64 : U64).val := by
      rw [wide]; change window.val ≤ 65535; omega
    unfold TcpEffect.lesser
    split
    · rfl
    · rename_i large
      exact UScalar.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_not_lt large) this)
  have noRound : TcpEffect.tryRoundedWindow bRef bMut eRef eMut row (UScalar.cast .U64 window) = ok none := by
    simp only [TcpEffect.tryRoundedWindow, shift, ↓reduceIte]
  have run := (TcpEffect.window_field_effect bRef bMut eRef eMut row flags _).2
    (.scaled notSyn (loopback_receive_window_kept row window unread recvCap recvLen recvEdge sendMss fits small)
      (by rw [shift]; exact scale) clamp noRound)
  change output.Conn.window_field bRef bMut eRef eMut row flags =
    ok (UScalar.cast .U16 (UScalar.cast .U64 window : U64)) at run
  rwa [back] at run

#print axioms loopback_window_shift_left
#print axioms loopback_receive_window_kept
#print axioms loopback_receive_window_field

end StackGlue.Poll
