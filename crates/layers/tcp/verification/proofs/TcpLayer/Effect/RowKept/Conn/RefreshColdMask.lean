import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Conn.RefreshColdMask

/-! # `conn::Conn::refresh_cold_mask` keeps its row (`RowKept`)

A run of `conn.Conn.refresh_cold_mask` on the row `self` answers a row `r` with
`RowKept r self`, read through `conn.Conn.refresh_cold_mask_eq` (`Walk.lean`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

private theorem flag_bit (flag : Bool) : (UScalar.cast_fromBool .U8 flag).bv.getLsbD 2 = false := by
  cases flag <;> rfl

private theorem shifted_bit {flag : Bool} {bits : U8} (shifted : UScalar.cast_fromBool .U8 flag <<< 1#i32 = ok bits) :
    bits.bv.getLsbD 2 = false := by
  cases flag <;> (cases Library.ok_inj shifted; rfl)

theorem «fictionet_layer_tcp.conn.Conn.refresh_cold_mask»
    {B : Type}
    {E : Type}
    {coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)}
    {coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)}
    {coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)}
    {coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)}
    {seat : Seat}
    {self : conn.Conn B E}
    {r : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = ok r) :
    RowKept coreconvertAsMutESliceRunInst seat r self := by
  have storage : r.send_buffer.storage = self.send_buffer.storage := by
    kept_read _root_.fictionet_layer_tcp.conn.Conn.refresh_cold_mask_eq
  rw [_root_.fictionet_layer_tcp.conn.Conn.refresh_cold_mask_eq] at h
  iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, hop, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, enabled, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, agreed, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨state, _⟩, read, h⟩ := Library.bind_ok_inv h
  have listens : state = .Listen → self.incarnation.state = .Listen := by state_by read
  have dials : state = .SynSent → self.incarnation.state = .SynSent := by state_by read
  iterate 4 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, shifted, h⟩ := Library.bind_ok_inv h
  have cold := shifted_bit shifted
  obtain rfl := Library.ok_inj h
  refine ⟨storage, .bits (fun marked => ?_) rfl rfl listens, .same ?_, rfl, .same rfl dials listens
    (opening := .imp dials (by state_by read))
    (lasts := fun _ => .same rfl (.imp dials (by state_by read)))⟩
  rotate_left
  · simp only [plainReads, Prod.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_⟩
    · split at enabled <;> (cases Library.ok_inj enabled; symm; assumption)
    · split at agreed <;> (cases Library.ok_inj agreed; symm; assumption)
    · split at hop <;> (cases Library.ok_inj hop; first | rfl | (symm; assumption))
  simpa [conn.COLD_DEFERRED, conn.COLD_IW, conn.COLD_LIMITED,
    (BitVec.getLsbD_eq_getElem (by decide)).symm.trans cold, flag_bit] using marked

end TcpRowKept
