import StackProofs.Lemmas.VecTcpRows
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeArenas
import TcpLayer.Top.Calls.EmptyRing

/-! # The memory of a row of the loopback runs

Every opened row of these runs sends and receives through a ring of 8192 octets on a buffer of the same length,
and has room for 8 early runs. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open StackEffect.StorageSliceVec
open SameVec (vec_view)
open TcpLayerTopInv (RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The ring and its buffer have 8192 octets. -/
structure LoopbackRing (r : ring.Ring (alloc.vec.Vec U8)) : Prop where
  size : r.size = 8192#usize
  stored : r.storage.val.length = 8192

/-- No early run is held, and there is room for 8. -/
structure LoopbackRuns (runs : assemble.Runs (alloc.vec.Vec assemble.Run)) : Prop where
  empty : runs.len = 0#usize
  stored : runs.rows.val.length = 8

namespace LoopbackRing

variable {r r' : ring.Ring (alloc.vec.Vec U8)}

/-- The ring that an open lays on a buffer of these runs. -/
theorem empty {memory : alloc.vec.Vec U8} (stored : memory = loopbackTcpBuf) :
    LoopbackRing (TcpTop.emptyRing (bufLaw vecTcpStorageLaws) memory) where
  size := by rw [TcpTop.emptyRing, vec_view, stored]; exact UScalar.eq_of_val_eq ((Slice.len_val _).trans loopback_tcp_buf_len)
  stored := by rw [TcpTop.emptyRing, stored]; exact loopback_tcp_buf_len

/-- A well-formed ring of the same size. -/
theorem of_size (full : LoopbackRing r) (wf : RingWf (bufLaw vecTcpStorageLaws) r') (size : r'.size.val = r.size.val) :
    LoopbackRing r' where
  size := (UScalar.eq_of_val_eq size).trans full.size
  stored := by
    have stored := TcpTop.ring_memory wf
    rw [vec_view, size, full.size] at stored
    exact stored

section
variable (full : LoopbackRing r)
include full

/-- Its octets may lie elsewhere in it. -/
theorem moved {start len : Usize} : LoopbackRing { r with start, len } := ⟨full.size, full.stored⟩

theorem view : ((bufLaw vecTcpStorageLaws).view r.storage).length = 8192 := by
  rw [vec_view]; exact full.stored

theorem wf (start : r.start = 0#usize) (len : r.len.val ≤ 8192) : RingWf (bufLaw vecTcpStorageLaws) r :=
  TcpTop.ring_wf (by rw [full.view, full.size]; rfl) (by rw [full.size]; scalar_tac) start (by rw [full.size]; exact len)

theorem reset : ring.Ring.reset vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
    vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst r = ok { r with start := 0#usize, len := 0#usize } := by
  have len : Slice.len ((bufLaw vecTcpStorageLaws).view r.storage) = r.size :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, full.view, full.size]; rfl)
  rw [TcpTop.reset_ring (bufLaw vecTcpStorageLaws), TcpTop.emptyRing, len]

variable {bR : core.convert.AsRef (alloc.vec.Vec U8) (Slice U8)} {bM : core.convert.AsMut (alloc.vec.Vec U8) (Slice U8)}

theorem capacity : ring.Ring.capacity bR bM r = ok 8192#usize := congrArg ok full.size

theorem room {free : Usize} (left : free.val = 8192 - r.len.val) (len : r.len.val ≤ 8192) :
    ring.Ring.room bR bM r = ok free :=
  TcpTop.ring_room (by rw [full.size]; exact len) (by rw [full.size]; exact left)

theorem room_empty (empty : r.len = 0#usize) : ring.Ring.room bR bM r = ok 8192#usize :=
  full.room (by rw [empty]; rfl) (by rw [empty]; decide)

end

end LoopbackRing

end StackGlue.Poll
