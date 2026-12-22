module

public import ByteStreamProofs.Effect.Socket.WayNew
import all FictionetInterfaceByteStream.Groups.socket_Notices
import all FictionetInterfaceByteStream.Groups.socket_State_new

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers

set_option autoImplicit false

namespace SocketEffect

variable {B : Type} {N : Usize}

/-- Fields established by `State.new` when construction succeeds. -/
structure NewStateResult (s : State B N) (buf : Buffers B N)
    (segment backing : Usize) : Prop where
  send_way : NewWayResult s.send buf
  recv_way : NewWayResult s.recv buf
  notices_open : s.notices.failure = none ∧ s.notices.write_reported = false
  notices_live : s.notices.closing = false ∧ s.notices.closed = false
  offset_zero : s.send_offset = 0#usize
  bounds_eq : s.segment = segment ∧ s.backing = backing
  pending_false : s.abort_pending = false ∧ s.invalid_input = false

theorem state_new_some
    (inst : core.convert.AsRef B (Slice U8)) (capacity segment backing : Usize)
    (hcap : capacity ≠ 0#usize) (hseg : segment ≠ 0#usize) (hn : N ≠ 0#usize)
    {buf : Buffers B N}
    (hb : Buffers.new N inst capacity segment backing = ok (some buf)) :
    ∃ s, State.new N inst capacity segment backing = ok (some s) ∧
      NewStateResult s buf segment backing := by
  obtain ⟨w, hw, hwr⟩ := way_new_of_buffers inst capacity segment backing hb
  simp only [State.new, hcap, hseg, hn, decide_false, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, hw, Notices.new, bind_ok]
  refine ⟨_, rfl, ?_⟩
  exact {
    send_way := hwr
    recv_way := hwr
    notices_open := ⟨rfl, rfl⟩
    notices_live := ⟨rfl, rfl⟩
    offset_zero := rfl
    bounds_eq := ⟨rfl, rfl⟩
    pending_false := ⟨rfl, rfl⟩
  }

end SocketEffect
