import FictionetLayerTcp.Groups.stream_Tcp_send_room
import Library

/-! A live name exposes the free runs of its send ring and can put the
written slices back in that ring. `send_room_effect` is the only proof
that unfolds `stream.Tcp.send_room`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

inductive SendRoomRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) :
    Option (Slice U8 × Slice U8) → (Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow) → Prop
  | missing {restore} (named : stream.Tcp.named_mut mem s slot = ok (none, restore)) :
      SendRoomRun mem s slot none (fun _ => restore none)
  | live {row restore runs write}
      (named : stream.Tcp.named_mut mem s slot = ok (some row, restore))
      (free : ring.Ring.free_runs_mut mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer = ok (runs, write)) :
      SendRoomRun mem s slot runs (fun replacement =>
        restore (some { row with send_buffer := write replacement }))

theorem send_room_effect (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) (runs : Option (Slice U8 × Slice U8))
    (back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow) :
    stream.Tcp.send_room mem s slot = ok (runs, back) ↔ SendRoomRun mem s slot runs back := by
  unfold stream.Tcp.send_room
  constructor
  · intro run
    obtain ⟨⟨row, restore⟩, named, answer⟩ := Library.bind_ok_inv run
    dsimp only at answer
    cases row with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj answer
      exact .missing (named := named)
    | some row =>
      obtain ⟨⟨runs, write⟩, free, final⟩ := Library.bind_ok_inv answer
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj final
      exact .live (named := named) (free := free)
  · intro run
    match run with
    | .missing (named := named) =>
      rw [named, bind_ok]
      rfl
    | .live (named := named) (free := free) =>
      simp only [named, bind_ok, uncurry_apply_pair, free]

end TcpEffect
