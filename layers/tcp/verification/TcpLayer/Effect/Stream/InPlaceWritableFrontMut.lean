import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_interface_streamsInPlaceTcpNameStatus_writable_front_mut
import Library

/-! A name with permission to send can expose its nonempty front run.
`in_place_writable_front_mut_effect` is the only proof that unfolds the
translated method. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

inductive WritableFrontRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) :
    Option (Slice U8) → (Option (Slice U8) → Tcp M Bf Rn Rw Ow) → Prop
  | missing {restore} (named : stream.Tcp.named_mut mem s slot = ok (none, restore)) :
      WritableFrontRun mem s slot none (fun _ => restore none)
  | refused {row restore reason}
      (named : stream.Tcp.named_mut mem s slot = ok (some row, restore))
      (send : user.Conn.send_refusal row = ok (some reason)) :
      WritableFrontRun mem s slot none (fun _ => restore (some row))
  | full {row restore free write}
      (named : stream.Tcp.named_mut mem s slot = ok (some row, restore))
      (send : user.Conn.send_refusal row = ok none)
      (run : ring.Ring.free_mut mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer = ok (free, write))
      (empty : core.slice.Slice.is_empty free = ok true) :
      WritableFrontRun mem s slot none (fun _ => restore (some { row with send_buffer := write free }))
  | writable {row restore free write}
      (named : stream.Tcp.named_mut mem s slot = ok (some row, restore))
      (send : user.Conn.send_refusal row = ok none)
      (run : ring.Ring.free_mut mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer = ok (free, write))
      (nonempty : core.slice.Slice.is_empty free = ok false) :
      WritableFrontRun mem s slot (some free) (fun replacement =>
        let written := match replacement with
          | some bytes => bytes
          | _ => free
        restore (some { row with send_buffer := write written }))

theorem in_place_writable_front_mut_effect
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) (front : Option (Slice U8))
    (back : Option (Slice U8) → Tcp M Bf Rn Rw Ow) :
    Tcp.Insts.Fictionet_interface_streamsInPlaceTcpNameStatus.writable_front_mut mem s slot =
      ok (front, back) ↔ WritableFrontRun mem s slot front back := by
  unfold Tcp.Insts.Fictionet_interface_streamsInPlaceTcpNameStatus.writable_front_mut
  constructor
  · intro run
    obtain ⟨⟨row, restore⟩, named, answer⟩ := Library.bind_ok_inv run
    dsimp only at answer
    cases row with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj answer
      exact .missing (named := named)
    | some row =>
      obtain ⟨refusal, send, answer⟩ := Library.bind_ok_inv answer
      cases refusal with
      | some reason =>
        simp only [bind_ok, ↓reduceIte] at answer
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj answer
        exact .refused (named := named) (send := send)
      | none =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at answer
        obtain ⟨⟨free, write⟩, freeRun, answer⟩ := Library.bind_ok_inv answer
        obtain ⟨empty, isEmpty, answer⟩ := Library.bind_ok_inv answer
        cases empty with
        | true =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj answer
          exact .full (named := named) (send := send) (run := freeRun) (empty := isEmpty)
        | false =>
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj answer
          exact .writable (named := named) (send := send) (run := freeRun) (nonempty := isEmpty)
  · intro run
    match run with
    | .missing (named := named) => simp only [named, bind_ok, uncurry_apply_pair]
    | .refused (named := named) (send := send) => simp only [named, send, bind_ok, uncurry_apply_pair, ↓reduceIte]
    | .full (named := named) (send := send) (run := free) (empty := empty) =>
      simp only [named, send, free, empty, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    | .writable (named := named) (send := send) (run := free) (nonempty := nonempty) =>
      simp only [named, send, free, nonempty, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      congr 2

end TcpEffect
