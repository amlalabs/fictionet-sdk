import FictionetLayerTcp.Groups.user_Conn_readable
import Library
import FictionetLayerTcp.Groups.stream_Tcp_readable
import FictionetLayerTcp.Groups.stream_ready_of

/-! A live name returns the ready runs of its receive ring. An absent or
expired name gives two empty slices. `readable_effect` is the only proof
that unfolds `stream.Tcp.readable`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

inductive ReadableRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) : Slice U8 × Slice U8 → Prop
  | missing (named : stream.Tcp.named mem s slot = ok none) :
      ReadableRun mem s slot ((Std.Array.empty U8).to_slice, (Std.Array.empty U8).to_slice)
  | live {row runs} (named : stream.Tcp.named mem s slot = ok (some row))
      (ready : stream.ready_of mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok runs) :
      ReadableRun mem s slot runs

theorem readable_effect (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (slot : fictionet_interface_streams.tcp.TcpName) (runs : Slice U8 × Slice U8) :
    stream.Tcp.readable mem s slot = ok runs ↔ ReadableRun mem s slot runs := by
  unfold stream.Tcp.readable
  constructor
  · intro run
    obtain ⟨row, lookup, answer⟩ := Library.bind_ok_inv run
    cases row with
    | none =>
      have empty : ((Std.Array.empty U8).to_slice, (Std.Array.empty U8).to_slice) = runs :=
        Library.ok_inj (by simpa only [lift, bind_ok] using answer)
      subst runs
      exact .missing (named := lookup)
    | some row => exact .live (named := lookup) (ready := answer)
  · intro run
    match run with
    | .missing (named := named) =>
      rw [named, bind_ok]
      simp only [lift, bind_ok]
    | .live (named := named) (ready := ready) =>
      rw [named, bind_ok]
      exact ready

end TcpEffect
