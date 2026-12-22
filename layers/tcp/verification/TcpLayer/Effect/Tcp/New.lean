import FictionetLayerTcp.Groups.memory_Config
import FictionetLayerTcp.Groups.Tcp_new

/-! # `Tcp::new`, the one place proofs read it

A host for `config` on the arenas `arenas`, the key of its ISNs `key`;
`None` when an arena is smaller than `layout(config)` says, or the owed
arena has no place (a host that can hold no reset could take no segment).

`Tcp.new_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.Tcp.new`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::new` as the translation writes it. -/
theorem Tcp.new_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (config : memory.Config)
  (arenas : memory.Arenas M Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (key : Array Std.U8 32#usize) :
    fictionet_layer_tcp.Tcp.new memoryMemoryInst config arenas key =
      ((do
      let i ← memory.MAX_HALF
      if (config.receive_bytes > i) || (config.send_bytes > i)
      then ok none
      else
        let need ← memory.layout config
        let i1 ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
            arenas.rows
        if i1 < need.rows
        then ok none
        else
          let s ←
            memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref
              arenas.owed
          let owed := Slice.len s
          if ((owed < need.owed) || (owed = 0#usize)) || (owed > i)
          then ok none
          else
            let b ←
              memory.buffers_fit
                memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
                arenas.rows need
            if b
            then
              let t ←
                memory.reset_rows
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                  memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
                  arenas.rows
              let a := Array.repeat 4#usize FLOW_NONE
              let a1 := Array.repeat 256#usize a
              ok (some
                {
                  rows := t,
                  owed := arenas.owed,
                  owed_start := 0#usize,
                  owed_len := 0#usize,
                  key,
                  cookies := none,
                  cookie_sent_at := none,
                  cookie_ack_mtu := 0#u32,
                  generation := 0#u64,
                  turn := 0#usize,
                  prepared := Prepared.Nothing,
                  built := output.Built.NONE,
                  reports_owed := false,
                  advice_owed := false,
                  too_big := none,
                  device_mtu := 0#u32,
                  deferred_mask := 0#u8,
                  deferred_at := seq.FAR,
                  clock := 0#u64,
                  flows := a1
                })
            else ok none
      ) : Result (Option (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
