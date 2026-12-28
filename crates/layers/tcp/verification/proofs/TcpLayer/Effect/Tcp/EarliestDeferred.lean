import FictionetLayerTcp.Groups.Tcp_earliest_near_max_loop
import FictionetLayerTcp.Groups.Tcp_earliest_deferred_loop0

/-! Read the result of `Tcp.earliest_deferred` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.earliest_deferred_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) :
    fictionet_layer_tcp.Tcp.earliest_deferred memoryMemoryInst self =
      ((do
      if (self.clock != self.deferred_at) && (self.owed_len != 0#usize)
      then ok 0#u64
      else
          let i ← lift (self.deferred_mask &&& DEFERRED_ROWS)
          let i1 ← seq.FAR - 1#u64
          let floor ←
            if self.deferred_at < i1
            then self.deferred_at + 1#u64
            else ok i1
          let s ← memoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self.owed
          let count ← memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
            self.rows
          if self.clock != self.deferred_at then
            Tcp.earliest_deferred_loop0 memoryMemoryInst i1 self.rows self.owed
              self.owed_start self.owed_len self.owed_behind self.key self.cookies self.cookie_sent_at
              self.cookie_ack_mtu self.generation self.turn self.prepared self.built
              self.reports_owed self.advice_owed self.too_big self.device_mtu self.micros self.deferred_mask
              self.deferred_at self.text_untimed self.clock self.flows self.sizes true (i != 0#u8) floor
              (self.owed_len < Slice.len s) count seq.FAR 0#usize
          else
            Tcp.earliest_deferred_loop1 memoryMemoryInst i1 self.rows self.owed
              self.owed_start self.owed_len self.owed_behind self.key self.cookies self.cookie_sent_at
              self.cookie_ack_mtu self.generation self.turn self.prepared self.built
              self.reports_owed self.advice_owed self.too_big self.device_mtu self.micros self.deferred_mask
              self.deferred_at self.text_untimed self.clock self.flows self.sizes false (i != 0#u8) floor
              (self.owed_len < Slice.len s) count seq.FAR 0#usize
      ) : Result Std.U64) := by
  unfold fictionet_layer_tcp.Tcp.earliest_deferred
  cases h : (self.clock != self.deferred_at) <;> simp

end TcpEffect
