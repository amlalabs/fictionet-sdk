import TcpLayer.Effect.Tcp.ChosenOwed
import FictionetLayerTcp.Groups.Tcp_earliest_near_max_loop
import FictionetLayerTcp.Groups.Tcp_earliest_deferred_loop0
import FictionetLayerTcp.Groups.Tcp_earliest_loop

/-! Read the result of `Tcp.earliest` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.earliest_eq
  {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows
  : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M
  Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
  (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) :
    fictionet_layer_tcp.Tcp.earliest memoryMemoryInst self =
      ((do
      if chosenOwed self < self.owed_len
      then ok 0#u64
      else
        if self.deferred_mask != 0#u8
        then Tcp.earliest_deferred memoryMemoryInst self
        else
          let count ←
            memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
              self.rows
          Tcp.earliest_loop memoryMemoryInst self.rows self.owed self.owed_start
            self.owed_len self.owed_behind self.key self.cookies self.cookie_sent_at
            self.cookie_ack_mtu self.generation self.turn self.prepared self.built
            self.reports_owed self.advice_owed self.too_big self.device_mtu self.micros self.deferred_mask
            self.deferred_at self.text_untimed self.clock self.flows self.sizes count seq.FAR 0#usize
      ) : Result Std.U64) := by
  rw [fictionet_layer_tcp.Tcp.earliest, Tcp.chosen_owed_eq, bind_ok]

end TcpEffect
