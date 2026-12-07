import FictionetLayerTcp.Groups.Tcp_take_negative_advice_loop

/-! Read the result of `Tcp.take_negative_advice` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.take_negative_advice_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) :
    fictionet_layer_tcp.Tcp.take_negative_advice memoryMemoryInst self =
      ((do
      let count ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
          self.rows
      let (o, t, b) ←
        Tcp.take_negative_advice_loop memoryMemoryInst self.rows self.advice_owed
          count 0#usize
      ok (o, { self with rows := t, advice_owed := b })
      ) : Result ((Option (fictionet_interface_datagrams.Query fictionet_core.addresses.Address)) × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect
