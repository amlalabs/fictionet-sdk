import FictionetStack.Groups.upper_Transports

/-! The translated transport adapter combines its component notices.
`too_big_taken_eq` is its defining result proof. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect.Transports

theorem too_big_taken_eq
  {TM : Type _} {UM : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _}
  {Clause0_Rows : Type _} {Clause0_Owed : Type _} {Clause1_Meta : Type _}
  {Clause1_Payload : Type _} {Clause1_Rows : Type _} {Clause1_Addresses :
  Type _} (fictionet_layer_tcpmemoryMemoryInst :
  fictionet_layer_tcp.memory.Memory TM Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed) (fictionet_layer_udpmemoryMemoryInst :
  fictionet_layer_udp.memory.Memory UM Clause1_Meta Clause1_Payload
  Clause1_Rows Clause1_Addresses)
  (self : upper.Transports TM UM Clause0_Buffer Clause0_Runs Clause0_Rows
  Clause0_Owed Clause1_Meta Clause1_Payload Clause1_Rows Clause1_Addresses) :
    upper.Transports.Insts.Fictionet_stackUpper.too_big_taken fictionet_layer_tcpmemoryMemoryInst fictionet_layer_udpmemoryMemoryInst self =
  (do
      let (tcp, t) ←
        fictionet_layer_tcp.Tcp.take_too_big fictionet_layer_tcpmemoryMemoryInst
          self.tcp
      let (udp, o) := core.option.Option.take self.too_big
      match tcp with
      | none => ok (udp, { self with tcp := t, too_big := o })
      | some _ => ok (tcp, { self with tcp := t, too_big := o })) := by
  rfl

end StackEffect.Transports
