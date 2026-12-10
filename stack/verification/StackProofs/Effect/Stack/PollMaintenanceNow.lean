import FictionetStack.Groups.Stack_poll_maintenance_now

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

theorem poll_maintenance_now_eq (self : Stack) :
    Stack.poll_maintenance_now self = (
  do
    let i ←
      fictionet_layer_ip.reasm.Reassembly.wake
        IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
        self.ip.reasm
    let i1 ←
      if i <= self.last_now
      then
        fictionet_layer_ip.Ip.expire
          IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU840940ArrayMessage2ArrayU83000ArrayPathMtu461ArrayPmtu661
          self.ip self.last_now
      else ok self.ip
    let self1 ←
      if (self.link.owed_up_len > 0#usize) || (self.last_now >= self.link.due)
      then Stack.drain_link_up { self with ip := i1 }
      else ok { self with ip := i1 }
    let (_, self2) ← Stack.sync6 self1
    ok self2) := by
  rfl

end StackEffect
