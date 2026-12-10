import IpWork.AddrsValid
import IpWork.Loops.Build0
import IpWork.Loops.Build1
import IpWork.Loops.Build2
import IpWork.Loops.Build3

/-! # Composing the initialization work

Validation has its own bound. The four build loops use the supplied uniform
round costs, while initialization and configuration refresh use the supplied
call bounds. The resulting certificate is conditional on these leaf bounds. -/

open Aeneas Aeneas.Std Result Counted

namespace fictionet_layer_ip.Counted

counted_work Ip.build
  (newCost refreshCost R0 R1 R2 R3 : Nat)
  (newWork : Bounded (Ip.new memoryMemoryInst config limits arenas) newCost)
  (refreshWork : ∀ ip, Bounded (Ip.configured memoryMemoryInst ip) refreshCost)
  (round0 : ∀ h x, Bounded (Host.add4 memoryMemoryInst h x) R0)
  (round1 : ∀ h x, Bounded (Host.add6 memoryMemoryInst h x) R1)
  (round2 : ∀ h x, Bounded (Host.join_group4 memoryMemoryInst h x) R2)
  (round3 : ∀ h x, Bounded (Host.join_group6 memoryMemoryInst h x) R3)

end fictionet_layer_ip.Counted
