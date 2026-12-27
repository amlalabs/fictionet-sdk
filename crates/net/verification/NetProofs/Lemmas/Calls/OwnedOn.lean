import NetProofs.Lemmas.Calls.HeapMemory
import NetProofs.Top.Calls.SetOf

/-! # `owned_on`: the socket set of a new network on the heap

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackTop.SocketLayout (Valid Fits)
open SameVec (thenOk)

set_option autoImplicit false

namespace NetCalls

/-- `owned_on` always answers: the layout's refusal; `Refused` when the allocator does not give the memory or the
rows cannot be numbered; otherwise the set `set_of` makes on new memory. -/
theorem owned_on_cases (acquire : Bool) (cfg : sockets.layout.SocketConfig)
    (keys : fictionet_net.iface.build.SetKeys) :
    (¬ Valid cfg ∧ fictionet_net.iface.owned.owned_on acquire cfg keys = ok (.Err (.Layout .InvalidConfig))) ∨
      (Valid cfg ∧ ¬ Fits cfg ∧ fictionet_net.iface.owned.owned_on acquire cfg keys = ok (.Err (.Layout .Overflow))) ∨
      (Valid cfg ∧ Fits cfg ∧ ¬ (MemoryGiven cfg ∧ Numbered cfg) ∧
        fictionet_net.iface.owned.owned_on acquire cfg keys = ok (.Err .Refused)) ∨
      (Valid cfg ∧ Fits cfg ∧ MemoryGiven cfg ∧ Numbered cfg ∧ ∃ memory set, FreshMemory cfg memory ∧
        fictionet_net.iface.build.set_of
          fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryVecTcpEntryVecU8VecRunVecConnVecU8VecRunVecOwed
          (fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_stackSocketsUdpMemoryVecUdpEntryVecMetaVecU8VecSocketVecMetaVecU8AddressesArrayU324ArrayU1284
            acquire) cfg memory keys = ok (some set) ∧
        fictionet_net.iface.owned.owned_on acquire cfg keys = ok (.Ok set)) := by
  obtain ⟨answer, layout, meaning⟩ := StackTop.SocketLayout.socket_layout_spec cfg
  unfold fictionet_net.iface.owned.owned_on
  rcases answer with need | why
  swap
  · cases why with
    | InvalidConfig => exact .inl ⟨meaning, thenOk layout rfl⟩
    | Overflow => exact .inr (.inl ⟨meaning.1, meaning.2, thenOk layout rfl⟩)
  obtain ⟨valid, fits, _, tcp, _, _, _, _, udp, _, _⟩ := meaning
  refine .inr (.inr ?_)
  obtain ⟨memory, fresh, ⟨given, run⟩ | ⟨refused, run⟩⟩ := set_memory_gives acquire tcp udp
  swap
  · exact .inl ⟨valid, fits, fun both => refused both.1, thenOk layout (thenOk run rfl)⟩
  obtain ⟨made, setRun, some_made⟩ := set_of_answers acquire fresh fits keys
  cases made with
  | none =>
    refine .inl ⟨valid, fits, fun both => ?_, thenOk layout (thenOk run (thenOk setRun rfl))⟩
    simpa using some_made.mpr ⟨valid, both.2⟩
  | some set =>
    exact .inr ⟨valid, fits, given, (some_made.mp rfl).2, memory, set, fresh, setRun,
      thenOk layout (thenOk run (thenOk setRun rfl))⟩

end NetCalls
