import NetProofs.Lemmas.Calls.HeapMemory
import NetProofs.Top.Calls.SetOf

/-! # `owned_on`: the socket set of a new network on a heap

The one place its body is opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept (Event Keeps Owns)
open StackTop.SocketLayout (Valid Fits)
open SameVec (thenOk)

set_option autoImplicit false

namespace NetCalls

universe u

variable {A : Type} {H : Type u} {heap : fictionet_net.iface.heap.Heap H A} {log : H → List Event}

/-- `owned_on` always answers: the layout's refusal, before it asks the heap; `Allocation` when the heap refused, as it
had less than the memory takes, and all is given back; and on new memory, the set `set_of` makes, or `Refused` when the rows cannot be numbered. -/
theorem owned_on_cases (keeps : Keeps heap log) (acquire : Bool) (cfg : sockets.layout.SocketConfig)
    (keys : fictionet_net.iface.build.SetKeys) (start : H) :
    (¬ Valid cfg ∧ fictionet_net.iface.owned.owned_on acquire heap start cfg keys =
        ok (.Err (.Layout .InvalidConfig), start)) ∨
      (Valid cfg ∧ ¬ Fits cfg ∧ fictionet_net.iface.owned.owned_on acquire heap start cfg keys =
        ok (.Err (.Layout .Overflow), start)) ∨
      (Valid cfg ∧ Fits cfg ∧ ∃ flights : Usize, flights.val = 2 * (cfg.tcp.send_bytes.val / 17 + 2) ∧ ∃ h,
        (GaveUp heap log start h (memoryCost A cfg flights) ∧
            fictionet_net.iface.owned.owned_on acquire heap start cfg keys = ok (.Err .Allocation, h)) ∨
        ∃ memory, FreshMemory cfg memory ∧ Holding heap log start h (memoryCost A cfg flights) memory (Owns memory) ∧
          ((¬ Numbered cfg ∧ fictionet_net.iface.owned.owned_on acquire heap start cfg keys = ok (.Err .Refused, h)) ∨
            (Numbered cfg ∧ ∃ set,
              fictionet_net.iface.build.set_of
                (fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryBlockTcpEntryABlockU8ABlockRunABlockConnBlockU8ABlockRunAABlockOwedA A)
                (fictionet_net.iface.owned.OwnedUdp.Insts.Fictionet_stackSocketsUdpMemoryBlockUdpEntryABlockMetaABlockU8ABlockSocketBlockMetaABlockU8AAAddressesArrayU324ArrayU1284
                  A acquire) cfg memory keys = ok (some set) ∧
              fictionet_net.iface.owned.owned_on acquire heap start cfg keys = ok (.Ok set, h)))) := by
  obtain ⟨answer, layout, meaning⟩ := StackTop.SocketLayout.socket_layout_spec cfg
  unfold fictionet_net.iface.owned.owned_on
  rcases answer with need | why
  swap
  · cases why with
    | InvalidConfig => exact .inl ⟨meaning, thenOk layout rfl⟩
    | Overflow => exact .inr (.inl ⟨meaning.1, meaning.2, thenOk layout rfl⟩)
  obtain ⟨valid, fits, _, tcp, _, _, _, _, udp, _, _⟩ := meaning
  obtain ⟨flights, count, gives⟩ := set_memory_gives keeps acquire tcp udp start
  refine .inr (.inr ⟨valid, fits, flights, count, ?_⟩)
  rcases gives with ⟨memory, h, run, fresh, held⟩ | ⟨h, run, gaveUp⟩
  swap
  · exact ⟨h, .inl ⟨gaveUp, thenOk layout (thenOk run rfl)⟩⟩
  refine ⟨h, .inr ⟨memory, fresh, held, ?_⟩⟩
  obtain ⟨made, setRun, some_made⟩ := set_of_answers A acquire fresh fits keys
  cases made with
  | none =>
    exact .inl ⟨fun numbered => by simpa using some_made.mpr ⟨valid, numbered⟩,
      thenOk layout (thenOk run (thenOk setRun rfl))⟩
  | some set =>
    exact .inr ⟨(some_made.mp rfl).2, set, setRun, thenOk layout (thenOk run (thenOk setRun rfl))⟩

end NetCalls
