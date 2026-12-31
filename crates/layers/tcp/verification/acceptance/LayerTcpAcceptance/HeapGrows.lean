import LayerTcpAcceptance.HeapStorage
import TcpLayer.Lemmas.Flight.AlikeGrown

/-! # A memory that gives each larger table

`TcpLayerFlight.KeepsUp.sent` is about a memory that gives what is asked of it. `heapMem` does. -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace TcpLayerAcceptance

theorem heap_gives_more : TcpLayerFlight.GivesMore heap_laws := fun rows runs => by
  refine ⟨_, rows, rfl, ?_⟩
  rw [← Library.ok_inj ((TcpLayerTopInv.runsLaw heap_laws).as_ref _), Slice.length, Slice.from_val, List.length_replicate]

end TcpLayerAcceptance
