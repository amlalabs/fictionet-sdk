import LayerTcpAcceptance.Segments
import TcpLayer.Effect.Tcp.OwedAt

/-! # The reply the example host sends next -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

namespace TcpLayerAcceptance

/-- No reply was deferred, so the first is chosen. -/
theorem testHost_chosen : Tcp.chosen_owed testMem testHost = ok 0#usize := by
  rw [TcpEffect.Tcp.chosen_owed_eq,
    TcpEffect.chosenOwed_first (UScalar.eq_of_val_eq (by rw [UScalar.val_and]; simp [testHost]))]

theorem testHost_reply : Tcp.owed_at testMem testHost 0#usize = ok owedRst := by
  obtain ⟨reply, run, here⟩ := TcpEffect.Tcp.owed_at_spec (mem := testMem) (lw := lawfulOwed) (s := testHost)
    (nth := 0#usize)
    ⟨by simp [testHost, lawfulOwed, sl1], by simp [testHost, lawfulOwed, sl1]⟩ (by simp [testHost])
  rw [run, show reply = owedRst by
    simpa [TcpLayerTopInv.owedAt, TcpLayerTopInv.ringAt, testHost, lawfulOwed, sl1] using here.symm]

end TcpLayerAcceptance
