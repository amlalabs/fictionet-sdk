import TcpLayer.Lemmas.Handshake.Icmp.Specs.Reading

/-! # The wire trace after a size-refusal path reduction

`ValidTraceUntimed` over a connection's events after `.pathMtuReduced t limit`
is appended with no ICMP entry before it.
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- A size-refusal path reduction, logged with no ICMP entry before it, leaves the
prior packets, clocks and ACK count intact. -/
theorem validTraceUntimed_snoc_size_reduction {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {tr : List (Entry M)} (t limit : Nat)
    (before : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr))
    (time : ∀ ev ∈ proj tr, ev.time ≤ t)
    (next : EventOk net (cfgOf secret) a (proj tr, .pathMtuReduced t limit)) :
    ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ [.wire (.pathMtuReduced t limit)])) := by
  let p := proj tr
  let reduction : Event := .pathMtuReduced t limit
  change ValidTraceUntimed cfgOf secret net tolPpm a p at before
  have projection : proj (tr ++ [.wire reduction]) = p ++ [reduction] := by
    unfold proj p
    rw [List.filterMap_append]
    rfl
  change ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.wire reduction]))
  rw [projection]
  have rx : rxs (p ++ [reduction]) = rxs p := by
    simp [rxs, List.filterMap_append, reduction, Event.rx?]
  have tx : txs (p ++ [reduction]) = txs p := by
    simp [txs, List.filterMap_append, reduction, Event.tx?]
  have send : sndState a (p ++ [reduction]) = sndState a p := by
    unfold sndState
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
    rfl
  have acks : acksSpent a (p ++ [reduction]) = acksSpent a p := by
    unfold acksSpent
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.filter_append]
    simp [reduction]
  obtain ⟨ports, minMms, maxMms, window, minPath, maxPath, times, stamps, isn, ackCount, events⟩ := before
  refine ⟨?_, minMms, maxMms, ?_, minPath, maxPath, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at ports ⊢
    rw [List.filterMap_append]
    simpa [reduction] using ports
  · rw [send]
    exact window
  · exact TcpLayerTopHandshakeReclaim.timesOk_snoc p reduction times time
  · rw [tx, show bytesSent (p ++ [reduction]) = bytesSent p by unfold bytesSent; rw [tx]]
    exact stamps
  · unfold ourSyns at isn ⊢
    rwa [tx]
  · refine ⟨fun n => ?_, fun pe member => ?_⟩
    · by_cases earlier : n ≤ p.length
      · rw [List.take_append_of_le_length earlier]
        exact ackCount.1 n
      · have through : (p ++ [reduction]).length ≤ n := by
          simp only [List.length_append, List.length_singleton]
          omega
        rw [List.take_of_length_le through, acks, rx]
        simpa only [List.take_length] using ackCount.1 p.length
    · rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at member
      rcases member with member | rfl
      · exact ackCount.2 pe member
      · trivial
  · intro pe member
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact events pe member
    · exact next

end TcpLayerSizeRefusal
