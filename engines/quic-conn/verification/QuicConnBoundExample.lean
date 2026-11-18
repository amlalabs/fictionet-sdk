import QuicConnWork

/-!
# The bound's limits admit ordinary traffic

A server connection fresh from `initial` processes a client Initial packet
carrying a PING: none of the `ReceiveFull` limits refuses it, the packet is
`Routable` (including its frame-size premise), and the resulting state is
reachable, so `reachable_bounded` applies to it. The limits are refusal
points, not a refusal of everything.
-/

namespace QuicConnSpec

open QuicSpec

private def exampleConfig : Local :=
  { maxIdleTimeout := 10000, maxAckDelay := 25, activeIdLimit := 2,
    protocols := [[104, 51]], largeConfidentiality := false, smallPackets := false }

private def exampleAddress : Address := ⟨[127, 0, 0, 1], 443⟩

private def exampleServer : Machine :=
  initial .server .aes128Gcm exampleConfig [1] (List.replicate 8 0) [] [] exampleAddress false

private def examplePacket : Packet :=
  { source := exampleAddress, space := .initial, number := 0, bits := 8,
    truncated := 0, bytes := 1200, datagramBytes := 1200, version := 1,
    destinationId := List.replicate 8 0, leadId := List.replicate 8 0,
    sourceId := some [], token := [], generation := 0, fixedBit := true,
    reservedZero := true, authenticated := true, frames := [.ping] }

theorem example_valid : LocalValid exampleConfig := by
  simp [LocalValid, KnownVersion, exampleConfig]

theorem example_routable : Routable exampleServer examplePacket := by
  simp [Routable, exampleServer, examplePacket, initial, PacketVersionAllowed, exampleConfig,
    AcceptsDestination, DecodeNumber, Expected, SerialArithmetic.Quic.appendixCandidate,
    SerialArithmetic.Quic.window, SerialArithmetic.Quic.quicLimit, FrameCost]

theorem example_room : ¬ ReceiveFull exampleServer examplePacket := by
  intro full
  rcases full with ecn | ⟨n, _, owed⟩ | ⟨_, _, flight⟩ | ⟨carries, _⟩ | responses | ⟨unknown, _⟩
  · simp [EcnFull, examplePacket] at ecn
  · exact owed (by simp [exampleServer, initial])
  · simp [exampleServer, initial, exampleConfig] at flight
  · simp [CarriesStreamFrame, examplePacket] at carries
  · simp [exampleServer, initial, exampleConfig, ChallengeFrames, examplePacket] at responses
  · exact unknown (.inl (by simp [exampleServer, initial, examplePacket]))

/-- A concrete processed packet from a reachable state, within every limit. -/
theorem example_receive : ∃ out t, Step exampleServer (.packet examplePacket) out t ∧
    Reachable t ∧ Bounded t := by
  have start : Reachable exampleServer :=
    .start example_valid (by simp [InitialChoice]) (fun h => by cases h)
  have frames : Frames (applyGeneration exampleServer examplePacket) examplePacket
      examplePacket.frames (.ok [] (applyGeneration exampleServer examplePacket)) := by
    have live : Live (applyGeneration exampleServer examplePacket).phase := by
      simp [applyGeneration, exampleServer, examplePacket, initial, Live]
    exact .cons live .ping .nil
  have step : Step exampleServer (.packet examplePacket) _ _ :=
    .receive (validates := false) (migrate := false)
      (by simp [Live, exampleServer, initial]) example_routable rfl
      (by simp [Fresh, exampleServer, examplePacket, initial]) rfl (by simp [examplePacket])
      (by simp [examplePacket, FrameAllowed]) (by simp [examplePacket, WellFormedFrame])
      (by simp [ClientToken, exampleServer, initial])
      (by simp [SmallInitial, examplePacket])
      (by simp [OldKeysAfterNew, examplePacket]) rfl example_room frames
      (fun h => by cases h)
      (by simp [MigrationAllowed, exampleServer, initial])
  exact ⟨_, _, step, .step start step, reachable_bounded (.step start step)⟩

#print axioms example_receive

/-- The fresh server holds state for its handshake peer's address only. -/
theorem example_known (h : Known exampleServer a) : a = exampleAddress := by
  simp only [Known, exampleServer, initial] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | exact h
    | (simp at h; exact h.2)
    | simp at h

/-- RFC 9000 section 8.1: a datagram from an address the server holds no
state for, which nothing has decrypted, is counted against that address
(`Step.datagramNew`), and the result is reachable and within every limit. -/
theorem example_datagram_new :
    ∃ t, Step exampleServer (.datagram 1200 ⟨[127, 0, 0, 2], 443⟩) [] t ∧
      t.receivedBytes ⟨[127, 0, 0, 2], 443⟩ = 1200 ∧ Reachable t ∧ Bounded t := by
  have start : Reachable exampleServer := .start example_valid (by simp [InitialChoice]) (fun h => by cases h)
  have unknown : ¬ Known exampleServer ⟨[127, 0, 0, 2], 443⟩ := by
    intro h
    have := example_known h
    simp [exampleAddress] at this
  have room : AtMost (Known exampleServer) (exampleServer.config.pathLimit - 1) := by
    intro items distinct members
    match items, distinct, members with
    | [], _, _ => simp
    | [_], _, _ => simp [exampleServer, initial, exampleConfig]
    | x :: y :: _, distinct, members =>
      have hx := example_known (members x (by simp))
      have hy := example_known (members y (by simp))
      exact absurd (by rw [hx, hy]; simp) (List.nodup_cons.mp distinct).1
  have step : Step exampleServer (.datagram 1200 ⟨[127, 0, 0, 2], 443⟩) [] _ :=
    .datagramNew (by simp [exampleServer, initial]) rfl unknown room
  exact ⟨_, step, by simp [exampleServer, initial, setAt], .step start step,
    reachable_bounded (.step start step)⟩

#print axioms example_datagram_new

end QuicConnSpec
