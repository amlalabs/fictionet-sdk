import TlsCloseReadExample

/-! # Where a held effect that is not a record comes from

`ReadsRecords` asks `c.outgoing = []` and `Abort.alert` asks
`c.outgoing.any Effect.isWire = false`. A held queue is not all records:
`Emit.held` holds a suffix of a send's effects, and a send's effects end with
the notifications of its message (`messageEffects`). RFC 8446 section 5.1
lets a send leave its records later; the notifications stay in order after
them.

The witness: the client of `acceptedRun`, in its window, sends its Finished
and holds every effect (`finishedHeldStep`). The queue is the Finished
record followed by `.parameters` and `.groups` (`finishedHeld_outgoing`), so it is not
all records, on a reachable endpoint (`finishedHeld_reachable`).
-/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- The client's Finished record (the example AEAD returns its input). -/
def heldFinishedWire : Bytes := recordBytes ⟨23, 0x0303, inner 22 (encode (.finished finishedBytes)) 0⟩

/-- Every effect of the client's Finished send, in order. -/
def heldFinishedEffects : List Effect :=
  [.wire heldFinishedWire] ++ compatibilityEffects codec config afterFinished [.finished finishedBytes] ++
    messageEffects codec crypto config afterFinished .client (.finished finishedBytes)

/-- The client's Finished with every effect held. -/
def finishedHeld : State :=
  { commitMessage codec crypto config (bumpWrite config afterFinished 22) .client
      (.finished finishedBytes) .connected with outgoing := heldFinishedEffects }

theorem finishedHeldStep :
    Step codec crypto config afterFinished (.send (.finished finishedBytes)) finishedHeld [] := by
  have record : SendRecord codec crypto config afterFinished 22
      (encode (.finished finishedBytes)) (bumpWrite config afterFinished 22) heldFinishedWire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk]
  have chunk : SendChunks codec crypto config afterFinished (encode (.finished finishedBytes))
      (bumpWrite config afterFinished 22) [.wire heldFinishedWire] := by
    simpa only [List.append_nil] using
      SendChunks.more afterFinished _ _ (encode (.finished finishedBytes)) [] heldFinishedWire []
        (by decide +kernel) record (SendChunks.done _)
  have held := Emit.held (commitMessage codec crypto config (bumpWrite config afterFinished 22)
    .client (.finished finishedBytes) .connected) [] heldFinishedEffects (by simp [heldFinishedEffects])
  rw [List.nil_append] at held
  exact Step.send afterFinished _ (.finished finishedBytes) .connected [.wire heldFinishedWire]
    (by rfl) (by rfl) (by rfl)
    (by simp [nextPhase, config, afterFinished, afterVerify, afterCertificate, afterExtensions,
      afterServerHello, afterHello, shared, start])
    sendChecks.2.2 (by trivial)
    (by change True ∧ finishedBytes.length < 2 ^ 24; decide) chunk chunk.one_record rfl _ _ held

/-- The held queue starts with the Finished record and is not all records. -/
theorem finishedHeld_outgoing :
    finishedHeld.outgoing.head? = some (.wire heldFinishedWire) ∧
    finishedHeld.outgoing.all Effect.isWire = false := by
  simp [finishedHeld, heldFinishedEffects, compatibilityEffects, messageEffects, Effect.isWire, config,
    afterFinished]

theorem finishedHeld_reachable : Reachable codec crypto config ⟨finishedHeld, []⟩ :=
  (Path.cons (by
      have t := Transition.input (w := codec) (k := crypto) (cfg := config) afterFinished
        finishedHeld [] [] _ finishedHeldStep (by simp)
      rwa [queueAfter_nil] at t) (Path.nil _)).reachable afterFinished_reachable

#print axioms finishedHeld_outgoing
#print axioms finishedHeld_reachable

end

end HandshakeExample

end TlsEngine
