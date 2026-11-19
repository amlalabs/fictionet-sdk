import TlsReceiveFrames
import TlsEarlyKeysExample

/-! # The receive frames of the early-data server run

`earlyRun` reads four records: the ClientHello with early_data (step 0),
the early application record and EndOfEarlyData under the client early key
(steps 4 and 5), and the client Finished under the client handshake key
(step 6). Under every labeling its first seven steps have exactly these
four frames, in order (`frames_wires`). -/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- The read side is open at each of `earlyRun`'s record steps. -/
theorem earlyStates_readClosed {j : Nat} {wire : Bytes} (input : earlyInputs j = .record wire) :
    (earlyStates j).readClosed = false := by
  obtain ⟨s, early⟩ := eFinished_earlyRead
  rcases j with _ | _ | _ | _ | _ | _ | _ | j
  · rfl
  · cases input
  · cases input
  · cases input
  · exact eFinishedIs.2.1
  · rw [show earlyStates 5 = eData from rfl, eData_fields s early]; exact eFinishedIs.2.1
  · exact (eEnded_fields s early).2.1
  · cases input

/-- The frames of `earlyRun`'s first seven steps are its four received
records, in order. -/
theorem earlyRun_frames (r : LabeledRun earlyCodec keyedCrypto earlyConfig)
    (hr : r.toRun = earlyRun) :
    (r.frames 7).map (fun f => f.record.wire) =
      [recordBytes earlyRecord, recordBytes earlyDataRecord, recordBytes eoedRecord,
        recordBytes clientFinRecord] := by
  have input : ∀ m, r.inputs m = earlyInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = earlyStates m := fun m => congrArg (fun x => x.states m) hr
  have reading : r.Reading 7 := fun m _ =>
    ⟨by rw [states]; exact earlyStates_failed _, fun _ h =>
      ⟨by rw [states]; exact earlyStates_failed _,
        by rw [states]; rw [input] at h; exact earlyStates_readClosed h⟩⟩
  rw [r.frames_wires reading]
  simp [LabeledRun.inputRecords, List.range_succ, input, earlyInputs]

/-- The read keys and sequence numbers of `earlyRun`'s four frames, in the
protocol's names (RFC 8446 sections 2, 4.2.10, 4.5 and 5.3): the
ClientHello unprotected, the early data and EndOfEarlyData under the
client early key at sequences 0 and 1, the client Finished under the
client handshake key at sequence 0. -/
theorem earlyRun_frameKeys (r : LabeledRun earlyCodec keyedCrypto earlyConfig)
    (hr : r.toRun = earlyRun) :
    (r.frames 7).map (fun f => (f.record.ctx.readKey, f.record.ctx.readSeq)) =
      [(.plaintext, 0), (.early, 0), (.early, 1), (.handshake, 0)] := by
  have input : ∀ m, r.inputs m = earlyInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = earlyStates m := fun m => congrArg (fun x => x.states m) hr
  have reading : r.Reading 7 := fun m _ =>
    ⟨by rw [states]; exact earlyStates_failed _, fun _ h =>
      ⟨by rw [states]; exact earlyStates_failed _,
        by rw [states]; rw [input] at h; exact earlyStates_readClosed h⟩⟩
  have reads := congrArg (List.map fun p : Tls.RecordCtx × Bytes => (p.1.readKey, p.1.readSeq))
    (r.frames_reads reading)
  simp only [List.map_map] at reads
  rw [show ((fun p : Tls.RecordCtx × Bytes => (p.1.readKey, p.1.readSeq)) ∘
      fun f : Tls.ReceiveFrame => (f.record.ctx, f.record.wire)) =
    fun f => (f.record.ctx.readKey, f.record.ctx.readSeq) from rfl] at reads
  rw [reads]
  obtain ⟨e4, s4, e5, s5, e6, s6, _, _⟩ := earlyRun_readKeys
  have h4 : r.states 4 = earlyRun.states 4 := states 4
  have h5 : r.states 5 = earlyRun.states 5 := states 5
  have h6 : r.states 6 = earlyRun.states 6 := states 6
  have h0 : r.states 0 = serverStart := states 0
  simp [LabeledRun.inputReads, List.range_succ, input, earlyInputs, LabeledRun.readCtx,
    trafficName, h0, h4, h5, h6, e4, s4, e5, s5, e6, s6]
  have e0 : (readTraffic earlyConfig serverStart).epoch = .plaintext := rfl
  have s0 : (readTraffic earlyConfig serverStart).sequence = 0 := rfl
  exact ⟨by rw [e0], s0⟩

#print axioms earlyRun_frames
#print axioms earlyRun_frameKeys

end

end HandshakeExample

end TlsEngine
