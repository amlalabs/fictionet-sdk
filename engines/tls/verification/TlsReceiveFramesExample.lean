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

#print axioms earlyRun_frames

end

end HandshakeExample

end TlsEngine
