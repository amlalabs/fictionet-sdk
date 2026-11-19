import TlsReceiveFramesSent
import TlsEarlyClientExample

/-! # The sent records in the frames of `earlyClientRun`

`earlyClientRun` (the client of RFC 8446 section 2.3, Figure 4) sends its
ClientHello and one early record, reads the ServerHello and the accepting
EncryptedExtensions, cancels under its early key, and reads the server's
Finished. Under every labeling its first six steps have three frames. The
first frame's `sentRecords` are the ClientHello record, unprotected, and the
early data record under the client early key; the second carries no record;
the last carries the user_canceled alert under the client early key (after
the client's notices of the server's decisions). -/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

theorem cFinished_failed : cFinished.failed = false := by
  have h := cCanceledIs.1
  show (commitMessage earlyCodec keyedCrypto earlyClientConfig cFinRead .server
    (.finished finishedBytes) .clientStart).failed = false
  rw [commit_failed]
  simp only [cFinRead, bumpRead]
  split <;> exact h

theorem cStates_failed (m : Nat) : (cStates m).failed = false := by
  rcases m with _ | _ | _ | _ | _ | _ | m
  · rfl
  · exact cHelloIs.1
  · exact cDataIs.1
  · exact cShIs.1
  · exact cEeIs.1
  · exact cCanceledIs.1
  · exact cFinished_failed

theorem cStates_readClosed {m : Nat} {wire : Bytes} (h : cInputs m = .record wire) :
    (cStates m).readClosed = false :=
  match m, h with
  | 2, _ => cDataIs.2.1
  | 3, _ => cShIs.2.1
  | 5, _ => cCanceledIs.2.1

theorem handshakeRecs_key (key : Tls.TrafficKey) (es : List Tls.HandshakeEvent) :
    ∀ (start : Nat) (cw : List (Bytes × Bytes)), ∀ s ∈ handshakeRecs key es start cw,
      ∃ content wire, s.ev = .record key content wire
  | _, [] => by simp [handshakeRecs]
  | start, (chunk, wire) :: rest => by
    intro s hs
    simp only [handshakeRecs, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨_, _, rfl⟩
    · exact handshakeRecs_key key es _ rest s hs

/-- R3 witness: the sent records of `earlyClientRun`'s three frames, with
their keys (RFC 8446 sections 2.3, 4.2.10, 5.1 and 6.1). -/
theorem earlyClientRun_sentRecords (r : LabeledRun earlyCodec keyedCrypto earlyClientConfig)
    (hr : r.toRun = earlyClientRun) :
    ∃ content f0 f1 f2, r.frames 6 = [f0, f1, f2] ∧
      f0.sentRecords = [.record .plaintext content cHelloWire, .record .early .appData cDataWire] ∧
      recordWires f1.sentRecords = [] ∧
      f2.sentRecords.filter (fun e => (evWire e).isSome) =
        [.record .early .alert (recordBytes cancelRecord)] := by
  have input : ∀ m, r.inputs m = cInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = cStates m := fun m => congrArg (fun x => x.states m) hr
  have effects : ∀ m, r.effects m = cEffectsAt m := fun m => congrArg (fun x => x.effects m) hr
  have up : ∀ m, (r.states m).failed = false := fun m => by rw [states]; exact cStates_failed m
  have reading : r.Reading 6 := fun m _ => ⟨up _, fun wire h => ⟨up _, by
    rw [states]; rw [input] at h; exact cStates_readClosed h⟩⟩
  have open_ : ∀ n, n ≤ 6 → (r.frameAcc n).stopped = false := fun n le => (reading.mono le).open_
  have notRecord : ∀ m, m = 0 ∨ m = 1 ∨ m = 4 → ∀ wire, r.inputs m ≠ .record wire := by
    rintro m (rfl | rfl | rfl) wire h <;> rw [input] at h <;> cases h
  have frameAt : ∀ m wire, r.inputs m = .record wire → ∃ x, r.frameRead m = some x := by
    intro m wire h
    exact Option.isSome_iff_exists.mp ((r.frameRead_isSome_iff h).mpr
      ⟨up _, by rw [states]; rw [input] at h; exact cStates_readClosed h, up _⟩)
  -- Step 0: the ClientHello record.
  have wires0 : wiresOf (r.effects 0) = [cHelloWire] := by
    rw [effects]
    simp [cEffectsAt, cHelloEffects, wiresOf, compatibilityEffects, messageEffects,
      earlyClientConfig]
  have out1 : (r.states 1).outgoing = [] := by rw [states]; exact cHelloIs.2.2.2.2.2.2.2.2.2.1
  obtain ⟨sw0, sr0⟩ := r.sealed_wires (up 1) (notRecord 0 (Or.inl rfl))
  rw [show (r.states 0).outgoing = [] by rw [r.initial], out1, List.append_nil, wires0] at sw0
  simp only [wiresOf, List.filterMap_nil, List.nil_append] at sw0
  obtain ⟨s0, sealed0⟩ : ∃ s0, r.sealed 0 = [s0] := by
    cases h : r.sealed 0 with
    | nil => rw [h] at sw0; cases sw0
    | cons s rest =>
      rw [h] at sw0
      cases rest with
      | nil => exact ⟨s, rfl⟩
      | cons _ _ => simp at sw0
  have helloKey : ∃ content, s0.ev = .record .plaintext content cHelloWire := by
    have mem : s0 ∈ r.sealed 0 := by rw [sealed0]; exact List.mem_singleton_self _
    unfold LabeledRun.sealed LabeledRun.sealedWith at mem
    rw [input] at mem
    simp only [cInputs] at mem
    rcases List.mem_append.mp mem with hs | hs
    · obtain ⟨content, wire, ev⟩ := handshakeRecs_key _ _ 0 _ s0 hs
      have key : r.ownName 0 22 = .plaintext := by
        simp only [LabeledRun.ownName, states]
        rfl
      have wireIs : s0.wire = cHelloWire := by
        rw [sealed0] at sw0; simpa using sw0
      rw [key] at ev
      simp only [SealedRec.wire, ev, evWire, Option.getD_some] at wireIs
      exact ⟨content, by rw [ev, wireIs]⟩
    · simp [compatRecs, compatibilityEffects, wiresOf, earlyClientConfig, states] at hs
  obtain ⟨content, helloEv⟩ := helloKey
  have e1 := r.frameAcc_other (open_ 0 (by omega)) (notRecord 0 (Or.inl rfl)) (up 1)
  rw [sealed0, wires0, show r.frameAcc 0 = {} from rfl] at e1
  simp only [List.nil_append, List.length_singleton, List.take_succ_cons, List.take_zero, List.map_cons,
    List.map_nil, List.drop_one, List.tail_cons, helloEv] at e1
  -- Step 1: the early data record under the client early key.
  have wires1 : wiresOf (r.effects 1) = [cDataWire] := by rw [effects]; rfl
  have key1 : r.ownName 1 23 = .early := by
    simp only [LabeledRun.ownName, states, cStates, recordTraffic]
    split
    · rename_i h; exact absurd h.1 (by decide)
    · rw [cHello_writeTraffic]; rfl
  have sealed1 : r.sealed 1 = [⟨.record .early .appData cDataWire, []⟩] := by
    unfold LabeledRun.sealed LabeledRun.sealedWith
    rw [input]
    simp only [cInputs, wires1, key1, List.map_cons, List.map_nil]
  have e2 := r.frameAcc_other (open_ 1 (by omega)) (notRecord 1 (Or.inr (Or.inl rfl))) (up 2)
  rw [e1, sealed1, wires1] at e2
  simp only [List.nil_append, List.length_singleton, List.take_succ_cons, List.take_zero, List.map_cons,
    List.map_nil, List.drop_one, List.tail_cons, List.singleton_append] at e2
  -- Steps 2 and 3: the ServerHello and EncryptedExtensions records.
  obtain ⟨x2, hx2⟩ := frameAt 2 _ (input 2)
  have e3 := r.frameAcc_record (open_ 2 (by omega)) (input 2) hx2
  rw [e2] at e3
  obtain ⟨x3, hx3⟩ := frameAt 3 _ (input 3)
  have e4 := r.frameAcc_record (open_ 3 (by omega)) (input 3) hx3
  rw [e3] at e4
  -- Step 4: the cancel alert under the client early key.
  have wires4 : wiresOf (r.effects 4) = [recordBytes cancelRecord] := by rw [effects]; rfl
  have key4 : r.ownName 4 21 = .early := by
    simp only [LabeledRun.ownName, states, cStates, earlyClientRun_cancel.1]; rfl
  have sealed4 : r.sealed 4 = [⟨.record .early .alert (recordBytes cancelRecord), []⟩] := by
    unfold LabeledRun.sealed LabeledRun.sealedWith
    rw [input]
    simp only [cInputs, wires4, key4, List.map_cons, List.map_nil]
  have e5 := r.frameAcc_other (open_ 4 (by omega)) (notRecord 4 (Or.inr (Or.inr rfl))) (up 5)
  rw [e4, sealed4, wires4] at e5
  simp only [List.nil_append, List.length_singleton, List.take_succ_cons, List.take_zero, List.map_cons,
    List.map_nil, List.drop_one, List.tail_cons] at e5
  -- Step 5: the server's Finished.
  obtain ⟨x5, hx5⟩ := frameAt 5 _ (input 5)
  have e6 := r.frameAcc_record (open_ 5 (by omega)) (input 5) hx5
  rw [e5] at e6
  have noWire : ∀ es, (notices es).filter (fun e => (evWire e).isSome) = [] := by
    intro es
    have nil := recordWires_notices es
    unfold recordWires at nil
    rw [List.filterMap_eq_nil_iff] at nil
    rw [List.filter_eq_nil_iff]
    intro e he
    simp [nil e he]
  refine ⟨content, _, _, _, by unfold LabeledRun.frames; rw [e6]; rfl,
    by simp [LabeledRun.frameOf],
    recordWires_notices _, ?_⟩
  simp only [LabeledRun.frameOf, List.filter_append, noWire, List.nil_append]
  rfl

#print axioms earlyClientRun_sentRecords

end

end HandshakeExample

end TlsEngine
