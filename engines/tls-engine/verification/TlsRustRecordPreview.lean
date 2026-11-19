import TlsRustRecordIntake

open Aeneas Aeneas.Std Result
open fictionet_engine_tls read record transport write
open fictionet_core.piece (Piece)
open TableProofs (ok_of_spec)
open TlsRust.ReadHeader (Endpoint ReadRest)
open TlsRust.EarlySkip (SkipRest countWrite)
open TlsRust.RecordIntake (ReadKeys deliveryState)

namespace TlsRust.RecordPreview

private abbrev range := core.slice.index.SliceIndexRangeUsizeSlice U8

private theorem scratch_room (scratch : RecordScratch) (wire : Slice U8)
    (fits : wire.length ≤ scratch.bytes.length) :
    ∃ region back,
      alloc.vec.Vec.index_mut range scratch.bytes ⟨0#usize, Slice.len wire⟩ = ok (region, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 region wire = ok wire ∧
      ∀ edited, (back edited).slice = scratch.bytes.slice.setSlice! 0 edited.val := by
  let limits : core.ops.range.Range Usize := ⟨0#usize, Slice.len wire⟩
  have low : limits.start ≤ limits.end := by scalar_tac
  have high : limits.end ≤ scratch.bytes.slice.length := fits
  obtain ⟨⟨region, back⟩, gets, _, size, returns⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec limits scratch.bytes.slice low high)
  have size' : region.length = wire.length := by simpa [limits, Slice.len] using size
  obtain ⟨copied, copies, equal⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 region wire size')
  refine ⟨region, fun edited => { slice := back edited }, ?_, copies.trans (congrArg ok equal), ?_⟩
  · change alloc.vec.Vec.index_mut range scratch.bytes limits = _
    unfold alloc.vec.Vec.index_mut
    change (do
      let (part, restore) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut limits scratch.bytes.slice
      pure (part, fun edited => ({ slice := restore edited } : alloc.vec.Vec U8))) = _
    rw [gets]
    change Aeneas.Std.bind (ok (region, back))
      (fun p => ok (p.1, fun edited => ({ slice := p.2 edited } : alloc.vec.Vec U8))) = _
    rw [bind_ok]
  · intro edited
    exact returns edited

private theorem inspect_prefix (scratch : RecordScratch) (edited : Slice U8)
    (fits : edited.length ≤ scratch.bytes.length) (startAt endAt : Usize)
    (ordered : startAt ≤ endAt) (stop : endAt.val ≤ edited.length) :
    ∃ view,
      alloc.vec.Vec.index range { slice := scratch.bytes.slice.setSlice! 0 edited.val }
        ⟨startAt, endAt⟩ = ok view ∧
      view.val = edited.val.slice startAt.val endAt.val := by
  let backing := scratch.bytes.slice.setSlice! 0 edited.val
  have room : endAt.val ≤ backing.length := by
    change endAt.val ≤ (scratch.bytes.slice.setSlice! 0 edited.val).length
    rw [Slice.setSlice!_length]
    exact stop.trans fits
  obtain ⟨view, gets, layout, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨startAt, endAt⟩ backing ordered room)
  refine ⟨view, gets, ?_⟩
  rw [layout]
  change backing.val.slice startAt.val endAt.val = _
  have eq : backing.val = edited.val ++ scratch.bytes.val.drop edited.length := by
    have width : edited.val.length ≤ scratch.bytes.slice.val.length := fits
    simp [backing, Slice.setSlice!, List.setSlice!, Slice.length, Nat.min_eq_left width,
      show scratch.bytes.val = scratch.bytes.slice.val from rfl]
  rw [eq, List.slice, List.slice, ← List.drop_take, ← List.drop_take,
    List.take_append_of_le_length (show endAt.val ≤ edited.val.length from stop)]

/-- A preview authenticates the same bytes as the in-place open, using the
same selected key. It leaves the endpoint intact and defers with the exact
wire owner, while the inspected plaintext is available in reusable storage. -/
theorem checked_ready {A B S P E : Type} {T N : Usize} (inst : Aead A)
    (reader : core.convert.AsRef B (Slice U8)) (rust : ReadHeader.Endpoint B A S P E T N)
    (session : Session (control.Connection B (write.Write A (Read A S))) P T)
    (opened : rust.read = .Open session) (header : Header)
    (wire : Piece B) (visible : Slice U8)
    (viewed : Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader wire = ok visible)
    (scratch : RecordScratch) (room : visible.length ≤ scratch.bytes.length)
    (content : RecordContent) (edited : Slice U8) (sameSize : edited.length = visible.length)
    (fits : 5 + content.content_bytes.val ≤ edited.length)
    (inspect : Read.inspect_body inst session.state.state.state header visible = ok (.Ready content, edited)) :
    ∃ preview payload,
      TransportSessionConnectionBWriteAReadPTOutputN.preview_checked_body inst reader rust header wire scratch =
        ok (.Ready preview, rust) ∧
      preview.defer = ok (wire, preview.scratch) ∧ preview.scratch.bytes.length = scratch.bytes.length ∧
      preview.content = content ∧
      preview.payload = ok payload ∧ bytes payload = Open.segment edited 5 (5 + content.content_bytes.val) := by
  obtain ⟨region, back, indexed, copy, returns⟩ := scratch_room scratch visible room
  let preview : read.RecordPreview B := ⟨wire, ⟨back edited⟩, content⟩
  have plusFits : 5 + content.content_bytes.val ≤ Usize.max := by scalar_tac
  obtain ⟨stop, added, stopAt⟩ := ok_of_spec
    (Usize.add_spec (x := 5#usize) (y := content.content_bytes) plusFits)
  have nonempty : (5#usize) ≤ stop := by scalar_tac
  obtain ⟨payload, readSlice, shape⟩ := inspect_prefix scratch edited (by omega) 5#usize stop
    nonempty (by scalar_tac)
  refine ⟨preview, payload, ?_, rfl, ?_, rfl, ?_, ?_⟩
  · simp [TransportSessionConnectionBWriteAReadPTOutputN.preview_checked_body, viewed, indexed,
      copy, Transport.read_state, opened, inspect, preview]
  · change (back edited).slice.length = scratch.bytes.slice.length
    rw [returns, Slice.setSlice!_length]
  · have stored : back edited = ⟨scratch.bytes.slice.setSlice! 0 edited.val⟩ :=
      congrArg alloc.vec.Vec.mk (returns edited)
    simpa [read.RecordPreview.payload, preview, record.HEADER, added, stored] using readSlice
  · rw [bytes, shape, Open.segment, bytes, List.slice, stopAt]
    simp

/-- Transferring staged plaintext writes exactly its payload span into the
original backing and returns that span with the staging storage for reuse. -/
theorem into_content_agrees {B : Type} (reader : core.convert.AsRef B (Slice U8))
    (writer : core.convert.AsMut B (Slice U8)) (preview : read.RecordPreview B)
    (held : Owned.RangeBorrow reader writer preview.original) (clear : Slice U8)
    (viewed : preview.payload = ok clear) (size : clear.length = preview.content.content_bytes.val)
    (fits : 5 + clear.length ≤ held.wire.length) :
    ∃ payload,
      preview.into_content reader writer = ok (preview.content, payload, preview.scratch) ∧
      payload.bytes = (held.commit (held.wire.setSlice! 5 clear.val)).bytes ∧
      payload.start.val = preview.original.start.val + 5 ∧
      payload.end.val = payload.start.val + clear.length ∧
      Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok clear := by
  have plusFits : 5 + preview.content.content_bytes.val ≤ Usize.max := by scalar_tac
  obtain ⟨stop, added, atStop⟩ := ok_of_spec
    (Usize.add_spec (x := 5#usize) (y := preview.content.content_bytes) plusFits)
  let limits : core.ops.range.Range Usize := ⟨5#usize, stop⟩
  have ordered : limits.start ≤ limits.end := by scalar_tac
  have within : limits.end.val ≤ held.wire.length := by
    change stop.val ≤ held.wire.length
    scalar_tac
  obtain ⟨⟨region, back⟩, got, _, regionBytes, stores⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec limits held.wire ordered within)
  have sameWidth : region.length = clear.length := by
    change region.length = _ at regionBytes
    change region.length = stop.val - 5 at regionBytes
    scalar_tac
  obtain ⟨copied, copies, result⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 region clear sameWidth)
  subst copied
  have stored : back clear = held.wire.setSlice! 5 clear.val := stores clear
  let edited := held.wire.setSlice! 5 clear.val
  have sameExtent : edited.length = held.wire.length := Slice.setSlice!_length ..
  obtain ⟨payload, part, extracted, backing, start, stopAt, reads, contents⟩ :=
    Owned.ready_record_content held edited sameExtent preview.content (by omega)
  have exactSlice : part = clear := by
    have room : clear.val.length ≤ held.wire.val.length - 5 := by
      change 5 + clear.val.length ≤ held.wire.val.length at fits
      omega
    have layout : edited.val = held.wire.val.take 5 ++ (clear.val ++ held.wire.val.drop (5 + clear.length)) := by
      simp [edited, Slice.setSlice!, List.setSlice!, Slice.length, Nat.min_eq_left room, List.append_assoc]
    have header : (held.wire.val.take 5).length = 5 := by
      rw [List.length_take_of_le]
      change 5 + clear.val.length ≤ held.wire.val.length at fits
      omega
    have exactData : (edited.val.drop 5).take clear.length = clear.val := by
      rw [layout, List.drop_left' header]
      exact List.take_left
    have agree : bytes part = bytes clear := by
      rw [contents, Open.segment, ← size, Nat.add_sub_cancel_left]
      simp only [bytes, ← List.map_drop, ← List.map_take, exactData]
    apply Slice.ext
    exact (List.map_inj_right fun _ _ eq => UScalar.eq_of_val_eq
      (by simpa only [byte_toNat] using congrArg UInt8.toNat eq)).mp agree
  have gotPayload : alloc.vec.Vec.index range preview.scratch.bytes limits = ok clear := by
    simpa [read.RecordPreview.payload, record.HEADER, added, limits] using viewed
  refine ⟨payload, ?_, backing, start, by simpa only [size] using stopAt, by simpa only [exactSlice] using reads⟩
  simp only [limits] at got gotPayload
  simp [read.RecordPreview.into_content, record.HEADER, added, held.borrowed, got,
    gotPayload, copies, stored, edited, extracted]

/-- All legal outer record lengths fit in newly allocated preview storage. -/
theorem new_has_room : RecordScratch.new ⦃ scratch => scratch.bytes.length = 16645 ⦄ := by
  unfold RecordScratch.new
  simp only [record.HEADER, record.CIPHERTEXT_LIMIT]
  obtain ⟨sum, added, value⟩ := ok_of_spec
    (Usize.add_spec (x := 5#usize) (y := 16640#usize) (by scalar_tac))
  have total : sum = 16645#usize := by apply UScalar.eq_of_val_eq; scalar_tac
  rw [added, total]
  simp only [bind_ok]
  obtain ⟨storage, alloc, _, count⟩ := ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU8
    0#u8 16645#usize rfl)
  simp [alloc, count]

/-- A checked fatal record in preview storage performs the checked abort
and returns reusable scratch of the same size. -/
theorem preview_fatal {A B S P E : Type} {T N : Usize} (inst : Aead A)
    (reader : core.convert.AsRef B (Slice U8)) (rust next : Endpoint B A S P E T N)
    (session : Session (control.Connection B (Write A (Read A S))) P T)
    (opened : rust.read = .Open session) (header : Header) (wire : Piece B)
    (visible : Slice U8) (viewed : Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader wire = ok visible)
    (scratch : RecordScratch) (room : visible.length ≤ scratch.bytes.length)
    (code : U8) (edited : Slice U8)
    (inspect : Read.inspect_body inst session.state.state.state header visible = ok (.Fatal code, edited))
    (aborted : TransportSessionConnectionBWritePTOutputN.abort inst rust code = ok (true, next)) :
    ∃ reuse, TransportSessionConnectionBWriteAReadPTOutputN.preview_checked_body inst reader rust header wire scratch =
      ok (.Taken reuse, next) ∧ reuse.bytes.length = scratch.bytes.length := by
  obtain ⟨region, back, indexed, copy, returns⟩ := scratch_room scratch visible room
  refine ⟨⟨back edited⟩, ?_, ?_⟩
  · simp [TransportSessionConnectionBWriteAReadPTOutputN.preview_checked_body, viewed, indexed, copy,
      Transport.read_state, opened, inspect, TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body, aborted, massert]
  · change (back edited).slice.length = scratch.bytes.slice.length
    rw [returns, Slice.setSlice!_length]

private theorem terminal_outcome {R T : Type} (call : Result R) (out : T) {out' : T} {next : R}
    (ran : (do let state ← call; ok (out, state)) = ok (out', next)) :
    call = ok next ∧ out = out' := by
  cases call using Result.cases with
  | vis _ _ | div => simp at ran
  | ret state =>
    have same : out = out' ∧ state = next := by simpa using ran
    exact ⟨congrArg ok same.2, same.1⟩

private theorem checked_taken {A B S P E : Type} {T N : Usize} (inst : Aead A)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (rust next : Endpoint B A S P E T N) (session : Session (control.Connection B (Write A (Read A S))) P T)
    (opened : rust.read = .Open session) (header : Header) (wire : Piece B)
    (held : Owned.RangeBorrow reader writer wire) (scratch : RecordScratch)
    (room : held.wire.length ≤ scratch.bytes.length)
    (normal : TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust header wire =
      ok (.Taken, next)) :
    ∃ reuse, TransportSessionConnectionBWriteAReadPTOutputN.preview_checked_body inst reader rust header wire scratch =
      ok (.Taken reuse, next) ∧ reuse.bytes.length = scratch.bytes.length := by
  obtain ⟨region, back, indexed, copy, returns⟩ := scratch_room scratch held.wire room
  unfold TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body at normal
  unfold TransportSessionConnectionBWriteAReadPTOutputN.preview_checked_body
  simp [Transport.read_state, opened, held.borrowed] at normal
  simp [held.viewed, indexed, copy, Transport.read_state, opened]
  cases inspected : Read.inspect_body inst session.state.state.state header held.wire using Result.cases with
  | vis _ _ | div => simp [inspected] at normal
  | ret result =>
    obtain ⟨verdict, edited⟩ := result
    simp [inspected] at normal ⊢
    refine ⟨⟨back edited⟩, ?_, ?_⟩
    · cases verdict with
      | Ready _ => simp at normal
      | RejectedEarly =>
        have ran := (terminal_outcome _ (RecordDelivery.Taken : RecordDelivery B) normal).1
        simp [ran]
      | Fatal _ =>
        have ran := (terminal_outcome _ (RecordDelivery.Taken : RecordDelivery B) normal).1
        simp [ran]
    · change (back edited).slice.length = scratch.bytes.slice.length
      rw [returns, Slice.setSlice!_length]

variable {A B S P E : Type} {T N : Usize} {cfg : TlsEngine.Config}
  {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A (Read A S) → tickets.Tickets P T → TlsEngine.State → Prop}
  {other : E → TlsEngine.Effect} {rust : Endpoint B A S P E T N} {spec : TlsEngine.Endpoint}

/-- The public preview takes the same terminal transitions as in-place intake.
Admission refusal preserves owner and endpoint and excludes a spec step. A
ready result supports exact content delivery or byte-identical deferral. -/
theorem preview_record (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg rust spec)
    (known : TlsEngine.KeysKnown k spec.connection)
    (keep : ∀ prev cache c value, rest prev cache c →
      rest (countWrite prev value) cache { c with earlySkipped := value.val })
    (writeKeys : match rust.read with
      | .Open s | .Closed s => Alerts.WriteKeyRep w k inst cfg s.state.state spec.connection
      | .Failed => True)
    (readKeys : ∀ s, rust.read = .Open s → ReadKeys w k cfg inst spec.connection s.state.state.state)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire)
    (scratch : RecordScratch) (capacity : 16645 ≤ scratch.bytes.length) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.preview_record inst reader rust wire scratch = ok (result, next) ∧
      match result with
      | .Taken reuse => reuse.bytes.length = scratch.bytes.length ∧ ∃ target,
          TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target ∧
          Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg next target
      | .Blocked original reuse => original = wire ∧ reuse = scratch ∧ next = rust ∧ ∀ target,
          ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target
      | .Ready ready => next = rust ∧ ready.defer = ok (wire, ready.scratch) ∧
        ready.scratch.bytes.length = scratch.bytes.length ∧ ∃ raw part,
          TlsEngine.decodeRecord (bytes held.wire) = .ok raw ∧ ready.payload = ok part ∧
          ∀ d effects,
            TlsEngine.Deliver w k cfg (deliveryState cfg spec.connection ready.content.opened_with)
              (byte ready.content.kind) (bytes part) d effects →
            TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
  obtain ⟨result, next, normal, meaning⟩ := RecordIntake.receive_record_for_delivery w k inst services aead
    rep known keep writeKeys readKeys reader writer wire held
  cases result with
  | Ready ready =>
    obtain ⟨same, part, delivery, header, session, staged, opened, bound, edited, inspect, size, fits, bytesMatch⟩ := meaning
    subst next
    obtain ⟨preview, clear, checked, defer, width, content, peek, exactBytes⟩ := checked_ready inst reader rust session
      opened header wire held.wire held.viewed scratch (bound.trans capacity) ready.content edited size fits inspect
    obtain ⟨raw, _, decoded, _, _, _, _, deliver⟩ := delivery
    refine ⟨.Ready preview, rust, ?_, rfl, defer, width, raw, clear, decoded, peek, ?_⟩
    · simp [TransportSessionConnectionBWriteAReadPTOutputN.preview_record, staged, checked]
    · rw [content, exactBytes, bytesMatch]
      exact deliver
  | Taken =>
      obtain ⟨stage, after, ran, step⟩ := EarlySkip.receive_before_open_step w k services aead inst rep keep
        (by cases read : rust.read <;> simp only [read] at writeKeys ⊢ <;> exact writeKeys)
        reader wire held.wire held.viewed
      simp only [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, ran, bind_ok] at normal
      cases stage with
      | Taken =>
        have same : after = next := by simpa using normal
        subst next
        exact ⟨.Taken scratch, after, by simp [TransportSessionConnectionBWriteAReadPTOutputN.preview_record, ran],
          rfl, meaning⟩
      | Blocked _ => simp at normal
      | Body header original =>
        obtain ⟨_, originalOwner, state, active, opened, _, _, decoded, _, _⟩ := step
        subst original
        subst after
        obtain ⟨s, isOpen, _⟩ := ReadHeader.open_projection rep active opened
        have limit := (TlsEngine.decodeRecord_sound decoded).2
        have serialized := congrArg List.length (TlsEngine.decodeRecord_sound decoded).1.2
        simp [Tls.tlsPlaintextG, Tls.u8, Tls.u16, Tls.be, bytes] at serialized
        have room : held.wire.length ≤ scratch.bytes.length := by
          change held.wire.val.length ≤ _
          omega
        obtain ⟨reuse, checked, size⟩ := checked_taken inst reader writer rust next s isOpen header wire held
          scratch room normal
        exact ⟨.Taken reuse, next,
          by simp [TransportSessionConnectionBWriteAReadPTOutputN.preview_record, ran, checked], size, meaning⟩
  | Blocked returned =>
      obtain ⟨stage, after, ran, step⟩ := EarlySkip.receive_before_open_step w k services aead inst rep keep
        (by cases read : rust.read <;> simp only [read] at writeKeys ⊢ <;> exact writeKeys)
        reader wire held.wire held.viewed
      simp only [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery, ran, bind_ok] at normal
      cases stage with
      | Taken => simp at normal
      | Blocked original =>
        have same : original = returned ∧ after = next := by simpa using normal
        obtain ⟨sameOwner, sameState⟩ := same
        subst original
        subst after
        exact ⟨.Blocked returned scratch, next,
          by simp [TransportSessionConnectionBWriteAReadPTOutputN.preview_record, ran],
          meaning.1, rfl, meaning.2⟩
      | Body header original =>
        obtain ⟨_, originalOwner, state, active, opened, _, _, _, _, _⟩ := step
        subst original
        subst after
        obtain ⟨s, isOpen, _⟩ := ReadHeader.open_projection rep active opened
        have blocked : TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust
            header wire = ok (.Blocked returned, next) := normal
        simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, Transport.read_state, isOpen,
          held.borrowed] at blocked
        cases inspected : Read.inspect_body inst s.state.state.state header held.wire using Result.cases with
        | vis _ _ | div => simp [inspected] at blocked
        | ret result =>
          obtain ⟨verdict, edited⟩ := result
          simp [inspected] at blocked
          cases verdict with
          | Ready _ => simp at blocked
          | RejectedEarly | Fatal =>
            have incompatible := (terminal_outcome _ (RecordDelivery.Taken : RecordDelivery B) blocked).2
            cases incompatible

#print axioms checked_ready
#print axioms into_content_agrees
#print axioms preview_record

end TlsRust.RecordPreview
