import TlsRustAlerts

open Aeneas Aeneas.Std Result
open fictionet_engine_tls record
open TableProofs (ok_of_spec)

namespace TlsRust.ApplicationSend

def BufferRep (buffer : SendBuffer) : Prop := 16645 ≤ buffer.bytes.length

def wireBytes (record : WireRecord) : Tls.Bytes :=
  (Control.vecBytes record.buffer.bytes).take record.wire_bytes.val

theorem buffer_starts : SendBuffer.new ⦃ buffer => BufferRep buffer ⦄ := by
  unfold SendBuffer.new
  simp only [record.HEADER, record.CIPHERTEXT_LIMIT]
  step*
  unfold BufferRep
  scalar_tac

private theorem copy_payload (buffer : SendBuffer) (payload : Slice U8) (endAt : Usize)
    (startEnd : 5 ≤ endAt.val) (fits : endAt.val ≤ buffer.bytes.length)
    (width : endAt.val = 5 + payload.length) :
    ∃ part restore,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) buffer.bytes ⟨5#usize, endAt⟩ =
        ok (part, restore) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 part payload = ok payload ∧
      (restore payload).slice = buffer.bytes.slice.setSlice! 5 payload.val := by
  let range : core.ops.range.Range Usize := ⟨5#usize, endAt⟩
  have ordered : range.start ≤ range.end := startEnd
  have within : range.end ≤ buffer.bytes.slice.length := fits
  obtain ⟨⟨part, restore⟩, indexed, _, length, stored⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec range buffer.bytes.slice ordered within)
  have sameSize : part.length = payload.length := by simp [range, width] at length; exact length
  obtain ⟨copied, ran, equal⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 part payload sameSize)
  refine ⟨part, fun edited => ⟨restore edited⟩, ?_, ran.trans (congrArg ok equal), stored payload⟩
  change alloc.vec.Vec.index_mut _ buffer.bytes range = _
  unfold alloc.vec.Vec.index_mut
  change (do
    let (part, replace) ← core.slice.index.SliceIndexRangeUsizeSlice.index_mut range buffer.bytes.slice
    pure (part, fun edited => ({ slice := replace edited } : alloc.vec.Vec U8))) = _
  rw [indexed]
  change Aeneas.Std.bind (ok (part, restore))
    (fun p => ok (p.1, fun edited => ({ slice := p.2 edited } : alloc.vec.Vec U8))) = _
  rw [bind_ok]

private theorem staged_payload (backing payload : Slice U8) (fits : 5 + payload.length ≤ backing.length) :
    ((bytes (backing.setSlice! 5 payload.val)).drop 5).take payload.length = bytes payload := by
  have startFits : 5 ≤ backing.val.length := by simp only [Slice.length] at fits; omega
  have both : payload.val.length ≤ backing.val.length - 5 := by simp only [Slice.length] at fits; omega
  have shape : (backing.setSlice! 5 payload.val).val =
      backing.val.take 5 ++ (payload.val ++ backing.val.drop (5 + payload.length)) := by
    simp [Slice.setSlice!, List.setSlice!, Slice.length, Nat.min_eq_left both, List.append_assoc]
  have before : (backing.val.take 5).length = 5 := List.length_take_of_le startFits
  have copied : ((backing.setSlice! 5 payload.val).val.drop 5).take payload.length = payload.val := by
    rw [shape, List.drop_left' before]
    exact List.take_left
  simp only [bytes, ← List.map_drop, ← List.map_take, copied]

/-- Seal the exact payload and preserve the buffer capacity. Otherwise the
translated call returns the exact scratch and traffic direction and the
record size or write budget forbids an application record. -/
theorem protect_application {A : Type} (inst : Aead A) (traffic : Traffic A)
    (encrypt : Tls.Bytes → Tls.Bytes → Tls.Bytes → Tls.Bytes)
    (crypto : Seal.Seals inst traffic.aead traffic.expansion.val encrypt)
    (width : traffic.expansion.val ≤ 255) (buffer : SendBuffer) (room : BufferRep buffer)
    (payload : Slice U8) :
    Traffic.protect_application inst traffic buffer payload ⦃ out =>
      match out.1 with
      | .Err original => original = buffer ∧ out.2 = traffic ∧
          ¬ (payload.length ≤ 16384 ∧ Sequence.permits traffic 23#u8)
      | .Ok record => payload.length ≤ 16384 ∧ Sequence.permits traffic 23#u8 ∧ BufferRep record.buffer ∧
          record.wire_bytes.val = 6 + payload.length + traffic.expansion.val ∧
          Sequence.count out.2 = Sequence.count traffic + 1 ∧
          out.2.aead = traffic.aead ∧ out.2.iv = traffic.iv ∧
          out.2.write_limit = traffic.write_limit ∧ out.2.expansion = traffic.expansion ∧
          let header : Tls.Bytes := [23, 3, 3] ++ Tls.be 2 (payload.length + 1 + traffic.expansion.val)
          wireBytes record = header ++
            encrypt (Tls.recordNonce (traffic.iv.val.map byte) (Sequence.count traffic)) header
              (bytes payload ++ [23]) ⦄ := by
  unfold Traffic.protect_application
  by_cases small : payload.length ≤ 16384
  · have smallCheck : ¬ 16384#usize < Slice.len payload := by scalar_tac
    rw [record.PLAINTEXT_LIMIT, ite_eq_right smallCheck]
    obtain ⟨allowed, checked, exactBudget⟩ := ok_of_spec (Sequence.write_available_agrees inst traffic 23#u8)
    rw [checked, bind_ok]
    cases allowed with
    | false => simp [small, ← exactBudget]
    | true =>
      rw [ite_eq_left (show true = true from rfl)]
      have permits := exactBudget.mp rfl
      have addFits : 5 + (Slice.len payload).val ≤ Usize.max := by scalar_tac
      obtain ⟨endAt, added, endVal⟩ := ok_of_spec
        (Usize.add_spec (x := 5#usize) (y := Slice.len payload) addFits)
      have endExact : endAt.val = 5 + payload.length := endVal
      unfold BufferRep at room
      have within : 5 + payload.length ≤ buffer.bytes.length := by omega
      obtain ⟨part, restore, indexed, copied, stored⟩ := copy_payload buffer payload endAt
        (by omega) (by omega) endExact
      let staged := buffer.bytes.slice.setSlice! 5 payload.val
      have stagedLength : staged.length = buffer.bytes.length := Slice.setSlice!_length ..
      have stageRoom : 6 + payload.length + traffic.expansion.val ≤ staged.length := by
        rw [stagedLength]; omega
      obtain ⟨⟨result, next, edited⟩, sealed, extent, ok_, length, backing, advanced, cipher, iv, limit, expansion, data⟩ :=
        ok_of_spec (Seal.unpadded inst traffic encrypt crypto 23#u8 staged (Slice.len payload)
          (Or.inl rfl) small width stageRoom permits)
      change result = .Ok extent at ok_
      subst result
      have deref : alloc.vec.Vec.deref_mut (restore payload) =
          (staged, fun s => (⟨s⟩ : alloc.vec.Vec U8)) := by
        simp [alloc.vec.Vec.deref_mut, stored, staged]
      have capacity : BufferRep ⟨⟨edited⟩⟩ := by
        change 16645 ≤ edited.length
        simpa [backing, stagedLength] using room
      have segment := staged_payload buffer.bytes.slice payload within
      have exactBytes : wireBytes ⟨⟨⟨edited⟩⟩, extent⟩ =
          let header : Tls.Bytes := [23, 3, 3] ++ Tls.be 2 (payload.length + 1 + traffic.expansion.val)
          header ++ encrypt (Tls.recordNonce (traffic.iv.val.map byte) (Sequence.count traffic)) header
            (bytes payload ++ [23]) := by
        change (bytes edited).take extent.val = _
        change (((bytes staged).drop 5).take payload.length) = bytes payload at segment
        simpa only [show (Slice.len payload).val = payload.length from rfl, segment,
          show byte 23#u8 = 23 from rfl] using data
      simp [record.HEADER, added, indexed, copied, deref, lift, sealed, small, permits, capacity,
        length, advanced, exactBytes]
      exact ⟨cipher, iv, limit, expansion⟩
  · have large : 16384#usize < Slice.len payload := by scalar_tac
    simp [record.PLAINTEXT_LIMIT, large, small]

/-- The wire view exposes exactly the sealed prefix of the reusable backing. -/
theorem wire_view (sealed : WireRecord) (fits : sealed.wire_bytes.val ≤ sealed.buffer.bytes.length) :
    sealed.wire ⦃ visible => bytes visible = wireBytes sealed ⦄ := by
  unfold WireRecord.wire alloc.vec.Vec.index
  obtain ⟨slice, ran, exactSlice, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ⟨sealed.wire_bytes⟩ sealed.buffer.bytes.slice fits)
  change core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨sealed.wire_bytes⟩ sealed.buffer.bytes.slice ⦃ _ => _ ⦄
  rw [ran]
  exact (WP.spec_ok _).mpr (by simp [bytes, wireBytes, Control.vecBytes, exactSlice, List.slice]; rfl)

private theorem permitted_sequence {A : Type} (key : Traffic A)
    (permit : Sequence.permits key 23#u8) : Sequence.count key < 2 ^ 64 := by
  apply lt_of_lt_of_le permit.1
  cases key.write_limit with
  | Records count => exact Nat.le_of_lt (by simpa [Sequence.limit] using count.lt_succ_max)
  | SequenceSpace => rfl

private theorem send_bounds (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (c d : TlsEngine.State) (payload wire : Tls.Bytes) (info : TlsEngine.SuiteInfo)
    (suite : k.suite (TlsEngine.trafficSuite c (TlsEngine.recordTraffic cfg c 23)) = some info)
    (sent : TlsEngine.SendRecord w k cfg c 23 payload d wire) :
    payload.length ≤ 16384 ∧ (TlsEngine.recordTraffic cfg c 23).sequence < info.recordLimit ∧
      (TlsEngine.recordTraffic cfg c 23).sequence + 2 < info.recordLimit := by
  cases sent with
  | plain _ _ nonApp _ _ _ => exact (nonApp rfl).elim
  | encrypted _ actual _ picked _ _ _ reserve size _ _ _ _ =>
    cases Option.some.inj (picked.symm.trans suite)
    have length : payload.length + 1 ≤ 16385 := by simp [TlsEngine.inner] at size; omega
    simp only [TlsEngine.recordReserve_application] at reserve
    exact ⟨by omega, by omega, reserve⟩

/-- The protected send supplies a spec record with the actual cipher output.
If it refuses, no padded or unpadded spec record can be sent for these bytes. -/
theorem seal_record {A : Type} (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (cfg : TlsEngine.Config) (c : TlsEngine.State) (inst : Aead A) (key : Traffic A)
    (rep : Alerts.DirectionRep w k inst (.Protected key) c (TlsEngine.recordTraffic cfg c 23))
    (buffer : SendBuffer) (room : BufferRep buffer) (payload : Slice U8) :
    Traffic.protect_application inst key buffer payload ⦃ out =>
      match out.1 with
      | .Err original => original = buffer ∧ out.2 = key ∧
          ∀ d wire, ¬ TlsEngine.SendRecord w k cfg c 23 (bytes payload) d wire
      | .Ok record => BufferRep record.buffer ∧
          record.wire_bytes.val ≤ record.buffer.bytes.length ∧
          TlsEngine.SendRecord w k cfg c 23 (bytes payload) (TlsEngine.bumpWrite cfg c 23) (wireBytes record) ∧
          Sequence.count out.2 = Sequence.count key + 1 ∧ out.2.aead = key.aead ∧
          out.2.iv = key.iv ∧ out.2.write_limit = key.write_limit ∧ out.2.expansion = key.expansion ⦄ := by
  let t := TlsEngine.recordTraffic cfg c 23
  obtain ⟨info, epoch, suite, seq, budget, expansion, iv, cipher⟩ := rep
  let encrypt := k.aeadSeal (TlsEngine.trafficSuite c t) (TlsEngine.keyBytes w k c t info)
  have crypto : Seal.Seals inst key.aead key.expansion.val encrypt := cipher
  have bounded := (aead _ _ suite).1
  obtain ⟨⟨result, next⟩, ran, outcome⟩ := ok_of_spec
    (protect_application inst key encrypt crypto (by omega) buffer room payload)
  rw [ran]
  apply (WP.spec_ok _).mpr
  cases result with
  | Err original =>
    obtain ⟨rfl, rfl, refuse⟩ := outcome
    refine ⟨rfl, rfl, ?_⟩
    intro d wire sent
    obtain ⟨width, used, reserve⟩ := send_bounds w k cfg c d (bytes payload) wire info suite sent
    apply refuse
    exact ⟨by simpa [bytes, Slice.length] using width,
      by simp [Sequence.permits, seq, budget, used, reserve, byte]⟩
  | Ok record =>
    obtain ⟨small, permit, capacity, length, advanced, cipherEq, ivEq, limitEq, expansionEq, transmitted⟩ := outcome
    let content := bytes payload
    let header := w.header 23 0x0303 (payload.length + 1 + info.expansion)
    have contentLen : content.length = payload.length := by simp [content, bytes, Slice.length]
    have inner : TlsEngine.inner 23 content 0 = content ++ [23] := by simp [TlsEngine.inner]
    have innerLen : (TlsEngine.inner 23 content 0).length = payload.length + 1 := by simp [inner, contentLen]
    have headEq : header = [23, 3, 3] ++ Tls.be 2 (payload.length + 1 + info.expansion) := by
      simp [header, services.header, Tls.u16, Tls.be, List.range_succ]
    let ciphertext := encrypt (TlsEngine.nonce w k c t info) header (TlsEngine.inner 23 content 0)
    have cipherLen : ciphertext.length = payload.length + 1 + info.expansion := by
      simpa [ciphertext, encrypt, innerLen] using (aead _ _ suite).2
        (TlsEngine.keyBytes w k c t info) (TlsEngine.nonce w k c t info) header (TlsEngine.inner 23 content 0)
    have exactWire : wireBytes record = w.recordBytes ⟨23, 0x0303, ciphertext⟩ := by
      rw [transmitted, expansion, iv, seq, ← headEq, ← inner]
      change header ++ ciphertext = _
      simp [services.recordBytes, Tls.tlsPlaintextG, Tls.u8, cipherLen, headEq, show Tls.u16 771 = [3, 3] from rfl]
    have wireFits : record.wire_bytes.val ≤ record.buffer.bytes.length := by
      unfold BufferRep at capacity
      omega
    refine ⟨capacity, wireFits, ?_, advanced, cipherEq, ivEq, limitEq, expansionEq⟩
    rw [exactWire]
    refine .encrypted c 23 content 0 info ciphertext suite epoch (by decide)
      (by simpa only [seq] using permitted_sequence key permit)
      (by simpa [seq, budget, byte] using permit.2)
      (by omega) (by simp) ?_ (by omega) (by simp [TlsEngine.SendContentOk])
    simp [ciphertext, encrypt, header, innerLen, t]

open control delivery read send transport write
open TlsEngine (State Config Crypto Codec)

abbrev Directions (A S : Type) := Write A (Read A (Receive (SendState S)))

def selectedKey (w : Directions A S) : WriteKey A :=
  match w.early with
  | .Offered key | .Accepted key => .Protected key
  | .Unavailable => w.key

def replaceKey (w : Directions A S) (key : Traffic A) : Directions A S :=
  match w.early with
  | .Offered _ => { w with early := .Offered key }
  | .Accepted _ => { w with early := .Accepted key }
  | .Unavailable => { w with key := .Protected key }

private theorem picked_key (inst : Aead A) (w : Directions A S) (key : Traffic A)
    (selected : selectedKey w = .Protected key) :
    ∃ restore, WriteAReadAReceiveSendState.application_key inst w = ok (some key, restore) ∧
      restore (some key) = w ∧ ∀ next, restore (some next) = replaceKey w next := by
  cases w with
  | mk regular canceled rx early =>
    cases early <;> simp only [selectedKey, WriteKey.Protected.injEq] at selected
    · cases regular with
      | Plaintext => cases selected
      | Protected installed =>
        cases WriteKey.Protected.inj selected
        exact ⟨_, rfl, rfl, fun _ => rfl⟩
    · subst key
      exact ⟨_, rfl, rfl, fun _ => rfl⟩
    · subst key
      exact ⟨_, rfl, rfl, fun _ => rfl⟩

/-- Select the write key, run the translated seal, and update only that
installed direction. No record can be produced on any exact refusal. -/
theorem protect_selected (w : Codec) (k : Crypto) (cfg : Config) (c : State) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (tx : Directions A S)
    (rep : Alerts.DirectionRep w k inst (selectedKey tx) c (TlsEngine.recordTraffic cfg c 23))
    (buffer : SendBuffer) (room : BufferRep buffer) (payload : Slice U8) :
    WriteAReadAReceiveSendState.protect_application inst tx buffer payload ⦃ out =>
      match out.1 with
      | .Err original => original = buffer ∧ out.2 = tx ∧
          ∀ d wire, ¬ TlsEngine.SendRecord w k cfg c 23 (bytes payload) d wire
      | .Ok record => BufferRep record.buffer ∧ record.wire_bytes.val ≤ record.buffer.bytes.length ∧
          TlsEngine.SendRecord w k cfg c 23 (bytes payload) (TlsEngine.bumpWrite cfg c 23) (wireBytes record) ∧
          ∃ old key, selectedKey tx = .Protected old ∧ out.2 = replaceKey tx key ∧
            Sequence.count key = Sequence.count old + 1 ∧ key.aead = old.aead ∧ key.iv = old.iv ∧
            key.write_limit = old.write_limit ∧ key.expansion = old.expansion ⦄ := by
  unfold WriteAReadAReceiveSendState.protect_application
  cases selected : selectedKey tx with
  | Plaintext =>
    rw [selected] at rep
    have absent : tx.early = .Unavailable ∧ tx.key = .Plaintext := by
      cases h : tx.early <;> simp_all [selectedKey]
    have call : WriteAReadAReceiveSendState.application_key inst tx = ok (none, fun _ => tx) := by
      simp [WriteAReadAReceiveSendState.application_key, absent.1, absent.2]
    rw [call, bind_ok]
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, rfl, ?_⟩
    intro d wire sent
    cases sent with
    | plain _ _ nonApp _ _ _ => exact nonApp rfl
    | encrypted _ _ _ _ protected_ _ _ _ _ _ _ _ _ => exact protected_ rep
  | Protected old =>
    have agreement : Alerts.DirectionRep w k inst (.Protected old) c (TlsEngine.recordTraffic cfg c 23) := selected ▸ rep
    obtain ⟨restore, picked, unchanged, replaced⟩ := picked_key inst tx old selected
    obtain ⟨⟨result, key⟩, ran, outcome⟩ := ok_of_spec
      (seal_record w k services aead cfg c inst old agreement buffer room payload)
    simp only [picked, bind_ok]
    change (do let p ← Traffic.protect_application inst old buffer payload; ok (p.1, restore (some p.2))) ⦃ _ => _ ⦄
    rw [ran, bind_ok]
    apply (WP.spec_ok _).mpr
    cases result with
    | Err original =>
      obtain ⟨rfl, rfl, impossible⟩ := outcome
      exact ⟨rfl, unchanged, impossible⟩
    | Ok record =>
      obtain ⟨capacity, fits, sent, advance, cipher, iv, limit, expansion⟩ := outcome
      exact ⟨capacity, fits, sent, old, key, rfl, replaced _, advance, cipher, iv, limit, expansion⟩

structure Admission (w : Codec) (cfg : Config) (rust : Connection B (Directions A S)) (c : State) : Prop where
  canceled : rust.state.canceled = c.writeCanceled
  update : rust.state.state.state.handshake.key_update_pending = c.updatePending
  response : rust.state.state.state.auth_response_pending = c.response.isSome
  early : rust.state.early ≠ .Unavailable ↔
    c.earlyOffered = true ∧ c.retry = none ∧ c.earlyEnded = false ∧ c.earlyWrite.isSome
  sent : rust.state.state.state.handshake.early_sent_bytes.val = c.earlySent
  limit : rust.state.state.state.early_limit_bytes.val = TlsEngine.earlyLimit w cfg c

private theorem ordinary_allowed (inst : Aead A) (w : Codec) (cfg : Config)
    (rust : Connection B (Directions A S)) (c : State) (rep : Admission w cfg rust c)
    (side : Control.Side.spec rust.progress.side = cfg.side)
    (client : rust.progress.client_finished = c.clientFinished)
    (server : rust.progress.server_finished = c.serverFinished)
    (update : c.updatePending = false) :
    ConnectionBWriteAReadAReceiveSendState.regular_application_allowed inst rust =
      ok (@decide (TlsEngine.appAllowed cfg c true) (Classical.propDecidable _)) := by
  classical
  cases who : rust.progress.side <;> cases response : c.response <;>
    simp [ConnectionBWriteAReadAReceiveSendState.regular_application_allowed, Progress.local_finished,
      ← side, who, Control.Side.spec, TlsEngine.appAllowed, rep.response, response, client, server, update]

private theorem early_allowed (inst : Aead A) (w : Codec) (cfg : Config)
    (rust : Connection B (Directions A S)) (c : State) (rep : Admission w cfg rust c)
    (side : Control.Side.spec rust.progress.side = cfg.side) (update : c.updatePending = false)
    (amount : Usize) :
    ConnectionBWriteAReadAReceiveSendState.early_written inst rust amount ⦃ out =>
      match out with
      | none => ¬ (TlsEngine.earlyAllowed cfg c true ∧ c.earlySent + amount.val ≤ TlsEngine.earlyLimit w cfg c)
      | some total => TlsEngine.earlyAllowed cfg c true ∧ total.val = c.earlySent + amount.val ∧
          total.val ≤ TlsEngine.earlyLimit w cfg c ⦄ := by
  cases who : rust.progress.side with
  | Server =>
    simp [ConnectionBWriteAReadAReceiveSendState.early_written, who, ← side, Control.Side.spec, TlsEngine.earlyAllowed]
  | Client =>
    have permission : TlsEngine.earlyAllowed cfg c true ↔ rust.state.early ≠ .Unavailable := by
      simp [TlsEngine.earlyAllowed, ← side, who, Control.Side.spec, update, rep.early]
    have bound : amount.val ≤ U64.max := by
      have size : Usize.max ≤ U64.max := by
        rcases Usize.bounds_eq with h | h
        · rw [h]; scalar_tac
        · rw [h]
      exact (show amount.val ≤ Usize.max from by scalar_tac).trans size
    obtain ⟨wide, cast, castValue⟩ := ok_of_spec (UScalar.cast_inBounds_spec .U64 amount (by simpa using bound))
    have casted : UScalar.cast .U64 amount = wide := by simpa only [lift, Result.ok.injEq] using cast
    let sent := rust.state.state.state.handshake.early_sent_bytes
    have checked := U64.checked_add_bv_spec sent wide
    have countValue : sent.val = c.earlySent := rep.sent
    cases installed : rust.state.early with
    | Unavailable =>
      simp [ConnectionBWriteAReadAReceiveSendState.early_written, who, installed, permission]
    | Offered key | Accepted key =>
      all_goals
        have allowed := permission.mpr (by simp [installed])
        simp only [ConnectionBWriteAReadAReceiveSendState.early_written, who, installed, bind_ok, Bool.false_eq_true,
          ite_false, casted, lift, ← show sent = rust.state.state.state.handshake.early_sent_bytes from rfl]
        cases count : U64.checked_add sent wide with
        | none =>
          have maximum : rust.state.state.state.early_limit_bytes.val ≤ U64.max := by scalar_tac
          simp only [count, castValue, countValue] at checked
          have over : TlsEngine.earlyLimit w cfg c < c.earlySent + amount.val := by rw [← rep.limit]; omega
          simp [allowed, Nat.not_le.mpr over]
        | some total =>
          simp only [count, castValue, countValue] at checked
          simp only [UScalar.lt_equiv, rep.limit]
          split
          · next over =>
            have exceeds : TlsEngine.earlyLimit w cfg c < c.earlySent + amount.val := by rwa [checked.2.1] at over
            simp [allowed, Nat.not_le.mpr exceeds]
          · next fits => exact (WP.spec_ok _).mpr ⟨allowed, checked.2.1, Nat.le_of_not_gt fits⟩

def input (mode : Application) (payload : Tls.Bytes) : TlsEngine.Input :=
  match mode with
  | .Regular => .application payload
  | .Early => .earlyApplication payload

def target (cfg : Config) (c : State) (mode : Application) (payload : Tls.Bytes) : State :=
  let written := TlsEngine.bumpWrite cfg c 23
  match mode with
  | .Regular => written
  | .Early => { written with earlySent := c.earlySent + payload.length }

private def allowed (w : Codec) (cfg : Config) (c : State) (mode : Application) (payload : Tls.Bytes) : Prop :=
  match mode with
  | .Regular => TlsEngine.appAllowed cfg c true
  | .Early => TlsEngine.earlyAllowed cfg c true ∧ c.earlySent + payload.length ≤ TlsEngine.earlyLimit w cfg c

private def Sends (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (mode : Application) (payload wire : Tls.Bytes) : Prop :=
  c.failed = false ∧ c.writeClosed = false ∧ c.writeCanceled = false ∧ c.outgoing = [] ∧
    allowed w cfg c mode payload ∧ TlsEngine.SendRecord w k cfg c 23 payload (TlsEngine.bumpWrite cfg c 23) wire

private theorem sent_target (w : Codec) (k : Crypto) (cfg : Config) (c d : State) (payload wire : Tls.Bytes)
    (sent : TlsEngine.SendRecord w k cfg c 23 payload d wire) : d = TlsEngine.bumpWrite cfg c 23 := by
  cases sent with
  | plain _ _ noApp _ _ _ => exact (noApp rfl).elim
  | encrypted => rfl

private theorem step_shape (w : Codec) (k : Crypto) (cfg : Config) (c d : State)
    (mode : Application) (payload : Tls.Bytes) (effects : List TlsEngine.Effect) :
    TlsEngine.Step w k cfg c (input mode payload) d effects ↔
      ∃ wire, Sends w k cfg c mode payload wire ∧ d = target cfg c mode payload ∧ effects = [.wire wire] := by
  cases mode with
  | Regular =>
    constructor
    · intro step
      cases step with
      | application _ _ _ active open_ uncanceled ordinary sent cursor =>
        cases sent_target w k cfg _ _ _ _ sent
        exact ⟨_, ⟨active, open_, uncanceled, cursor, ordinary, sent⟩, rfl, rfl⟩
    · rintro ⟨wire, ⟨active, open_, uncanceled, cursor, ordinary, sent⟩, rfl, rfl⟩
      exact .application _ _ _ wire active open_ uncanceled ordinary sent cursor
  | Early =>
    constructor
    · intro step
      cases step with
      | earlyApplication _ _ _ active open_ uncanceled permitted size sent cursor =>
        cases sent_target w k cfg _ _ _ _ sent
        exact ⟨_, ⟨active, open_, uncanceled, cursor, ⟨permitted, size⟩, sent⟩, rfl, rfl⟩
    · rintro ⟨wire, ⟨active, open_, uncanceled, cursor, ⟨early, size⟩, sent⟩, rfl, rfl⟩
      exact .earlyApplication _ _ _ wire active open_ uncanceled early size sent cursor

private theorem target_other (cfg : Config) (c : State) (mode : Application) (payload : Tls.Bytes) :
    ∃ earlySent, target cfg c mode payload =
      { c with write := (TlsEngine.bumpWrite cfg c 23).write
               earlyWrite := (TlsEngine.bumpWrite cfg c 23).earlyWrite, earlySent } := by
  have eq := TlsEngine.sameButWrite_bumpWrite cfg c 23
  cases mode with
  | Regular => exact ⟨c.earlySent, eq⟩
  | Early =>
    refine ⟨c.earlySent + payload.length, ?_⟩
    exact congrArg (fun s : State => { s with earlySent := c.earlySent + payload.length }) eq

def counted (tx : Directions A S) (count : U64) : Directions A S :=
  { tx with state := { tx.state with state :=
    { tx.state.state with handshake := { tx.state.state.handshake with early_sent_bytes := count } } } }

/-- The exact mutation of the installed traffic direction and, for early
data, the sent-octet counter. Other transport and handshake fields stay related
through their own component laws. -/
def Advanced (mode : Application) (payload : Tls.Bytes) (c : State) (before after : Directions A S) : Prop :=
  ∃ old key, selectedKey before = .Protected old ∧ Sequence.count key = Sequence.count old + 1 ∧
    key.aead = old.aead ∧ key.iv = old.iv ∧ key.write_limit = old.write_limit ∧ key.expansion = old.expansion ∧
    match mode with
    | .Regular => after = replaceKey before key
    | .Early => ∃ sent : U64, sent.val = c.earlySent + payload.length ∧ after = counted (replaceKey before key) sent

private theorem checked_send (w : Codec) (k : Crypto) (cfg : Config) (c : State) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rust : Connection B (Directions A S)) (rep : Admission w cfg rust c)
    (key : Alerts.DirectionRep w k inst (selectedKey rust.state) c (TlsEngine.recordTraffic cfg c 23))
    (side : Control.Side.spec rust.progress.side = cfg.side)
    (client : rust.progress.client_finished = c.clientFinished) (server : rust.progress.server_finished = c.serverFinished)
    (closed : rust.progress.write_closed = c.writeClosed) (active : c.failed = false) (cursor : c.outgoing = [])
    (buffer : SendBuffer) (room : BufferRep buffer) (payload : Slice U8) (mode : Application) :
    ConnectionBWriteAReadAReceiveSendState.seal_application inst rust payload buffer mode ⦃ out =>
      match out.1 with
      | .Err original => original = buffer ∧ out.2 = rust ∧ ∀ wire, ¬ Sends w k cfg c mode (bytes payload) wire
      | .Ok record => Sends w k cfg c mode (bytes payload) (wireBytes record) ∧
          out.2.progress = rust.progress ∧ out.2.exporters = rust.exporters ∧
          Advanced mode (bytes payload) c rust.state out.2.state ⦄ := by
  have cannot (blocked : ¬ (c.writeClosed = false ∧ c.writeCanceled = false ∧ c.updatePending = false)) :
      ∀ wire, ¬ Sends w k cfg c mode (bytes payload) wire := by
    intro wire sent
    apply blocked
    refine ⟨sent.2.1, sent.2.2.1, ?_⟩
    have legal := sent.2.2.2.2.1
    cases mode with
    | Regular => exact (show _ ∧ c.updatePending = false ∧ _ from legal).2.1
    | Early => exact legal.1.2.2.2.2.2
  by_cases open_ : c.writeClosed = false ∧ c.writeCanceled = false ∧ c.updatePending = false
  swap
  · have blocked : (c.writeClosed || c.writeCanceled || c.updatePending) = true := by
      apply Bool.eq_true_of_not_eq_false
      intro flags
      exact open_ (by simpa [Bool.or_eq_false_iff, and_assoc] using flags)
    simp only [ConnectionBWriteAReadAReceiveSendState.seal_application, closed, rep.canceled, rep.update, blocked, ite_true]
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, rfl, ?_⟩
    exact cannot open_
  simp only [ConnectionBWriteAReadAReceiveSendState.seal_application, closed, rep.canceled, rep.update,
    open_.1, open_.2.1, open_.2.2, Bool.or_self, Bool.false_eq_true, ite_false]
  obtain ⟨⟨result, after⟩, protected_, outcome⟩ := ok_of_spec
    (protect_selected w k cfg c inst services aead rust.state key buffer room payload)
  have size : (bytes payload).length = (Slice.len payload).val := by simp [bytes]
  cases mode with
  | Regular =>
    have guard := ordinary_allowed inst w cfg rust c rep side client server open_.2.2
    simp only [guard, bind_ok, decide_eq_true_eq]
    by_cases legal : TlsEngine.appAllowed cfg c true
    · simp only [legal, protected_, bind_ok]
      cases result with
      | Err original =>
        obtain ⟨rfl, rfl, refuse⟩ := outcome
        exact (WP.spec_ok _).mpr ⟨rfl, rfl, fun wire moved => refuse _ _ moved.2.2.2.2.2⟩
      | Ok sealed =>
        obtain ⟨_, _, sent, old, next, chosen, changed, nonce, a, iv, budget, width⟩ := outcome
        exact (WP.spec_ok _).mpr ⟨⟨active, open_.1, open_.2.1, cursor, legal, sent⟩,
          rfl, rfl, old, next, chosen, nonce, a, iv, budget, width, changed⟩
    · simp only [legal]
      exact (WP.spec_ok _).mpr ⟨rfl, rfl, fun wire moved => legal moved.2.2.2.2.1⟩
  | Early =>
    obtain ⟨count, tested, accounted⟩ := ok_of_spec (early_allowed inst w cfg rust c rep side open_.2.2 (Slice.len payload))
    simp only [ConnectionBWriteAReadAReceiveSendState.seal_early_application, tested, bind_ok]
    cases count with
    | none =>
      exact (WP.spec_ok _).mpr ⟨rfl, rfl, fun wire moved => accounted (by simpa only [allowed, size] using moved.2.2.2.2.1)⟩
    | some sent =>
      obtain ⟨legal, count, budget⟩ := accounted
      simp only [protected_, bind_ok]
      cases result with
      | Err original =>
        obtain ⟨rfl, rfl, refuse⟩ := outcome
        exact (WP.spec_ok _).mpr ⟨rfl, rfl, fun wire moved => refuse _ _ moved.2.2.2.2.2⟩
      | Ok sealed =>
        obtain ⟨_, _, sends, old, next, chosen, changed, nonce, a, iv, limit, width⟩ := outcome
        exact (WP.spec_ok _).mpr ⟨⟨active, open_.1, open_.2.1, cursor, ⟨legal, by rw [size, ← count]; exact budget⟩, sends⟩,
          rfl, rfl, old, next, chosen, nonce, a, iv, limit, width, sent, by rwa [size], congrArg (counted · sent) changed⟩

open fictionet_core.piece (Piece)

abbrev Endpoint (B A S P E : Type) (T N : Usize) :=
  Transport (Session (Connection B (Directions A S)) P T) (Output E) N

abbrev Call (B A S P E : Type) (T N : Usize) :=
  Result (core.result.Result Unit (Piece B × SendBuffer) × Endpoint B A S P E T N)

def SendResult (w : Codec) (k : Crypto) (cfg : Config) (mode : Application) (bytes : Tls.Bytes)
    (related : Endpoint B A S P E T N → TlsEngine.Endpoint → Prop)
    (rust : Endpoint B A S P E T N) (spec : TlsEngine.Endpoint)
    (owner : Piece B) (buffer : SendBuffer) (call : Call B A S P E T N) : Prop :=
  (∃ next d, call = ok (.Ok (), next) ∧
    TlsEngine.Transition w k cfg spec (.input (input mode bytes)) .silent d ∧ related next d) ∨
  (call = ok (.Err (owner, buffer), rust) ∧
    ∀ d, ¬ TlsEngine.Transition w k cfg spec (.input (input mode bytes)) .silent d)

private theorem transition_admission (w : Codec) (k : Crypto) (cfg : Config) (mode : Application)
    (bytes : Tls.Bytes) (spec d : TlsEngine.Endpoint)
    (step : TlsEngine.Transition w k cfg spec (.input (input mode bytes)) .silent d) :
    (∃ wire, Sends w k cfg spec.connection mode bytes wire) ∧ spec.output.length + 1 ≤ cfg.outputLimit := by
  cases step with
  | input c _ _ _ _ moved capacity =>
    obtain ⟨wire, send, rfl, rfl⟩ := (step_shape w k cfg c _ mode bytes _).mp moved
    obtain ⟨_, targetEq⟩ := target_other cfg c mode bytes
    have stays : (target cfg c mode bytes).failed = false := by simpa only [targetEq] using send.1
    exact ⟨⟨wire, send⟩, by simpa [TlsEngine.queueAfter, stays] using capacity⟩

private def withLive (rust : Endpoint B A S P E T N) (s : Session (Connection B (Directions A S)) P T) :
    Endpoint B A S P E T N :=
  { rust with read := match rust.read with
    | .Open _ => .Open s
    | .Closed _ => .Closed s
    | .Failed => .Failed }

variable {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Directions A S → tickets.Tickets P T → State → Prop} {other : E → TlsEngine.Effect}
  {cfg : Config} {rust : Endpoint B A S P E T N} {spec : TlsEngine.Endpoint}

private theorem after_seal (mode : Application) (payload : Tls.Bytes)
    (rep : Control.Related octets rest other cfg rust spec)
    (s : Session (Connection B (Directions A S)) P T)
    (live : rust.read = .Open s ∨ rust.read = .Closed s) (updated : Connection B (Directions A S))
    (progress : updated.progress = s.state.progress) (exports : updated.exporters = s.state.exporters)
    (restNext : rest s.state.state s.tickets spec.connection →
      rest updated.state s.tickets (target cfg spec.connection mode payload)) :
    Control.Related octets rest other cfg (withLive rust { s with state := updated })
      ⟨target cfg spec.connection mode payload, spec.output⟩ := by
  obtain ⟨_, targetEq⟩ := target_other cfg spec.connection mode payload
  obtain ⟨capacity, space, ⟨clock, read⟩, effects, queue, shape, cursor⟩ := rep
  refine ⟨capacity, space, ⟨?_, ?_⟩, effects, queue, shape, ?_⟩
  · simpa only [withLive, targetEq] using clock
  · rcases live with h | h <;>
      simp only [h, withLive] at read ⊢ <;>
      obtain ⟨active, closed, side, hello, client, server, writeClosed, reply, exporterState, component⟩ := read <;>
      exact ⟨by simpa only [targetEq] using active, by simpa only [targetEq] using closed,
        by simpa only [progress] using side, by simpa only [progress, targetEq] using hello,
        by simpa only [progress, targetEq] using client, by simpa only [progress, targetEq] using server,
        by simpa only [progress, targetEq] using writeClosed,
        by simpa only [progress, targetEq, Control.HelloOwed] using reply,
        by simpa only [exports, targetEq, Control.ExportKeys] using exporterState, restNext component⟩
  · simpa only [withLive, targetEq] using cursor

/-- Public application send and early application send have the same
transport admission rules. A refusal returns both owners and the exact
endpoint and excludes a spec step. Acceptance appends the actual sealed
wire and refines the selected key update and the early sent-byte count. -/
theorem send_step (w : Codec) (k : Crypto) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets rest other cfg rust spec) (mode : Application)
    (admission : ∀ s : Session (Connection B (Directions A S)) P T,
      (rust.read = .Open s ∨ rust.read = .Closed s) → Admission w cfg s.state spec.connection)
    (key : ∀ s : Session (Connection B (Directions A S)) P T,
      (rust.read = .Open s ∨ rust.read = .Closed s) →
      Alerts.DirectionRep w k inst (selectedKey s.state.state) spec.connection (TlsEngine.recordTraffic cfg spec.connection 23))
    (reader : core.convert.AsRef B (Slice U8)) (owner : Piece B) (payload : Slice U8)
    (viewed : Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader owner = ok payload)
    (buffer : SendBuffer) (room : BufferRep buffer)
    (keep : ∀ prior after cache, rest prior cache spec.connection →
      Advanced mode (bytes payload) spec.connection prior after →
      rest after cache (target cfg spec.connection mode (bytes payload))) :
    SendResult w k cfg mode (bytes payload) (Control.Related octets rest other cfg) rust spec owner buffer
      (TransportSessionConnectionBWriteAReadAReceiveSendStatePTOutputN.send_application reader inst rust owner buffer mode) := by
  have state := rep.2.2.1.2
  obtain ⟨_, _, _, heldCursor⟩ := rep.2.2.2
  have isEmpty := TransportProofs.cursor_empty heldCursor
  have count := Control.output_room rep 1#usize
  have excludes d := transition_admission w k cfg mode (bytes payload) spec d
  by_cases cursor : spec.connection.outgoing = []
  swap
  · refine Or.inr ⟨?_, fun d moved => ?_⟩
    · simp [TransportSessionConnectionBWriteAReadAReceiveSendStatePTOutputN.send_application, isEmpty, cursor]
    · obtain ⟨⟨_, send⟩, _⟩ := excludes d moved
      exact cursor send.2.2.2.1
  by_cases fits : spec.output.length + 1 ≤ cfg.outputLimit
  swap
  · refine Or.inr ⟨?_, fun d moved => fits (excludes d moved).2⟩
    simp [TransportSessionConnectionBWriteAReadAReceiveSendStatePTOutputN.send_application, isEmpty, cursor, count, fits]
  cases opened : rust.read with
  | Failed =>
    have erased : spec.connection = TlsEngine.erase spec.connection := by simpa only [opened] using state
    have dead : spec.connection.failed = true := congrArg TlsEngine.State.failed erased
    refine Or.inr ⟨?_, fun d moved => ?_⟩
    · simp [TransportSessionConnectionBWriteAReadAReceiveSendStatePTOutputN.send_application,
        isEmpty, cursor, count, fits, Transport.live_mut, opened]
    · obtain ⟨⟨_, send⟩, _⟩ := excludes d moved
      exact Bool.noConfusion (dead.symm.trans send.1)
  | Open session | Closed session =>
    all_goals
      have live : rust.read = .Open session ∨ rust.read = .Closed session := by simp [opened]
      simp only [opened] at state
      obtain ⟨active, _, side, _, client, server, closed, _, _⟩ := state
      obtain ⟨⟨result, updated⟩, sealed, outcome⟩ := ok_of_spec (checked_send w k cfg spec.connection inst services aead
        session.state (admission session live) (key session live) side client server closed active cursor buffer room payload mode)
      cases result with
      | Err original =>
        obtain ⟨rfl, rfl, refused⟩ := outcome
        refine Or.inr ⟨?_, fun d moved => ?_⟩
        · simp [TransportSessionConnectionBWriteAReadAReceiveSendStatePTOutputN.send_application,
            isEmpty, cursor, count, fits, Transport.live_mut, opened, viewed, sealed]
          rw [← opened]
        · obtain ⟨⟨wire, send⟩, _⟩ := excludes d moved
          exact refused wire send
      | Ok record =>
        obtain ⟨sends, progress, exports, advanced⟩ := outcome
        let final := target cfg spec.connection mode (bytes payload)
        have base := after_seal mode (bytes payload) rep session live updated progress exports (fun old => keep _ _ _ old advanced)
        obtain ⟨_, targetEq⟩ := target_other cfg spec.connection mode (bytes payload)
        have remains : final.failed = false := by simpa only [final, targetEq] using active
        have space : spec.output.length < cfg.outputLimit := by omega
        obtain ⟨next, pushed, finalRep⟩ := (Control.emit base remains (Output.Record record)).1 space
        refine Or.inl ⟨next, ⟨final, spec.output ++ [.wire (wireBytes record)]⟩, ?_, ?_, ?_⟩
        · simp only [withLive, opened] at pushed
          simp [TransportSessionConnectionBWriteAReadAReceiveSendStatePTOutputN.send_application,
            isEmpty, cursor, count, fits, Transport.live_mut, opened, viewed, sealed, pushed]
        · have move := (step_shape w k cfg spec.connection final mode (bytes payload) _).mpr
            ⟨wireBytes record, sends, rfl, rfl⟩
          simpa [TlsEngine.queueAfter, remains] using
            (TlsEngine.Transition.input _ _ spec.output _ _ move
              (by simpa [TlsEngine.queueAfter, remains] using fits))
        · simpa only [final, Control.Related, TransportProofs.effect, Control.output, wireBytes] using finalRep

#print axioms buffer_starts
#print axioms protect_application
#print axioms wire_view
#print axioms seal_record
#print axioms protect_selected
#print axioms send_step

end TlsRust.ApplicationSend
