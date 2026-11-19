import TlsRustOwned
import TlsRustEarlySkip

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control handshake read record transport write
open TableProofs (ok_of_spec)

namespace TlsRust.ReadBody

abbrev Decrypt := Tls.Bytes → Tls.Bytes → Tls.Bytes → Option Tls.Bytes

def cleartext {A : Type} (traffic : Traffic A) (decrypt : Decrypt) (wire : Slice U8) :
    Option Tls.Bytes :=
  decrypt (Tls.recordNonce (traffic.iv.val.map byte) traffic.sequence.val)
    ((bytes wire).take 5) ((bytes wire).drop 5)

/-- A ready body selects the given key and describes exactly the contents at
the original payload offset after authentication and padding removal. -/
def Ready (openedWith : OpenedWith) (epoch : Epoch) (kind : UInt8) (content : Tls.Bytes)
    (wire : Slice U8) (result : BodyCheck × Slice U8) : Prop :=
  ∃ info, result.1 = .Ready info ∧ info.opened_with = openedWith ∧ info.epoch = epoch ∧
    byte info.kind = kind ∧ info.content_bytes.val = content.length ∧
    result.2.length = wire.length ∧ Open.segment result.2 5 (5 + info.content_bytes.val) = content

/-- The successful checked-body result exposes the slice computed by the
same pure inspection whether the engine opens in place or into scratch. -/
def Inspected {A S : Type} (inst : Aead A) (rx : Read A S) (header : Header)
    (wire : Slice U8) (content : RecordContent) (payload : Slice U8) : Prop :=
  ∃ edited,
    Read.inspect_body inst rx header wire = ok (.Ready content, edited) ∧
    edited.length = wire.length ∧ 5 + content.content_bytes.val ≤ edited.length ∧
    Open.segment edited 5 (5 + content.content_bytes.val) = bytes payload

theorem Ready.narrows {withKey : OpenedWith} {epoch : Epoch} {kind : UInt8} {content : Tls.Bytes}
    {wire edited : Slice U8} {body : RecordContent} (header : 5 ≤ wire.length)
    (ready : Ready withKey epoch kind content wire (.Ready body, edited)) :
    body.opened_with = withKey ∧ body.epoch = epoch ∧ byte body.kind = kind ∧
      edited.length = wire.length ∧ 5 + body.content_bytes.val ≤ wire.length ∧
      Open.segment edited 5 (5 + body.content_bytes.val) = content := by
  obtain ⟨info, same, selected, installed, tag, size, kept, octets⟩ := ready
  cases BodyCheck.Ready.inj same
  refine ⟨selected, installed, tag, kept, ?_, octets⟩
  have length := congrArg List.length octets
  simp [Open.segment, bytes] at length
  change edited.val.length = wire.length at kept
  omega

/-- Disposition after attempting the first selected AEAD key. In particular,
no authenticated record can enter the authentication-failure continuation. -/
def Primary (openedWith : OpenedWith) (epoch : Epoch) (wire : Slice U8) (exhausted : Bool)
    (clear : Option Tls.Bytes) (onFailure : (BodyCheck × Slice U8) → Prop)
    (result : BodyCheck × Slice U8) : Prop :=
  if exhausted then result = (.Fatal 80#u8, wire) else
  match clear with
  | none => onFailure result
  | some clear =>
    if 16385 < clear.length then result.1 = .Fatal 22#u8 else
    match TlsEngine.splitInner clear with
    | none => result.1 = .Fatal 10#u8
    | some (kind, content) => Ready openedWith epoch kind content wire result

variable {A S : Type}

private def onRegularFailure {A S : Type} (r : Read A S) (wire : Slice U8)
    (result : BodyCheck × Slice U8) : Prop :=
  match r.early with
  | .TrialAfterServerHello => result.1 = .RejectedEarly ∧ result.2.length = wire.length
  | _ => result.1 = .Fatal 20#u8 ∧ result.2.length = wire.length

theorem inspect_regular (inst : Aead A) (r : Read A S) (traffic : Traffic A) (epoch : Epoch)
    (key : r.key = .Protected epoch traffic) (decrypt : Decrypt)
    (crypto : Open.Opens inst traffic.aead traffic.expansion.val decrypt)
    (wire : Slice U8) (header : Header) (extent : header.length.val + 5 = wire.length) :
    Read.inspect_regular inst r header wire ⦃ result =>
      Primary .Regular epoch wire traffic.exhausted (cleartext traffic decrypt wire)
        (onRegularFailure r wire) result ⦄ := by
  obtain ⟨⟨verdict, edited⟩, ran, agrees⟩ := ok_of_spec
    (Open.inspect_ciphertext inst traffic decrypt crypto wire header.length extent)
  change (if traffic.exhausted then (verdict, edited) = _ else
    match cleartext traffic decrypt wire with
    | none => _
    | some clear => _) at agrees
  simp only [Read.inspect_regular, key, ran, bind_ok, Primary]
  cases exhausted : traffic.exhausted
  · simp only [exhausted, Bool.false_eq_true, ↓reduceIte] at agrees ⊢
    cases openedBy : cleartext traffic decrypt wire with
    | none =>
      simp only [openedBy] at agrees
      obtain ⟨rfl, sized⟩ := agrees
      cases mode : r.early <;> simp [mode, onRegularFailure, sized]
    | some clear =>
      simp only [openedBy] at agrees
      obtain ⟨size, _, inner⟩ := agrees
      by_cases large : 16385 < clear.length
      · simp only [large, ↓reduceIte] at inner
        subst verdict
        simp [large, read.inner_alert]
      · simp only [large, ↓reduceIte] at inner
        cases split : TlsEngine.splitInner clear with
        | none =>
          rw [split] at inner
          subst verdict
          simp [large, split, read.inner_alert]
        | some decoded =>
          rcases decoded with ⟨kind, content⟩
          rw [split] at inner
          obtain ⟨opened, rfl, tag, length, data, _⟩ := inner
          rw [length] at data
          simp [large, split, Ready, tag, length, size, data]
  · simp only [exhausted, ↓reduceIte, Prod.mk.injEq] at agrees ⊢
    obtain ⟨rfl, rfl⟩ := agrees
    simp [read.inner_alert]

def RegularOpens (inst : Aead A) (r : Read A S) (decrypt : Decrypt) : Prop :=
  ∀ epoch traffic, r.key = .Protected epoch traffic →
    Open.Opens inst traffic.aead traffic.expansion.val decrypt

/-- An accepted early-data record uses one key. An authentication failure
returns alert 20 with the original wire bytes. -/
theorem inspect_early (S : Type) (inst : Aead A) (traffic : Traffic A) (decrypt : Decrypt)
    (crypto : Open.Opens inst traffic.aead traffic.expansion.val decrypt)
    (wire : Slice U8) (n : Usize) (extent : n.val + 5 = wire.length) :
    Read.inspect_early S inst traffic n wire ⦃ result =>
      Primary .Early .Early wire traffic.exhausted (cleartext traffic decrypt wire)
        (fun result => result.1 = .Fatal 20#u8 ∧ result.2.length = wire.length) result ⦄ := by
  obtain ⟨⟨verdict, edited⟩, ran, agrees⟩ := ok_of_spec
    (Open.inspect_ciphertext inst traffic decrypt crypto wire n extent)
  change (if traffic.exhausted then (verdict, edited) = _ else
    match cleartext traffic decrypt wire with
    | none => _
    | some clear => _) at agrees
  simp only [Read.inspect_early, ran, bind_ok, Primary]
  cases exhausted : traffic.exhausted
  · simp only [exhausted, Bool.false_eq_true, ↓reduceIte] at agrees ⊢
    cases decrypted : cleartext traffic decrypt wire with
    | none =>
      simp only [decrypted] at agrees
      obtain ⟨rfl, sized⟩ := agrees
      simp [sized]
    | some clear =>
      simp only [decrypted] at agrees
      obtain ⟨size, _, inner⟩ := agrees
      by_cases large : 16385 < clear.length
      · simp only [large, ↓reduceIte] at inner
        subst verdict
        simp [large, read.inner_alert]
      · simp only [large, ↓reduceIte] at inner
        cases split : TlsEngine.splitInner clear with
        | none =>
          rw [split] at inner
          subst verdict
          simp [large, split, read.inner_alert]
        | some decoded =>
          rcases decoded with ⟨kind, content⟩
          rw [split] at inner
          obtain ⟨opened, rfl, tag, length, data, _⟩ := inner
          rw [length] at data
          simp [large, split, Ready, tag, length, size, data]
  · simp only [exhausted, ↓reduceIte, Prod.mk.injEq] at agrees ⊢
    obtain ⟨rfl, rfl⟩ := agrees
    simp [read.inner_alert]

def regularResult (r : Read A S) (decrypt : Decrypt) (header : Header) (wire : Slice U8)
    (result : BodyCheck × Slice U8) : Prop :=
  match r.key with
  | .Plaintext =>
    result = (.Ready ⟨header.kind, header.length, .Plaintext, .Plaintext⟩, wire)
  | .Protected epoch traffic =>
    Primary .Regular epoch wire traffic.exhausted (cleartext traffic decrypt wire)
      (onRegularFailure r wire) result

theorem regular_agrees (inst : Aead A) (r : Read A S) (decrypt : Decrypt)
    (crypto : RegularOpens inst r decrypt) (wire : Slice U8) (header : Header)
    (extent : header.length.val + 5 = wire.length) :
    Read.inspect_regular inst r header wire ⦃ result => regularResult r decrypt header wire result ⦄ := by
  cases key : r.key with
  | Plaintext => simp [Read.inspect_regular, regularResult, key]
  | Protected epoch traffic =>
    simpa only [regularResult, key] using
      inspect_regular inst r traffic epoch key decrypt (crypto _ _ key) wire header extent

/-- Exact disposition of the checked record under regular, accepted early
and rejected early processing. Trial skipping is available only after failed
authentication. Each result reports whether and under which key the content
authenticated, leaving nonce commitment to the delivery stage. -/
def inspectResult (r : Read A S) (early regular : Decrypt) (header : Header) (wire : Slice U8)
    (result : BodyCheck × Slice U8) : Prop :=
  match r.early, r.early_key with
  | .Accepted, some traffic =>
    Primary .Early .Early wire traffic.exhausted (cleartext traffic early wire)
      (fun result => result.1 = .Fatal 20#u8 ∧ result.2.length = wire.length) result
  | _, _ => regularResult r regular header wire result

theorem inspect_body (inst : Aead A) (r : Read A S) (early regular : Decrypt)
    (earlyCrypto : ∀ key, r.early_key = some key → Open.Opens inst key.aead key.expansion.val early)
    (regularCrypto : RegularOpens inst r regular) (wire : Slice U8) (header : Header)
    (extent : header.length.val + 5 = wire.length) :
    Read.inspect_body inst r header wire ⦃ result => inspectResult r early regular header wire result ⦄ := by
  cases mode : r.early with
  | Regular | SkipBeforeServerHello | TrialAfterServerHello =>
    all_goals simpa only [Read.inspect_body, inspectResult, mode] using
      regular_agrees inst r regular regularCrypto wire header extent
  | Accepted =>
    cases key : r.early_key with
    | none =>
      simpa only [Read.inspect_body, inspectResult, mode, key] using
        regular_agrees inst r regular regularCrypto wire header extent
    | some key' =>
      simpa only [Read.inspect_body, inspectResult, mode, key] using
        inspect_early S inst key' early (earlyCrypto _ key) wire header.length extent

/-- A body ready under the regular direction is resealed by that direction
to the received record, and its length is unchanged. -/
theorem inspect_regular_reseal (inst : Aead A) (r : Read A S) (regular : Decrypt)
    (regularCrypto : RegularOpens inst r regular) (wire : Slice U8) (header : Header)
    (extent : header.length.val + 5 = wire.length) (content : RecordContent) (edited : Slice U8)
    (ran : Read.inspect_regular inst r header wire = ok (.Ready content, edited)) :
    Read.reseal inst r content.opened_with edited = ok wire ∧ edited.length = wire.length := by
  unfold Read.inspect_regular at ran
  cases key : r.key with
  | Plaintext =>
    simp only [key, Result.ok.injEq, Prod.mk.injEq, BodyCheck.Ready.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨rfl, rfl⟩
  | Protected epoch traffic =>
    simp only [key] at ran
    cases inspected : Traffic.inspect_ciphertext inst traffic wire header.length using Result.cases with
    | vis _ _ | div => simp [inspected] at ran
    | ret result =>
      obtain ⟨verdict, out⟩ := result
      simp only [inspected, bind_ok] at ran
      cases verdict with
      | Ok opened =>
        simp at ran
        obtain ⟨rfl, rfl⟩ := ran
        simp only [Read.reseal, key]
        exact Open.inspect_ciphertext_reseal inst traffic regular (regularCrypto _ _ key) wire
          header.length extent opened out inspected
      | Err error =>
        cases error <;> simp [read.inner_alert] at ran
        all_goals (split at ran <;> simp at ran)

/-- A body ready under the accepted early direction is resealed by that
direction to the received record, and its length is unchanged. -/
theorem inspect_early_reseal (inst : Aead A) (r : Read A S) (traffic : Traffic A)
    (earlyKey : r.early_key = some traffic) (decrypt : Decrypt)
    (crypto : Open.Opens inst traffic.aead traffic.expansion.val decrypt) (wire : Slice U8)
    (n : Usize) (extent : n.val + 5 = wire.length) (content : RecordContent) (edited : Slice U8)
    (ran : Read.inspect_early S inst traffic n wire = ok (.Ready content, edited)) :
    Read.reseal inst r content.opened_with edited = ok wire ∧ edited.length = wire.length := by
  unfold Read.inspect_early at ran
  cases inspected : Traffic.inspect_ciphertext inst traffic wire n using Result.cases with
  | vis _ _ | div => simp [inspected] at ran
  | ret result =>
    obtain ⟨verdict, out⟩ := result
    simp only [inspected, bind_ok] at ran
    cases verdict with
    | Ok opened =>
      simp at ran
      obtain ⟨rfl, rfl⟩ := ran
      simp only [Read.reseal, earlyKey]
      exact Open.inspect_ciphertext_reseal inst traffic decrypt crypto wire n extent opened out inspected
    | Err error =>
      cases error <;> simp [read.inner_alert] at ran

/-- Deferring a record opened in place reseals it in its owner: the caller
gets back the exact input it submitted, with no copy. -/
theorem defer_checked {B P E : Type} {T N : Usize} (inst : Aead A)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (rust : ReadHeader.Endpoint B A S P E T N)
    (session : Session (Connection B (Write A (Read A S))) P T) (openRust : rust.read = .Open session)
    (wire : fictionet_core.piece.Piece B) (held : Owned.RangeBorrow reader writer wire)
    (content : RecordContent) (edited : Slice U8) (kept : edited.length = held.wire.length)
    (resealed : Read.reseal inst session.state.state.state content.opened_with edited = ok held.wire) :
    TransportSessionConnectionBWriteAReadPTOutputN.defer_record inst reader writer rust
      ⟨content, held.commit edited⟩ = ok wire := by
  obtain ⟨back, again, law⟩ := held.reborrow edited kept
  have restored : back held.wire = wire := (law held.wire rfl).trans held.unchanged
  simp [TransportSessionConnectionBWriteAReadPTOutputN.defer_record, Transport.read_state, openRust,
    again, resealed, restored]

/-- The two AEAD inputs of the translated record path are precisely the
received header and ciphertext in the engine specification. -/
theorem record_crypto_inputs (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (wire : Slice U8) (raw : Tls.TLSPlaintext)
    (decoded : TlsEngine.decodeRecord (bytes wire) = .ok raw) :
    (bytes wire).take 5 = w.header raw.ctype raw.legacyRecordVersion raw.fragment.length ∧
      (bytes wire).drop 5 = raw.fragment := by
  obtain ⟨⟨_, serialized⟩, _⟩ := TlsEngine.decodeRecord_sound decoded
  let aad := w.header raw.ctype raw.legacyRecordVersion raw.fragment.length
  have count : aad.length = 5 := by simp [aad, services.header, Tls.u16, Tls.be]
  have exactWire : aad ++ raw.fragment = bytes wire := by
    rw [show aad = _ from services.header ..]
    exact serialized
  rw [← exactWire, ← count]
  simp [aad]

def DecryptFor (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (c : TlsEngine.State)
    (t : TlsEngine.Traffic) (info : TlsEngine.SuiteInfo) : Decrypt :=
  k.aeadOpen c.suite (TlsEngine.keyBytes w k c t info)

/-- Agreement of an installed inbound key with the RFC-derived IV, exact
sequence and primitive AEAD contract. -/
structure KeyAgreement (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (c : TlsEngine.State) (t : TlsEngine.Traffic) (info : TlsEngine.SuiteInfo)
    (traffic : Traffic A) : Prop where
  suite : k.suite c.suite = some info
  count : Sequence.count traffic = t.sequence
  iv : traffic.iv.val.map byte =
    TlsEngine.expandLabel w k (if t.epoch = .early then c.earlyHash else c.hash)
      t.secret (TlsEngine.text "iv") [] (max 8 info.nonceMin)
  expansion : traffic.expansion.val = info.expansion
  opens : Open.Opens inst traffic.aead traffic.expansion.val (DecryptFor w k c t info)

theorem KeyAgreement.sequence_in_range {w : TlsEngine.Codec} {k : TlsEngine.Crypto} {inst : Aead A}
    {c : TlsEngine.State} {t : TlsEngine.Traffic} {info : TlsEngine.SuiteInfo} {traffic : Traffic A}
    (key : KeyAgreement w k inst c t info traffic) (available : traffic.exhausted = false) :
    t.sequence < 2 ^ 64 := by
  rw [← key.count]
  simpa [Sequence.count, available, U64.rMax] using traffic.sequence.lt_succ_max

theorem KeyAgreement.authenticates {w : TlsEngine.Codec} {k : TlsEngine.Crypto} {inst : Aead A}
    {c : TlsEngine.State} {t : TlsEngine.Traffic} {info : TlsEngine.SuiteInfo} {traffic : Traffic A}
    (key : KeyAgreement w k inst c t info traffic) (available : traffic.exhausted = false)
    (services : TlsEngine.RecordServicesOk w k) (wire : Slice U8) (raw : Tls.TLSPlaintext)
    (decoded : TlsEngine.decodeRecord (bytes wire) = .ok raw) :
    cleartext traffic (DecryptFor w k c t info) wire =
      k.aeadOpen c.suite (TlsEngine.keyBytes w k c t info) (TlsEngine.nonce w k c t info)
        (w.header raw.ctype raw.legacyRecordVersion raw.fragment.length) raw.fragment := by
  obtain ⟨aad, cipher⟩ := record_crypto_inputs w k services wire raw decoded
  have count : traffic.sequence.val = t.sequence := by simpa [Sequence.count, available] using key.count
  simp only [cleartext, DecryptFor, TlsEngine.nonce, aad, cipher, key.iv, count]

def AcceptedEarlyDelivery (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (c : TlsEngine.State) (raw : Tls.TLSPlaintext) (wire : Slice U8)
    (outcome : BodyCheck × Slice U8) : Prop :=
  match outcome.1 with
  | .RejectedEarly => False
  | .Ready content =>
    ∃ payload,
      Ready .Early .Early (byte content.kind) payload wire outcome ∧
      ∀ target effects,
        TlsEngine.Deliver w k cfg (TlsEngine.bumpRead cfg { c with earlySkipEnded := true })
          (byte content.kind) payload target effects → TlsEngine.ReceiveRecord w k cfg c raw target effects
  | .Fatal alert => ∀ target effects, TlsEngine.Abort w k cfg c (byte alert) target effects →
      TlsEngine.ReceiveRecord w k cfg c raw target effects

/-- Accepted early data authenticates with the early direction. A failed
open closes the connection with bad_record_mac under RFC 8446 section
4.2.10 and Appendix A.2. -/
theorem inspect_accepted_early_record (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (c : TlsEngine.State) (inst : Aead A) (r : Read A S)
    (early : Traffic A) (readEarly : TlsEngine.Traffic) (info : TlsEngine.SuiteInfo)
    (mode : r.early = .Accepted) (earlyKey : r.early_key = some early)
    (earlySpec : c.earlyRead = some readEarly) (earlyEpoch : readEarly.epoch = .early)
    (earlyAgreement : KeyAgreement w k inst c readEarly info early)
    (active : cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false)
    (services : TlsEngine.RecordServicesOk w k) (header : Header) (wire : Slice U8)
    (extent : header.length.val + 5 = wire.length)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes wire) = .ok raw)
    (checked : TlsEngine.Good (TlsEngine.recordChecks cfg c raw)) (outer : raw.ctype = 23) :
    Read.inspect_body inst r header wire ⦃ result => AcceptedEarlyDelivery w k cfg c raw wire result ⦄ := by
  obtain ⟨⟨verdict, edited⟩, ran, inspected⟩ := ok_of_spec
    (inspect_early S inst early (DecryptFor w k c readEarly info) earlyAgreement.opens wire header.length extent)
  have ran : Read.inspect_body inst r header wire = ok (verdict, edited) := by
    simpa only [Read.inspect_body, mode, earlyKey] using ran
  have selected : TlsEngine.readTraffic cfg c = readEarly := by
    simp [TlsEngine.readTraffic, active.1, active.2.1, active.2.2, earlySpec]
  have suite := earlyAgreement.suite
  rw [ran, WP.spec_ok]
  cases exhausted : early.exhausted
  case true =>
    simp only [Primary, exhausted, ↓reduceIte, Prod.mk.injEq] at inspected
    obtain ⟨rfl, _⟩ := inspected
    have count : readEarly.sequence = 2 ^ 64 := by simpa [Sequence.count, exhausted] using earlyAgreement.count.symm
    intro target effects abort
    exact .exhausted _ _ _ _ (by rw [selected, count]) (by simpa [byte] using abort)
  case false =>
    have available := earlyAgreement.sequence_in_range exhausted
    have openEq := earlyAgreement.authenticates exhausted services wire raw decoded
    dsimp only [Primary] at inspected
    simp only [exhausted, Bool.false_eq_true, ↓reduceIte, openEq] at inspected
    generalize dec : k.aeadOpen c.suite (TlsEngine.keyBytes w k c readEarly info)
        (TlsEngine.nonce w k c readEarly info) (w.header raw.ctype raw.legacyRecordVersion raw.fragment.length)
        raw.fragment = clear at inspected
    cases clear with
    | none =>
      obtain ⟨rfl, _⟩ := inspected
      have notSkip : ¬ TlsEngine.Skippable cfg c raw := by
        intro skip
        have rejected := skip.2.2.1
        rw [active.2.1] at rejected
        cases rejected
      intro target effects abort
      exact .badMac _ _ _ info _ checked outer suite (by simp [selected, earlyEpoch])
        notSkip (by rwa [selected]) (by simpa [byte] using abort)
    | some clear =>
      by_cases large : 16385 < clear.length
      · simp only [large, ↓reduceIte] at inspected
        subst verdict
        intro target effects abort
        exact .badInner _ _ _ info clear 22 _ checked outer suite (by rwa [selected])
          (by simp [large]) (by simpa [byte] using abort)
      · simp only [large, ↓reduceIte] at inspected
        cases split : TlsEngine.splitInner clear with
        | none =>
          simp only [split] at inspected
          subst verdict
          intro target effects abort
          exact .badInner _ _ _ info clear 10 _ checked outer suite (by rwa [selected])
            (by simp [large, split]) (by simpa [byte] using abort)
        | some inner =>
          rcases inner with ⟨kind, payload⟩
          simp only [split] at inspected
          obtain ⟨content, rfl, picked, atEpoch, tag, size, oldLen, octets⟩ := inspected
          refine ⟨payload, ⟨content, rfl, picked, atEpoch, rfl, size, oldLen, octets⟩, ?_⟩
          intro target effects delivers
          rw [tag] at delivers
          exact .encrypted _ _ _ info clear payload kind _ checked outer suite (by simp [selected, earlyEpoch])
            (by rwa [selected]) (by rwa [selected]) (Nat.le_of_not_gt large) split delivers

/-- What remains after opening a regular protected record. The ready case
supplies the exact content and state seen by `Deliver`. Fatal results take
the corresponding record abort, and a rejected early record supplies the
failed trial required to charge the skip budget. -/
def RegularDelivery (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (c : TlsEngine.State) (raw : Tls.TLSPlaintext) (wire : Slice U8) (epoch : Epoch)
    (outcome : BodyCheck × Slice U8) : Prop :=
  match outcome.1 with
  | .Ready content =>
    ∃ payload, Ready .Regular epoch (byte content.kind) payload wire outcome ∧
      ∀ target effects,
        TlsEngine.Deliver w k cfg (TlsEngine.bumpRead cfg { c with earlySkipEnded := true })
          (byte content.kind) payload target effects →
        TlsEngine.ReceiveRecord w k cfg c raw target effects
  | .RejectedEarly =>
    outcome.2.length = wire.length ∧ TlsEngine.Skippable cfg c raw ∧
    ∀ info, k.suite c.suite = some info →
      k.aeadOpen c.suite (TlsEngine.keyBytes w k c c.read info) (TlsEngine.nonce w k c c.read info)
        (w.header raw.ctype raw.legacyRecordVersion raw.fragment.length) raw.fragment = none
  | .Fatal alert => ∀ target effects, TlsEngine.Abort w k cfg c (byte alert) target effects →
      TlsEngine.ReceiveRecord w k cfg c raw target effects

theorem inspect_regular_record (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (c : TlsEngine.State) (inst : Aead A) (r : Read A S) (epoch : Epoch) (traffic : Traffic A)
    (key : r.key = .Protected epoch traffic) (info : TlsEngine.SuiteInfo)
    (agrees : KeyAgreement w k inst c c.read info traffic)
    (services : TlsEngine.RecordServicesOk w k) (header : Header) (wire : Slice U8)
    (extent : header.length.val + 5 = wire.length)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes wire) = .ok raw)
    (checked : TlsEngine.Good (TlsEngine.recordChecks cfg c raw)) (outer : raw.ctype = 23)
    (protected_ : c.read.epoch ≠ .plaintext)
    (regular : ¬ (cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false))
    (trial : r.early = .TrialAfterServerHello ↔ TlsEngine.Skippable cfg c raw) :
    Read.inspect_regular inst r header wire ⦃ result => RegularDelivery w k cfg c raw wire epoch result ⦄ := by
  obtain ⟨⟨verdict, edited⟩, ran, agreesBody⟩ := ok_of_spec
    (inspect_regular inst r traffic epoch key (DecryptFor w k c c.read info) agrees.opens wire header extent)
  have selected : TlsEngine.readTraffic cfg c = c.read := by simp [TlsEngine.readTraffic, regular]
  rw [ran, WP.spec_ok]
  cases exhausted : traffic.exhausted
  case true =>
    simp only [Primary, exhausted, ↓reduceIte, Prod.mk.injEq] at agreesBody
    obtain ⟨rfl, _⟩ := agreesBody
    have count : c.read.sequence = 2 ^ 64 := by simpa [Sequence.count, exhausted] using agrees.count.symm
    intro target effects abort
    exact .exhausted _ _ _ _ (by rw [selected, count]) (by simpa [byte] using abort)
  case false =>
    have available := agrees.sequence_in_range exhausted
    have openEq := agrees.authenticates exhausted services wire raw decoded
    dsimp only [Primary] at agreesBody
    simp only [exhausted, Bool.false_eq_true, ↓reduceIte] at agreesBody
    rw [openEq] at agreesBody
    generalize dec : k.aeadOpen c.suite (TlsEngine.keyBytes w k c c.read info)
        (TlsEngine.nonce w k c c.read info) (w.header raw.ctype raw.legacyRecordVersion raw.fragment.length)
        raw.fragment = clear at agreesBody
    cases clear with
    | none =>
      cases mode : r.early
      case TrialAfterServerHello =>
        simp only [onRegularFailure, mode] at agreesBody
        obtain ⟨rfl, sized⟩ := agreesBody
        refine ⟨sized, trial.mp mode, fun other lookup => ?_⟩
        cases Option.some.inj (lookup.symm.trans agrees.suite)
        exact dec
      all_goals
        simp only [onRegularFailure, mode] at agreesBody
        obtain ⟨rfl, _⟩ := agreesBody
        have notSkip : ¬ TlsEngine.Skippable cfg c raw := fun h => by cases mode.symm.trans (trial.mpr h)
        intro target effects abort
        apply TlsEngine.ReceiveRecord.badMac c target raw info effects checked outer agrees.suite
          (selected ▸ protected_) notSkip _ (by simpa [byte] using abort)
        rwa [selected]
    | some clear =>
      by_cases large : 16385 < clear.length
      · simp only [large, ↓reduceIte] at agreesBody
        subst verdict
        intro target effects abort
        exact .badInner _ _ _ info clear 22 _ checked outer agrees.suite (by rwa [selected])
          (by simp [large]) (by simpa [byte] using abort)
      · simp only [large, ↓reduceIte] at agreesBody
        cases split : TlsEngine.splitInner clear with
        | none =>
          simp only [split] at agreesBody
          subst verdict
          intro target effects abort
          exact .badInner _ _ _ info clear 10 _ checked outer agrees.suite (by rwa [selected])
            (by simp [large, split]) (by simpa [byte] using abort)
        | some inner =>
          rcases inner with ⟨kind, payload⟩
          simp only [split] at agreesBody
          obtain ⟨content, rfl, picked, atEpoch, tag, size, oldLen, octets⟩ := agreesBody
          refine ⟨payload, ⟨content, rfl, picked, atEpoch, rfl, size, oldLen, octets⟩, ?_⟩
          intro target effects delivers
          rw [tag] at delivers
          exact .encrypted _ _ _ info clear payload kind _ checked outer agrees.suite
            (by rwa [selected]) (by rwa [selected]) (by rwa [selected]) (Nat.le_of_not_gt large) split delivers

section OwnedRegular

open fictionet_core.piece (Piece)
open ReadHeader (Endpoint ReadRest)
open EarlySkip (SkipRest countWrite)

variable {B P E : Type} {T N : Usize} {cfg : TlsEngine.Config}
  {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A (Read A S) → tickets.Tickets P T → TlsEngine.State → Prop}
  {other : E → TlsEngine.Effect} {rust : Endpoint B A S P E T N} {spec : TlsEngine.Endpoint}

/-- The checked plaintext path preserves the endpoint and original backing.
The narrowed body supplies the exact content of the spec's plaintext record. -/
theorem receive_checked_plaintext (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (session : Session (Connection B (Write A (Read A S))) P T) (openRust : rust.read = .Open session)
    (key : session.state.state.state.key = .Plaintext)
    (earlyOff : session.state.state.state.early ≠ .Accepted ∨ session.state.state.state.early_key = none)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire) (header : Header)
    (extent : header.length.val + 5 = held.wire.length)
    (checked : TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection
      (Receive.framedPlaintext header held.wire)))
    (nonCcs : byte header.kind ≠ 20) (epoch : (TlsEngine.readTraffic cfg spec.connection).epoch = .plaintext) :
    ∃ ready payload part,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust header wire =
        ok (.Ready ready, rust) ∧ ready.wire = wire ∧ ready.content.opened_with = .Plaintext ∧
      ReadyRecord.into_content reader ready = ok (ready.content, payload) ∧
      payload.bytes = wire.bytes ∧ payload.start.val = wire.start.val + 5 ∧
      Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok part ∧
      ReadyRecord.payload reader ready = ok part ∧
      Inspected inst session.state.state.state header held.wire ready.content part ∧
      TransportSessionConnectionBWriteAReadPTOutputN.defer_record inst reader writer rust ready = ok wire ∧
      ∀ d effects, TlsEngine.Deliver w k cfg spec.connection (byte ready.content.kind) (bytes part) d effects →
        TlsEngine.ReceiveRecord w k cfg spec.connection (Receive.framedPlaintext header held.wire) d effects := by
  let content : RecordContent := ⟨header.kind, header.length, .Plaintext, .Plaintext⟩
  let rx := session.state.state.state
  change rx.key = .Plaintext at key
  change rx.early ≠ .Accepted ∨ rx.early_key = none at earlyOff
  have inspection : Read.inspect_body inst rx header held.wire = ok (.Ready content, held.wire) := by
    cases mode : rx.early with
    | Accepted =>
      rcases earlyOff with no | withoutKey
      · exact (no mode).elim
      · simp [Read.inspect_body, mode, withoutKey, Read.inspect_regular, key, content]
    | Regular | SkipBeforeServerHello | TrialAfterServerHello =>
      all_goals simp [Read.inspect_body, mode, Read.inspect_regular, key, content]
  change Read.inspect_body inst session.state.state.state header held.wire = ok (.Ready content, held.wire) at inspection
  obtain ⟨body, part, extract, owner, start, _, visible, view, peeked⟩ :=
    Owned.ready_record_content held held.wire rfl content (by change 5 + header.length.val ≤ _; omega)
  have contents : bytes part = (Receive.framedPlaintext header held.wire).fragment := by
    rw [view]
    have size : header.length.val = (bytes held.wire).length - 5 := by
      simp [bytes, Slice.length] at extent ⊢
      omega
    simp [content, Open.segment, Receive.framedPlaintext, size]
  refine ⟨⟨content, wire⟩, body, part, ?_, rfl, rfl, ?_, ?_, start, visible,
    by simpa only [held.unchanged] using peeked,
    ⟨held.wire, inspection, rfl, by change 5 + header.length.val ≤ _; omega, view.symm⟩, ?_, ?_⟩
  · simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, Transport.read_state,
      openRust, held.borrowed, inspection, held.unchanged]
  · simpa only [held.unchanged] using extract
  · simpa only [held.unchanged] using owner
  · simpa only [held.unchanged] using defer_checked inst reader writer rust session openRust wire held
      content held.wire rfl (by simp [Read.reseal, content])
  · intro d effects delivers
    rw [contents] at delivers
    exact .plain _ _ _ _ nonCcs checked epoch delivers

/-- Compose regular record authentication with owned delivery staging. A
failed handshake trial or fatal record already takes its spec transition.
A ready result leaves the endpoint unchanged and retains the original
range for the subsequent `Deliver` operation. -/
theorem receive_checked_regular (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg rust spec)
    (keep : ∀ prev cache c value, rest prev cache c →
      rest (countWrite prev value) cache { c with earlySkipped := value.val })
    (session : Session (Connection B (Write A (Read A S))) P T) (openRust : rust.read = .Open session)
    (writeKey : Alerts.WriteKeyRep w k inst cfg session.state.state spec.connection)
    (epoch : Epoch) (traffic : Traffic A) (info : TlsEngine.SuiteInfo)
    (key : session.state.state.state.key = .Protected epoch traffic)
    (agrees : KeyAgreement w k inst spec.connection spec.connection.read info traffic)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes held.wire) = .ok raw)
    (header : Header) (extent : header.length.val + 5 = held.wire.length)
    (size : header.length.val = raw.fragment.length) (outer : raw.ctype = 23)
    (checked : TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection raw))
    (active : spec.connection.failed = false) (opened : spec.connection.readClosed = false)
    (reads : TlsEngine.ReadsRecords cfg spec.connection)
    (regular : ¬ (cfg.side = .server ∧ spec.connection.earlyAccepted = true ∧ spec.connection.earlyEnded = false))
    (afterHello : ¬ EarlySkip.BeforeHello cfg spec.connection raw) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust header wire =
        ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target ∧
          Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg next target
      | .Blocked _ => False
      | .Ready ready => next = rust ∧
        ready.content.opened_with = .Regular ∧ ready.content.epoch = epoch ∧
        ∃ payload part, read.ReadyRecord.into_content reader ready = ok (ready.content, payload) ∧
          payload.bytes = ready.wire.bytes ∧ payload.start.val = wire.start.val + 5 ∧
          payload.end.val = payload.start.val + ready.content.content_bytes.val ∧
          Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok part ∧
      ReadyRecord.payload reader ready = ok part ∧
          Inspected inst session.state.state.state header held.wire ready.content part ∧
          TransportSessionConnectionBWriteAReadPTOutputN.defer_record inst reader writer rust ready = ok wire ∧
          ∀ d effects,
            TlsEngine.Deliver w k cfg (TlsEngine.bumpRead cfg { spec.connection with earlySkipEnded := true })
              (byte ready.content.kind) (bytes part) d effects →
            TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects := by
  have live := rep.2.2.1.2
  rw [openRust] at live
  obtain ⟨_, _, _, _, _, _, _, _, projection, _⟩ := live
  let rx := session.state.state.state
  change ReadHeader.ReadProjection cfg rx spec.connection at projection
  have protected_ : spec.connection.read.epoch ≠ .plaintext := by
    rw [← projection.regular, key]
    exact projection.encrypted _ _ key
  have notAccepted : rx.early ≠ .Accepted := fun h => regular (projection.accepted.mp h)
  have trial := ReadHeader.trial_iff_skippable projection raw outer afterHello
  have usesRegular : Read.inspect_body inst rx header held.wire = Read.inspect_regular inst rx header held.wire := by
    cases mode : rx.early <;> simp_all [Read.inspect_body]
  obtain ⟨⟨result, edited⟩, ran, meaning⟩ := ok_of_spec
    (inspect_regular_record w k cfg spec.connection inst rx epoch traffic key info agrees services header held.wire
      extent raw decoded checked outer protected_ regular trial)
  have openedBody : Read.inspect_body inst rx header held.wire = ok (result, edited) := usesRegular.trans ran
  change Read.inspect_body inst session.state.state.state header held.wire = ok (result, edited) at openedBody
  cases result with
  | Fatal code =>
    obtain ⟨erased, effects, abort, aborted, related⟩ :=
      Alerts.abort_agrees w k services aead inst code rep active (by simpa only [openRust] using writeKey)
    have move := Receive.received active opened reads decoded (meaning _ _ aborted)
      (by simpa [TlsEngine.erase] using Control.pending_bound related)
    refine ⟨.Taken, erased, ?_, ⟨TlsEngine.erase spec.connection, effects⟩, ?_, related⟩
    · simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, Transport.read_state,
        openRust, held.borrowed, openedBody,
        TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body, abort, massert]
    · simpa [TlsEngine.erase] using move
  | RejectedEarly =>
    obtain ⟨_, skip, failed⟩ := meaning
    obtain ⟨next, target, discarded, step, related⟩ := EarlySkip.skip_after_server_hello_step w k services aead inst
      rep keep (by simpa only [openRust] using writeKey) (bytes held.wire) raw decoded header.length size
      active opened reads skip failed
    refine ⟨.Taken, next, ?_, target, step, related⟩
    simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, Transport.read_state,
      openRust, held.borrowed, openedBody, discarded]
  | Ready content =>
    obtain ⟨payload, ⟨meta', equal, picked, atEpoch, _, length, kept, octets'⟩, received⟩ := meaning
    have same : content = meta' := BodyCheck.Ready.inj equal
    subst meta'
    have fits : 5 + content.content_bytes.val ≤ held.wire.length := by
      have measure := congrArg List.length octets'
      simp [Open.segment, bytes] at measure
      change edited.val.length = held.wire.length at kept
      omega
    obtain ⟨body, view, extract, owns, start, stop, readable, bytesRead, peeked⟩ :=
      Owned.ready_record_content held edited kept content fits
    have editedFits : 5 + content.content_bytes.val ≤ edited.length := kept.symm ▸ fits
    have regularLaw : RegularOpens inst rx (DecryptFor w k spec.connection spec.connection.read info) := by
      intro e t installed
      rw [key] at installed
      cases installed
      exact agrees.opens
    obtain ⟨resealed, _⟩ := inspect_regular_reseal inst rx _ regularLaw held.wire header extent content edited ran
    refine ⟨.Ready ⟨content, held.commit edited⟩, rust, ?_, rfl, picked, atEpoch, body, view, extract,
      owns, start, stop, readable, peeked, ⟨edited, openedBody, kept, editedFits, bytesRead.symm⟩,
      defer_checked inst reader writer rust session openRust wire held content edited kept resealed, ?_⟩
    · simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, Transport.read_state,
        openRust, held.borrowed, openedBody]
    · intro d effects step
      rw [bytesRead, octets'] at step
      exact received _ _ step

/-- The accepted-early staging result also binds the decrypted bytes to
their original owner. The chosen direction determines the only sequence
update required before content delivery. -/
theorem receive_checked_early (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (rep : Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg rust spec)
    (session : Session (Connection B (Write A (Read A S))) P T) (openRust : rust.read = .Open session)
    (writeKey : Alerts.WriteKeyRep w k inst cfg session.state.state spec.connection)
    (early : Traffic A) (readEarly : TlsEngine.Traffic) (info : TlsEngine.SuiteInfo)
    (earlyKey : session.state.state.state.early_key = some early)
    (earlySpec : spec.connection.earlyRead = some readEarly)
    (earlyAgreement : KeyAgreement w k inst spec.connection readEarly info early)
    (reader : core.convert.AsRef B (Slice U8)) (writer : core.convert.AsMut B (Slice U8))
    (wire : Piece B) (held : Owned.RangeBorrow reader writer wire)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes held.wire) = .ok raw)
    (header : Header) (extent : header.length.val + 5 = held.wire.length)
    (checked : TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection raw)) (outer : raw.ctype = 23)
    (active : spec.connection.failed = false) (opened : spec.connection.readClosed = false)
    (reads : TlsEngine.ReadsRecords cfg spec.connection)
    (accepts : cfg.side = .server ∧ spec.connection.earlyAccepted = true ∧ spec.connection.earlyEnded = false) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust header wire =
        ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target ∧
          Control.Related octets (ReadRest cfg (SkipRest cfg rest)) other cfg next target
      | .Blocked _ => False
      | .Ready ready => next = rust ∧
        ∃ payload part,
          ReadyRecord.into_content reader ready = ok (ready.content, payload) ∧
          payload.bytes = ready.wire.bytes ∧ payload.start.val = wire.start.val + 5 ∧
          payload.end.val = payload.start.val + ready.content.content_bytes.val ∧
          Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader payload = ok part ∧
      ReadyRecord.payload reader ready = ok part ∧
          Inspected inst session.state.state.state header held.wire ready.content part ∧
          TransportSessionConnectionBWriteAReadPTOutputN.defer_record inst reader writer rust ready = ok wire ∧
          match ready.content.opened_with with
          | .Early => ready.content.epoch = .Early ∧ ∀ d effects,
              TlsEngine.Deliver w k cfg (TlsEngine.bumpRead cfg { spec.connection with earlySkipEnded := true })
                (byte ready.content.kind) (bytes part) d effects →
              TlsEngine.ReceiveRecord w k cfg spec.connection raw d effects
          | _ => False := by
  have live := rep.2.2.1.2
  rw [openRust] at live
  obtain ⟨_, _, _, _, _, _, _, _, projection, _⟩ := live
  let rx := session.state.state.state
  change ReadHeader.ReadProjection cfg rx spec.connection at projection
  obtain ⟨⟨result, edited⟩, ran, meaning⟩ := ok_of_spec
    (inspect_accepted_early_record w k cfg spec.connection inst rx early readEarly info
      (projection.accepted.mpr accepts) earlyKey earlySpec (projection.early_epoch _ earlySpec)
      earlyAgreement accepts services header held.wire extent raw decoded checked outer)
  change Read.inspect_body inst session.state.state.state header held.wire = ok (result, edited) at ran
  cases result with
  | RejectedEarly => exact meaning.elim
  | Fatal code =>
    obtain ⟨erased, effects, abort, aborted, related⟩ := Alerts.abort_agrees w k services aead inst code rep active
      (by simpa only [openRust] using writeKey)
    have move := Receive.received active opened reads decoded (meaning _ _ aborted)
      (by simpa [TlsEngine.erase] using Control.pending_bound related)
    refine ⟨.Taken, erased, ?_, ⟨TlsEngine.erase spec.connection, effects⟩, ?_, related⟩
    · simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, Transport.read_state,
        openRust, held.borrowed, ran, TransportSessionConnectionBWriteAReadPTOutputN.reject_checked_body,
        abort, massert]
    · simpa [TlsEngine.erase] using move
  | Ready content =>
    have staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body inst reader writer rust
        header wire = ok (.Ready ⟨content, held.commit edited⟩, rust) := by
      simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_checked_body, Transport.read_state,
        openRust, held.borrowed, ran]
    obtain ⟨payload, path⟩ := meaning
    obtain ⟨selected, epoch, _, kept, fits, octets'⟩ := path.1.narrows (by omega)
    obtain ⟨body, part, extract, owns, start, stop, visible, bytesRead, peeked⟩ :=
      Owned.ready_record_content held edited kept content fits
    have editedFits : 5 + content.content_bytes.val ≤ edited.length := kept.symm ▸ fits
    have viaEarly : Read.inspect_early S inst early header.length held.wire = ok (.Ready content, edited) := by
      have mode : session.state.state.state.early = .Accepted := projection.accepted.mpr accepts
      have keyed : session.state.state.state.early_key = some early := earlyKey
      simpa [Read.inspect_body, mode, keyed] using ran
    obtain ⟨resealed, _⟩ := inspect_early_reseal inst rx early earlyKey _ earlyAgreement.opens held.wire
      header.length extent content edited viaEarly
    refine ⟨.Ready ⟨content, held.commit edited⟩, rust, staged, rfl, body, part, extract,
      owns, start, stop, visible, peeked, ⟨edited, ran, kept, editedFits, bytesRead.symm⟩,
      defer_checked inst reader writer rust session openRust wire held content edited kept resealed, ?_⟩
    simp only [selected]
    refine ⟨epoch, ?_⟩
    intro d effects step
    rw [bytesRead, octets'] at step
    exact path.2 _ _ step

end OwnedRegular

section Witness

def trialAead : Aead Bool where
  expansion _ := ok 0#usize
  «seal» _ _ wire _ := ok wire
  «open» enabled _ wire _ := ok (enabled, wire)

private def trialDecrypt (enabled : Bool) : Decrypt := fun _ _ cipher =>
  if enabled then some cipher else none

private theorem trial_opens (enabled : Bool) : Open.Opens trialAead enabled 0 (trialDecrypt enabled) := by
  constructor
  · intro _ wire inner extent
    have size : ((bytes wire).drop 5).length = inner.val := by
      simp [bytes, Slice.length] at extent ⊢
      omega
    cases enabled <;> simp [trialAead, trialDecrypt, Open.segment, List.take_of_length_le size.le]
  · intro _ _ cipher clear equal
    cases enabled <;> simp [trialDecrypt] at equal
    simp [equal]
  · intro _ wire _ out _ ran
    simp only [trialAead, Result.ok.injEq, Prod.mk.injEq] at ran ⊢
    exact ran.2.symm

def alertWire : Slice U8 :=
  Slice.from [23#u8, 3#u8, 3#u8, 0#u8, 4#u8, 1#u8, 0#u8, 21#u8, 0#u8] (by scalar_tac)

/-- The accepted early key rejects a padded alert that its installed
handshake key would authenticate. The translated decoder and key selection
return bad_record_mac over a body of the same length. -/
theorem early_bad_mac_witness :
    ∃ r : Read Bool Unit, ∃ (header : Header) (result : BodyCheck × Slice U8),
      r.early = .Accepted ∧ r.early_key.isSome = true ∧
      record.decode alertWire = ok (.Ok header) ∧
      Read.inspect_body trialAead r header alertWire = ok result ∧
      result.1 = .Fatal 20#u8 ∧ result.2.length = alertWire.length := by
  let iv := Array.repeat 12#usize 0#u8
  let early : Traffic Bool := ⟨false, iv, 0#u64, .SequenceSpace, 0#usize, false⟩
  let regular : Traffic Bool := ⟨true, iv, 0#u64, .SequenceSpace, 0#usize, false⟩
  let r : Read Bool Unit := ⟨.Protected .Handshake regular, some early, .Accepted, 0#u64, 0#u64, ()⟩
  have earlyLaw : ∀ key, r.early_key = some key →
      Open.Opens trialAead key.aead key.expansion.val (trialDecrypt false) := by
    intro key agrees
    have same : early = key := Option.some.inj agrees
    subst key
    exact trial_opens false
  have regularLaw : RegularOpens trialAead r (trialDecrypt true) := by
    intro epoch key agrees
    have same : regular = key := (ReadKey.Protected.inj agrees).2
    subst key
    exact trial_opens true
  obtain ⟨out, ranDecode, meaning, measured⟩ := ok_of_spec (decode_agrees alertWire)
  have raw : TlsEngine.decodeRecord (bytes alertWire) = .ok ⟨23, 771, [1, 0, 21, 0]⟩ := by
    decide +kernel
  rw [raw] at meaning
  obtain ⟨header, rfl⟩ : ∃ header, out = .Ok header := by
    cases out with
    | Ok header => exact ⟨header, rfl⟩
    | Err error => cases error <;> simp [frame] at meaning
  have extent : header.length.val + 5 = alertWire.length := by
    have length : (bytes alertWire).length = 9 := by decide +kernel
    have size : alertWire.length = 9 := by decide +kernel
    have h := measured header rfl
    omega
  obtain ⟨result, ran, agreed⟩ := ok_of_spec
    (inspect_body trialAead r (trialDecrypt false) (trialDecrypt true) earlyLaw regularLaw
      alertWire header extent)
  exact ⟨r, header, result, rfl, rfl, ranDecode, ran,
    by simpa [inspectResult, r, Primary, early, cleartext, trialDecrypt] using agreed⟩

end Witness

end TlsRust.ReadBody

#print axioms TlsRust.ReadBody.inspect_regular
#print axioms TlsRust.ReadBody.inspect_body
#print axioms TlsRust.ReadBody.record_crypto_inputs
#print axioms TlsRust.ReadBody.inspect_accepted_early_record
#print axioms TlsRust.ReadBody.inspect_regular_record
#print axioms TlsRust.ReadBody.receive_checked_regular
#print axioms TlsRust.ReadBody.receive_checked_plaintext
#print axioms TlsRust.ReadBody.receive_checked_early
#print axioms TlsRust.ReadBody.early_bad_mac_witness
