import TlsRustOwned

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
          obtain ⟨opened, rfl, tag, length, data⟩ := inner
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
          obtain ⟨opened, rfl, tag, length, data⟩ := inner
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

theorem inspect_early_length (inst : Aead A) (traffic : Traffic A) (decrypt : Decrypt)
    (crypto : Open.Opens inst traffic.aead traffic.expansion.val decrypt)
    (wire : Slice U8) (width : Usize) (extent : width.val + 5 = wire.length)
    (verdict : BodyCheck) (edited : Slice U8)
    (inspected : Read.inspect_early S inst traffic width wire = ok (verdict, edited)) :
    edited.length = wire.length := by
  obtain ⟨⟨result, opened⟩, ran, meaning⟩ := ok_of_spec
    (Open.inspect_ciphertext inst traffic decrypt crypto wire width extent)
  have same : edited = opened := by
    cases result with
    | Ok content =>
      simp [Read.inspect_early, ran] at inspected
      exact inspected.2.symm
    | Err error =>
      cases error <;> simp [Read.inspect_early, ran, read.inner_alert] at inspected <;>
        exact inspected.2.symm
  rw [same]
  dsimp only at meaning
  cases exhausted : traffic.exhausted
  · simp only [exhausted, Bool.false_eq_true, ↓reduceIte] at meaning
    cases decrypted : decrypt (Tls.recordNonce (traffic.iv.val.map byte) traffic.sequence.val)
        ((bytes wire).take 5) ((bytes wire).drop 5) with
    | none => rw [decrypted] at meaning; exact meaning.2
    | some clear => rw [decrypted] at meaning; exact meaning.1
  · simp only [exhausted, ↓reduceIte, Prod.mk.injEq] at meaning
    exact congrArg Slice.length meaning.2

/-- Every verdict of the regular opener leaves a body of the received length. -/
theorem inspect_regular_length (inst : Aead A) (r : Read A S) (epoch : Epoch) (traffic : Traffic A)
    (key : r.key = .Protected epoch traffic) (decrypt : Decrypt)
    (crypto : Open.Opens inst traffic.aead traffic.expansion.val decrypt)
    (wire : Slice U8) (header : Header) (extent : header.length.val + 5 = wire.length)
    (verdict : BodyCheck) (edited : Slice U8)
    (inspected : Read.inspect_regular inst r header wire = ok (verdict, edited)) :
    edited.length = wire.length := by
  obtain ⟨⟨result, opened⟩, ran, meaning⟩ := ok_of_spec
    (Open.inspect_ciphertext inst traffic decrypt crypto wire header.length extent)
  have same : edited = opened := by
    cases result with
    | Ok content =>
      simp [Read.inspect_regular, key, ran] at inspected
      exact inspected.2.symm
    | Err error =>
      cases error <;> cases mode : r.early <;>
        simp [Read.inspect_regular, key, ran, mode, read.inner_alert] at inspected <;>
        exact inspected.2.symm
  rw [same]
  dsimp only at meaning
  cases exhausted : traffic.exhausted
  · simp only [exhausted, Bool.false_eq_true, ↓reduceIte] at meaning
    cases decrypted : decrypt (Tls.recordNonce (traffic.iv.val.map byte) traffic.sequence.val)
        ((bytes wire).take 5) ((bytes wire).drop 5) with
    | none => rw [decrypted] at meaning; exact meaning.2
    | some clear => rw [decrypted] at meaning; exact meaning.1
  · simp only [exhausted, ↓reduceIte, Prod.mk.injEq] at meaning
    exact congrArg Slice.length meaning.2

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

/-- What a transition of a protected application-data record is: its
content opened under the selected read key, the record skipped as rejected
early data, or an abort. -/
theorem protected_receive {w : TlsEngine.Codec} {k : TlsEngine.Crypto} {cfg : TlsEngine.Config}
    {c d : TlsEngine.State} {r : Tls.TLSPlaintext} {effects : List TlsEngine.Effect}
    (step : TlsEngine.ReceiveRecord w k cfg c r d effects)
    (protected_ : (TlsEngine.readTraffic cfg c).epoch ≠ .plaintext) (outer : r.ctype = 23) :
    (∃ info clear, k.suite c.suite = some info ∧ (TlsEngine.readTraffic cfg c).sequence < 2 ^ 64 ∧
      k.aeadOpen c.suite (TlsEngine.keyBytes w k c (TlsEngine.readTraffic cfg c) info)
        (TlsEngine.nonce w k c (TlsEngine.readTraffic cfg c) info)
        (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = some clear ∧
      clear.length ≤ 16385 ∧ (TlsEngine.splitInner clear).isSome) ∨
    (TlsEngine.Skippable cfg c r ∧
      (c.serverHello = none ∨ c.read.sequence < 2 ^ 64 ∧ ∀ info, k.suite c.suite = some info →
        k.aeadOpen c.suite (TlsEngine.keyBytes w k c c.read info) (TlsEngine.nonce w k c c.read info)
          (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none)) ∨
    ∃ a, TlsEngine.Abort w k cfg c a d effects := by
  cases step with
  | ccs _ ccs _ => rw [outer] at ccs; cases ccs
  | plain _ _ _ _ _ plain _ => exact absurd plain protected_
  | encrypted _ _ info clear content kind _ _ _ suite _ seq opened small split _ =>
    exact Or.inl ⟨info, clear, suite, seq, opened, small, by simp [split]⟩
  | badHeader _ _ a _ _ _ abort => exact Or.inr (Or.inr ⟨a, abort⟩)
  | badMac _ _ _ _ _ _ _ _ _ _ abort => exact Or.inr (Or.inr ⟨20, abort⟩)
  | badInner _ _ _ _ a _ _ _ _ _ _ abort => exact Or.inr (Or.inr ⟨a, abort⟩)
  | skip _ skippable _ trial _ => exact Or.inr (Or.inl ⟨skippable, trial⟩)
  | skipExceeded _ _ _ _ _ _ _ abort => exact Or.inr (Or.inr ⟨10, abort⟩)
  | exhausted _ _ _ _ abort => exact Or.inr (Or.inr ⟨80, abort⟩)

/-- A fatal verdict is the record's only outcome: the abort it names is a
transition of the record, and every transition of the record is an abort. -/
def FatalOnly (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (c : TlsEngine.State) (raw : Tls.TLSPlaintext) (alert : U8) : Prop :=
  (∀ target effects, TlsEngine.Abort w k cfg c (byte alert) target effects →
    TlsEngine.ReceiveRecord w k cfg c raw target effects) ∧
  ∀ target effects, TlsEngine.ReceiveRecord w k cfg c raw target effects →
    ∃ a, TlsEngine.Abort w k cfg c a target effects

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
  | .Fatal alert => FatalOnly w k cfg c raw alert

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
  have notSkip : ¬ TlsEngine.Skippable cfg c raw := by
    intro skip
    have rejected := skip.2.2.1
    rw [active.2.1] at rejected
    cases rejected
  have readEpoch : (TlsEngine.readTraffic cfg c).epoch ≠ .plaintext := by simp [selected, earlyEpoch]
  have onlyAborts (noOpen : ∀ clear, readEarly.sequence < 2 ^ 64 →
        k.aeadOpen c.suite (TlsEngine.keyBytes w k c readEarly info) (TlsEngine.nonce w k c readEarly info)
          (w.header raw.ctype raw.legacyRecordVersion raw.fragment.length) raw.fragment = some clear →
        clear.length ≤ 16385 → (TlsEngine.splitInner clear).isSome → False) :
      ∀ target effects, TlsEngine.ReceiveRecord w k cfg c raw target effects →
        ∃ a, TlsEngine.Abort w k cfg c a target effects := by
    intro target effects step
    rcases protected_receive step readEpoch outer with
      ⟨found, clear, lookup, seq, opened, small, split⟩ | ⟨skip, _⟩ | abort
    · cases Option.some.inj (lookup.symm.trans suite)
      rw [selected] at seq opened
      exact (noOpen clear seq opened small split).elim
    · exact (notSkip skip).elim
    · exact abort
  rw [ran, WP.spec_ok]
  cases exhausted : early.exhausted
  case true =>
    simp only [Primary, exhausted, ↓reduceIte, Prod.mk.injEq] at inspected
    obtain ⟨rfl, _⟩ := inspected
    have count : readEarly.sequence = 2 ^ 64 := by simpa [Sequence.count, exhausted] using earlyAgreement.count.symm
    refine ⟨fun target effects abort => ?_, onlyAborts (fun _ seq _ _ _ => by omega)⟩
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
      refine ⟨fun target effects abort => ?_, onlyAborts (fun other _ opened _ _ => ?_)⟩
      · exact .badMac _ _ _ info _ checked outer suite (by simp [selected, earlyEpoch])
          notSkip (by rwa [selected]) (by simpa [byte] using abort)
      · rw [dec] at opened
        cases opened
    | some clear =>
      by_cases large : 16385 < clear.length
      · simp only [large, ↓reduceIte] at inspected
        subst verdict
        refine ⟨fun target effects abort => ?_, onlyAborts (fun other _ opened small _ => ?_)⟩
        · exact .badInner _ _ _ info clear 22 _ checked outer suite (by rwa [selected])
            (by simp [large]) (by simpa [byte] using abort)
        · rw [dec] at opened
          cases opened
          omega
      · simp only [large, ↓reduceIte] at inspected
        cases split : TlsEngine.splitInner clear with
        | none =>
          simp only [split] at inspected
          subst verdict
          refine ⟨fun target effects abort => ?_, onlyAborts (fun other _ opened _ parts => ?_)⟩
          · exact .badInner _ _ _ info clear 10 _ checked outer suite (by rwa [selected])
              (by simp [large, split]) (by simpa [byte] using abort)
          · rw [dec] at opened
            cases opened
            simp [split] at parts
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
    c.read.sequence < 2 ^ 64 ∧ ∀ info, k.suite c.suite = some info →
      k.aeadOpen c.suite (TlsEngine.keyBytes w k c c.read info) (TlsEngine.nonce w k c c.read info)
        (w.header raw.ctype raw.legacyRecordVersion raw.fragment.length) raw.fragment = none
  | .Fatal alert => FatalOnly w k cfg c raw alert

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
    (afterHello : ¬ (TlsEngine.Skippable cfg c raw ∧ c.serverHello = none))
    (trial : r.early = .TrialAfterServerHello ↔ TlsEngine.Skippable cfg c raw) :
    Read.inspect_regular inst r header wire ⦃ result => RegularDelivery w k cfg c raw wire epoch result ⦄ := by
  obtain ⟨⟨verdict, edited⟩, ran, agreesBody⟩ := ok_of_spec
    (inspect_regular inst r traffic epoch key (DecryptFor w k c c.read info) agrees.opens wire header extent)
  have selected : TlsEngine.readTraffic cfg c = c.read := by simp [TlsEngine.readTraffic, regular]
  have readEpoch : (TlsEngine.readTraffic cfg c).epoch ≠ .plaintext := selected ▸ protected_
  have onlyAborts (noOpen : ∀ clear, c.read.sequence < 2 ^ 64 →
        k.aeadOpen c.suite (TlsEngine.keyBytes w k c c.read info) (TlsEngine.nonce w k c c.read info)
          (w.header raw.ctype raw.legacyRecordVersion raw.fragment.length) raw.fragment = some clear →
        clear.length ≤ 16385 → (TlsEngine.splitInner clear).isSome → False)
      (noTrial : TlsEngine.Skippable cfg c raw → c.read.sequence < 2 ^ 64 →
        k.aeadOpen c.suite (TlsEngine.keyBytes w k c c.read info) (TlsEngine.nonce w k c c.read info)
          (w.header raw.ctype raw.legacyRecordVersion raw.fragment.length) raw.fragment = none → False) :
      ∀ target effects, TlsEngine.ReceiveRecord w k cfg c raw target effects →
        ∃ a, TlsEngine.Abort w k cfg c a target effects := by
    intro target effects step
    rcases protected_receive step readEpoch outer with
      ⟨found, clear, lookup, seq, opened, small, split⟩ | ⟨skip, before | ⟨seq, failed⟩⟩ | abort
    · cases Option.some.inj (lookup.symm.trans agrees.suite)
      rw [selected] at seq opened
      exact (noOpen clear seq opened small split).elim
    · exact (afterHello ⟨skip, before⟩).elim
    · exact (noTrial skip seq (failed info agrees.suite)).elim
    · exact abort
  rw [ran, WP.spec_ok]
  cases exhausted : traffic.exhausted
  case true =>
    simp only [Primary, exhausted, ↓reduceIte, Prod.mk.injEq] at agreesBody
    obtain ⟨rfl, _⟩ := agreesBody
    have count : c.read.sequence = 2 ^ 64 := by simpa [Sequence.count, exhausted] using agrees.count.symm
    refine ⟨fun target effects abort => ?_,
      onlyAborts (fun _ seq _ _ _ => by omega) (fun _ seq _ => by omega)⟩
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
        refine ⟨sized, trial.mp mode, available, fun other lookup => ?_⟩
        cases Option.some.inj (lookup.symm.trans agrees.suite)
        exact dec
      all_goals
        simp only [onRegularFailure, mode] at agreesBody
        obtain ⟨rfl, _⟩ := agreesBody
        have notSkip : ¬ TlsEngine.Skippable cfg c raw := fun h => by cases mode.symm.trans (trial.mpr h)
        refine ⟨fun target effects abort => ?_,
          onlyAborts (fun other _ opened _ _ => ?_) (fun skip _ _ => notSkip skip)⟩
        · apply TlsEngine.ReceiveRecord.badMac c target raw info effects checked outer agrees.suite
            (selected ▸ protected_) notSkip _ (by simpa [byte] using abort)
          rwa [selected]
        · rw [dec] at opened
          cases opened
    | some clear =>
      by_cases large : 16385 < clear.length
      · simp only [large, ↓reduceIte] at agreesBody
        subst verdict
        refine ⟨fun target effects abort => ?_,
          onlyAborts (fun other _ opened small _ => ?_) (fun _ _ failed => ?_)⟩
        · exact .badInner _ _ _ info clear 22 _ checked outer agrees.suite (by rwa [selected])
            (by simp [large]) (by simpa [byte] using abort)
        · rw [dec] at opened
          cases opened
          omega
        · rw [dec] at failed
          cases failed
      · simp only [large, ↓reduceIte] at agreesBody
        cases split : TlsEngine.splitInner clear with
        | none =>
          simp only [split] at agreesBody
          subst verdict
          refine ⟨fun target effects abort => ?_,
            onlyAborts (fun other _ opened _ parts => ?_) (fun _ _ failed => ?_)⟩
          · exact .badInner _ _ _ info clear 10 _ checked outer agrees.suite (by rwa [selected])
              (by simp [large, split]) (by simpa [byte] using abort)
          · rw [dec] at opened
            cases opened
            simp [split] at parts
          · rw [dec] at failed
            cases failed
        | some inner =>
          rcases inner with ⟨kind, payload⟩
          simp only [split] at agreesBody
          obtain ⟨content, rfl, picked, atEpoch, tag, size, oldLen, octets⟩ := agreesBody
          refine ⟨payload, ⟨content, rfl, picked, atEpoch, rfl, size, oldLen, octets⟩, ?_⟩
          intro target effects delivers
          rw [tag] at delivers
          exact .encrypted _ _ _ info clear payload kind _ checked outer agrees.suite
            (by rwa [selected]) (by rwa [selected]) (by rwa [selected]) (Nat.le_of_not_gt large) split delivers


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
#print axioms TlsRust.ReadBody.early_bad_mac_witness
