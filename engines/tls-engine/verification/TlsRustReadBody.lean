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

/-- The accepted-early fallback authenticates alerts with the regular
handshake key. Authenticated non-alert data is unexpected and unsuccessful
authentication retains the original record bytes. -/
def Fallback (wire : Slice U8) (clear : Option Tls.Bytes) (result : BodyCheck × Slice U8) : Prop :=
  match clear with
  | none => result = (.Fatal 20#u8, wire)
  | some clear =>
    if 16385 < clear.length then result.1 = .Fatal 22#u8 else
    match TlsEngine.splitInner clear with
    | none => result.1 = .Fatal 10#u8
    | some (kind, content) =>
      if kind = 21 then Ready .HandshakeAlert .Handshake 21 content wire result
      else result.1 = .Fatal 10#u8

private theorem kind_21 (kind : U8) : byte kind = 21 ↔ kind = 21#u8 := by
  constructor
  · intro eq
    have n := congrArg UInt8.toNat eq
    apply UScalar.eq_of_val_eq
    simpa using n
  · rintro rfl
    rfl

variable {A S : Type}

theorem inspect_handshake_alert (inst : Aead A) (r : Read A S) (traffic : Traffic A)
    (key : r.key = .Protected .Handshake traffic) (decrypt : Decrypt)
    (crypto : Open.Opens inst traffic.aead traffic.expansion.val decrypt)
    (wire : Slice U8) (n : Usize) (extent : n.val + 5 = wire.length) :
    Read.inspect_handshake_alert inst r n wire ⦃ result =>
      Fallback wire (if traffic.exhausted then none else cleartext traffic decrypt wire) result ⦄ := by
  obtain ⟨⟨verdict, edited⟩, ran, agrees⟩ := ok_of_spec
    (Open.inspect_ciphertext inst traffic decrypt crypto wire n extent)
  change (if traffic.exhausted then (verdict, edited) = _ else
    match cleartext traffic decrypt wire with
    | none => _
    | some clear => _) at agrees
  simp only [Read.inspect_handshake_alert, key, ran, bind_ok]
  cases exhausted : traffic.exhausted
  · simp only [exhausted, Bool.false_eq_true, ↓reduceIte] at agrees ⊢
    cases openedBy : cleartext traffic decrypt wire with
    | none =>
      simp only [openedBy, Prod.mk.injEq] at agrees
      obtain ⟨rfl, rfl⟩ := agrees
      simp [Fallback]
    | some clear =>
      simp only [openedBy] at agrees
      obtain ⟨size, _, inner⟩ := agrees
      by_cases large : 16385 < clear.length
      · simp only [large, ↓reduceIte] at inner
        subst verdict
        simp [Fallback, large]
      · simp only [large, ↓reduceIte] at inner
        cases split : TlsEngine.splitInner clear with
        | none =>
          rw [split] at inner
          subst verdict
          simp [Fallback, large, split]
        | some decoded =>
          rcases decoded with ⟨kind, content⟩
          rw [split] at inner
          obtain ⟨opened, rfl, tag, length, data⟩ := inner
          by_cases alert : kind = 21
          · have raw := (kind_21 opened.kind).mp (tag.trans alert)
            rw [length] at data
            simp [raw, Fallback, large, split, alert, Ready, length, size, data, byte]
          · have raw : opened.kind ≠ 21#u8 := fun eq => alert (tag.symm.trans ((kind_21 _).mpr eq))
            simp [raw, Fallback, large, split, alert]
  · simp only [exhausted, ↓reduceIte, Prod.mk.injEq] at agrees ⊢
    obtain ⟨rfl, rfl⟩ := agrees
    simp [Fallback]

private def onRegularFailure {A S : Type} (r : Read A S) (wire : Slice U8)
    (result : BodyCheck × Slice U8) : Prop :=
  match r.early with
  | .TrialAfterServerHello => result = (.RejectedEarly, wire)
  | _ => result = (.Fatal 20#u8, wire)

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
      simp only [openedBy, Prod.mk.injEq] at agrees
      obtain ⟨rfl, rfl⟩ := agrees
      cases mode : r.early <;> simp [mode, onRegularFailure]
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

def fallbackClear (r : Read A S) (decrypt : Decrypt) (wire : Slice U8) : Option Tls.Bytes :=
  match r.key with
  | .Protected .Handshake traffic => if traffic.exhausted then none else cleartext traffic decrypt wire
  | _ => none

/-- The regular AEAD contract, indexed by the installed key. -/
def RegularOpens (inst : Aead A) (r : Read A S) (decrypt : Decrypt) : Prop :=
  ∀ epoch traffic, r.key = .Protected epoch traffic →
    Open.Opens inst traffic.aead traffic.expansion.val decrypt

theorem fallback_agrees (inst : Aead A) (r : Read A S) (decrypt : Decrypt)
    (crypto : RegularOpens inst r decrypt) (wire : Slice U8) (n : Usize)
    (extent : n.val + 5 = wire.length) :
    Read.inspect_handshake_alert inst r n wire ⦃ result =>
      Fallback wire (fallbackClear r decrypt wire) result ⦄ := by
  cases key : r.key with
  | Plaintext => simp [Read.inspect_handshake_alert, fallbackClear, Fallback, key]
  | Protected epoch traffic =>
    cases epoch with
    | Handshake =>
      simpa only [fallbackClear, key] using
        inspect_handshake_alert inst r traffic key decrypt (crypto _ _ key) wire n extent
    | Plaintext | Early | Application =>
      simp [Read.inspect_handshake_alert, fallbackClear, Fallback, key]

/-- The early key is tried once. A second trial runs only if authentication
failed, and receives exactly the bytes passed to the first cipher. -/
theorem inspect_early (inst : Aead A) (r : Read A S) (traffic : Traffic A)
    (early regular : Decrypt) (crypto : Open.Opens inst traffic.aead traffic.expansion.val early)
    (regularCrypto : RegularOpens inst r regular) (wire : Slice U8) (n : Usize)
    (extent : n.val + 5 = wire.length) :
    Read.inspect_early inst r traffic n wire ⦃ result =>
      Primary .Early .Early wire traffic.exhausted (cleartext traffic early wire)
        (Fallback wire (fallbackClear r regular wire)) result ⦄ := by
  obtain ⟨⟨verdict, edited⟩, ran, agrees⟩ := ok_of_spec
    (Open.inspect_ciphertext inst traffic early crypto wire n extent)
  change (if traffic.exhausted then (verdict, edited) = _ else
    match cleartext traffic early wire with
    | none => _
    | some clear => _) at agrees
  simp only [Read.inspect_early, ran, bind_ok, Primary]
  cases exhausted : traffic.exhausted
  · simp only [exhausted, Bool.false_eq_true, ↓reduceIte] at agrees ⊢
    cases decrypted : cleartext traffic early wire with
    | none =>
      simp only [decrypted, Prod.mk.injEq] at agrees
      obtain ⟨rfl, same⟩ := agrees
      subst edited
      exact fallback_agrees inst r regular regularCrypto wire n extent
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
      (Fallback wire (fallbackClear r regular wire)) result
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
        inspect_early inst r key' early regular (earlyCrypto _ key) regularCrypto wire header.length extent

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

section Witness

private def trialAead : Aead Bool where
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

private def alertWire : Slice U8 :=
  Slice.from [23#u8, 3#u8, 3#u8, 0#u8, 4#u8, 1#u8, 0#u8, 21#u8, 0#u8] (by scalar_tac)

/-- Pass a real record envelope through the translated decoder and read-key
dispatch. The fixture early key fails, the handshake key accepts, and the
decoded content is the two alert octets under the handshake epoch. -/
theorem handshake_alert_witness :
    ∃ r : Read Bool Unit, ∃ (header : Header) (result : BodyCheck × Slice U8),
      r.early = .Accepted ∧
      record.decode alertWire = ok (.Ok header) ∧
      Read.inspect_body trialAead r header alertWire = ok result ∧
      Ready .HandshakeAlert .Handshake 21 [1, 0] alertWire result := by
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
  have short : ¬ 16385 < (bytes alertWire).length - 5 := by decide +kernel
  have split : TlsEngine.splitInner ((bytes alertWire).drop 5) = some (21, [1, 0]) := by decide +kernel
  exact ⟨r, header, result, rfl, ranDecode, ran,
    by simpa [inspectResult, r, Primary, early, cleartext, trialDecrypt, Fallback, fallbackClear,
      regular, short, split] using agreed⟩

end Witness

end TlsRust.ReadBody

#print axioms TlsRust.ReadBody.inspect_handshake_alert
#print axioms TlsRust.ReadBody.inspect_regular
#print axioms TlsRust.ReadBody.inspect_body
#print axioms TlsRust.ReadBody.record_crypto_inputs
#print axioms TlsRust.ReadBody.handshake_alert_witness
