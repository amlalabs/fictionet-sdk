import TlsRustCloseReceive
import TlsRustReadBody

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control delivery read record transport write
open fictionet_core.piece (Piece)
open TlsRust.Delivery (Endpoint)
open TlsRust.RecordIntake (deliveryState)
open TlsEngine (Codec Config Crypto Deliver Good ReceiveRecord State SuiteInfo Transition)

namespace TlsRust.ApplicationReceive

private def openWith (w : Codec) (k : Crypto) (c : State) (traffic : TlsEngine.Traffic)
    (raw : Tls.TLSPlaintext) (info : SuiteInfo) : Option Tls.Bytes :=
  k.aeadOpen c.suite (TlsEngine.keyBytes w k c traffic info) (TlsEngine.nonce w k c traffic info)
    (w.header raw.ctype raw.legacyRecordVersion raw.fragment.length) raw.fragment

private abbrev regularOpen (w : Codec) (k : Crypto) (c : State) :=
  openWith w k c c.read

/-- The framing and authentication facts for the selected read direction. -/
structure AuthenticatedRecord (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (raw : Tls.TLSPlaintext) (kind : UInt8) (payload : Tls.Bytes) : Prop where
  outer : raw.ctype = 23
  checks : Good (TlsEngine.recordChecks cfg c raw)
  protected_ : (TlsEngine.readTraffic cfg c).epoch ≠ .plaintext
  sequence : (TlsEngine.readTraffic cfg c).sequence < 2 ^ 64
  noSkip : TlsEngine.Skippable cfg c raw →
    ¬ (c.serverHello = none ∨ c.read.sequence < 2 ^ 64 ∧ ∀ info, k.suite c.suite = some info → regularOpen w k c raw info = none)
  opened : ∃ info clear, k.suite c.suite = some info ∧
    openWith w k c (TlsEngine.readTraffic cfg c) raw info = some clear ∧
    clear.length ≤ 16385 ∧ TlsEngine.splitInner clear = some (kind, payload)

/-- Facts established by framing and authenticated opening of a regular
protected record. A skippable regular-key record comes after ServerHello
and can only be skipped when the same authentication attempt fails. -/
structure RegularRecord (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (raw : Tls.TLSPlaintext) (kind : UInt8) (payload : Tls.Bytes) : Prop where
  outer : raw.ctype = 23
  checks : Good (TlsEngine.recordChecks cfg c raw)
  protected_ : c.read.epoch ≠ .plaintext
  sequence : c.read.sequence < 2 ^ 64
  regular : ¬ (cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false)
  afterHello : TlsEngine.Skippable cfg c raw → c.serverHello ≠ none
  opened : ∃ info clear, k.suite c.suite = some info ∧ regularOpen w k c raw info = some clear ∧
    clear.length ≤ 16385 ∧ TlsEngine.splitInner clear = some (kind, payload)

/-- A protected record that authenticates has precisely the receive results
of delivering that plaintext with its selected nonce advanced. -/
theorem authenticated_receive_iff (w : Codec) (k : Crypto) (cfg : Config) (c d : State)
    (raw : Tls.TLSPlaintext) (kind : UInt8) (payload : Tls.Bytes) (out : List TlsEngine.Effect)
    (checked : AuthenticatedRecord w k cfg c raw kind payload) :
    ReceiveRecord w k cfg c raw d out ↔ Deliver w k cfg (TlsEngine.bumpRead cfg { c with earlySkipEnded := true }) kind payload d out := by
  obtain ⟨info, clear, suite, opened, size, inner⟩ := checked.opened
  have noFault := (TlsEngine.fault_eq_none _).mpr checked.checks
  have exactOpen (i : SuiteInfo) (found : k.suite c.suite = some i) :
      k.aeadOpen c.suite (TlsEngine.keyBytes w k c (TlsEngine.readTraffic cfg c) i)
        (TlsEngine.nonce w k c (TlsEngine.readTraffic cfg c) i)
        (w.header raw.ctype raw.legacyRecordVersion raw.fragment.length) raw.fragment = some clear := by
    have same := Option.some.inj (found.symm.trans suite)
    subst i
    exact opened
  constructor
  · intro received
    cases received
    case ccs => exact ((by decide : (23 : UInt8) ≠ 20) (checked.outer.symm.trans (by assumption))).elim
    case plain => exact (checked.protected_ (by assumption)).elim
    case encrypted i clear' _ _ found _ _ _ inner' _ _ opened' delivered =>
      have eqClear := Option.some.inj (opened'.symm.trans (exactOpen i found))
      subst clear'
      have eqInner := Option.some.inj (inner'.symm.trans inner)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eqInner
      exact delivered
    case badHeader =>
      obtain ⟨_, bad⟩ : ∃ a, TlsEngine.fault (TlsEngine.recordChecks cfg c raw) = some a := ⟨_, by assumption⟩
      rw [noFault] at bad
      contradiction
    case badMac i found _ _ _ _ rejected _ =>
      rw [exactOpen i found] at rejected
      contradiction
    case badInner i clear' _ found bad _ _ opened' _ =>
      have eqClear := Option.some.inj (opened'.symm.trans (exactOpen i found))
      subst clear'
      simp [Nat.not_lt_of_ge size, inner] at bad
    case skip => exact (checked.noSkip (by assumption) (by assumption)).elim
    case skipExceeded => exact (checked.noSkip (by assumption) (by assumption)).elim
    case exhausted =>
      have ended : 2 ^ 64 ≤ (TlsEngine.readTraffic cfg c).sequence := by assumption
      exact (Nat.not_le_of_gt checked.sequence ended).elim
  · intro delivery
    exact .encrypted _ _ _ info clear payload kind _ checked.checks checked.outer suite
      checked.protected_ checked.sequence
      (exactOpen info suite) size inner delivery

/-- A successful regular-key open excludes even a post-ServerHello
rejected-early skip, because the two paths require opposite outcomes from
the same authentication attempt. -/
theorem regular_receive_iff (w : Codec) (k : Crypto) (cfg : Config) (c d : State)
    (raw : Tls.TLSPlaintext) (kind : UInt8) (payload : Tls.Bytes) (out : List TlsEngine.Effect)
    (checked : RegularRecord w k cfg c raw kind payload) :
    ReceiveRecord w k cfg c raw d out ↔ Deliver w k cfg (deliveryState cfg c .Regular) kind payload d out := by
  have selected : TlsEngine.readTraffic cfg c = c.read := by
    simp [TlsEngine.readTraffic, checked.regular]
  apply authenticated_receive_iff
  refine ⟨checked.outer, checked.checks, by simpa only [selected] using checked.protected_,
    by simpa only [selected] using checked.sequence, ?_, by simpa only [selected] using checked.opened⟩
  intro skip condition
  obtain ⟨info, clear, suite, opened, _, _⟩ := checked.opened
  have decrypt := (condition.resolve_left (checked.afterHello skip)).2 info suite
  rw [opened] at decrypt
  contradiction

/-- Successful translated opening supplies the receive facts, including an
in-range counter, the actual cipher invocation and the authenticated bytes. -/
theorem regular_record_of_inspection (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    {A S : Type} (inst : Aead A) (rx : Read A S) (traffic : Traffic A) (epoch : handshake.Epoch)
    (installed : rx.key = .Protected epoch traffic) (info : SuiteInfo)
    (key : ReadBody.KeyAgreement w k inst c c.read info traffic)
    (services : TlsEngine.RecordServicesOk w k) (wire : Slice U8) (header : Header)
    (extent : header.length.val + 5 = wire.length)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes wire) = .ok raw)
    (checks : Good (TlsEngine.recordChecks cfg c raw)) (outer : raw.ctype = 23)
    (protected_ : c.read.epoch ≠ .plaintext)
    (regular : ¬ (cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false))
    (afterHello : TlsEngine.Skippable cfg c raw → c.serverHello ≠ none)
    (content : RecordContent) (edited : Slice U8)
    (ran : Read.inspect_regular inst rx header wire = ok (.Ready content, edited)) :
    ∃ payload, ReadBody.Ready .Regular epoch (byte content.kind) payload wire (.Ready content, edited) ∧
      RegularRecord w k cfg c raw (byte content.kind) payload := by
  have inspected := ReadBody.inspect_regular inst rx traffic epoch installed _ key.opens wire header extent
  rw [ran, WP.spec_ok] at inspected
  cases exhausted : traffic.exhausted
  case true => simp [ReadBody.Primary, exhausted] at inspected
  case false =>
    have authentic : ReadBody.cleartext traffic (ReadBody.DecryptFor w k c c.read info) wire =
        regularOpen w k c raw info := key.authenticates exhausted services wire raw decoded
    simp only [ReadBody.Primary, exhausted, Bool.false_eq_true, ↓reduceIte, authentic] at inspected
    cases opened : regularOpen w k c raw info with
    | none =>
      rw [opened] at inspected
      change (match rx.early with
        | .TrialAfterServerHello => BodyCheck.Ready content = .RejectedEarly ∧ edited.length = wire.length
        | _ => BodyCheck.Ready content = .Fatal 20#u8 ∧ edited.length = wire.length) at inspected
      cases mode : rx.early <;> simp [mode] at inspected
    | some clear =>
      rw [opened] at inspected
      by_cases large : 16385 < clear.length
      · simp [large] at inspected
      simp only [large, ↓reduceIte] at inspected
      cases split : TlsEngine.splitInner clear with
      | none => simp [split] at inspected
      | some inner =>
        rcases inner with ⟨kind, payload⟩
        simp only [split] at inspected
        have exactKind := (ReadBody.Ready.narrows (by omega) inspected).2.2.1
        refine ⟨payload, ?_, outer, checks, protected_, key.sequence_in_range exhausted,
          regular, afterHello, info, clear, key.suite, opened, Nat.le_of_not_gt large, ?_⟩
        · simpa only [exactKind] using inspected
        · simpa only [exactKind] using split

/-- Accepted early data supplies the exact protected delivery facts from
the translated opener. The early-acceptance flag excludes rejected-data
skipping. -/
theorem early_record_of_inspection (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    {A S : Type} (inst : Aead A) (rx : Read A S) (traffic : Traffic A)
    (mode : rx.early = .Accepted) (installed : rx.early_key = some traffic)
    (accepted : cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false)
    (epoch : (TlsEngine.readTraffic cfg c).epoch = .early) (info : SuiteInfo)
    (key : ReadBody.KeyAgreement w k inst c (TlsEngine.readTraffic cfg c) info traffic)
    (services : TlsEngine.RecordServicesOk w k) (wire : Slice U8) (header : Header)
    (extent : header.length.val + 5 = wire.length)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes wire) = .ok raw)
    (checks : Good (TlsEngine.recordChecks cfg c raw)) (outer : raw.ctype = 23)
    (content : RecordContent) (edited : Slice U8)
    (ran : Read.inspect_body inst rx header wire = ok (.Ready content, edited)) :
    ∃ payload, ReadBody.Ready .Early .Early (byte content.kind) payload wire (.Ready content, edited) ∧
      AuthenticatedRecord w k cfg c raw (byte content.kind) payload := by
  have inspected := ReadBody.inspect_early S inst traffic _ key.opens wire header.length extent
  have opened : Read.inspect_early S inst traffic header.length wire = ok (.Ready content, edited) := by
    simpa only [Read.inspect_body, mode, installed] using ran
  rw [opened, WP.spec_ok] at inspected
  cases exhausted : traffic.exhausted
  case true => simp [ReadBody.Primary, exhausted] at inspected
  case false =>
    have exactCipher := key.authenticates exhausted services wire raw decoded
    simp only [ReadBody.Primary, exhausted, Bool.false_eq_true, ↓reduceIte, exactCipher] at inspected
    change (match openWith w k c (TlsEngine.readTraffic cfg c) raw info with
      | none => BodyCheck.Ready content = .Fatal 20#u8 ∧ edited.length = wire.length
      | some clear => _) at inspected
    cases openedEarly : openWith w k c (TlsEngine.readTraffic cfg c) raw info with
    | none => simp [openedEarly] at inspected
    | some clear =>
      rw [openedEarly] at inspected
      by_cases large : 16385 < clear.length
      · simp [large] at inspected
      simp only [large, ↓reduceIte] at inspected
      cases split : TlsEngine.splitInner clear with
      | none => simp [split] at inspected
      | some inner =>
        rcases inner with ⟨kind, payload⟩
        simp only [split] at inspected
        have exactKind := (ReadBody.Ready.narrows (by omega) inspected).2.2.1
        refine ⟨payload, by simpa only [exactKind] using inspected, outer, checks,
          by simp [epoch], key.sequence_in_range exhausted, ?_,
          info, clear, key.suite, openedEarly, Nat.le_of_not_gt large, ?_⟩
        · intro skipped
          have rejected := skipped.2.2.1
          rw [accepted.2.1] at rejected
          cases rejected
        · simpa only [exactKind] using split

private theorem delivery_state {cfg : Config} {c : State}
    (other : ¬ (cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false)) :
    deliveryState cfg c .Regular = { c with read := TlsEngine.bump c.read, earlySkipEnded := true } := by
  simp [deliveryState, TlsEngine.bumpRead, other]

private theorem early_delivery_state {cfg : Config} {c : State}
    (accepted : cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false) :
    deliveryState cfg c .Early =
      { c with earlyRead := c.earlyRead.map TlsEngine.bump, earlySkipEnded := true } := by
  simp [deliveryState, TlsEngine.bumpRead, accepted.1, accepted.2.1, accepted.2.2]

private theorem application_demand (w : Codec) (k : Crypto) (cfg : Config) (c d : State)
    (payload : Tls.Bytes) (out : List TlsEngine.Effect) (active : c.readCanceled = false)
    (good : Good (TlsEngine.contentChecks w cfg c 23 payload))
    (delivered : Deliver w k cfg c 23 payload d out) :
    d.failed = c.failed ∧ out.length = 1 := by
  have noFault := (TlsEngine.fault_eq_none _).mpr good
  cases delivered
  case application => exact ⟨rfl, rfl⟩
  case canceledData =>
    have canceled : c.readCanceled = true := by assumption
    simp [active] at canceled
  case canceledRejected =>
    have canceled : c.readCanceled = true := by assumption
    simp [active] at canceled
  case rejected =>
    obtain ⟨_, bad⟩ : ∃ a, TlsEngine.fault (TlsEngine.contentChecks w cfg c 23 payload) = some a :=
      ⟨_, by assumption⟩
    rw [noFault] at bad
    contradiction

private theorem application_no_room (w : Codec) (k : Crypto) (cfg : Config) (spec : TlsEngine.Endpoint)
    (wire : Tls.Bytes) (raw : Tls.TLSPlaintext) (prepared : State) (payload : Tls.Bytes)
    (decoded : TlsEngine.decodeRecord wire = .ok raw)
    (deliver : ∀ d out, ReceiveRecord w k cfg spec.connection raw d out → Deliver w k cfg prepared 23 payload d out)
    (reading : prepared.readCanceled = false) (good : Good (TlsEngine.contentChecks w cfg prepared 23 payload))
    (preparedLive : prepared.failed = false)
    (live : spec.connection.failed = false) (open_ : spec.connection.readClosed = false)
    (noRoom : ¬ spec.output.length + 1 ≤ cfg.outputLimit) :
    ∀ target, ¬ Transition w k cfg spec (.input (.record wire)) .silent target := by
  intro target taken
  cases taken with
  | input _ _ _ _ _ moved capacity =>
    cases moved with
    | ignored _ h => simp_all
    | malformedRecord _ _ _ _ _ _ _ failed _ => rw [decoded] at failed; contradiction
    | receive _ _ r _ _ _ _ decoded' received =>
      have eq := Except.ok.inj (decoded'.symm.trans decoded)
      subst r
      obtain ⟨stillLive, slots⟩ := application_demand w k cfg prepared _ payload _ reading good (deliver _ _ received)
      exact noRoom (by simpa [TlsEngine.queueAfter, stillLive, preparedLive, slots] using capacity)

variable {A B S P : Type} {T N : Usize}
  {reader : core.convert.AsRef B (Slice U8)} {writer : core.convert.AsMut B (Slice U8)}
  {inst : Aead A}
  {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A (Read A (Receive S)) → tickets.Tickets P T → State → Prop}
  {view : Piece B → Tls.Bytes} {cfg : Config}
  {rust : Endpoint B A S P T N} {spec : TlsEngine.Endpoint}

/-- Receive a close_notify under either protected read direction. The
authenticated record fixes the delivery result and its two-slot demand. -/
theorem protected_close_step (w : Codec) (k : Crypto)
    (rep : Control.Related octets rest (CloseReceive.effect view) cfg rust spec)
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (open_ : rust.read = .Open session) (reading : TlsEngine.ReadsRecords cfg spec.connection)
    (wire : Piece B) (visible : Slice U8) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
      ok (.Ready ready, rust))
    (restored : ¬ spec.output.length + 2 ≤ cfg.outputLimit →
      TransportSessionConnectionBWriteAReadPTOutputN.restore (Receive S) P (Received B) T N
        inst reader writer ready.wire ready.saved = ok wire)
    (raw : Tls.TLSPlaintext) (level : U8) (payload : Slice U8)
    (decoded : TlsEngine.decodeRecord (bytes visible) = .ok raw)
    (peeked : ready.payload reader = ok payload) (shape : payload.val = [level, 0#u8])
    (kind : ready.content.kind = 21#u8) (selected : ready.content.opened_with ≠ .Plaintext)
    (authenticated : AuthenticatedRecord w k cfg spec.connection raw 21 [byte level, 0])
    (advanced : Read A (Receive S))
    (committed : ReadAReceive.commit inst session.state.state.state ready.content.opened_with = ok advanced)
    (noFragment : spec.connection.incomingFragment = [])
    (fragment : (alloc.vec.Vec.deref session.state.state.state.state.receiver.fragments.buffer).val = [])
    (retained : rest session.state.state session.tickets spec.connection →
      rest { session.state.state with state := advanced } session.tickets
        (CloseReceive.closed (deliveryState cfg spec.connection ready.content.opened_with))) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content reader writer inst
        rust wire = ok (result, next) ∧
      match result with
      | .Taken => ∃ target, Transition w k cfg spec (.input (.record (bytes visible))) .silent target ∧
          Control.Related octets rest (CloseReceive.effect view) cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧
          ∀ target, ¬ Transition w k cfg spec (.input (.record (bytes visible))) .silent target
      | .Handshake _ => False := by
  refine CloseReceive.close_step_after_open w k inst reader writer rep session open_ reading wire visible
    ready staged restored raw level payload decoded peeked shape kind ?_ advanced committed noFragment fragment retained
  intro d out
  cases selection : ready.content.opened_with with
  | Plaintext => exact (selected selection).elim
  | Regular | Early =>
    simpa only [selection, deliveryState] using authenticated_receive_iff w k cfg spec.connection d raw 21
      [byte level, 0] out authenticated

/-- Receive a close_notify authenticated by the regular key. If both
notifications fit, consume that key's nonce and close the read half. If
they do not fit, return the original record and unchanged endpoint, and
rule out every spec transition for that record. -/
theorem regular_close_step (w : Codec) (k : Crypto)
    (rep : Control.Related octets rest (CloseReceive.effect view) cfg rust spec)
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (open_ : rust.read = .Open session) (reading : TlsEngine.ReadsRecords cfg spec.connection)
    (wire : Piece B) (visible : Slice U8) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
      ok (.Ready ready, rust))
    (restored : ¬ spec.output.length + 2 ≤ cfg.outputLimit →
      TransportSessionConnectionBWriteAReadPTOutputN.restore (Receive S) P (Received B) T N
        inst reader writer ready.wire ready.saved = ok wire)
    (raw : Tls.TLSPlaintext) (level : U8) (payload : Slice U8)
    (decoded : TlsEngine.decodeRecord (bytes visible) = .ok raw)
    (peeked : ready.payload reader = ok payload) (shape : payload.val = [level, 0#u8])
    (kind : ready.content.kind = 21#u8) (selected : ready.content.opened_with = .Regular)
    (authenticated : RegularRecord w k cfg spec.connection raw 21 [byte level, 0])
    (advanced : Read A (Receive S))
    (committed : ReadAReceive.commit inst session.state.state.state .Regular = ok advanced)
    (noFragment : spec.connection.incomingFragment = [])
    (fragment : (alloc.vec.Vec.deref session.state.state.state.state.receiver.fragments.buffer).val = [])
    (retained : rest session.state.state session.tickets spec.connection →
      rest { session.state.state with state := advanced } session.tickets
        (CloseReceive.closed (deliveryState cfg spec.connection .Regular))) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content reader writer inst
        rust wire = ok (result, next) ∧
      match result with
      | .Taken => ∃ target, Transition w k cfg spec (.input (.record (bytes visible))) .silent target ∧
          Control.Related octets rest (CloseReceive.effect view) cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧
          ∀ target, ¬ Transition w k cfg spec (.input (.record (bytes visible))) .silent target
      | .Handshake _ => False := by
  refine CloseReceive.close_step_after_open w k inst reader writer rep session open_ reading wire visible
    ready staged restored raw level payload decoded peeked shape kind ?_ advanced ?_ noFragment fragment ?_
  · intro d out
    simpa only [selected] using regular_receive_iff w k cfg spec.connection d raw 21 [byte level, 0] out authenticated
  · simpa only [selected] using committed
  · simpa only [selected] using retained

/-- A staged regular application record takes exactly one output slot. On
success the selected read state is committed and the exact owned plaintext
appears at the tail. On refusal the original owner and endpoint are returned
and no spec transition is enabled. The payload view must follow `Piece`'s
borrowed range, and the receive component updates its own state relation. -/
theorem regular_application_step (w : Codec) (k : Crypto)
    (rep : Control.Related octets rest (CloseReceive.effect view) cfg rust spec)
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (open_ : rust.read = .Open session) (reading : TlsEngine.ReadsRecords cfg spec.connection)
    (wire : Piece B) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
      ok (.Ready ready, rust))
    (restored : ¬ spec.output.length + 1 ≤ cfg.outputLimit →
      TransportSessionConnectionBWriteAReadPTOutputN.restore (Receive S) P (Received B) T N
        inst reader writer ready.wire ready.saved = ok wire)
    (held : Owned.RangeBorrow reader writer wire) (payload : Slice U8)
    (peeked : ready.payload reader = ok payload) (owned : Piece B)
    (extracted : ReadyRecord.into_content reader ready = ok (ready.content, owned))
    (ownedView : Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader owned = ok payload)
    (payloadView : ∀ p part, Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader p = ok part → view p = bytes part)
    (classified : Receive.classify session.state.state.state.state session.state.progress
      ready.content.opened_with ready.content.kind payload = ok .Application)
    (selected : ready.content.opened_with = .Regular)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes held.wire) = .ok raw)
    (authenticated : RegularRecord w k cfg spec.connection raw 23 (bytes payload))
    (good : Good (TlsEngine.contentChecks w cfg (deliveryState cfg spec.connection .Regular) 23 (bytes payload)))
    (readingData : (deliveryState cfg spec.connection .Regular).readCanceled = false)
    (advanced : Read A (Receive S))
    (committed : ReadAReceive.commit inst session.state.state.state .Regular = ok advanced)
    (retained : rest session.state.state session.tickets spec.connection →
      rest { session.state.state with state := advanced } session.tickets (deliveryState cfg spec.connection .Regular)) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content reader writer inst
        rust wire = ok (result, next) ∧
      match result with
      | .Taken =>
          Transition w k cfg spec (.input (.record (bytes held.wire))) .silent
            ⟨deliveryState cfg spec.connection .Regular,
              spec.output ++ [.application (bytes payload) false]⟩ ∧
          Control.Related octets rest (CloseReceive.effect view) cfg next
            ⟨deliveryState cfg spec.connection .Regular,
              spec.output ++ [.application (bytes payload) false]⟩
      | .Blocked returned => returned = wire ∧ next = rust ∧
          ∀ target, ¬ Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target
      | .Handshake _ => False := by
  let c := deliveryState cfg spec.connection .Regular
  have state := delivery_state authenticated.regular
  have nonEarly : ¬ TlsEngine.earlyAllowed cfg c false := by
    simp only [c, state, TlsEngine.earlyAllowed, Bool.false_eq_true, ite_false]
    intro isEarly
    exact authenticated.regular ⟨isEarly.1, isEarly.2.1, isEarly.2.2.1⟩
  have appDelivered : Deliver w k cfg c 23 (bytes payload) c [.application (bytes payload) false] :=
    by simpa [nonEarly] using Deliver.application (k := k) c (bytes payload) good readingData
  have live := rep.2.2.1.2
  simp only [open_] at live
  have outputRoom := Control.output_room rep 1#usize
  by_cases room : spec.output.length + 1 ≤ cfg.outputLimit
  · let updated := { session with state := { session.state with state := { session.state.state with state := advanced } } }
    let afterCommit : Endpoint B A S P T N := { rust with read := .Open updated }
    have adjusted : Control.Related octets rest (CloseReceive.effect view) cfg afterCommit ⟨c, spec.output⟩ := by
      obtain ⟨cap, enough, ⟨time, _⟩, items, queued, order, cursor⟩ := rep
      obtain ⟨side, first, client, server, closed, owed, exports, other⟩ := live.2.2
      refine ⟨cap, enough, ⟨?_, ?_⟩, items, queued, order, ?_⟩
      · simpa only [c, state] using time
      · refine ⟨by simpa only [c, state] using live.1, by simpa only [c, state] using live.2.1,
          side, ?_, ?_, ?_, ?_, ?_, ?_, retained other⟩
        · simpa only [c, state, updated] using first
        · simpa only [c, state, updated] using client
        · simpa only [c, state, updated] using server
        · simpa only [c, state, updated] using closed
        · simpa only [c, state, updated, Control.HelloOwed] using owed
        · simpa only [c, state, updated, Control.ExportKeys] using exports
      · simpa only [c, state] using cursor
    obtain ⟨next, emitted, final⟩ := (Control.emit adjusted (by simpa only [c, state] using live.1)
      (.Protocol (.Application owned))).1 (by simp; omega)
    have push : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.push_received reader writer inst
        afterCommit (.Application owned) = ok next := by
      simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.push_received, emitted]
    dsimp only [afterCommit, updated] at push
    have commit : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery reader writer inst
        rust ready .Application = ok (.Taken, next) := by
      simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery,
        Transport.live_mut, open_, ReadyRecord.impl.content, selected, committed, extracted, push]
    refine ⟨.Taken, next, ?_, ?_, ?_⟩
    · simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, staged,
        TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver_with_room, Transport.read_state, open_,
        ReadyRecord.impl.content, peeked, classified, delivery.Delivery.slots, room, outputRoom, commit]
    · have received := (regular_receive_iff w k cfg _ c _ _ _ _ authenticated).mpr appDelivered
      have step := TlsEngine.Step.receive _ _ (bytes held.wire) raw _ live.1 live.2.1 reading decoded received
      simpa [TlsEngine.queueAfter, c, state, live.1] using
        (Transition.input _ _ spec.output _ _ step
          (by simpa [TlsEngine.queueAfter, c, state, live.1] using room))
    · simpa [Control.Related, TransportProofs.effect, Control.output, CloseReceive.effect,
        payloadView owned payload ownedView] using final
  · have refused := Delivery.receive_content_defers (writer := writer) wire ready staged (restored room)
      session open_ payload peeked .Application classified 1#usize rfl (by decide) (by simpa [room] using outputRoom)
    exact ⟨.Blocked wire, rust, refused, rfl, rfl,
      application_no_room w k cfg spec _ raw c _ decoded
        (fun d out => (regular_receive_iff w k cfg _ d _ _ _ out authenticated).mp)
        readingData good (by simpa only [c, state] using live.1) live.1 live.2.1 room⟩

/-- A staged 0-RTT application record consumes only the early nonce and
enqueues the exact owned payload. The new byte count is the one checked
by content classification. A full FIFO returns the original ciphertext
and endpoint, with no enabled spec transition. -/
theorem early_application_step (w : Codec) (k : Crypto)
    (rep : Control.Related octets rest (CloseReceive.effect view) cfg rust spec)
    (session : Session (Connection B (Write A (Read A (Receive S)))) P T)
    (open_ : rust.read = .Open session) (reading : TlsEngine.ReadsRecords cfg spec.connection)
    (wire : Piece B) (ready : ReadyRecord B)
    (staged : TransportSessionConnectionBWriteAReadPTOutputN.receive_record_for_delivery inst reader writer rust wire =
      ok (.Ready ready, rust))
    (restored : ¬ spec.output.length + 1 ≤ cfg.outputLimit →
      TransportSessionConnectionBWriteAReadPTOutputN.restore (Receive S) P (Received B) T N
        inst reader writer ready.wire ready.saved = ok wire)
    (held : Owned.RangeBorrow reader writer wire) (payload : Slice U8)
    (peeked : ready.payload reader = ok payload) (owned : Piece B)
    (extracted : ReadyRecord.into_content reader ready = ok (ready.content, owned))
    (ownedView : Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader owned = ok payload)
    (payloadView : ∀ p part, Piece.Insts.CoreConvertAsRefSliceU8.as_ref reader p = ok part → view p = bytes part)
    (count : U64) (classified : Receive.classify session.state.state.state.state session.state.progress
      ready.content.opened_with ready.content.kind payload = ok (.EarlyApplication count))
    (selected : ready.content.opened_with = .Early)
    (raw : Tls.TLSPlaintext) (decoded : TlsEngine.decodeRecord (bytes held.wire) = .ok raw)
    (authenticated : AuthenticatedRecord w k cfg spec.connection raw 23 (bytes payload))
    (early : TlsEngine.earlyAllowed cfg (deliveryState cfg spec.connection .Early) false)
    (accepted : cfg.side = .server ∧ spec.connection.earlyAccepted = true ∧ spec.connection.earlyEnded = false)
    (good : Good (TlsEngine.contentChecks w cfg (deliveryState cfg spec.connection .Early) 23 (bytes payload)))
    (readingData : (deliveryState cfg spec.connection .Early).readCanceled = false)
    (advanced : Read A (Receive S))
    (committed : ReadAReceive.commit inst session.state.state.state .Early = ok advanced)
    (counted : count.val = spec.connection.earlyReceived + (bytes payload).length)
    (retained : rest session.state.state session.tickets spec.connection →
      rest { session.state.state with state := { advanced with state := { advanced.state with early_received_bytes := count } } }
        session.tickets { deliveryState cfg spec.connection .Early with earlyReceived := count.val }) :
    let after := { deliveryState cfg spec.connection .Early with earlyReceived := count.val }
    ∃ result next,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content reader writer inst
        rust wire = ok (result, next) ∧
      match result with
      | .Taken =>
          Transition w k cfg spec (.input (.record (bytes held.wire))) .silent
            ⟨after, spec.output ++ [.application (bytes payload) true]⟩ ∧
          Control.Related octets rest (CloseReceive.effect view) cfg next
            ⟨after, spec.output ++ [.application (bytes payload) true]⟩
      | .Blocked returned => returned = wire ∧ next = rust ∧
          ∀ target, ¬ Transition w k cfg spec (.input (.record (bytes held.wire))) .silent target
      | .Handshake _ => False := by
  dsimp only
  let c := deliveryState cfg spec.connection .Early
  let after := { c with earlyReceived := count.val }
  have state := early_delivery_state accepted
  have earlyC : TlsEngine.earlyAllowed cfg c false := early
  have appDelivered : Deliver w k cfg c 23 (bytes payload) after [.application (bytes payload) true] := by
    simpa only [earlyC, decide_true, ↓reduceIte, after, counted, show c.earlyReceived = spec.connection.earlyReceived by
      simp only [c, state]] using Deliver.application (k := k) c (bytes payload) good readingData
  have live := rep.2.2.1.2
  simp only [open_] at live
  have livePrepared : c.failed = false := by simpa only [c, state] using live.1
  have outputRoom := Control.output_room rep 1#usize
  by_cases room : spec.output.length + 1 ≤ cfg.outputLimit
  · let countedRx := { advanced with state := { advanced.state with early_received_bytes := count } }
    let updated := { session with state := { session.state with state := { session.state.state with state := countedRx } } }
    let afterCommit : Endpoint B A S P T N := { rust with read := .Open updated }
    have adjusted : Control.Related octets rest (CloseReceive.effect view) cfg afterCommit ⟨after, spec.output⟩ := by
      obtain ⟨cap, enough, ⟨time, _⟩, items, queued, order, cursor⟩ := rep
      obtain ⟨side, first, client, server, closed, owed, exports, other⟩ := live.2.2
      refine ⟨cap, enough, ⟨?_, ?_⟩, items, queued, order, ?_⟩
      · simpa only [after, c, state] using time
      · refine ⟨livePrepared, by simpa only [after, c, state] using live.2.1,
          side, ?_, ?_, ?_, ?_, ?_, ?_, retained other⟩
        · simpa only [after, c, state, updated] using first
        · simpa only [after, c, state, updated] using client
        · simpa only [after, c, state, updated] using server
        · simpa only [after, c, state, updated] using closed
        · simpa only [after, c, state, updated, Control.HelloOwed] using owed
        · simpa only [after, c, state, updated, Control.ExportKeys] using exports
      · simpa only [after, c, state] using cursor
    obtain ⟨next, emitted, final⟩ := (Control.emit adjusted livePrepared
      (.Protocol (.EarlyApplication owned))).1 (by simp; omega)
    have push : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.push_received reader writer inst
        afterCommit (.EarlyApplication owned) = ok next := by
      simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.push_received, emitted]
    dsimp only [afterCommit, updated, countedRx] at push
    have commit : TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery reader writer inst
        rust ready (.EarlyApplication count) = ok (.Taken, next) := by
      simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.commit_delivery,
        Transport.live_mut, open_, ReadyRecord.impl.content, selected, committed, extracted, push]
    refine ⟨.Taken, next, ?_, ?_, ?_⟩
    · simp [TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.receive_content, staged,
        TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver,
      TransportSessionConnectionBWriteAReadAReceivePTOutputReceivedN.deliver_with_room, Transport.read_state, open_,
        ReadyRecord.impl.content, peeked, classified, delivery.Delivery.slots, room, outputRoom, commit]
    · have received := (authenticated_receive_iff w k cfg _ after _ _ _ _ authenticated).mpr appDelivered
      have step := TlsEngine.Step.receive _ _ (bytes held.wire) raw _ live.1 live.2.1 reading decoded received
      simpa [TlsEngine.queueAfter, after, c, state, live.1] using (Transition.input _ _ spec.output _ _ step
        (by simpa [TlsEngine.queueAfter, after, c, state, live.1] using room))
    · simpa [Control.Related, TransportProofs.effect, Control.output, CloseReceive.effect,
        payloadView owned payload ownedView] using final
  · have refused := Delivery.receive_content_defers (writer := writer) wire ready staged (restored room)
      session open_ payload peeked (.EarlyApplication count) classified 1#usize rfl (by decide) (by simpa [room] using outputRoom)
    exact ⟨.Blocked wire, rust, refused, rfl, rfl,
      application_no_room w k cfg spec _ raw c _ decoded
        (fun d out => (authenticated_receive_iff w k cfg _ d _ _ _ out authenticated).mp)
        readingData good livePrepared live.1 live.2.1 room⟩

#print axioms authenticated_receive_iff
#print axioms regular_receive_iff
#print axioms regular_record_of_inspection
#print axioms early_record_of_inspection
#print axioms protected_close_step
#print axioms regular_close_step
#print axioms regular_application_step
#print axioms early_application_step

end TlsRust.ApplicationReceive
