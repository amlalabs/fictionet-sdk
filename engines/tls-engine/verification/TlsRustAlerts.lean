import TlsRustControl
import TlsRustSeal
import TlsSendCursor

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control transport record write
open TableProofs (ok_of_spec)

namespace TlsRust.Alerts

variable {B A S P E : Type} {T N : Usize}

abbrev Endpoint (B A S P E : Type) (T N : Usize) :=
  Transport (Session (Connection B (Write A S)) P T) (Output E) N

def plaintextAlert (level code : U8) : AlertRecord :=
  .Plaintext (Array.make 7#usize [21#u8, 3#u8, 3#u8, 0#u8, 2#u8, level, code])

theorem plaintext_wire (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (level code : U8) :
    Control.alertBytes (plaintextAlert level code) =
      w.recordBytes ⟨21, 0x0303, Tls.alertG.enc ⟨byte level, byte code⟩⟩ := by
  rw [services.recordBytes]
  simp [Control.alertBytes, plaintextAlert, Tls.tlsPlaintextG, Tls.alertG, Tls.u8, Tls.u16, Tls.be,
    List.range_succ, byte]

private def writeIv (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (c : TlsEngine.State) (t : TlsEngine.Traffic) (info : TlsEngine.SuiteInfo) : Tls.Bytes :=
  TlsEngine.expandLabel w k (if t.epoch = .early then c.earlyHash else c.hash)
    t.secret (TlsEngine.text "iv") [] (max 8 info.nonceMin)

private def encrypt (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (c : TlsEngine.State) (t : TlsEngine.Traffic)
    (info : TlsEngine.SuiteInfo) : Tls.Bytes → Tls.Bytes → Tls.Bytes → Tls.Bytes :=
  k.aeadSeal (TlsEngine.trafficSuite c t) (TlsEngine.keyBytes w k c t info)

/-- The selected direction carries the cipher inputs, sequence and budget. -/
def DirectionRep (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (key : WriteKey A) (c : TlsEngine.State) (t : TlsEngine.Traffic) : Prop :=
  match key with
  | .Plaintext => t.epoch = .plaintext
  | .Protected dir => ∃ info,
      t.epoch ≠ .plaintext ∧
      k.suite (TlsEngine.trafficSuite c t) = some info ∧
      Sequence.count dir = t.sequence ∧ Sequence.limit dir.write_limit = info.recordLimit ∧
      dir.expansion.val = info.expansion ∧ dir.iv.val.map byte = writeIv w k c t info ∧
      Seal.Seals inst dir.aead dir.expansion.val (encrypt w k c t info)

def alertKey (rust : Write A S) : WriteKey A :=
  match rust.early with
  | .Accepted traffic => .Protected traffic
  | _ => rust.key

/-- Relate the alert path to the direction chosen by the spec, including
the accepted client early-data window. -/
def WriteKeyRep (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A)
    (cfg : TlsEngine.Config) (rust : Write A S) (c : TlsEngine.State) : Prop :=
  DirectionRep w k inst (alertKey rust) c (TlsEngine.recordTraffic cfg c 21)

private def alertContent (level code : U8) : Tls.Bytes := Tls.alertG.enc ⟨byte level, byte code⟩

private def alertBudgetClosed (k : TlsEngine.Crypto) (cfg : TlsEngine.Config) (c : TlsEngine.State) : Prop :=
  let t := TlsEngine.recordTraffic cfg c 21
  t.epoch ≠ .plaintext ∧ (t.sequence ≥ 2 ^ 64 ∨
    ∀ info, k.suite (TlsEngine.trafficSuite c t) = some info → t.sequence ≥ info.recordLimit)

private theorem alert_exhausted_no_send (cfg : TlsEngine.Config) (blocked : alertBudgetClosed k cfg c)
    (level code : U8) (target : TlsEngine.State) (wire : Tls.Bytes) :
    ¬ TlsEngine.SendRecord w k cfg c 21 (alertContent level code) target wire := by
  intro sent
  cases sent with
  | plain _ epoch _ _ _ _ => exact blocked.1 epoch
  | encrypted _ info _ suite _ _ sequence budget _ _ _ _ _ =>
    exact blocked.2.elim (fun out => Nat.not_lt_of_ge out sequence)
      (fun out => Nat.not_lt_of_ge (out info suite) (by simpa using budget))

private theorem alert_limit {dir : Traffic A} (perm : Sequence.permits dir 21#u8) :
    Sequence.count dir < 2 ^ 64 := by
  have limit : Sequence.limit dir.write_limit ≤ 2 ^ 64 := by
    cases dir.write_limit with
    | SequenceSpace => rfl
    | Records n => exact Nat.le_of_lt (by simpa [Sequence.limit] using n.lt_succ_max)
  exact lt_of_lt_of_le perm.1 limit

private theorem seal_alert (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (cfg : TlsEngine.Config) (key : WriteKey A) (c : TlsEngine.State)
    (rep : DirectionRep w k inst key c (TlsEngine.recordTraffic cfg c 21)) (level code : U8) :
    (∃ wire next d,
      WriteKey.alert inst key level code = ok (some wire, next) ∧
      TlsEngine.SendRecord w k cfg c 21 (alertContent level code) d (Control.alertBytes wire) ∧
      DirectionRep w k inst next d (TlsEngine.recordTraffic cfg d 21) ∧
      (∀ dir, key = .Protected dir → ∃ dir', next = .Protected dir')) ∨
    (WriteKey.alert inst key level code = ok (none, key) ∧ alertBudgetClosed k cfg c) := by
  let t := TlsEngine.recordTraffic cfg c 21
  cases key with
  | Plaintext =>
    have epoch : t.epoch = .plaintext := rep
    refine Or.inl ⟨plaintextAlert level code, .Plaintext, c, rfl, ?_, rep, fun _ h => by cases h⟩
    rw [plaintext_wire w k services]
    exact TlsEngine.SendRecord.plain c 21 _ 0x0303
      epoch (by decide)
      (by simp [alertContent, Tls.alertG]) (Or.inl rfl)
      (by simp [TlsEngine.SendContentOk, alertContent, Tls.alertG])
  | Protected dir =>
    obtain ⟨info, epoch, suite, seq, budget, expansion, staticIv, cipher⟩ := rep
    by_cases permit : Sequence.permits dir 21#u8
    · have width := (aead _ _ suite).1
      obtain ⟨wire, next, sealed, advanced, newKey, newIv, newLimit, newWidth, wireEq⟩ :=
        Seal.protected_alert inst dir (encrypt w k c t info) cipher (by omega) permit level code
      have payload : TlsEngine.inner 21 (alertContent level code) 0 = [byte level, byte code, 21] := by
        simp [TlsEngine.inner, alertContent, Tls.alertG]
      let header := w.header 23 0x0303 (3 + info.expansion)
      have headEq : header = [23, 3, 3] ++ Tls.be 2 (3 + info.expansion) := by
        simp [header, services.header, Tls.u16, Tls.be, List.range_succ]
      let ciphertext := encrypt w k c t info (TlsEngine.nonce w k c t info) header
        (TlsEngine.inner 21 (alertContent level code) 0)
      have clen : ciphertext.length = 3 + info.expansion := by
        simpa [ciphertext, encrypt, payload] using (aead _ _ suite).2
          (TlsEngine.keyBytes w k c t info) (TlsEngine.nonce w k c t info) header
          (TlsEngine.inner 21 (alertContent level code) 0)
      have wireBytes : Control.alertBytes (.Protected wire) = w.recordBytes ⟨23, 0x0303, ciphertext⟩ := by
        change wire.val.map byte = _
        rw [wireEq, expansion, staticIv, seq, ← headEq, ← payload]
        change header ++ ciphertext = _
        simp [services.recordBytes, Tls.tlsPlaintextG, Tls.u8, clen, headEq,
          show Tls.u16 771 = [3, 3] from rfl]
      refine Or.inl ⟨.Protected wire, .Protected next, TlsEngine.bumpWrite cfg c 21, ?_, ?_, ?_, fun _ _ => ⟨next, rfl⟩⟩
      · simp [WriteKey.alert, sealed]
      · rw [wireBytes]
        refine TlsEngine.SendRecord.encrypted c 21 _ 0 info ciphertext
          suite epoch
          (by decide) (by simpa only [← seq] using alert_limit permit)
          ?_ (by simp [payload]) (by simp [alertContent, Tls.alertG]) ?_
          (by omega) (by simp [TlsEngine.SendContentOk, alertContent, Tls.alertG])
        · have available := permit.1
          simpa only [TlsEngine.recordReserve_alert, Nat.add_zero, seq, budget] using available
        · simp [ciphertext, encrypt, header, payload, t]
      · rw [TlsEngine.recordTraffic_bumpWrite]
        change DirectionRep w k inst (.Protected next) (TlsEngine.bumpWrite cfg c 21) (TlsEngine.bump t)
        have stepped : TlsEngine.bump t = { t with sequence := t.sequence + 1 } := ite_eq_right epoch
        let bumped := TlsEngine.bumpWrite cfg c 21
        have counts : bumped = { c with write := bumped.write, earlyWrite := bumped.earlyWrite } :=
          TlsEngine.sameButWrite_bumpWrite cfg c 21
        have normalHash := congrArg TlsEngine.State.hash counts
        have earlyHash := congrArg TlsEngine.State.earlyHash counts
        change (TlsEngine.bumpWrite cfg c 21).hash = c.hash at normalHash
        change (TlsEngine.bumpWrite cfg c 21).earlyHash = c.earlyHash at earlyHash
        have keyStable : encrypt w k (TlsEngine.bumpWrite cfg c 21) (TlsEngine.bump t) info =
            encrypt w k c t info := by
          simp only [encrypt, TlsEngine.trafficSuite_bumpWrite, stepped, TlsEngine.keyBytes, normalHash, earlyHash]
          rfl
        have ivStable : writeIv w k (TlsEngine.bumpWrite cfg c 21) (TlsEngine.bump t) info =
            writeIv w k c t info := by
          simp only [writeIv, stepped, normalHash, earlyHash]
        refine ⟨info, by simpa only [stepped] using epoch, ?_,
          advanced.trans (by rw [seq, TlsEngine.bump_sequence t epoch]), newLimit ▸ budget,
          by simpa [newWidth] using expansion, by simpa [newIv, ivStable] using staticIv,
          by simpa [newWidth, newKey, keyStable] using cipher⟩
        rw [TlsEngine.trafficSuite_bumpWrite, stepped]
        exact suite
    · refine Or.inr ⟨by simp [WriteKey.alert, Sequence.protect_alert_limit_refuses inst dir _ _ permit],
        epoch, Or.inr ?_⟩
      intro other same
      have eq : other = info := Option.some.inj (same.symm.trans suite)
      subst other
      simpa [Sequence.permits, seq, budget, byte] using permit

private theorem protected_alert_call (inst : Aead A) (key next : Traffic A)
    (level code : U8) (out : Option AlertRecord)
    (ran : WriteKey.alert inst (.Protected key) level code = ok (out, .Protected next)) :
    Traffic.protect_alert inst key level code = ok (out, next) := by
  let unwrap (result : Result (Option AlertRecord × WriteKey A)) : Result (Option AlertRecord × Traffic A) := do
    let (alert, selected) ← result
    match selected with
    | .Protected direction => ok (alert, direction)
    | .Plaintext => ok (alert, key)
  have roundTrip (pair : Option AlertRecord × Traffic A) :
      unwrap (let (alert, direction) := pair; ok (alert, .Protected direction)) = ok pair := by
    cases pair
    simp [unwrap]
  have flattened : unwrap (WriteKey.alert inst (.Protected key) level code) =
      Traffic.protect_alert inst key level code := by
    let wrap (pair : Option AlertRecord × Traffic A) : Result (Option AlertRecord × WriteKey A) :=
      let (alert, direction) := pair
      ok (alert, .Protected direction)
    let take (pair : Option AlertRecord × WriteKey A) : Result (Option AlertRecord × Traffic A) :=
      let (alert, direction) := pair
      match direction with
      | .Protected traffic => ok (alert, traffic)
      | .Plaintext => ok (alert, key)
    change Std.bind (Std.bind (Traffic.protect_alert inst key level code) wrap) take = _
    rw [Std.bind_assoc]
    change Std.bind (Traffic.protect_alert inst key level code) (fun pair => unwrap (wrap pair)) = _
    simp only [wrap, roundTrip, Std.bind_pure]
  have plain : unwrap (ok (out, .Protected next)) = ok (out, next) := by simp [unwrap]
  rw [← flattened, ran, plain]

private theorem alert_send (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (cfg : TlsEngine.Config) (rust : Write A S) (c : TlsEngine.State)
    (rep : WriteKeyRep w k inst cfg rust c) (level code : U8) :
    (∃ wire next d,
      Write.alert inst rust level code = ok (some wire, next) ∧
      TlsEngine.SendRecord w k cfg c 21 (alertContent level code) d (Control.alertBytes wire) ∧
      WriteKeyRep w k inst cfg next d ∧ next.state = rust.state ∧ next.canceled = rust.canceled) ∨
    (Write.alert inst rust level code = ok (none, rust) ∧ alertBudgetClosed k cfg c) := by
  rcases seal_alert w k services aead inst cfg (alertKey rust) c rep level code with
    ⟨wire, next, d, ran, sent, final, protected_⟩ | ⟨ran, blocked⟩
  · cases route : rust.early with
    | Accepted traffic =>
      have selected : alertKey rust = .Protected traffic := by simp [alertKey, route]
      obtain ⟨updated, rfl⟩ := protected_ traffic selected
      refine .inl ⟨wire, { rust with early := .Accepted updated }, d, ?_, sent, final, rfl, rfl⟩
      rw [selected] at ran
      simp [Write.alert, route, protected_alert_call _ _ _ _ _ _ ran]
    | Offered | Unavailable =>
      all_goals
        have selected : alertKey rust = rust.key := by simp [alertKey, route]
        refine .inl ⟨wire, { rust with key := next }, d, ?_, sent, ?_, rfl, rfl⟩
        · rw [selected] at ran
          simp [Write.alert, route, ran]
        · simpa [WriteKeyRep, alertKey, route] using final
  · refine .inr ⟨?_, blocked⟩
    cases rust with
    | mk key canceled state early =>
      cases early with
      | Accepted traffic =>
        have call := protected_alert_call inst traffic traffic level code none ran
        simp [Write.alert, call]
      | Offered | Unavailable =>
        all_goals
          simp only [alertKey] at ran
          simp [Write.alert, ran]

private def first (alert : FatalAlert) : List (Effect (Output E)) :=
  match alert with
  | .Wire record => [.Protocol (.Alert record)]
  | _ => []

private def closeAfter : FatalAlert → Bool
  | .Closed => false
  | _ => true

private def fatalEffects (code : U8) (alert : FatalAlert) : List (Effect (Output E)) :=
  first alert ++ [.Protocol (.Log code), .Failed code] ++
    if closeAfter alert then [.CloseWrite] else []

private def retained (items : List (Effect (Output E))) (other : E → TlsEngine.Effect)
    (alert : FatalAlert) : List (Effect (Output E)) :=
  match alert with
  | .Wire _ => items.filter (fun item => (TransportProofs.effect (Control.output other) item).isWire)
  | _ => []

private theorem finish_abort (inst : Aead A) (rust : Endpoint B A S P E T N)
    (other : E → TlsEngine.Effect) (notifies : Control.Notifies other)
    (items : List (Effect (Output E))) (queued : QueueProofs.Holds rust.output items)
    (code : U8) (alert : FatalAlert)
    (space : (retained items other alert ++ fatalEffects code alert).length ≤ N.val) :
    ∃ next, TransportSessionConnectionBWritePTOutputN.finish_abort inst rust code alert = ok next ∧
      next.read = .Failed ∧ next.now_ms = rust.now_ms ∧
      next.outgoing = ⟨alloc.vec.Vec.new _, 0#usize⟩ ∧
      QueueProofs.Holds next.output (retained items other alert ++ fatalEffects code alert) := by
  obtain ⟨empty, created, emptyQueue⟩ := QueueProofs.new_spec (Effect (Output E)) N
  let initialEffects : Result (_ × _ × Bool) := match alert with
    | .Closed => ok (rust, empty, false)
    | .Held | .Exhausted => ok (rust, empty, true)
    | .Wire wire => do
      let (q, base) ← Transport.take_records
        (Output.Insts.Fictionet_engine_tlsTransportSealed E) rust
      let q ← Transport.push_terminal base q (.Protocol (.Alert wire))
      ok (base, q, true)
  have begin_ : ∃ base q, initialEffects = ok (base, q, closeAfter alert) ∧
      base.now_ms = rust.now_ms ∧
      QueueProofs.Holds q (retained items other alert ++ first alert) := by
    cases alert with
    | Closed => exact ⟨rust, empty, rfl, rfl, emptyQueue⟩
    | Held | Exhausted => exact ⟨rust, empty, rfl, rfl, emptyQueue⟩
    | Wire wire =>
      obtain ⟨kept, output, taken, held, _⟩ := TransportProofs.take_records_spec
        (Output.Insts.Fictionet_engine_tlsTransportSealed E) (Control.output other)
        (Control.output_sealed notifies) queued
      obtain ⟨q, ran, held⟩ := TransportProofs.push_terminal { rust with output := output } kept _ held
        (.Protocol (.Alert wire)) (by simp [retained, fatalEffects, first, closeAfter] at space; omega)
      exact ⟨{ rust with output := output }, q,
        by simp [initialEffects, taken, ran, closeAfter], rfl, by simpa [retained, first] using held⟩
  obtain ⟨base, q, began, time, held⟩ := begin_
  have bound : (retained items other alert ++ first alert).length + 2 +
      (if closeAfter alert then 1 else 0) ≤ N.val := by
    cases close : closeAfter alert <;> simp [fatalEffects, close, List.length_append] at space ⊢ <;> omega
  simp only [List.length_append] at bound
  obtain ⟨q₁, logged, logHeld⟩ := TransportProofs.push_terminal base q _ held
    (.Protocol (.Log code)) (by simp only [List.length_append]; omega)
  obtain ⟨q₂, failed, failHeld⟩ := TransportProofs.push_terminal rust q₁ _ logHeld
    (.Failed code) (by simp only [List.length_append, List.length_singleton] at *; omega)
  by_cases close : closeAfter alert = true
  · obtain ⟨q₃, closed, closeHeld⟩ := TransportProofs.push_terminal rust q₂ _ failHeld
      .CloseWrite (by simp only [List.length_append, List.length_singleton] at *; simp [close] at bound; omega)
    refine ⟨{ base with read := .Failed, output := q₃, outgoing := ⟨alloc.vec.Vec.new _, 0#usize⟩ },
      ?_, rfl, time, rfl, ?_⟩
    · unfold TransportSessionConnectionBWritePTOutputN.finish_abort
      simp only [created, bind_ok]
      change (initialEffects >>= _) = _
      simp [began, logged, failed, close, closed, SendCursor.new]
    · simpa [fatalEffects, close, List.append_assoc] using closeHeld
  · have noClose : closeAfter alert = false := by simpa using close
    refine ⟨{ base with read := .Failed, output := q₂, outgoing := ⟨alloc.vec.Vec.new _, 0#usize⟩ },
      ?_, rfl, time, rfl, ?_⟩
    · unfold TransportSessionConnectionBWritePTOutputN.finish_abort
      simp only [created, bind_ok]
      change (initialEffects >>= _) = _
      simp [began, logged, failed, noClose, SendCursor.new]
    · simpa [fatalEffects, noClose, List.append_assoc] using failHeld

variable {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A S → tickets.Tickets P T → TlsEngine.State → Prop}
  {other : E → TlsEngine.Effect} {cfg : TlsEngine.Config}
  {rust : Endpoint B A S P E T N} {spec : TlsEngine.Endpoint}

/-- The closed branch needs no cipher. The open branch of this result
covers plaintext alert writes. Protected wire agreement is a separate law. -/
def PlainOrClosed (cfg : TlsEngine.Config) (rust : Endpoint B A S P E T N)
    (c : TlsEngine.State) : Prop :=
  match rust.read with
  | .Open s | .Closed s => c.writeClosed = false →
    alertKey s.state.state = .Plaintext ∧ (TlsEngine.recordTraffic cfg c 21).epoch = .plaintext
  | .Failed => True

private theorem alert_available_agrees (inst : Aead A) (rust : Write A S)
    (key : WriteKeyRep w k inst cfg rust c) :
    ∃ available, Write.alert_available inst rust = ok available ∧
      (available = true ↔ ¬ alertBudgetClosed k cfg c) := by
  have selected : Write.alert_available inst rust =
      match alertKey rust with
      | .Plaintext => ok true
      | .Protected dir => Traffic.write_available inst dir 21#u8 := by
    cases early : rust.early <;> cases selected : rust.key <;>
      simp [Write.alert_available, alertKey, early, selected]
  rw [selected]
  cases route : alertKey rust with
  | Plaintext =>
    have plain : (TlsEngine.recordTraffic cfg c 21).epoch = .plaintext := by
      simpa [WriteKeyRep, route, DirectionRep] using key
    exact ⟨true, rfl, by simp [alertBudgetClosed, plain]⟩
  | Protected dir =>
    obtain ⟨info, epoch, suite, seq, lim, _⟩ : DirectionRep w k inst (.Protected dir) c
        (TlsEngine.recordTraffic cfg c 21) := by simpa [WriteKeyRep, route] using key
    obtain ⟨allowed, ran, agrees⟩ := ok_of_spec (Sequence.write_available_agrees inst dir 21#u8)
    refine ⟨allowed, ran, agrees.trans ?_⟩
    constructor
    · intro permit blocked
      exact blocked.2.elim (fun spent => Nat.not_lt_of_ge spent (seq ▸ alert_limit permit))
        (fun spent => Nat.not_lt_of_ge (spent info suite) (by simpa [seq, lim] using permit.1))
    · intro available
      by_contra denied
      apply available
      refine ⟨epoch, Or.inr ?_⟩
      intro other same
      have equal : other = info := Option.some.inj (same.symm.trans suite)
      subst other
      simpa [Sequence.permits, seq, lim, byte] using denied

private def AbortAgreement (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (cfg : TlsEngine.Config) (inst : Aead A) (other : E → TlsEngine.Effect)
    (s : Connection B (Write A S)) (c : TlsEngine.State) (code : U8)
    (held room : Bool) : Prop :=
  (∃ alert next, ConnectionBWrite.fatal_alert inst s code held room = ok (some alert, next) ∧
    TlsEngine.Abort w k cfg c (byte code) (TlsEngine.erase c)
      ((fatalEffects (E := E) code alert).map (TransportProofs.effect (Control.output other))) ∧
    (∀ wire, alert = .Wire wire → room = true)) ∨
  (ConnectionBWrite.fatal_alert inst s code held room = ok (none, s) ∧ room = false ∧
    ∀ description d effects, TlsEngine.Abort w k cfg c description d effects →
      effects.any TlsEngine.Effect.isWire = true ∧ effects.length = 4)

private theorem fatal_selected (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (inst : Aead A) (code : U8) (s : Connection B (Write A S)) (c : TlsEngine.State)
    (writeClosed : s.progress.write_closed = c.writeClosed)
    (held room available : Bool) (heldEq : held = c.outgoing.any TlsEngine.Effect.isWire)
    (availability : Write.alert_available inst s.state = ok available)
    (budget : available = true ↔ ¬ alertBudgetClosed k cfg c)
    (send : (∃ wire next d, Write.alert inst s.state 2#u8 code = ok (some wire, next) ∧
        TlsEngine.SendRecord w k cfg { c with outgoing := [] } 21 (alertContent 2#u8 code) d
          (Control.alertBytes wire)) ∨
      (Write.alert inst s.state 2#u8 code = ok (none, s.state) ∧ alertBudgetClosed k cfg c)) :
    AbortAgreement w k cfg inst other s c code held room := by
  cases closed : c.writeClosed with
  | true => exact .inl ⟨.Closed, s, by simp [ConnectionBWrite.fatal_alert, writeClosed, closed],
      .closed c (byte code) closed, by intro wire equal; cases equal⟩
  | false =>
    cases holding : held with
    | true => exact .inl ⟨.Held, s,
        by simp [ConnectionBWrite.fatal_alert, writeClosed, closed],
        .held c (byte code) closed (holding ▸ heldEq).symm, by intro wire equal; cases equal⟩
    | false =>
      have noHeld : c.outgoing.any TlsEngine.Effect.isWire = false := heldEq.symm.trans holding
      by_cases refusal : room = false ∧ available = true
      · refine .inr ⟨by simp [ConnectionBWrite.fatal_alert, writeClosed, closed,
          availability, refusal.1, refusal.2], refusal.1, ?_⟩
        intro description d effects aborting
        cases aborting with
        | alert => exact ⟨rfl, rfl⟩
        | held _ _ h => simp [noHeld] at h
        | closed _ h => simp [closed] at h
        | exhausted _ _ epoch spent => exact (budget.mp refusal.2 ⟨epoch, spent⟩).elim
      · rcases send with ⟨wire, next, d, ran, sent⟩ | ⟨ran, blocked⟩
        · have enabled : available = true := by
            by_contra disabled
            have blocked : alertBudgetClosed k cfg c := by
              by_contra unblocked
              exact disabled (budget.mpr unblocked)
            exact alert_exhausted_no_send (c := { c with outgoing := [] }) cfg blocked 2#u8 code _ _ sent
          have roomTrue : room = true := by cases room <;> simp_all
          exact .inl ⟨.Wire wire, { s with state := next },
            by simp [ConnectionBWrite.fatal_alert, writeClosed, closed, availability, roomTrue, ran],
            .alert c _ (byte code) _ closed noHeld sent,
            by intro _ _; exact roomTrue⟩
        · have disabled : available = false := by cases available <;> simp_all
          exact .inl ⟨.Exhausted, s,
            by simp [ConnectionBWrite.fatal_alert, writeClosed, closed, availability, disabled, ran],
            .exhausted c (byte code) closed blocked.1 blocked.2, by intro _ equal; cases equal⟩

private theorem fatal_plain_or_closed (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (inst : Aead A) (code : U8)
    (s : Connection B (Write A S)) (c : TlsEngine.State)
    (writeClosed : s.progress.write_closed = c.writeClosed)
    (held room : Bool) (heldEq : held = c.outgoing.any TlsEngine.Effect.isWire)
    (plain : c.writeClosed = false → alertKey s.state = .Plaintext ∧
      (TlsEngine.recordTraffic cfg c 21).epoch = .plaintext) :
    AbortAgreement w k cfg inst other s c code held room := by
  cases closed : c.writeClosed with
  | true =>
    exact .inl ⟨.Closed, s, by simp [ConnectionBWrite.fatal_alert, writeClosed, closed],
      .closed c (byte code) closed, by intro wire equal; cases equal⟩
  | false =>
    obtain ⟨key, epoch⟩ := plain closed
    have sealed : Write.alert inst s.state 2#u8 code =
          ok (some (plaintextAlert 2#u8 code), s.state) := by
        cases s with
        | mk progress exporters state =>
          cases state with
          | mk keyValue canceled state early =>
            cases early <;> cases keyValue <;> simp [alertKey] at key <;>
              simp [Write.alert, WriteKey.alert, plaintextAlert]
    have available : Write.alert_available inst s.state = ok true := by
      cases early : s.state.early <;> cases selected : s.state.key <;>
        simp [alertKey, early, selected] at key <;> simp [Write.alert_available, early, selected]
    apply fatal_selected w k inst code s c writeClosed held room true heldEq available
      (by simp [alertBudgetClosed, epoch])
    refine .inl ⟨plaintextAlert 2#u8 code, s.state, { c with outgoing := [] }, sealed, ?_⟩
    rw [plaintext_wire w k services]
    apply TlsEngine.SendRecord.plain _ _ _ 0x0303
    · exact epoch
    · decide
    · simp [alertContent, Tls.alertG]
    · exact Or.inl rfl
    · simp [TlsEngine.SendContentOk, alertContent, Tls.alertG]

private theorem fatal_agrees (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (code : U8) (s : Connection B (Write A S)) (c : TlsEngine.State)
    (writeClosed : s.progress.write_closed = c.writeClosed)
    (key : WriteKeyRep w k inst cfg s.state c)
    (held room : Bool) (heldEq : held = c.outgoing.any TlsEngine.Effect.isWire) :
    AbortAgreement w k cfg inst other s c code held room := by
  obtain ⟨available, availability, budget⟩ := alert_available_agrees inst s.state key
  apply fatal_selected w k inst code s c writeClosed held room available heldEq availability budget
  let source := { c with outgoing := [] }
  have key' : WriteKeyRep w k inst cfg s.state source := by
    cases selected : alertKey s.state <;>
      simp only [WriteKeyRep, selected, DirectionRep] at key ⊢ <;> exact key
  rcases alert_send w k services aead inst cfg s.state source key' 2#u8 code with
    ⟨wire, next, d, ran, sent, _⟩ | ⟨ran, blocked⟩
  · exact .inl ⟨wire, next, d, ran, sent⟩
  · exact .inr ⟨ran, blocked⟩

private theorem abort_running (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (inst : Aead A) (code : U8)
    (notifies : Control.Notifies other)
    (rep : Control.Related octets rest other cfg rust spec)
    (active : spec.connection.failed = false)
    (abortAgreement : match rust.read with
      | .Open s | .Closed s => AbortAgreement w k cfg inst other s.state spec.connection code
          (spec.connection.outgoing.any TlsEngine.Effect.isWire)
          (decide ((spec.output.filter TlsEngine.Effect.isWire).length + 4 ≤ cfg.outputLimit))
      | .Failed => True) :
    (∃ next effects, TransportSessionConnectionBWritePTOutputN.abort inst rust code = ok (true, next) ∧
      TlsEngine.Abort w k cfg spec.connection (byte code) (TlsEngine.erase spec.connection) effects ∧
      (TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection) spec.output effects).length
        ≤ cfg.outputLimit ∧
      Control.Related octets rest other cfg next ⟨TlsEngine.erase spec.connection,
        TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection) spec.output effects⟩) ∨
    (TransportSessionConnectionBWritePTOutputN.abort inst rust code = ok (false, rust) ∧
      ∀ description d effects, TlsEngine.Abort w k cfg spec.connection description d effects →
        cfg.outputLimit < (TlsEngine.queueAfter spec.connection d spec.output effects).length) := by
  have heldCall := TransportProofs.holds_record_spec
    (Output.Insts.Fictionet_engine_tlsTransportSealed E) (Control.output other)
    (Control.output_sealed notifies) rep.2.2.2.choose_spec.2.2
  have roomCall := TransportProofs.alert_room_spec
    (Output.Insts.Fictionet_engine_tlsTransportSealed E) (Control.output_sealed notifies) rep
  obtain ⟨cap, space, read, queue⟩ := rep
  obtain ⟨clock, live⟩ := read
  rcases spec with ⟨c, pending⟩
  change c.failed = false at active
  cases h : rust.read with
  | Failed =>
    have erased : c = TlsEngine.erase c := by simpa [h] using live
    have failed : c.failed = true := congrArg TlsEngine.State.failed erased
    change c.failed = false at active
    rw [failed] at active
    contradiction
  | Open s | Closed s =>
    all_goals
      simp only [h] at live
      have agrees : AbortAgreement w k cfg inst other s.state c code
          (c.outgoing.any TlsEngine.Effect.isWire)
          (decide ((pending.filter TlsEngine.Effect.isWire).length + 4 ≤ cfg.outputLimit)) := by
        simpa only [h] using abortAgreement
      rcases agrees with ⟨alert, changed, selected, aborting, allowed⟩ | ⟨selected, noRoom, allWire⟩
      · obtain ⟨items, queued, exactQueue, _⟩ := queue
        change pending = items.map (TransportProofs.effect (Control.output other)) at exactQueue
        let effects := (fatalEffects (E := E) code alert).map (TransportProofs.effect (Control.output other))
        have fits : (TlsEngine.queueAfter c (TlsEngine.erase c) pending effects).length ≤ cfg.outputLimit := by
          cases alert with
          | Wire wire =>
            have enough := of_decide_eq_true (allowed wire rfl)
            simpa [effects, fatalEffects, first, closeAfter, TlsEngine.queueAfter, TlsEngine.erase,
              TransportProofs.effect, Control.output, TlsEngine.Effect.isWire, active]
              using enough
          | Closed | Held | Exhausted =>
            simp [effects, fatalEffects, first, closeAfter, TlsEngine.queueAfter, TlsEngine.erase,
              TransportProofs.effect, Control.output, TlsEngine.Effect.isWire, active]
            omega
        have filterEq : (items.filter (fun e => (TransportProofs.effect (Control.output other) e).isWire)).map
            (TransportProofs.effect (Control.output other)) =
            (items.map (TransportProofs.effect (Control.output other))).filter TlsEngine.Effect.isWire := by
          clear queued exactQueue
          induction items with
          | nil => rfl
          | cons item tail ih =>
            cases wire : (TransportProofs.effect (Control.output other) item).isWire <;>
              simp only [List.filter_cons, List.map_cons, wire, Bool.false_eq_true, ↓reduceIte, ih]
        have queueEq : (retained items other alert ++ fatalEffects code alert).map
            (TransportProofs.effect (Control.output other)) =
            TlsEngine.queueAfter c (TlsEngine.erase c) pending effects := by
          cases alert <;> simp [retained, effects, fatalEffects, first, closeAfter, TlsEngine.queueAfter,
            TlsEngine.erase, TransportProofs.effect, Control.output, TlsEngine.Effect.isWire,
            active, exactQueue, List.map_append]
          exact filterEq
        let current := { rust with read :=
          match rust.read with | .Closed _ => .Closed { s with state := changed }
                               | _ => .Open { s with state := changed } }
        obtain ⟨next, terminated, dead, time, outgoing, held⟩ :=
          finish_abort inst current other notifies items queued code alert
            (by simpa [← queueEq, cap] using fits)
        refine .inl ⟨next, effects, ?_, aborting, fits, ?_⟩
        · simp [TransportSessionConnectionBWritePTOutputN.abort, heldCall, roomCall,
            Transport.live_mut, h, selected, current] at terminated ⊢
          simp [terminated]
        · refine ⟨cap, space, ⟨by simpa [TlsEngine.erase, time, current] using clock,
              by simp [dead, TlsEngine.erase]⟩,
            retained items other alert ++ fatalEffects code alert, held, queueEq.symm, ?_⟩
          rw [outgoing]
          exact TransportProofs.cursor_starts (Control.output other)
      · refine .inr ⟨?_, ?_⟩
        · simp [TransportSessionConnectionBWritePTOutputN.abort, heldCall, roomCall,
            Transport.live_mut, h, selected]
          cases rust
          simp_all
        · intro description d effects aborting
          obtain ⟨wire, count⟩ := allWire description d effects aborting
          have erased := aborting.erased
          have insufficient : cfg.outputLimit < (pending.filter TlsEngine.Effect.isWire).length + 4 := by
            simpa using noRoom
          simpa [erased, TlsEngine.queueAfter, TlsEngine.erase, active, wire, count] using insufficient

/-- Termination agrees with the spec's abort, including retained record order
and exact erasure. Refusal preserves the endpoint and excludes every fitting abort. -/
theorem abort_agrees (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (code : U8) (rep : Control.Related octets rest other cfg rust spec)
    (notifies : Control.Notifies other)
    (active : spec.connection.failed = false)
    (keys : match rust.read with
      | .Open s | .Closed s => WriteKeyRep w k inst cfg s.state.state spec.connection
      | .Failed => True) :
    (∃ next effects, TransportSessionConnectionBWritePTOutputN.abort inst rust code = ok (true, next) ∧
      TlsEngine.Abort w k cfg spec.connection (byte code) (TlsEngine.erase spec.connection) effects ∧
      (TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection) spec.output effects).length
        ≤ cfg.outputLimit ∧
      Control.Related octets rest other cfg next ⟨TlsEngine.erase spec.connection,
        TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection) spec.output effects⟩) ∨
    (TransportSessionConnectionBWritePTOutputN.abort inst rust code = ok (false, rust) ∧
      ∀ d effects, TlsEngine.Abort w k cfg spec.connection (byte code) d effects →
        cfg.outputLimit < (TlsEngine.queueAfter spec.connection d spec.output effects).length) := by
  have agreement : match rust.read with
      | .Open s | .Closed s => AbortAgreement w k cfg inst other s.state spec.connection code
          (spec.connection.outgoing.any TlsEngine.Effect.isWire)
          (decide ((spec.output.filter TlsEngine.Effect.isWire).length + 4 ≤ cfg.outputLimit))
      | .Failed => True := by
    have held := rep.2.2.1.2
    cases h : rust.read with
    | Failed => trivial
    | Open s | Closed s =>
      all_goals
        simp only [h] at held keys
        exact fatal_agrees w k services aead inst code s.state spec.connection held.2.2.2.2.2.2.1 keys _ _ rfl
  rcases abort_running w k inst code notifies rep active agreement with taken | ⟨refused, impossible⟩
  · exact .inl taken
  · exact .inr ⟨refused, impossible (byte code)⟩

theorem abort_with_room (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (code : U8) (rep : Control.Related octets rest other cfg rust spec)
    (notifies : Control.Notifies other) (active : spec.connection.failed = false)
    (keys : match rust.read with
      | .Open s | .Closed s => WriteKeyRep w k inst cfg s.state.state spec.connection
      | .Failed => True)
    (room : (spec.output.filter TlsEngine.Effect.isWire).length + 4 ≤ cfg.outputLimit) :
    ∃ next effects, TransportSessionConnectionBWritePTOutputN.abort inst rust code = ok (true, next) ∧
      TlsEngine.Abort w k cfg spec.connection (byte code) (TlsEngine.erase spec.connection) effects ∧
      (TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection) spec.output effects).length
        ≤ cfg.outputLimit ∧
      Control.Related octets rest other cfg next ⟨TlsEngine.erase spec.connection,
        TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection) spec.output effects⟩ := by
  have witness : ∃ effects,
      TlsEngine.Abort w k cfg spec.connection (byte code) (TlsEngine.erase spec.connection) effects := by
    have live := rep.2.2.1.2
    cases status : rust.read with
    | Failed =>
      simp only [status] at live
      have dead : spec.connection.failed = true := congrArg TlsEngine.State.failed live
      simp [active] at dead
    | Open s | Closed s =>
      all_goals
        simp only [status] at live keys
        rcases fatal_agrees (other := other) w k services aead inst code s.state spec.connection
          live.2.2.2.2.2.2.1 keys (spec.connection.outgoing.any TlsEngine.Effect.isWire) true rfl with
          ⟨alert, changed, ran, aborted, _⟩ | ⟨_, impossible, _⟩
        · exact ⟨_, aborted⟩
        · cases impossible
  obtain ⟨effects, aborted⟩ := witness
  have fits : (TlsEngine.queueAfter spec.connection (TlsEngine.erase spec.connection)
      spec.output effects).length ≤ cfg.outputLimit := by
    cases aborted <;>
      simp [TlsEngine.queueAfter, TlsEngine.erase, active, TlsEngine.Effect.isWire] <;> omega
  rcases abort_agrees w k services aead inst code rep notifies active keys with
    taken | ⟨_, excluded⟩
  · exact taken
  · exact (Nat.not_lt_of_ge fits (excluded _ _ aborted)).elim

theorem abort_refusal_excludes (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (code : U8) (rep : Control.Related octets rest other cfg rust spec)
    (notifies : Control.Notifies other) (active : spec.connection.failed = false)
    (keys : match rust.read with
      | .Open s | .Closed s => WriteKeyRep w k inst cfg s.state.state spec.connection
      | .Failed => True)
    (refused : TransportSessionConnectionBWritePTOutputN.abort inst rust code = ok (false, rust)) :
    ∀ description d effects, TlsEngine.Abort w k cfg spec.connection description d effects →
      cfg.outputLimit < (TlsEngine.queueAfter spec.connection d spec.output effects).length := by
  have agreement : match rust.read with
      | .Open s | .Closed s => AbortAgreement w k cfg inst other s.state spec.connection code
          (spec.connection.outgoing.any TlsEngine.Effect.isWire)
          (decide ((spec.output.filter TlsEngine.Effect.isWire).length + 4 ≤ cfg.outputLimit))
      | .Failed => True := by
    have held := rep.2.2.1.2
    cases h : rust.read with
    | Failed => trivial
    | Open s | Closed s =>
      all_goals
        simp only [h] at held keys
        exact fatal_agrees w k services aead inst code s.state spec.connection held.2.2.2.2.2.2.1 keys _ _ rfl
  rcases abort_running w k inst code notifies rep active agreement with
    ⟨next, effects, taken, _⟩ | ⟨_, impossible⟩
  · simp [refused] at taken
  · exact impossible

private theorem internal_failure_from_alert (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (inst : Aead A)
    (rep : Control.Related octets rest other cfg rust spec)
    (notifies : Control.Notifies other)
    (abortAgreement : match rust.read with
      | .Open s | .Closed s => AbortAgreement w k cfg inst other s.state spec.connection 80#u8
          (spec.connection.outgoing.any TlsEngine.Effect.isWire)
          (decide ((spec.output.filter TlsEngine.Effect.isWire).length + 4 ≤ cfg.outputLimit))
      | .Failed => True) :
    Control.InputResult (Control.Related octets rest other cfg) w k cfg rust spec .internalFailure
      (TransportSessionConnectionBWritePTOutputN.internal_failure inst rust) := by
  rcases spec with ⟨c, pending⟩
  cases active : c.failed with
  | true =>
    obtain ⟨items, _, _, cursor⟩ := rep.2.2.2
    have heldCall := TransportProofs.holds_record_spec
      (Output.Insts.Fictionet_engine_tlsTransportSealed E) (Control.output other)
      (Control.output_sealed notifies) cursor
    have roomCall := TransportProofs.alert_room_spec
      (Output.Insts.Fictionet_engine_tlsTransportSealed E) (Control.output_sealed notifies) rep
    have read : rust.read = .Failed := by
      have live := rep.2.2.1.2
      cases h : rust.read <;> simp_all
    refine Or.inr ⟨?_, ?_⟩
    · simp [TransportSessionConnectionBWritePTOutputN.internal_failure,
        TransportSessionConnectionBWritePTOutputN.abort, heldCall, roomCall, Transport.live_mut, read]
    · intro target move
      cases move with
      | input c d _ _ _ step _ => cases step with
        | internalFailure _ _ running _ => simp [active] at running
  | false =>
    rcases abort_running w k inst 80#u8 notifies rep active abortAgreement with
      ⟨next, effects, ran, aborting, fits, related⟩ | ⟨ran, impossible⟩
    · exact Or.inl ⟨next, _, ran,
        TlsEngine.Transition.input c (TlsEngine.erase c) pending effects .internalFailure
          (.internalFailure c _ _ active aborting) fits, related⟩
    · refine .inr ⟨ran, ?_⟩
      intro target move
      cases move with
      | input _ _ _ _ _ step fits =>
        cases step with
        | internalFailure _ _ _ aborting => exact Nat.not_le_of_lt (impossible _ _ _ aborting) fits

/-- Fatal termination is two-sided in closed or plaintext-write states.
An erased connection refuses with the exact state and FIFO unchanged. -/
theorem internal_failure_step_plain_or_closed (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (inst : Aead A)
    (rep : Control.Related octets rest other cfg rust spec)
    (notifies : Control.Notifies other)
    (plain : PlainOrClosed cfg rust spec.connection) :
    Control.InputResult (Control.Related octets rest other cfg) w k cfg rust spec .internalFailure
      (TransportSessionConnectionBWritePTOutputN.internal_failure inst rust) := by
  apply internal_failure_from_alert w k inst rep notifies
  have held := rep.2.2.1.2
  cases h : rust.read with
  | Failed => trivial
  | Open s | Closed s =>
    all_goals
      simp only [h] at held
      exact fatal_plain_or_closed (other := other)
        w k services inst 80#u8 s.state spec.connection held.2.2.2.2.2.2.1
          _ _ rfl
          (by simpa [PlainOrClosed, h] using plain)

/-- Fatal termination retains queued records before a sealed alert.
Refusal preserves the endpoint when those records leave insufficient room. -/
theorem internal_failure_step (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k) (inst : Aead A)
    (rep : Control.Related octets rest other cfg rust spec)
    (notifies : Control.Notifies other)
    (keys : match rust.read with
      | .Open s | .Closed s => WriteKeyRep w k inst cfg s.state.state spec.connection
      | .Failed => True) :
    Control.InputResult (Control.Related octets rest other cfg) w k cfg rust spec .internalFailure
      (TransportSessionConnectionBWritePTOutputN.internal_failure inst rust) := by
  apply internal_failure_from_alert w k inst rep notifies
  have held := rep.2.2.1.2
  cases h : rust.read with
  | Failed => trivial
  | Open s | Closed s =>
    all_goals
      simp only [h] at held keys
      exact fatal_agrees w k services aead inst 80#u8 s.state spec.connection held.2.2.2.2.2.2.1 keys _ _ rfl

private inductive Warning where
  | close
  | cancel
  | cancelClose

private def Warning.outcome : Warning → WarningAlert
  | .close => .Close
  | .cancel => .Cancel
  | .cancelClose => .CancelClose

private def Warning.budget (cmd : Warning) (k : TlsEngine.Crypto)
    (cfg : TlsEngine.Config) (c : TlsEngine.State) : Prop :=
  match cmd with
  | .close => True
  | .cancel => TlsEngine.AlertRoom k cfg c 2
  | .cancelClose => ¬ TlsEngine.AlertRoom k cfg c 2

private def Warning.code : Warning → U8
  | .close => 0#u8
  | .cancel => 90#u8
  | .cancelClose => 0#u8

private def Warning.slots : Warning → Usize
  | .close => 2#usize
  | .cancel => 1#usize
  | .cancelClose => 2#usize

private def Warning.input : Warning → TlsEngine.Input
  | .close => .close
  | .cancel => .cancel
  | .cancelClose => .cancel

private def Warning.apply (cmd : Warning) (c : TlsEngine.State) : TlsEngine.State :=
  match cmd with
  | .close => { c with writeClosed := true }
  | .cancel => { c with writeCanceled := true }
  | .cancelClose => { c with writeCanceled := true, writeClosed := true }

private def Warning.effects (cmd : Warning) (wire : AlertRecord) : List (Effect (Output E)) :=
  .Protocol (.Alert wire) :: (match cmd with | .cancel => [] | _ => [.CloseWrite])

private theorem Warning.effect_count (cmd : Warning) (wire : AlertRecord) :
    (cmd.effects (E := E) wire).length = cmd.slots.val := by cases cmd <;> rfl

/-- The other endpoint fields see the state with just the warning write
fields projected out. The separate relation below checks each such field. -/
def otherWriteFields (c : TlsEngine.State) : TlsEngine.State :=
  { c with
    write := { c.write with sequence := 0 }
    earlyWrite := c.earlyWrite.map (fun key => { key with sequence := 0 })
    writeCanceled := false
    writeClosed := false }

private theorem other_write_fields_bump (cfg : TlsEngine.Config) (c : TlsEngine.State) :
    otherWriteFields (TlsEngine.bumpWrite cfg c 21) = otherWriteFields c := by
  have stable (key : TlsEngine.Traffic) : { TlsEngine.bump key with sequence := 0 } =
      { key with sequence := 0 } := by
    unfold TlsEngine.bump
    split <;> rfl
  unfold otherWriteFields TlsEngine.bumpWrite
  split
  · cases c.earlyWrite <;> simp [stable]
  · simp [stable]

def WriteRep (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (inst : Aead A) (cfg : TlsEngine.Config)
    (rest : S → tickets.Tickets P T → TlsEngine.State → Prop)
    (rust : Write A S) (tickets : tickets.Tickets P T) (spec : TlsEngine.State) : Prop :=
  WriteKeyRep w k inst cfg rust spec ∧ rust.canceled = spec.writeCanceled ∧
    rest rust.state tickets (otherWriteFields spec)

private theorem push_warning (inst : Aead A) (rust : Endpoint B A S P E T N)
    (cmd : Warning) (wire : AlertRecord) (items : List (Effect (Output E)))
    (held : QueueProofs.Holds rust.output items) (space : items.length + cmd.slots.val ≤ N.val) :
    ∃ next, (do
        let one ← TransportSessionConnectionBWritePTOutputN.push_warning inst rust (.Protocol (.Alert wire))
        if (match cmd with | .cancel => false | _ => true) then
          let last ← TransportSessionConnectionBWritePTOutputN.push_warning inst one .CloseWrite
          ok (true, last)
        else ok (true, one)) = ok (true, next) ∧
      next.read = rust.read ∧ next.now_ms = rust.now_ms ∧ next.outgoing = rust.outgoing ∧
      QueueProofs.Holds next.output (items ++ cmd.effects wire) := by
  have push {tr : Endpoint B A S P E T N} {before : List (Effect (Output E))}
      (relation : QueueProofs.Holds tr.output before) (room : before.length < N.val)
      (effect : Effect (Output E)) :
      ∃ queue, TransportSessionConnectionBWritePTOutputN.push_warning inst tr effect =
        ok { tr with output := queue } ∧ QueueProofs.Holds queue (before ++ [effect]) := by
    obtain ⟨outcome, queue, ran, good | full⟩ := QueueProofs.push_spec _ _ relation effect
    · obtain ⟨_, rfl, tail⟩ := good
      exact ⟨queue, by simp [TransportSessionConnectionBWritePTOutputN.push_warning, ran], tail⟩
    · omega
  have firstRoom : items.length < N.val := by cases cmd <;> simp [Warning.slots] at space <;> omega
  obtain ⟨first, ran, firstHeld⟩ := push held firstRoom (.Protocol (.Alert wire))
  cases cmd with
  | cancel =>
    exact ⟨{ rust with output := first }, by simp [ran], rfl, rfl, rfl,
      by simpa [Warning.effects] using firstHeld⟩
  | close | cancelClose =>
    obtain ⟨last, ran', lastHeld⟩ := push (tr := { rust with output := first }) firstHeld
      (by simp [Warning.slots] at space; simp; omega) .CloseWrite
    exact ⟨{ rust with output := last }, by simp [ran, ran'], rfl, rfl, rfl,
      by simpa [Warning.effects, List.append_assoc] using lastHeld⟩

private theorem warning_connection (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (cmd : Warning)
    (session : Session (Connection B (Write A S)) P T) (c : TlsEngine.State)
    {others : S → tickets.Tickets P T → TlsEngine.State → Prop}
    (rep : Control.Live octets (WriteRep w k inst cfg others) cfg session c) (running : c.failed = false)
    (outgoing : c.outgoing = []) (budget : cmd.budget k cfg c) :
    (∃ wire next d,
      ConnectionBWrite.warning_alert inst session.state cmd.outcome = ok (some wire, next) ∧
      TlsEngine.Step w k cfg c cmd.input d
        ((cmd.effects (E := E) wire).map (TransportProofs.effect (Control.output other))) ∧
      d.failed = false ∧ d.readClosed = c.readClosed ∧ d.nowMs = c.nowMs ∧ d.outgoing = c.outgoing ∧
      Control.Live octets (WriteRep w k inst cfg others) cfg { session with state := next } d) ∨
    (ConnectionBWrite.warning_alert inst session.state cmd.outcome = ok (none, session.state) ∧
      ∀ d effects, ¬ TlsEngine.Step w k cfg c cmd.input d effects) := by
  obtain ⟨side, hello, client, server, closed, owed, exporters, key, canceled, remainder⟩ := rep
  have noStep (blocked : c.writeClosed = true ∨ alertBudgetClosed k cfg c) (d : TlsEngine.State)
      (effects : List TlsEngine.Effect) : ¬ TlsEngine.Step w k cfg c cmd.input d effects := by
    intro sent
    cases cmd with
    | close =>
      cases sent with
      | close _ _ _ opened send _ =>
        exact blocked.elim (fun h => by simp [h] at opened)
          (fun h => alert_exhausted_no_send cfg h 1#u8 0#u8 _ _ send)
    | cancel | cancelClose =>
      cases sent with
      | cancel _ _ _ opened _ _ send _ =>
        exact blocked.elim (fun h => by simp [h] at opened)
          (fun h => alert_exhausted_no_send cfg h 1#u8 90#u8 _ _ send)
      | cancelClose _ _ _ opened _ _ send _ =>
        exact blocked.elim (fun h => by simp [h] at opened)
          (fun h => alert_exhausted_no_send cfg h 1#u8 0#u8 _ _ send)
  cases writeClosed : c.writeClosed with
  | true =>
    exact Or.inr ⟨by simp [ConnectionBWrite.warning_alert, closed, writeClosed], noStep (Or.inl writeClosed)⟩
  | false =>
    by_cases uncanceled : cmd = .close ∨ c.writeCanceled = false
    swap
    · have hc : c.writeCanceled = true := by cases h : c.writeCanceled <;> simp_all
      refine .inr ⟨?_, ?_⟩
      · cases cmd <;> simp_all [ConnectionBWrite.warning_alert, Warning.outcome]
      · intro d effects sent
        cases cmd with
        | close => exact (uncanceled (.inl rfl)).elim
        | cancel | cancelClose =>
          cases sent with
          | cancel _ _ _ _ h _ _ _ => simp_all
          | cancelClose _ _ _ _ h _ _ _ => simp_all
    rcases alert_send w k services aead inst cfg session.state.state c key 1#u8 cmd.code with
      ⟨wire, sealed, d, ran, sent, keyRep, stateSame, canceledSame⟩ | ⟨ran, blocked⟩
    · have same := sent.frame
      have owes : Control.HelloOwed cfg session.state.progress.hello_reply (cmd.apply d) := by
        rcases same with rfl | rfl
        · cases cmd <;> exact owed
        · cases cmd <;> unfold TlsEngine.bumpWrite <;> split <;> exact owed
      have keep : otherWriteFields (cmd.apply d) = otherWriteFields c := by
        rcases same with rfl | rfl
        · cases cmd <;> rfl
        · cases cmd <;> exact other_write_fields_bump cfg c
      have facts : d.failed = false ∧ d.readClosed = c.readClosed ∧ d.nowMs = c.nowMs ∧
          d.outgoing = c.outgoing ∧ d.firstHello = c.firstHello ∧
          d.clientFinished = c.clientFinished ∧ d.serverFinished = c.serverFinished ∧
          d.writeClosed = c.writeClosed ∧ d.writeCanceled = c.writeCanceled ∧
          Control.ExportKeys session.state.exporters d := by
        rcases same with rfl | rfl
        · exact ⟨running, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, exporters⟩
        · unfold TlsEngine.bumpWrite
          split <;> exact ⟨running, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, exporters⟩
      obtain ⟨isLive, readSame, timeSame, cursorSame, helloSame, clientSame, serverSame, writeSame, cancelSame, exports⟩ := facts
      cases cmd with
      | close =>
        let next := { session.state with progress := { session.state.progress with write_closed := true }, state := sealed }
        refine .inl ⟨wire, next, Warning.close.apply d, ?_, ?_, isLive, readSame, timeSame, cursorSame,
          side, by simpa only [next, Warning.apply, helloSame] using hello,
          client.trans clientSame.symm, server.trans serverSame.symm, rfl, owes, exports, keyRep,
          canceledSame.trans (canceled.trans cancelSame.symm), ?_⟩
        · change Write.alert inst session.state.state 1#u8 0#u8 = _ at ran
          simp [ConnectionBWrite.warning_alert, closed, writeClosed, Warning.outcome, ran, next]
        · exact .close c d _ running writeClosed sent outgoing
        · simpa only [keep, next, stateSame] using remainder
      | cancel =>
        let next := { session.state with state := { sealed with canceled := true } }
        refine .inl ⟨wire, next, Warning.cancel.apply d, ?_, ?_, isLive, readSame, timeSame, cursorSame,
          side, by simpa only [next, Warning.apply, helloSame] using hello,
          client.trans clientSame.symm, server.trans serverSame.symm, closed.trans writeSame.symm,
          owes, exports, keyRep, rfl, ?_⟩
        · change Write.alert inst session.state.state 1#u8 90#u8 = _ at ran
          simp [ConnectionBWrite.warning_alert, closed, writeClosed, Warning.outcome, canceled,
            uncanceled.resolve_left (by intro h; cases h), ran, next]
        · exact .cancel c d _ running writeClosed
            (uncanceled.resolve_left (by intro h; cases h)) budget sent outgoing
        · simpa only [keep, next, stateSame] using remainder
      | cancelClose =>
        let next := { session.state with
          progress := { session.state.progress with write_closed := true }
          state := { sealed with canceled := true } }
        refine .inl ⟨wire, next, Warning.cancelClose.apply d, ?_, ?_, isLive, readSame, timeSame, cursorSame,
          side, by simpa only [next, Warning.apply, helloSame] using hello,
          client.trans clientSame.symm, server.trans serverSame.symm, rfl,
          owes, exports, keyRep, rfl, ?_⟩
        · change Write.alert inst session.state.state 1#u8 0#u8 = _ at ran
          simp [ConnectionBWrite.warning_alert, closed, writeClosed, Warning.outcome, canceled,
            uncanceled.resolve_left (by intro h; cases h), ran, next]
        · exact .cancelClose c d _ running writeClosed
            (uncanceled.resolve_left (by intro h; cases h)) budget sent outgoing
        · simpa only [keep, next, stateSame] using remainder
    · refine Or.inr ⟨?_, noStep (Or.inr blocked)⟩
      cases cmd <;> simp_all [ConnectionBWrite.warning_alert, Warning.outcome, Warning.code]

private theorem send_keeps_failed {w : TlsEngine.Codec} {k : TlsEngine.Crypto} {cfg : TlsEngine.Config}
    {c d : TlsEngine.State} {kind : UInt8} {content wire : Tls.Bytes}
    (sent : TlsEngine.SendRecord w k cfg c kind content d wire) : d.failed = c.failed := by
  cases sent with
  | plain => rfl
  | encrypted => unfold TlsEngine.bumpWrite; split <;> rfl

private theorem warning_transport (inst : Aead A) (rust : Endpoint B A S P E T N)
    (cmd : Warning) :
    TransportSessionConnectionBWritePTOutputN.warning_alert inst rust cmd.outcome = (do
      let empty ← SendCursor.is_empty rust.outgoing
      if empty then
        let room ← Transport.output_room rust cmd.slots
        if room then
          let (live, back) ← Transport.live_mut rust
          match live with
          | none => ok (false, back none)
          | some session =>
            let (alert, next) ← ConnectionBWrite.warning_alert inst session.state cmd.outcome
            let updated := back (some { session with state := next })
            match alert with
            | none => ok (false, updated)
            | some wire =>
              let first ← TransportSessionConnectionBWritePTOutputN.push_warning inst updated (.Protocol (.Alert wire))
              if (match cmd with | .cancel => false | _ => true) then
                let last ← TransportSessionConnectionBWritePTOutputN.push_warning inst first .CloseWrite
                ok (true, last)
              else ok (true, first)
        else ok (false, rust)
      else ok (false, rust)) := by
  cases cmd <;> simp [TransportSessionConnectionBWritePTOutputN.warning_alert,
    Warning.outcome, Warning.slots]
  all_goals rfl

private theorem warning_step (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (cmd : Warning) {others : S → tickets.Tickets P T → TlsEngine.State → Prop}
    (rep : Control.Related octets (WriteRep w k inst cfg others) other cfg rust spec)
    (budget : spec.connection.failed = false → cmd.budget k cfg spec.connection) :
    Control.InputResult (Control.Related octets (WriteRep w k inst cfg others) other cfg)
      w k cfg rust spec cmd.input
      (TransportSessionConnectionBWritePTOutputN.warning_alert inst rust cmd.outcome) := by
  have room := Control.output_room rep cmd.slots
  obtain ⟨_, _, _, cursor⟩ := rep.2.2.2
  have empty := TransportProofs.cursor_empty cursor
  rcases spec with ⟨c, pending⟩
  by_cases noOutgoing : c.outgoing = []
  swap
  · refine Or.inr ⟨by simp [warning_transport, empty, noOutgoing], ?_⟩
    intro target step
    cases step with
    | input _ _ _ _ _ moved _ =>
      cases cmd
      · cases moved with | close _ _ _ _ _ h => exact noOutgoing h
      · cases moved with
        | cancel _ _ _ _ _ _ _ h => exact noOutgoing h
        | cancelClose _ _ _ _ _ _ _ h => exact noOutgoing h
      · cases moved with
        | cancel _ _ _ _ _ _ _ h => exact noOutgoing h
        | cancelClose _ _ _ _ _ _ _ h => exact noOutgoing h
  have empty' : SendCursor.is_empty rust.outgoing = ok true := by simpa [noOutgoing] using empty
  by_cases fits : pending.length + cmd.slots.val ≤ cfg.outputLimit
  · obtain ⟨cap, space, ⟨clock, read⟩, items, held, exactQueue, _⟩ := rep
    have room' : Transport.output_room rust cmd.slots = ok true := by simpa [fits] using room
    change pending = items.map _ at exactQueue
    have roomToPush : items.length + cmd.slots.val ≤ N.val := by simpa [exactQueue, cap] using fits
    cases h : rust.read with
    | Failed =>
      have erased : c = TlsEngine.erase c := by simpa only [h] using read
      have failed : c.failed = true := congrArg TlsEngine.State.failed erased
      refine Or.inr ⟨by simp [warning_transport,
        empty', room', Transport.live_mut, h], ?_⟩
      intro target step
      cases step with
      | input c d _ effects _ next _ =>
        cases cmd
        · cases next with | close _ _ alive _ _ _ => rw [failed] at alive; contradiction
        · cases next with
          | cancel _ _ alive _ _ _ _ _ => rw [failed] at alive; contradiction
          | cancelClose _ _ alive _ _ _ _ _ => rw [failed] at alive; contradiction
        · cases next with
          | cancel _ _ alive _ _ _ _ _ => rw [failed] at alive; contradiction
          | cancelClose _ _ alive _ _ _ _ _ => rw [failed] at alive; contradiction
    | Open session | Closed session =>
      all_goals
        simp only [h] at read
        rcases warning_connection (other := other) (cfg := cfg) w k services aead inst cmd session c
          read.2.2 read.1 noOutgoing (budget read.1) with
          ⟨wire, updated, d, ran, move, running, closed, time, sameOutgoing, live⟩ | ⟨ran, disabled⟩
        · let rest := { session with state := updated }
          let current := { rust with read :=
            match rust.read with | .Closed _ => .Closed rest | _ => .Open rest }
          obtain ⟨next, pushed, readSame, timeSame, cursorSame, queue⟩ :=
            push_warning inst current cmd wire items held roomToPush
          let effects := (cmd.effects (E := E) wire).map (TransportProofs.effect (Control.output other))
          refine Or.inl ⟨next, ⟨d, pending ++ effects⟩, ?_, ?_, ?_⟩
          · rw [warning_transport]
            simp only [empty', room', bind_ok, reduceIte, Transport.live_mut, h]
            simpa [ran, current, rest, h] using pushed
          · simpa [TlsEngine.queueAfter, running] using (TlsEngine.Transition.input c d pending effects cmd.input move
              (by simpa [TlsEngine.queueAfter, running, effects, Warning.effect_count] using fits) :
                TlsEngine.Transition w k cfg ⟨c, pending⟩ (.input cmd.input) .silent _)
          · exact ⟨cap, space, ⟨by simpa [time, timeSame, current] using clock, by
                simpa [readSame, current, h, closed, read.2.1, running, rest] using live⟩,
              items ++ cmd.effects wire, queue, by simp [exactQueue, effects], by
                simpa [cursorSame, current, sameOutgoing] using cursor⟩
        · refine Or.inr ⟨?_, ?_⟩
          · simp [warning_transport, empty', room', Transport.live_mut, h, ran]
            cases rust
            simp_all
          · intro target step
            cases step with
            | input _ _ _ _ _ move _ => exact disabled _ _ move
  · have noRoom : Transport.output_room rust cmd.slots = ok false := by simpa [fits] using room
    refine Or.inr ⟨by simp [warning_transport, empty', noRoom], ?_⟩
    intro target step
    cases step with
    | input _ _ _ _ _ move enough =>
      cases cmd
      · cases move with
        | close _ _ alive _ sent _ =>
          simp [TlsEngine.queueAfter, send_keeps_failed sent, alive] at enough
          simp only [Warning.slots, UScalar.ofNatCore_val_eq] at fits
          omega
      · cases move with
        | cancel _ _ alive _ _ room sent _ =>
          simp [TlsEngine.queueAfter, send_keeps_failed sent, alive] at enough
          simp only [Warning.slots, UScalar.ofNatCore_val_eq] at fits
          omega
        | cancelClose _ _ alive _ _ room _ _ => exact (room (budget alive)).elim
      · cases move with
        | cancel _ _ alive _ _ room _ _ => exact ((budget alive) room).elim
        | cancelClose _ _ alive _ _ room sent _ =>
          simp [TlsEngine.queueAfter, send_keeps_failed sent, alive] at enough
          simp only [Warning.slots, UScalar.ofNatCore_val_eq] at fits
          omega

/-- A successful close appends the alert and write-close marker in FIFO
order. Refusal preserves the connection and excludes any spec close step. -/
theorem close_step (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) {others : S → tickets.Tickets P T → TlsEngine.State → Prop}
    (rep : Control.Related octets (WriteRep w k inst cfg others) other cfg rust spec) :
    Control.InputResult (Control.Related octets (WriteRep w k inst cfg others) other cfg)
      w k cfg rust spec .close (TransportSessionConnectionBWritePTOutputN.close inst rust) :=
  warning_step w k services aead inst .close rep (fun _ => trivial)

private theorem cancel_alert_agrees (inst : Aead A) (rust : Write A S)
    (rep : WriteKeyRep w k inst cfg rust c) :
    ∃ cmd : Warning, cmd.input = .cancel ∧ cmd.budget k cfg c ∧
      Write.cancel_alert inst rust = ok cmd.outcome := by
  have protectedRoom (dir : Traffic A)
      (key : alertKey rust = .Protected dir) :
      ∃ allowed, Traffic.write_available inst dir 22#u8 = ok allowed ∧
        (allowed = true ↔ TlsEngine.AlertRoom k cfg c 2) := by
    rw [WriteKeyRep, key] at rep
    obtain ⟨info, epoch, suite, seq, lim, _⟩ := rep
    obtain ⟨allowed, ran, agrees⟩ := ok_of_spec (Sequence.write_available_agrees inst dir 22#u8)
    refine ⟨allowed, ran, agrees.trans ?_⟩
    have room : TlsEngine.AlertRoom k cfg c 2 ↔
        (TlsEngine.recordTraffic cfg c 21).sequence + 2 ≤ info.recordLimit := by
      constructor
      · intro h
        rcases h with plain | ⟨other, same, enough⟩
        · exact (epoch plain).elim
        · have equal : other = info := Option.some.inj (same.symm.trans suite)
          simpa only [equal] using enough
      · exact fun enough => .inr ⟨info, suite, enough⟩
    rw [room]
    simp only [Sequence.permits, show byte 22#u8 = 22 from rfl,
      TlsEngine.recordReserve_handshake, seq, lim]
    omega
  have plain (key : alertKey rust = .Plaintext) : TlsEngine.AlertRoom k cfg c 2 := by
    rw [WriteKeyRep, key] at rep
    exact .inl rep
  cases early : rust.early with
  | Accepted dir =>
    obtain ⟨allowed, ran, agrees⟩ := protectedRoom dir (by simp [alertKey, early])
    cases allowed with
    | true => exact ⟨.cancel, rfl, agrees.mp rfl, by simp [Write.cancel_alert, early, ran, Warning.outcome]⟩
    | false => exact ⟨.cancelClose, rfl, by simpa [Warning.budget] using agrees, by simp [Write.cancel_alert, early, ran, Warning.outcome]⟩
  | Offered | Unavailable =>
    all_goals
      cases key : rust.key with
      | Plaintext =>
        exact ⟨.cancel, rfl, plain (by simp [alertKey, early, key]),
          by simp [Write.cancel_alert, early, key, Warning.outcome]⟩
      | Protected dir =>
        obtain ⟨allowed, ran, agrees⟩ := protectedRoom dir (by simp [alertKey, early, key])
        cases allowed with
        | true => exact ⟨.cancel, rfl, agrees.mp rfl, by simp [Write.cancel_alert, early, key, ran, Warning.outcome]⟩
        | false => exact ⟨.cancelClose, rfl, by simpa [Warning.budget] using agrees,
            by simp [Write.cancel_alert, early, key, ran, Warning.outcome]⟩

/-- Cancel sends user_canceled with room for a later close, or closes with
close_notify at the final record. Refusal preserves the entire endpoint
and excludes either spec transition. -/
theorem cancel_step (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) {others : S → tickets.Tickets P T → TlsEngine.State → Prop}
    (rep : Control.Related octets (WriteRep w k inst cfg others) other cfg rust spec) :
    Control.InputResult (Control.Related octets (WriteRep w k inst cfg others) other cfg)
      w k cfg rust spec .cancel (TransportSessionConnectionBWritePTOutputN.cancel inst rust) := by
  have phase := rep.2.2.1.2
  cases h : rust.read with
  | Failed =>
    have erased : spec.connection = TlsEngine.erase spec.connection := by simpa only [h] using phase
    have failed : spec.connection.failed = true := congrArg TlsEngine.State.failed erased
    refine .inr ⟨by simp [TransportSessionConnectionBWritePTOutputN.cancel, Transport.live_mut, h], ?_⟩
    intro target step
    cases step with
    | input _ _ _ _ _ moved _ =>
      cases moved with
      | cancel _ _ alive _ _ _ _ _ => rw [failed] at alive; contradiction
      | cancelClose _ _ alive _ _ _ _ _ => rw [failed] at alive; contradiction
  | Open session | Closed session =>
    all_goals
      simp only [h] at phase
      obtain ⟨cmd, input, budget, selected⟩ := cancel_alert_agrees inst session.state.state phase.2.2.2.2.2.2.2.2.2.1
      have result := warning_step w k services aead inst cmd rep (fun _ => budget)
      rw [input] at result
      have same : TransportSessionConnectionBWritePTOutputN.cancel inst rust =
          TransportSessionConnectionBWritePTOutputN.warning_alert inst rust cmd.outcome := by
        simp [TransportSessionConnectionBWritePTOutputN.cancel, Transport.live_mut, h, selected]
        cases rust
        simp_all only
      rw [same]
      exact result

/-- Envelope admission preserves the owner on refusal. Taken results
perform the complete ignored-record or malformed-record transition. A
framed body still needs record protection and content processing. -/
theorem receive_envelope_step (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (rep : Control.Related octets rest other cfg rust spec)
    (notifies : Control.Notifies other)
    (keys : match rust.read with
      | .Open s | .Closed s => WriteKeyRep w k inst cfg s.state.state spec.connection
      | .Failed => True)
    (buffer : core.convert.AsRef B (Slice U8)) (wire : fictionet_core.piece.Piece B)
    (visible : Slice U8)
    (view : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer wire = ok visible) :
    ∃ result next,
      TransportSessionConnectionBWritePTOutputN.receive_envelope inst buffer rust wire = ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes visible))) .silent target ∧
          Control.Related octets rest other cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧ ∀ target,
          ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes visible))) .silent target
      | .Body header returned => returned = wire ∧ next = rust ∧ spec.connection.failed = false ∧
          spec.connection.readClosed = false ∧ TlsEngine.ReadsRecords cfg spec.connection ∧
          header.length.val = (bytes visible).length - 5 ∧ TlsEngine.decodeRecord (bytes visible) =
            .ok ⟨byte header.kind, UInt16.ofNat header.version.val, (bytes visible).drop 5⟩ := by
  obtain ⟨frame, ran, checked⟩ := Control.frame_record_agrees w k rep buffer wire visible view
  cases frame with
  | Ignored =>
    exact ⟨.Taken, rust, by simp [TransportSessionConnectionBWritePTOutputN.receive_envelope, ran],
      spec, checked, rep⟩
  | Blocked returned =>
    exact ⟨.Blocked returned, rust, by simp [TransportSessionConnectionBWritePTOutputN.receive_envelope, ran],
      checked.1, rfl, checked.2⟩
  | Complete header returned =>
    exact ⟨.Body header returned, rust, by simp [TransportSessionConnectionBWritePTOutputN.receive_envelope, ran],
      checked.1, rfl, checked.2⟩
  | Malformed code returned =>
    obtain ⟨returnedEq, running, readOpen, reads, error⟩ := checked
    rcases spec with ⟨c, pending⟩
    change c.failed = false at running
    change c.readClosed = false at readOpen
    rcases abort_agrees w k services aead inst code rep notifies running keys with
      ⟨next, effects, abort, aborted, fits, related⟩ | ⟨abort, impossible⟩
    · refine ⟨.Taken, next, ?_, _, ?_, related⟩
      · simp [TransportSessionConnectionBWritePTOutputN.receive_envelope, ran, abort]
      · exact TlsEngine.Transition.input _ _ _ _ _
          (.malformedRecord _ _ _ _ _ running readOpen reads error aborted) fits
    · refine ⟨.Blocked returned, rust,
        by simp [TransportSessionConnectionBWritePTOutputN.receive_envelope, ran, abort],
        returnedEq, rfl, ?_⟩
      intro target move
      cases move with
      | input _ _ _ _ _ step fits =>
        cases step with
        | ignored _ dead => simp [running, readOpen] at dead
        | receive _ _ _ _ _ _ _ decoded _ => simp [error] at decoded
        | malformedRecord _ _ other _ _ _ _ otherError aborted =>
          have same : other = byte code := by simpa [error] using otherError.symm
          subst other
          exact Nat.not_le_of_lt (impossible _ _ aborted) fits

#print axioms close_step
#print axioms cancel_step
#print axioms abort_agrees
#print axioms abort_with_room
#print axioms abort_refusal_excludes
#print axioms internal_failure_step
#print axioms receive_envelope_step

end TlsRust.Alerts
