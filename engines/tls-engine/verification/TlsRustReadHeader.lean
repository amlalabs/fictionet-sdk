import TlsRustReceive
import TlsRustReassembly

open Aeneas Aeneas.Std Result
open fictionet_engine_tls control record read transport write

namespace TlsRust.ReadHeader

variable {A B S P E : Type} {T N : Usize}

def keyEpoch : ReadKey A → TlsEngine.Epoch
  | .Plaintext => .plaintext
  | .Protected epoch _ => Reassembly.Epoch.spec epoch

private def protection : TlsEngine.Epoch → Protection
  | .plaintext => .Plaintext
  | _ => .Ciphertext

private def earlyActive (cfg : TlsEngine.Config) (c : TlsEngine.State) : Prop :=
  cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false

private def rejectedWindow (cfg : TlsEngine.Config) (c : TlsEngine.State) : Prop :=
  cfg.side = .server ∧ c.earlyOffered = true ∧ c.earlyAccepted = false ∧
    c.clientFinished = false ∧ c.earlySkipEnded = false ∧
    (c.phase = .answerHello ∨ c.phase = .retryHello ∨ c.serverHello.isSome)

/-- Fields used to select the inbound epoch and distinguish a rejected early
record from an invalid plaintext application record. -/
structure ReadProjection (cfg : TlsEngine.Config) (r : Read A S) (c : TlsEngine.State) : Prop where
  regular : keyEpoch r.key = c.read.epoch
  encrypted : ∀ epoch key, r.key = .Protected epoch key → Reassembly.Epoch.spec epoch ≠ .plaintext
  early_key : r.early_key.isSome = c.earlyRead.isSome
  early_epoch : ∀ key, c.earlyRead = some key → key.epoch = .early
  accepted : r.early = .Accepted ↔ earlyActive cfg c
  before : r.early = .SkipBeforeServerHello ↔ rejectedWindow cfg c ∧ c.serverHello = none
  after : r.early = .TrialAfterServerHello ↔ rejectedWindow cfg c ∧ c.serverHello.isSome

theorem trial_iff_skippable {cfg : TlsEngine.Config} {r : Read A S} {c : TlsEngine.State}
    (rep : ReadProjection cfg r c) (raw : Tls.TLSPlaintext) (outer : raw.ctype = 23)
    (notBefore : ¬ (TlsEngine.Skippable cfg c raw ∧ c.serverHello = none)) :
    r.early = .TrialAfterServerHello ↔ TlsEngine.Skippable cfg c raw := by
  rw [rep.after]
  have hasHello : TlsEngine.Skippable cfg c raw → c.serverHello.isSome := by
    intro skip
    cases found : c.serverHello
    · exact (notBefore ⟨skip, found⟩).elim
    · rfl
  unfold rejectedWindow TlsEngine.Skippable at *
  rw [outer]
  tauto

private theorem protection_agrees (cfg : TlsEngine.Config) (r : Read A S) (c : TlsEngine.State)
    (rep : ReadProjection cfg r c) :
    Read.protection r = ok (protection (TlsEngine.readTraffic cfg c).epoch) := by
  have regular : (match r.key with
    | .Plaintext => ok Protection.Plaintext
    | .Protected _ _ => ok Protection.Ciphertext) = ok (protection c.read.epoch) := by
    rw [← rep.regular]
    cases key : r.key with
    | Plaintext => rfl
    | Protected epoch dir =>
      have encrypted := rep.encrypted epoch dir key
      simp only [keyEpoch]
      cases h : Reassembly.Epoch.spec epoch <;> simp_all [protection]
  cases early : r.early with
  | Regular | SkipBeforeServerHello | TrialAfterServerHello =>
    all_goals
      have off : ¬ earlyActive cfg c := fun h => by cases early.symm.trans (rep.accepted.mpr h)
      unfold earlyActive at off
      simp [Read.protection, early, TlsEngine.readTraffic, off]
      cases key : r.key <;> simpa only [key] using regular
  | Accepted =>
    have active := rep.accepted.mp early
    unfold earlyActive at active
    cases key : c.earlyRead with
    | none =>
      simp [Read.protection, early, core.option.Option.is_some, rep.early_key, key,
        TlsEngine.readTraffic, active]
      cases regularKey : r.key <;> simpa only [regularKey] using regular
    | some dir =>
      simp [Read.protection, early, core.option.Option.is_some, rep.early_key, key,
        TlsEngine.readTraffic, active, rep.early_epoch _ key, protection]

theorem kind_eq (header : Header) (n : U8) : byte header.kind = byte n ↔ header.kind = n := by
  constructor
  · intro h
    exact UScalar.eq_of_val_eq (by simpa only [byte_toNat] using congrArg UInt8.toNat h)
  · rintro rfl; rfl

private theorem options_agree (cfg : TlsEngine.Config) (c : TlsEngine.State) (packet : Tls.TLSPlaintext)
    (header : Header) (typed : packet.ctype = byte header.kind) (size : packet.fragment.length = header.length.val)
    (nonCcs : header.kind ≠ 20#u8) :
    ∃ code, read.header_fault header (protection (TlsEngine.readTraffic cfg c).epoch) = ok code ∧
      code.map byte = TlsEngine.fault (TlsEngine.recordChecks cfg c packet) := by
  have notCcs : packet.ctype ≠ 20 := fun h => nonCcs ((kind_eq header 20#u8).mp (typed.symm.trans h))
  have app : header.kind = 23#u8 ↔ packet.ctype = 23 := by
    rw [typed]
    exact (kind_eq header 23#u8).symm
  cases epoch : (TlsEngine.readTraffic cfg c).epoch <;>
    by_cases oversizedPlain : 16384 < header.length.val <;>
    by_cases oversizedCipher : 16640 < header.length.val <;>
    by_cases application : header.kind = 23#u8 <;>
    simp [read.header_fault, TlsEngine.recordChecks, TlsEngine.fault, protection, epoch, size,
      notCcs, PLAINTEXT_LIMIT, CIPHERTEXT_LIMIT, UScalar.lt_equiv, ← app, application,
      Nat.le_of_not_gt, oversizedPlain, oversizedCipher, byte]

private theorem selected_fault (cfg : TlsEngine.Config) (c : TlsEngine.State) (r : Read A S)
    (rep : ReadProjection cfg r c) (header : Header) (packet : Tls.TLSPlaintext)
    (typed : packet.ctype = byte header.kind) (size : packet.fragment.length = header.length.val)
    (nonCcs : header.kind ≠ 20#u8) (extent : header.length.val ≤ 16640) :
    ∃ code, Read.header_fault r header = ok code ∧
      match code with
      | none => TlsEngine.Good (TlsEngine.recordChecks cfg c packet) ∨ TlsEngine.Skippable cfg c packet
      | some alert => TlsEngine.fault (TlsEngine.recordChecks cfg c packet) = some (byte alert) ∧
          ¬ TlsEngine.Skippable cfg c packet := by
  have choose := protection_agrees cfg r c rep
  have app : (header.kind = 23#u8) ↔ packet.ctype = 23 := by
    rw [typed]
    exact (kind_eq header 23#u8).symm
  have modes : r.early = .SkipBeforeServerHello ∨ r.early = .TrialAfterServerHello ↔
      rejectedWindow cfg c := by
    rw [rep.before, rep.after]
    cases c.serverHello <;> simp
  have reject : (r.early = .SkipBeforeServerHello ∨ r.early = .TrialAfterServerHello) ∧
      header.kind = 23#u8 ↔ TlsEngine.Skippable cfg c packet := by
    rw [modes, app]
    unfold rejectedWindow TlsEngine.Skippable
    tauto
  obtain ⟨code, checked, agrees⟩ := options_agree cfg c packet header typed size nonCcs
  by_cases bypass : (r.early = .SkipBeforeServerHello ∨ r.early = .TrialAfterServerHello) ∧
      header.kind = 23#u8
  · refine ⟨none, ?_, Or.inr (reject.mp bypass)⟩
    rcases bypass with ⟨early | early, application⟩ <;>
      simp [Read.header_fault, early, application, CIPHERTEXT_LIMIT, UScalar.lt_equiv,
        Nat.not_lt_of_ge extent]
  · have compare : Read.header_fault r header = ok code := by
      cases early : r.early with
      | Regular | Accepted => simp [Read.header_fault, early, choose, checked]
      | SkipBeforeServerHello | TrialAfterServerHello =>
        all_goals
          have notApp : header.kind ≠ 23#u8 := fun application => bypass ⟨by simp [early], application⟩
          simp [Read.header_fault, early, notApp, choose, checked]
    refine ⟨code, compare, ?_⟩
    cases code with
    | none => exact Or.inl ((TlsEngine.fault_eq_none _).mp agrees.symm)
    | some alert => exact ⟨agrees.symm, fun h => bypass (reject.mpr h)⟩

def ReadRest (cfg : TlsEngine.Config)
    (rest : Write A (Read A S) → tickets.Tickets P T → TlsEngine.State → Prop)
    (rust : Write A (Read A S)) (tickets : tickets.Tickets P T) (c : TlsEngine.State) : Prop :=
  ReadProjection cfg rust.state c ∧ rest rust tickets c

abbrev Endpoint (B A S P E : Type) (T N : Usize) := Alerts.Endpoint B A (Read A S) P E T N

variable {octets : fictionet_core.byte_stream.octets.Octets B → Tls.Bytes}
  {rest : Write A (Read A S) → tickets.Tickets P T → TlsEngine.State → Prop}
  {other : E → TlsEngine.Effect} {cfg : TlsEngine.Config}
  {rust : Endpoint B A S P E T N} {spec : TlsEngine.Endpoint}

theorem open_projection (rep : Control.Related octets (ReadRest cfg rest) other cfg rust spec)
    (active : spec.connection.failed = false) (opened : spec.connection.readClosed = false) :
    ∃ s, rust.read = .Open s ∧ ReadProjection cfg s.state.state.state spec.connection := by
  have live := rep.2.2.1.2
  cases readState : rust.read with
  | Open s =>
    simp only [readState] at live
    obtain ⟨_, _, _, _, _, _, _, projection, _⟩ := live.2.2
    exact ⟨s, rfl, projection⟩
  | Closed s =>
    simp only [readState] at live
    have impossible : false = true := opened.symm.trans live.2.1
    cases impossible
  | Failed =>
    simp only [readState] at live
    have failed : spec.connection.failed = true := congrArg TlsEngine.State.failed live
    have impossible : false = true := active.symm.trans failed
    cases impossible

/-- Over the translated header entry point, every consumed record takes
its exact spec transition. A refused record preserves state and ownership.
A returned body has passed the length and type checks or is eligible for
the rejected early-data handling in the next receive stage. -/
theorem receive_record_header_step (w : TlsEngine.Codec) (k : TlsEngine.Crypto)
    (services : TlsEngine.RecordServicesOk w k) (aead : TlsEngine.AeadServicesOk k)
    (inst : Aead A) (rep : Control.Related octets (ReadRest cfg rest) other cfg rust spec)
    (notifies : Control.Notifies other)
    (keys : match rust.read with
      | .Open s | .Closed s => Alerts.WriteKeyRep w k inst cfg s.state.state spec.connection
      | .Failed => True)
    (buffer : core.convert.AsRef B (Slice U8)) (wire : fictionet_core.piece.Piece B)
    (visible : Slice U8)
    (view : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer wire = ok visible) :
    ∃ result next,
      TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header inst buffer rust wire = ok (result, next) ∧
      match result with
      | .Taken => ∃ target, TlsEngine.Transition w k cfg spec (.input (.record (bytes visible))) .silent target ∧
          Control.Related octets (ReadRest cfg rest) other cfg next target
      | .Blocked returned => returned = wire ∧ next = rust ∧ ∀ target,
          ¬ TlsEngine.Transition w k cfg spec (.input (.record (bytes visible))) .silent target
      | .Body header returned => header.kind ≠ 20#u8 ∧ returned = wire ∧ next = rust ∧
          spec.connection.failed = false ∧ spec.connection.readClosed = false ∧
          TlsEngine.ReadsRecords cfg spec.connection ∧ header.length.val = (bytes visible).length - 5 ∧
          TlsEngine.decodeRecord (bytes visible) = .ok (Receive.framedPlaintext header visible) ∧
          (TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection (Receive.framedPlaintext header visible)) ∨
           TlsEngine.Skippable cfg spec.connection (Receive.framedPlaintext header visible)) := by
  obtain ⟨result, next, ran, checkedPrefix⟩ := Receive.receive_record_prefix_step w k services aead inst rep notifies
    (by cases readState : rust.read <;> simp only [readState] at keys ⊢ <;> exact keys)
    buffer wire visible view
  cases result with
  | Taken => exact ⟨.Taken, next, by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header, ran], checkedPrefix⟩
  | Blocked returned => exact ⟨.Blocked returned, next,
      by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header, ran], checkedPrefix⟩
  | Body header returned =>
    obtain ⟨nonCcs, owner, unchanged, active, opened, reading, measured, decoded⟩ := checkedPrefix
    subst returned
    subst next
    obtain ⟨s, readState, projection⟩ := open_projection rep active opened
    let frame := Receive.framedPlaintext header visible
    have size : frame.fragment.length = header.length.val := by simpa [frame, Receive.framedPlaintext] using measured.symm
    have max : header.length.val ≤ 16640 := size ▸ (TlsEngine.decodeRecord_sound decoded).2
    obtain ⟨code, checked, meaning⟩ := selected_fault cfg spec.connection s.state.state.state projection
      header frame rfl size nonCcs max
    have checkHeader : TransportSessionConnectionBWriteAReadPTOutputN.content_header_fault inst rust header = ok code := by
      simp [TransportSessionConnectionBWriteAReadPTOutputN.content_header_fault, Transport.read_state, readState, checked]
    cases code with
    | none => exact ⟨.Body header wire, rust,
        by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header, ran,
          TransportSessionConnectionBWriteAReadPTOutputN.receive_content_header, checkHeader],
        nonCcs, rfl, rfl, active, opened, reading, measured, decoded, meaning⟩
    | some alert =>
      rcases Alerts.abort_agrees w k services aead inst alert rep notifies active
          (by simpa only [readState] using keys) with
        ⟨erased, effects, abort, aborted, fits, related⟩ | ⟨abort, _⟩
      · have bad : TlsEngine.ReceiveRecord w k cfg spec.connection frame (TlsEngine.erase spec.connection) effects :=
          .badHeader _ _ _ _ _ meaning.1 (Or.inl meaning.2) aborted
        exact ⟨.Taken, erased,
          by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header, ran,
            TransportSessionConnectionBWriteAReadPTOutputN.receive_content_header, checkHeader, abort],
          _, Receive.received active opened reading decoded bad fits, related⟩
      · refine ⟨.Blocked wire, rust,
          by simp [TransportSessionConnectionBWriteAReadPTOutputN.receive_record_header, ran,
            TransportSessionConnectionBWriteAReadPTOutputN.receive_content_header, checkHeader, abort],
          rfl, rfl, ?_⟩
        have excluded := Alerts.abort_refusal_excludes w k services aead inst alert
          rep notifies active (by simpa only [readState] using keys) abort
        have badChecks : ¬ TlsEngine.Good (TlsEngine.recordChecks cfg spec.connection frame) := by
          intro good
          have clean := (TlsEngine.fault_eq_none _).mpr good
          simp [meaning.1] at clean
        rcases spec with ⟨c, pending⟩
        change c.failed = false at active
        change c.readClosed = false at opened
        intro target transition
        cases transition with
        | input _ _ _ _ _ step capacity =>
          cases step with
          | ignored _ ignored => simp [active, opened] at ignored
          | malformedRecord _ _ _ _ _ _ _ error _ => simp [decoded] at error
          | receive _ _ record _ _ _ _ decoded' received =>
            have same : record = frame := by simpa [decoded] using decoded'.symm
            subst record
            cases received with
            | ccs _ _ good => exact badChecks good
            | plain _ _ _ _ good => exact badChecks good
            | encrypted _ _ _ _ _ _ _ good => exact badChecks good
            | badHeader _ _ _ _ _ _ aborted =>
              exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity
            | badMac _ _ _ _ good => exact badChecks good
            | badInner _ _ _ _ _ _ good => exact badChecks good
            | skip _ skip => exact meaning.2 skip
            | skipExceeded _ _ _ skip => exact meaning.2 skip
            | exhausted _ _ _ _ aborted =>
              exact Nat.not_le_of_lt (excluded _ _ _ aborted) capacity

end TlsRust.ReadHeader

#print axioms TlsRust.ReadHeader.receive_record_header_step
