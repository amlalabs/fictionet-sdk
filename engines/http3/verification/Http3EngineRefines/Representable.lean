import Http3EngineRefines.Instance
import Http3EngineRefines.FrameNamed
import Http3EngineRefines.Encode

/-! # Which spec inputs the Rust `Event` names

`step_representable`: from a related state, every input in the machine
domain (`InDomain`: a clock reading below 2^64) the spec can step on has a
Rust event, for the constructors `Covered` lists. A frame is covered when
it carries no field section and no content (SETTINGS, GOAWAY, MAX_PUSH_ID,
CANCEL_PUSH, unknown and reserved types: `frame_named`). The other spec
constructors and frames have no Rust event yet (DATA and field-section
frames, field sections, DATA chunks, QPACK encoder instructions, application sends
other than GOAWAY, graceful closure, owed decoder feedback and MAX_PUSH_ID,
and push streams and promises). -/

open Aeneas Aeneas.Std Result
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- The encoder-stream instructions that carry no octets. -/
def OctetFree : Http3Engine.EncoderInstr → Prop
  | .setCapacity _ | .duplicate _ => True
  | _ => False

/-- The spec constructors `step_representable` covers. -/
def Covered : Http3Engine.Event → Prop
  | .sendOpportunity | .openQpack _ | .allocate _ | .abandonAllocation _ _ | .retireStream _
  | .opened _ _ | .openFailed _ _ | .earlyOutcome _ _ | .earlyRestarted _ _ | .transportClosed _
  | .peerOpen _ | .dataChunk _ _ | .prefix _ _ _ | .sectionPrefix _ _ _ | .sectionRequired _ _ _ | .sectionTooLarge _ _
  | .decoder _ _ | .malformed _ _ | .finish _ | .reset _ _
  | .stop _ _
  | .unknownData _ _
  | .increasePush _ | .cancelRequest _ _ | .stopReading _ | .sendGoaway _ | .feedback _ | .gracefulClose
  | .tick _
  | .transportActivity
  | .excessive | .keepalive | .idleClose | .abortConnection | .originInvalid
  | .serviceUnavailable | .drain _ _ => True
  /- A frame with no field section and no content: SETTINGS, GOAWAY,
  MAX_PUSH_ID, CANCEL_PUSH, and unknown or reserved types. DATA and the
  field-section frames come with the request receive path (brief 3b). -/
  | .frame _ v _ _ _ => v.sec = none ∧ ∀ b, v ≠ .data b
  /- An encoder-stream instruction with no octets: Set Dynamic Table
  Capacity and Duplicate. The two inserts come with octet storage (3d).
  While no insert has a Rust event, `Rel` pins both tables empty
  (`Unfilled.qpack`), so what this covers is Set Dynamic Table Capacity on
  the empty table: a Duplicate never steps from a related state (its case
  below is closed by that), and no resize evicts. A Duplicate that succeeds
  and a resize that evicts are not covered until 3d relates the entries. -/
  | .encoder _ i => OctetFree i
  /- An application encoder instruction with no octets (the same two, with
  the same restriction to the empty table). -/
  | .encode i _ => OctetFree i
  | _ => False

theorem varint_lt {n : Nat} (h : Http3Engine.VarInt n) : n < 2 ^ 64 := by
  unfold Http3Engine.VarInt at h
  have : Http3Spec.varintMax < 2 ^ 64 := by
    simp [Http3Spec.varintMax, Wire.Varint.max]
  omega

def u64Of (n : Nat) (h : n < 2 ^ 64) : U64 := UScalar.ofNatCore n h

theorem u64Of_val (n : Nat) (h : n < 2 ^ 64) : (u64Of n h).val = n := by
  simp [u64Of, UScalar.ofNatCore_val_eq]

def rustCritical : Http3Engine.Critical → fictionet_engine_http3.Critical
  | .control => .Control
  | .encoder => .Encoder
  | .decoder => .Decoder

theorem critical_rust (k : Http3Engine.Critical) : critical (rustCritical k) = k := by
  cases k <;> rfl

def rustDirection : Http3Stream.Direction → fictionet_engine_http3.Direction
  | .bidi => .Bidi
  | .uni => .Uni

theorem direction_rust (d : Http3Stream.Direction) : direction (rustDirection d) = d := by
  cases d <;> rfl

/-- Every error a provider can report has a Rust error. -/
theorem error_rust (err : Http3Engine.Error) (h : Http3Engine.ProviderApplicationError err) :
    ∃ e, error e = err := by
  cases err with
  | noError => exact ⟨.NoError, rfl⟩
  | general => exact ⟨.General, rfl⟩
  | internal => exact ⟨.Internal, rfl⟩
  | streamCreation => exact ⟨.StreamCreation, rfl⟩
  | closedCritical => exact ⟨.ClosedCritical, rfl⟩
  | frameUnexpected => exact ⟨.FrameUnexpected, rfl⟩
  | frame => exact ⟨.Frame, rfl⟩
  | excessiveLoad => exact ⟨.ExcessiveLoad, rfl⟩
  | id => exact ⟨.Id, rfl⟩
  | settings => exact ⟨.Settings, rfl⟩
  | missingSettings => exact ⟨.MissingSettings, rfl⟩
  | requestRejected => exact ⟨.RequestRejected, rfl⟩
  | requestCancelled => exact ⟨.RequestCancelled, rfl⟩
  | requestIncomplete => exact ⟨.RequestIncomplete, rfl⟩
  | message => exact ⟨.Message, rfl⟩
  | connect => exact ⟨.Connect, rfl⟩
  | versionFallback => exact ⟨.VersionFallback, rfl⟩
  | decompression => exact ⟨.Decompression, rfl⟩
  | encoderStream => exact ⟨.EncoderStream, rfl⟩
  | decoderStream => exact ⟨.DecoderStream, rfl⟩
  | unknown code =>
    have hc : code < 2 ^ 64 := varint_lt (by simpa [Http3Engine.ProviderApplicationError, Http3Engine.Error.code] using h)
    exact ⟨.Unknown (u64Of code hc), by simp [error, u64Of_val]⟩

/-- Every fault the byte reader reports has a Rust fault. -/
theorem fault_rust (flt : Http3Engine.Fault)
    (h : flt.error = .frame ∨ flt.error = .encoderStream ∨ flt.error = .decoderStream ∨
      flt.error = .decompression) : ∃ f, fault f = flt := by
  obtain ⟨er, sc⟩ := flt
  have hs : ∃ sc', scope sc' = sc := by
    cases sc
    · exact ⟨.Stream, rfl⟩
    · exact ⟨.Connection, rfl⟩
  obtain ⟨sc', rfl⟩ := hs
  simp only at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨⟨.Frame, sc'⟩, rfl⟩
  · exact ⟨⟨.EncoderStream, sc'⟩, rfl⟩
  · exact ⟨⟨.DecoderStream, sc'⟩, rfl⟩
  · exact ⟨⟨.Decompression, sc'⟩, rfl⟩

/-- Every open failure has a Rust one. -/
theorem failure_rust (f : Http3Stream.OpenFailure) : ∃ f', failure f' = f := by
  cases f
  · exact ⟨.Closed, rfl⟩
  · exact ⟨.Exhausted, rfl⟩

/-- Every close cause a provider may report has a Rust one. -/
theorem cause_rust (k : Http3Stream.CloseCause) (h : k.Valid) : ∃ k', cause k' = k := by
  cases k with
  | application code =>
    have hc : code < 2 ^ 64 := by
      simp only [Http3Stream.CloseCause.Valid, Http3Stream.streamBound] at h; omega
    exact ⟨.Application (u64Of code hc), by simp [cause, u64Of_val]⟩
  | transport code =>
    have hc : code < 2 ^ 64 := by
      simp only [Http3Stream.CloseCause.Valid, Http3Stream.streamBound] at h; omega
    exact ⟨.Transport (u64Of code hc), by simp [cause, u64Of_val]⟩
  | tls alert =>
    have hc : alert < 2 ^ 8 := by
      simp only [Http3Stream.CloseCause.Valid] at h; omega
    exact ⟨.Tls (UScalar.ofNatCore alert hc), by simp [cause, UScalar.ofNatCore_val_eq]⟩
  | idleTimeout => exact ⟨.IdleTimeout, rfl⟩
  | handshakeFailure => exact ⟨.HandshakeFailure, rfl⟩
  | localExhaustion => exact ⟨.LocalExhaustion, rfl⟩
  | providerClosed => exact ⟨.ProviderClosed, rfl⟩

/-- The open request a related state holds pending is a Rust request. -/
theorem pending_rust (h : Core c s a) {d : Http3Stream.Direction} {r : Http3Stream.OpenRequest}
    (hp : Http3Engine.applicationPending a d = some r) : ∃ r', request r' = r := by
  cases d
  · simp only [Http3Engine.applicationPending, h.applicationBidi] at hp
    cases hx : s.application_bidi with
    | none => rw [hx] at hp; cases hp
    | some v => rw [hx] at hp; simp only [Option.map_some, Option.some.injEq] at hp; exact ⟨v, hp⟩
  · simp only [Http3Engine.applicationPending, h.applicationUni] at hp
    cases hx : s.application_uni with
    | none => rw [hx] at hp; cases hp
    | some v => rw [hx] at hp; simp only [Option.map_some, Option.some.injEq] at hp; exact ⟨v, hp⟩

theorem opening_rust (h : Core c s a) {r : Http3Stream.OpenRequest}
    (hp : a.opening = some r) : ∃ r', request r' = r := by
  rw [h.opening] at hp
  cases hx : s.opening with
  | none => rw [hx] at hp; cases hp
  | some v => rw [hx] at hp; simp only [Option.map_some, Option.some.injEq] at hp; exact ⟨v, hp⟩

/-- A stream a related state names has a 64-bit identity. -/
theorem stream_lt (h : Core c s a) {id : Nat} {r : Http3Engine.Stream} (hs : a.streams id = some r) :
    id < 2 ^ 64 := by
  obtain ⟨rs, _, _, _, hst⟩ := h.rowsHeld
  rw [hst] at hs
  unfold lookup at hs
  cases hf : rs.find? (fun p => p.1.val == id) with
  | none => rw [hf] at hs; cases hs
  | some p =>
    have := List.find?_some hf
    simp only [beq_iff_eq] at this
    rw [← this]
    exact p.1.hBounds

/-- What a spec step is: a drain, a core result, or a reset's cancellation
alternative. -/
theorem step_cases {c : Http3Engine.Config} {a a' : Http3Engine.Connection} {e : Http3Engine.Event}
    (st : Http3Engine.Step c a e a') :
    (∃ l u, e = .drain l u ∧ l ≤ a.lower.length ∧ u ≤ a.upper.length) ∨
    (∃ a'', Http3Engine.CoreStep c a e a'') ∨
    (∃ id err, e = .reset id err ∧ Http3Engine.ProviderStreamId id ∧ Http3Engine.ProviderApplicationError err) := by
  rcases st with ⟨_, _, mid, _, result, _, _⟩ | ⟨l, u, he, hl, hu, _⟩
  · cases result with
    | core _ v => exact Or.inr (Or.inl ⟨_, v⟩)
    | escalate _ _ _ v => exact Or.inr (Or.inl ⟨_, v⟩)
    | errorResponse _ _ _ _ _ _ _ v => exact Or.inr (Or.inl ⟨_, v⟩)
    | finalInsteadOfContinue _ _ _ _ _ _ _ v => exact Or.inr (Or.inl ⟨_, v⟩)
    | otherOversizedStatus _ _ _ _ _ _ _ v => exact Or.inr (Or.inl ⟨_, v⟩)
    | cancelAfterReset id r err input server found request openHalf provider wire direction =>
      exact Or.inr (Or.inr ⟨id, err, input, provider, wire⟩)
  · exact Or.inl ⟨l, u, he, hl, hu⟩

/-- Every covered input the spec steps on from a related state has a Rust
event. -/
theorem step_representable (h : Rel c s a) {e : Http3Engine.Event} {a' : Http3Engine.Connection}
    (st : Http3Engine.Step c a e a') (cov : Covered e) (dom : Http3Engine.Interface.InDomain e) :
    Representable e := by
  rw [representable_iff]
  have hlow : a.lower.length < 2 ^ 64 := by
    obtain ⟨xs, hxs, hxa⟩ := h.lowerHeld
    obtain ⟨n, _, hnv⟩ := DequeProofs.len_spec s.lower xs hxs
    have := n.hBounds
    rw [hxa, List.length_map, ← hnv]
    rcases System.Platform.numBits_eq with e | e <;> simp [e] at this ⊢ <;> omega
  have hup : a.upper.length < 2 ^ 64 := by
    obtain ⟨ys, hys, hya⟩ := h.upperHeld
    obtain ⟨n, _, hnv⟩ := DequeProofs.len_spec s.upper ys hys
    have := n.hBounds
    rw [hya, List.length_map, ← hnv]
    rcases System.Platform.numBits_eq with e | e <;> simp [e] at this ⊢ <;> omega
  rcases step_cases st with ⟨l, u, rfl, hl, hu⟩ | ⟨a'', cs⟩ | ⟨id, err, rfl, hp, hw⟩
  · exact ⟨.Drain (u64Of l (by omega)) (u64Of u (by omega)), by simp [EventRel, u64Of_val]⟩
  · cases e <;> simp only [Covered] at cov
    · exact ⟨.SendOpportunity, rfl⟩
    · rename_i k; exact ⟨.OpenQpack (rustCritical k), by simp [EventRel, critical_rust]⟩
    · rename_i d; exact ⟨.Allocate (rustDirection d), by simp [EventRel, direction_rust]⟩
    · rename_i d id
      cases cs with
      | abandonAllocation _ _ valid =>
        obtain ⟨hav, _⟩ := valid
        have hlt : id < 2 ^ 64 := by
          cases d
          · have e := h.availableBidi
            simp only [Http3Engine.availableStream] at hav
            rw [e] at hav
            cases hx : s.available_bidi with
            | none => rw [hx] at hav; cases hav
            | some v => rw [hx] at hav; simp at hav; rw [← hav]; exact v.hBounds
          · have e := h.availableUni
            simp only [Http3Engine.availableStream] at hav
            rw [e] at hav
            cases hx : s.available_uni with
            | none => rw [hx] at hav; cases hav
            | some v => rw [hx] at hav; simp at hav; rw [← hav]; exact v.hBounds
        exact ⟨.AbandonAllocation (rustDirection d) (u64Of id hlt), by simp [EventRel, direction_rust, u64Of_val]⟩
    · rename_i id
      cases cs with
      | retireStream _ ready =>
        obtain ⟨r, hs, _⟩ := ready
        exact ⟨.RetireStream (u64Of id (stream_lt h.toCore hs)), by simp [EventRel, u64Of_val]⟩
    · rename_i r id
      cases cs with
      | allocated _ _ pending _ _ _ _ fresh =>
        obtain ⟨r', hr'⟩ := pending_rust h.toCore pending
        exact ⟨.Opened r' (u64Of id (varint_lt fresh.1)), by simp [EventRel, u64Of_val, hr']⟩
      | opened _ _ _ pending _ _ _ fresh =>
        obtain ⟨r', hr'⟩ := opening_rust h.toCore pending
        exact ⟨.Opened r' (u64Of id (varint_lt fresh.1)), by simp [EventRel, u64Of_val, hr']⟩
    · rename_i r reason
      obtain ⟨f', hf'⟩ := failure_rust reason
      cases cs with
      | allocationFailed _ _ pending _ _ _ =>
        obtain ⟨r', hr'⟩ := pending_rust h.toCore pending
        exact ⟨.OpenFailed r' f', by simp [EventRel, hr', hf']⟩
      | openFailed _ _ pending _ _ =>
        obtain ⟨r', hr'⟩ := opening_rust h.toCore pending
        exact ⟨.OpenFailed r' f', by simp [EventRel, hr', hf']⟩
    · rename_i id
      cases cs with
      | peerOpen _ provider _ _ =>
        exact ⟨.PeerOpen (u64Of id (varint_lt provider.1)), by simp [EventRel, u64Of_val]⟩
    · rename_i id bytes
      cases cs with
      | dataChunk _ _ lb source _ =>
        obtain ⟨r, hs, _⟩ := source
        exact ⟨.DataChunk (u64Of id (stream_lt h.toCore hs)) (u64Of bytes.length (varint_lt lb)),
          bytes, by simp [u64Of_val], by simp [u64Of_val]⟩
    · rename_i id kind stop
      cases cs with
      | «prefix» _ _ _ wire source =>
        obtain ⟨r, hs, _⟩ := source
        exact ⟨.Prefix (u64Of id (stream_lt h.toCore hs)) (u64Of kind (varint_lt wire)) stop,
          by simp [EventRel, u64Of_val]⟩
    · rename_i id v d x rp
      obtain ⟨hsec, hdata⟩ := cov
      cases cs with
      | frame _ raw limits r _ _ _ found source tb lb dec ready =>
        obtain ⟨f, hf⟩ := frame_named tb lb dec hsec hdata
        exact ⟨.Frame (u64Of id (stream_lt h.toCore found)) f d, _, x, rp, hf, by simp [u64Of_val]⟩
    · rename_i id push pfx
      cases cs with
      | sectionPrefix _ _ _ pb rdy =>
        obtain ⟨r, count, hs, _, hpend, _, henc, _, _⟩ := rdy
        have hid := stream_lt h.toCore hs
        obtain ⟨rs, -, -, -, hst⟩ := h.rowsHeld
        rw [hst] at hs
        obtain ⟨v, rfl, _⟩ := lookup_some hs
        have hencl : pfx.encodedRequired < 2 ^ 64 := by
          rw [← henc]
          cases hv : v.pending <;> simp [row, hv] at hpend
          rename_i c'
          rw [← hpend]; simp only [requiredSection]; exact c'.encoded.hBounds
        have hdl : pfx.delta < 2 ^ 64 := by simpa [Http3Engine.Interface.InDomain] using dom
        obtain ⟨e0, sg, d0⟩ := pfx
        have hp : prefixOf ⟨u64Of e0 hencl, sg, u64Of d0 hdl⟩ = ⟨e0, sg, d0⟩ := by
          simp [prefixOf, u64Of_val]
        cases push with
        | none =>
          exact ⟨.SectionPrefix (u64Of id hid) none ⟨u64Of e0 hencl, sg, u64Of d0 hdl⟩,
            by simp [EventRel, u64Of_val, hp]⟩
        | some q =>
          have hq : q < 2 ^ 64 := varint_lt (pb q rfl)
          exact ⟨.SectionPrefix (u64Of id hid) (some (u64Of q hq)) ⟨u64Of e0 hencl, sg, u64Of d0 hdl⟩,
            by simp [EventRel, u64Of_val, hp]⟩
    · rename_i id push enc
      cases cs with
      | sectionRequired _ _ _ pb source _ =>
        obtain ⟨r, hs, _⟩ := source
        have henc : enc < 2 ^ 64 := by simpa [Http3Engine.Interface.InDomain] using dom
        cases push with
        | none =>
          exact ⟨.SectionRequired (u64Of id (stream_lt h.toCore hs)) none (u64Of enc henc),
            by simp [EventRel, u64Of_val]⟩
        | some p =>
          have hp : p < 2 ^ 64 := varint_lt (pb p rfl)
          exact ⟨.SectionRequired (u64Of id (stream_lt h.toCore hs)) (some (u64Of p hp)) (u64Of enc henc),
            by simp [EventRel, u64Of_val]⟩
    · rename_i id m
      cases cs with
      | sectionTooLarge _ _ _ lines _ _ ready =>
        obtain ⟨_, r, _, hs, _⟩ := ready
        have hm : (lines.map Http3Engine.representationMinimum).sum < 2 ^ 64 := by
          simpa [Http3Engine.Interface.InDomain] using dom
        exact ⟨.SectionTooLarge (u64Of id (stream_lt h.toCore hs)) (u64Of _ hm), by simp [EventRel, u64Of_val]⟩
    · rename_i id i
      cases cs with
      | encoder _ _ source =>
        obtain ⟨r, hs, _⟩ := source
        have hid := stream_lt h.toCore hs
        cases i <;> simp only [OctetFree] at cov
        · rename_i n
          have hn : n < 2 ^ 64 := by simpa [InDomain, Http3Engine.Interface.EncoderInDomain] using dom
          exact ⟨.Encoder (u64Of id hid) (.SetCapacity (u64Of n hn)), by simp [EventRel, encoderInstr, u64Of_val]⟩
        · rename_i n
          have hn : n < 2 ^ 64 := by simpa [InDomain, Http3Engine.Interface.EncoderInDomain] using dom
          exact ⟨.Encoder (u64Of id hid) (.Duplicate (u64Of n hn)), by simp [EventRel, encoderInstr, u64Of_val]⟩
    · rename_i id i
      cases cs with
      | decoder _ _ source =>
        obtain ⟨r, hs, _⟩ := source
        have hid := stream_lt h.toCore hs
        cases i with
        | sectionAck x =>
          exact ⟨.Decoder (u64Of id hid) (.SectionAck (u64Of x (by simpa [InDomain] using dom))),
            by simp [EventRel, decoderInstr, u64Of_val]⟩
        | streamCancel x =>
          exact ⟨.Decoder (u64Of id hid) (.StreamCancel (u64Of x (by simpa [InDomain] using dom))),
            by simp [EventRel, decoderInstr, u64Of_val]⟩
        | insertCountIncrement x =>
          exact ⟨.Decoder (u64Of id hid) (.InsertCountIncrement (u64Of x (by simpa [InDomain] using dom))),
            by simp [EventRel, decoderInstr, u64Of_val]⟩
    · rename_i id flt
      cases cs with
      | malformed _ _ valid _ _ =>
        obtain ⟨r, hs, hv⟩ := valid
        have herr : flt.error = .frame ∨ flt.error = .encoderStream ∨ flt.error = .decoderStream ∨
            flt.error = .decompression := by
          rcases hv with ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩ | ⟨he, -⟩
          · exact Or.inl he
          · exact Or.inr (Or.inl he)
          · exact Or.inr (Or.inr (Or.inl he))
          · exact Or.inr (Or.inr (Or.inr he))
        obtain ⟨f', hf'⟩ := fault_rust flt herr
        exact ⟨.Malformed (u64Of id (stream_lt h.toCore hs)) f', by simp [EventRel, u64Of_val, hf']⟩
    · rename_i id
      cases cs with
      | finish _ provider _ =>
        exact ⟨.Finish (u64Of id (varint_lt provider)), by simp [EventRel, u64Of_val]⟩
    · rename_i id err
      cases cs with
      | reset _ _ provider wire _ =>
        obtain ⟨e', he'⟩ := error_rust err wire
        exact ⟨.Reset (u64Of id (varint_lt provider)) e', by simp [EventRel, u64Of_val, he']⟩
    · rename_i id err
      cases cs with
      | stop _ _ provider wire _ =>
        obtain ⟨e', he'⟩ := error_rust err wire
        exact ⟨.Stop (u64Of id (varint_lt provider)) e', by simp [EventRel, u64Of_val, he']⟩
    · rename_i id bytes
      cases cs with
      | ignored _ _ valid lb =>
        obtain ⟨r, hs, _⟩ := valid
        exact ⟨.UnknownData (u64Of id (stream_lt h.toCore hs)) (u64Of bytes.length (varint_lt lb)),
          bytes, by simp [u64Of_val], by simp [u64Of_val]⟩
    · rename_i push
      cases cs with
      | increasePush _ valid =>
        exact ⟨.IncreasePush (u64Of push (varint_lt valid.2.2.1)), by simp [EventRel, u64Of_val]⟩
    · rename_i id err
      cases cs with
      | cancelRequest _ _ valid =>
        obtain ⟨r, hs, hc⟩ := valid
        have herr : err = .requestCancelled ∨ err = .requestRejected := by
          unfold Http3Engine.CanCancelRequest at hc
          split_ifs at hc <;> tauto
        have hid := stream_lt h.toCore hs
        rcases herr with rfl | rfl
        · exact ⟨.CancelRequest (u64Of id hid) .RequestCancelled, by simp [EventRel, u64Of_val, error]⟩
        · exact ⟨.CancelRequest (u64Of id hid) .RequestRejected, by simp [EventRel, u64Of_val, error]⟩
    · rename_i id
      cases cs with
      | stopReading _ _ valid =>
        have hs : ∃ r, a.streams id = some r := by
          unfold Http3Engine.stopReading at valid
          cases hr : a.streams id with
          | none => simp [hr] at valid
          | some r => exact ⟨r, rfl⟩
        obtain ⟨r, hs⟩ := hs
        exact ⟨.StopReading (u64Of id (stream_lt h.toCore hs)), by simp [EventRel, u64Of_val]⟩
    · rename_i bound
      cases cs with
      | goaway _ valid =>
        exact ⟨.SendGoaway (u64Of bound (varint_lt valid.2.1)), by simp [EventRel, u64Of_val]⟩
    · rename_i i source
      cases cs with
      | encode _ _ next valid =>
        obtain ⟨_, happ, _, hsrc⟩ := valid
        have he := encoding_empty h.toCore
        cases i <;> simp only [OctetFree] at cov
        · rename_i n
          have hsn : source = none := by
            cases source with
            | none => rfl
            | some f => exact ((hsrc f rfl).2).elim
          subst hsn
          have hle : n ≤ a.peerSettings.table := by
            by_contra hc
            simp [Http3Engine.applyEncoder, hc] at happ
          have htab : a.peerSettings.table < 2 ^ 64 := by
            rw [h.peerSettings]; exact s.peer_settings.table.hBounds
          exact ⟨.Encode (.SetCapacity (u64Of n (by omega))), by simp [EventRel, encoderInstr, u64Of_val]⟩
        · exfalso
          rw [he] at happ
          simp [Http3Engine.applyEncoder, Http3Engine.nameReference] at happ
    · rename_i i
      cases cs with
      | feedbackOne _ _ valid =>
        obtain ⟨x, rfl⟩ := feedback_one_some h.toCore valid
        exact ⟨.Feedback (.StreamCancel x), rfl⟩
    · rename_i ms
      exact ⟨.Tick (u64Of ms (by simpa [Http3Engine.Interface.InDomain] using dom)), by simp [EventRel, u64Of_val]⟩
    · exact ⟨.TransportActivity, rfl⟩
    · rename_i epoch accepted
      cases cs with
      | earlyOutcome _ _ _ current =>
        have hb : epoch < 2 ^ 64 := by rw [current, h.epoch]; exact s.epoch.hBounds
        exact ⟨.EarlyOutcome (u64Of epoch hb) accepted, by simp [EventRel, u64Of_val]⟩
    · rename_i old new
      cases cs with
      | earlyRestarted _ _ current pending _ _ =>
        have ho : old < 2 ^ 64 := by rw [current, h.epoch]; exact s.epoch.hBounds
        have hn : new < 2 ^ 64 := by
          rw [h.restart] at pending
          cases hx : s.restart_pending with
          | none => rw [hx] at pending; cases pending
          | some v =>
            rw [hx] at pending
            simp only [Option.map_some, Option.some.injEq] at pending
            rw [← pending]; exact v.hBounds
        exact ⟨.EarlyRestarted (u64Of old ho) (u64Of new hn), by simp [EventRel, u64Of_val]⟩
    · exact ⟨.Excessive, rfl⟩
    · exact ⟨.Keepalive, rfl⟩
    · exact ⟨.IdleClose, rfl⟩
    · exact ⟨.GracefulClose, rfl⟩
    · exact ⟨.AbortConnection, rfl⟩
    · rename_i k
      cases cs with
      | transportClosed _ valid =>
        obtain ⟨k', hk'⟩ := cause_rust k valid
        exact ⟨.TransportClosed k', by simp [EventRel, hk']⟩
    · exact ⟨.OriginInvalid, rfl⟩
    · exact ⟨.ServiceUnavailable, rfl⟩
    · rename_i l u
      cases cs with
      | drain _ _ lb ub _ =>
        exact ⟨.Drain (u64Of l (by omega)) (u64Of u (by omega)), by simp [EventRel, u64Of_val]⟩
  · obtain ⟨e', he'⟩ := error_rust err hw
    exact ⟨.Reset (u64Of id (varint_lt hp)) e', by simp [EventRel, u64Of_val, he']⟩

/-- `Obligations.prepareComplete` for every covered input in the machine
domain. -/
theorem rust_prepareComplete_covered {trust : Http3Engine.SetupTrust}
    (config : Http3Engine.Config) (x : Inst ROWS LOWER UPPER) (e : Http3Engine.Event)
    (after : Http3Engine.Connection) (cov : Covered e) (dom : InDomain e)
    (reach : (rustEngine ROWS LOWER UPPER).Reachable trust config x)
    (step : Http3Engine.Step config ((rustEngine ROWS LOWER UPPER).view x) e after) :
    ((rustEngine ROWS LOWER UPPER).prepare x e).isSome = true := by
  obtain ⟨st, rfl, hc⟩ := reachable_running reach
  have step' : Http3Engine.Step st.c st.a e after := by rw [hc]; exact step
  exact rust_prepareComplete config _ e after (step_representable st.rel step' cov dom) reach step

/-- The `sectionPrefix` clause of `InDomain` from the engine's side. A Delta
Base of 2^64 or more is past the reader's limit, and RFC 9204 section 7.4
names the error for it; the reader delivers `Malformed w ⟨Decompression,
Connection⟩` (`Interface.sectionPrefix_overLimit`). Wherever the spec could
take such a prefix from a related state, that input is in the domain, has a
core step that closes the connection with QPACK_DECOMPRESSION_FAILED, and is
a Rust event. A section begun on a row makes it a request row
(`Core.pendingRows`). -/
theorem section_prefix_over_limit (h : Core c s a) {id : Nat} {push : Option Nat}
    {pfx : Qpack.Interface.Prefix} {a' : Http3Engine.Connection}
    (st : Http3Engine.CoreStep c a (.sectionPrefix id push pfx) a') :
    InDomain (.malformed id ⟨.decompression, .connection⟩) ∧
      Http3Engine.CoreStep c a (.malformed id ⟨.decompression, .connection⟩)
        (Http3Engine.connectionError a .decompression) ∧
      ∃ ev, EventRel ev (.malformed id ⟨.decompression, .connection⟩) := by
  have ready : Http3Engine.PrefixReady a id push pfx := by
    cases st with
    | sectionPrefix _ _ _ _ ready => exact ready
  obtain ⟨row, count, found, _, pending, _⟩ := ready
  have message : ∀ r, a.streams id = some r → r.kind = .request ∨ ∃ p, r.kind = .push p := by
    intro r hr
    rw [found] at hr
    cases hr
    exact Or.inl (h.pendingRows id row found (by rw [pending]; simp)).1
  obtain ⟨dom, core⟩ := sectionPrefix_overLimit st message
  obtain ⟨f, hf⟩ := fault_rust ⟨.decompression, .connection⟩ (Or.inr (Or.inr (Or.inr rfl)))
  exact ⟨dom, core, .Malformed (u64Of id (stream_lt h found)) f, by simp [EventRel, u64Of_val, hf]⟩

#print axioms section_prefix_over_limit

end Http3EngineRefines
