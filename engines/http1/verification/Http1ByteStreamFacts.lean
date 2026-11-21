import Http1EngineSpec
import OctetsProofs
import FictionetEngineHttp1.Groups.rules_Http1_take_below

/-!
The lower HTTP seam uses the common service's values. The first facts
connect ordered ranges and terminal events to the existing decoder feed;
they do not turn raw bytes into decoded content. The remaining facts are
over the Aeneas translation of HTTP's actual receive slot and admission.
They do not yet prove the decoder loop or the whole engine refines Fed.
-/

namespace HttpSpec.Interface

theorem stream_data_fed {cfg : Config} {facts : ApplicationFacts}
    {dcfg : Http1Spec.Interface.DecoderConfig} {dec : Http1Spec.Interface.Decoder}
    {s : State} {w : Wire} (h : Fed cfg facts dcfg dec s w)
    (openStream : w.conn = .open) (span : _root_.ByteStream.Service.Range) :
    Fed cfg facts dcfg dec s { w with input := w.input ++ span.bytes } := by
  simpa [openStream] using Fed.arrive span.bytes .open h openStream

theorem stream_end_fed {cfg : Config} {facts : ApplicationFacts}
    {dcfg : Http1Spec.Interface.DecoderConfig} {dec : Http1Spec.Interface.Decoder}
    {s : State} {w : Wire} (h : Fed cfg facts dcfg dec s w)
    (openStream : w.conn = .open) (ending : _root_.ByteStream.Service.ReceiveEnd) :
    Fed cfg facts dcfg dec s { w with conn := ByteStream.connectionEnd ending } := by
  simpa using Fed.arrive [] (ByteStream.connectionEnd ending) h openStream

theorem stream_end_input (ending : _root_.ByteStream.Service.ReceiveEnd) (leftover : Bool) :
    EofInput (ByteStream.connectionEnd ending) leftover
      (.eof (decide (ending = .normal)) leftover) := by
  cases ending <;> constructor

/-- Either half failure makes HTTP fail the exchange. It is not a normal
EOF that could complete a close-delimited message. -/
theorem stream_failure_fed {cfg : Config} {facts : ApplicationFacts}
    {dcfg : Http1Spec.Interface.DecoderConfig} {dec : Http1Spec.Interface.Decoder}
    {s : State} {w : Wire} (h : Fed cfg facts dcfg dec s w) (live : s.live = true) :
    Fed cfg facts dcfg dec
      (close { abandonResponse s with read := .ended, transport := [] }) w :=
  Fed.other h rfl (.move _ _ _ live (.transportFailed s))

end HttpSpec.Interface

namespace Http1EngineProofs

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_http1
open byte_stream.octets (Octets)

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (ref : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (clone : core.clone.Clone B)
    (head : fields.Head H)
    (knowledge : fictionet_proto_http1.http1.send.Knowledge K) (clock : Clock C)

def receiveEnd : fictionet_interface_byte_stream.ReceiveEnd → _root_.ByteStream.Service.ReceiveEnd
  | .Normal => .normal
  | .Truncated => .truncated

/-- Admission reserves the one owned range slot before reading any event. -/
theorem room_below_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.room_below ref asMut clone head knowledge clock s =
      ok (!s.handed && s.segment.isNone) := by
  cases hs : s.segment <;> simp [rules.Http1.room_below, hs, core.option.Option.is_none]

/-- The translated receiver moves exactly the supplied owner into its
empty slot. The full backing allocation, not just visible bytes, must fit. -/
theorem take_data_spec (view : B → Slice U8) (law : OctetsProofs.BufferView ref view)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (span : Octets B)
    (empty : s.segment = none)
    (size : (OctetsProofs.length span).val ≤ s.config.stream_segment.val)
    (backing : OctetsProofs.backing view span ≤ s.config.stream_backing.val) :
    rules.Http1.take_below ref asMut clone head knowledge clock s (.Data span) =
      ok { s with segment := some ⟨span, 0#usize⟩ } := by
  obtain ⟨n, hn, hv⟩ := OctetsProofs.backing_len_spec ref view law span
  simp [rules.Http1.take_below, OctetsProofs.len_spec, hn, empty,
    core.option.Option.is_some, UScalar.lt_equiv, hv, Nat.not_lt.mpr size,
    Nat.not_lt.mpr backing]

/-- Item-independent Room is sufficient to accept every range within
the negotiated limits, without asking for a grant or cloning its owner. -/
theorem room_accepts_data (view : B → Slice U8) (law : OctetsProofs.BufferView ref view)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (span : Octets B)
    (room : rules.Http1.room_below ref asMut clone head knowledge clock s = ok true)
    (size : (OctetsProofs.length span).val ≤ s.config.stream_segment.val)
    (backing : OctetsProofs.backing view span ≤ s.config.stream_backing.val) :
    rules.Http1.take_below ref asMut clone head knowledge clock s (.Data span) =
      ok { s with segment := some ⟨span, 0#usize⟩ } := by
  have empty : s.segment = none := by
    cases hs : s.segment <;> simp_all [room_below_spec]
  exact take_data_spec ref asMut clone head knowledge clock view law s span empty size backing

/-- The actual stepping loop leaves the source untouched when the slot
has no room. The source need not be inspected to discover backpressure. -/
theorem blocked_loop_keeps_source {I : Type}
    (source : fictionet_core.Source I
      (fictionet_core.stack.Up (fictionet_interface_byte_stream.Event B)))
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (input : I) (did : Bool)
    (blocked : rules.Http1.room_below ref asMut clone head knowledge clock s = ok false) :
    Http1.Insts.Fictionet_coreSMUpEvent.step_loop ref asMut clone head knowledge clock source s input did =
      ok (s, input, did) := by
  rw [Http1.Insts.Fictionet_coreSMUpEvent.step_loop]
  simp [blocked]

/-- A producer that ignores Room cannot overwrite an owner HTTP still
holds. The engine records the contract violation and retains that owner. -/
theorem occupied_data_spec (view : B → Slice U8) (law : OctetsProofs.BufferView ref view)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (span : Octets B) (held : Held B)
    (occupied : s.segment = some held) :
    rules.Http1.take_below ref asMut clone head knowledge clock s (.Data span) =
      ok { s with below := .Failed, overrun := true } := by
  obtain ⟨n, hn, _⟩ := OctetsProofs.backing_len_spec ref view law span
  simp [rules.Http1.take_below, OctetsProofs.len_spec, hn, occupied,
    core.option.Option.is_some]

theorem take_end_open (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ending : fictionet_interface_byte_stream.ReceiveEnd) (h : s.below = .Open) :
    rules.Http1.take_below ref asMut clone head knowledge clock s (.Ended ending) =
      ok { s with below := .Ended ending } := by
  simp [rules.Http1.take_below, h]

theorem take_read_failure (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cause : fictionet_interface_byte_stream.Failure) :
    rules.Http1.take_below ref asMut clone head knowledge clock s (.ReadFailed cause) =
      ok { s with below := .Failed } := rfl

theorem take_write_failure (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cause : fictionet_interface_byte_stream.Failure) :
    rules.Http1.take_below ref asMut clone head knowledge clock s (.WriteFailed cause) =
      ok { s with below := .Failed } := rfl

theorem take_failure (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (cause : fictionet_interface_byte_stream.Failure) :
    rules.Http1.take_below ref asMut clone head knowledge clock s (.Failed cause) =
      ok { s with below := .Failed } := rfl

/-- Local write completion is not peer receipt or receive EOF. -/
theorem take_write_finished (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.take_below ref asMut clone head knowledge clock s .WriteFinished = ok s := rfl

theorem take_closed (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.take_below ref asMut clone head knowledge clock s .Closed = ok s := rfl

/-- Only the receive slot is covered here. Decoder storage and the HTTP
queues have separate bounds; this is not a whole-engine memory theorem. -/
def ReceiveFits (view : B → Slice U8) (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop :=
  ∀ held, s.segment = some held →
    (OctetsProofs.length held.bytes).val ≤ s.config.stream_segment.val ∧
    OctetsProofs.backing view held.bytes ≤ s.config.stream_backing.val ∧
    held.at.val ≤ (OctetsProofs.length held.bytes).val

/-- Every event is handled, including contract-violating data. No receive
call can enlarge the slot past its negotiated visible or backing limits. -/
theorem take_below_bounded (view : B → Slice U8) (law : OctetsProofs.BufferView ref view)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (fits : ReceiveFits view s)
    (event : fictionet_interface_byte_stream.Event B) :
    ∃ t, rules.Http1.take_below ref asMut clone head knowledge clock s event = ok t ∧ ReceiveFits view t := by
  cases event with
  | Data span =>
    obtain ⟨n, hn, hv⟩ := OctetsProofs.backing_len_spec ref view law span
    simp only [rules.Http1.take_below, OctetsProofs.len_spec, hn, bind_ok]
    split
    · exact ⟨_, rfl, fits⟩
    · rename_i accepted
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at accepted
      intro held hh
      have he : held = ⟨span, 0#usize⟩ := (Option.some.inj hh).symm
      subst held
      have hs := (UScalar.le_equiv _ _).mp (not_lt.mp accepted.1.2)
      have hb := (UScalar.le_equiv _ _).mp (not_lt.mp accepted.2)
      exact ⟨hs, by dsimp only; omega, Nat.zero_le _⟩
  | Ended ending =>
    cases hb : s.below <;>
      simp only [rules.Http1.take_below, hb, bind_ok]
    all_goals exact ⟨_, rfl, fits⟩
  | ReadFailed _ | WriteFailed _ | Failed _ | WriteFinished | Closed =>
    exact ⟨_, rfl, fits⟩

#print axioms room_below_spec
#print axioms take_data_spec
#print axioms room_accepts_data
#print axioms blocked_loop_keeps_source
#print axioms occupied_data_spec
#print axioms take_below_bounded
#print axioms HttpSpec.Interface.stream_end_input
#print axioms HttpSpec.Interface.stream_failure_fed

end Http1EngineProofs
