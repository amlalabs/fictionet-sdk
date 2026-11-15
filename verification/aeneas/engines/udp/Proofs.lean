import FictionetEngines
import Spec

open Aeneas Aeneas.Std Result fictionet_engines

namespace UdpProofs

def headerView (h : fictionet_protocols.udp.Header) : UdpSpec.Header :=
  ⟨h.source.val, h.destination.val, h.payload_length.val + 8, h.checksum.val⟩

def pieceView {B : Type} (bytes : B → List Nat) (p : fictionet_core.piece.Piece B) :
    List Nat :=
  ((bytes p.bytes).drop p.start.val).take (p.end.val - p.start.val)

def packetView {B : Type} (bytes : B → List Nat) (p : udp.Datagram B) : UdpSpec.Datagram :=
  ⟨p.source.val.map (fun x => x.val), p.destination.val.map (fun x => x.val), pieceView bytes p.bytes,
    p.reply_allowed⟩

def outputView {B : Type} (bytes : B → List Nat) : udp.Output B → UdpSpec.Output
  | .Received source destination h payload =>
      .received (source.val.map (fun x => x.val)) (destination.val.map (fun x => x.val))
        (headerView h) (pieceView bytes payload)
  | .PortUnreachable p => .portUnreachable (packetView bytes p)

def stateView {B : Type} {n : Usize} (bytes : B → List Nat) (s : udp.Udp B n) :
    UdpSpec.State :=
  ⟨s.ports.val.map (fun x => x.val), s.report_unreachable, s.out.map (outputView bytes)⟩

private theorem any_eq (ports : List U16) (port : U16) :
    List.anyM (core.cmp.PartialEqU16.eq port) ports = ok (decide (port ∈ ports)) := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.anyM]
      by_cases h : port = p
      · subst p; simp; rfl
      · simp [h, ih]

/-- The actual membership call terminates and tests precisely the configured ports. -/
theorem contains_ports {n : Usize} (ports : Array U16 n) (port : U16) :
    core.slice.Slice.contains core.cmp.PartialEqU16 (Array.to_slice ports) port =
      ok (decide (port ∈ ports.val)) := by
  simpa only [core.slice.Slice.contains, Array.to_slice, Slice.from_val] using any_eq ports.val port

/-- Construction starts idle and preserves exactly the configured receive ports and policy. -/
theorem new_idle {B : Type} {n : Usize} (ports : Array U16 n) (reports : Bool) :
    udp.Udp.new B ports reports = ok (⟨ports, reports, none⟩ : udp.Udp B n) := by
  rfl

/-- Reading returns the former output exactly once and leaves the machine idle. -/
theorem drain {B : Type} {n : Usize} (s : udp.Udp B n) :
    udp.Udp.Insts.Fictionet_coreSourceOutput.next s =
      ok (s.out, { s with out := none }) := by
  rfl

/-- The extracted output read is an allowed RFC machine transition. -/
theorem drain_refines {B : Type} {n : Usize} (bytes : B → List Nat) (s : udp.Udp B n) :
    UdpSpec.Transition (stateView bytes s) .drain
      (.drained (s.out.map (outputView bytes))) (stateView bytes { s with out := none }) := by
  exact UdpSpec.Transition.drain (stateView bytes s)

/-- A pending output blocks without even invoking an arbitrary input source. -/
theorem blocked {B I : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8))
    (src : fictionet_core.Source I (udp.Datagram B)) (s : udp.Udp B n)
    (now : fictionet_core.Time) (inputs : I) (output : udp.Output B)
    (pending : s.out = some output) :
    udp.Udp.Insts.Fictionet_coreSMDatagram.step buffer src s now inputs =
      ok (none, s, inputs) := by
  simp [udp.Udp.Insts.Fictionet_coreSMDatagram.step, pending, core.option.Option.is_some]

/-- The blocked extracted step is an allowed transition for every offered input. -/
theorem blocked_refines {B : Type} {n : Usize} (bytes : B → List Nat)
    (s : udp.Udp B n) (output : udp.Output B) (pending : s.out = some output)
    (input : Option UdpSpec.Datagram) :
    UdpSpec.Transition (stateView bytes s) (.step input) (.stepped false false)
      (stateView bytes s) := by
  exact .blocked _ (outputView bytes output) input (by simp [stateView, pending])

/-- An idle source read returning nothing produces no work or output. -/
theorem empty_step {B I : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8))
    (src : fictionet_core.Source I (udp.Datagram B)) (s : udp.Udp B n)
    (now : fictionet_core.Time) (inputs rest : I) (idle : s.out = none)
    (empty : src.next inputs = ok (none, rest)) :
    udp.Udp.Insts.Fictionet_coreSMDatagram.step buffer src s now inputs =
      ok (none, s, rest) := by
  simp [udp.Udp.Insts.Fictionet_coreSMDatagram.step, idle, core.option.Option.is_some, empty]

/-- A nonempty source causes precisely one receive call and immediate rescheduling. -/
theorem packet_step {B I : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8))
    (src : fictionet_core.Source I (udp.Datagram B)) (s after : udp.Udp B n)
    (now : fictionet_core.Time) (inputs rest : I) (p : udp.Datagram B)
    (idle : s.out = none) (pull : src.next inputs = ok (some p, rest))
    (receive : udp.Udp.receive buffer s now p = ok after) :
    udp.Udp.Insts.Fictionet_coreSMDatagram.step buffer src s now inputs =
      ok (some now, after, rest) := by
  simp [udp.Udp.Insts.Fictionet_coreSMDatagram.step, idle, core.option.Option.is_some,
    pull, receive]

/-- Rejected validation leaves the machine unchanged and cannot generate ICMP. -/
theorem invalid_discard {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : udp.Udp B n)
    (now : fictionet_core.Time) (p : udp.Datagram B) (wire : Slice U8)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (invalid : udp.decode now p.source p.destination wire = ok none) :
    udp.Udp.receive buffer s now p = ok s := by
  simp [udp.Udp.receive, read, invalid]

/-- In the extracted engine, an accepted datagram to an unbound port requests
the original packet's port-unreachable error when both policies permit it. -/
theorem unbound_unreachable {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : udp.Udp B n)
    (now : fictionet_core.Time) (p : udp.Datagram B) (wire : Slice U8)
    (h : fictionet_protocols.udp.Header)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (accepted : udp.decode now p.source p.destination wire = ok (some h))
    (unbound : h.destination ∉ s.ports.val) (reports : s.report_unreachable = true)
    (allowed : p.reply_allowed = true) :
    udp.Udp.receive buffer s now p = ok { s with out := some (.PortUnreachable p) } := by
  simp [udp.Udp.receive, read, accepted, lift, contains_ports, unbound, reports, allowed]

/-- The silent-drop control in the translated engine produces no rejection output. -/
theorem silent_control {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : udp.Udp B n)
    (now : fictionet_core.Time) (p : udp.Datagram B) (wire : Slice U8)
    (h : fictionet_protocols.udp.Header)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (accepted : udp.decode now p.source p.destination wire = ok (some h))
    (unbound : h.destination ∉ s.ports.val) (silent : s.report_unreachable = false) :
    udp.Udp.receive buffer s now p = ok s := by
  simp [udp.Udp.receive, read, accepted, lift, contains_ports, unbound, silent]

/-- A prohibited IP error reply remains suppressed in the translated engine. -/
theorem prohibited_reply {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : udp.Udp B n)
    (now : fictionet_core.Time) (p : udp.Datagram B) (wire : Slice U8)
    (h : fictionet_protocols.udp.Header)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (accepted : udp.decode now p.source p.destination wire = ok (some h))
    (unbound : h.destination ∉ s.ports.val) (prohibited : p.reply_allowed = false) :
    udp.Udp.receive buffer s now p = ok s := by
  simp [udp.Udp.receive, read, accepted, lift, contains_ports, unbound, prohibited]

/- Remaining proof statements are propositions, not assumed axioms. -/

/-- The byte parser and Internet checksum must implement the independent wire specification. -/
def WireDecodeCorrect : Prop :=
  ∀ (now : fictionet_core.Time) (source destination : Array U8 4#usize) (wire : Slice U8),
    ∃ result, udp.decode now source destination wire = ok result ∧
      result.map headerView = UdpSpec.decode
        ⟨source.val.map (fun x => x.val), destination.val.map (fun x => x.val),
          wire.val.map (fun x => x.val), false⟩

/-- For every lawful byte buffer and valid owned range, receiving a packet must
equal the RFC receive transition, including its payload range, without failure. -/
def ReceiveCorrect : Prop :=
  ∀ (B : Type) (n : Usize) (buffer : core.convert.AsRef B (Slice U8)) (bytes : B → List Nat),
    (∀ b, ∃ wire, buffer.as_ref b = ok wire ∧ wire.val.map (fun x => x.val) = bytes b) →
    ∀ (s : udp.Udp B n) now p, s.out = none →
      p.bytes.start.val ≤ p.bytes.end.val → p.bytes.end.val ≤ (bytes p.bytes.bytes).length →
      ∃ after, udp.Udp.receive buffer s now p = ok after ∧
        stateView bytes after = { stateView bytes s with
          output := UdpSpec.receive (stateView bytes s) (packetView bytes p) }

/-- Discharging the receive statement suffices to refine every scheduler step.
The premise is explicit; it is not supplied as an axiom of this library. -/
theorem step_refines_of_receive (receiveCorrect : ReceiveCorrect)
    {B I : Type} {n : Usize} (buffer : core.convert.AsRef B (Slice U8))
    (bytes : B → List Nat)
    (lawful : ∀ b, ∃ wire, buffer.as_ref b = ok wire ∧
      wire.val.map (fun x => x.val) = bytes b)
    (src : fictionet_core.Source I (udp.Datagram B)) (s : udp.Udp B n)
    (now : fictionet_core.Time) (inputs rest : I) (input : Option (udp.Datagram B))
    (validInput : ∀ p, input = some p → p.bytes.start.val ≤ p.bytes.end.val ∧
      p.bytes.end.val ≤ (bytes p.bytes.bytes).length)
    (pull : src.next inputs = ok (input, rest)) :
    ∃ wake after remaining progress,
      udp.Udp.Insts.Fictionet_coreSMDatagram.step buffer src s now inputs =
        ok (wake, after, remaining) ∧
      (wake = some now ↔ progress = true) ∧
      UdpSpec.Transition (stateView bytes s) (.step (input.map (packetView bytes)))
        (.stepped progress progress) (stateView bytes after) := by
  cases pending : s.out with
  | some output =>
      refine ⟨none, s, inputs, false, blocked buffer src s now inputs output pending, ?_, ?_⟩
      · simp
      · exact blocked_refines bytes s output pending _
  | none =>
      cases input with
      | none =>
          refine ⟨none, s, rest, false, empty_step buffer src s now inputs rest pending pull, ?_, ?_⟩
          · simp
          · exact .empty _ (by simp [stateView, pending])
      | some p =>
          obtain ⟨startBound, endBound⟩ := validInput p rfl
          obtain ⟨after, call, view⟩ :=
            receiveCorrect B n buffer bytes lawful s now p pending startBound endBound
          refine ⟨some now, after, rest, true,
            packet_step buffer src s after now inputs rest p pending pull call, by simp, ?_⟩
          rw [view]
          exact .packet _ _ (by simp [stateView, pending])

#print axioms contains_ports
#print axioms drain_refines
#print axioms blocked
#print axioms packet_step
#print axioms unbound_unreachable
#print axioms silent_control
#print axioms prohibited_reply
#print axioms step_refines_of_receive

end UdpProofs
