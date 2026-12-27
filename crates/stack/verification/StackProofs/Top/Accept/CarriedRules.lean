import StackProofs.Acceptance.WholeStack
import LinkLayer.Top.Form.Rule
import Link.Facts.WireFormat

/-! # Link's rules put each packet they take in a frame of its own

The rules of `rfc/link` (`Link.Calls.Step`) have three events that take a packet from IP: the IPv4
send of an Ethernet station, the IPv6 send, and the send of a link that carries IP alone. Each of
them is also the event that makes the frame, and its rule says what the frame holds: on Ethernet the
14 octets of the header, then the packet, then padding (RFC 894, RFC 2464 section 3; no tag); on
bare IP the packet and nothing else. No other event takes a packet.

`log_carries` says it of the events a log goes on with, for the rules with their settings
(`linkConfigRfc`, Link's Top). `InFrames` is the shape of `CallShows.carried` of the whole-stack statement.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls
open LinkLayerForm

set_option autoImplicit false

namespace StackAccept

/-- Each packet is in a frame of its own, in order, after the first `header` octets of the frame. -/
def InFrames {α : Type} (header : Nat) (packets frames : List (List α)) : Prop :=
  ∃ carriers, List.Sublist carriers frames ∧
    List.Forall₂ (fun packet frame => packet <+: frame.drop header) packets carriers

theorem InFrames.none {α : Type} (header : Nat) (frames : List (List α)) : InFrames header [] frames :=
  ⟨[], List.nil_sublist _, .nil⟩

theorem InFrames.one {α : Type} {header : Nat} {packet frame : List α} (held : packet <+: frame.drop header) :
    InFrames header [packet] [frame] :=
  ⟨[frame], List.Sublist.refl _, .cons held .nil⟩

private theorem forall₂_append {α β : Type} {R : α → β → Prop} {a a' : List α} {b b' : List β}
    (first : List.Forall₂ R a b) (next : List.Forall₂ R a' b') : List.Forall₂ R (a ++ a') (b ++ b') := by
  induction first with
  | nil => exact next
  | cons one _ ih => exact .cons one ih

theorem InFrames.append {α : Type} {header : Nat} {packets packets' frames frames' : List (List α)}
    (first : InFrames header packets frames) (next : InFrames header packets' frames') :
    InFrames header (packets ++ packets') (frames ++ frames') := by
  obtain ⟨carriers, sub, each⟩ := first
  obtain ⟨carriers', sub', each'⟩ := next
  exact ⟨carriers ++ carriers', sub.append sub', forall₂_append each each'⟩

/-- The frame an output of Link is. -/
def frameMade : _root_.Link.Calls.Down → Option _root_.Link.Bytes
  | .frame octets => some octets
  | _ => none

/-- The packet an input from IP is. -/
def packetTook : _root_.Link.Calls.Above → Option _root_.Link.Bytes
  | .send frame => some frame.bytes
  | _ => none

/-- An untagged Ethernet frame of a typed body: the body follows the 14 octets of the header. -/
private theorem eth_holds {r : _root_.Link.Eth.Request} {type : Nat} {packet wire : _root_.Link.Bytes}
    (tag : r.tag = none) (body : r.body = .typed type packet)
    (laid : ∃ pad : _root_.Link.Bytes, wire = _root_.Link.Eth.header r ++ r.body.data ++ pad) :
    packet <+: wire.drop 14 := by
  obtain ⟨pad, rfl⟩ := laid
  have len : (_root_.Link.Eth.header r).length = 14 := by
    simp [_root_.Link.Eth.header_length, tag]
  rw [List.append_assoc, List.drop_left' len, body]
  exact List.prefix_append packet pad

/-- **One event of Link's rules.** The packets it takes from IP are each in a frame it makes. The
rules run with the settings `cfg`, which say whether the link carries IP alone. -/
theorem step_carries {cfg named : _root_.Link.Calls.Config} {medium : fictionet_layer_link.Medium}
    (bare : cfg.bareIp = (match medium with | .Ethernet => false | .Ip => true))
    {q q' : _root_.Link.Calls.State} {event : _root_.Link.Calls.Ev} (step : _root_.Link.Calls.Step cfg q event q') :
    InFrames (linkHeader medium) (((_root_.Link.Calls.rfc named).above event).filterMap packetTook)
      (((_root_.Link.Calls.rfc named).down event).filterMap frameMade) := by
  cases event with
  | station inner =>
    cases inner with
    | send f w =>
      obtain ⟨_, _, inner, _, _, _, kind⟩ := step
      have ethernet : cfg.bareIp = false := kind.1.resolve_left (by intro h; cases h)
      cases medium with
      | Ip => exact (Bool.false_ne_true (ethernet.symm.trans bare)).elim
      | Ethernet =>
        obtain ⟨sends, _⟩ := inner
        obtain ⟨_, dst, src, _, _, _, _, pad, _, laid⟩ := sends
        exact InFrames.one (eth_holds (r := ⟨dst, src, none, .typed _root_.Link.Eth.etherTypeIPv4 f.bytes⟩) rfl rfl
          ⟨pad, laid⟩)
    | _ => exact InFrames.none _ _
  | send6 t f hop r w =>
    obtain ⟨_, ethernet, _, _, _, _, tag, encodes, _⟩ := step
    cases medium with
    | Ip => exact (Bool.false_ne_true (ethernet.symm.trans bare)).elim
    | Ethernet =>
      obtain ⟨_, _, body, _, _, _, _, _, _, pad, _, laid⟩ := encodes
      exact InFrames.one (eth_holds tag body ⟨pad, laid⟩)
  | bareIpOut f =>
    cases medium with
    | Ethernet => exact (Bool.false_ne_true (bare.symm.trans step.1)).elim
    | Ip => exact InFrames.one (List.prefix_refl _)
  | _ => exact InFrames.none _ _

/-- The same for an event of the rules with their settings: a setting takes no packet. -/
theorem configStep_carries {cfg : _root_.Link.Calls.Config} {medium : fictionet_layer_link.Medium}
    (bare : cfg.bareIp = (match medium with | .Ethernet => false | .Ip => true))
    {cs cs' : LinkConfigState} {event : LinkConfigEv} (step : LinkConfigStep cfg cs event cs') :
    InFrames (linkHeader medium) (((linkConfigRfc cfg).above event).filterMap packetTook)
      (((linkConfigRfc cfg).down event).filterMap frameMade) := by
  cases event with
  | normal event => exact step_carries (cfg := effectiveConfig cfg cs) (named := cfg) (medium := medium) bare step.1
  | _ => exact InFrames.none _ _

private theorem runs_snoc {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {log : List E} {e : E} {q : Q}
    (runs : Rfc.Runs init step (log ++ [e]) q) : ∃ q₀, Rfc.Runs init step log q₀ ∧ step q₀ e q := by
  generalize whole : log ++ [e] = l at runs
  cases runs with
  | nil _ => simp at whole
  | snoc before last =>
    obtain ⟨rfl, same⟩ := List.append_inj' whole rfl
    obtain rfl : e = _ := by simpa using same
    exact ⟨_, before, last⟩

/-- **The events a log goes on with.** The packets they take from IP are each in a frame of its own
among the frames they make, in order. -/
theorem log_carries {cfg : _root_.Link.Calls.Config} {medium : fictionet_layer_link.Medium}
    (bare : cfg.bareIp = (match medium with | .Ethernet => false | .Ip => true))
    {log more : List LinkConfigEv} (allowed : (linkConfigRfc cfg).Allowed (log ++ more)) :
    InFrames (linkHeader medium) ((more.flatMap (linkConfigRfc cfg).above).filterMap packetTook)
      (((linkConfigRfc cfg).madeDown more).filterMap frameMade) := by
  obtain ⟨cs, runs⟩ := allowed
  unfold Machines.Rfc.madeDown
  induction more using List.reverseRecOn generalizing cs with
  | nil => exact InFrames.none _ _
  | append_singleton rest event ih =>
    rw [← List.append_assoc] at runs
    obtain ⟨mid, before, last⟩ := runs_snoc runs
    simp only [List.flatMap_append, List.filterMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (ih mid before).append (configStep_carries bare last)

#print axioms log_carries

end StackAccept
