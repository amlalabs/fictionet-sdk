import StackProofs.Acceptance.ControlArrivals

/-! # What the host sends to itself

IP says of each event inside the host what it does (`IpEvolvedState.InsideStep`). Here is what the log of IP says of all of them:
what was sent is what arrives, with nothing between (`TurnedBack`), and a datagram stays inside the host exactly when its
destination is an address of the host, unless a fragment of it had left on the link before (`StaysInside`). -/

open Aeneas Aeneas.Std
open IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackAccept

variable (c₀ : fictionet_layer_ip.Config)

/-- Where a datagram that stays inside the host is on its way, at the time `now`. -/
inductive Turning where
  /-- There is none. -/
  | none
  /-- `f` arrives next, and then the frames `rest`, the later fragments of the same datagram. -/
  | sent (now : Nat) (f : StackBoundary.Frame) (rest : List StackBoundary.Frame)
  /-- The datagram `p` went up. The layer above may hand it back. -/
  | up (now : Nat) (p : List UInt8)
  /-- A fragment of the reassembly `k` arrived, and it may be the last one. -/
  | part (now : Nat) (k : Key)

/-- The frame `f` as it arrives: for one host, of the version its octets have. -/
def arrivalOf (f : StackBoundary.Frame) : Whole.Below :=
  if (frameKey f).ipv6 then .input (.ipv6 f.bytes false) else .input (.ipv4 f.bytes .unicast)

/-- The datagram that the event passes up, if it passes one up. -/
def passedUp : Whole.Ev → Option (List UInt8)
  | .recv4 p _ out | .recv6 p _ out | .icmp4 _ p _ out .. | .icmp6 _ p _ out .. | .completeReasm4 _ p _ out
  | .completeReasm6 _ p _ out | .completeReasmIcmp4 _ _ p _ out .. | .completeReasmIcmp6 _ _ p _ out .. =>
      match out with
      | .none => none
      | _ => some p
  | _ => none

/-- The reassembly that the event ends because it is whole. -/
def completes : Whole.Ev → Option Key
  | .completeReasm4 k .. | .completeReasm6 k .. | .completeReasmIcmp4 _ k .. | .completeReasmIcmp6 _ k .. | .completeReasmFrag6 _ k
      ..
  | .completeReasmReject6 _ k .. => some k
  | _ => none

/-- What stands after the event `ev` took a datagram in, or a fragment. -/
def arrivedBy (now : Nat) (ev : Whole.Ev) : Turning :=
  match passedUp ev, ev with
  | some p, _ => .up now p
  | _, .frag4 _ p _ => .part now (Host.key4 p)
  | _, .frag6 _ p _ position _ | _, .completeReasmFrag6 _ _ p _ position _ => .part now (Host.key6 p position)
  | _, _ => .none

/-- One event of the log. A datagram that was sent arrives before anything else happens. -/
inductive Turn : Turning → IpNativeRoutedEv → Turning → Prop where
  /-- An event of the link, of a setting or of a deadline. Right after a datagram went up inside, a hand-back is of that datagram,
  and no such event. Right after a fragment arrived inside, its reassembly ends inside, and by no such event. -/
  | other {was : Turning} {e : IpNativeRoutedEv} (free : ∀ now f rest, was ≠ .sent now f rest)
      (link : ∀ now ev taken, e ≠ .inHost now ev taken)
      (kept : ∀ now p, was = .up now p → ∀ q cast why, .handBack q cast why ∉ ipNativeRoutedAbove c₀ e)
      (own : ∀ now k, was = .part now k → (wholeEvent e).bind completes ≠ some k) : Turn was e .none
  | refused {was : Turning} {now : Nat} {ev : Whole.Ev} {taken : TakenAddress} {why : StackBoundary.SendRefusal}
      (free : ∀ now f rest, was ≠ .sent now f rest) (no : ipEvolvedUp c₀ (.normal ev) = [.refused why])
      (still : ipEvolvedDown c₀ (.normal ev) = []) : Turn was (.inHost now ev taken) .none
  | sent {was : Turning} {now : Nat} {ev : Whole.Ev} {taken : TakenAddress} {f : StackBoundary.Frame}
      {rest : List StackBoundary.Frame} (free : ∀ now f rest, was ≠ .sent now f rest)
      (went : ipEvolvedDown c₀ (.normal ev) = (f :: rest).map .frame) : Turn was (.inHost now ev taken) (.sent now f rest)
  /-- What arrives is what was sent, at the same time and in the same order. -/
  | arrives {now : Nat} {ev : Whole.Ev} {taken : TakenAddress} {f : StackBoundary.Frame}
      (same : ipEvolvedBelow c₀ (.normal ev) = [arrivalOf f]) : Turn (.sent now f []) (.inHost now ev taken) (arrivedBy now ev)
  /-- A fragment before the last one. The next one comes right after it. -/
  | arrivesFirst {now : Nat} {ev : Whole.Ev} {taken : TakenAddress} {f next : StackBoundary.Frame} {rest : List StackBoundary.Frame}
      (same : ipEvolvedBelow c₀ (.normal ev) = [arrivalOf f]) : Turn (.sent now f (next :: rest)) (.inHost now ev taken)
          (.sent now next rest)
  | completed {now : Nat} {k : Key} {ev : Whole.Ev} {taken : TakenAddress} (is : completes ev = some k) :
      Turn (.part now k) (.inHost now ev taken) (arrivedBy now ev)
  /-- The layer above hands back the datagram that just went up to it, once. -/
  | handedBack {now : Nat} {p : List UInt8} {ev : Whole.Ev} {taken : TakenAddress} {why : HandBack}
      (same : ipEvolvedAbove c₀ (.normal ev) = [.handBack p .unicast why]) : Turn (.up now p) (.inHost now ev taken) .none

/-- Every datagram that stays inside the host arrives there right after it was sent, with its octets and at its time, and nothing
arrives or is handed back there that was not sent. -/
def TurnedBack (log : List IpNativeRoutedEv) : Prop :=
  ∃ last, Machines.Rfc.Runs (· = Turning.none) (Turn c₀) log last ∧ ∀ now f rest, last ≠ .sent now f rest

/-- A datagram to `address` stays inside the host at `now`: the address is the host's, and the device is not one that brings back
what it is given, a loopback that carries bare IP (`bareIp`). -/
def _root_.IpLayerTop.IpEvolvedState.Keeps (st : IpEvolvedState) (bareIp : Prop) (now : Nat) (address : List UInt8) : Prop :=
  ¬ (bareIp ∧ st.q.loopback = true) ∧ st.ToSelf c₀ now address

/-- Where the frame `f` goes, unless it is the rest of a datagram: that follows the fragments before it, which went when the address
was not the host's. So it is too when the link refused the first fragment: no receiver gets a datagram from the rest alone. A
loopback address is kept off the link always (RFC 1122 3.2.1.3 (g), RFC 4291 2.5.3). -/
def frameDestinations (f : StackBoundary.Frame) : List (List UInt8) :=
  let address := (frameKey f).destination
  if laterFragment f ∧ ¬ (if (frameKey f).ipv6 then loopback6 address else loopback4 address) then [] else [address]

/-- The destinations of the datagrams that an event hands to the link, has the link refuse, or refuses itself. -/
def linkDestinations (ev : IpEvolvedEv) : List (List UInt8) :=
  (ipEvolvedAbove c₀ ev).filterMap (fun
    | .send req => some req.destination
    | .request req => some req.destination
    | _ => none) ++
  match ev with
  | .configuredOut _ f | .configuredOutUnsent f _ | .groupOut _ _ f | .groupOutUnsent _ f _ | .normal (.out _ f)
  | .normal (.outUnsent f _) | .routed (.out _ f) .. | .routed (.outUnsent f _) .. | .taken (.out _ f) .. | .taken (.outUnsent f _) .. => frameDestinations f
  | _ => []

/-- No datagram to an address of the host is given to the link, but for the rest of one (`frameDestinations`). None is refused by
the rule for one that the link would carry, and none stays inside where the device brings it back. That an event inside the host is
about an address of the host is in its own rule (`InsideStep`). An event is judged at its time, or at the host's clock when it has
none. -/
def StaysInside (start : IpEvolvedState → Prop) (bareIp : Prop) (log : List IpNativeRoutedEv) : Prop :=
  ∀ pre e post st, log = pre ++ e :: post → Machines.Rfc.Runs start (IpNativeRoutedStep c₀) pre st →
    match e with
    | .inHost .. => ¬ (bareIp ∧ st.q.loopback = true)
    | .evolved ev => ∀ address ∈ linkDestinations c₀ ev, ¬ st.Keeps c₀ bareIp ((ipEvolvedTime c₀ ev).getD st.q.aged) address
    | _ => True

end StackAccept
