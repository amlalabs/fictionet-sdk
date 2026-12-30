import RfcFormIpHostAnyIds4

/-! The IPv4 Identifications a host drew, read off its steps (`Draws4`), and the
host rules with `Ipv4IdentificationCounted` over them in place of RFC 6864
4.3's rule (`wholeExceptIds4`). The record reads only the state before and
after a step and the event: no part of it is chosen by a proof. -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- The IPv4 message an owed frame starts, as `out` reads it when it leaves:
the datagram of a frame with Fragment Offset 0, the one frame of a message
that takes an ID. None for an IPv6 frame, and for a later fragment of an IPv4
message, which carries the ID its first fragment drew. -/
def owedDatagram4 (ch : Choices) (f : StackBoundary.Frame) : Option Ipv4Datagram :=
  if decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6) then none
  else
    match ipv4Meaning f.bytes false ch.timestampOption with
    | some d => if d.header.fragmentOffset.toNat = 0 then some d else none
    | none => none

/-- The IPv4 Identifications a host drew:
* `drawn`: every datagram whose ID was drawn, in the order drawn, one for each
  message: a datagram sent (`send4`) as it leaves, and an ICMP message as it
  becomes owed, whether it leaves later or not;
* `waiting`: for each frame owed (`State.owed`), in order, the place in
  `drawn` of the message it starts, or none (`owedDatagram4`);
* `sent`: every IPv4 datagram that left, with its time of leaving, the
  lifetime in force then, and its place in `drawn`. -/
structure Draws4 where
  drawn : List Ipv4Datagram := []
  waiting : List (Option Nat) := []
  sent : List (Nat × Nat × Nat) := []

/-- The messages an event makes owed, as the event names them: `Step` puts
them at the back of `State.owed`. -/
def Ev.owes : Ev → List StackBoundary.Frame
  | .reject6 _ _ _ _ owe | .handBack6 _ _ _ _ owe | .completeReasmReject6 _ _ _ _ _ owe
  | .expireReasm6 _ _ owe => owe.toList
  | .icmp4 _ _ _ _ _ owe | .icmp6 _ _ _ _ _ owe | .handBack4 _ _ _ _ owe
  | .completeReasmIcmp4 _ _ _ _ _ _ owe | .expireReasm4 _ _ owe
  | .completeReasmIcmp6 _ _ _ _ _ _ owe => owe
  | _ => []

/-- The record after the message `f` became owed: an IPv4 one draws its ID. -/
def Draws4.oweOne (ch : Choices) (a : Draws4) (f : StackBoundary.Frame) : Draws4 :=
  match owedDatagram4 ch f with
  | some d => { a with drawn := a.drawn ++ [d], waiting := a.waiting ++ [some a.drawn.length] }
  | none => { a with waiting := a.waiting ++ [none] }

/-- The record after the messages `fs` became owed, in order. -/
def Draws4.owe (ch : Choices) (a : Draws4) (fs : List StackBoundary.Frame) : Draws4 :=
  fs.foldl (Draws4.oweOne ch) a

/-- An owed frame stays when the IPv6 addresses or default router change
under the configuration `cfg` and paths `st` (`Revalidated6`): an IPv4 one,
and an IPv6 one from a source still held with a hop to go to (`OwedHop`). -/
def Stays6 (cfg : HostConfig) (st : HostPaths) (begun : Bool) (f : StackBoundary.Frame) : Prop :=
  f.nextHop.length = 4 ∨
    ((40 ≤ f.bytes.length ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6) ∧ SourceHeld6 cfg f.bytes ∧
      ∃ hop, OwedHop cfg (FirstHop cfg st (key6 f.bytes)) begun f hop)

/-- An owed frame stays when the IPv4 default gateway changes under the
configuration `cfg` and paths `st` (`Revalidated4`): an IPv6 one, and an IPv4
one from a source still held with a hop to go to (`OwedHop`). -/
def Stays4 (cfg : HostConfig) (st : HostPaths) (begun : Bool) (f : StackBoundary.Frame) : Prop :=
  f.nextHop.length ≠ 4 ∨ (SourceHeld4 cfg f.bytes ∧ ∃ hop, OwedHop cfg (FirstHop cfg st (key4 f.bytes)) begun f hop)

open Classical in
/-- The places of the owed frames `owed` that stay (`stays`), each kept at its
own position: the frames `Revalidated4` and `Revalidated6` keep are those
`Stays4` and `Stays6` hold of, in order. -/
noncomputable def keptWaiting (stays : StackBoundary.Frame → Prop) (owed : List StackBoundary.Frame)
    (waiting : List (Option Nat)) : List (Option Nat) :=
  ((owed.zip waiting).filter fun p => decide (stays p.1)).map (·.2)

/-- `keptWaiting` for all the messages owed, as `EachOwed` reads them: `stays true` for the
rest of a datagram that has begun to leave, which stands in front, and `stays false` behind it. -/
noncomputable def eachWaiting (stays : Bool → StackBoundary.Frame → Prop) (owed : List StackBoundary.Frame)
    (waiting : List (Option Nat)) : List (Option Nat) :=
  let begun := (owed.takeWhile laterFragment).length
  keptWaiting (stays true) (owed.takeWhile laterFragment) (waiting.take begun) ++
    keptWaiting (stays false) (owed.dropWhile laterFragment) (waiting.drop begun)

/-- The record after the IPv4 datagrams `added` were sent (`send4`): each
draws its ID as it leaves, and leaves at its time with its lifetime. -/
def Draws4.send (added : List (Nat × Nat × Ipv4Datagram)) (a : Draws4) : Draws4 :=
  added.foldl (fun b x =>
    { b with drawn := b.drawn ++ [x.2.2], sent := b.sent ++ [(x.1, x.2.1, b.drawn.length)] }) a

/-- The record after the first owed message left (`out`), with `added` what
`Step` put on the list of IPv4 datagrams sent: it leaves at the place it drew
at when it became owed. Every IPv4 message that leaves has that place
(`draws4_out_placed`), so the arm without one is reached only by a message
that adds nothing to the list. -/
def Draws4.out (added : List (Nat × Nat × Ipv4Datagram)) (a : Draws4) : Draws4 :=
  match a.waiting.head? with
  | some (some p) =>
      { a with waiting := a.waiting.tail,
               sent := a.sent ++ added.map fun x => (x.1, x.2.1, p) }
  | _ => { a with waiting := a.waiting.tail }

open Classical in
/-- The record after the step from `q` by `e` to `q'`. What left is read off
the list of IPv4 datagrams sent (`State.sent4`), which the step put at its end
(`Draws4.send`, `Draws4.out`). When the addresses, default router or IPv4
gateway change, each owed frame that stays keeps its own place
(`eachWaiting`). -/
noncomputable def Draws4.next (H : Hosts) (ch : Choices) (q : State) (e : Ev) (q' : State) (a : Draws4) :
    Draws4 :=
  match e with
  | .send4 .. => a.send (q'.sent4.drop q.sent4.length)
  | .out .. => a.out (q'.sent4.drop q.sent4.length)
  | .outUnsent .. | .outTooBig .. => { a with waiting := a.waiting.drop (q.owed.length - q'.owed.length) }
  | .linkUnreachable nh _ =>
      { a with waiting := ((q.owed.zip a.waiting).filter fun p => decide (p.1.nextHop ≠ nh)).map (·.2) }
  | .linkMtu l =>
      if l.router = q.six.router then a
      else { a with waiting := eachWaiting (Stays6 (H.now q') q'.paths) q.owed a.waiting }
  | .linkAddress r =>
      if (q.six.report r).configured = q.six.configured then a
      else { a with waiting := eachWaiting (Stays6 (H.now q') q'.paths) q.owed a.waiting }
  | .setGateway4 .. => { a with waiting := eachWaiting (Stays4 (H.now q') q'.paths) q.owed a.waiting }
  | e => a.owe ch e.owes

/-- A step of the host with its record of draws: a step of `HostStepAnyIds4`,
the record after it read off the step (`Draws4.next`), and, at an event that
reads the IPv4 datagrams sent (`Ev.readsIds4`), the rule `keeps` for the
Identifications in place of RFC 6864 4.3's. -/
def StepDraws4 (keeps : State → Draws4 → Prop) (H : Hosts) (ch : Choices) :
    State × Draws4 → Ev → State × Draws4 → Prop
  | (q, a), e, (q', a') =>
      HostStepAnyIds4 H ch q e q' ∧ a' = a.next H ch q e q' ∧ (e.readsIds4 = true → keeps q' a')

/-- A host starts as `whole`'s does, having drawn nothing. -/
def StartDraws4 (H : Hosts) : State × Draws4 → Prop
  | (q, a) => State.Initial q ∧ H.Start q ∧ a = {}

/-- `whole`, its runs those of `StepDraws4 keeps`: below, above, up, down and
time are `whole`'s. -/
def wholeWithIds4 (keeps : State → Draws4 → Prop) (H : Hosts) (ch : Choices) :
    Rfc Ev Below Up FromTransport Down :=
  { whole H ch with
    Allowed := fun log => ∃ p, Rfc.Runs (StartDraws4 H) (StepDraws4 keeps H ch) log p
    Finished := fun log =>
      (∃ p, Rfc.Runs (StartDraws4 H) (StepDraws4 keeps H ch) log p ∧
          p.1.owed = [] ∧ p.1.reasm = [] ∧ p.1.held = none) ∧
        ∀ pre e post p t, log = pre ++ e :: post →
          Rfc.Runs (StartDraws4 H) (StepDraws4 keeps H ch) pre p →
          (whole H ch).time e = some t → ¬ p.1.Overdue t
    controlOnly := fun log b => ∀ p, Rfc.Runs (StartDraws4 H) (StepDraws4 keeps H ch) log p →
      controlOnly (H.now p.1) log b }

/-- `breaks` is the one rule of `HostStep` that reads the IPv4 datagrams sent,
the rule `HostStepAnyIds4` leaves out: a step of `HostStep` is a step of
`HostStepAnyIds4` where `breaks` holds of the list after it, at an event that
reads the list. It holds of `Ipv4IdentificationUniqueEach`
(`hostStep_iff_anyIds4`). -/
def LeftOutIds4 (breaks : List (Nat × Nat × Ipv4Datagram) → Prop) (H : Hosts) (ch : Choices) :
    Prop :=
  ∀ q e q', HostStep H ch q e q' ↔
    HostStepAnyIds4 H ch q e q' ∧ (e.readsIds4 = true → breaks q'.sent4)

/-- The host rules of `rfc/ip` with the IPv4 Identification rule `breaks`
replaced by `keeps`, both written out where the spec is named. `breaks` must
be the rule `HostStep` states (`LeftOutIds4`): for any other the spec allows no
log. With `breaks := Ipv4IdentificationUniqueEach` (RFC 6864 4.3, RFC 791
3.2) and `keeps := Ipv4IdentificationCounted counter`, two non-atomic IPv4
datagrams with one identity may leave while the first may be alive once the
counter `counter` that draws their IDs went once around (rfc/ip/DEVIATIONS.md).
Every other rule is `whole`'s (`wholeWithIds4_uniqueEach`). -/
def wholeExceptIds4 (breaks : List (Nat × Nat × Ipv4Datagram) → Prop)
    (keeps : List Ipv4Datagram → List (Nat × Nat × Nat) → Prop) (H : Hosts) (ch : Choices) :
    Rfc Ev Below Up FromTransport Down :=
  { wholeWithIds4 (fun _ a => keeps a.drawn a.sent) H ch with
    Allowed := fun log =>
      LeftOutIds4 breaks H ch ∧ (wholeWithIds4 (fun _ a => keeps a.drawn a.sent) H ch).Allowed log
    Finished := fun log =>
      LeftOutIds4 breaks H ch ∧ (wholeWithIds4 (fun _ a => keeps a.drawn a.sent) H ch).Finished log }

theorem leftOutIds4_uniqueEach (H : Hosts) (ch : Choices) :
    LeftOutIds4 Ipv4IdentificationUniqueEach H ch :=
  hostStep_iff_anyIds4 H ch

end FictionetSpec.Ip.Host.Whole
