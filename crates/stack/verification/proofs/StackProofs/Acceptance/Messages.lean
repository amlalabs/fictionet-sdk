import StackProofs.Acceptance.NextHop

/-! # The messages of IP that a frame makes owed, by the octets on the wire

* An Echo Request has its reply. RFC 1122 3.2.2.6: "Every host MUST implement an ICMP Echo server function that
  receives Echo Requests and sends corresponding Echo Replies." RFC 792: "the source and destination addresses are
  simply reversed, the type code changed to 0, and the checksum recomputed", and "The data received in the echo
  message must be returned in the echo reply message."
* A UDP datagram for a port on which the program has no socket has a Port Unreachable. RFC 1122 4.1.3.1: "If a
  datagram arrives addressed to a UDP port for which there is no pending LISTEN call, UDP SHOULD send an ICMP Port
  Unreachable message."
* A packet of a protocol that nobody takes has a Protocol Unreachable (RFC 1122 3.2.2.1).

`MessagesAnswered` is about the plain case, over bare IPv4: all that came since the host owed nothing, in one poll or in
several, is up to four such packets (IP holds four messages at least) from neighbours to addresses of the interface. A packet whose
answer has no first hop is passed over: with no route that is one from a neighbour on another network of the interface
than the one the packet was for (RFC 1122 3.3.1.1: "the destination is accessible only through a gateway"). A router that
is a broadcast address is no first hop: "When a host sends a datagram to a link-layer broadcast address, the IP
destination address MUST be a legal IP broadcast or IP multicast address" (RFC 1122 3.3.6). Then the ICMP
messages that go out are the answers, one for each packet, in order, and no other. They go in the poll that reads the packets.

An answer may stay behind only in a poll in which the device refused a frame. The host's own messages take turns with the frames of
TCP and UDP, so the refused frame may be one of theirs, which stood before the answer. Neither the
device nor the layers' records say whose it was, only how long. So for a program that ever had a socket an answer may stay behind
any refused frame, also when no socket has anything to send or the refused frame is a message of the host's own.
For a program that never had a socket the answer to a packet may stay behind only from the first one on that the device refused
in that poll: one of a length it refused.

What stayed behind goes in the first later poll in which the device refuses nothing. While the device refuses a frame in every
poll, the clause doesn't say that an answer goes. It says what may pass it by: from the poll that read the packet on at most one
frame more goes for TCP and UDP than for the host's own messages (`TakeTurns`). All this is asked only as long as nothing but the
packets above came and the program made no call that ends `Program.since`. After that nothing more is asked here of an answer
that still waits.

Whether two kinds of answer have a first hop is left to IP's rules, and such a packet may be answered or passed over: one
with two best routes of one length, of which one is by a broadcast address, and one to a host that an ICMP Redirect spoke
of ("A host receiving a Redirect message MUST update its routing information accordingly", RFC 1122 3.2.2.2).

`Program.since` has the polls since the host owed nothing: since one that read, wrote and was refused nothing. The program may
use its sockets meanwhile. So a poll right after a busy one, and one in which another frame came beside these, are not covered,
nor is a program that drives with the calls for one frame alone.

The host may limit the rate of its errors, and the RFC gives no number for IPv4; this stack documents ten at once
(`BURST` in `crates/layers/ip/src/icmp.rs`). So the errors are asked for while no more than ten frames came that are no
Echo Request.

Left to IP's own rules (`ControlRun`): Echo Requests of more than 68 octets, packets with options, in fragments or with
a TOS, more than four, IPv6, Ethernet, packets from beyond the interface's networks, Time Exceeded, Parameter
Problem, and the reports of groups. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- An IPv4 packet with an ICMP message. -/
def isIcmp4 (frame : List U8) : Bool := octet frame 0 / 16 = 4 ∧ octet frame 9 = 1

/-- `a` is another host on a network of the interface: no address of ours, not the first or the last address of the network
(RFC 1122 3.2.1.3), and not 169.254.255.255, the broadcast address of the Link-Local prefix (RFC 3927 2.6.2), which a wider
network may take in. -/
def Neighbour (held : List (Nat × Nat)) (a : Nat) : Prop :=
  a / 2 ^ 24 ≠ 0 ∧ a / 2 ^ 24 ≠ 127 ∧ a / 2 ^ 24 < 224 ∧ a ≠ 0xA9FEFFFF ∧ a ∉ held.map Prod.fst ∧
    (∃ c ∈ held, Shares false c a) ∧
    ∀ c ∈ held, Shares false c a → c.2 < 31 → a % 2 ^ (32 - c.2) ≠ 0 ∧ a % 2 ^ (32 - c.2) ≠ 2 ^ (32 - c.2) - 1

/-- A whole IPv4 packet of at most `most` octets from a neighbour to an address of ours, with a right header
checksum, no options and TOS 0. -/
def PlainPacket (held : List (Nat × Nat)) (most : Nat) (p : List U8) : Prop :=
  octet p 0 = 0x45 ∧ octet p 1 = 0 ∧ word p 2 = p.length ∧ 20 ≤ p.length ∧ p.length ≤ most ∧
  (word p 6 = 0 ∨ word p 6 = 0x4000) ∧ octet p 8 ≠ 0 ∧ sum16 (p.take 20) % 65535 = 0 ∧
  long p 16 ∈ held.map Prod.fst ∧ Neighbour held (long p 12)

/-- An Echo Request with a right checksum, of a length that every path takes (RFC 791 3.2). -/
def PlainEcho (held : List (Nat × Nat)) (most : Nat) (p : List U8) : Prop :=
  PlainPacket held (min 68 most) p ∧ octet p 9 = 1 ∧ 28 ≤ p.length ∧ octet p 20 = 8 ∧ octet p 21 = 0 ∧
    sum16 (p.drop 20) % 65535 = 0

/-- A UDP datagram, with a right checksum or none (RFC 768), for a port on which the program has no socket. -/
def NoReceiver (g : Program) (held : List (Nat × Nat)) (most : Nat) (p : List U8) : Prop :=
  PlainPacket held most p ∧ octet p 9 = 17 ∧ 28 ≤ p.length ∧ word p 24 = p.length - 20 ∧
  (word p 26 = 0 ∨ (sum16 ((p.drop 12).take 8) + 17 + (p.length - 20) + sum16 (p.drop 20)) % 65535 = 0) ∧
  ∀ h ∈ g.udps, ∀ slot port, g.port h = some (slot, port) → port.val ≠ word p 22

/-- A packet of a protocol other than ICMP, IGMP, TCP and UDP. -/
def NoProtocol (held : List (Nat × Nat)) (most : Nat) (p : List U8) : Prop :=
  PlainPacket held most p ∧ octet p 9 ∉ [1, 2, 6, 17]

/-- `f` is a whole ICMP message about `p`, from the address that `p` went to and back to its sender, with both
checksums right. -/
def Returns4 (p f : List U8) : Prop :=
  octet f 0 = 0x45 ∧ word f 2 = f.length ∧ word f 6 % 16384 = 0 ∧ octet f 8 ≠ 0 ∧ octet f 9 = 1 ∧
  sum16 (f.take 20) % 65535 = 0 ∧ long f 12 = long p 16 ∧ long f 16 = long p 12 ∧ sum16 (f.drop 20) % 65535 = 0

/-- `f` is the reply to `p`: the addresses reversed, TOS 0, type 0, the same identifier, sequence number and data, and
both checksums right. -/
def AnswersEcho (p f : List U8) : Prop :=
  Returns4 p f ∧ octet f 1 = 0 ∧ f.length = p.length ∧ octet f 20 = 0 ∧ octet f 21 = 0 ∧ f.drop 24 = p.drop 24

/-- `f` is the Destination Unreachable about `p` with this code. "An ICMP error message SHOULD be sent with normal
(i.e., zero) TOS bits", and it "includes the Internet header and at least the first 8 data octets of the datagram
that triggered the error; more than 8 octets MAY be sent; this header and data MUST be unchanged from the received
datagram" (RFC 1122 3.2.2). Four octets are unused, and it is no longer than the 576 octets that every host takes
(RFC 791 3.1). -/
def Unreachable4 (code : Nat) (p f : List U8) : Prop :=
  Returns4 p f ∧ octet f 1 / 2 % 16 = 0 ∧ octet f 20 = 3 ∧ octet f 21 = code ∧ long f 24 = 0 ∧
  f.length ≤ 576 ∧ min p.length 28 ≤ f.length - 28 ∧ f.drop 28 <+: p

/-- `f` is the answer to `p`: code 2 is "protocol unreachable" and 3 "port unreachable" (RFC 792). -/
def Answers4 (p f : List U8) : Prop :=
  if octet p 9 = 1 then AnswersEcho p f else Unreachable4 (if octet p 9 = 17 then 3 else 2) p f

/-- The frames `sent` answer the packets in order, each packet once. From the first one whose answer has a length
that the device refused on, one may be kept back, or from the start when the refused frame may be one that stood before them
(`behind`). -/
inductive Replies (refused : Nat → Prop) : Bool → List (List U8) → List (List U8) → Prop where
  | none {behind : Bool} : Replies refused behind [] []
  | reply {behind : Bool} {p f : List U8} {asked sent : List (List U8)} (answers : Answers4 p f)
      (rest : Replies refused behind asked sent) : Replies refused behind (p :: asked) (f :: sent)
  | kept {behind : Bool} {p : List U8} {asked sent : List (List U8)}
      (why : behind = true ∨ ∃ f, Answers4 p f ∧ refused f.length)
      (rest : Replies refused true asked sent) : Replies refused behind (p :: asked) sent

/-- `r` is a route of longest prefix among those that lead to `dst` now. -/
def BestRoute (routes : List fictionet_layer_ip.given.GivenRoute) (clock : Int) (dst : Nat)
    (r : fictionet_layer_ip.given.GivenRoute) : Prop :=
  r ∈ routes ∧ Leads clock dst r ∧ ∀ other ∈ routes, Leads clock dst other → other.cidr.length.val ≤ r.cidr.length.val

/-- An ICMP Redirect about the way to `dst` came (RFC 792, type 5): the packet it quotes went there. -/
def Redirected (g : Program) (dst : Nat) : Prop :=
  ∃ f ∈ g.got, let message := octet f.2 0 % 16 * 4
    octet f.2 9 = 1 ∧ octet f.2 message = 5 ∧ long f.2 (message + 24) = dst

/-- The answer to `p` surely has a first hop. A router with a broadcast address (`ToAll`) is none (RFC 1122 3.3.6). -/
def HasHop (g : Program) (held : List (Nat × Nat)) (clock : Int) (p : List U8) : Prop :=
  Straight held (long p 16) (long p 12) ∨
    (¬ Redirected g (long p 12) ∧ (∃ r, BestRoute g.routes clock (long p 12) r) ∧
      ∀ r, BestRoute g.routes clock (long p 12) r → ¬ ToAll held (valueOf r.via_router))

/-- The answer to `p` may have a first hop. -/
def MayHaveHop (g : Program) (held : List (Nat × Nat)) (clock : Int) (p : List U8) : Prop :=
  Straight held (long p 16) (long p 12) ∨ Redirected g (long p 12) ∨
    ∃ r, BestRoute g.routes clock (long p 12) r ∧ ¬ ToAll held (valueOf r.via_router)

/-- An IPv4 packet of TCP or UDP. -/
def isTransport4 (frame : List U8) : Bool := octet frame 0 / 16 = 4 ∧ (octet frame 9 = 6 ∨ octet frame 9 = 17)

/-- While an answer waits, the frames of TCP and UDP take turns with the host's own messages: from the poll that read its packet on
they are at most one more. `asked` has the packets to answer for each of `polls`, and `sent` the answers that went in them. They
are counted by number: an answer waits when fewer went than packets came, so when others go before it, a frame more may pass it
by for each. -/
def TakeTurns (polls : List Step) (asked : List (List (List U8))) (sent : List (List U8)) : Prop :=
  ∀ earlier poll later, polls = earlier ++ poll :: later → sent.length < (asked.take (earlier.length + 1)).flatten.length →
    let went := (poll :: later).flatMap (·.wrote)
    went.countP isTransport4 ≤ went.countP (! isTransport4 ·) + 1

open Classical in
/-- The packets that came since the host owed nothing and whose answer has a first hop are answered, in order, and no other ICMP
message goes out. `g` is what the program knew before this poll. If the device refused no frame in it, no answer is left, and
else TCP and UDP take turns with those that are. No fragment ever came, so no reassembly ends meanwhile, and the host is in no
group and has no IPv6 address, so it owes no report. -/
def MessagesAnswered (s : Settings) (g : Program) (step : Step) : Prop :=
  let held := heldBy step.addressing false
  let most := min g.limit.val s.mtu.val
  ∀ before, g.since = some before →
  let polls := before ++ [step]
  s.medium = .Ip → g.groups = [] → g.addrs true = [] → (∀ f ∈ g.got, word f.2 6 % 16384 = 0) →
  (polls.flatMap (·.read)).length ≤ 4 →
  (∀ p ∈ polls.flatMap (·.read), PlainEcho held most p ∨
    ((NoReceiver g held most p ∨ NoProtocol held most p) ∧
      ((g.got.map Prod.snd ++ step.read).filter fun f => ¬ (octet f 9 = 1 ∧ octet f 20 = 8)).length ≤ 10)) →
    ∃ asked : List (List (List U8)),
      List.Forall₂ (fun poll asked =>
        (poll.read.filter fun p => ∀ clock, poll.now ≤ clock → clock ≤ step.now → HasHop g held clock p).Sublist asked ∧
        asked.Sublist (poll.read.filter fun p => MayHaveHop g held poll.now p)) polls asked ∧
      let sent := (polls.flatMap (·.wrote)).filter isIcmp4
      Replies (· ∈ step.refused) (step.noRoom ∧ (g.tcpRows ≠ [] ∨ g.udpRows ≠ [])) asked.flatten sent ∧
      TakeTurns polls asked sent

end StackAccept
