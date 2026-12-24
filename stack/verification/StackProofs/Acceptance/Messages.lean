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

`MessagesAnswered` is about the plain case, over bare IPv4: a poll finds a host that owed nothing, and all that came
is up to four such packets (IP holds four messages) from neighbours to addresses of the interface. A packet whose
answer has no first hop is passed over: with no route that is one from a neighbour on another network of the interface
than the one the packet was for (RFC 1122 3.3.1.1: "the destination is accessible only through a gateway"). A router that
is a broadcast address is no first hop: "When a host sends a datagram to a link-layer broadcast address, the IP
destination address MUST be a legal IP broadcast or IP multicast address" (RFC 1122 3.3.6). Then the ICMP
messages that go out in the poll are the answers, one for each packet, in order, and no other. The answer to a
packet may stay behind only from the first one on that the device refused in that poll: one of a length it refused.

Whether two kinds of answer have a first hop is left to IP's rules, and such a packet may be answered or passed over: one
with two best routes of one length, of which one is by a broadcast address, and one to a host that an ICMP Redirect spoke
of ("A host receiving a Redirect message MUST update its routing information accordingly", RFC 1122 3.2.2.2).

`Program.idle` says that the host owed nothing: the last call but questions was a poll that read, wrote and was
refused nothing. So a poll right after a busy one, and one in which another frame came beside these, are not
covered, nor is a program that drives with the calls for one frame alone.

The host may limit the rate of its errors, and the RFC gives no number for IPv4; this stack documents ten at once
(`BURST` in `layers/ip/src/icmp.rs`). So the errors are asked for while no more than ten frames came that are no
Echo Request.

Left to IP's own rules (`ControlRun`): Echo Requests of more than 68 octets, packets with options, in fragments or with
a TOS, more than four, IPv6, Ethernet, packets from beyond the interface's networks, Time Exceeded, Parameter
Problem, and the reports of groups. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- An IPv4 packet with an ICMP message. -/
def isIcmp4 (frame : List U8) : Bool := octet frame 0 / 16 = 4 ∧ octet frame 9 = 1

/-- `a` is another host on a network of the interface: no address of ours, and not the first or the last
address of the network (RFC 1122 3.2.1.3). -/
def Neighbour (held : List (Nat × Nat)) (a : Nat) : Prop :=
  a / 2 ^ 24 ≠ 0 ∧ a / 2 ^ 24 ≠ 127 ∧ a / 2 ^ 24 < 224 ∧ a ∉ held.map Prod.fst ∧ (∃ c ∈ held, Shares false c a) ∧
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
that the device refused on, one may be kept back. -/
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
  r ∈ routes ∧ Leads clock dst r ∧ ∀ other ∈ routes, Leads clock dst other → other.cidr.prefix_len.val ≤ r.cidr.prefix_len.val

/-- `a` is a broadcast address for this host, as IP's rules read a router (`linkBroadcastHop` in `rfc/ip`): 255.255.255.255,
or that of a network it holds. `ToAll` has 169.254.255.255 too. -/
def BroadcastHere (held : List (Nat × Nat)) (a : Nat) : Prop :=
  a = 2 ^ 32 - 1 ∨ ∃ c ∈ held, c.2 < 31 ∧ Shares false c a ∧ a % 2 ^ (32 - c.2) = 2 ^ (32 - c.2) - 1

/-- An ICMP Redirect about the way to `dst` came (RFC 792, type 5): the packet it quotes went there. -/
def Redirected (g : Program) (dst : Nat) : Prop :=
  ∃ f ∈ g.got, let message := octet f.2 0 % 16 * 4
    octet f.2 9 = 1 ∧ octet f.2 message = 5 ∧ long f.2 (message + 24) = dst

/-- The answer to `p` surely has a first hop. -/
def HasHop (g : Program) (held : List (Nat × Nat)) (clock : Int) (p : List U8) : Prop :=
  Straight held (long p 16) (long p 12) ∨
    (¬ Redirected g (long p 12) ∧ (∃ r, BestRoute g.routes clock (long p 12) r) ∧
      ∀ r, BestRoute g.routes clock (long p 12) r → ¬ BroadcastHere held (valueOf r.via_router))

/-- The answer to `p` may have a first hop. -/
def MayHaveHop (g : Program) (held : List (Nat × Nat)) (clock : Int) (p : List U8) : Prop :=
  Straight held (long p 16) (long p 12) ∨ Redirected g (long p 12) ∨
    ∃ r, BestRoute g.routes clock (long p 12) r ∧ ¬ BroadcastHere held (valueOf r.via_router)

open Classical in
/-- The packets that this poll read and whose answer has a first hop are answered in it, in order, and no other ICMP message goes out. `g` is what
the program knew before it. No fragment ever came, so no reassembly ends in the poll, and the host is in no group and
has no IPv6 address, so it owes no report. -/
def MessagesAnswered (s : Settings) (g : Program) (step : Step) : Prop :=
  let held := heldBy step.addressing false
  let most := min g.limit.val s.mtu.val
  s.medium = .Ip → g.idle = true → g.groups = [] → g.addrs true = [] → (∀ f ∈ g.got, word f.2 6 % 16384 = 0) →
  step.read.length ≤ 4 →
  (∀ p ∈ step.read, PlainEcho held most p ∨
    ((NoReceiver g held most p ∨ NoProtocol held most p) ∧
      ((g.got.map Prod.snd ++ step.read).filter fun f => ¬ (octet f 9 = 1 ∧ octet f 20 = 8)).length ≤ 10)) →
    ∃ asked, (step.read.filter fun p => HasHop g held step.now p).Sublist asked ∧
      asked.Sublist (step.read.filter fun p => MayHaveHop g held step.now p) ∧
      Replies (· ∈ step.refused) false asked (step.wrote.filter isIcmp4)

end StackAccept
