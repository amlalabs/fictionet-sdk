import Link.Spec.Core

/-! # RFC 826 station model

RFC 826's own statement of Packet Generation and Packet Reception over a
translation table, for any hardware and protocol space. Table aging is not
RFC 826's: "The implementation of these is outside the scope of this
protocol". A station that speaks no protocol discards every packet ("Do I
speak the protocol in ar$pro?"). `receive` is a function of the station,
the table and the packet: the algorithm has no step that drops a packet for
lack of storage. -/

namespace Link

namespace Arp

/-- A station as reception sees it. -/
structure Station where
  /-- The hardware type it has ("Do I have the hardware type in ar$hrd?"). -/
  hrd : Nat
  /-- Its own hardware address. -/
  hw : Bytes
  /-- The protocols it speaks, each with its own address in that protocol
  ("Do I speak the protocol in ar$pro?", "Am I the target protocol
  address?"). -/
  addrs : List (Nat × Bytes)

/-- A translation table entry: <protocol type, sender protocol address,
sender hardware address>. -/
structure Entry where
  pro : Nat
  spa : Bytes
  sha : Bytes
deriving DecidableEq, Repr

abbrev Table := List Entry

/-- The steps RFC 826 leaves to the receiver: the checks "[optionally check
the hardware length ar$hln]" and "[optionally check the protocol length
ar$pln]", and whether to add the triplet of a sender not yet in the table
when the station is the target (`adds`). A receiver chooses each.

The add is the RFC's optimization, not its requirement: the algorithm is
one "similar to the following" (RFC 826, Packet Reception), and the add
rests on an assumption the RFC names. A station that declines it asks for
the sender when it has reason to talk to it; one that asked must add the
answer, or resolution never completes (`Station` in the link's reading
lets a station decline only for a sender it never asked for). The merge
stays: an entry already in the table takes the new hardware address, since
the RFC has the new address supersede the old one, so a station that keeps
an old address against a newer one (Linux's `locktime`) is outside the
algorithm.

RFC 826, Packet Reception, verbatim:

    Notice that the <protocol type, sender protocol address, sender
    hardware address> triplet is merged into the table before the
    opcode is looked at.  This is on the assumption that communcation
    is bidirectional; if A has some reason to talk to B, then B will
    probably have some reason to talk to A.  Notice also that if an
    entry already exists for the <protocol type, sender protocol
    address> pair, then the new hardware address supersedes the old
    one. -/
structure OptionalChecks where
  hln : Bool
  pln : Bool
  adds : Bool

/-- A reply the station sends, with the hardware address it goes to. -/
structure Reply where
  /-- "Send the packet to the (new) target hardware address on the same
  hardware on which the request was received." -/
  toHw : Bytes
  packet : Packet
deriving DecidableEq, Repr

/-- The reception algorithm ("Packet Reception"), with the optional checks
chosen. Every negative answer ends processing and discards the packet.
The reply is the request with the fields swapped, as the RFC says. If a
receiver skipped the ar$hln check and ar$hln differs from its own address
length, the swapped packet's hardware addresses differ in length, so no
octets satisfy `Link.Arp.Encodes` for it: the reply cannot be sent. -/
def receive (st : Station) (chk : OptionalChecks) (tbl : Table) (p : Packet) :
    Table × Option Reply :=
  -- ?Do I have the hardware type in ar$hrd?
  if p.hrd ≠ st.hrd then (tbl, none) else
  -- [optionally check the hardware length ar$hln]
  if chk.hln ∧ p.sha.length ≠ st.hw.length then (tbl, none) else
  -- ?Do I speak the protocol in ar$pro?
  match st.addrs.find? (·.1 == p.pro) with
  | none => (tbl, none)
  | some (_, myAddr) =>
    -- [optionally check the protocol length ar$pln]
    if chk.pln ∧ p.spa.length ≠ myAddr.length then (tbl, none) else
    -- If <protocol type, sender protocol address> is already in the table,
    -- update the sender hardware address and set Merge_flag.
    let merge := tbl.any fun e => e.pro == p.pro && e.spa == p.spa
    let tbl1 := tbl.map fun e =>
      if e.pro == p.pro && e.spa == p.spa then { e with sha := p.sha } else e
    -- ?Am I the target protocol address?
    if ¬ st.addrs.contains (p.pro, p.tpa) then (tbl1, none) else
    -- If Merge_flag is false, add the triplet (unless the receiver declines
    -- the add, `OptionalChecks.adds`).
    let tbl2 := if merge || !chk.adds then tbl1 else tbl1 ++ [⟨p.pro, p.spa, p.sha⟩]
    -- ?Is the opcode ares_op$REQUEST? (NOW look at the opcode!!)
    if p.op ≠ opRequest then (tbl2, none) else
    -- Swap hardware and protocol fields, putting the local hardware and
    -- protocol addresses in the sender fields; set ar$op to REPLY.
    (tbl2, some { toHw := p.sha,
                  packet := { p with op := opReply,
                                     sha := st.hw, spa := p.tpa,
                                     tha := p.sha, tpa := p.spa } })

/-- What a receiver may do with a packet: the algorithm under either choice
of each optional check. -/
def Receives (st : Station) (tbl : Table) (p : Packet) (tbl' : Table)
    (out : Option Reply) : Prop :=
  ∃ chk, receive st chk tbl p = (tbl', out)

/-- Whether an ARP packet is a gratuitous ARP announcement: its sender and
target protocol addresses are equal, and in a reply its two hardware addresses
too (Linux `arp_is_garp`). -/
def isGratuitous (p : Packet) : Bool := p.spa == p.tpa && (p.op != opReply || p.tha == p.sha)

/-- Whether `p` replaces a held hardware address at any time: a gratuitous ARP
announcement (Linux `arp_process`, `is_garp`), or a request for an address of
the station (Linux `neigh_event_ns`, which `arp_process` calls for one). -/
def claims (st : Station) (p : Packet) : Bool :=
  isGratuitous p || (p.op == opRequest && st.addrs.contains (p.pro, p.tpa))

/-- Whether `p` confirms the pair of its sender: a reply to the station. Linux
(`arp_process`, `NUD_REACHABLE`) goes by the hardware address the reply's frame
was sent to (`DEVIATIONS.md`). -/
def confirms (st : Station) (p : Packet) : Bool :=
  p.op == opReply && st.addrs.contains (p.pro, p.tpa) && p.spa != p.tpa

/-- What the table remembers of an entry, with its times in milliseconds. -/
structure Times where
  /-- When its pair was last merged or added. Its timeout runs from then. -/
  merged : Nat
  /-- When its hardware address last changed, was first confirmed or was given
  by the program. Its lock time runs from then. -/
  changed : Nat
  /-- Whether its hardware address is a confirmed one. -/
  confirmed : Bool
deriving DecidableEq, Repr

/-- The times of an entry once a pair is merged into it at `now`: `other` says
that the hardware address is another one, `confirmed` that the pair is
confirmed. A pair that changes neither does not start the lock time again
(Linux `__neigh_update`, which sets `updated` only for a change). -/
def Times.merge (x : Times) (now : Nat) (other confirmed : Bool) : Times :=
  if other || (confirmed && !x.confirmed) then ⟨now, now, confirmed⟩ else { x with merged := now }

/-- A translation table, each entry with its times. -/
abbrev TimedTable := List (Entry × Times)

/-- Whether an existing entry last changed at `changed` may have its hardware
address replaced by `p` at time `now` under a lock window of `lockMs`
milliseconds (Linux `arp_process`: same hardware address, elapsed past
`lockMs`, or a packet that `claims` the address). -/
def mergeOverrides (lockMs now changed : Nat) (existingSha : Bytes) (st : Station) (p : Packet) : Bool :=
  existingSha == p.sha || decide (changed + lockMs ≤ now) || claims st p

/-- Profile clause for ARP reception with a merge lock time `lockMs` and the
packets that override it (`rfc/link/DEVIATIONS.md`, Departs from RFC 826's
unconditional merge). With `lockMs = 0` and monotonic timestamps, the table
entries and reply match `receive`. When an entry exists and `mergeOverrides`
is false, its hardware address and times stay unchanged while `Merge_flag`
is still set so no duplicate entry is added. -/
def receiveWithLock (lockMs now : Nat) (st : Station) (chk : OptionalChecks)
    (tbl : TimedTable) (p : Packet) : TimedTable × Option Reply :=
  if p.hrd ≠ st.hrd then (tbl, none) else
  if chk.hln ∧ p.sha.length ≠ st.hw.length then (tbl, none) else
  match st.addrs.find? (·.1 == p.pro) with
  | none => (tbl, none)
  | some (_, myAddr) =>
    if chk.pln ∧ p.spa.length ≠ myAddr.length then (tbl, none) else
    let merge := tbl.any fun ea => ea.1.pro == p.pro && ea.1.spa == p.spa
    let tbl1 := tbl.map fun ea =>
      if ea.1.pro == p.pro && ea.1.spa == p.spa then
        if mergeOverrides lockMs now ea.2.changed ea.1.sha st p then
          ({ ea.1 with sha := p.sha }, ea.2.merge now (ea.1.sha != p.sha) (confirms st p))
        else ea
      else ea
    if ¬ st.addrs.contains (p.pro, p.tpa) then (tbl1, none) else
    let tbl2 := if merge || !chk.adds then tbl1 else tbl1 ++ [(⟨p.pro, p.spa, p.sha⟩, ⟨now, now, confirms st p⟩)]
    if p.op ≠ opRequest then (tbl2, none) else
    (tbl2, some { toHw := p.sha,
                  packet := { p with op := opReply,
                                     sha := st.hw, spa := p.tpa,
                                     tha := p.sha, tpa := p.spa } })

/-- What a receiver may do under the merge lock-time profile clause. -/
def ReceivesWithLock (lockMs now : Nat) (st : Station) (tbl : TimedTable)
    (p : Packet) (tbl' : TimedTable) (out : Option Reply) : Prop :=
  ∃ chk, receiveWithLock lockMs now st chk tbl p = (tbl', out)

/-- Whether a sender hardware address is disallowed by the Ethernet ARP sender
filter (`rfc/link/DEVIATIONS.md`, Adds a limit; RFC 1812 section 3.3.2 for
group addresses, Linux `arp_rcv` for own address): empty, first octet has the
group bit set (broadcast included), every octet is zero, or equal to the
station's own hardware address. -/
def invalidSenderHw (ownHw sha : Bytes) : Bool :=
  match sha with
  | [] => true
  | first :: _ =>
    first.toNat % 2 == 1 || sha.all (· == (0 : UInt8)) || sha == ownHw

/-- Profile clause for ARP reception with the sender hardware address filter
(`rfc/link/DEVIATIONS.md`, Adds a limit): an Ethernet ARP packet whose sender
hardware address is a group address, all zero, or the station's own is silently
discarded (neither learned nor answered); every other packet follows `receive`. -/
def receiveFiltered (st : Station) (chk : OptionalChecks) (tbl : Table) (p : Packet) :
    Table × Option Reply :=
  if p.hrd == hrdEthernet && invalidSenderHw st.hw p.sha then (tbl, none)
  else receive st chk tbl p

/-- What a receiver may do under the sender hardware address filter profile
clause. -/
def ReceivesFiltered (st : Station) (tbl : Table) (p : Packet) (tbl' : Table)
    (out : Option Reply) : Prop :=
  ∃ chk, receiveFiltered st chk tbl p = (tbl', out)

/-- Combined ARP reception profile clause: sender hardware address filter
(`invalidSenderHw`) before the lock-time merge (`receiveWithLock`). -/
def receiveProfile (lockMs now : Nat) (st : Station) (chk : OptionalChecks)
    (tbl : TimedTable) (p : Packet) : TimedTable × Option Reply :=
  if p.hrd == hrdEthernet && invalidSenderHw st.hw p.sha then (tbl, none)
  else receiveWithLock lockMs now st chk tbl p

/-- What a receiver may do under the combined ARP reception profile clause. -/
def ReceivesProfile (lockMs now : Nat) (st : Station) (tbl : TimedTable)
    (p : Packet) (tbl' : TimedTable) (out : Option Reply) : Prop :=
  ∃ chk, receiveProfile lockMs now st chk tbl p = (tbl', out)

/-- The requests a station may generate to resolve `target` in protocol
`pro` ("Packet Generation"): ar$hrd its hardware type, ar$pro the protocol,
ar$hln its hardware address length, ar$pln the protocol address length,
ar$op REQUEST, ar$sha and ar$spa its own addresses, ar$tpa the target.
"It does not set ar$tha to anything in particular", so any value of the
right length is allowed (the broadcast address among them). -/
def IsRequest (st : Station) (pro : Nat) (target : Bytes) (p : Packet) : Prop :=
  ∃ myAddr, (pro, myAddr) ∈ st.addrs ∧ target.length = myAddr.length
  ∧ p.hrd = st.hrd ∧ p.pro = pro ∧ p.op = opRequest
  ∧ p.sha = st.hw ∧ p.spa = myAddr ∧ p.tha.length = st.hw.length ∧ p.tpa = target

/-- Address resolution either returns an existing mapping or generates a
request on a cache miss (RFC 826, Packet Generation). This connects the
request fields to the actual translation table, instead of permitting an
unconditional request regardless of whether resolution is already known. -/
def Resolves (st : Station) (tbl : Table) (pro : Nat) (target : Bytes)
    (result : Sum Bytes Packet) : Prop :=
  match result with
  | .inl hw => ∃ e ∈ tbl, e.pro = pro ∧ e.spa = target ∧ e.sha = hw
  | .inr p => (¬ ∃ e ∈ tbl, e.pro = pro ∧ e.spa = target)
      ∧ IsRequest st pro target p ∧ WellFormed p

/-- Complete Ethernet request emission for a cache miss (RFC 826, Packet
Generation and Generalization). The station is Ethernet hardware, the
request is well formed, its destination is broadcast, and the frame
contains exactly that request plus permitted Ethernet padding. -/
def EthRequestEncodes (st : Station) (tbl : Table) (pro : Nat) (target : Bytes)
    (p : Packet) (r : Link.Eth.Request) (wire : Bytes) : Prop :=
  st.hrd = hrdEthernet ∧ Resolves st tbl pro target (.inr p)
  ∧ EthFrameFor st.hw p none r ∧ Link.Eth.Encodes r wire

/-- A unicast poll (RFC 1122 section 2.3.2.1, mechanism (2)): a request for
`target`, whose pair the table holds, sent point to point to the hardware
address the table holds for it. The request's fields are those of Packet
Generation (`IsRequest`), and the frame is the station's untagged ARP frame
(`EthFrameFor`). -/
def EthPollEncodes (st : Station) (tbl : Table) (pro : Nat) (target : Bytes)
    (p : Packet) (r : Link.Eth.Request) (wire : Bytes) : Prop :=
  st.hrd = hrdEthernet ∧ IsRequest st pro target p ∧ WellFormed p
  ∧ (∃ e ∈ tbl, e.pro = pro ∧ e.spa = target ∧ EthFrameFor st.hw p (some e.sha) r)
  ∧ Link.Eth.Encodes r wire

/-- Complete Ethernet reply emission, tied to the received packet and
the actual reception step (RFC 826, Packet Reception). A skipped optional
length check cannot make an unencodable reply count as a wire reply. -/
def EthReplyEncodes (st : Station) (chk : OptionalChecks) (tbl tbl' : Table)
    (request : Packet) (reply : Reply) (r : Link.Eth.Request) (wire : Bytes) : Prop :=
  st.hrd = hrdEthernet ∧ WellFormed request
  ∧ receive st chk tbl request = (tbl', some reply)
  ∧ WellFormed reply.packet
  ∧ EthFrameFor st.hw reply.packet (some reply.toHw) r ∧ Link.Eth.Encodes r wire

end Arp

end Link
