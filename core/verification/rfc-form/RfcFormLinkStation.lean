import RfcRefines
import LinkNdHost

/-! # `rfc/link`'s Ethernet station read as core's `Rfc`, for a layer of calls

`RfcFormLink.lean` reads the station rules of `rfc/link` with frames already
decoded and a reply sent in the event that receives its request. A layer of
calls (`core/src/layer.rs`, `LayerRfc.lean`) takes the octets of a frame from
below in one call and writes its own frames in later calls (`prepare`,
`emit`), and the unit IP sends crosses only when the link can send it
(`header`, `wrap`). This file reads the same rules of `rfc/link` for such a
layer, as they are; nothing here restates a rule.

* **Below** are the octets of a frame as the medium carries it, without FCS
  (`interfaces/frames::Wire`; IEEE 802.3 clause 3.1.1). They are decoded as
  `Eth.Receives` says: one that does not decode (`Eth.Error`, a frame shorter
  than its header among them) is discarded (`bad`). One shorter than
  minFrameSize may be discarded so too, or read as its octets say: RFC 894
  puts the pad on the sender.
* A decoded frame that carries no ARP packet goes to IP as `Eth.HandsUp` says
  (`ip`): only a frame the station's MAC recognizes, as IPv4 or IPv6.
* A decoded frame the station recognizes that carries an ARP packet (RFC 894
  type 0806) is processed as `Arp.receive` says (`arp`): the table changes,
  and the reply it makes is owed. One whose packet does not decode is
  discarded (`arpBad`). A frame the MAC does not recognize goes nowhere, ARP
  included (IEEE 802.3 clause 4.2.9: the frame is disassembled and passed on
  only when its destination is recognized), and an ARP packet in an RFC 1042
  packet is one a host "SHOULD be able to receive" (RFC 1122 section 2.3.3),
  so it may go nowhere too (`arpIgnored`).
* An owed reply is sent as `Arp.EthReplyEncodes` says, for the very reception
  step that made it (`reply`). The log is finished only when no reply is
  owed: RFC 826 "Send the packet".
* An ARP request goes out as `Arp.EthRequestEncodes` says over the current
  table (a pair not in it), or as a unicast poll of a pair the table holds
  (`Arp.EthPollEncodes`, RFC 1122 section 2.3.2.1), at most one per second
  per target address
  (`Arp.RequestSpacing`, RFC 1122 section 2.3.2.1) (`request`). It takes
  nothing from IP: the unit IP sends waits in IP while its next hop is
  resolved.
* IP's send of an IPv4 datagram (the shared `StackBoundary.Frame`) goes out
  as the frame `Eth.SendsIpv4` allows over the current table (`send`).
* Out-of-date entries are flushed by a timeout (`Arp.Flush.timeout`, with
  `Arp.FlushOk`; RFC 1122 section 2.3.2.1): an entry merged or added at `a`
  is out of date from `a + timeout`, and is flushed then or later (`flush`).
  The timeout restarts when the entry is refreshed by the source fields of a
  packet the station processes (RFC 1122 section 2.3.2.1, IMPLEMENTATION
  (1)). The log is finished only when no entry is out of date at its latest
  time.
* IP's refusal of a packet the link handed up (`Taken`: IP takes every one)
  is taken and changes nothing (`taken`).
* **Named relaxation: bounded memory.** RFC 826 assumes a table with room
  for every pair; a station's memory is bounded. A station that keeps no
  more pairs than its bound says so when a reception merged or added a pair
  it does not keep (`holdBack`), and from then on holds its broadcast
  requests back for one timeout (`heldBack`): RFC 826's table may still hold
  that pair, and RFC 826 has a request go only for a pair the table does
  not hold. The hold-back is counted from its start: a later pair not kept
  while it runs does not stretch it. Once it is over, the station may drop
  a pair from the table before its timeout (`forget`), so the request for
  it can go. Without this relaxation only the flush removes a pair, after
  its timeout, and a station whose memory keeps carrying new
  senders could never ask again. Witnesses `forget_after_holdBack_allowed`,
  `flush_refused_before_timeout`, `forget_inside_holdBack_refused`,
  `request_inside_holdBack_refused` and `holdBack_counted_from_start`.

**Not read here.** IPv6 Neighbor Discovery (RFC 4861, RFC 4862: `rfc/link`'s
`Nd` and `Nd.Host`) is not in this reading: an IPv6 frame goes to IP as
`Eth.HandsUp` says, and IP's send to an IPv6 next hop has no event. A link
that answers Neighbor Discovery itself, or sends IPv6, is not described by
this reading. -/

open Machines Aeneas.Std

namespace Link
namespace Station

open Link.Eth

/-- A station: RFC 826's station (its hardware type and address, and the
protocol addresses it answers for), what its MAC recognizes, and the timeout
of its flushing mechanism. -/
structure Config where
  /-- RFC 826's station. -/
  st : Arp.Station
  /-- IEEE 802.3 clause 4.2.4.1.1. -/
  recog : Recognition
  /-- The flush timeout, in milliseconds. -/
  timeout : Nat
  /-- RFC 1122 section 2.3.2.1: a flushing mechanism, a timeout here. -/
  flushes : Arp.FlushOk [.timeout timeout]
  /-- IPv4 directed broadcasts configured for this interface. -/
  ipv4Broadcasts : List Bytes := []

/-- ARP has no individual peer for a multicast or broadcast IPv4 address. -/
def Config.ipv4ArpGroup (c : Config) (address : Bytes) : Bool :=
  match address with
  | [first, _, _, last] =>
    address == [255, 255, 255, 255] || first.toNat / 16 == 14 ||
      (last.toNat % 4 == 3 && c.ipv4Broadcasts.contains address)
  | _ => false

/-- An IPv4 group sender or target makes a decoded packet eligible for the station's discard step. -/
def Config.discardsArpGroup (c : Config) (p : Arp.Packet) : Prop :=
  p.pro = etherTypeIPv4 ∧ (c.ipv4ArpGroup p.spa = true ∨ c.ipv4ArpGroup p.tpa = true)

/-- A reply RFC 826 has the station send, with the reception step that made
it: the optional checks, the tables before and after, and the request. -/
structure Owed where
  st : Arp.Station
  chk : Arp.OptionalChecks
  before : Arp.Table
  after : Arp.Table
  request : Arp.Packet
  reply : Arp.Reply

/-- The station's state: RFC 826's translation table, each entry with the
time it was last merged or added; the replies owed, in order; the ARP
requests sent, each with its target and time; and the latest time an event
happened at. -/
structure State where
  table : List (Arp.Entry × Nat)
  owed : List Owed
  asked : List (Bytes × Nat)
  clock : Nat
  /-- When the station's bounded memory last started holding requests back
  (`holdBack`), if ever. -/
  heldBack : Option Nat

/-- RFC 826's table. -/
def State.tbl (q : State) : Arp.Table := q.table.map (·.1)

/-- Whether RFC 826's reception reaches its merge step for `p`: run on a
table that holds the sender's pair with another hardware address, it
updates that address. -/
def Merges (st : Arp.Station) (chk : Arp.OptionalChecks) (p : Arp.Packet) : Prop :=
  ((Arp.receive st chk [⟨p.pro, p.spa, p.sha ++ [0]⟩] p).1.head?.map (·.sha)) = some p.sha

instance (st : Arp.Station) (chk : Arp.OptionalChecks) (p : Arp.Packet) :
    Decidable (Merges st chk p) := by
  unfold Merges; infer_instance

/-- The table after a reception at `t`: RFC 826's new table `tbl'` (the old
entries in their places, a new one last), each entry with the time it was
last merged or added: `t` for the sender's pair when the reception merged or
added it, the old time otherwise. -/
def stamp (merges : Prop) [Decidable merges] (p : Arp.Packet) (t : Nat)
    (old : List (Arp.Entry × Nat)) (tbl' : Arp.Table) : List (Arp.Entry × Nat) :=
  tbl'.mapIdx fun i e =>
    (e, if merges ∧ e.pro = p.pro ∧ e.spa = p.spa then t else ((old[i]?).map (·.2)).getD t)

/-- The start of the hold-back after a pair not kept at `t`: the running
one, started at `u`, while it lasts (`t < u + timeout`), else one from `t`.
A later pair not kept does not stretch a running hold-back, so requests are
held back at most `timeout` after it starts. -/
def holdFrom (timeout : Nat) (heldBack : Option Nat) (t : Nat) : Option Nat :=
  match heldBack with
  | some u => if t < u + timeout then some u else some t
  | none => some t

/-- The hold-back that started last is over at `t`. -/
def HoldBackOver (timeout : Nat) (heldBack : Option Nat) (t : Nat) : Prop :=
  ∃ u, heldBack = some u ∧ u + timeout ≤ t

/-- The entries of RFC 826's table that are not out of date at the latest
time: each was merged or added less than `timeout` milliseconds ago. An
entry past its timeout is one the flush mechanism (`flush`) removes; a send
never maps a next hop through it. -/
def State.fresh (timeout : Nat) (q : State) : Arp.Table :=
  (q.table.filter fun ea => q.clock < ea.2 + timeout).map (·.1)

/-- What happens at the station's sides. -/
inductive Ev where
  /-- Octets that do not decode as a frame. -/
  | bad (b : Bytes) (e : Eth.Error)
  /-- A frame that carries no ARP packet, and what goes to IP. -/
  | ip (b : Bytes) (f : Frame) (out : Option (StackBoundary.IpInput Bytes))
  /-- A recognized frame that carries an ARP packet, at `t`, with the
  optional checks the station used. -/
  | arp (b : Bytes) (f : Frame) (t : Nat) (chk : Arp.OptionalChecks) (p : Arp.Packet)
  /-- A recognized frame whose ARP packet does not decode. -/
  | arpBad (b : Bytes) (f : Frame) (e : Arp.Error)
  /-- A frame that carries an ARP packet the station does not take. -/
  | arpIgnored (b : Bytes) (f : Frame)
  /-- The first owed reply, sent in the frame `r`, octets `w`. -/
  | reply (r : Request) (w : Bytes)
  /-- An ARP request for `target`, at `t`, in the frame `r`, octets `w`. -/
  | request (t : Nat) (target : Bytes) (p : Arp.Packet) (r : Request) (w : Bytes)
  /-- IP's send of an IPv4 datagram, as the frame `w`. -/
  | send (f : StackBoundary.Frame) (w : Bytes)
  /-- A flush of an out-of-date entry at `t`. -/
  | flush (t : Nat) (e : Arp.Entry) (a : Nat)
  /-- Bounded memory (named relaxation): once the hold-back is over, the
  entry `e`, merged or added at `a`, is dropped before its timeout. -/
  | forget (e : Arp.Entry) (a : Nat)
  /-- Bounded memory (named relaxation): the station did not keep a pair
  the reception at the latest time merged or added; its hold-back starts
  unless one is running. -/
  | holdBack
  /-- IP's answer to a packet handed up. -/
  | taken

/-- What IP hands the link: a datagram to send, or its answer to a packet
the link handed up. -/
inductive FromIp where
  | send (f : StackBoundary.Frame)
  | taken

/-- One event, over the station's state, by the rules of `rfc/link`. -/
def Step (c : Config) (q : State) : Ev → State → Prop
  | .bad b e, q' => Eth.Receives b (.error e) ∧ q' = q
  | .ip b f out, q' => Eth.Receives b (.ok f) ∧ Arp.ofFrame f = none ∧ HandsUp c.recog f out ∧
      q' = q
  /-
  RFC 826's add of a sender not yet in the table may be declined
  (`Arp.OptionalChecks.adds`), but not for a sender the station asked for:
  the answer to its own request is what resolution waits on (RFC 826,
  Packet Generation: "If it finds the pair, it gives the corresponding
  48.bit Ethernet address back to the caller"). Witnesses
  `decline_unasked_allowed` and `decline_asked_refused`.
  -/
  | .arp b f t chk p, q' => Eth.Receives b (.ok f) ∧ c.recog.Recognizes f.dst ∧
      chk.hln = true ∧ Arp.ofFrame f = some (.ok p) ∧ q.clock ≤ t ∧
      (chk.adds = true ∨ ∀ a ∈ q.asked, a.1 ≠ p.spa) ∧
      q' = { q with
        table := stamp (Merges c.st chk p) p t q.table (Arp.receive c.st chk q.tbl p).1
        owed := q.owed ++ ((Arp.receive c.st chk q.tbl p).2.map fun rp =>
          ⟨c.st, chk, q.tbl, (Arp.receive c.st chk q.tbl p).1, p, rp⟩).toList
        clock := t }
  | .arpBad b f e, q' => Eth.Receives b (.ok f) ∧ c.recog.Recognizes f.dst ∧
      Arp.ofFrame f = some (.error e) ∧ q' = q
  | .arpIgnored b f, q' => Eth.Receives b (.ok f) ∧ (∃ x, Arp.ofFrame f = some x) ∧
      (¬ c.recog.Recognizes f.dst ∨ (∃ llc, f.payload = .llc llc) ∨
        ∃ p, Arp.ofFrame f = some (.ok p) ∧ c.discardsArpGroup p) ∧ q' = q
  | .reply r w, q' => ∃ o rest, q.owed = o :: rest ∧
      Arp.EthReplyEncodes o.st o.chk o.before o.after o.request o.reply r w ∧
      q' = { q with owed := rest }
  | .request t target p r w, q' => q.clock ≤ t ∧
      target ≠ [255, 255, 255, 255] ∧
      (¬ ∃ a b c d : UInt8, target = [a, b, c, d] ∧ a.toNat / 16 = 14) ∧
      (Arp.EthRequestEncodes c.st q.tbl etherTypeIPv4 target p r w ∨
        Arp.EthPollEncodes c.st q.tbl etherTypeIPv4 target p r w) ∧
      Arp.RequestSpacing (((q.asked.filter (·.1 = target)).map (·.2)) ++ [t]) ∧
      q' = { q with asked := q.asked ++ [(target, t)], clock := t }
  /-
  The flush mechanism's timeout binds the send too. IP's datagram goes to
  the hardware address of an entry that is not out of date (`State.fresh`);
  an entry past its timeout is flushed, not used. The flush is a timer's
  event (tagged `rfc_trigger timer Ev.flush` on `flush_not_early`), and
  `stale_send_refused` shows the send refused past the timeout.
  -/
  /-
  RFC 1122, verbatim:

  2.3.2.1  ARP Cache Validation

     An implementation of the Address Resolution Protocol (ARP)
     [LINK:2] MUST provide a mechanism to flush out-of-date cache
     entries.
  -/
  /-
  RFC 894, Address Mappings, verbatim:

     Broadcast Address

        The broadcast Internet address (the address on that network with a
        host part of all binary ones) should be mapped to the broadcast
        Ethernet address (of all binary ones, FF-FF-FF-FF-FF-FF hex).
  -/
  /-
  `SendsIpv4` takes the broadcast addresses as its `isBroadcast`; this rule
  passes none, so only 255.255.255.255 maps to FF-FF-FF-FF-FF-FF, and a
  next hop that is the broadcast address of an attached subnet (192.0.2.255
  on 192.0.2.0/24) can only be resolved by ARP. That is stricter than RFC
  894. The link cannot tell such a next hop: IP installs an IPv4 address
  without its prefix (`Address4Request.install`, `interfaces/packets`), and
  IP's send (`StackBoundary.Frame`) carries the next hop alone, which IP sets
  to the destination for an on-link destination. Following RFC 894 needs one
  of two changes across the IP and link boundary: the prefix length in the
  install request, so this rule passes `isBroadcast p := p = 255.255.255.255
  ∨ p` is the broadcast address of an installed address and prefix; or a
  broadcast mark on `StackBoundary.Frame`, set by IP from its own prefixes
  (IP already classifies directed broadcasts on receive).
  -/
  | .send f w, q' => SendsIpv4 c.st (q.fresh c.timeout) f (.frame w) ∧ q' = q
  | .flush t e a, q' => q.clock ≤ t ∧ (e, a) ∈ q.table ∧ a + c.timeout ≤ t ∧
      q' = { q with table := q.table.erase (e, a), clock := t }
  /-
  Named relaxation of the table bound, for bounded memory. RFC 826 assumes
  an unbounded table:

  RFC 826, Packet Reception, verbatim:

     If Merge_flag is false, add the triplet <protocol type,
         sender protocol address, sender hardware address> to
         the translation table.

  and the request goes only for a pair the table does not hold:

  RFC 826, Packet Generation, verbatim:

     The Address
     Resolution module tries to find this pair in a table.  If it finds the pair, it
     gives the corresponding 48.bit Ethernet address back to the
     caller (hardware driver) which then transmits the packet.  If it
     does not, it probably informs the caller that it is throwing the
     packet away (on the assumption the packet will be retransmitted
     by a higher network layer), and generates an Ethernet packet with
     a type field of ether_type$ADDRESS_RESOLUTION.

  This model bounds the table by flushing only after a timeout (`flush`).
  RFC 1122 section 2.3.2.1 requires a mechanism to flush out-of-date cache
  entries and allows one based on a timeout. A station
  whose memory is full keeps no new pair; it starts a hold-back of one
  timeout from the reception that merged or added a pair it did not keep
  (`holdBack`, a pair merged or added at the latest time is in the table),
  and once the hold-back is over it may drop a pair before its timeout
  (`forget`). The request for that pair then goes by RFC 826's rule over
  the table without it.
  -/
  | .holdBack, q' => (∃ ea ∈ q.table, ea.2 = q.clock) ∧
      q' = { q with heldBack := holdFrom c.timeout q.heldBack q.clock }
  | .forget e a, q' => (e, a) ∈ q.table ∧ HoldBackOver c.timeout q.heldBack q.clock ∧
      q' = { q with table := q.table.erase (e, a) }
  | .taken, q' => q' = q

/-- Nothing owed: every reply sent, and no entry out of date at the latest
time. -/
def Done (c : Config) (q : State) : Prop :=
  q.owed = [] ∧ ∀ ea ∈ q.table, q.clock < ea.2 + c.timeout

/-- The station rules of `rfc/link` for a layer of calls, as core reads an
RFC spec: below the octets of frames, up what goes to IP, above what IP
hands the link, down the octets of frames sent. Only ARP control frames
satisfy `controlOnly`; IPv4/IPv6 data frames are always taken. -/
def rfc (c : Config) : Rfc Ev Bytes (StackBoundary.IpInput Bytes) FromIp Bytes :=
  { Rfc.ofSteps (fun q => q = ⟨[], [], [], 0, none⟩) (Step c) (Done c)
      (fun | .bad b _ | .ip b _ _ | .arp b _ _ _ _ | .arpBad b _ _ | .arpIgnored b _ => [b]
           | _ => [])
      (fun | .send f _ => [.send f] | .taken => [.taken] | _ => [])
      (fun | .ip _ _ out => out.toList | _ => [])
      (fun | .reply _ w | .request _ _ _ _ w | .send _ w => [w] | _ => [])
      (fun | .arp _ _ t _ _ | .request t _ _ _ _ | .flush t _ _ => some t | _ => none) with
    controlOnly := fun _ b => ∃ f, Eth.Receives b (.ok f) ∧ (Arp.ofFrame f).isSome }

/-! ## Checks: the reading is not vacuous

Station Y of `rfc/link`'s examples (`yMac`, answering ARP for `yIp`) takes
X's broadcast request for `yIp` (RFC 826's example packet `arpRequest`, in a
frame padded to the minimum). The log that takes it is allowed and not
finished: the reply is owed. Sending RFC 826's reply (`arpReply`, to X's
hardware address) finishes it. -/

namespace Checks

open Link.Examples

/-- Y as RFC 826 sees it: Ethernet hardware at `yMac`, answering ARP for
`yIp`. -/
def yStation : Arp.Station := ⟨Arp.hrdEthernet, yMac.toList, [(etherTypeIPv4, yIp)]⟩

/-- Y's MAC: its own address and broadcast, no group, not promiscuous. -/
def yRecognition : Recognition where
  station := yMac
  station_individual := by decide
  active _ := false
  active_group _ h := Bool.noConfusion h
  promiscuous := false

/-- Y, with the one-minute flush timeout of RFC 1122 section 2.3.2.1. -/
def y : Config := ⟨yStation, yRecognition, 60000, ⟨by simp, by simp⟩, []⟩

/-- X's request, broadcast, padded with 18 zero octets to the minimum. -/
def requestFrame : Bytes :=
  broadcast.toList ++ xMac.toList ++ [8, 6] ++ requestWire ++ List.replicate 18 0

/-- That frame, decoded. -/
def requestDecoded : Frame :=
  ⟨broadcast, xMac, none, .typed etherTypeArp (requestWire ++ List.replicate 18 0)⟩

/-- Both optional length checks. -/
def checks : Arp.OptionalChecks := ⟨true, true, true⟩

/-- The reply's frame: to X, from Y, type 0806. -/
def replyRequest : Request := ⟨xMac, yMac, none, .typed etherTypeArp (Arp.bytes arpReply)⟩

/-- The reply's octets, padded with 18 zero octets to the minimum. -/
def replyFrame : Bytes := header replyRequest ++ Arp.bytes arpReply ++ List.replicate 18 0

set_option maxRecDepth 4096 in
theorem request_decodes : Eth.decodeFor .envelope false requestFrame = .ok requestDecoded := by
  rfl

theorem request_packet : Arp.ofFrame requestDecoded = some (.ok arpRequest) := by
  rfl

theorem receive_request :
    Arp.receive yStation checks [] arpRequest =
      ([⟨etherTypeIPv4, xIp, xMac.toList⟩], some ⟨xMac.toList, arpReply⟩) := by
  decide

/-- The reception of X's request. -/
def took : Ev := .arp requestFrame requestDecoded 0 checks arpRequest

/-- The reply to it. -/
def answered : Ev := .reply replyRequest replyFrame

/-- The state after the reception. -/
def afterTook : State :=
  ⟨stamp (Merges yStation checks arpRequest) arpRequest 0 [] [⟨etherTypeIPv4, xIp, xMac.toList⟩],
    [⟨yStation, checks, [], [⟨etherTypeIPv4, xIp, xMac.toList⟩], arpRequest, ⟨xMac.toList, arpReply⟩⟩],
    [], 0, none⟩

theorem step_took : Step y ⟨[], [], [], 0, none⟩ took afterTook := by
  refine ⟨⟨.envelope, false, Or.inl request_decodes⟩, ?_, rfl, request_packet, Nat.le_refl _, Or.inl rfl, ?_⟩
  · exact .inr (.inr (.inl rfl))
  · show afterTook = { (⟨[], [], [], 0, none⟩ : State) with
        table := stamp (Merges yStation checks arpRequest) arpRequest 0 []
          (Arp.receive yStation checks [] arpRequest).1
        owed := [] ++ ((Arp.receive yStation checks [] arpRequest).2.map fun rp =>
          (⟨yStation, checks, [], (Arp.receive yStation checks [] arpRequest).1, arpRequest, rp⟩ : Owed)).toList
        clock := 0 }
    rw [receive_request]
    rfl

set_option maxRecDepth 4096 in
theorem reply_encodes : Arp.EthReplyEncodes yStation checks [] [⟨etherTypeIPv4, xIp, xMac.toList⟩]
    arpRequest ⟨xMac.toList, arpReply⟩ replyRequest replyFrame := by
  refine ⟨rfl, ?_, receive_request, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  · unfold Arp.WellFormed; decide
  · unfold Arp.WellFormed; decide
  · refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ⟨List.replicate 18 0, by unfold padLengthOk; decide, rfl⟩⟩
    · intro d h
      simp [replyRequest] at h
    · intro et d h
      simp only [replyRequest, Client.typed.injEq] at h
      obtain ⟨rfl, -⟩ := h
      decide
    · intro _ d h
      simp only [replyRequest, Client.typed.injEq] at h
      exact absurd h.1 (by decide)
    · intro t h
      cases h

/-- The run of a one-event log: the state the event leaves. -/
theorem runs_single {c : Config} {e : Ev} {q : State}
    (h : Rfc.Runs (fun q => q = ⟨[], [], [], 0, none⟩) (Step c) [e] q) :
    Step c ⟨[], [], [], 0, none⟩ e q := by
  generalize hl : [e] = l at h
  cases h with
  | nil _ => cases hl
  | snoc r s =>
    rename_i log q₀ e'
    obtain ⟨rfl, rfl⟩ : log = [] ∧ e' = e := by
      rcases log with _ | ⟨x, xs⟩
      · simp only [List.nil_append, List.cons.injEq, and_true] at hl
        exact ⟨rfl, hl.symm⟩
      · have := congrArg List.length hl
        simp at this
    generalize hl' : ([] : List Ev) = l' at r
    cases r with
    | nil h0 => subst h0; exact s
    | snoc _ _ =>
      have := congrArg List.length hl'
      simp at this

/-- Taking X's request is allowed. -/
theorem took_allowed : (rfc y).Allowed [took] :=
  ⟨afterTook, .snoc (log := []) (.nil rfl) step_took⟩

/-- Taking it and sending nothing does not finish the log: RFC 826 has Y
send the reply. -/
theorem took_not_finished : ¬ (rfc y).Finished [took] := by
  rintro ⟨q, run, owed, -⟩
  have s := runs_single run
  obtain ⟨-, -, -, -, -, -, rfl⟩ := s
  simp only [show y.st = yStation from rfl, State.tbl, List.map_nil, receive_request] at owed
  simp at owed

/-- Sending the reply finishes it. -/
theorem answered_finished : (rfc y).Finished [took, answered] := by
  refine ⟨⟨afterTook.table, [], [], 0, none⟩, .snoc (log := [took]) (.snoc (log := []) (.nil rfl) step_took)
    ⟨_, [], rfl, reply_encodes, rfl⟩, rfl, ?_⟩
  intro ea hea
  simp only [afterTook, stamp, List.mapIdx_cons, List.mapIdx_nil, List.mem_singleton] at hea
  subst hea
  split <;> simp [y]

/-! ### Declining RFC 826's add

Y may take X's request without adding X when Y never asked for X
(`decline_unasked_allowed`); the reply is owed all the same. Once Y has
asked for X, the add is not Y's to decline (`decline_asked_refused`). -/

/-- Both optional length checks, the add declined. -/
def declines : Arp.OptionalChecks := ⟨true, true, false⟩

theorem receive_declined :
    Arp.receive yStation declines [] arpRequest = ([], some ⟨xMac.toList, arpReply⟩) := by
  decide

theorem decline_unasked_allowed :
    ∃ q', Step y ⟨[], [], [], 0, none⟩ (.arp requestFrame requestDecoded 0 declines arpRequest) q' ∧
      q'.table = [] ∧ q'.owed.length = 1 := by
  refine ⟨_, ⟨⟨.envelope, false, Or.inl request_decodes⟩, .inr (.inr (.inl rfl)), rfl,
    request_packet, Nat.le_refl _, Or.inr (fun _ h => by cases h), rfl⟩, ?_, ?_⟩ <;>
  simp [show y.st = yStation from rfl, State.tbl, receive_declined, stamp]

theorem decline_asked_refused (q' : State) :
    ¬ Step y ⟨[], [], [(xIp, 0)], 0, none⟩ (.arp requestFrame requestDecoded 0 declines arpRequest) q' := by
  rintro ⟨-, -, -, -, -, h, -⟩
  rcases h with h | h
  · exact Bool.noConfusion h
  · exact h _ (List.mem_singleton_self _) rfl

/-! ### A frame shorter than minFrameSize

X's request in a 42-octet frame, unpadded: RFC 894 puts the pad on the
sender, so Y takes it and owes the reply (`short_request_taken`). The
octets do not decode as a MAC that discards collision fragments reads them
(`short_not_minimum`), which is the other reading `Eth.Receives` allows. -/

/-- X's request, broadcast, unpadded: 42 octets. -/
def shortFrame : Bytes := broadcast.toList ++ xMac.toList ++ [8, 6] ++ requestWire

/-- That frame, read as its octets say. -/
def shortDecoded : Frame := ⟨broadcast, xMac, none, .typed etherTypeArp requestWire⟩

set_option maxRecDepth 4096 in
theorem short_decodes :
    Eth.decodeLeast (Eth.headerSize shortFrame) .envelope false shortFrame = .ok shortDecoded := by
  rfl

theorem short_not_minimum (limit : FrameLimit) (enforce : Bool) :
    Eth.decodeFor limit enforce shortFrame = .error .tooShort := by
  rfl

theorem short_request_taken :
    ∃ q', Step y ⟨[], [], [], 0, none⟩ (.arp shortFrame shortDecoded 0 checks arpRequest) q' ∧
      q'.owed.length = 1 := by
  refine ⟨_, ⟨⟨.envelope, false, Or.inr short_decodes⟩, .inr (.inr (.inl rfl)), rfl,
    rfl, Nat.le_refl _, Or.inl rfl, rfl⟩, ?_⟩
  simp [show y.st = yStation from rfl, State.tbl, receive_request]

/-! ### A tagged frame

X's request with a C-tag of VID 42: its type field is 8100, not RFC 826's
0806, so it carries no ARP packet for Y (`tagged_request_not_arp`) and goes
nowhere (`tagged_request_dropped`). -/

/-- X's request on VLAN 42, padded to the 64 octets of a tagged frame. -/
def taggedFrame : Bytes :=
  broadcast.toList ++ xMac.toList ++ [0x81, 0, 0, 42] ++ [8, 6] ++ requestWire ++ List.replicate 18 0

/-- That frame, decoded. -/
def taggedDecoded : Frame :=
  ⟨broadcast, xMac, some (tciOf 0 42), .typed etherTypeArp (requestWire ++ List.replicate 18 0)⟩

set_option maxRecDepth 4096 in
theorem tagged_decodes : Eth.decodeFor .envelope false taggedFrame = .ok taggedDecoded := by
  rfl

theorem tagged_no_arp : Arp.ofFrame taggedDecoded = none := by
  simp [Arp.ofFrame, taggedDecoded]

theorem tagged_request_not_arp (t : Nat) (chk : Arp.OptionalChecks) (p : Arp.Packet) (q' : State) :
    ¬ Step y ⟨[], [], [], 0, none⟩ (.arp taggedFrame taggedDecoded t chk p) q' := by
  rintro ⟨-, -, -, h, -⟩
  rw [tagged_no_arp] at h
  cases h

theorem tagged_request_dropped :
    Step y ⟨[], [], [], 0, none⟩ (.ip taggedFrame taggedDecoded none) ⟨[], [], [], 0, none⟩ :=
  ⟨⟨.envelope, false, Or.inl tagged_decodes⟩, tagged_no_arp,
    by unfold HandsUp; simp [taggedDecoded], rfl⟩

/-! ### Bounded memory (named relaxation)

Y's memory did not keep X's pair: the hold-back started at 0, and X's ARP
merged its pair again at 30000, so RFC 826's table holds it until 90000.
Once the hold-back is over (60000), Y may drop the pair before its timeout,
and the table no longer holds it, so RFC 826's broadcast request for X can
go (`forget_after_holdBack_allowed`); the flush could not drop it yet
(`flush_refused_before_timeout`). Inside the hold-back the pair cannot be
dropped (`forget_inside_holdBack_refused`) and the broadcast request for X
is refused (`request_inside_holdBack_refused`). A pair not kept while the
hold-back runs does not stretch it (`holdBack_counted_from_start`). -/

/-- X's pair. -/
def xEntry : Arp.Entry := ⟨etherTypeIPv4, xIp, xMac.toList⟩

/-- Y at `t`: X's pair merged at 30000, the hold-back started at 0. -/
def heldX (t : Nat) : State := ⟨[(xEntry, 30000)], [], [], t, some 0⟩

theorem forget_after_holdBack_allowed :
    ∃ q', Step y (heldX 60000) (.forget xEntry 30000) q' ∧ q'.tbl = [] :=
  ⟨_, ⟨List.mem_singleton_self _, ⟨0, rfl, by decide⟩, rfl⟩, by simp [State.tbl, heldX]⟩

theorem flush_refused_before_timeout (q' : State) :
    ¬ Step y (heldX 60000) (.flush 60000 xEntry 30000) q' := by
  rintro ⟨-, -, h, -⟩
  simp [y] at h

theorem forget_inside_holdBack_refused (q' : State) :
    ¬ Step y (heldX 59999) (.forget xEntry 30000) q' := by
  rintro ⟨-, ⟨u, hu, hle⟩, -⟩
  simp only [heldX, Option.some.injEq] at hu
  subst hu
  simp [y, heldX] at hle

theorem request_inside_holdBack_refused (t : Nat) (p : Arp.Packet) (r : Request) (w : Bytes)
    (hr : r.dst = broadcast) (q' : State) :
    ¬ Step y (heldX 59999) (.request t xIp p r w) q' := by
  rintro ⟨-, -, -, h, -⟩
  rcases h with ⟨-, ⟨hnot, -⟩, -⟩ | ⟨-, -, -, ⟨e, he, -, -, hfr⟩, -⟩
  · exact hnot ⟨xEntry, by simp [State.tbl, heldX], rfl, rfl⟩
  · simp only [State.tbl, heldX, List.map_cons, List.map_nil, List.mem_singleton] at he
    subst he
    obtain ⟨-, -, hdst, -⟩ := hfr
    rw [hr] at hdst
    revert hdst
    decide

theorem holdBack_counted_from_start :
    ∃ q', Step y ⟨[(xEntry, 30000)], [], [], 30000, some 0⟩ .holdBack q' ∧ q'.heldBack = some 0 :=
  ⟨_, ⟨⟨_, List.mem_singleton_self _, rfl⟩, rfl⟩, by simp [holdFrom, y]⟩

end Checks

end Station
end Link

#print axioms Link.Station.Checks.took_allowed
#print axioms Link.Station.Checks.took_not_finished
#print axioms Link.Station.Checks.answered_finished
#print axioms Link.Station.Checks.decline_unasked_allowed
#print axioms Link.Station.Checks.decline_asked_refused
#print axioms Link.Station.Checks.short_not_minimum
#print axioms Link.Station.Checks.short_request_taken
#print axioms Link.Station.Checks.tagged_request_not_arp
#print axioms Link.Station.Checks.tagged_request_dropped
#print axioms Link.Station.Checks.forget_after_holdBack_allowed
#print axioms Link.Station.Checks.flush_refused_before_timeout
#print axioms Link.Station.Checks.forget_inside_holdBack_refused
#print axioms Link.Station.Checks.request_inside_holdBack_refused
#print axioms Link.Station.Checks.holdBack_counted_from_start
