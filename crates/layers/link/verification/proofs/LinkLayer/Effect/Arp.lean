import FictionetLayerLink
import CodecMeaning.Equality
import Library

/-! # `Link::arp`, the one place proofs read it

`arp` takes one ARP packet (RFC 826, "Packet Reception"). A packet that does
not decode, that has another hardware or protocol space or other address
lengths, that arrives while the link has no IPv4 address, whose sender
hardware address is a group address, all zero or the link's own (call 8,
rfc/link DEVIATIONS.md), or whose sender or target is an IPv4 group address
changes nothing. Otherwise the sender is
merged (`Link::merge` with `Insert::No`, as what the packet is to this host,
`arpHeard`); when this host is the
target, the sender is added unless it was merged (`Link::merge` with
`Insert::Peer`), and
a request is answered with a reply owed (`Link::owe`).

`arp_effect` states a run as `ArpRun`, one constructor per outcome. It is
the only proof that unfolds `Link.arp`. A proof that needs a run builds it
from the facts it has (`(arp_effect mem ..).mpr (.toUs header spa tpa …)`);
a proof that starts from a run reads the facts off it
(`cases (arp_effect mem ..).mp run with …`).

The header test the body writes inline is `arpHeaderRefused`, the sender
test `arpSenderUnusable`; the reply it owes is `arpReply`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-! ## The values the body computes inline -/

/-- The header test of `arp`: another hardware space than Ethernet (1),
another protocol space than IPv4, or other address lengths than 6 and 4. -/
def arpHeaderRefused (hardware protocol : U16) (d : fictionet_proto_link.arp.Decoded) : Bool :=
  (((hardware != 1#u16) || (protocol != IPV4)) || (d.header.hardware_len != 6#u8)) ||
    (d.header.protocol_len != 4#u8)

/-- The sender test of `arp`: the sender hardware address is a group address
(the low bit of its first octet set, the broadcast included), all zero, or the
link's own. -/
def arpSenderUnusable (senderLink own : Std.Array U8 6#usize) : Bool :=
  ((senderLink.val[0]! &&& 1#u8) != 0#u8) || (senderLink.val == (Array.repeat 6#usize 0#u8).val) ||
    (senderLink.val == own.val)

/-- What a packet with opcode `op` is to this host: `forUs` says that its target protocol address is this host's,
`sameAddress` and `sameLink` that its sender and target have one protocol address and one hardware address. The value
`arp_heard` computes. -/
def arpHeard (op : U16) (forUs sameAddress sameLink : Bool) : Heard :=
  if sameAddress then if op != 2#u16 || sameLink then .Claim else .Aside
  else if forUs && op = 1#u16 then .Claim
  else if forUs && op = 2#u16 then .Answer
  else .Aside

/-- The reply `arp` owes for a request from `senderLink`/`sender` to `target`. -/
def arpReply (senderLink : Std.Array U8 6#usize) (sender target : U32) : Owed :=
  Owed.Arp { operation := 2#u16, target_link := senderLink, target := sender, sender := target }

/-! ## The relation -/

/-- The reads of a packet that passes the header and address tests: the
decoded packet `d`, its hardware and protocol spaces, and the sender's
hardware address. -/
structure ArpHeader (s : Link M A N O N6 R6 D6 Ow OU) (p : Slice U8)
    (d : fictionet_proto_link.arp.Decoded) (hardware protocol : U16)
    (senderLink : Std.Array U8 6#usize) : Prop where
  decode : fictionet_proto_link.arp.decode p = ok (.Ok d)
  readHardware : fictionet_pz.byteorder.U16.get d.header.hardware = ok hardware
  readProtocol : fictionet_pz.byteorder.U16.get d.header.protocol = ok protocol
  accepted : arpHeaderRefused hardware protocol d = false
  addressed : s.addresses_len ≠ 0#usize
  link : six p d.sender_hardware.start = ok senderLink

/-- The reads that say what the packet is to this host: its opcode, whether the target is this host's (`forUs`), and its
target hardware address. -/
inductive ArpHeard (s : Link M A N O N6 R6 D6 Ow OU) (p : Slice U8) (d : fictionet_proto_link.arp.Decoded)
    (senderLink : Std.Array U8 6#usize) (sender target : U32) (forUs : Bool) : Heard → Prop
  | reads {op : U16} {targetLink : Std.Array U8 6#usize}
      (opcode : fictionet_pz.byteorder.U16.get d.header.operation = ok op)
      (ours : Link.ours mem s target = ok forUs)
      (link : six p d.target_hardware.start = ok targetLink) :
      ArpHeard s p d senderLink sender target forUs
        (arpHeard op forUs (sender = target) (targetLink.val == senderLink.val))

/-- A link with the same addresses reads the same in the packet. -/
theorem ArpHeard.moved {s t : Link M A N O N6 R6 D6 Ow OU} {p : Slice U8} {d : fictionet_proto_link.arp.Decoded}
    {senderLink : Std.Array U8 6#usize} {sender target : U32} {forUs : Bool} {heard : Heard}
    (reads : ArpHeard mem s p d senderLink sender target forUs heard)
    (same : Link.ours mem t target = Link.ours mem s target) :
    ArpHeard mem t p d senderLink sender target forUs heard := by
  obtain ⟨opcode, ours, link⟩ := reads
  exact .reads opcode (same.trans ours) link

/-- The add step for a packet to this host: nothing when the sender was
merged, else `merge` with `Insert::Peer`. -/
inductive ArpAdd (s1 : Link M A N O N6 R6 D6 Ow OU) (now : U64) (sender : U32)
    (senderLink : Std.Array U8 6#usize) (heard : Heard) : Bool → Link M A N O N6 R6 D6 Ow OU → Prop
  | merged : ArpAdd s1 now sender senderLink heard true s1
  | added {held : Bool} {s2 : Link M A N O N6 R6 D6 Ow OU}
      (learn : Link.merge mem s1 sender senderLink now .Peer heard = ok (held, s2)) :
      ArpAdd s1 now sender senderLink heard false s2

/-- The opcode step: a request owes the reply; another opcode owes nothing. -/
inductive ArpAnswer (s2 : Link M A N O N6 R6 D6 Ow OU) (d : fictionet_proto_link.arp.Decoded)
    (senderLink : Std.Array U8 6#usize) (sender target : U32) : Link M A N O N6 R6 D6 Ow OU → Prop
  | request {queued : Bool} {s3 : Link M A N O N6 R6 D6 Ow OU}
      (opcode : fictionet_pz.byteorder.U16.get d.header.operation = ok 1#u16)
      (owe : Link.owe mem s2 (arpReply senderLink sender target) = ok (queued, s3)) :
      ArpAnswer s2 d senderLink sender target s3
  | other {op : U16}
      (opcode : fictionet_pz.byteorder.U16.get d.header.operation = ok op)
      (notRequest : op ≠ 1#u16) :
      ArpAnswer s2 d senderLink sender target s2

/-- The effect relation of `Link::arp`: one constructor per outcome. -/
inductive ArpRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (p : Slice U8) :
    Link M A N O N6 R6 D6 Ow OU → Prop
  /-- The packet does not decode. -/
  | undecoded {e : fictionet_proto_link.arp.Error}
      (decode : fictionet_proto_link.arp.decode p = ok (.Err e)) :
      ArpRun s now p s
  /-- Another hardware or protocol space, or other address lengths. -/
  | refused {d : fictionet_proto_link.arp.Decoded} {hardware protocol : U16}
      (decode : fictionet_proto_link.arp.decode p = ok (.Ok d))
      (readHardware : fictionet_pz.byteorder.U16.get d.header.hardware = ok hardware)
      (readProtocol : fictionet_pz.byteorder.U16.get d.header.protocol = ok protocol)
      (refused : arpHeaderRefused hardware protocol d = true) :
      ArpRun s now p s
  /-- The link has no IPv4 address. -/
  | unaddressed {d : fictionet_proto_link.arp.Decoded} {hardware protocol : U16}
      (decode : fictionet_proto_link.arp.decode p = ok (.Ok d))
      (readHardware : fictionet_pz.byteorder.U16.get d.header.hardware = ok hardware)
      (readProtocol : fictionet_pz.byteorder.U16.get d.header.protocol = ok protocol)
      (accepted : arpHeaderRefused hardware protocol d = false)
      (unaddressed : s.addresses_len = 0#usize) :
      ArpRun s now p s
  /-- The sender hardware address is a group address, all zero, or ours. -/
  | badSender {d : fictionet_proto_link.arp.Decoded} {hardware protocol : U16}
      {senderLink : Std.Array U8 6#usize}
      (header : ArpHeader s p d hardware protocol senderLink)
      (unusable : arpSenderUnusable senderLink s.address = true) :
      ArpRun s now p s
  /-- The sender is an IPv4 group address. -/
  | groupSender {d : fictionet_proto_link.arp.Decoded} {hardware protocol : U16}
      {senderLink : Std.Array U8 6#usize} {sender target : U32}
      (header : ArpHeader s p d hardware protocol senderLink)
      (usable : arpSenderUnusable senderLink s.address = false)
      (spa : be32 p d.sender_protocol.start = ok sender)
      (tpa : be32 p d.target_protocol.start = ok target)
      (senderGroup : Link.arp_group4 mem s sender = ok true) :
      ArpRun s now p s
  /-- The target is an IPv4 group address. -/
  | groupTarget {d : fictionet_proto_link.arp.Decoded} {hardware protocol : U16}
      {senderLink : Std.Array U8 6#usize} {sender target : U32}
      (header : ArpHeader s p d hardware protocol senderLink)
      (usable : arpSenderUnusable senderLink s.address = false)
      (spa : be32 p d.sender_protocol.start = ok sender)
      (tpa : be32 p d.target_protocol.start = ok target)
      (senderGroup : Link.arp_group4 mem s sender = ok false)
      (targetGroup : Link.arp_group4 mem s target = ok true) :
      ArpRun s now p s
  /-- This host is not the target: the sender merged, nothing else. -/
  | elsewhere {d : fictionet_proto_link.arp.Decoded} {hardware protocol : U16}
      {senderLink : Std.Array U8 6#usize} {sender target : U32} {merged : Bool}
      {s1 : Link M A N O N6 R6 D6 Ow OU} {heard : Heard}
      (header : ArpHeader s p d hardware protocol senderLink)
      (usable : arpSenderUnusable senderLink s.address = false)
      (spa : be32 p d.sender_protocol.start = ok sender)
      (tpa : be32 p d.target_protocol.start = ok target)
      (senderGroup : Link.arp_group4 mem s sender = ok false)
      (targetGroup : Link.arp_group4 mem s target = ok false)
      (merge : Link.merge mem s sender senderLink now .No heard = ok (merged, s1))
      (heardAs : ArpHeard mem s p d senderLink sender target false heard) :
      ArpRun s now p s1
  /-- This host is the target: the sender merged or added, and a request
  answered. -/
  | toUs {d : fictionet_proto_link.arp.Decoded} {hardware protocol : U16}
      {senderLink : Std.Array U8 6#usize} {sender target : U32} {merged : Bool}
      {s1 s2 s3 : Link M A N O N6 R6 D6 Ow OU} {heard : Heard}
      (header : ArpHeader s p d hardware protocol senderLink)
      (usable : arpSenderUnusable senderLink s.address = false)
      (spa : be32 p d.sender_protocol.start = ok sender)
      (tpa : be32 p d.target_protocol.start = ok target)
      (senderGroup : Link.arp_group4 mem s sender = ok false)
      (targetGroup : Link.arp_group4 mem s target = ok false)
      (merge : Link.merge mem s sender senderLink now .No heard = ok (merged, s1))
      (heardAs : ArpHeard mem s p d senderLink sender target true heard)
      (add : ArpAdd mem s1 now sender senderLink heard merged s2)
      (answer : ArpAnswer mem s2 d senderLink sender target s3) :
      ArpRun s now p s3

/-! ## Reading the body -/


/-- The body's header test is `arpHeaderRefused`. -/
private theorem header_ite {α : Type} (hardware protocol : U16) (d : fictionet_proto_link.arp.Decoded)
    (x y : Result α) :
    (if ((((hardware != 1#u16) || (protocol != IPV4)) || (d.header.hardware_len != 6#u8)) ||
        (d.header.protocol_len != 4#u8)) = true then x else y) =
      (if arpHeaderRefused hardware protocol d = true then x else y) := rfl

/-- The body's sender test is `arpSenderUnusable`. -/
private theorem sender_ite {α : Type} (senderLink own : Std.Array U8 6#usize) (x y : Result α) :
    (do
      let i2 ← Array.index_usize senderLink 0#usize
      let i3 ← lift (i2 &&& 1#u8)
      let a := Array.repeat 6#usize 0#u8
      let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 senderLink a
      let b1 ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 senderLink own
      if ((i3 != 0#u8) || b) || b1 then x else y) =
      (if arpSenderUnusable senderLink own = true then x else y) := by
  have first : Array.index_usize senderLink 0#usize = ok senderLink.val[0]! := by
    have pos : 0 < senderLink.val.length := by rw [Array.property]; decide
    unfold Array.index_usize
    rw [Array.getElem?_Usize_eq, show (0#usize).val = 0 from rfl, List.getElem?_eq_getElem pos,
      getElem!_pos senderLink.val 0 pos]
  rw [first, Std.bind_ok]
  simp only [lift, Std.bind_ok, CodecMeaning.byte_array_eq_value]
  rfl

theorem arp_heard_eq (op : U16) (forUs sameAddress sameLink : Bool) :
    arp_heard op forUs sameAddress sameLink = ok (arpHeard op forUs sameAddress sameLink) := by
  unfold arp_heard arpHeard
  split_ifs <;> rfl

private theorem not_unusable {senderLink own : Std.Array U8 6#usize}
    (usable : arpSenderUnusable senderLink own = false) :
    ¬ arpSenderUnusable senderLink own = true := by
  rw [usable]
  exact Bool.false_ne_true

private theorem not_refused {hardware protocol : U16} {d : fictionet_proto_link.arp.Decoded}
    (accepted : arpHeaderRefused hardware protocol d = false) :
    ¬ arpHeaderRefused hardware protocol d = true := by
  rw [accepted]
  exact Bool.false_ne_true

private theorem add_of {s1 s2 : Link M A N O N6 R6 D6 Ow OU} {now : U64} {sender : U32}
    {senderLink : Std.Array U8 6#usize} {heard : Heard} {merged : Bool}
    (h : (if merged then ok s1 else do
      let (_, s3) ← Link.merge mem s1 sender senderLink now .Peer heard
      ok s3) = ok s2) :
    ArpAdd mem s1 now sender senderLink heard merged s2 := by
  cases merged with
  | true =>
    obtain rfl : s1 = s2 := by simpa using h
    exact .merged
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨held, s3⟩, learn, h⟩ := Library.bind_ok_inv h
    obtain rfl : s3 = s2 := by simpa using h
    exact .added learn

private theorem of_add {s1 s2 : Link M A N O N6 R6 D6 Ow OU} {now : U64} {sender : U32}
    {senderLink : Std.Array U8 6#usize} {heard : Heard} {merged : Bool}
    (h : ArpAdd mem s1 now sender senderLink heard merged s2) :
    (if merged then ok s1 else do
      let (_, s3) ← Link.merge mem s1 sender senderLink now .Peer heard
      ok s3) = ok s2 := by
  cases h with
  | merged => rfl
  | added learn =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Library.bind_eq_ok.mpr ⟨_, learn, rfl⟩

private theorem answer_of {s2 s3 : Link M A N O N6 R6 D6 Ow OU} {d : fictionet_proto_link.arp.Decoded}
    {senderLink : Std.Array U8 6#usize} {sender target : U32} {op : U16}
    (opcode : fictionet_pz.byteorder.U16.get d.header.operation = ok op)
    (h : (if op = 1#u16 then do
        let (_, s4) ← Link.owe mem s2 (Owed.Arp
          { operation := 2#u16, target_link := senderLink, target := sender, sender := target })
        ok s4
      else ok s2) = ok s3) :
    ArpAnswer mem s2 d senderLink sender target s3 := by
  by_cases request : op = 1#u16
  · rw [ite_eq_left request] at h
    subst request
    obtain ⟨⟨queued, s4⟩, owe, h⟩ := Library.bind_ok_inv h
    obtain rfl : s4 = s3 := by simpa using h
    exact .request opcode owe
  · rw [ite_eq_right request, ok.injEq] at h
    subst h
    exact .other opcode request

private theorem of_answer {s2 s3 : Link M A N O N6 R6 D6 Ow OU} {d : fictionet_proto_link.arp.Decoded}
    {senderLink : Std.Array U8 6#usize} {sender target : U32} {op : U16}
    (opcode : fictionet_pz.byteorder.U16.get d.header.operation = ok op)
    (h : ArpAnswer mem s2 d senderLink sender target s3) :
    (if op = 1#u16 then do
        let (_, s4) ← Link.owe mem s2 (Owed.Arp
          { operation := 2#u16, target_link := senderLink, target := sender, sender := target })
        ok s4
      else ok s2) = ok s3 := by
  cases h with
  | request isRequest owe =>
    rw [ite_eq_left (Result.ok_injective (opcode.symm.trans isRequest))]
    exact Library.bind_eq_ok.mpr ⟨_, owe, rfl⟩
  | other read notRequest =>
    rw [ite_eq_right (Result.ok_injective (opcode.symm.trans read) ▸ notRequest)]

private theorem arp_to_run (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (p : Slice U8)
    (s' : Link M A N O N6 R6 D6 Ow OU) (h : Link.arp mem s now p = ok s') :
    ArpRun mem s now p s' := by
  unfold Link.arp at h
  obtain ⟨r, decode, h⟩ := Library.bind_ok_inv h
  cases r with
  | Err e =>
    simp only [ok.injEq] at h
    subst h
    exact .undecoded decode
  | Ok d =>
    dsimp only at h
    obtain ⟨hardware, readHardware, h⟩ := Library.bind_ok_inv h
    obtain ⟨protocol, readProtocol, h⟩ := Library.bind_ok_inv h
    rw [header_ite] at h
    by_cases refused : arpHeaderRefused hardware protocol d = true
    · rw [ite_eq_left refused, ok.injEq] at h
      subst h
      exact .refused decode readHardware readProtocol refused
    have accepted : arpHeaderRefused hardware protocol d = false := by simpa using refused
    rw [ite_eq_right refused] at h
    by_cases unaddressed : s.addresses_len = 0#usize
    · rw [ite_eq_left unaddressed, ok.injEq] at h
      subst h
      exact .unaddressed decode readHardware readProtocol accepted unaddressed
    rw [ite_eq_right unaddressed] at h
    obtain ⟨senderLink, link, h⟩ := Library.bind_ok_inv h
    have header : ArpHeader s p d hardware protocol senderLink :=
      ⟨decode, readHardware, readProtocol, accepted, unaddressed, link⟩
    rw [sender_ite] at h
    by_cases unusable : arpSenderUnusable senderLink s.address = true
    · rw [ite_eq_left unusable, ok.injEq] at h
      subst h
      exact .badSender header unusable
    have usable : arpSenderUnusable senderLink s.address = false := by simpa using unusable
    rw [ite_eq_right unusable] at h
    obtain ⟨sender, spa, h⟩ := Library.bind_ok_inv h
    obtain ⟨target, tpa, h⟩ := Library.bind_ok_inv h
    obtain ⟨senderIsGroup, senderGroup, h⟩ := Library.bind_ok_inv h
    cases senderIsGroup with
    | true =>
      simp only [↓reduceIte, ok.injEq] at h
      subst h
      exact .groupSender header usable spa tpa senderGroup
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨targetIsGroup, targetGroup, h⟩ := Library.bind_ok_inv h
    cases targetIsGroup with
    | true =>
      simp only [↓reduceIte, ok.injEq] at h
      subst h
      exact .groupTarget header usable spa tpa senderGroup targetGroup
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨op, opcode, h⟩ := Library.bind_ok_inv h
    obtain ⟨isOurs, ours, h⟩ := Library.bind_ok_inv h
    obtain ⟨targetLink, tha, h⟩ := Library.bind_ok_inv h
    rw [CodecMeaning.byte_array_eq_value, Std.bind_ok, arp_heard_eq, Std.bind_ok] at h
    obtain ⟨⟨merged, s1⟩, merge, h⟩ := Library.bind_ok_inv h
    cases isOurs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      exact .elsewhere header usable spa tpa senderGroup targetGroup merge (.reads opcode ours tha)
    | true =>
    simp only [↓reduceIte] at h
    obtain ⟨s2, added, h⟩ := Library.bind_ok_inv h
    exact .toUs header usable spa tpa senderGroup targetGroup merge (.reads opcode ours tha) (add_of mem added)
      (answer_of mem opcode h)

private theorem run_to_arp (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (p : Slice U8)
    (s' : Link M A N O N6 R6 D6 Ow OU) (h : ArpRun mem s now p s') :
    Link.arp mem s now p = ok s' := by
  unfold Link.arp
  cases h with
  | undecoded decode =>
    rw [decode, Std.bind_ok]
  | badSender header unusable =>
    rw [header.decode, Std.bind_ok]
    dsimp only
    rw [header.readHardware, Std.bind_ok, header.readProtocol, Std.bind_ok,
      header_ite, ite_eq_right (not_refused header.accepted), ite_eq_right header.addressed, header.link, Std.bind_ok,
      sender_ite, ite_eq_left unusable]
  | refused decode readHardware readProtocol refused =>
    rw [decode, Std.bind_ok]
    dsimp only
    rw [readHardware, Std.bind_ok, readProtocol, Std.bind_ok, header_ite, ite_eq_left refused]
  | unaddressed decode readHardware readProtocol accepted unaddressed =>
    rw [decode, Std.bind_ok]
    dsimp only
    rw [readHardware, Std.bind_ok, readProtocol, Std.bind_ok,
      header_ite, ite_eq_right (not_refused accepted), ite_eq_left unaddressed]
  | groupSender header usable spa tpa senderGroup =>
    rw [header.decode, Std.bind_ok]
    dsimp only
    rw [header.readHardware, Std.bind_ok, header.readProtocol, Std.bind_ok,
      header_ite, ite_eq_right (not_refused header.accepted), ite_eq_right header.addressed, header.link, Std.bind_ok,
      sender_ite, ite_eq_right (not_unusable usable), spa, Std.bind_ok, tpa, Std.bind_ok, senderGroup, Std.bind_ok]
    rfl
  | groupTarget header usable spa tpa senderGroup targetGroup =>
    rw [header.decode, Std.bind_ok]
    dsimp only
    rw [header.readHardware, Std.bind_ok, header.readProtocol, Std.bind_ok,
      header_ite, ite_eq_right (not_refused header.accepted), ite_eq_right header.addressed, header.link, Std.bind_ok,
      sender_ite, ite_eq_right (not_unusable usable), spa, Std.bind_ok, tpa, Std.bind_ok, senderGroup, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [targetGroup, Std.bind_ok]
    rfl
  | elsewhere header usable spa tpa senderGroup targetGroup merge heardAs =>
    obtain @⟨op, targetLink, opcode, ours, tha⟩ := heardAs
    rw [header.decode, Std.bind_ok]
    dsimp only
    rw [header.readHardware, Std.bind_ok, header.readProtocol, Std.bind_ok,
      header_ite, ite_eq_right (not_refused header.accepted), ite_eq_right header.addressed, header.link, Std.bind_ok,
      sender_ite, ite_eq_right (not_unusable usable), spa, Std.bind_ok, tpa, Std.bind_ok, senderGroup, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [targetGroup, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [opcode, Std.bind_ok, ours, Std.bind_ok, tha, Std.bind_ok, CodecMeaning.byte_array_eq_value, Std.bind_ok,
      arp_heard_eq, Std.bind_ok]
    exact Library.bind_eq_ok.mpr ⟨_, merge, rfl⟩
  | toUs header usable spa tpa senderGroup targetGroup merge heardAs add answer =>
    obtain @⟨op, targetLink, opcode, ours, tha⟩ := heardAs
    rw [header.decode, Std.bind_ok]
    dsimp only
    rw [header.readHardware, Std.bind_ok, header.readProtocol, Std.bind_ok,
      header_ite, ite_eq_right (not_refused header.accepted), ite_eq_right header.addressed, header.link, Std.bind_ok,
      sender_ite, ite_eq_right (not_unusable usable), spa, Std.bind_ok, tpa, Std.bind_ok, senderGroup, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [targetGroup, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [opcode, Std.bind_ok, ours, Std.bind_ok, tha, Std.bind_ok, CodecMeaning.byte_array_eq_value, Std.bind_ok,
      arp_heard_eq, Std.bind_ok]
    exact Library.bind_eq_ok.mpr ⟨_, merge, Library.bind_eq_ok.mpr ⟨_, of_add mem add, of_answer mem opcode answer⟩⟩

theorem arp_effect (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (p : Slice U8)
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    Link.arp mem s now p = ok s' ↔ ArpRun mem s now p s' :=
  ⟨arp_to_run mem s now p s', run_to_arp mem s now p s'⟩

end LinkEffect
