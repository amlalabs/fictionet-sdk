import RouterAcceptance.Messages

/-! # Frames

A frame is a packet of the router with its link's header, or ARP or Neighbor Discovery of the port's own link.
Every octet of the latter is fixed by the port's addresses and the one thing that causes it: a next hop that a packet
waited for (`Question`), a new address of the port (`Test`), or a question that came in there (`Answer`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept

variable {R : Type} (v : View R)

/-- The hardware address of an Ethernet port. -/
def PortSet.Station (set : PortSet) (mac : Octets) : Prop :=
  set.device.medium = .Ethernet ∧ ∃ own : Array U8 6#usize, set.hardware = .Ethernet own ∧ mac = own.val

/-- An Ethernet header. -/
def ether (dst src : Octets) (type : Nat) : Octets := dst ++ src ++ Wire.beBytes 2 type

/-- The zeros a short Ethernet frame ends with, of `size` octets before them. -/
def padding (size : Nat) : Octets := List.replicate (60 - size) 0#u8

/-- The frame `f` that came in carries the packet `p` for the IP layer. One that went to many machines carries only a
packet for many (RFC 1812 section 5.3.4). -/
def View.Carries (set : PortSet) (f p : Octets) : Prop :=
  Whole p ∧ match set.device.medium with
    | .Ip => p <+: f
    | .Ethernet => pair f 12 = (if IsV4 p then 0x0800 else 0x86dd) ∧ p <+: f.drop 14 ∧
        (byte f 0 % 2 = 1 → Group (destination p) ∨ v.BroadcastAnywhere (destination p))

/-- The frame `f` takes the packet `out` to the next hop `a` on the port `p`. -/
def View.Frames (p : Nat) (a out f : Octets) : Prop :=
  ∃ set, v.At p set ∧
    ((set.device.medium = .Ip ∧ f = out) ∨
      ∃ me mac, set.Station me ∧ v.Reaches p a mac ∧
        f = ether mac me (if IsV4 out then 0x0800 else 0x86dd) ++ out ++ padding (14 + out.length))

/-! ## The link's own frames: only Ethernet has any -/

/-- `me` is the hardware address of the port `p`, an Ethernet one. -/
def View.Station (p : Nat) (me : Octets) : Prop := ∃ set, v.At p set ∧ set.Station me

/-- An option with the port's own hardware address. -/
def ownOption (type : Nat) (me : Octets) : Octets := [Wire.byte type, 1#u8] ++ me

/-- `f` is the frame of the port `p` with a Neighbor Discovery message from `src` to `dst`: of the type `type`, with the
flags `flags`, about `a` (RFC 4861 sections 4.3 and 4.4). -/
def View.Discovery (p : Nat) (me : Octets) (type flags : Nat) (a options src dst f : Octets) : Prop :=
  a.length = 16 ∧ src.length = 16 ∧ ∃ mac message, v.Reaches p dst mac ∧
    Icmp true type 0 (Wire.byte flags :: Wire.beBytes 3 0) (a ++ options) src dst message ∧
    f = ether mac me 0x86dd ++ header6 0 message.length 255 src dst ++ message ++ padding (54 + message.length)

/-- `f` asks who has the address `a`. For IPv6 Neighbor Solicitation, the source address must be a configured
unicast address of port `p` that has neither failed Duplicate Address Detection nor is still under test (RFC 4861
section 7.2.2, RFC 4862 section 5.4.2; anycast addresses are excluded from `v.own p`). -/
inductive View.Question (p : Nat) (me a : Octets) : Octets → Prop where
  | arp {own : Octets} (mine : own ∈ v.own p) (four : own.length = 4 ∧ a.length = 4) :
      View.Question p me a (ether broadcast me 0x0806 ++ arp 1 me own (Wire.beBytes 6 0) a ++ padding 42)
  | solicit {own dst f : Octets} (mine : own ∈ v.own p)
      (usable : (p, own) ∉ v.failed ∧ v.underTest p own = false)
      (dest : dst = a ∨ dst = solicitedNode a)
      (written : v.Discovery p me 135 0 a (ownOption 1 me) own dst f) : View.Question p me a f

/-- `f` asks whether another machine has the port's own address `a` (RFC 4862 section 5.4.2). It may carry a nonce (RFC
7527 section 4.1). -/
def View.Test (p : Nat) (me a f : Octets) : Prop :=
  a ∈ v.own p ∧ ∃ options, (options = [] ∨ ∃ nonce, nonce.length = 6 ∧ options = [14#u8, 1#u8] ++ nonce) ∧
    v.Discovery p me 135 0 a options (Wire.beBytes 16 0) (solicitedNode a) f

/-- The link of the port `p` answers for the address `a`: an own one, or the anycast address of its network. -/
def View.AnswersFor (p : Nat) (a : Octets) : Prop := ∃ own n, v.Has p own n ∧ (a = own ∨ AnycastOf own n a)

/-- `f` answers the frame `q`, a question about the address `a` of the port: to who asked, or to all machines when the
question does not say who. -/
inductive View.Answer (p : Nat) (me : Octets) : Octets → Octets → Prop where
  | arp {a tha tpa before rest pad : Octets} (mine : a ∈ v.own p) (four : a.length = 4 ∧ tpa.length = 4)
      (six : tha.length = 6 ∧ rest.length = 6) (ends : before.length = 12) :
      View.Answer p me (before ++ Wire.beBytes 2 0x0806 ++ arp 1 tha tpa rest a ++ pad)
        (ether tha me 0x0806 ++ arp 2 me a tha tpa ++ padding 42)
  | advertise {q a before icmp f : Octets} {flags : Nat} (mine : v.AnswersFor p a) (asks : Carries6 q before icmp)
      (about : byte icmp 0 = 135 ∧ part icmp 8 16 = a)
      (written : v.Discovery p me 136 (flags * 32) a (ownOption 2 me) a
        (if part before 8 16 = Wire.beBytes 16 0 then [0xff#u8, 2#u8] ++ List.replicate 13 0#u8 ++ [1#u8]
          else part before 8 16) f) :
      View.Answer p me q f

end RouterAccept
