import IpLayer.Lemmas.V6.Reasm.Turns6
import IpLayer.Lemmas.ExpireKey
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Lemmas.V6.Reasm.V6HeldData

/-! The arrival and reassembly facts returned by the IPv6 gather proof. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- An IPv6 fragment taken in (`frag6`), and what becomes of it (`Settles6`). -/
structure FragTaken6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (at_f : Usize) (field : Nat) (q : Whole.State)
    (a : fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tableOk : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop)
    (heldOk : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Whole.State → Prop) : Prop where
  clock : s'.host.now.val = t
  next : ∃ q1, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.frag6 t (wire p.val) (cast != .Unicast) at_f.val field) q1 ∧
      Settles6 mem c e4 e6 g4 g6 t tableOk heldOk q q1 a s'

/-- What the arrival of an IPv6 fragment does from the state `s`, `q` that remains once the reassembly of its
key past its deadline has ended (see `FragBody` for IPv4): a drop is `recv6` with no output, or `dropFull6` at a
full table, which moves the clock. -/
abbrev FragBody6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (t : Nat) (eff : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (at_f : Usize) (field : Nat)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (a : fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tableOk : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop :=
      ReasmV6Inv (hostOf c e4 e6 g4 g6))
    (heldOk : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Whole.State → Prop :=
      fun state log => Nonempty (V6HeldData mem c e4 e6 g4 g6 state log)) : Prop :=
  (a = .Done ∧ s' = s ∧
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) (cast != .Unicast) .none) q) ∨
  (a = .Done ∧ s' = { s with host := { s.host with now := eff } } ∧ eff.val = t ∧ IpInv mem c e4 e6 g4 g6 s' q ∧
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropFull6 t (wire p.val) (cast != .Unicast)) q) ∨
  FragTaken6 mem c e4 e6 g4 g6 t cast p at_f field q a s' tableOk heldOk

/-- Changing only retained certificates preserves the same source events,
returned state and completed or held disposition. -/
theorem FragBody6.map
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {t : Nat} {eff : U64} {cast : fictionet_interface_packets.LinkCast}
    {p : Slice U8} {at_f : Usize} {field : Nat}
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    {a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken}
    {before after : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop}
    {heldBefore heldAfter : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Whole.State → Prop}
    (tableMap : ∀ qr, before qr → after qr)
    (heldMap : ∀ state log, heldBefore state log → heldAfter state log)
    (body : FragBody6 mem c e4 e6 g4 g6 t eff cast p at_f field s q a s' before heldBefore) :
    FragBody6 mem c e4 e6 g4 g6 t eff cast p at_f field s q a s' after heldAfter := by
  rcases body with drop | full | taken
  · exact Or.inl drop
  · exact Or.inr (Or.inl full)
  · obtain ⟨q1, step, settled⟩ := taken.next
    exact Or.inr (Or.inr ⟨taken.clock, q1, step, settled.map tableMap heldMap⟩)

/-- An IPv6 fragment's arrival from `s`, `q`: the expiry `pre` logged ahead of it, the state `s1`, `q0`
it leaves, and what the fragment then does (`FragBody6`). -/
structure GatherArrival6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (tableOk : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop)
    (heldOk : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Whole.State → Prop)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q0 : Whole.State) (pre : List Whole.Ev) : Prop where
  pre_ok : IpLayerExpire.ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  table : tableOk q0.reasm
  sent4_eq : q0.sent4 = q.sent4
  body : FragBody6 mem c e4 e6 g4 g6 t (if now > s.host.now then now else s.host.now) cast p at_f h.field.val
    s1 q0 a s' tableOk heldOk

/-- What `v6.gather` gives for an IPv6 fragment: the arrival `a`, the state `s'`,
and the expiry logged ahead of it with the state it leaves (carried invariant). -/
structure V6GatherCarriedPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (live : Prop) (now : U64) (t : Nat)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  gather_ok : v6.gather mem s now cast p h at_f = ok (a, s')
  arrival : ∃ s1 q0 pre, GatherArrival6 mem c e4 e6 g4 g6 s q now t cast p h at_f a s'
        (ReasmV6Carried (hostOf c e4 e6 g4 g6) live)
        (V6HeldCarried mem c e4 e6 g4 g6 live) s1 q0 pre

/-- `V6GatherCarriedPost` holds for every fragment that comes to a host with fewer than `n` reassemblies. -/
def GathersBelow
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (live : Prop) (n : Nat) : Prop :=
  ∀ (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State), q.reasm.length < n → IpInv mem c e4 e6 g4 g6 s q →
    ReasmV6Carried (hostOf c e4 e6 g4 g6) live q.reasm → (∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) →
    ∀ (now : U64) (t : Nat), t = max now.val s.host.now.val → t < U64.max →
    ∀ (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize),
      fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h) →
      h.tail = .Fragment at_f → 40 ≤ p.length → v6Version (wire p.val) = 6 →
      Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val) → h.source.val = v6Src (wire p.val) →
      h.destination.val = v6Dst (wire p.val) →
      ∃ a s', V6GatherCarriedPost mem c e4 e6 g4 g6 s q live now t cast p h at_f a s'

end IpLayerV6
