import Library
import FictionetLayerLink

/-! # `Link::client`, the one place proofs read it

`client` takes the data of a decoded frame addressed to this station. A
multicast IPv4 frame this link sent is dropped (`sent_here`, RFC 1112
7.3). A frame of a type IP does not take is dropped, after the link reads
it as ARP when it is one (`arp_frame`). An IPv6 packet is dropped while
IPv6 is disabled, and otherwise first read by Neighbor Discovery
(`discovery`), which may keep it. Every other IP packet goes up as it came,
the link unchanged.

`client_effect` states a run as `ClientRun`. It is the only proof that
unfolds `Link.client`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- What `client` answers, with the link after it. -/
abbrev ClientOut (M A N O N6 R6 D6 Ow OU : Type) :=
  fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
    fictionet_interface_frames.Device ×
  Link M A N O N6 R6 D6 Ow OU

/-- The effect relation of `client`. -/
inductive ClientRun (s : Link M A N O N6 R6 D6 Ow OU) (src : Std.Array U8 6#usize) (kind : U16)
    (cast : fictionet_interface_packets.LinkCast) (data : Slice U8) :
    ClientOut M A N O N6 R6 D6 Ow OU → Prop
  /-- A multicast IPv4 frame this link sent: dropped. -/
  | sentHere (sent : Link.sent_here mem s src kind cast = ok true) :
      ClientRun s src kind cast data (.Done, s)
  /-- An ARP frame: read, then dropped. -/
  | arp {s' : Link M A N O N6 R6 D6 Ow OU}
      (sent : Link.sent_here mem s src kind cast = ok false)
      (input : input_of kind cast data = ok none) (isArp : kind = ARP)
      (frame : Link.arp_frame mem s data = ok s') :
      ClientRun s src kind cast data (.Done, s')
  /-- A frame of another type: dropped. -/
  | other (sent : Link.sent_here mem s src kind cast = ok false)
      (input : input_of kind cast data = ok none) (notArp : kind ≠ ARP) :
      ClientRun s src kind cast data (.Done, s)
  /-- An IPv6 packet while IPv6 is disabled: dropped. -/
  | disabled {i : fictionet_interface_packets.IpInput (Slice U8)}
      (sent : Link.sent_here mem s src kind cast = ok false)
      (input : input_of kind cast data = ok (some i)) (v6 : kind = IPV6)
      (off : Link.ipv6_disabled mem s = ok true) :
      ClientRun s src kind cast data (.Done, s)
  /-- An IPv6 packet Neighbor Discovery keeps. -/
  | discovered {i : fictionet_interface_packets.IpInput (Slice U8)} {s' : Link M A N O N6 R6 D6 Ow OU}
      (sent : Link.sent_here mem s src kind cast = ok false)
      (input : input_of kind cast data = ok (some i)) (v6 : kind = IPV6)
      (on : Link.ipv6_disabled mem s = ok false)
      (kept : discovery.Link.discovery mem s s.now src data = ok (true, s')) :
      ClientRun s src kind cast data (.Done, s')
  /-- An IPv6 packet Neighbor Discovery passes: up. -/
  | upV6 {i : fictionet_interface_packets.IpInput (Slice U8)} {s' : Link M A N O N6 R6 D6 Ow OU}
      (sent : Link.sent_here mem s src kind cast = ok false)
      (input : input_of kind cast data = ok (some i)) (v6 : kind = IPV6)
      (on : Link.ipv6_disabled mem s = ok false)
      (passed : discovery.Link.discovery mem s s.now src data = ok (false, s')) :
      ClientRun s src kind cast data (.Up (.Packet i), s')
  /-- Any other IP packet: up, the link unchanged. -/
  | up {i : fictionet_interface_packets.IpInput (Slice U8)}
      (sent : Link.sent_here mem s src kind cast = ok false)
      (input : input_of kind cast data = ok (some i)) (notV6 : kind ≠ IPV6) :
      ClientRun s src kind cast data (.Up (.Packet i), s)

theorem client_of_run {s : Link M A N O N6 R6 D6 Ow OU} {src : Std.Array U8 6#usize} {kind : U16}
    {cast : fictionet_interface_packets.LinkCast} {data : Slice U8}
    {r : ClientOut M A N O N6 R6 D6 Ow OU}
    (run : ClientRun mem s src kind cast data r) :
    Link.client mem s src kind cast data = ok r := by
  unfold Link.client
  cases run with
  | sentHere sent =>
    rw [sent, Std.bind_ok]
    rfl
  | arp sent input isArp frame =>
    rw [sent, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [input, Std.bind_ok]
    simp only [isArp, ↓reduceIte]
    rw [frame, Std.bind_ok]
  | other sent input notArp =>
    rw [sent, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [input, Std.bind_ok]
    simp only [notArp, ↓reduceIte]
  | disabled sent input v6 off =>
    rw [sent, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [input, Std.bind_ok]
    simp only [v6, ↓reduceIte]
    rw [off, Std.bind_ok]
    rfl
  | discovered sent input v6 on kept =>
    rw [sent, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [input, Std.bind_ok]
    simp only [v6, ↓reduceIte]
    rw [on, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [kept, Std.bind_ok]
    rfl
  | upV6 sent input v6 on passed =>
    rw [sent, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [input, Std.bind_ok]
    simp only [v6, ↓reduceIte]
    rw [on, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [passed, Std.bind_ok]
    rfl
  | up sent input notV6 =>
    rw [sent, Std.bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [input, Std.bind_ok]
    simp only [notV6, ↓reduceIte]

theorem client_to_run {s : Link M A N O N6 R6 D6 Ow OU} {src : Std.Array U8 6#usize} {kind : U16}
    {cast : fictionet_interface_packets.LinkCast} {data : Slice U8}
    {r : ClientOut M A N O N6 R6 D6 Ow OU}
    (h : Link.client mem s src kind cast data = ok r) :
    ClientRun mem s src kind cast data r := by
  have h' := h
  unfold Link.client at h'
  obtain ⟨b, sent, h'⟩ := Library.bind_ok_inv h'
  cases b with
  | true =>
    rw [client_of_run mem (.sentHere sent)] at h
    cases Result.ok_injective h
    exact .sentHere sent
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h'
    obtain ⟨o, input, h'⟩ := Library.bind_ok_inv h'
    cases o with
    | none =>
      by_cases isArp : kind = ARP
      · simp only [isArp, ↓reduceIte] at h'
        obtain ⟨s', frame, -⟩ := Library.bind_ok_inv h'
        rw [client_of_run mem (.arp sent input isArp frame)] at h
        cases Result.ok_injective h
        exact .arp sent input isArp frame
      · rw [client_of_run mem (.other sent input isArp)] at h
        cases Result.ok_injective h
        exact .other sent input isArp
    | some i =>
      by_cases v6 : kind = IPV6
      · simp only [v6, ↓reduceIte] at h'
        obtain ⟨b1, dis, h'⟩ := Library.bind_ok_inv h'
        cases b1 with
        | true =>
          rw [client_of_run mem (.disabled sent input v6 dis)] at h
          cases Result.ok_injective h
          exact .disabled sent input v6 dis
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h'
          obtain ⟨⟨b2, s'⟩, disc, -⟩ := Library.bind_ok_inv h'
          cases b2 with
          | true =>
            rw [client_of_run mem (.discovered sent input v6 dis disc)] at h
            cases Result.ok_injective h
            exact .discovered sent input v6 dis disc
          | false =>
            rw [client_of_run mem (.upV6 sent input v6 dis disc)] at h
            cases Result.ok_injective h
            exact .upV6 sent input v6 dis disc
      · rw [client_of_run mem (.up sent input v6)] at h
        cases Result.ok_injective h
        exact .up sent input v6

theorem client_effect (s : Link M A N O N6 R6 D6 Ow OU) (src : Std.Array U8 6#usize) (kind : U16)
    (cast : fictionet_interface_packets.LinkCast) (data : Slice U8) (r : ClientOut M A N O N6 R6 D6 Ow OU) :
    Link.client mem s src kind cast data = ok r ↔ ClientRun mem s src kind cast data r :=
  ⟨client_to_run mem, client_of_run mem⟩

end LinkEffect
