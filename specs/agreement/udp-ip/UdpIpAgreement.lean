import UdpEngineSpec
import IpEngineSpec
import IpDelivered
import ProtoBridge

/-!
# UDP at the IP boundary: the UDP face of the IP/transport seam

Spec-done check 3 ("interface agreement with the neighboring layers") for
the boundary between the IP engine spec (`IpSpec`) and the UDP engine spec
(`UdpSpec`). Unit A3 of the full-stack plan
(`crm/ideas/full-stack-proof-plan-fable-20261119.md`, "UDP at the IP
boundary"). It takes the place of
`engines/udp/verification/UdpIpBoundary.lean`.

The seam (`engines/ip-transport`, machine `IpTransport`) stands between IP
and UDP. This file holds what its UDP face does to each item, as spec
functions, and what those functions mean against the two specs. The seam's
machine (unit A1, `specs/agreement/tcp-ip/TcpIpAgreement.lean`) is built on
these functions, so this file does not import it. The theorems over the
seam's state (the handle rule, the sends, `Free`) are in
`specs/agreement/udp-ip-seam/UdpIpSeam.lean`.

1. **Datagrams up** (`datagramOf`). `passed`: the datagram UDP takes is the
   delivery IP gave, octet for octet, with IP's reportable and broadcast
   decisions. `passed_carries`: it is of a size UDP takes.
2. **What IP guarantees.** `ip_gave`, `ip_queued`, `given_gave`: every
   delivery IP holds or gives up, in every state it reaches by
   `IpSpec.Admitted` steps, carries the specific destination of RFC 1122
   3.2.1.3 for its header's destination.
3. **The view** (`View`, `view_exists`). `view_below`: the view built from
   IP's configuration meets what UDP assumes of IP's fixed facts
   (`UdpSpec.IpBelow`). `view_source`, `view_sizes`: its answers are the
   answers IP gives to `sourceFor` and `maxSizes`.
4. **ICMP errors up** (`errorOf`). `icmp_decoded`: every field UDP takes is
   read from the control octets and the quoted header IP gave, and the error
   meets `UdpSpec.IcmpFromIp`.
5. **Fit upward** (`IpGives`, `upOf`, `UdpTakes`). `passed_fromIp`,
   `taken_fromIp`, `up_fit`, `up_fit_trace`: what IP guarantees of an output
   is, through the face, what UDP assumes of an input.
6. **Sends down** (`ipSend`). `sent`: the payload is an encoding the UDP
   protocol spec allows, checksummed over the addresses the request gives
   IP. `sendable4_of`, `sendable6_of`: the tests of IP's that UDP and the
   view settle. `refused_causes`, `refused_causes6`: the causes left for a
   refusal.
7. **Port Unreachable down.** `unreachable4_unicast`, `unreachable6_any`:
   IP takes the report without the link metadata the delivery does not
   carry.
8. **The mismatches** between the two specs as they stand (`Mismatch`).
-/

namespace UdpIpAgreement

open FictionetSpec.Ip (byteAt)
open IpSpec (Config Machine)

/-- IP's delivery, as both specs name it. -/
abbrev Delivery := StackBoundary.IpDelivery

/-! ## Octets and addresses -/

def octet (b : UInt8) : UdpSpec.Octet := ⟨b.toNat, b.toNat_lt_size⟩

theorem toU_octet (b : UInt8) : UdpSpec.toU (octet b) = b := by
  cases b
  rfl

theorem octet_toU (o : UdpSpec.Octet) : octet (UdpSpec.toU o) = o := Fin.ext rfl

theorem map_toU_octet (l : List UInt8) : (l.map octet).map UdpSpec.toU = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, toU_octet, ih]

theorem map_octet_toU (l : List UdpSpec.Octet) : (l.map UdpSpec.toU).map octet = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, octet_toU, ih]

/-- A UDP address as the octets IP carries. -/
def bytesOf (a : UdpSpec.Address) : List UInt8 := a.octets.map UdpSpec.toU

/-- RFC 791 3.1 and RFC 8200 3: an address IP read, as UDP's address of the
datagram's family. IPv4 addresses are 4 octets, IPv6 16; any other width is
no address. Nothing is padded or cut. -/
def address (ipv6 : Bool) (bytes : List UInt8) : Option UdpSpec.Address :=
  if ipv6 then
    if h : (bytes.map octet).length = 16 then some (.v6 (bytes.map octet) h) else none
  else
    if h : (bytes.map octet).length = 4 then some (.v4 (bytes.map octet) h) else none

/-- A converted address has the octets IP read and the datagram's family. -/
theorem address_bytes {v : Bool} {b : List UInt8} {a : UdpSpec.Address}
    (h : address v b = some a) : bytesOf a = b ∧ a.isV4 = !v := by
  unfold address at h
  cases v
  · rw [ite_eq_right Bool.false_ne_true] at h
    split at h
    · cases h
      exact ⟨map_toU_octet b, rfl⟩
    · cases h
  · rw [ite_eq_left rfl] at h
    split at h
    · cases h
      exact ⟨map_toU_octet b, rfl⟩
    · cases h

/-- Every address of its family's width converts. -/
theorem address_some (v : Bool) (b : List UInt8) (h : b.length = if v then 16 else 4) :
    ∃ a, address v b = some a := by
  cases v
  · have h4 : (b.map octet).length = 4 := by simpa using h
    exact ⟨.v4 (b.map octet) h4, by unfold address; simp [h4]⟩
  · have h16 : (b.map octet).length = 16 := by simpa using h
    exact ⟨.v6 (b.map octet) h16, by unfold address; simp [h16]⟩

/-! ## Datagrams up -/

/-- RFC 1122 3.2.1.6: the received TOS octet, read from the header IP
passes up; RFC 8200 3: the Traffic Class is the low four bits of octet 0 and
the high four of octet 1. -/
def tos (d : Delivery) : UdpSpec.Octet :=
  ⟨(if d.ipv6 then byteAt d.header 0 % 16 * 16 + byteAt d.header 1 / 16
    else byteAt d.header 1) % 256, Nat.mod_lt _ (by decide)⟩

/-- RFC 1122 4.1.3.2: the IP options as received, opaque: what follows the
fixed header in the header IP passes up. -/
def options (d : Delivery) : List UdpSpec.Octet :=
  (d.header.drop (if d.ipv6 then 40 else 20)).map octet

/-- The specific destination UDP is given. IPv4: IP's (RFC 1122 3.2.1.3).
IPv6: the received destination (RFC 8200 8.1 computes the checksum over it,
and `UdpSpec.FromIp` asks for it), whatever address IP names for a multicast
destination (`Mismatch.specDest6_not_destination`). -/
def specific (d : Delivery) : Option (List UInt8) :=
  if d.ipv6 then some d.destination else d.specDest

def specificOf (d : Delivery) : Option UdpSpec.Address :=
  match specific d with
  | some sb => address d.ipv6 sb
  | none => none

/-- A delivery to UDP as the datagram UDP takes. UDP reads the UDP header
and verifies the checksum itself (`UdpSpec.validate`), so the octets are not
decoded here. `directedBroadcast` is IP's own test of the destination
(`IpSpec.broadcastTo4`). A delivery that is not UDP's, has an address of
the wrong width, has no specific destination, or carries more than the 65535
octets UDP takes of IP (`UdpSpec.ipOctets`: an IPv6 jumbogram, RFC 2675,
which `UdpSpec` leaves out) gives nothing. -/
def datagramOf (cfg : Config) (d : Delivery) : Option UdpSpec.Datagram :=
  if d.protocol = 17 ∧ d.payload.length ≤ UdpSpec.ipOctets ∧
      d.header.length ≤ UdpSpec.ipOctets then
    match address d.ipv6 d.source, address d.ipv6 d.destination, specificOf d with
    | some source, some destination, some spec =>
      some ⟨source, destination, spec, d.payload.map octet, options d, tos d, d.reportable,
        !d.ipv6 && IpSpec.broadcastTo4 cfg d.destination⟩
    | _, _, _ => none
  else none

theorem datagramOf_eq {cfg : Config} {d : Delivery} {p : UdpSpec.Datagram}
    (h : datagramOf cfg d = some p) :
    d.protocol = 17 ∧ address d.ipv6 d.source = some p.source ∧
    address d.ipv6 d.destination = some p.destination ∧
    (∃ sb, specific d = some sb ∧ address d.ipv6 sb = some p.specificDestination) ∧
    p.bytes = d.payload.map octet ∧ p.options = options d ∧ p.tos = tos d ∧
    p.replyAllowed = d.reportable ∧
    p.directedBroadcast = (!d.ipv6 && IpSpec.broadcastTo4 cfg d.destination) := by
  unfold datagramOf at h
  split at h
  · rename_i udp
    split at h
    · rename_i source destination spec hs hd hp
      cases h
      refine ⟨udp.1, hs, hd, ?_, rfl, rfl, rfl, rfl, rfl⟩
      unfold specificOf at hp
      split at hp
      · rename_i sb e
        exact ⟨sb, e, hp⟩
      · cases hp
    · cases h
  · cases h

/-- `passed`: the datagram UDP takes is the delivery IP gave. Its addresses
are the octets IP read, of the delivery's family; its octets are the
delivery's payload, octet for octet; its options are the header's; and
`replyAllowed` and `directedBroadcast` are IP's reportable and broadcast
decisions. -/
theorem passed {cfg : Config} {d : Delivery} {p : UdpSpec.Datagram}
    (h : datagramOf cfg d = some p) :
    d.protocol = 17 ∧
    bytesOf p.source = d.source ∧ bytesOf p.destination = d.destination ∧
    some (bytesOf p.specificDestination) = specific d ∧
    p.source.isV4 = !d.ipv6 ∧ p.destination.isV4 = !d.ipv6 ∧
    p.specificDestination.isV4 = !d.ipv6 ∧
    p.bytes.map UdpSpec.toU = d.payload ∧
    p.options.map UdpSpec.toU = d.header.drop (if d.ipv6 then 40 else 20) ∧
    p.tos = tos d ∧ p.replyAllowed = d.reportable ∧
    p.directedBroadcast = (!d.ipv6 && IpSpec.broadcastTo4 cfg d.destination) := by
  obtain ⟨udp, hs, hd, ⟨sb, he, hp⟩, hb, ho, ht, hr, hc⟩ := datagramOf_eq h
  refine ⟨udp, (address_bytes hs).1, (address_bytes hd).1, ?_, (address_bytes hs).2,
    (address_bytes hd).2, (address_bytes hp).2, ?_, ?_, ht, hr, hc⟩
  · rw [he, (address_bytes hp).1]
  · rw [hb]
    exact map_toU_octet _
  · rw [ho]
    exact map_toU_octet _

theorem datagramOf_sized {cfg : Config} {d : Delivery} {p : UdpSpec.Datagram}
    (h : datagramOf cfg d = some p) :
    d.payload.length ≤ UdpSpec.ipOctets ∧ d.header.length ≤ UdpSpec.ipOctets := by
  unfold datagramOf at h
  split at h
  · rename_i c
    exact c.2
  · cases h

/-- A datagram the seam passes is one UDP takes: its octets and options are
within what IP carries in 16-bit length fields (`UdpSpec.Action.Carries`
`UdpSpec.ipOctets`, the inputs `UdpSpec.Obligations.takesIp` covers). -/
theorem passed_carries {cfg : Config} {d : Delivery} {p : UdpSpec.Datagram}
    (h : datagramOf cfg d = some p) :
    (UdpSpec.Action.ipStep (some (.datagram p))).Carries UdpSpec.ipOctets := by
  obtain ⟨-, -, -, -, hb, ho, -, -, -⟩ := datagramOf_eq h
  have sized := datagramOf_sized h
  show p.bytes.length ≤ UdpSpec.ipOctets ∧ p.options.length ≤ UdpSpec.ipOctets
  rw [hb, ho]
  unfold options
  simp only [List.length_map, List.length_drop]
  exact ⟨sized.1, Nat.le_trans (Nat.sub_le _ _) sized.2⟩

/-- Every delivery to UDP with addresses of its family's width and a
specific destination becomes a datagram. -/
theorem datagramOf_some (cfg : Config) (d : Delivery) (udp : d.protocol = 17)
    (sized : d.payload.length ≤ UdpSpec.ipOctets ∧ d.header.length ≤ UdpSpec.ipOctets)
    (src : d.source.length = if d.ipv6 then 16 else 4)
    (dst : d.destination.length = if d.ipv6 then 16 else 4)
    (spec : ∃ sb, specific d = some sb ∧ sb.length = if d.ipv6 then 16 else 4) :
    ∃ p, datagramOf cfg d = some p := by
  obtain ⟨a, hs⟩ := address_some d.ipv6 d.source src
  obtain ⟨b, hd⟩ := address_some d.ipv6 d.destination dst
  obtain ⟨sb, he, wide⟩ := spec
  obtain ⟨c, hp⟩ := address_some d.ipv6 sb wide
  have hsp : specificOf d = some c := by
    unfold specificOf
    rw [he]
    exact hp
  exact ⟨⟨a, b, c, d.payload.map octet, options d, tos d, d.reportable,
    !d.ipv6 && IpSpec.broadcastTo4 cfg d.destination⟩,
    by unfold datagramOf; rw [ite_eq_left ⟨udp, sized⟩, hs, hd, hsp]⟩

/-! ## What IP has decided of a delivery it holds -/

/-- RFC 1122 3.2.1.3: IP chose the delivery's specific destination by its
rule for the header's destination (`IpSpec.SpecDest`). -/
def Gave (cfg : Config) (d : Delivery) : Prop :=
  IpSpec.SpecDest cfg d.ipv6 d.destination d.specDest

/-- Every delivery IP holds outstanding is one it gave by its rules. -/
def Outstanding (cfg : Config) (s : Machine) : Prop := ∀ d ∈ s.delivered, Gave cfg d

theorem slice_take_append (h X : List UInt8) (hl : 20 ≤ h.length) :
    ((h.take 20 ++ X).drop 16).take 4 = (h.drop 16).take 4 := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop, List.getElem?_append, List.length_take]
  by_cases hi : i < 4
  · have : 16 + i < min 20 h.length := by omega
    simp [hi, this]
    omega
  · simp [hi]

theorem stampArea_nil (now : Nat) (me : Option (List UInt8)) (fresh : Bool) (fuel : Nat) :
    IpSpec.stampArea now me fresh fuel [] = [] := by
  cases fuel <;> rfl

/-- RFC 1122 3.2.1.8(e): stamping a Timestamp option leaves the header's
destination as received. -/
theorem destination4_stamp (now : Nat) (me : Option (List UInt8)) (h : List UInt8) :
    IpSpec.destination4 (IpSpec.stampHeader4 now me h) = IpSpec.destination4 h := by
  unfold IpSpec.destination4 IpSpec.stampHeader4 FictionetSpec.Ip.slice
  by_cases hl : 20 ≤ h.length
  · exact slice_take_append h _ hl
  · have short : h.drop 20 = [] := List.drop_eq_nil_of_le (by omega)
    have full : h.take 20 = h := List.take_of_length_le (by omega)
    rw [short, stampArea_nil, List.append_nil, full]

theorem dispatch4_gave {cfg h payload fragmented reportable invoking} {s s' : Machine}
    (d : IpSpec.Dispatch4 cfg h payload fragmented reportable invoking s s')
    (held : Outstanding cfg s) : Outstanding cfg s' := by
  cases d with
  | upper spec _ _ chosen =>
    intro x mem
    simp only [IpSpec.deliver_delivered, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact held x old
    · show IpSpec.SpecDest cfg false (IpSpec.destination4 (IpSpec.stampHeader4 _ _ _)) _
      rw [destination4_stamp]
      exact chosen
  | _ =>
    intro x mem
    first
      | exact held x mem
      | exact held x (by simpa using mem)

theorem dispatch6_gave {cfg p limit protocol position fragmented linkGroup} {s s' : Machine}
    (d : IpSpec.Dispatch6 cfg p limit protocol position fragmented linkGroup s s')
    (held : Outstanding cfg s) : Outstanding cfg s' := by
  cases d with
  | upper spec _ chosen =>
    intro x mem
    simp only [IpSpec.deliver_delivered, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact held x old
    · exact chosen
  | _ =>
    intro x mem
    exact held x mem

theorem receive4_gave {cfg : Config} {s s' : Machine} {p : List UInt8}
    {b : StackBoundary.LinkCast} (h : IpSpec.Receive4 cfg s p b s') (held : Outstanding cfg s) :
    Outstanding cfg s' := by
  cases h with
  | whole s1 _ _ _ _ _ _ _ flush dispatch =>
    rcases flush with e | ⟨_, e⟩ <;> subst e
    · exact dispatch4_gave dispatch held
    · exact dispatch4_gave dispatch (fun x mem => held x (by simpa using mem))
  | finish =>
    rename_i dispatch
    exact dispatch4_gave dispatch (fun x mem => held x (by simpa using mem))
  | _ =>
    intro x mem
    first
      | exact held x mem
      | exact held x (by simpa using mem)

theorem receive6_gave {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (h : IpSpec.Receive6 cfg s p limit nh position field first lm fragmented s')
    (held : Outstanding cfg s) : Outstanding cfg s' := by
  induction h with
  | upper => rename_i dispatch; exact dispatch6_gave dispatch held
  | atomic => rename_i ih; exact ih held
  | finish => rename_i ih; exact ih (fun x mem => held x (by simpa using mem))
  | _ =>
    intro x mem
    first
      | exact held x mem
      | exact held x (by simpa using mem)

theorem transition_gave {cfg : Config} {s s' : Machine} {m : IpSpec.Message}
    (h : IpSpec.Transition cfg s m s') (held : Outstanding cfg s) : Outstanding cfg s' := by
  cases h with
  | packet4 =>
    rename_i receive handled
    intro x mem
    rw [IpSpec.icmpDrain_delivered handled] at mem
    exact receive4_gave receive held x mem
  | packet6 =>
    rename_i receive handled
    intro x mem
    rw [IpSpec.icmpDrain_delivered handled] at mem
    exact receive6_gave receive held x mem
  | tick =>
    rename_i handled
    intro x mem
    rw [IpSpec.icmpDrain_delivered handled] at mem
    exact held x mem
  | portUnreachable4 | portUnreachable6 =>
    rename_i handled
    intro x mem
    rw [IpSpec.icmpDrain_delivered handled] at mem
    simp only [IpSpec.report_delivered, IpSpec.Machine.forgetDelivery] at mem
    exact held x (List.mem_of_mem_eraseIdx mem)
  | releaseDelivery =>
    intro x mem
    simp only [IpSpec.Machine.forgetDelivery] at mem
    exact held x (List.mem_of_mem_eraseIdx mem)
  | _ =>
    intro x mem
    exact held x mem

/-- `ip_gave`: IP starts holding no delivery, and every step it admits keeps
`Outstanding`: each delivery it holds for the transport carries the specific
destination RFC 1122 3.2.1.3 names for its header's destination. -/
theorem start_gave (cfg : Config) (now : Nat) : Outstanding cfg (IpSpec.Interface.start cfg now) := by
  intro d mem
  cases mem

theorem ip_gave {cfg : Config} {s s' : Machine} {m : IpSpec.Message}
    (h : IpSpec.Admitted cfg s m s') (held : Outstanding cfg s) : Outstanding cfg s' := by
  cases h with
  | accept action => exact transition_gave action held
  | congested => exact held

/-! ### What IP gives up -/

/-- Every delivery waiting in IP's upward queue is one it gave by its
rules. -/
def Queued (cfg : Config) (s : Machine) : Prop :=
  ∀ d, IpSpec.Output.deliver d ∈ s.received → Gave cfg d

/-- A step puts in IP's upward queue only deliveries it gave by its rules. -/
def Adds (cfg : Config) (s s' : Machine) : Prop :=
  ∀ d, IpSpec.Output.deliver d ∈ s'.received →
    IpSpec.Output.deliver d ∈ s.received ∨ Gave cfg d

theorem adds_same {cfg : Config} {s s' : Machine} (h : s'.received = s.received) :
    Adds cfg s s' := fun _ mem => .inl (h ▸ mem)

theorem adds_trans {cfg : Config} {s s1 s2 : Machine} (a : Adds cfg s s1) (b : Adds cfg s1 s2) :
    Adds cfg s s2 := fun d mem => (b d mem).elim (a d) .inr

theorem adds_append {cfg : Config} {s s' : Machine} (out : List IpSpec.Output)
    (h : s'.received = s.received ++ out) (other : ∀ d, IpSpec.Output.deliver d ∉ out) :
    Adds cfg s s' := by
  intro d mem
  rw [h] at mem
  rcases List.mem_append.mp mem with m | m
  · exact .inl m
  · exact absurd m (other d)

theorem no_delivery_map {α : Type} (f : α → IpSpec.Output) (xs : List α)
    (h : ∀ x d, f x ≠ .deliver d) : ∀ d, IpSpec.Output.deliver d ∉ xs.map f := by
  intro d mem
  obtain ⟨x, -, e⟩ := List.mem_map.mp mem
  exact h x d e

theorem no_delivery_filterMap {α : Type} (f : α → Option IpSpec.Output) (xs : List α)
    (h : ∀ x d, f x ≠ some (.deliver d)) : ∀ d, IpSpec.Output.deliver d ∉ xs.filterMap f := by
  intro d mem
  obtain ⟨x, -, e⟩ := List.mem_filterMap.mp mem
  exact h x d e

theorem report_received (s : Machine) (a : Bool) (r : IpSpec.Report) :
    (s.report a r).received = s.received := by
  unfold IpSpec.Machine.report
  split <;> rfl

theorem reportReceived_output (cfg : Config) (s : Machine) (c : IpSpec.Control) (d : Delivery) :
    IpSpec.Output.deliver d ∉ (IpSpec.reportReceived cfg s c).output := by
  intro mem
  unfold IpSpec.reportReceived at mem
  dsimp only at mem
  split at mem
  · cases mem
  · rcases List.mem_append.mp mem with m | m
    · exact no_delivery_map _ _ (fun _ _ h => by cases h) d m
    · split at m
      · cases m
      · have e := List.mem_singleton.mp m
        cases e

theorem icmpAction_output {cfg : Config} {s : Machine} {c : IpSpec.Control}
    {e : IpSpec.IcmpEffect} (a : IpSpec.IcmpAction cfg s c e) (d : Delivery)
    (mem : IpSpec.Output.deliver d ∈ e.output) : IpSpec.Output.deliver d ∈ s.received := by
  cases a with
  | error4 => exact absurd mem (reportReceived_output cfg s c d)
  | error6 => exact absurd mem (reportReceived_output cfg s c d)
  | redirect4 =>
    have m := List.mem_of_mem_drop mem
    rcases List.mem_append.mp m with m | m
    · exact m
    · exact absurd m (no_delivery_map _ _ (fun _ _ h => by cases h) d)
  | _ => simp at mem

theorem errorAction_output {cfg : Config} {s : Machine} {r : IpSpec.Report}
    {e : IpSpec.IcmpEffect} (a : IpSpec.ErrorAction cfg s r e) : e.output = [] := by
  cases a <;> rfl

theorem icmpDrain_adds {cfg : Config} {s after : Machine} (h : IpSpec.IcmpDrain cfg s after) :
    Adds cfg s after := by
  induction h with
  | done => exact fun _ mem => .inl mem
  | control s after c rest effect head action drain ih =>
    refine adds_trans (fun d mem => ?_) ih
    have mem' : IpSpec.Output.deliver d ∈ s.received ++ effect.output := mem
    rcases List.mem_append.mp mem' with m | m
    · exact .inl m
    · exact .inl (icmpAction_output action d m)
  | error s after r rest effect head action drain ih =>
    refine adds_trans (fun d mem => ?_) ih
    have mem' : IpSpec.Output.deliver d ∈ s.received ++ effect.output := mem
    rw [errorAction_output action, List.append_nil] at mem'
    exact .inl mem'

theorem dispatch4_adds {cfg h payload fragmented reportable invoking} {s s' : Machine}
    (d : IpSpec.Dispatch4 cfg h payload fragmented reportable invoking s s') : Adds cfg s s' := by
  cases d with
  | upper spec _ _ chosen =>
    intro x mem
    have mem' : IpSpec.Output.deliver x ∈ s.received ++ [.deliver (IpSpec.delivery4
        (IpSpec.stampHeader4 s.now spec h) payload invoking reportable spec)] := mem
    rcases List.mem_append.mp mem' with m | m
    · exact .inl m
    · have e := List.mem_singleton.mp m
      cases e
      right
      show IpSpec.SpecDest cfg false (IpSpec.destination4 (IpSpec.stampHeader4 _ _ _)) _
      rw [destination4_stamp]
      exact chosen
  | ipsec => exact adds_append _ rfl (fun _ m => nomatch List.mem_singleton.mp m)
  | _ =>
    first
      | exact adds_same rfl
      | exact adds_same (report_received _ _ _)

theorem dispatch6_adds {cfg p limit protocol position fragmented linkGroup} {s s' : Machine}
    (d : IpSpec.Dispatch6 cfg p limit protocol position fragmented linkGroup s s') :
    Adds cfg s s' := by
  cases d with
  | upper spec _ chosen =>
    intro x mem
    have mem' : IpSpec.Output.deliver x ∈ s.received ++ [.deliver (IpSpec.delivery6 cfg p limit
        protocol position linkGroup spec)] := mem
    rcases List.mem_append.mp mem' with m | m
    · exact .inl m
    · have e := List.mem_singleton.mp m
      cases e
      exact .inr chosen
  | ipsec => exact adds_append _ rfl (fun _ m => nomatch List.mem_singleton.mp m)
  | neighbor => exact adds_append _ rfl (fun _ m => nomatch List.mem_singleton.mp m)
  | _ => exact adds_same rfl

theorem receive4_adds {cfg : Config} {s s' : Machine} {p : List UInt8}
    {b : StackBoundary.LinkCast} (h : IpSpec.Receive4 cfg s p b s') : Adds cfg s s' := by
  cases h with
  | whole s1 _ _ _ _ _ _ _ flush dispatch =>
    rcases flush with e | ⟨_, e⟩ <;> subst e
    · exact dispatch4_adds dispatch
    · refine adds_trans ?_ (dispatch4_adds dispatch)
      exact adds_same rfl
  | finish =>
    rename_i dispatch
    refine adds_trans ?_ (dispatch4_adds dispatch)
    exact adds_same rfl
  | _ =>
    first
      | exact adds_same rfl
      | exact adds_same (report_received _ _ _)

theorem receive6_adds {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (h : IpSpec.Receive6 cfg s p limit nh position field first lm fragmented s') :
    Adds cfg s s' := by
  induction h with
  | upper => rename_i dispatch; exact dispatch6_adds dispatch
  | atomic => rename_i ih; exact ih
  | finish =>
    rename_i ih
    refine adds_trans ?_ ih
    exact adds_same rfl
  | _ =>
    first
      | exact adds_same rfl
      | exact adds_same (report_received _ _ _)

theorem transition_adds {cfg : Config} {s s' : Machine} {m : IpSpec.Message}
    (h : IpSpec.Transition cfg s m s') : Adds cfg s s' := by
  cases h with
  | packet4 =>
    rename_i receive handled
    exact adds_trans (receive4_adds receive) (icmpDrain_adds handled)
  | packet6 =>
    rename_i receive handled
    exact adds_trans (receive6_adds receive) (icmpDrain_adds handled)
  | tick =>
    rename_i handled
    refine adds_trans ?_ (icmpDrain_adds handled)
    exact adds_append _ rfl (no_delivery_map _ _ (fun _ _ h => by cases h))
  | portUnreachable4 | portUnreachable6 =>
    rename_i handled
    refine adds_trans ?_ (icmpDrain_adds handled)
    exact adds_same (report_received _ _ _)
  | maxSizes =>
    intro d mem
    left
    rcases List.mem_append.mp mem with m | m
    · exact m
    · exfalso
      have e := List.mem_singleton.mp m
      unfold IpSpec.maxSizes at e
      split at e <;> cases e
  | adviseNegative | linkFailureCurrent =>
    exact adds_append _ rfl
      (no_delivery_filterMap _ _ (fun _ _ h => by split at h <;> cases h))
  | redirect =>
    exact adds_append _ rfl (no_delivery_map _ _ (fun _ _ h => by cases h))
  | receive =>
    rename_i head
    intro d mem
    left
    rw [head]
    exact List.mem_cons_of_mem _ mem
  | _ =>
    first
      | exact adds_same rfl
      | exact adds_append _ rfl (fun _ m => nomatch List.mem_singleton.mp m)

theorem start_queued (cfg : Config) (now : Nat) : Queued cfg (IpSpec.Interface.start cfg now) := by
  intro d mem
  cases mem

/-- `ip_queued`: every step IP admits keeps `Queued`. -/
theorem ip_queued {cfg : Config} {s s' : Machine} {m : IpSpec.Message}
    (h : IpSpec.Admitted cfg s m s') (queued : Queued cfg s) : Queued cfg s' := by
  cases h with
  | accept action => exact fun d mem => (transition_adds action d mem).elim (queued d) id
  | congested => exact queued

/-- `given_gave`: what IP guarantees upward of a delivery. Every delivery
the layer above takes from IP (`IpSpec.Interface.ProducesUpper`) is one IP
gave by its rules: its specific destination is the one RFC 1122 3.2.1.3
names for its header's destination. -/
theorem given_gave {cfg : Config} {before after : Machine} {d : Delivery}
    (queued : Queued cfg before)
    (h : IpSpec.Interface.ProducesUpper before (.deliver d) after) : Gave cfg d := by
  obtain ⟨rest, head, -⟩ := h
  exact queued d (by rw [head]; exact List.mem_cons.mpr (.inl rfl))

/-! ## The view -/

/-- The view of IP that UDP reads (`UdpSpec.State.addresses` and
`UdpSpec.IpServices`; the Rust `endpoints::Ip`), built from IP's
configuration.
* `own`: the host's addresses are IP's own (`Config.local4`, `Config.own6`).
* `source`, `family`: GET_SRCADDR answers a source IP may choose for the
  remote's family (`IpSpec.SourceChoice`).
* `sizes`: GET_MAXSIZES answers what IP answers while it holds no Path MTU
  estimate for the path. The view is fixed and UDP has no Path MTU input,
  so it cannot follow an estimate (`Mismatch.estimate_sets_sizes`). -/
structure View (cfg : Config) (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) :
    Prop where
  own : ∀ a : UdpSpec.Address, a ∈ addresses ↔
    (if a.isV4 then cfg.local4 (bytesOf a) else cfg.own6 (bytesOf a)) = true
  source : ∀ remote tos,
    IpSpec.SourceChoice cfg (!remote.isV4) ((ip.source remote tos).map bytesOf)
  family : ∀ remote tos a, ip.source remote tos = some a → a.isV4 = remote.isV4
  sizes : ∀ (s : Machine) l r t, s.knownMtu (!r.isV4) (bytesOf l) (bytesOf r) t.val = none →
    IpSpec.maxSizes cfg s (bytesOf l) (bytesOf r) t.val (!r.isV4) =
      .sizes (ip.maxSizes l r t).1 (ip.maxSizes l r t).2

theorem four_cases {α : Type} (o : List α) (h : o.length = 4) : ∃ a b c d, o = [a, b, c, d] := by
  rcases o with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · exact ⟨a, b, c, d, rfl⟩
  · simp only [List.length_cons] at h
    omega

theorem toU_eq_255 (x : UdpSpec.Octet) : UdpSpec.toU x = 255 ↔ x.val = 255 := by
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    exact this
  · intro h
    have : x = ⟨255, by decide⟩ := Fin.ext h
    subst this
    rfl

/-- UDP's test of an IPv4 group or limited-broadcast destination is IP's
(RFC 1122 3.2.1.3: Class D, and 255.255.255.255). -/
theorem group4 (o : List UdpSpec.Octet) (four : o.length = 4) :
    UdpSpec.groupDestination (.v4 o four) =
      (IpSpec.multicast4 (bytesOf (.v4 o four)) || IpSpec.limited4 (bytesOf (.v4 o four))) := by
  obtain ⟨a, b, c, d, rfl⟩ := four_cases o four
  have hx : byteAt (bytesOf (.v4 [a, b, c, d] four)) 0 = a.val := rfl
  have hb : bytesOf (.v4 [a, b, c, d] four) =
      [UdpSpec.toU a, UdpSpec.toU b, UdpSpec.toU c, UdpSpec.toU d] := rfl
  rw [Bool.eq_iff_iff]
  unfold IpSpec.multicast4 IpSpec.limited4 UdpSpec.groupDestination
  rw [hx, hb]
  simp only [List.head?_cons, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.cons.injEq, and_true, toU_eq_255]
  omega

theorem group_v4 (a : UdpSpec.Address) (v4 : a.isV4 = true) :
    UdpSpec.groupDestination a =
      (IpSpec.multicast4 (bytesOf a) || IpSpec.limited4 (bytesOf a)) := by
  cases a with
  | v4 o four => exact group4 o four
  | v6 o sixteen => simp [UdpSpec.Address.isV4] at v4

theorem limited4_byte {b : List UInt8} (h : IpSpec.limited4 b = true) : byteAt b 0 = 255 := by
  unfold IpSpec.limited4 at h
  have e : b = [255, 255, 255, 255] := eq_of_beq h
  subst e
  rfl

/-- `view_agrees`, the fixed facts: the view built from a valid IP
configuration meets what UDP assumes of IP (`UdpSpec.IpBelow`). Its
addresses are unicast (RFC 1122 3.2.1.3; `Config.Valid.local4`, `own6`),
and every source it answers is one of them, of the remote's family (RFC
1122 4.1.3.6). -/
theorem view_below {cfg : Config} {addresses : List UdpSpec.Address} {ip : UdpSpec.IpServices}
    (valid : cfg.Valid) (v : View cfg addresses ip) : UdpSpec.IpBelow addresses ip where
  unicast := by
    intro a mem
    have own := (v.own a).mp mem
    cases a with
    | v4 o four =>
      have l := valid.local4 (bytesOf (.v4 o four)) own
      rw [group4 o four]
      cases hm : IpSpec.multicast4 (bytesOf (.v4 o four)) with
      | true =>
        unfold IpSpec.multicast4 at hm
        have e := eq_of_beq hm
        omega
      | false =>
        cases hl : IpSpec.limited4 (bytesOf (.v4 o four)) with
        | true =>
          have e := limited4_byte hl
          omega
        | false => rfl
    | v6 o sixteen =>
      have l := valid.own6 (bytesOf (.v6 o sixteen)) own
      cases o with
      | nil => cases sixteen
      | cons x xs =>
        have hx : byteAt (bytesOf (.v6 (x :: xs) sixteen)) 0 = x.val := rfl
        have ne : x.val ≠ 255 := by rw [← hx]; exact l.2.1
        show (x.val == 255) = false
        exact beq_false_of_ne ne
  sourceSound := by
    intro remote tos a h
    have c := v.source remote tos
    rw [h] at c
    have c : IpSpec.Assignable cfg (!remote.isV4) (bytesOf a) := c
    have fam := v.family remote tos a h
    refine ⟨(v.own a).mpr ?_, ?_⟩
    · rw [fam]
      unfold IpSpec.Assignable at c
      cases hr : remote.isV4 with
      | true =>
        rw [hr] at c
        exact c.2.1
      | false =>
        rw [hr] at c
        exact c.2.1
    · unfold UdpSpec.sameFamily
      rw [fam]
      exact beq_self_eq_true _

/-- `view_agrees`, GET_SRCADDR: what the view answers is an answer IP gives
to the same question (`IpSpec.Transition.sourceFor`), in every state. -/
theorem view_source {cfg : Config} {addresses : List UdpSpec.Address} {ip : UdpSpec.IpServices}
    (v : View cfg addresses ip) (s : Machine) (remote : UdpSpec.Address) (tos : UdpSpec.Octet) :
    IpSpec.Transition cfg s (.sourceFor (bytesOf remote) tos.val (!remote.isV4))
      (s.emit (.source ((ip.source remote tos).map bytesOf))) :=
  .sourceFor s _ _ _ _ (v.source remote tos)

/-- `view_agrees`, GET_MAXSIZES: what the view answers is the answer IP
gives (`IpSpec.Transition.maxSizes`) in every state that holds no Path MTU
estimate for the path. -/
theorem view_sizes {cfg : Config} {addresses : List UdpSpec.Address} {ip : UdpSpec.IpServices}
    (v : View cfg addresses ip) (s : Machine) (l r : UdpSpec.Address) (t : UdpSpec.Octet)
    (unknown : s.knownMtu (!r.isV4) (bytesOf l) (bytesOf r) t.val = none) :
    IpSpec.Transition cfg s (.maxSizes (bytesOf l) (bytesOf r) t.val (!r.isV4))
      (s.emit (.sizes (ip.maxSizes l r t).1 (ip.maxSizes l r t).2)) := by
  rw [← v.sizes s l r t unknown]
  exact .maxSizes s _ _ _ _

/-! ### Every configuration has a view -/

/-- Every list of a given length over a list of symbols. -/
def allLists {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => xs.flatMap (fun x => (allLists xs n).map (x :: ·))

theorem mem_allLists {α : Type} (xs : List α) (full : ∀ x, x ∈ xs) (n : Nat) :
    ∀ l : List α, l.length = n → l ∈ allLists xs n := by
  induction n with
  | zero =>
    intro l h
    cases l with
    | nil => exact List.mem_singleton.mpr rfl
    | cons x l => cases h
  | succ n ih =>
    intro l h
    cases l with
    | nil => cases h
    | cons x l =>
      simp only [allLists, List.mem_flatMap, List.mem_map]
      exact ⟨x, full x, l, ih l (Nat.succ.inj h), rfl⟩

/-- The addresses are finitely many. -/
theorem all_addresses : ∃ all : List UdpSpec.Address, ∀ a, a ∈ all := by
  refine ⟨(allLists (List.finRange 256) 4).filterMap
      (fun o => if h : o.length = 4 then some (UdpSpec.Address.v4 o h) else none) ++
    (allLists (List.finRange 256) 16).filterMap
      (fun o => if h : o.length = 16 then some (UdpSpec.Address.v6 o h) else none), ?_⟩
  intro a
  cases a with
  | v4 o four =>
    apply List.mem_append_left
    rw [List.mem_filterMap]
    exact ⟨o, mem_allLists _ List.mem_finRange 4 o four, by simp [four]⟩
  | v6 o sixteen =>
    apply List.mem_append_right
    rw [List.mem_filterMap]
    exact ⟨o, mem_allLists _ List.mem_finRange 16 o sixteen, by simp [sixteen]⟩

/-- A source IP may choose has its family's width, so it is an address of
that family. -/
theorem assignable_family {cfg : Config} {v : Bool} {a : UdpSpec.Address}
    (h : IpSpec.Assignable cfg v (bytesOf a)) : a.isV4 = !v := by
  unfold IpSpec.Assignable at h
  cases a with
  | v4 o four =>
    have len : (bytesOf (.v4 o four)).length = 4 := by
      simpa [bytesOf, UdpSpec.Address.octets] using four
    cases v with
    | false => rfl
    | true =>
      simp only [↓reduceIte] at h
      omega
  | v6 o sixteen =>
    have len : (bytesOf (.v6 o sixteen)).length = 16 := by
      simpa [bytesOf, UdpSpec.Address.octets] using sixteen
    cases v with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      omega

open Classical in
/-- A GET_SRCADDR answer for a remote: some source IP may choose for the
remote's family, when there is one. -/
noncomputable def viewSource (cfg : Config) (remote : UdpSpec.Address) : Option UdpSpec.Address :=
  if h : ∃ a : UdpSpec.Address, IpSpec.Assignable cfg (!remote.isV4) (bytesOf a) then
    some (Classical.choose h)
  else none

theorem viewSource_choice (cfg : Config) (remote : UdpSpec.Address) :
    IpSpec.SourceChoice cfg (!remote.isV4) ((viewSource cfg remote).map bytesOf) := by
  unfold viewSource
  split
  · rename_i h
    exact Classical.choose_spec h
  · rename_i h
    intro b hb
    have len : b.length = if (!remote.isV4) = true then 16 else 4 := by
      have hb' := hb
      unfold IpSpec.Assignable at hb'
      cases hv : (!remote.isV4) with
      | true =>
        rw [hv] at hb'
        exact hb'.1
      | false =>
        rw [hv] at hb'
        exact hb'.1
    obtain ⟨a, ha⟩ := address_some (!remote.isV4) b len
    apply h
    exact ⟨a, by rw [(address_bytes ha).1]; exact hb⟩

def sizesOf : IpSpec.Output → Nat × Nat
  | .sizes receive send => (receive, send)
  | _ => (0, 0)

theorem maxSizes_sizes (cfg : Config) (s : Machine) (l r : List UInt8) (t : Nat) (v : Bool) :
    IpSpec.maxSizes cfg s l r t v =
      .sizes (sizesOf (IpSpec.maxSizes cfg s l r t v)).1
        (sizesOf (IpSpec.maxSizes cfg s l r t v)).2 := by
  unfold IpSpec.maxSizes
  split <;> rfl

/-- While IP holds no Path MTU estimate for a path, its GET_MAXSIZES answer
is the one it gives at the start: it depends on the configuration alone. -/
theorem maxSizes_unknown (cfg : Config) (s : Machine) (l r : List UInt8) (t : Nat) (v : Bool)
    (h : s.knownMtu v l r t = none) :
    IpSpec.maxSizes cfg s l r t v =
      IpSpec.maxSizes cfg (IpSpec.Interface.start cfg 0) l r t v := by
  cases v with
  | true =>
    have h0 : s.knownMtu true l r 0 = none := h
    have e : IpSpec.emtuS6 cfg s l r =
        IpSpec.emtuS6 cfg (IpSpec.Interface.start cfg 0) l r := by
      unfold IpSpec.emtuS6
      rw [h0]
      rfl
    unfold IpSpec.maxSizes
    simp only [↓reduceIte, e]
  | false =>
    have e : IpSpec.emtuS4 cfg s l r t =
        IpSpec.emtuS4 cfg (IpSpec.Interface.start cfg 0) l r t := by
      unfold IpSpec.emtuS4
      rw [h]
      rfl
    unfold IpSpec.maxSizes
    simp only [Bool.false_eq_true, ↓reduceIte, e]

/-- `view_exists`: every IP configuration has a view, so nothing proved
under `View` is empty. Its addresses are IP's own, its source is a source
IP may choose, and its sizes are IP's answer at the start. -/
theorem view_exists (cfg : Config) : ∃ addresses ip, View cfg addresses ip := by
  obtain ⟨all, complete⟩ := all_addresses
  refine ⟨all.filter (fun a => if a.isV4 then cfg.local4 (bytesOf a) else cfg.own6 (bytesOf a)),
    ⟨fun remote _ => viewSource cfg remote, fun l r t => sizesOf (IpSpec.maxSizes cfg
      (IpSpec.Interface.start cfg 0) (bytesOf l) (bytesOf r) t.val (!r.isV4))⟩, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [List.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨complete a, h⟩⟩
  · intro remote tos
    exact viewSource_choice cfg remote
  · intro remote tos a h
    have h' : viewSource cfg remote = some a := h
    have c := viewSource_choice cfg remote
    rw [h'] at c
    have c' : IpSpec.Assignable cfg (!remote.isV4) (bytesOf a) := c
    rw [assignable_family c', Bool.not_not]
  · intro s l r t unknown
    rw [maxSizes_unknown cfg s _ _ _ _ unknown]
    exact maxSizes_sizes cfg _ _ _ _ _

/-! ## Fit upward, for datagrams -/

/-- `passed_fromIp`: a delivery IP gave by its rules (`Gave`; every
outstanding delivery, by `ip_gave`) becomes a datagram that meets what UDP
assumes of IP (`UdpSpec.FromIp`, RFC 1122 3.2.1.3): to an IPv4 broadcast or
multicast destination, its specific destination is one of the host's IPv4
addresses; otherwise it is the header's destination. -/
theorem passed_fromIp {cfg : Config} {addresses : List UdpSpec.Address}
    {ip : UdpSpec.IpServices} {d : Delivery} {p : UdpSpec.Datagram}
    (v : View cfg addresses ip) (gave : Gave cfg d) (h : datagramOf cfg d = some p) :
    UdpSpec.FromIp addresses p := by
  obtain ⟨-, -, hd, ⟨sb, he, hp⟩, -, -, -, -, hc⟩ := datagramOf_eq h
  have dv := (address_bytes hd).2
  have db := (address_bytes hd).1
  have sv := (address_bytes hp).2
  have sbytes := (address_bytes hp).1
  unfold UdpSpec.FromIp
  cases v6 : d.ipv6 with
  | true =>
    split
    · rename_i c
      rw [dv, v6] at c
      simp at c
    · unfold specific at he
      rw [v6] at he
      simp only [↓reduceIte, Option.some.injEq] at he
      subst he
      exact Option.some.inj (hp.symm.trans hd)
  | false =>
    rw [v6] at dv sv
    have dv' : p.destination.isV4 = true := dv
    have sv' : p.specificDestination.isV4 = true := sv
    have gave' : IpSpec.SpecDest cfg false d.destination d.specDest := by
      have g := gave
      unfold Gave at g
      rw [v6] at g
      exact g
    unfold specific at he
    rw [v6] at he
    simp only [Bool.false_eq_true, ↓reduceIte] at he
    rw [he] at gave'
    unfold IpSpec.SpecDest at gave'
    simp only [Bool.false_eq_true, ↓reduceIte] at gave'
    by_cases hg : (IpSpec.broadcastTo4 cfg d.destination || IpSpec.multicast4 d.destination) = true
    · simp only [hg, ↓reduceIte] at gave'
      have loc : cfg.local4 sb = true := gave'.1 sb rfl
      split
      · refine ⟨(v.own _).mpr ?_, sv'⟩
        rw [sv']
        simp only [↓reduceIte]
        rw [sbytes]
        exact loc
      · rename_i c
        exfalso
        apply c
        rw [dv', group_v4 _ dv', hc, v6, db]
        revert hg
        unfold IpSpec.broadcastTo4
        generalize IpSpec.multicast4 d.destination = m
        generalize IpSpec.limited4 d.destination = l
        generalize IpSpec.zero4 d.destination = z
        generalize cfg.broadcast4 d.destination = b
        cases m <;> cases l <;> cases z <;> cases b <;> simp
    · simp only [hg] at gave'
      have e : sb = d.destination := Option.some.inj gave'
      split
      · rename_i c
        exfalso
        apply hg
        rw [dv', group_v4 _ dv', hc, v6, db] at c
        revert c
        unfold IpSpec.broadcastTo4
        generalize IpSpec.multicast4 d.destination = m
        generalize IpSpec.limited4 d.destination = l
        generalize IpSpec.zero4 d.destination = z
        generalize cfg.broadcast4 d.destination = b
        cases m <;> cases l <;> cases z <;> cases b <;> simp
      · rw [e] at hp
        exact Option.some.inj (hp.symm.trans hd)

/-- Fit upward, IP to UDP through the seam, for datagrams: every delivery the
seam takes from IP (`IpSpec.Interface.ProducesUpper`), in any state IP
reaches (`ip_queued`), becomes a datagram that meets what UDP assumes of IP
(`UdpSpec.FromIp`). -/
theorem taken_fromIp {cfg : Config} {addresses : List UdpSpec.Address}
    {ip : UdpSpec.IpServices} {before after : Machine} {d : Delivery} {p : UdpSpec.Datagram}
    (v : View cfg addresses ip) (queued : Queued cfg before)
    (taken : IpSpec.Interface.ProducesUpper before (.deliver d) after)
    (h : datagramOf cfg d = some p) : UdpSpec.FromIp addresses p :=
  passed_fromIp v (given_gave queued taken) h

/-! ## Port Unreachable down -/

/-- RFC 1122 4.1.3.1: IP takes the Port Unreachable report for an IPv4
delivery without the link metadata of the original receive, which the
delivery does not carry. A report IP takes with the link cast the datagram
arrived with, it takes with `unicast`: the cast is read only by
`IpSpec.Addressed4`, which asks least of a unicast frame, and whether an
error may be sent was decided at receive (`reportable`). -/
theorem unreachable4_unicast {cfg : Config} {s after : Machine} {p : List UInt8}
    {b : StackBoundary.LinkCast} (h : IpSpec.Transition cfg s (.portUnreachable4 p b) after) :
    IpSpec.Transition cfg s (.portUnreachable4 p .unicast) after := by
  cases h with
  | portUnreachable4 _ _ _ d i valid context handled =>
    exact .portUnreachable4 s after p .unicast d i
      ⟨valid.1, valid.2.1, valid.2.2.1, fun c => nomatch c⟩ context handled

/-- The IPv6 report does not read its link flag at all. -/
theorem unreachable6_any {cfg : Config} {s after : Machine} {p : List UInt8} {lm : Bool}
    (h : IpSpec.Transition cfg s (.portUnreachable6 p lm) after) (lm' : Bool) :
    IpSpec.Transition cfg s (.portUnreachable6 p lm') after := by
  cases h
  rename_i d i valid context handled
  exact .portUnreachable6 s after p lm' d i valid context handled

/-! ## ICMP errors up -/

/-- The octet at a position (0 past the end, as `byteAt` reads it). -/
def octetAt (b : List UInt8) (i : Nat) : UdpSpec.Octet := octet (b.getD i 0)

theorem octetAt_val (b : List UInt8) (i : Nat) : (octetAt b i).val = byteAt b i := by
  unfold octetAt octet FictionetSpec.Ip.byteAt
  rw [List.getD_eq_getElem?_getD]
  cases b[i]? <;> rfl

/-- The source of the datagram an ICMP error quotes, read from the quoted
Internet header (RFC 792; RFC 4443 2.4(c)). -/
def quotedSource (e : StackBoundary.TransportError IpSpec.IcmpMessage) : List UInt8 :=
  if e.control.ipv6 then IpSpec.source6 e.originalHeader else IpSpec.source4 e.originalHeader

def quotedDestination (e : StackBoundary.TransportError IpSpec.IcmpMessage) : List UInt8 :=
  if e.control.ipv6 then IpSpec.destination6 e.originalHeader
  else IpSpec.destination4 e.originalHeader

/-- RFC 1122 3.4 RECV_ICMP and 4.1.3.3: an ICMP error IP hands up for UDP,
as UDP takes it. The ICMP type, code and the four octets after the checksum
are read from the control octets (RFC 792; RFC 4443 2.1); the message's own
source, destination and options from its IP fields; the original datagram's
source and destination from the quoted Internet header. UDP reads the ports
itself. IP does not test that the quoted datagram is one this host sent
(`IpSpec.reportReceived` matches a quote against its history only for
Packet Too Big), and UDP assumes it (`UdpSpec.IcmpFromIp`), so an error
whose quoted source is not one of the host's addresses is not UDP's and
gives nothing. So does one that is not about UDP, or whose addresses are
not of the message's family's width, or that carries more than the 65535 octets
UDP takes of IP (`UdpSpec.ipOctets`; an IPv6 jumbogram). -/
def errorOf (addresses : List UdpSpec.Address)
    (e : StackBoundary.TransportError IpSpec.IcmpMessage) : Option UdpSpec.IcmpError :=
  if e.protocol = 17 ∧ e.control.header.length ≤ UdpSpec.ipOctets ∧
      e.originalHeader.length ≤ UdpSpec.ipOctets ∧ e.quoted.length ≤ UdpSpec.ipOctets then
    match address e.control.ipv6 e.control.source,
      address e.control.ipv6 e.control.destination,
      address e.control.ipv6 (quotedSource e), address e.control.ipv6 (quotedDestination e) with
    | some sender, some destination, some localAddress, some remote =>
      if localAddress ∈ addresses then
        some { sender, destination
               options := (e.control.header.drop (if e.control.ipv6 then 40 else 20)).map octet
               type := octetAt e.control.bytes 0, code := octetAt e.control.bytes 1
               rest := [octetAt e.control.bytes 4, octetAt e.control.bytes 5,
                 octetAt e.control.bytes 6, octetAt e.control.bytes 7]
               rest_four := rfl
               originalHeader := e.originalHeader.map octet, localAddress, remote
               quoted := e.quoted.map octet }
      else none
    | _, _, _, _ => none
  else none

/-- `icmp_decoded`: every field of the error UDP takes is read from what IP
gave: the message's addresses and options, the ICMP type, code and rest, the
quoted header and every quoted octet; the original source and destination
are the quoted header's. The error meets what UDP assumes of IP
(`UdpSpec.IcmpFromIp`): it is about a datagram from one of the host's
addresses, to a destination of the same family. -/
theorem icmp_decoded {addresses : List UdpSpec.Address}
    {e : StackBoundary.TransportError IpSpec.IcmpMessage} {u : UdpSpec.IcmpError}
    (h : errorOf addresses e = some u) :
    e.protocol = 17 ∧
    bytesOf u.sender = e.control.source ∧ bytesOf u.destination = e.control.destination ∧
    u.options.map UdpSpec.toU = e.control.header.drop (if e.control.ipv6 then 40 else 20) ∧
    u.type.val = byteAt e.control.bytes 0 ∧ u.code.val = byteAt e.control.bytes 1 ∧
    u.rest.map Fin.val = [byteAt e.control.bytes 4, byteAt e.control.bytes 5,
      byteAt e.control.bytes 6, byteAt e.control.bytes 7] ∧
    u.originalHeader.map UdpSpec.toU = e.originalHeader ∧
    bytesOf u.localAddress = quotedSource e ∧ bytesOf u.remote = quotedDestination e ∧
    u.quoted.map UdpSpec.toU = e.quoted ∧
    UdpSpec.IcmpFromIp addresses u := by
  unfold errorOf at h
  split at h
  · rename_i udp
    split at h
    · rename_i sender destination localAddress remote hs hd hl hr
      have fam : UdpSpec.sameFamily localAddress remote = true := by
        unfold UdpSpec.sameFamily
        rw [(address_bytes hl).2, (address_bytes hr).2]
        exact beq_self_eq_true _
      split at h
      · rename_i mem
        cases h
        refine ⟨udp.1, (address_bytes hs).1, (address_bytes hd).1, map_toU_octet _,
          octetAt_val _ _, octetAt_val _ _, ?_, map_toU_octet _, (address_bytes hl).1,
          (address_bytes hr).1, map_toU_octet _, mem, fam⟩
        show [(octetAt e.control.bytes 4).val, (octetAt e.control.bytes 5).val,
          (octetAt e.control.bytes 6).val, (octetAt e.control.bytes 7).val] = _
        simp only [octetAt_val]
      · cases h
    · cases h
  · cases h

/-- An error the seam passes is one UDP takes (`UdpSpec.Action.Carries`
`UdpSpec.ipOctets`). -/
theorem icmp_carries {addresses : List UdpSpec.Address}
    {e : StackBoundary.TransportError IpSpec.IcmpMessage} {u : UdpSpec.IcmpError}
    (h : errorOf addresses e = some u) :
    (UdpSpec.Action.ipStep (some (.icmp u))).Carries UdpSpec.ipOctets := by
  unfold errorOf at h
  split at h
  · rename_i c
    split at h
    · split at h
      · cases h
        show ((e.control.header.drop _).map octet).length ≤ UdpSpec.ipOctets ∧
          (e.originalHeader.map octet).length ≤ UdpSpec.ipOctets ∧
          (e.quoted.map octet).length ≤ UdpSpec.ipOctets
        simp only [List.length_map, List.length_drop]
        exact ⟨Nat.le_trans (Nat.sub_le _ _) c.2.1, c.2.2.1, c.2.2.2⟩
      · cases h
    · cases h
  · cases h

/-! ## Fit upward, item by item

The three predicates the upward fit goes through, and the fit itself. IP
guarantees `IpGives` of everything it gives up (`ip_queued`, `given_gave`).
The seam gives UDP `upOf` of it. UDP assumes `UdpTakes` of everything it
takes. The trace forms over `Machines.Spec` are these, for every item. -/

/-- What IP guarantees of an output it gives up, and the seam assumes: a
delivery carries the specific destination IP names by its rule. -/
def IpGives (cfg : Config) (o : IpSpec.Output) : Prop :=
  ∀ d, o = .deliver d → Gave cfg d

/-- What the UDP face gives UDP for one IP output: the datagram of a delivery
to UDP, the error of an ICMP error about UDP, nothing for any other. -/
def upOf (cfg : Config) (addresses : List UdpSpec.Address) :
    IpSpec.Output → Option UdpSpec.IpInput
  | .deliver d => (datagramOf cfg d).map .datagram
  | .transportError e => (errorOf addresses e).map .icmp
  | _ => none

/-- What UDP assumes of an input from IP: IP's facts about it
(`UdpSpec.IpInput.FromIp`) and a size IP can carry
(`UdpSpec.Action.Carries`, `UdpSpec.ipOctets`). -/
def UdpTakes (addresses : List UdpSpec.Address) (i : UdpSpec.IpInput) : Prop :=
  UdpSpec.IpInput.FromIp addresses i ∧
    (UdpSpec.Action.ipStep (some i)).Carries UdpSpec.ipOctets

/-- `up_fit`: what IP guarantees upward is, through the seam, what UDP
assumes from below. -/
theorem up_fit {cfg : Config} {addresses : List UdpSpec.Address} {ip : UdpSpec.IpServices}
    (v : View cfg addresses ip) {o : IpSpec.Output} {i : UdpSpec.IpInput}
    (gives : IpGives cfg o) (h : upOf cfg addresses o = some i) : UdpTakes addresses i := by
  cases o with
  | deliver d =>
    have h' : (datagramOf cfg d).map UdpSpec.IpInput.datagram = some i := h
    cases hd : datagramOf cfg d with
    | none =>
      rw [hd] at h'
      cases h'
    | some p =>
      rw [hd] at h'
      cases h'
      exact ⟨passed_fromIp v (gives d rfl) hd, passed_carries hd⟩
  | transportError e =>
    have h' : (errorOf addresses e).map UdpSpec.IpInput.icmp = some i := h
    cases he : errorOf addresses e with
    | none =>
      rw [he] at h'
      cases h'
    | some u =>
      rw [he] at h'
      cases h'
      exact ⟨(icmp_decoded he).2.2.2.2.2.2.2.2.2.2.2, icmp_carries he⟩
  | _ => cases h

/-- `up_fit` over a whole trace: if IP's outputs meet its guarantee, the
inputs the UDP face makes of them meet UDP's assumption. -/
theorem up_fit_trace {cfg : Config} {addresses : List UdpSpec.Address}
    {ip : UdpSpec.IpServices} (v : View cfg addresses ip) {tr : List IpSpec.Output}
    (gives : ∀ o ∈ tr, IpGives cfg o) :
    ∀ i ∈ tr.filterMap (upOf cfg addresses), UdpTakes addresses i := by
  intro i mem
  obtain ⟨o, om, h⟩ := List.mem_filterMap.mp mem
  exact up_fit v (gives o om) h

/-! ## Sends down -/

/-- RFC 1122 3.4 SEND and 4.1.4: UDP's datagram as IP's send request, with
the options, TTL, TOS and DF the application gave, passed as given. The
payload is the UDP datagram, header and data, as UDP built it.
`initializing` is set by the call that chose the zero source (RFC 2131 4.1,
`UdpSpec.sendInitialization`). `UdpSpec.Outgoing.id` has no field to go to
(`Mismatch.id_dropped`). -/
def ipSend (o : UdpSpec.Outgoing) (initializing : Bool) : IpSpec.Send where
  ipv6 := !o.source.isV4
  source := bytesOf o.source
  destination := bytesOf o.destination
  protocol := 17
  tos := (o.tos.map Fin.val).getD 0
  hopLimit := o.ttl.map Fin.val
  dontFragment := o.dontFragment
  options := o.options.map UdpSpec.toU
  payload := o.bytes.map UdpSpec.toU
  initializing := initializing

/-- The whole IPv4 datagram's size: header, options padded to 32 bits, and
payload (RFC 791 3.1), as `IpSpec.Sendable4` counts it. -/
def size4 (r : IpSpec.Send) : Nat := 20 + 4 * ((r.options.length + 3) / 4) + r.payload.length

/-- IP's tests of the IPv4 options a send asks for (RFC 791 3.1, RFC 1122
3.2.1.8), as `IpSpec.Sendable4` states them. UDP passes options as the
application gave them (RFC 1122 4.1.3.2), so it does not decide these. -/
def OptionsOk4 (cfg : Config) (s : Machine) (r : IpSpec.Send) : Prop :=
  r.options.length ≤ 40 ∧ IpSpec.SendOptions4 s r ∧
  ((IpSpec.optionList 40 r.options).any (fun o => byteAt o 0 == 137) = true →
    IpSpec.reachable4 cfg r.source r.destination = true) ∧
  (IpSpec.optionList 40 r.options).all (fun o => byteAt o 0 != 136) = true

theorem bytesOf_length4 (a : UdpSpec.Address) (v4 : a.isV4 = true) : (bytesOf a).length = 4 := by
  cases a with
  | v4 o four => simpa [bytesOf, UdpSpec.Address.octets] using four
  | v6 o sixteen => simp [UdpSpec.Address.isV4] at v4

/-- RFC 1122 3.2.1.3: one of the host's own addresses is a valid source. -/
theorem validSource4_own {cfg : Config} (valid : cfg.Valid) {a : List UInt8}
    (own : cfg.local4 a = true) : IpSpec.validSource4 cfg a = true := by
  have l := valid.local4 a own
  have h1 : IpSpec.limited4 a = false := by
    cases h : IpSpec.limited4 a with
    | false => rfl
    | true =>
      have e := limited4_byte h
      omega
  have h3 : IpSpec.multicast4 a = false := by
    cases h : IpSpec.multicast4 a with
    | false => rfl
    | true =>
      unfold IpSpec.multicast4 at h
      have e := eq_of_beq h
      omega
  have h4 : IpSpec.loopback4 a = false := by
    cases h : IpSpec.loopback4 a with
    | false => rfl
    | true =>
      unfold IpSpec.loopback4 at h
      have e := eq_of_beq h
      omega
  have h5 : IpSpec.classE4 a = false := by
    cases h : IpSpec.classE4 a with
    | false => rfl
    | true =>
      unfold IpSpec.classE4 at h
      have e := eq_of_beq h
      omega
  unfold IpSpec.validSource4
  rw [h1, l.2.2.2.2, h3, h4, h5]
  rfl

/-- What UDP and the view settle of IP's test of an IPv4 send
(`IpSpec.Sendable4`). A datagram UDP gives from one of the host's own
addresses meets IP's family, width, own-source, valid-source, TOS, protocol
and TTL-width tests. IP takes it whole once the six things neither UDP nor
the view decides hold: the destination is one a host may send to, the TTL is
not zero, the options pass IP's tests, the datagram fits EMTU_S for the
path now, it fits the receiver assurance when discovery is on, and a next
hop exists. -/
theorem sendable4_of {cfg : Config} (valid : cfg.Valid) {s : Machine} {o : UdpSpec.Outgoing}
    {b : Bool} (v4 : o.source.isV4 = true) (dv4 : o.destination.isV4 = true)
    (own : cfg.local4 (bytesOf o.source) = true)
    (destination : IpSpec.thisNetwork4 (bytesOf o.destination) = false ∧
      IpSpec.loopback4 (bytesOf o.destination) = false)
    (ttl : o.ttl ≠ some 0)
    (opts : OptionsOk4 cfg s (ipSend o b))
    (size : size4 (ipSend o b) ≤
      min (IpSpec.emtuS4 cfg s (bytesOf o.source) (bytesOf o.destination) (ipSend o b).tos) 65535)
    (assured : cfg.discover4 = true → size4 (ipSend o b) ≤ 576)
    (routable : IpSpec.Routable cfg s false (bytesOf o.source) (bytesOf o.destination)
      (ipSend o b).tos) :
    IpSpec.Sendable4 cfg s (ipSend o b) := by
  have l := valid.local4 _ own
  refine ⟨?_, l.1, bytesOf_length4 _ dv4, ?_, validSource4_own valid own, ?_, destination.1,
    destination.2, ?_, ?_, ?_, opts.1, opts.2.1, opts.2.2.1, opts.2.2.2, size, assured, routable⟩
  · show (!o.source.isV4) = false
    rw [v4]
    rfl
  · show (cfg.local4 (bytesOf o.source) || _) = true
    rw [own]
    rfl
  · intro h
    have h17 : (17 : Nat) = 1 := h
    exact absurd h17 (by decide)
  · intro x hx
    have hx : o.ttl.map Fin.val = some x := hx
    cases ht : o.ttl with
    | none =>
      rw [ht] at hx
      cases hx
    | some t =>
      rw [ht] at hx
      have e : t.val = x := Option.some.inj hx
      have nz : t.val ≠ 0 := fun z => ttl (by rw [ht]; exact congrArg some (Fin.ext z))
      have lt := t.isLt
      omega
  · show (o.tos.map Fin.val).getD 0 ≤ 255
    cases o.tos with
    | none => exact Nat.zero_le _
    | some t => exact Nat.le_of_lt_succ t.isLt
  · show (17 : Nat) ≤ 255
    decide

/-- `refused_causes` (the plan's `refused_only_over_path`, as the specs
have it): IP refuses a send only when it is not `Sendable4`
(`IpSpec.Transition.refuse`). For an IPv4 datagram UDP admitted
(`UdpSpec.SendResult`), under the view, that has one of six causes: a
destination no host may send to, TTL zero, options IP does not take, no next
hop, discovery on with the datagram over 576 octets (UDP gives no receiver
assurance, RFC 1191 3.1), or a datagram over EMTU_S for the path now. The
last is the only one about the Path MTU. `Mismatch` shows causes that the
view's GET_MAXSIZES answer does not warn of. -/
theorem refused_causes {cfg : Config} {addresses : List UdpSpec.Address}
    {ip : UdpSpec.IpServices} (valid : cfg.Valid) (v : View cfg addresses ip)
    {u : UdpSpec.State} (ha : u.addresses = addresses) (hi : u.ip = ip)
    {c : UdpSpec.Send} {a : UdpSpec.Address} (allowed : UdpSpec.SendResult u c (.ok a))
    (v4 : c.destination.isV4 = true) {s : Machine}
    (refused : ¬ IpSpec.Sendable4 cfg s (ipSend (UdpSpec.outgoing c a) false)) :
    (IpSpec.thisNetwork4 (bytesOf c.destination) = true ∨
      IpSpec.loopback4 (bytesOf c.destination) = true) ∨
    c.ttl = some 0 ∨
    ¬ OptionsOk4 cfg s (ipSend (UdpSpec.outgoing c a) false) ∨
    ¬ IpSpec.Routable cfg s false (bytesOf a) (bytesOf c.destination)
      (ipSend (UdpSpec.outgoing c a) false).tos ∨
    (cfg.discover4 = true ∧ 576 < size4 (ipSend (UdpSpec.outgoing c a) false)) ∨
    min (IpSpec.emtuS4 cfg s (bytesOf a) (bytesOf c.destination)
      (ipSend (UdpSpec.outgoing c a) false).tos) 65535 <
        size4 (ipSend (UdpSpec.outgoing c a) false) := by
  have below := view_below valid v
  have src := UdpSpec.send_source_local u c a (by rw [ha, hi]; exact below.sourceSound) allowed
  have av4 : a.isV4 = true := by
    have f := src.2
    unfold UdpSpec.sameFamily at f
    rw [v4] at f
    exact eq_of_beq f
  have own : cfg.local4 (bytesOf a) = true := by
    have m := (v.own a).mp (ha ▸ src.1)
    rw [av4] at m
    exact m
  refine Classical.byContradiction fun hn => refused ?_
  simp only [not_or] at hn
  obtain ⟨⟨hnet, hloop⟩, httl, hopt, hroute, hdisc, hsize⟩ := hn
  exact sendable4_of valid av4 v4 own
    ⟨Bool.eq_false_iff.mpr hnet, Bool.eq_false_iff.mpr hloop⟩ httl
    (Classical.not_not.mp hopt) (Nat.le_of_not_lt hsize)
    (fun on => Nat.le_of_not_lt fun lt => hdisc ⟨on, lt⟩) (Classical.not_not.mp hroute)

theorem bytesOf_length16 (a : UdpSpec.Address) (v6 : a.isV4 = false) :
    (bytesOf a).length = 16 := by
  cases a with
  | v4 o four => simp [UdpSpec.Address.isV4] at v6
  | v6 o sixteen => simpa [bytesOf, UdpSpec.Address.octets] using sixteen

theorem datagramFor_length (c : UdpSpec.Send) (a : UdpSpec.Address) :
    (UdpSpec.datagramFor c a).length = c.payload.length + 8 := by
  simp [UdpSpec.datagramFor, UdpSpec.octets]

/-- What UDP and the view settle of IP's test of an IPv6 send
(`IpSpec.Sendable6`). A datagram UDP gives from one of the node's own
addresses, with a UDP Length that fits 16 bits, meets IP's family, width,
own-source, multicast-source, Hop Limit, Traffic Class, protocol and jumbo
tests. IP takes it whole once the five things neither UDP nor the view
decides hold: the source is not the loopback address, the destination is one
a node may send to, the send asks for no IPv4 options, the packet fits the
path now, and a next hop exists. -/
theorem sendable6_of {cfg : Config} (valid : cfg.Valid) {s : Machine} {o : UdpSpec.Outgoing}
    {b : Bool} (v6 : o.source.isV4 = false) (dv6 : o.destination.isV4 = false)
    (own : cfg.own6 (bytesOf o.source) = true)
    (source : IpSpec.loopback6 (bytesOf o.source) = false)
    (destination : IpSpec.loopback6 (bytesOf o.destination) = false ∧
      IpSpec.unspecified6 (bytesOf o.destination) = false ∧
      IpSpec.scopeZero6 (bytesOf o.destination) = false)
    (opts : o.options = [])
    (short : o.bytes.length ≤ 65535)
    (size : 40 + o.bytes.length ≤
      IpSpec.emtuS6 cfg s (bytesOf o.source) (bytesOf o.destination))
    (routable : IpSpec.Routable cfg s true (bytesOf o.source) (bytesOf o.destination)
      (ipSend o b).tos) :
    IpSpec.Sendable6 cfg s (ipSend o b) := by
  have l := valid.own6 _ own
  have plen : (ipSend o b).payload.length = o.bytes.length := by
    show (o.bytes.map UdpSpec.toU).length = _
    exact List.length_map _
  have spl : IpSpec.sendPayloadLength6 (ipSend o b) = o.bytes.length := by
    unfold IpSpec.sendPayloadLength6
    split
    · rename_i h
      omega
    · omega
  have jumbo : IpSpec.jumboOk6 (ipSend o b) = true := by
    unfold IpSpec.jumboOk6
    have h1 : decide (65535 < (ipSend o b).payload.length) = false :=
      decide_eq_false (by omega)
    have h2 : ((ipSend o b).protocol != 0) = true := rfl
    rw [h1, h2]
    rfl
  refine ⟨?_, l.1, bytesOf_length16 _ dv6, ?_, ?_, source, destination.1, ?_, destination.2.1,
    ?_, ?_, ?_, ?_, ?_, jumbo, ?_, routable, destination.2.2⟩
  · show (!o.source.isV4) = true
    rw [v6]
    rfl
  · show (cfg.own6 (bytesOf o.source) || _) = true
    rw [own]
    rfl
  · show IpSpec.multicast6 (bytesOf o.source) = false
    cases h : IpSpec.multicast6 (bytesOf o.source) with
    | false => rfl
    | true =>
      unfold IpSpec.multicast6 at h
      exact absurd (eq_of_beq h) l.2.1
  · intro h
    have h17 : (17 : Nat) = 58 := h
    exact absurd h17 (by decide)
  · intro x hx
    have hx : o.ttl.map Fin.val = some x := hx
    cases ht : o.ttl with
    | none =>
      rw [ht] at hx
      cases hx
    | some t =>
      rw [ht] at hx
      have e : t.val = x := Option.some.inj hx
      have lt := t.isLt
      omega
  · show (o.tos.map Fin.val).getD 0 ≤ 255
    cases o.tos with
    | none => exact Nat.zero_le _
    | some t => exact Nat.le_of_lt_succ t.isLt
  · show (17 : Nat) ≤ 255
    decide
  · show o.options.map UdpSpec.toU = []
    rw [opts]
    rfl
  · rw [spl]
    omega
  · rw [spl]
    exact size

/-- `refused_causes`, IPv6: for a datagram UDP admitted, under the view, not
`Sendable6` has one of five causes: the source is the loopback address, a
destination no node may send to (loopback, unspecified, or multicast of
scope 0), IPv4 options on an IPv6 send, no next hop, or a packet over the
path's size now. -/
theorem refused_causes6 {cfg : Config} {addresses : List UdpSpec.Address}
    {ip : UdpSpec.IpServices} (valid : cfg.Valid) (v : View cfg addresses ip)
    {u : UdpSpec.State} (ha : u.addresses = addresses) (hi : u.ip = ip)
    {c : UdpSpec.Send} {a : UdpSpec.Address} (allowed : UdpSpec.SendResult u c (.ok a))
    (v6 : c.destination.isV4 = false) {s : Machine}
    (refused : ¬ IpSpec.Sendable6 cfg s (ipSend (UdpSpec.outgoing c a) false)) :
    IpSpec.loopback6 (bytesOf a) = true ∨
    (IpSpec.loopback6 (bytesOf c.destination) = true ∨
      IpSpec.unspecified6 (bytesOf c.destination) = true ∨
      IpSpec.scopeZero6 (bytesOf c.destination) = true) ∨
    c.options ≠ [] ∨
    ¬ IpSpec.Routable cfg s true (bytesOf a) (bytesOf c.destination)
      (ipSend (UdpSpec.outgoing c a) false).tos ∨
    IpSpec.emtuS6 cfg s (bytesOf a) (bytesOf c.destination) <
      40 + (c.payload.length + 8) := by
  have below := view_below valid v
  have src := UdpSpec.send_source_local u c a (by rw [ha, hi]; exact below.sourceSound) allowed
  have av6 : a.isV4 = false := by
    have f := src.2
    unfold UdpSpec.sameFamily at f
    rw [v6] at f
    exact eq_of_beq f
  have own : cfg.own6 (bytesOf a) = true := by
    have m := (v.own a).mp (ha ▸ src.1)
    rw [av6] at m
    exact m
  have fit := (UdpSpec.sent_fits u c a allowed).1
  have short : (UdpSpec.datagramFor c a).length ≤ 65535 := by
    rw [datagramFor_length]
    unfold UdpSpec.lengthLimit at fit
    rw [v6] at fit
    simp only [Bool.false_eq_true, ↓reduceIte] at fit
    omega
  refine Classical.byContradiction fun hn => refused ?_
  simp only [not_or] at hn
  obtain ⟨hsrc, ⟨hloop, hzero, hscope⟩, hopt, hroute, hsize⟩ := hn
  exact sendable6_of valid av6 v6 own (Bool.eq_false_iff.mpr hsrc)
    ⟨Bool.eq_false_iff.mpr hloop, Bool.eq_false_iff.mpr hzero, Bool.eq_false_iff.mpr hscope⟩
    (Classical.not_not.mp hopt) short
    (by rw [show (UdpSpec.outgoing c a).bytes = UdpSpec.datagramFor c a from rfl,
          datagramFor_length]; exact Nat.le_of_not_lt hsize)
    (Classical.not_not.mp hroute)

/-! ### What a send carries -/

/-- The source and destination octets of a UDP pseudo-header. -/
def addrsBytes : Udp.IpAddrs → List UInt8 × List UInt8
  | .v4 s d _ _ => (s, d)
  | .v6 s d _ _ => (s, d)

theorem addrsOf_bytes {s d : UdpSpec.Address} {addrs : Udp.IpAddrs}
    (h : UdpBridge.addrsOf s d = some addrs) : addrsBytes addrs = (bytesOf s, bytesOf d) := by
  cases s <;> cases d <;> simp [UdpBridge.addrsOf] at h <;> subst h <;> rfl

/-- `sent`: the send IP gets for a datagram UDP admitted is UDP's (protocol
17), and its payload is an encoding the UDP protocol spec allows
(`Udp.Encodes`, RFC 768 and RFC 8200 8.1) of the send's ports and data,
whose checksum is over the pseudo-header of the very source and destination
the request gives IP, of the request's family. So the addresses IP puts on
the wire are the ones the checksum covers. -/
theorem sent {cfg : Config} {addresses : List UdpSpec.Address} {ip : UdpSpec.IpServices}
    (valid : cfg.Valid) (v : View cfg addresses ip) {u : UdpSpec.State}
    (ha : u.addresses = addresses) (hi : u.ip = ip) {c : UdpSpec.Send} {x : UdpSpec.Address}
    (allowed : UdpSpec.sendResult u c = .ok x) :
    (ipSend (UdpSpec.outgoing c x) false).protocol = 17 ∧
    ∃ addrs : Udp.IpAddrs,
      addrsBytes addrs = ((ipSend (UdpSpec.outgoing c x) false).source,
        (ipSend (UdpSpec.outgoing c x) false).destination) ∧
      addrs.isV6 = (ipSend (UdpSpec.outgoing c x) false).ipv6 ∧
      Udp.Encodes { addrs, checksumOff := !c.checksum }
        ⟨c.binding.port.val, c.destinationPort.val, c.payload.map UdpSpec.toU⟩
        (ipSend (UdpSpec.outgoing c x) false).payload := by
  have sound : UdpSpec.SourceSound u.ip u.addresses := by
    rw [ha, hi]
    exact (view_below valid v).sourceSound
  obtain ⟨addrs, found, enc⟩ := UdpBridge.send_encodes u sound c x allowed
  have fam := (UdpSpec.send_source_local u c x sound allowed.symm).2
  obtain ⟨addrs', found', v6⟩ := UdpBridge.addrsOf_some x c.destination fam
  rw [found] at found'
  cases found'
  have same : x.isV4 = c.destination.isV4 := by
    unfold UdpSpec.sameFamily at fam
    exact eq_of_beq fam
  refine ⟨rfl, addrs, addrsOf_bytes found, ?_, enc⟩
  show addrs.isV6 = !x.isV4
  rw [v6, same]

/-! ## The mismatches

Each is a fact about the two specs as they stand. -/

namespace Mismatch

/-- A datagram from IP keeps what UDP holds for IP, except that one with no
listener may take the empty report slot. -/
theorem receive_down (s : UdpSpec.State) (p : UdpSpec.Datagram) :
    (UdpSpec.receive s p).pending = s.pending ∧ (UdpSpec.receive s p).ipTurn = s.ipTurn ∧
    ((UdpSpec.receive s p).report = s.report ∨
      (s.report = none ∧ (UdpSpec.receive s p).report = some p)) := by
  unfold UdpSpec.receive
  split
  · exact ⟨rfl, rfl, .inl rfl⟩
  · dsimp only
    split
    · split
      · exact ⟨rfl, rfl, .inl rfl⟩
      · exact ⟨rfl, rfl, .inl rfl⟩
    · unfold UdpSpec.unreachable
      split
      · split
        · rename_i empty
          exact ⟨rfl, rfl, .inr ⟨Option.isNone_iff_eq_none.mp empty, rfl⟩⟩
        · exact ⟨rfl, rfl, .inl rfl⟩
      · exact ⟨rfl, rfl, .inl rfl⟩

theorem ipOutput_same {s s' : UdpSpec.State} (hp : s'.pending = s.pending)
    (hr : s'.report = s.report) (ht : s'.ipTurn = s.ipTurn) :
    (UdpSpec.ipOutput s').1 = (UdpSpec.ipOutput s).1 := by
  unfold UdpSpec.ipOutput
  rw [hp, hr, ht]
  cases s.pending <;> cases s.report <;> cases s.ipTurn <;> rfl

/-- 1. The verdict. IP keeps each delivery's context until the transport
releases it or reports its port unreachable (`IpSpec.admitted_delivered`).
UDP gives nothing down for a datagram it queues or discards, and it has one
report slot: while a Port Unreachable report waits, no datagram from IP
changes what UDP gives IP next, whether UDP queued it, dropped it, or found
no listener for it (`DropReason.reportWaiting`). So the seam cannot tell
when to release a delivery, and a second datagram with no listener gets no
report. -/
theorem no_verdict (s : UdpSpec.State) (p : UdpSpec.Datagram)
    (waiting : s.report.isSome = true) :
    (UdpSpec.ipOutput (UdpSpec.ipInput s (.datagram p))).1 = (UdpSpec.ipOutput s).1 := by
  show (UdpSpec.ipOutput (UdpSpec.receive s p)).1 = _
  obtain ⟨hp, ht, hr⟩ := receive_down s p
  rcases hr with hr | ⟨empty, -⟩
  · exact ipOutput_same hp hr ht
  · rw [empty] at waiting
    cases waiting

/-- 2. The specific destination of an IPv6 multicast datagram. IP names one
of the node's own unicast addresses (`IpSpec.SpecDest`), which is never the
multicast destination. UDP assumes the received destination
(`UdpSpec.FromIp`: "IPv6 keeps the received destination"). The seam gives
UDP the destination (`specific`). -/
theorem specDest6_not_destination {cfg : Config} (valid : cfg.Valid) {dst a : List UInt8}
    (group : IpSpec.multicast6 dst = true) (chosen : IpSpec.SpecDest cfg true dst (some a)) :
    a ≠ dst := by
  unfold IpSpec.SpecDest at chosen
  simp only [↓reduceIte, group] at chosen
  have own := chosen.1 a rfl
  have l := valid.own6 a own
  intro e
  subst e
  unfold IpSpec.multicast6 at group
  exact l.2.1 (eq_of_beq group)

/-- 3. The addressless datagram. A host with no IPv4 address yet has no
specific destination for a broadcast (`IpSpec.SpecDest`: `none`), and UDP's
datagram needs one, so the datagram a DHCP client waits for does not pass
(RFC 2131 4.1). -/
theorem addressless_not_passed (cfg : Config) (d : Delivery) (v4 : d.ipv6 = false)
    (absent : d.specDest = none) : datagramOf cfg d = none := by
  have hsp : specificOf d = none := by
    unfold specificOf specific
    rw [v4, absent]
    rfl
  unfold datagramOf
  split
  · rw [hsp]
    cases address d.ipv6 d.source <;> cases address d.ipv6 d.destination <;> rfl
  · rfl

/-- 4. The Identification. RFC 791 3.3 gives SEND an Id and UDP's request
carries one (`UdpSpec.Outgoing.id`); IP's send request has no field for it
and IP picks the Identification (`IpSpec.FreshId`). Whatever Id UDP asks
for, IP gets the same request. -/
theorem id_dropped (o : UdpSpec.Outgoing) (i : Option UdpSpec.Word) (b : Bool) :
    ipSend { o with id := i } b = ipSend o b := rfl

/-- 5. TTL zero. UDP passes the application's TTL as given (RFC 1122
4.1.4); IP takes no send with TTL 0 (RFC 1122 3.2.1.7). -/
theorem ttl_zero_unsendable (cfg : Config) (s : Machine) (o : UdpSpec.Outgoing) (b : Bool)
    (zero : o.ttl = some 0) : ¬ IpSpec.Sendable4 cfg s (ipSend o b) := by
  intro h
  have t := h.2.2.2.2.2.2.2.2.1 0 (by show o.ttl.map Fin.val = some 0; rw [zero]; rfl)
  exact Nat.lt_irrefl 0 t.1

/-- 6. Receiver assurance. With Path MTU Discovery on, IP takes an IPv4
datagram over 576 octets only with the transport's assurance that the
receiver accepts it (RFC 1191 3.1, `Send.receiverLimit`). UDP has none to
give, so in every state IP neither sends nor fragments such a datagram,
whatever GET_MAXSIZES answered and whether or not Don't Fragment is set. -/
theorem discovery_caps_576 (cfg : Config) (s : Machine) (o : UdpSpec.Outgoing) (b : Bool)
    (on : cfg.discover4 = true) (large : 576 < size4 (ipSend o b)) :
    ¬ IpSpec.Sendable4 cfg s (ipSend o b) ∧ ¬ IpSpec.Fragmentable4 cfg s (ipSend o b) := by
  have key : ∀ s', ¬ IpSpec.Sendable4 cfg s' (ipSend o b) := by
    intro s' h
    have lim : size4 (ipSend o b) ≤ 576 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 on
    omega
  exact ⟨key s, fun f => key _ f.2.2.1⟩

/-- 7. The view is fixed and IP's sizes are not: once IP holds a Path MTU
estimate for a path, EMTU_S is the estimate (RFC 1191 6.2), whatever the
view answered. UDP has no input for the change. -/
theorem estimate_sets_sizes (cfg : Config) (s : Machine) (l r : List UInt8) (t v : Nat)
    (known : s.knownMtu false l r t = some v) : IpSpec.emtuS4 cfg s l r t = v := by
  unfold IpSpec.emtuS4
  rw [known]

end Mismatch

#print axioms passed
#print axioms passed_carries
#print axioms datagramOf_some
#print axioms ip_gave
#print axioms ip_queued
#print axioms given_gave
#print axioms view_below
#print axioms view_source
#print axioms view_sizes
#print axioms view_exists
#print axioms passed_fromIp
#print axioms taken_fromIp
#print axioms unreachable4_unicast
#print axioms unreachable6_any
#print axioms icmp_decoded
#print axioms icmp_carries
#print axioms up_fit
#print axioms up_fit_trace
#print axioms sendable4_of
#print axioms refused_causes
#print axioms sendable6_of
#print axioms refused_causes6
#print axioms sent
#print axioms Mismatch.no_verdict
#print axioms Mismatch.specDest6_not_destination
#print axioms Mismatch.addressless_not_passed
#print axioms Mismatch.id_dropped
#print axioms Mismatch.ttl_zero_unsendable
#print axioms Mismatch.discovery_caps_576
#print axioms Mismatch.estimate_sets_sizes

end UdpIpAgreement
