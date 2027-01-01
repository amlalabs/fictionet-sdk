import DatagramsInterface.Effect.Length
import IpLayer.Effect.HeaderTo
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Effect.PayloadMax4
import IpLayer.Lemmas.Host.NextHop6Family
import IpLayer.Top.HeaderSizes
import IpLayer.Top.NotOwnAnswer6

/-! # The header that IP makes ready

It is of the family of the destination (`FormOf`): so are its length, its source and its next hop (and toward IPv6 there are no options), and with its data it is no longer
than the most that IP sends in that family. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
  {head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}

/-- `head` is a header of the family of `request`'s destination; `most` is what IP sends behind one, over IPv4 and over IPv6. -/
def FormOf (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (most : U32 × U32)
    (head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)) : Prop :=
  match request.destination with
  | .V4 _ => (∃ source, request.source = .V4 source) ∧ (∃ hop, head.requested.next_hop = .V4 hop) ∧
      head.len.val = 20 ∧ head.requested.bytes.val ≤ 20 + most.1.val
  | .V6 _ => ((∃ source, request.source = .V6 source) ∧ request.options.len = 0#u8) ∧ (∃ hop, head.requested.next_hop = .V6 hop) ∧
      head.len.val = 40 ∧ head.requested.bytes.val ≤ 40 + most.2.val

/-- A header goes to the hop it is made for, and its packet is it and the data. -/
private theorem form_of_header_to {len : Usize} {most : U32} {hop : Option fictionet_core.addresses.Address}
    (run : header_to request len most hop = ok (.Now head)) :
    hop = some head.requested.next_hop ∧ head.len = len ∧ head.requested.bytes.val ≤ len.val + most.val := by
  cases IpEffect.header_to_to_run run with
  | @now _ headerBytes bytes within length sum =>
    obtain ⟨_, length', value⟩ := DatagramsEffect.length_val len
    cases Library.ok_inj (length.symm.trans length')
    have added := UScalar.add_equiv headerBytes request.payload
    rw [sum] at added
    have whole : bytes.val = headerBytes.val + request.payload.val := added.2.1
    have small : request.payload.val ≤ most.val := not_lt.mp within
    exact ⟨rfl, rfl, by dsimp only; omega⟩

private theorem form4 {destination : U32} {hop : Option U32} {address : Option fictionet_core.addresses.Address}
    (made : IpEffect.Address4 hop address) (run : Host.header4 mem host request destination address = ok (.Now head)) :
    (∃ hop, head.requested.next_hop = .V4 hop) ∧ head.len.val = 20 ∧ head.requested.bytes.val ≤ 20 + host.payload_max.1.val := by
  obtain ⟨_, cap, run⟩ := IpEffect.header4_run mem run
  obtain ⟨rfl, len, bytes⟩ := form_of_header_to run
  have twenty : v4.HEADER.val = 20 := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have most := IpLayerPmtu.payload_max4_le cap
  cases made with
  | some made =>
    simp only [fictionet_core.addresses.Address.v4, lift, Std.bind_ok, ok.injEq] at made
    exact ⟨⟨_, made.symm⟩, len ▸ twenty, by omega⟩

/-- The IPv6 route of a request has an IPv6 source and an IPv6 hop, and never answers with a header. -/
private theorem route6 {destination : U128} {answer} (run : Host.route6_for mem host request destination = ok answer) :
    match answer with
    | .Ok (some hop) => ((∃ source, request.source = .V6 source) ∧ request.options.len = 0#u8) ∧ ∃ octets, hop = .V6 octets
    | .Ok none => True
    | .Err answer => ∀ head, answer ≠ .Now head := by
  have table {hop} (run : Host.next_hop6 mem host destination = ok (some hop)) : ∃ octets, hop = .V6 octets :=
    have ⟨_, is⟩ := IpLayerHost.next_hop6_at_family mem host destination host.now hop (by unfold Host.next_hop6 at run; exact run)
    ⟨_, is⟩
  cases (IpEffect.route6_for_effect mem _ _ _ _).mp run with
  | v4Source | extension | badDestination | badSource => exact nofun
  | checked source plain _ _ _ _ _ pick =>
    have bare : request.options.len = 0#u8 := not_not.mp fun some_ => plain (.inl some_)
    cases pick with
    | unspecifiedRefused => exact nofun
    | cached _ _ made => exact ⟨⟨⟨_, source⟩, bare⟩, _, (Library.ok_inj ((IpLayerWire.addrOf_v6 _).1.symm.trans made)).symm⟩
    | @unspecified hop _ _ asked => cases hop with
      | none => trivial
      | some => exact ⟨⟨⟨_, source⟩, bare⟩, table asked⟩
    | lookup _ _ found => cases found with
      | later _ _ turned => rintro _ rfl; exact notOwnAnswer6_ne_now turned
      | @held hop _ asked | @anyIp hop _ _ asked => cases hop with
        | none => trivial
        | some => exact ⟨⟨⟨_, source⟩, bare⟩, table asked⟩

/-- **A header that IP makes ready is of the family of the destination.** -/
theorem header_form (run : Host.header_for mem host request = ok (.Now head)) : FormOf request host.payload_max head := by
  unfold FormOf
  cases (IpEffect.header_for_effect mem _ _ _).mp run with
  | unspecified to_ source _ _ _ _ route | held to_ source _ _ _ _ route =>
    rw [to_]
    cases route with
    | routed _ _ _ _ made header => exact ⟨⟨_, source⟩, form4 made header⟩
  | anyIp to_ source _ _ _ _ _ answer =>
    rw [to_]
    cases (IpEffect.header_any_ip4_effect mem _ _ _ _ _).mp answer with
    | routed _ _ _ _ made header => exact ⟨⟨_, source⟩, form4 made header⟩
  | v6 to_ found header =>
    rw [to_]
    obtain ⟨rfl, len, bytes⟩ := form_of_header_to header
    rw [v6_header_eq] at len bytes
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp found with
    | fits route => exact ⟨(route6 route).1, (route6 route).2, congrArg _ len, bytes⟩
  | v6Refused _ found =>
    cases (IpEffect.hop6_for_effect mem _ _ _ _).mp found with
    | refused route => exact absurd rfl (route6 route head)

/-- The header of a request to an IPv6 address has 40 octets. -/
theorem header_six (run : Host.header_for mem host request = ok (.Now head)) {to_ : Std.Array U8 16#usize}
    (six : request.destination = .V6 to_) : head.len.val = 40 := by
  have form := header_form run
  rw [FormOf, six] at form
  exact form.2.2.1

/-- IPv4 options toward an IPv6 address are refused: a request that has a header has none. -/
theorem header_six_bare (run : Host.header_for mem host request = ok (.Now head)) {to_ : Std.Array U8 16#usize}
    (six : request.destination = .V6 to_) : request.options.len = 0#u8 := by
  have form := header_form run
  rw [FormOf, six] at form
  exact form.1.2

/-- A header has 20 octets at least. -/
theorem header_least (run : Host.header_for mem host request = ok (.Now head)) : 20 ≤ head.len.val := by
  have form := header_form run
  unfold FormOf at form
  split at form <;> omega

#print axioms header_form

end IpLayerTop
