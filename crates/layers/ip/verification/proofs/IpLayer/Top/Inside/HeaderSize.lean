import IpLayer.Effect.HeaderTo
import IpLayer.Effect.Host.HeaderAnyIp4
import IpLayer.Effect.Host.HeaderInside
import IpLayer.Effect.Host.Hop6For
import IpLayer.Effect.Host.Route6For
import IpLayer.Lemmas.Queue.Front
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Top.HeaderSizes
import IpLayer.Top.NotOwnAnswer6

/-! # The header of a packet that stays inside the host has the length of its family's, and the host receives the packet -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpEffect

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {rq : fictionet_interface_datagrams.IpSend U32 Unit}
  {head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)}

/-- `head` stands before the payload of `rq` alone and has the octets of its family's header. -/
structure HeaderSize (rq : fictionet_interface_datagrams.IpSend U32 Unit)
    (head : fictionet_core.layer.Header (fictionet_interface_packets.Frame U32)) : Prop where
  whole : head.requested.bytes.val = head.len.val + rq.payload.val
  family : (∃ d s, rq.destination = .V4 d ∧ rq.source = .V4 s ∧ head.len.val = 20) ∨
    ∃ d s, rq.destination = .V6 d ∧ rq.source = .V6 s ∧ head.len.val = 40

theorem HeaderSize.least (size : HeaderSize rq head) : 20 ≤ head.len.val := by
  rcases size.family with ⟨_, _, _, _, len⟩ | ⟨_, _, _, _, len⟩ <;> omega

theorem HeaderSize.six (size : HeaderSize rq head) (d) (aim : rq.destination = .V6 d) : 40 ≤ head.len.val := by
  rcases size.family with ⟨_, _, four, _⟩ | ⟨_, _, _, _, len⟩
  · rw [aim] at four; cases four
  · exact len.ge

private theorem header_to_size {len : Usize} {most : U32} {hop : Option fictionet_core.addresses.Address}
    (bounded : len.val ≤ 40) (run : header_to rq len most hop = ok (.Now head)) :
    head.len = len ∧ head.requested.bytes.val = head.len.val + rq.payload.val ∧ rq.payload.val ≤ most.val := by
  cases (header_to_effect _ _ _ _ _).mp run with
  | now within length sum =>
    obtain ⟨cast, value⟩ := IpLayerQueue.length_u32_ok len (by scalar_tac)
    cases Library.ok_inj (length.symm.trans cast)
    have added := UScalar.add_equiv (UScalar.cast .U32 len) rq.payload
    rw [sum] at added
    exact ⟨rfl, added.2.1.trans (by rw [value]), Nat.le_of_not_lt within⟩

/-- A send of allowed addresses is answered by its length: a header for up to `most` octets of payload, else a refusal that names
`most`. -/
def SizedAnswer (rq : fictionet_interface_datagrams.IpSend U32 Unit) (most : U32)
    (answer : fictionet_core.layer.Sending (fictionet_interface_packets.Frame U32) fictionet_interface_datagrams.SendRefusal) :
        Prop :=
  (∃ head, answer = .Now head) ∧ rq.payload.val ≤ most.val ∨ answer = .Never (.TooLarge most) ∧ most.val < rq.payload.val

theorem SizedAnswer.fits {most : U32} (sized : SizedAnswer rq most (.Now head)) : rq.payload.val ≤ most.val :=
  sized.elim (·.2) fun no => nomatch no.1

theorem SizedAnswer.over {most named : U32} (sized : SizedAnswer rq most (.Never (.TooLarge named))) :
    named = most ∧ most.val < rq.payload.val :=
  sized.elim (fun ⟨⟨_, no⟩, _⟩ => nomatch no) fun ⟨same, over⟩ => by cases same; exact ⟨rfl, over⟩

theorem header_to_sized {len : Usize} {most : U32} {hop : fictionet_core.addresses.Address} {answer}
    (run : header_to rq len most (some hop) = ok answer) : SizedAnswer rq most answer := by
  cases (header_to_effect _ _ _ _ _).mp run with
  | tooLarge over => exact .inr ⟨rfl, over⟩
  | now within => exact .inl ⟨⟨_, rfl⟩, Nat.le_of_not_lt within⟩

/-- A check of an IPv6 send refuses it, or has it wait. -/
theorem check_send6_refuses {destination : U128} {answer}
    (run : Host.check_send6 mem host rq destination false = ok (.Err answer)) : answer = .Never .Arguments ∨ answer = .Later := by
  cases (check_send6_effect ..).mp run with
  | v4Source | extension | badDestination | badSource => exact .inl rfl
  | checked _ _ _ _ _ _ _ pick =>
    cases pick with
    | unspecifiedRefused => exact .inl rfl
    | sender _ _ sender =>
      cases sender with
      | later _ _ turned =>
        split at turned
        · exact .inr turned.symm
        · exact .inl turned.symm

/-- **`Ip::header_inside` gives a header of its family's length**, for a payload that the host receives. -/
theorem header_inside_size (run : Ip.header_inside mem s rq = ok (.Now head)) :
    HeaderSize rq head ∧ ∃ most, InsideMost mem s rq.tos rq.destination most ∧ rq.payload.val ≤ most.val := by
  obtain ⟨most, inside, run⟩ := (header_inside_effect ..).mp run
  suffices HeaderSize rq head ∧ rq.payload.val ≤ most.val from ⟨this.1, most, inside, this.2⟩
  cases run with
  | unspecified four source _ _ _ _ route | held four source _ _ _ _ route =>
    cases route with
    | routed _ _ _ header =>
      obtain ⟨len, whole, within⟩ := header_to_size (by rw [v4_HEADER_eq]; decide) header
      exact ⟨⟨whole, .inl ⟨_, _, four, source, by rw [len, v4_HEADER_eq]; rfl⟩⟩, within⟩
  | anyIp _ _ _ _ _ _ no => cases Library.ok_inj no
  | v6 six found header =>
    obtain ⟨len, whole, within⟩ := header_to_size (by rw [v6_header_eq]; decide) header
    cases found with
    | passed check =>
      cases (check_send6_effect ..).mp check with
      | checked source => exact ⟨⟨whole, .inr ⟨_, _, six, source, by rw [len, v6_header_eq]; rfl⟩⟩, within⟩
  | v6Refused _ found => cases found with | refused check => rcases check_send6_refuses check with no | no <;> cases no

end IpLayerTop
