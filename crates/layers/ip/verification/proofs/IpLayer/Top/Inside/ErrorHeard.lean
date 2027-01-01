import DatagramsInterface.Lemmas.TellsNoMtu
import IpLayer.Lemmas.SpecFields.Read4
import IpLayer.Top.Inside.Arrive
import IpLayer.Top.HostMessage

/-! # The ICMP error that a message of the host itself brings

`CameInsideAt.brings_error`: a host sends no Redirect and no message about the size of a path, so an error that a transport hears
of a packet inside the host tells it no MTU. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerV6 IpLayerOwedSource
open DatagramsEffect (TellsNoMtu)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}
  {e : fictionet_interface_datagrams.Errored (Slice U8)} {r : FictionetSpec.Ip.Host.Error}

private theorem byteAt_slice {b : List UInt8} {start length i : Nat} (inside : i < length) :
    byteAt (slice b start length) i = byteAt b (start + i) := by
  simp [slice, byteAt, inside]

private theorem read4_tells_no_mtu (read : ReadError4 e r) (quiet : OwnMessage4 r.control.bytes) : TellsNoMtu e := by
  have fields := read.fields
  have long := fields.upper_ge
  have ends := fields.upper_le_end
  obtain ⟨kind, code, -, -, family⟩ := fields.wire
  have quiet := quiet.2.2
  rw [fields.bytes_eq, byteAt_slice (by omega), byteAt_slice (by omega)] at quiet
  unfold TellsNoMtu DatagramsEffect.erroredIsIpv6 DatagramsEffect.isTooBigMessage
  split at family
  · rename_i four _
    simp only [four, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
    exact fun three four => quiet (kind.symm.trans (congrArg _ three)) (code.symm.trans (congrArg _ four))
  · exact absurd (fields.version_4.symm.trans family.1) (by decide)
  · exact family.elim

private theorem read6_tells_no_mtu (read : ReadError6 e r) (quiet : byteAt r.control.bytes 0 ≠ 2) : TellsNoMtu e := by
  have fields := read.fields
  have long := fields.upper_ge
  have ends := fields.upper_le_end
  obtain ⟨kind, -, -, -, family⟩ := fields.wire
  rw [fields.bytes_eq, byteAt_slice (by omega)] at quiet
  unfold TellsNoMtu DatagramsEffect.erroredIsIpv6 DatagramsEffect.isTooBigMessage
  split at family
  · exact absurd (fields.version_6.symm.trans family.1) (by decide)
  · rename_i six _
    simp only [six, ↓reduceIte, decide_eq_false_iff_not]
    exact fun two => quiet (kind.symm.trans (congrArg _ two))
  · exact family.elim

/-- An ICMPv6 header right after the IPv6 header is where the walk of the headers ends. -/
private theorem position_of_first {cfg : HostConfig} {p : List UInt8} {position : Nat}
    (accepted : Accepted6 cfg p 58 position) (first : v6NextHeader p = nhIcmpv6) : position = 40 := by
  have ends := accepted.2.2
  unfold walkFrom at ends
  rw [show byteAt p 6 = 58 from first] at ends
  unfold walk at ends
  simp at ends
  exact ends

/-- An event that takes a packet in and hands an ICMP error up hands up the one in that packet. -/
theorem heard_error {wide cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {ev : Whole.Ev} {came : Whole.Below} {n : Nat}
    (step : TakenStep wide cfg ch q ev q') (below : ipEvolvedBelow c₀ (.normal ev) = [came])
    (up : .upward (.error n r) ∈ ipEvolvedUp c₀ (.normal ev)) :
    (∃ p link stamps, came = .input (.ipv4 p link) ∧ RecvIcmp4 wide p link (.error n r) stamps) ∨
      ∃ p group, came = .input (.ipv6 p group) ∧ RecvIcmp6 wide p (.error n r) := by
  cases ev with
  | recv4 _ _ out =>
    cases out <;> first | cases List.mem_singleton.mp up | cases up
    obtain ⟨⟨-, no, -⟩ | ⟨-, no⟩, -⟩ := step
    exacts [no.elim, nomatch no]
  | recv6 _ _ out =>
    cases out <;> first | cases List.mem_singleton.mp up | cases up
    obtain ⟨⟨no, -⟩ | ⟨-, no, -⟩, -⟩ := step
    exacts [no.elim, nomatch no]
  | icmp4 _ _ _ out =>
    cases out <;> first | cases List.mem_singleton.mp up | cases up
    cases below
    obtain ⟨-, -, got, -⟩ := step
    exact .inl ⟨_, _, _, rfl, got⟩
  | icmp6 _ _ _ out act =>
    cases out <;> first | cases List.mem_singleton.mp up | cases up
    cases below
    obtain ⟨got, -⟩ := step
    cases act with
    | toUpperLayer => exact .inr ⟨_, _, rfl, got⟩
    | _ => cases got
  | _ => first | cases List.mem_singleton.mp up | exact (List.not_mem_nil up).elim | cases below

/-- What a message of the host to itself brings the transports: nothing, or an ICMP error that tells no MTU. -/
inductive BringsError : ArrivalAnswer → Prop
  | nothing : BringsError .Done
  | error {protocol e} (quiet : TellsNoMtu e) : BringsError (.Up (.Upward (.Error protocol e)))

/-- **What the host sent itself brings an ICMP error at most**, when it is no datagram for a transport and does not tell the
size of a path. -/
theorem CameInsideAt.brings_error {came : Whole.Below} {a : ArrivalAnswer} {host ev taken}
    (inside : CameInsideAt mem c₀ h s st now came a host ev taken) (other : ∀ n d, a ≠ .Up (.Upward (.Transport n d)))
    (four : ∀ p link, came = .input (.ipv4 p link) → OwnMessage4 (payload4 p))
    (six : ∀ p group, came = .input (.ipv6 p group) → v6NextHeader p = nhIcmpv6 ∧ byteAt p 40 ≠ 2) : BringsError a := by
  obtain ⟨start, q, move, -⟩ := inside.step.inside
  obtain ⟨rfl, -⟩ | ⟨u, u', rfl, shows, handed⟩ := inside.up
  · exact .nothing
  obtain ⟨protocol, e, n, r, rfl, rfl, read⟩ : ∃ protocol e n r, u = .Upward (.Error protocol e) ∧ u' = .upward (.error n r) ∧
      (ReadError4 e r ∨ ReadError6 e r) := by
    rcases handed with read | read
    · unfold ReadUp4 at read
      split at read
      · exact absurd rfl (other _ _)
      · exact ⟨_, _, _, _, rfl, rfl, .inl read.2⟩
      · exact read.elim
    · unfold ReadUp6 at read
      split at read
      · exact absurd rfl (other _ _)
      · exact ⟨_, _, _, _, rfl, rfl, .inr read.2⟩
      · exact read.elim
  refine .error ?_
  obtain ⟨p, _, _, came, -, -, _, -, -, spec, -, is⟩ | ⟨p, _, came, position, accepted, -, -, _, _, -, -, -, -, -, spec, -, is⟩ :=
    heard_error move.step inside.below (by rw [shows]; exact List.mem_singleton_self _) <;> replace is := congrArg (·.control) is
  · rcases read with read | read
    · exact read4_tells_no_mtu read (by rw [is]; exact four p _ came)
    · exact absurd (read.fields.ipv6_eq.symm.trans (congrArg (·.ipv6) is)) (by simp [error4, control4])
  · rcases read with read | read
    · exact absurd (read.fields.not_ipv6.symm.trans (congrArg (·.ipv6) is)) (by simp [error6, control6])
    · obtain ⟨first, other⟩ := six p _ came
      cases position_of_first accepted first
      refine read6_tells_no_mtu read ?_
      rw [is]
      by_cases some_ : 0 < limit6 p - 40
      · exact (byteAt_slice (start := 40) some_).trans_ne other
      · simp [error6, control6, slice, byteAt, Nat.eq_zero_of_not_pos some_]

end IpLayerTop
