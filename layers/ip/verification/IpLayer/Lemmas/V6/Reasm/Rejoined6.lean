import IpLayer.Lemmas.V6.Base.ForUs6Loop

/-! # The ends of `v6.reassembled`

The call puts the packet together in its slot (`Rejoined6`). Then the packet is too long, or IP holds it for a
transport, or it has an error, or it is an ICMPv6 message, a fragment itself, or a packet to drop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `v6.reassembled` reads slot `i` of `r` as `slot` and writes `made` over its octets, which gives the table `r1`.
`fits`: the packet has at most 65,535 octets after its fixed header. -/
structure Rejoined6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (i : Usize) (slot : reasm.Slot) (fits : Bool)
    (made : Slice U8) (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  writes : ∃ unit back seen code, reasm.Reassembly.slot mem r i = ok slot ∧
    reasm.Reassembly.unit_mut mem r i = ok (unit, back) ∧ fictionet_proto_ip.ipv6.ecn unit = ok seen ∧
    reasm.ecn_of slot.ecn seen = ok code ∧
    fictionet_proto_ip.ipv6.rejoin unit slot.field slot.next code = ok (fits, made) ∧ back made = r1
  unit : reasm.Reassembly.unit mem r1 i = ok made

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
  {i : Usize} {slot : reasm.Slot} {made : Slice U8} {r1 free kept : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}
  {header : fictionet_proto_ip.ipv6.Packet}

/-- The packet is too long. -/
theorem Rejoined6.long (at_ : Rejoined6 mem s.reasm i slot false made r1)
    (frees : reasm.Reassembly.free mem r1 i = ok free) :
    v6.reassembled mem s now i = ok ((.Done, none), { s with reasm := free }) := by
  obtain ⟨unit, back, seen, code, read, opened, ecn, joined, rejoined, rfl⟩ := at_.writes
  unfold v6.reassembled
  simp only [read, opened, ecn, joined, rejoined, frees, bind_ok, Std.uncurry, Bool.false_eq_true, ↓reduceIte]

/-- What the call does with the packet put together, when `v6.held` reads `above` of it. -/
private theorem Rejoined6.goes (at_ : Rejoined6 mem s.reasm i slot true made r1)
    {above : Option (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))} (held : v6.held slot.cast made = ok above) :
    v6.reassembled mem s now i = (
      if core.option.Option.is_some above then do
        let kept ← reasm.Reassembly.hold mem r1 i
        ok ((.Held, none), { s with reasm := kept })
      else do
        let decoded ← fictionet_proto_ip.ipv6.decode
          fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes made
        let posed ← v6.problem_of decoded
        match posed with
        | none =>
          (match decoded with
          | .Ok header =>
            (match header.tail with
            | .Upper protocol at_ => do
              let host ← match protocol with
                | UScalar.mk (58#8) => v6.echo_whole mem s.host now header at_ made
                | _ => ok s.host
              let free ← reasm.Reassembly.free mem r1 i
              ok ((.Done, none), { s with host, reasm := free })
            | .Ipsec _ _ | .NoNext _ => do
              let free ← reasm.Reassembly.free mem r1 i
              ok ((.Done, none), { s with reasm := free })
            | .Fragment at_ => do
              let (next, ip) ← v6.nested mem { s with reasm := r1 } now i slot.cast header at_
              ok ((.Done, next), ip))
          | .Err _ => do
            let free ← reasm.Reassembly.free mem r1 i
            ok ((.Done, none), { s with reasm := free }))
        | some problem => do
          let host ← v6.parameter mem s.host now slot.cast made problem
          let free ← reasm.Reassembly.free mem r1 i
          ok ((.Done, none), { s with host, reasm := free })) := by
  obtain ⟨unit, back, seen, code, read, opened, ecn, joined, rejoined, rfl⟩ := at_.writes
  unfold v6.reassembled
  refine v6_step_bind read (v6_step_bind opened (v6_step_bind ecn (v6_step_bind joined (v6_step_bind rejoined ?_))))
  change (if true = true then _ else _) = _
  simp only [↓reduceIte]
  exact v6_step_bind at_.unit (v6_step_bind held rfl)

/-- IP holds it for a transport. -/
theorem Rejoined6.held (at_ : Rejoined6 mem s.reasm i slot true made r1)
    {above : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))} (held : v6.held slot.cast made = ok (some above))
    (holds : reasm.Reassembly.hold mem r1 i = ok kept) :
    v6.reassembled mem s now i = ok ((.Held, none), { s with reasm := kept }) := by
  rw [at_.goes held]
  simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, holds, bind_ok]

variable (at_ : Rejoined6 mem s.reasm i slot true made r1) (none_ : v6.held slot.cast made = ok none)
  (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes
    made = ok decoded)
include at_ none_ decode

/-- It has an error that the host reports. -/
theorem Rejoined6.wrong {problem : v6.Problem} (posed : v6.problem_of decoded = ok (some problem))
    (reports : v6.parameter mem s.host now slot.cast made problem = ok host)
    (frees : reasm.Reassembly.free mem r1 i = ok free) :
    v6.reassembled mem s now i = ok ((.Done, none), { s with host, reasm := free }) := by
  rw [at_.goes none_]
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, decode, posed, reports,
    frees, bind_ok]

variable (quiet : v6.problem_of decoded = ok none)
include quiet

/-- There is nothing in it for this host. -/
theorem Rejoined6.silent
    (nothing : ∀ header, decoded = .Ok header →
      (∃ protocol at_, header.tail = .Ipsec protocol at_) ∨ ∃ at_, header.tail = .NoNext at_)
    (frees : reasm.Reassembly.free mem r1 i = ok free) :
    v6.reassembled mem s now i = ok ((.Done, none), { s with reasm := free }) := by
  rw [at_.goes none_]
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, decode, quiet, bind_ok]
  cases decoded with
  | Err => simp only [frees, bind_ok]
  | Ok header => rcases nothing header rfl with ⟨_, _, tail⟩ | ⟨_, tail⟩ <;> simp only [tail, frees, bind_ok]

/-- It has an ICMPv6 message. -/
theorem Rejoined6.message (read : decoded = .Ok header) {offset : Usize} (upper : header.tail = .Upper 58#u8 offset)
    (answers : v6.echo_whole mem s.host now header offset made = ok host)
    (frees : reasm.Reassembly.free mem r1 i = ok free) :
    v6.reassembled mem s now i = ok ((.Done, none), { s with host, reasm := free }) := by
  subst read
  rw [at_.goes none_]
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, decode, quiet, bind_ok,
    upper]
  exact v6_step_bind answers (v6_step_bind frees rfl)

/-- It is a fragment itself. -/
theorem Rejoined6.fragment (read : decoded = .Ok header) {offset : Usize} (tail : header.tail = .Fragment offset) :
    v6.reassembled mem s now i = (do
      let (next, ip) ← v6.nested mem { s with reasm := r1 } now i slot.cast header offset
      ok ((.Done, next), ip)) := by
  subst read
  rw [at_.goes none_]
  simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, decode, quiet, bind_ok,
    tail]

end IpLayerV6
