import IpRustFinish6Walk
import IpRustTooBig6

/-! # `packet6`'s step theorem

`receive6::Ip::packet6` takes every IPv6 packet and is a spec step
(`packet6_refines`): the walk, every row of a Fragment header
(`fragment6_open`), the Packet Too Big arm (`too_big6_arm`) and the Echo
Request arm, a request carried in a jumbogram (RFC 2675) included
(`echo6_arm`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section Step6

variable {B : Type} (bytes : B → List U8)

/-- RFC 8200 3, 4, 4.5 and 5, RFC 4443, RFC 8201 4, RFC 2675: `packet6`
takes every IPv6 packet and is a spec step, in the form `steps_of_open`
takes. -/
theorem packet6_refines {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) :
    ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
      IpSpec.Kept (conf s.config Q S F H) m → ∀ (b : B) (group : Bool),
      s.next_serial.val + 1 < 2 ^ 64 →
      ∃ s', receive6.Ip.packet6 inst s b group = ok (true, s') ∧
        LowerStep bytes s m (.packet6 (octets (bytes b)) group) s' :=
  fun s m rel kept b group serial =>
    packet6_refines_of_arms bytes laws s m rel kept b group serial (too_big6_arm bytes laws)

end Step6

end IpRust

#print axioms IpRust.packet6_refines
