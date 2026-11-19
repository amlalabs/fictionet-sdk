import IpRustFinish4

/-! # `packet4`'s step theorem

`receive::Ip::packet4` on any IPv4 packet (RFC 791 3.2, RFC 1122 3.2.1 and
3.2.2, RFC 815): it takes the packet and is a spec step. This file joins the
fragment arm (`fragment4_refines`) to `packet4_refines_of_open`; the one input
left open is the Fragmentation Needed arm of `dispatch4` (`tooBig4`,
RFC 1191 6.2). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section Step

variable {B : Type} (bytes : B → List U8)

/-- `packet4_refines_of_open` with the fragment arm proved: every fragment
goes to `fragment4_refines`, with the `dispatch4` arms built from the proved
Echo Request and Redirect arms, `Kept.pathNormal` and `tooBig4`. What is left
open is the Fragmentation Needed arm (`tooBig4`). -/
theorem packet4_refines_of_too_big4 {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) (packet : B)
    (link : types.LinkCast) (serial : s.next_serial.val + 1 < 2 ^ 64)
    (tooBig4 : Icmp4Arm bytes inst s m (fun p => FictionetSpec.Ip.byteAt p 0 = 3 ∧
      FictionetSpec.Ip.byteAt p 1 = 4 ∧ (conf s.config Q S F H).discover4 = true)) :
    ∃ s', receive.Ip.packet4 inst s packet link = ok (true, s') ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s' :=
  packet4_refines_of_open bytes laws s m rel kept packet link serial tooBig4
    (fun ihl total wf addressed clean fragmented ihlV totalV =>
      fragment4_refines bytes laws s m rel kept packet ihl total link
        ⟨wf, addressed, clean, fragmented, ihlV, totalV⟩
        (dispatch4_arms bytes laws s m rel serial kept.pathNormal
          (echo4_arm_proved bytes laws s m rel) (redirect4_arm bytes laws s m rel) tooBig4))

end Step

end IpRust

#print axioms IpRust.packet4_refines_of_too_big4
