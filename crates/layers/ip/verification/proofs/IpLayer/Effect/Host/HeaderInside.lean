import IpLayer.Effect.Host.HeaderFor

/-! # `Ip::header_inside`, the one place proofs read it

It gives the header of a datagram to the host itself: the one of `header_local`, with a payload no longer than the host
receives. That length is the first of the two sizes that `max_sizes4` and `max_sizes6` name (`InsideMost`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

/-- `most` octets are the longest payload that the host receives of a datagram to `destination`. -/
inductive InsideMost (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (tos : U8) : fictionet_core.addresses.Address → U32 → Prop
  | v4 {d : Std.Array U8 4#usize} {most sends : U32}
      (sizes : Ip.max_sizes4 mem s s.host.now (0#u32, core.num.U32.from_be_bytes d, tos) = ok (most, sends)) :
      InsideMost s tos (.V4 d) most
  | v6 {d : Std.Array U8 16#usize} {most sends : U32}
      (sizes : Ip.max_sizes6 mem s (core.num.U128.from_be_bytes d) = ok (most, sends)) : InsideMost s tos (.V6 d) most

theorem header_inside_effect (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (r) :
    Ip.header_inside mem s send = ok r ↔
      ∃ most, InsideMost mem s send.tos send.destination most ∧ HeaderLocalRun mem s.host send most r := by
  simp only [← header_local_effect]
  unfold Ip.header_inside
  rcases send with ⟨_, destination, _⟩
  cases destination <;> simp only [lift, bind_ok, Library.bind_eq_ok]
  all_goals
    constructor
    · rintro ⟨_, ⟨⟨most, _⟩, sizes, same⟩, run⟩
      cases Library.ok_inj same
      exact ⟨most, by constructor; exact sizes, run⟩
    · rintro ⟨most, inside, run⟩
      cases inside with | _ sizes => exact ⟨_, ⟨_, sizes, rfl⟩, run⟩

end IpEffect
