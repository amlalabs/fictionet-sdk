import FictionetLayerLink

/-! # `Link::wrap` (the `Layer` impl), the one place proofs read it

On a bare IP medium `wrap` writes nothing and changes nothing. On Ethernet
it reads the hop's link address for sending (`destination_for_send`, which
may remember the IPv4 slot it found) and, when there is one, writes the
header (`wrap_resolved`). Straight-line: `wrap_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- The effect of `Link::wrap`. -/
theorem wrap_eq {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (rq : fictionet_interface_packets.Frame U32)
    (out : Slice U8) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now rq out =
      (match s.medium with
       | .Ip => ok (s, out)
       | .Ethernet => (do
          let (o, s1) ← Link.destination_for_send mem s rq.next_hop
          match o with
          | none => ok (s1, out)
          | some dst => Link.wrap_resolved mem s1 now rq dst out)) := by
  cases s with
  | mk medium =>
    cases medium with
    | Ip =>
      unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      simp only [Std.bind_ok]
      rfl
    | Ethernet =>
      unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      simp only [Std.bind_ok]
      rfl

/-- On a bare IP medium `wrap` writes nothing and changes nothing. -/
theorem wrap_ip {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (ip : s.medium = .Ip) (now : U64)
    (rq : fictionet_interface_packets.Frame U32) (out : Slice U8) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now rq out =
      ok (s, out) := by
  rw [wrap_eq, ip]

end LinkEffect
