import StackProofs.Acceptance.WrongUdpClose
import StackProofs.Effect.Iface.Asked

/-! # The close that `WrongUdpClose` refuses

`quiet` was never bound, and `serves` is bound to port 53. The program closes `quiet`, and the stack closes the place of
`serves`. The answers are written by hand: they are none of our code. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.Met

private def quiet : sockets.UdpHandle := ⟨1#u64, 0#u32⟩
private def serves : sockets.UdpHandle := ⟨2#u64, 1#u32⟩

open Classical in
private noncomputable def program : Program :=
  { limit := 1500#usize, now := 0, udps := [quiet, serves], port := put (fun _ => none) serves (some (1#usize, 53#u16)) }

example {s r now denied g'} :
    ¬ TellsUdp s r StackEffect.noAddressing now denied [] [.closed 1#usize] program g' (.udpClose quiet (.Ok ())) :=
  closes_another_refuted (by simp [program, put, quiet, serves]) (by decide) (List.mem_singleton_self _)

end StackAccept.Met
