import StackProofs.Acceptance.WrongUdpAnswer
import StackProofs.Acceptance.WrongUdpClose
import StackProofs.Effect.Iface.Asked

/-! # The closes that `WrongUdpClose` and `WrongUdpAnswer` refuse

`quiet` was never bound, and `serves` is bound to port 53. The answers are written by hand: they are none of our code. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.Met

private def quiet : sockets.UdpHandle := ⟨1#u64, 0#u32⟩
private def serves : sockets.UdpHandle := ⟨2#u64, 1#u32⟩

open Classical in
private noncomputable def program : Program :=
  { limit := 1500#usize, now := 0, udps := [quiet, serves], port := put (fun _ => none) serves (some (1#usize, 53#u16)) }

/-- The program closes `quiet`, and the stack closes the place of `serves`. -/
example {s r now denied g'} :
    ¬ TellsUdp s r StackEffect.noAddressing now denied [] [.closed 1#usize] program g' (.udpClose quiet (.Ok ())) :=
  closes_another_refuted (by simp [program, put, quiet, serves]) (by decide) (List.mem_singleton_self _)

/-- A poll closes `serves`, and a datagram comes before UDP's answer. -/
example {s r now denied out came answer asked} :
    ¬ TellsUdp s r StackEffect.noAddressing now denied []
      (udpCalls [.above (.call (.inl (.inl (.Close 1#usize, out)))), .below came, answer]) program program
      (.poll asked .SocketStateChanged) :=
  hidden_close_refuted

/-- The program closes `serves`, and UDP answers that it closed the place of `quiet`. -/
example {s r now denied out out'} :
    ¬ TellsUdp s r StackEffect.noAddressing now denied [] (udpCalls [.above (.call (.inl (.inl (.Close 1#usize, out)))),
      .up (.answer (.inl (.inl (some (.Closed 0#usize), out'))))]) program (program.withoutUdp serves)
      (.udpClose serves (.Ok ())) :=
  closed_another_refuted (by decide)

end StackAccept.Met
