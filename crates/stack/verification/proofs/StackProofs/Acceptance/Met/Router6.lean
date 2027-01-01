import StackProofs.Acceptance.HeldBack.Host
import StackProofs.Acceptance.WrongRouter6
import StackProofs.Effect.Iface.Asked

/-! # A host that `second_default_refuted` refuses

The example applies the theorem to what one program saw, so its premises hold together. It is written by hand: it is no run of our
code. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.Met

/-- The host asked for the first router, and both routers told their addresses. -/
private def program : Program where
  limit := 1500#usize
  now := 0
  routes := [defaultBy 7#u8, defaultBy 8#u8]
  sent := [(0, question)]
  got := bothCame.map (0, ·)

/-- The host has 2001:db8::1/64. -/
private def step : Step where
  call := .other
  now := 0
  read := []
  wrote := []
  refused := []
  addressing := { StackEffect.noAddressing with
    v6 := Array.make 8#usize (⟨0x20010db8000000000000000000000001#u128, 64#u8⟩ :: List.replicate 7 ⟨0#u128, 0#u8⟩)
    n6 := 1#usize }

example {r more} : ¬ RightStation6 HeldBack.settings program r more step [] (datagram6 8#u8) (global 1#u8 5#u8) :=
  second_default_refuted (by decide +kernel) rfl rfl rfl

end StackAccept.Met
