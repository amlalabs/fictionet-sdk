import StackProofs.Acceptance.HeldBack.Host
import StackProofs.Acceptance.WrongFirstHop
import StackProofs.Effect.Iface.Asked

/-! # Polls that the theorems on a reply's first hop refuse

Each example applies a theorem of `WrongFirstHop` to one poll, so its premises hold together. The polls are written by hand: they
are no runs of our code. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open HeldBack (settings)

private def program (router : Std.Array U8 4#usize) : Program where
  limit := 1500#usize
  now := 0
  since := some []
  routes := [wayBack router]

/-- The host has 192.0.2.1/24 and 198.51.100.1/24. -/
private def addressing : iface.Addressing :=
  { StackEffect.noAddressing with
    v4 := Array.make 8#usize (⟨0xc0000201#u32, 24#u8⟩ :: ⟨0xc6336401#u32, 24#u8⟩ :: List.replicate 6 ⟨0#u32, 0#u8⟩)
    n4 := 2#usize }

private def poll (wrote : List (List U8)) : Step where
  call := .other
  now := 0
  read := [asksAcross]
  wrote := wrote
  refused := []
  addressing := addressing

private theorem asks_once (router : Std.Array U8 4#usize) (wrote : List (List U8)) :
    AsksOnce settings (program router) (poll wrote) router where
  medium := rfl
  mtu := (by decide : 28 ≤ min 1500 1500)
  since := rfl
  groups := rfl
  addrs := rfl
  got := rfl
  routes := rfl
  held := rfl
  read := rfl
  refused := rfl

example : ∀ router ∈ broadcastRouters, ¬ MessagesAnswered settings (program router) (poll [repliesAcross]) :=
  fun router broadcast => by_broadcast_refuted broadcast (asks_once router _) rfl

example : ¬ MessagesAnswered settings (program station254) (poll []) :=
  silent_refuted (asks_once _ _) rfl

end StackAccept
