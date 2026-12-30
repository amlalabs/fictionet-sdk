import DnsEngine.Top.Loaded.AcceptedReason
import DnsEngine.Top.Loaded.RefusedReason

/-! # The server that runs refuses a load only for a reason -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderStore

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- Whatever a program did before, the server refuses a load only for a reason that is true, and accepts it only if there is none. The only thing
asked is that the memory of its tables is lawful. -/
theorem engine_refuses_for_a_reason (hlaw : DnsResponderArena.MemoryLawful MI) : RefusedForAReason (engine MI) where
  zone given _ origin result call := by
    refine ⟨_, (tables hlaw given).serves, ?_⟩
    cases result with
    | Ok => exact zone_accepted hlaw given origin call
    | Err => exact explained_err (zone_reason hlaw given origin call)
  record given _ _ owner result call := by
    refine ⟨_, (tables hlaw given).serves, ?_⟩
    cases result with
    | Ok => exact record_accepted hlaw given owner call
    | Err => exact explained_err (record_reason hlaw given owner call)
  block given blocked isName result call := by
    refine ⟨_, (tables hlaw given).serves, ?_⟩
    cases result with
    | Ok =>
      obtain ⟨_, good, _⟩ := (tables hlaw given).good
      obtain ⟨n, named⟩ := isName
      cases (block_out MI hlaw (good.toW MI none) named call).answer with
      | taken noData => exact fun _ ⟨mem, below⟩ => noData _ mem (nameOf_eq named ▸ below)
    | Err => exact explained_err (block_reason hlaw given isName call)

end DnsLoaded
