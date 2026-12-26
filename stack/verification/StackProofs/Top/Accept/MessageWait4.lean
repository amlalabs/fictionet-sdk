import StackProofs.Top.Accept.AtRestIp
import StackProofs.Top.Accept.PutOffByRecords

/-! # The IPv4 hop of an IP message at rest -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat}
  {state : p.State} {m : PublicModel p} {g : Program} {r : Records} {from_ : Int}

/-- The first owed IPv4 message still has a lookup, or its hop waits before IP's current wake. -/
theorem message_wait4 (stood : Stood o s n state m g r) (rest : AtRest state (msOf from_)) :
    ∃ wake, (StackDriven.Prepare.ipTakes p.R p.MB).LayerInst.wake state.ifaceState.stack.ip = ok wake ∧
      msOf from_ < wake.val ∧
      IpNow s r fun st => ∀ f more, st.q.owed = f :: more →
        ∀ hop : Std.Array U8 4#usize, f.nextHop = IpLayerWire.addrOf (.V4 hop) →
          ∃ start : U64, start.val = msOf from_ ∧
            (StillAsks state.ifaceState.stack.link (core.num.U32.from_be_bytes hop) start ∨
              ∀ u : U64, u.val < wake.val →
                WaitsUntil state.ifaceState.stack.link (core.num.U32.from_be_bytes hop) u) := by
  obtain ⟨start, at_, small⟩ := time_of_ms from_
  obtain ⟨_, wake, _, _, woke, past⟩ := rest.lower_layers stood.with_.reached stood.with_.table.ready
  have early : msOf from_ < wake.val := by omega
  obtain ⟨st, run, pending⟩ := stood.with_.reached.controlled
  refine ⟨wake, woke, early, st, ?_, fun f more owed hop same => ⟨start, at_, ?_⟩⟩
  · unfold ipStart
    rw [stood.with_.holds.ip, stood.with_.records.ipLog]
    exact run.any_start
  have lookup {u : U64} (before : u.val < wake.val) :=
    stood.link.putOff.waits hop u
      (same ▸ (pending f more u wake owed woke (by exact before)).resolve_right (put_off_named stood))
  by_cases asks : LinkLayerTop.LookupOwed state.ifaceState.stack.link (core.num.U32.from_be_bytes hop)
  · exact .inl (.inr asks)
  · exact .inr fun u before => (lookup before).resolve_right (asks ∘ And.left)

#print axioms message_wait4

end StackAccept
