import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.AtRestIp
import StackProofs.Top.Accept.OwedSource6
import StackProofs.Top.Accept.PutOffByRecords

/-! # The hop of an IP message at rest -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerTop StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat}
  {state : p.State} {m : PublicModel p} {g : Program} {r : Records} {from_ : Int}

/-- Read the native saved hop, the IPv4 wait, and the IPv6 source from the same
message at the head of IP's queue. -/
theorem message_wait4 (stood : Stood o s n state m g r) (rest : AtRest state (msOf from_)) :
    ∃ wake, (StackDriven.Prepare.ipTakes p.ip).LayerInst.wake state.ifaceState.stack.ip = ok wake ∧
      msOf from_ < wake.val ∧
      IpNow s r fun st => ∀ f more, st.q.owed = f :: more →
        (∀ u : U64, u.val < wake.val → PutOff state.ifaceState.stack.ip u f.nextHop) ∧
        (∀ hop : Std.Array U8 4#usize, f.nextHop = IpLayerWire.addrOf (.V4 hop) →
          ∃ start : U64, start.val = msOf from_ ∧
            (StillAsks state.ifaceState.stack.link (core.num.U32.from_be_bytes hop) start ∨
              ∀ u : U64, u.val < wake.val →
                WaitsUntil state.ifaceState.stack.link (core.num.U32.from_be_bytes hop) u)) ∧
        (f.nextHop.length = 16 → FictionetSpec.Ip.Host.multicast6 f.nextHop = false →
          ¬ NoneAssigned6 state.ifaceState.stack.link) := by
  obtain ⟨start, at_, small⟩ := time_of_ms from_
  obtain ⟨_, wake, _, _, woke, past⟩ := (rest.lower stood.with_.reached stood.with_.table.ready).layers stood.with_.reached
  have early : msOf from_ < wake.val := by omega
  obtain ⟨st, run, pending⟩ := stood.with_.reached.controlled
  refine ⟨wake, woke, early, st, ?_, fun f more owed => ?_⟩
  · unfold ipStart
    rw [stood.with_.holds.ip, stood.with_.records.ipLog]
    exact run.control.any_start
  · have saved (u : U64) (early : u.val < wake.val) : PutOff state.ifaceState.stack.ip u f.nextHop :=
      (pending f more u wake owed woke early).resolve_right (put_off_named stood)
    refine ⟨saved, fun hop same => ⟨start, at_, ?_⟩, fun six single =>
      (stood.assigned (stood.link.putOff.ethernet (saved start (at_ ▸ early)))).owed_source6 stood.with_.reached run
        (owed ▸ .head _) six single⟩
    have lookup {u : U64} (before : u.val < wake.val) :=
      stood.link.putOff.waits not_false hop u
        (same ▸ saved u before)
    by_cases asks : LinkLayerTop.LookupOwed state.ifaceState.stack.link (core.num.U32.from_be_bytes hop)
    · exact .inl (.inr asks)
    · exact .inr fun u before => (lookup before).resolve_right (asks ∘ And.left)

#print axioms message_wait4

end StackAccept
