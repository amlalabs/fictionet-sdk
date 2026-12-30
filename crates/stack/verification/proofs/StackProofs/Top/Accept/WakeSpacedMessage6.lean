import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.NoRequestYet6Ceiling
import StackProofs.Top.Accept.PutOffByRecords6

/-! # An owed IPv6 message cannot stop waiting during a rest -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop IpLayerWire StackGlue.Poll
open FictionetSpec.Ip (beNat)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackAccept

private theorem ipv6_octets {octets : List UInt8} (six : octets.length = 16) :
    ∃ hop : Std.Array U8 16#usize, octets = addrOf (.V6 hop) := by
  let address := U128.ofNatCore (beNat octets 0 16) (beNat_lt octets 0 16)
  refine ⟨core.num.U128.to_be_bytes address, ?_⟩
  have value : address.val = beNat octets 0 16 := UScalar.ofNatCore_val_eq _
  rw [(addrOf_v6 address).2, value]
  exact (beNat_of_wire_length octets 16 six).symm

/-- At a later rest, the saved IPv6 hop waits for Link or is still too early
to request. A rest at or beyond the never-wake time needs an open lookup. -/
theorem wakeSpacedMessage6 {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat}
    {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
    (stood : Stood o s n state m g r) {t : Nat} (rest : AtRest state t)
    {wake : U64} (woke : (ipTakes p.ip).LayerInst.wake state.ifaceState.stack.ip = ok wake)
    {octets : List UInt8} (six : octets.length = 16)
    (pending : ∀ u : U64, u.val < wake.val → PutOff state.ifaceState.stack.ip u octets)
    (source : FictionetSpec.Ip.Host.multicast6 octets = false →
      ¬ LinkLayerTop.NoneAssigned6 state.ifaceState.stack.link) :
    LinkWaits s r octets ∨ NoRequestYet s r t octets := by
  obtain ⟨hop, named⟩ := ipv6_octets six
  have maxValue : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have cap : min t (U64.max - 1) < U64.max := by rw [maxValue]; omega
  let u := U64.ofNatCore (min t (U64.max - 1)) (by scalar_tac)
  have value : u.val = min t (U64.max - 1) := UScalar.ofNatCore_val_eq _
  have small : u.val < U64.max := value.symm ▸ cap
  have uRest : AtRest state u.val := by
    have clock : state.ifaceState.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val :=
      stood.with_.reached.lower.maxTime
    rw [max_instant_ms_val] at clock
    refine ⟨?_, fun selected ran => (rest.past selected ran).imp_right (Nat.lt_of_le_of_lt ?_)⟩
    · rw [value, maxValue]
      exact le_min rest.clock (by omega)
    · rw [value]
      exact min_le_left _ _
  obtain ⟨_, ip, _, _, read, past⟩ := (uRest.lower stood.with_.reached stood.with_.table.ready).layers stood.with_.reached
  have same := Library.ok_inj (read.symm.trans woke)
  have early : u.val < wake.val := same ▸ (past.elim (small.trans_eq ·.symm) id)
  have put := pending u early
  have waits : LinkWaits s r octets ∨ NoRequestYet s r u.val octets :=
    named.symm ▸ put_off_waits6 stood (stood.lower uRest) small (named ▸ put) (named ▸ source)
  by_cases inside : t < U64.max
  · have same : u.val = t := by rw [value, min_eq_left (by omega)]
    exact same ▸ waits
  · have end_ : u.val = U64.max - 1 := by rw [value, min_eq_right (by omega)]
    exact .inl (waits.resolve_right fun blocked => no_request_yet6_at_ceiling stood six (end_ ▸ blocked))

#print axioms wakeSpacedMessage6

end StackAccept
