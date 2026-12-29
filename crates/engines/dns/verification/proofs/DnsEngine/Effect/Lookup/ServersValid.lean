import FictionetEngineDns
import CoreProofs.Lemmas.AddressSame
import DnsEngine.Effect.Lookup.ServerValid
import DnsEngine.Effect.Table.Any
import CoreProofs.Lemmas.Loop.For
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Lib.Bind

/-! # `lookup::servers_valid`, the one place proofs read it

The first `count` servers (at most `S`) are valid and distinct: each has a
port other than zero and is the same endpoint as none before it.

`servers_valid_eq` states what it does; this file is the only one that unfolds
`lookup.servers_valid`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib
open fictionet_core.addresses
open Loop

set_option autoImplicit false

namespace DnsEffect.Lookup

open DnsEffect.Table

variable {S : Usize}

/-- Server `i` is valid and the same as none before it. -/
def serverOk (servers : Array Endpoint S) (i : Nat) : Bool :=
  decide (0 < (servers.val.getD i NO_ENDPOINT).port.val) &&
    decide (servers.val.getD i NO_ENDPOINT ∉ servers.val.take i)

/-- The first `count` servers (at most `S`) are valid and distinct. -/
def serversOk (servers : Array Endpoint S) (count : Usize) : Bool :=
  (List.range (min count.val S.val)).all (serverOk servers)

private theorem loop_eq (servers : Array Endpoint S) (count : Usize) (at_ : Usize) :
    lookup.servers_valid_loop servers count at_ =
      ok ((List.range' at_.val (min count.val S.val - at_.val)).all
        (serverOk servers)) := by
  unfold lookup.servers_valid_loop
  have hsl : servers.val.length = S.val := servers.property
  by_cases hc : at_ < count
  · have hcv : at_.val < count.val := hc
    obtain ⟨at1, hat1, hv⟩ := loopIndex_next at_ count hcv
    have ih := loop_eq servers count at1
    rw [hv] at ih
    simp only [hc, ↓reduceIte]
    by_cases hs : at_ < S
    · have hsv : at_.val < S.val := hs
      have hl : at_.val < servers.val.length := by omega
      have hidx : Array.index_usize servers at_ = ok (servers.val[at_.val]'hl) :=
        index_live servers at_ hsv
      have hget : servers.val.getD at_.val NO_ENDPOINT = servers.val[at_.val]'hl := by
        simp [List.getD, List.getElem?_eq_getElem hl]
      have hany : table.any table.SameEndpoint.Insts.Fictionet_engine_dnsTableTestEndpoint servers
          at_ (servers.val[at_.val]'hl) =
          ok (decide (servers.val[at_.val]'hl ∈ servers.val.take at_.val)) := by
        rw [any_eq _ _ _ _ (fun e => decide (e = servers.val[at_.val]'hl))
          (fun e _ => AddressSame.endpoint_eq e _)]
        exact congrArg ok (Bool.eq_iff_iff.mpr (by simp [live]))
      have hok : serverOk servers at_.val = (decide (0 < (servers.val[at_.val]'hl).port.val) &&
          decide (servers.val[at_.val]'hl ∉ servers.val.take at_.val)) := by
        rw [serverOk, hget]
      rw [range_from_cons _ _ (by omega), List.all_cons]
      simp only [hok, hs, ↓reduceIte, hidx, bind_ok, server_valid_eq]
      by_cases port : 0 < (servers.val[at_.val]'hl).port.val
      · by_cases seen : servers.val[at_.val]'hl ∈ servers.val.take at_.val <;>
          simp [port, seen, hany, hat1, ih]
      · simp [port]
    · have hsv : S.val ≤ at_.val := by scalar_tac
      simp only [hs, ↓reduceIte, hat1, bind_ok, ih]
      rw [range_from_nil _ _ (by omega), range_from_nil _ _ (by omega)]
  · have hcv : count.val ≤ at_.val := by scalar_tac
    rw [range_from_nil _ _ (by omega)]
    simp [hc]
termination_by count.val - at_.val
decreasing_by all_goals omega

/-- The effect of `lookup::servers_valid`. -/
theorem servers_valid_eq (servers : Array Endpoint S) (count : Usize) :
    lookup.servers_valid servers count = ok (serversOk servers count) := by
  unfold lookup.servers_valid serversOk
  rw [loop_eq servers count 0#usize]
  simp [List.range_eq_range']

end DnsEffect.Lookup
