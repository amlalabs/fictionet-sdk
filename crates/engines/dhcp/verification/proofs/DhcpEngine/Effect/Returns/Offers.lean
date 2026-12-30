import DhcpEngine.Effect.Returns.Read
import DhcpEngine.Effect.Returns.Servers
import DhcpEngine.Effect.Client.Acceptable
import DhcpEngine.Effect.Client.Collect

/-! # Every offer is checked in finite time, including changing view lengths -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

open DhcpEngineClient

private theorem server_returns (ops : Supplied read cl inst) (s : State) (server : U32) :
    Returns (Client.server_acceptable read cl inst s server) := by
  obtain ⟨bytes, view⟩ := ops.values s.values
  rw [Client.server_acceptable]
  cases s.config.acceptable_servers with
  | none => exact ⟨_, rfl⟩
  | some span =>
    obtain ⟨sl, sub, -⟩ := span_octets_spec bytes span
    simp only [view, sub, bind_ok]
    exact contains_returns sl server

private theorem check_parameters (ops : Supplied read cl inst) (m : Received B)
    (span : server.config.Span) (count : Usize) (s : State) (h : Bounds s n)
    (all : Bool) (i : Usize) :
    ReadResult n (Client.acceptable_loop read cl inst s m span count all i) := by
  rw [Client.acceptable_loop]
  split
  · obtain ⟨bytes, view⟩ := ops.values s.values
    obtain ⟨codes, sub, -⟩ := span_octets_spec bytes span
    simp only [view, sub, bind_ok]
    split
    · exact ⟨_, rfl, h⟩
    next present =>
      have lt : i.val < codes.val.length := by scalar_tac
      rw [DhcpEncode.slice_idx codes i lt, bind_ok]
      obtain ⟨⟨b, t⟩, run, ht⟩ := parameter_returns ops h m (codes.val[i.val]'lt)
      simp only [run, bind_ok, uncurry_apply_pair]
      split
      · obtain ⟨j, step, jv⟩ := ok_of_spec
          (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        rw [step, bind_ok]
        exact check_parameters ops m span count t ht all j
      · exact check_parameters ops m span count t ht false count
  · exact ⟨_, rfl, h⟩
termination_by count.val - i.val
decreasing_by all_goals scalar_tac

theorem acceptable_returns (ops : Supplied read cl inst) (h : Bounds c n) (m : Received B)
    (server : U32) (lease : Option Duration) :
    ReadResult n (Client.acceptable read cl inst c m server lease) := by
  obtain ⟨okServer, test⟩ := server_returns ops c server
  have duration : Returns (Client.lease_acceptable read cl inst c lease) := by
    cases lease <;> simp [Client.lease_acceptable, dur_le_eq, Returns]
  obtain ⟨okLease, check⟩ := duration
  obtain ⟨bytes, view⟩ := ops.values c.values
  obtain ⟨codes, sub, -⟩ := span_octets_spec bytes c.config.required_offer_parameters
  simp only [Client.acceptable, test, check, view, sub, bind_ok]
  split
  · split
    · exact check_parameters ops m _ _ c h true 0#usize
    · exact ⟨_, rfl, h⟩
  · exact ⟨_, rfl, h⟩

theorem collect_returns (ops : Supplied read cl inst) (h : Bounds c n) (m : Received B)
    (server : core.net.ip_addr.Ipv4Addr) : Finishes n (Client.collect read cl inst c m server) := by
  obtain ⟨⟨places, back⟩, borrow⟩ := ops.writeOffers c.offers
  have time := h.time
  have wait := h.collect
  obtain ⟨t, add, -⟩ := ok_of_spec
    (U64.add_spec (x := c.now) (y := c.config.collect_milliseconds) (by scalar_tac))
  suffices ∃ r, CollectRow c.offer_count places m server r by
    obtain ⟨⟨k, rows⟩, row⟩ := this
    cases atTime : c.choose_at with
    | none => exact ⟨_, (collect_effect read cl inst ..).mpr (.opened borrow row atTime add), h⟩
    | some t => exact ⟨_, (collect_effect read cl inst ..).mpr (.running borrow row atTime), h⟩
  by_cases lt : c.offer_count.val < places.val.length
  · obtain ⟨j, step, -⟩ := ok_of_spec
      (Usize.add_spec (x := c.offer_count) (y := 1#usize) (by scalar_tac))
    exact ⟨_, .written lt step⟩
  · exact ⟨_, .full lt⟩

end DhcpReturns
