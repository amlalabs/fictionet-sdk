import DhcpEngine.Effect.Returns.Actions
import DhcpEngine.Effect.Client.Apply
import DhcpEngine.Effect.Client.Probe
import DhcpEngine.Effect.Client.Renewable
import DhcpEngine.Effect.Client.Command

/-! # Commands, address probes and refusals return with a valid clock -/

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
open DhcpAddress (num)

theorem checked_counters (clock : Clock c) :
    Client.within read cl inst c = ok false ∨
    (Client.within read cl inst c = ok true ∧ Bounds c 0) := by
  rw [within_eq]
  by_cases h : ((decide (c.now ≤ 4611686018427387904#u64) &&
      decide (c.entropy_index ≤ 4611686018427387904#u64)) &&
      decide (c.tries ≤ 4611686018427387904#u64)) = true
  · exact .inr ⟨congrArg ok h, counters clock h⟩
  · exact .inl (congrArg ok (Bool.eq_false_iff.mpr h))

private theorem probe_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Clock c) (e : E) (addr : core.net.ip_addr.Ipv4Addr) (r : ProbeResult) :
    Port (Client.checked_address read cl inst source c e addr r) := by
  have effect := probe_effect read cl inst source c e addr
  rcases checked_counters (read := read) (cl := cl) (inst := inst) h with refused | ⟨valid, b⟩
  · exact ⟨_, (effect r _).mpr (.refused refused), h⟩
  cases checks : probeChecks c addr with
  | false => exact ⟨_, (effect r _).mpr (.other valid checks), h⟩
  | true =>
    obtain ⟨room, out⟩ := output_room_returns ops c
    cases room with
    | false => exact ⟨_, (effect r _).mpr (.busy valid checks out), h⟩
    | true =>
      cases r with
      | Clear =>
        obtain ⟨s, bind, hs⟩ := bind_returns ops b
        obtain ⟨t, pump, ht⟩ := pump_returns ops draws hs (by decide) e
        exact ⟨_, (effect _ _).mpr (.clear valid checks out bind pump), ht.toTimesFit⟩
      | InUse =>
        obtain ⟨s, decline, hs⟩ := decline_returns ops draws b (by decide) e
        obtain ⟨t, pump, ht⟩ := pump_returns ops draws hs (by decide) e
        exact ⟨_, (effect _ _).mpr (.in_use valid checks out decline pump), ht.toTimesFit⟩

private theorem apply_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c 0) (e : E) (cmd : Command B) :
    ∃ r, Client.apply read cl inst source c e cmd = ok r ∧ Bounds r.2 2 := by
  have effect := apply_effect read cl inst source c e
  have skip := Bounds.more h (k := 2) (by decide)
  cases cmd with
  | Boot saved =>
    by_cases hp : c.phase = .Stopped
    · obtain ⟨s, run, b⟩ := boot_returns ops draws h (by decide) e saved
      exact ⟨_, (effect _ _).mpr (.boot hp run), Bounds.more b (by decide)⟩
    · exact ⟨_, (effect _ _).mpr (.boot_refused hp), skip⟩
  | NetworkChanged =>
    let s : State := { c with lease := none }
    have hs : Bounds s 0 := h
    cases lease : c.lease with
    | none =>
      obtain ⟨t, run, b⟩ := boot_returns ops draws hs (by decide) e none
      exact ⟨_, (effect _ _).mpr (.network_none lease run), Bounds.more b (by decide)⟩
    | some l =>
      obtain ⟨t, notice, ht⟩ := notice_returns ops hs (.StopAddress l.configuration.address)
      obtain ⟨u, run, b⟩ := boot_returns ops draws ht (by decide) e (some l)
      exact ⟨_, (effect _ _).mpr (.network_some lease notice run), Bounds.more b (by decide)⟩
  | Inform addr =>
    by_cases hp : c.phase = .Stopped
    · have host := DhcpEngineValues.host_address_spec (num addr)
      cases heq : Dhcp.hostAddress (UInt32.ofNat (num addr).val) with
      | false => exact ⟨_, (effect _ _).mpr (.inform_not_host hp (host.trans (congrArg ok heq))), skip⟩
      | true =>
        obtain ⟨s, run, b⟩ := start_inform_returns ops draws h (by decide) e addr
        exact ⟨_, (effect _ _).mpr (.inform hp (host.trans (congrArg ok heq)) run), b⟩
    · exact ⟨_, (effect _ _).mpr (.inform_refused hp), skip⟩
  | RenewEarly =>
    by_cases renew : c.phase = Phase.Bound ∧ c.lease.isSome = true
    · obtain ⟨s, run, b⟩ := begin_returns ops draws h (by decide) e false
      exact ⟨_, (effect _ _).mpr (.renew
        ((renewable_effect read cl inst c true).mpr (by simp [renew])) run), b⟩
    · exact ⟨_, (effect _ _).mpr (.renew_refused
        ((renewable_effect read cl inst c false).mpr (by simp [renew]))), skip⟩
  | Release =>
    cases lease : c.lease with
    | none => exact ⟨_, (effect _ _).mpr (.release_refused lease), skip⟩
    | some l =>
      obtain ⟨s, run, b⟩ := release_returns ops draws h (by decide) e
      exact ⟨_, (effect _ _).mpr (.release lease run), Bounds.more b (by decide)⟩

theorem above_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Clock c) (e : E) (input : Application B) :
    Port (Client.take_above read cl inst source c e input) := by
  unfold Client.take_above
  cases input with
  | Probe addr r => exact probe_returns ops draws h e addr r
  | Command cmd =>
    rcases checked_counters (read := read) (cl := cl) (inst := inst) h with refused | ⟨valid, b⟩
    · simp only [Client.instruct, refused, bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, h⟩
    obtain ⟨room, out⟩ := output_room_returns ops c
    obtain ⟨⟨a, s⟩, run, hs⟩ := apply_returns ops draws b e cmd
    simp only [Client.instruct, valid, out, run, bind_ok, uncurry_apply_pair, ↓reduceIte]
    split
    · cases a with
      | Consumed => exact after_pump ops draws (c := s) hs (by decide) e Answer.Consumed
      | Busy | Refused => exact ⟨_, rfl, hs.toTimesFit⟩
    · exact ⟨_, rfl, h⟩

end DhcpReturns
