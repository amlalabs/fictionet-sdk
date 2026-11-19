import DhcpClientRead

/-! # A concrete configuration and entropy source

A concrete Rust configuration corresponds to a sound spec configuration,
the translated `Client.new` makes a client `Related` to the spec start
state, and a concrete Rust entropy source meets `EntropyRel` for a spec
source. `DhcpClientRuns` drives a client built from them through the
step theorems. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

namespace Examples

def vec {α : Type} (l : List α) (h : l.length ≤ Usize.max) : alloc.vec.Vec α := .from l h

/-- An Ethernet interface with the default Host Requirements fallback. -/
def config : ClientConfig where
  htype := 1#u8
  hw_addr := vec [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] (by scalar_tac)
  client_id := none
  prl := some (vec [1#u8, 3#u8, 6#u8] (by scalar_tac))
  vendor_class := none
  requested_ip := none
  requested_lease := none
  known_server := none
  maximum_size := 1500#u16
  can_receive_unconfigured_unicast := false
  defaults := vec [] (by scalar_tac)
  host := HostContext.mk true true true true 7200#u32
  recognized_vendors := vec [] (by scalar_tac)
  acceptable_servers := none
  required_offer_parameters := vec [] (by scalar_tac)
  minimum_offer_lease := .Seconds 0#u32
  collect_milliseconds := 0#u64
  request_attempts := 4#u64
  reboot_fallback := true
  transaction_identifiers := .Random
  retransmission_identifiers := .Reuse

/-- The same interface in the spec, with four offers and sixteen outputs. -/
def spec : DhcpEngineSpec.ClientConfig where
  htype := 1
  hwAddr := [2, 0, 0, 0, 0, 1]
  clientId := none
  prl := some [1, 3, 6]
  vendorClass := none
  requestedIp := none
  requestedLease := none
  knownServer := none
  maximumSize := 1500
  canReceiveUnconfiguredUnicast := false
  defaults := []
  recognizedVendors := []
  acceptableServers := none
  requiredOfferParameters := []
  minimumOfferLease := .seconds 0
  collectMilliseconds := 0
  requestAttempts := 4
  rebootFallback := true
  offerCapacity := 4
  outputCapacity := 16

theorem corresponds : Configures 4#usize 16#usize config spec where
  defaults := rfl
  host := ⟨rfl, rfl, rfl, rfl, rfl⟩
  htype := rfl
  hwAddr := rfl
  clientId := rfl
  prl := rfl
  vendorClass := rfl
  requestedIp := rfl
  requestedLease := rfl
  knownServer := rfl
  maximumSize := rfl
  unicast := rfl
  recognizedVendors := rfl
  acceptableServers := rfl
  requiredOfferParameters := rfl
  minimumOfferLease := rfl
  collectMilliseconds := rfl
  requestAttempts := rfl
  rebootFallback := rfl
  transactionIdentifiers := rfl
  retransmissionIdentifiers := rfl
  initialRetry := rfl
  retry := rfl
  offerCapacity := rfl
  outputCapacity := rfl

theorem spec_sound : spec.Sound := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    DhcpEngineSpec.ClientCapacity.recommended_sound,
    DhcpEngineSpec.ClientCapacity.recommended_interval, by decide, by simp [spec],
    by simp [spec], by decide, by decide, by decide⟩

/-- The configuration is within the constructor's machine limits. -/
theorem spec_supported : Supported spec :=
  ⟨spec_sound, by decide, by simp [spec]; scalar_tac⟩

/-- Every index draws the same word and the bottom of every range. -/
def entropy : Entropy Unit where
  word := fun _ _ => ok 0x12345678#u32
  bounded := fun _ _ _ => ok 0#u64

def source : DhcpEngineSpec.Entropy where
  word := fun _ => 0x12345678
  bounded := fun _ n => ⟨0, Nat.zero_lt_succ n⟩

theorem entropy_rel : EntropyRel entropy () source where
  word := fun _ => ⟨0x12345678#u32, rfl, rfl⟩
  bounded := fun _ _ => ⟨0#u64, rfl, rfl⟩

/-- The translated constructor makes a client for the configuration, and
it stands for the spec start state. -/
theorem new_related {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (msg : Received B → DhcpEngineSpec.Message) :
    ∃ s, Client.new 4#usize 16#usize inst cl config = ok (some s) ∧ Related msg spec s {} := by
  obtain ⟨r, hr, hm⟩ := new_configured 4#usize 16#usize inst cl msg config spec corresponds
  cases r with
  | none => exact absurd spec_supported hm
  | some s => exact ⟨s, hr, hm.1⟩

/-- The same interface with a one-hour keepalive interval, under RFC 1122
section 4.2.3.6's two hours: `new` refuses it. -/
theorem new_short {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) :
    Client.new 4#usize 16#usize inst cl
      { config with host := HostContext.mk true true true true 3600#u32 } = ok none :=
  new_short_keepalive 4#usize 16#usize inst cl _ (by simp)

#print axioms new_related
#print axioms new_short

end Examples

end DhcpClient
