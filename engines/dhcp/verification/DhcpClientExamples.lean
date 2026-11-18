import DhcpClientExpiry
import DhcpDecode

/-! # A concrete run meets the hypotheses

`msgOf` is the spec's reading of a received message: the protocol's
reading of its payload (`DhcpDecode.messageOf`), projected by `ofWire`.

The rest shows the refinement theorems are not vacuous: a concrete Rust
configuration corresponds to a sound spec configuration; the translated
`Client.new` makes a client `Related` to the spec start state; a concrete
Rust entropy source meets `EntropyRel` for a spec source; and the
translated `Client.fire` on the new client meets every hypothesis of
`fire_expiry` and takes the spec's `ClientPump.done`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

/-- The spec's reading of a received message, read through the caller's
`AsRef<[u8]>` (`bytes`). Every message the client takes decoded, so its
type is valid and `ofWire` has a value; the fallback is never reached. -/
def msgOf {B : Type} (bytes : B → Slice U8) (r : Received B) : DhcpEngineSpec.Message :=
  match DhcpEngineSpec.Interface.ofWire
      (DhcpDecode.messageOf (DhcpDecode.wire (bytes r.payload)) r.reading) with
  | some m => m
  | none => { msgType := .discover, htype := 0, hwAddr := [], xid := 0 }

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
  fallback := vec [⟨19#u8, .Flag false⟩, ⟨20#u8, .Flag false⟩, ⟨30#u8, .Flag false⟩,
    ⟨31#u8, .Flag true⟩, ⟨32#u8, .Addr 3758096386#u32⟩, ⟨36#u8, .Flag false⟩,
    ⟨38#u8, .U32 7200#u32⟩, ⟨39#u8, .Flag false⟩] (by scalar_tac)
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

theorem corresponds : Corresponds 4#usize 16#usize config spec where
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
  fallback := by decide +kernel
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
  obtain ⟨r, hr, hm⟩ := new_starts 4#usize 16#usize inst cl msg config spec corresponds
  cases r with
  | none => exact absurd ⟨spec_sound, by decide⟩ hm
  | some s => exact ⟨s, hr, hm⟩

/-- The new client meets every hypothesis of `fire_expiry`, and its
translated `fire` takes the spec's `ClientPump.done`: no timer is due in
the start state. -/
theorem new_fire {B : Type} (inst : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (msg : Received B → DhcpEngineSpec.Message) :
    ∃ s, Client.new 4#usize 16#usize inst cl config = ok (some s) ∧
      Client.fire inst cl entropy s () = ok (false, s) ∧
      DhcpEngineSpec.ClientPump spec source {} {} := by
  obtain ⟨s, hs, hr⟩ := new_related inst cl msg
  have hstart : s.started_at.val ≤ limit := by
    obtain ⟨xs, -, hv⟩ := hr.queue
    have : (view msg s xs).startedAt = 0 := by rw [← hv]
    simp only [view] at this
    simp [this, limit]
  have hk : DhcpEngineSpec.timerKind spec {} = none := by decide
  obtain ⟨b, s', hf, hres⟩ := fire_expiry entropy_rel hr
    (by simp [Within, limit]) hstart (by simp [DhcpEngineSpec.ClientOutputBound.charge,
      DhcpEngineSpec.ClientOutputBound.reserved, spec]) (Or.inl hk)
  rcases hres with ⟨hb, hss, -⟩ | ⟨-, a', ht, -⟩
  · rw [hb, hss] at hf
    exact ⟨s, hs, hf, .done _ hk⟩
  · cases ht <;> simp_all

#print axioms new_related
#print axioms new_fire

end Examples

end DhcpClient
