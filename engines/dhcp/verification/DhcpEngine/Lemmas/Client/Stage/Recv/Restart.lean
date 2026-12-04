import DhcpEngine.Lemmas.Client.Stage.Recv.Pre

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers

theorem waiting_false (s : Dhcp.ClientState)
    (h : s.phase = .init ∨ s.phase = .informed ∨ s.phase = .bound) : s.retryWaiting = false := by
  rcases h with h | h | h <;> simp [Dhcp.ClientState.retryWaiting, h]


section RestartHelpers

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

abbrev restarted (X : Client B M V D W S OFFERS OUT) (t e : U64) (a : Std.Array (Option (Offer B)) OFFERS) :
    Client B M V D W S OFFERS OUT :=
  { X with next_at := some t, choose_at := none, phase := .Init, entropy_index := e, tries := 0#u64,
           known_tried := false, inform_address := none, offer_count := 0#usize, lease := none,
           candidate := none, chosen := none, remembered := none, offers := a }

/-- A restarted client holds what INIT holds. -/
theorem restart_shape (c X : Client B M V D W S OFFERS OUT) (t e : U64)
    (a : Std.Array (Option (Offer B)) OFFERS) (h : Shape asRef c)
    (hst : X.started_at = c.started_at) (hreq : X.request_at = c.request_at) (hnow : X.now = c.now) :
    Shape asRef (restarted X t e a) where
  lease_phase := fun h => by simp at h
  candidate_phase := fun h => by simp at h
  offer_count_le := by simp
  lease_times := fun l h => by simp at h
  candidate_times := fun l h => by simp at h
  remembered_times := fun l h => by simp at h
  started_le := by
    show X.started_at.val ≤ X.now.val
    rw [hst, hnow]; exact h.started_le
  request_le := by
    show X.request_at.val ≤ X.now.val
    rw [hreq, hnow]; exact h.request_le
  init_clean := fun _ => ⟨rfl, rfl, rfl, rfl⟩
  reboot_offers := fun h => by simp at h
  lease_clean := fun h => by simp [usesLease] at h
  stopped_clean := fun h => by simp at h
  requesting_chosen := fun h => by simp at h
  rebooting_remembered := fun h => by simp at h
  renewing_lease := fun h => by simp at h
  informing_address := fun h => by simp at h
  inform_phase := fun h => by simp at h
  reboot_ok := fun h => by simp at h
  known_dst := fun h => by simp at h
  server_host := fun l h => by simp at h
  xid_last := fun h => by simp at h
  offer_rows := fun h => by simp at h
  chosen_ok := fun o h => by simp at h

/-- The state a restart leaves, read through `stateOf`: INIT with no lease,
remembered lease, choice, offer or check, the rest as before. -/
theorem restart_state (c X : Client B M V D W S OFFERS OUT) (t e : U64)
    (a : Std.Array (Option (Offer B)) OFFERS) (g g' : Ghost)
    (hxid : X.xid = c.xid) (hreq : X.request_at = c.request_at) (hst : X.started_at = c.started_at)
    (hds : X.discover_secs = c.discover_secs) (hdd : X.discover_destination = c.discover_destination)
    (hcfg : X.config = c.config) (hval : X.arenas.values = c.arenas.values)
    (hia : c.inform_address = none) (hld : g'.lastDst = g.lastDst)
    (hbt : g'.broadcastTried = g.broadcastTried) :
    stateOf asRef inst (restarted X t e a) g' =
      { (stateOf asRef inst c g) with
          phase := .init
          lease := none
          chosen := none
          offers := []
          checking := none
          remembered := none
          noReuse := g'.noReuse } := by
  simp [stateOf, hxid, hreq, hst, hds, hdd, hcfg, valsOf, hval, hia, hld,
    hbt, offersOf, usesLease, phaseOf]


end RestartHelpers

end DhcpClientRecv
