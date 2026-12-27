import DhcpEngine.Lemmas.Client.Stage.Recv.Pre
import DhcpEngine.Inv.Client.Frame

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
    Shape asRef (restarted X t e a) :=
  DhcpClientInvFrame.shape_frame asRef h
    [.nextAt, .chooseAt, .phase, .xid, .lastXid, .entropyIndex, .tries, .discoverSecs,
     .discoverDestination, .knownTried, .discoverSent, .rebootRejected, .nakBackoffMs, .informAddress,
     .previousAddress, .offerCount, .lease, .candidate, .chosen, .remembered, .releasing,
     .releaseAhead, .offers, .outputs, .config, .hostRows, .fallbackBroadcast, .fallbackMask,
     .index, .arenasValues, .arenasDefaults, .arenasVendors, .arenasScratch]
    (by
      intro p hp
      cases p with
      | startedAt => exact hst
      | requestAt => exact hreq
      | now => exact hnow
      | _ => exact absurd (by decide) hp)
    (by
      intro sf hsf
      cases sf with
      | offerCountLe => simp [DhcpClientInvFrame.ShapeFld.holds]
      | initClean => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
      | startedLe | requestLe => exact absurd hsf (by decide)
      | leaseClean => intro hp; simp [usesLease] at hp
      | leaseTimes | candidateTimes | rememberedTimes | serverHost | chosenOk =>
        intro _ h1; simp at h1
      | _ => intro h1; simp at h1)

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
    hbt, holdsOffers, usesLease, phaseOf]


end RestartHelpers

end DhcpClientRecv
