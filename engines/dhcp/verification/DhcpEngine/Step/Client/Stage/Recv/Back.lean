import DhcpEngine.Step.Client.Stage.Recv.Step

/-! # The receive steps that finish an INFORM or send the client back to INIT

* `recv_inform`: INFORMING takes a matching DHCPACK
  (`Dhcp.ClientStep.informAck`);
* `recv_nak`: a matching DHCPNAK in REQUESTING, REBOOTING, RENEWING or
  REBINDING (`Dhcp.ClientStep.nak`);
* `recv_expired`: a matching DHCPACK whose lease has already ended
  (`Dhcp.ClientStep.expiredAck`).

The last two end in `Client.restart` from a client `X` that differs from
the one before the receive only in what the RFC does not read (the index,
the scratch arena, the address the client last held, the output queue) and
in `reboot_restricted`; `restart_state` reads the state they leave. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers

theorem waiting_false (s : Dhcp.ClientState)
    (h : s.phase = .init ∨ s.phase = .informed ∨ s.phase = .bound) : s.retryWaiting = false := by
  rcases h with h | h | h <;> simp [Dhcp.ClientState.retryWaiting, h]

section Back

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- INFORMING takes a matching DHCPACK and is configured. -/
theorem recv_inform {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (m : Received B)
    (i : dhcp.Index) (scr : S) (q : fictionet_core.queue.Queue (Output B) OUT) (ns : List (Output B))
    (hpre : Pre asRef inst EInst config vals entropy c g T m) (hfl : Floor inst scr)
    (hp : c.phase = .Informing)
    (hm : (stateOf asRef inst c g).matches (msgOf asRef m))
    (hack : (msgOf asRef m).msgType = some .ack)
    (hq : QueueProofs.Holds q (itemsOf c.outputs ++ ns)) (hns : ns.length ≤ 2)
    (hnot : ∀ o ∈ ns, NotSend o) :
    StageConcl asRef inst EInst config vals entropy g T
        ⟨c, some (.recv (msgOf asRef m) false c.now.val),
          { reread c i scr with next_at := none, phase := .Informed, outputs := q }⟩ ∧
      Grow c { reread c i scr with next_at := none, phase := .Informed, outputs := q } ∧
      Settles asRef cl inst EInst entropy 3
        { reread c i scr with next_at := none, phase := .Informed, outputs := q } := by
  set c₁ : Client B M V D W S OFFERS OUT :=
    { reread c i scr with next_at := none, phase := .Informed, outputs := q } with hc₁
  have hinv := hpre.inv
  set s := stateOf asRef inst c g with hs
  set msg := msgOf asRef m with hmsg
  have hlnone : c.lease = none := by
    cases hl : c.lease with
    | none => rfl
    | some _ =>
      have := hinv.shape.lease_phase (by rw [hl]; rfl)
      rw [hp] at this; cases this
  have hcnone : c.candidate = none := by
    cases hl : c.candidate with
    | none => rfl
    | some _ =>
      have := (hinv.shape.candidate_phase (by rw [hl]; rfl)).1
      rw [hp] at this; rcases this with h | h <;> cases h
  have hg : ghostNext g s (.recv msg false c.now.val) c₁ [] = g := by
    apply ghost_recv_keep
    rintro ⟨h1, -, -⟩
    rw [hs] at h1
    simp only [stateOf, hp, phaseOf] at h1
    cases h1
  have hst : stateOf asRef inst c₁ g = { s with phase := .informed } := by
    rw [hs]
    unfold stateOf
    rw [hp]
    rfl
  obtain ⟨hsend, hitems⟩ := queue_after c c₁ ns hq hnot
  have hshape : Shape asRef c₁ :=
    { hinv.shape with
      lease_phase := fun h => by
        have := hinv.shape.lease_phase h
        rw [hp] at this; cases this
      candidate_phase := fun h => by
        have := (hinv.shape.candidate_phase h).1
        rw [hp] at this; rcases this with h | h <;> cases h
      init_clean := fun h => by simp [c₁] at h
      reboot_offers := fun h => by simp [c₁] at h
      lease_clean := fun h => by simp [c₁, usesLease] at h
      stopped_clean := fun h => by simp [c₁] at h
      requesting_chosen := fun h => by simp [c₁] at h
      rebooting_remembered := fun h => by simp [c₁] at h
      renewing_lease := fun h => by simp [c₁] at h
      informing_address := fun h => by simp [c₁] at h
      inform_phase := fun _ => Or.inr rfl
      reboot_ok := fun h => by simp [c₁] at h
      known_dst := fun h => by simp [c₁] at h
      xid_last := fun h => by simp [c₁] at h
      offer_rows := fun h => by simp [c₁] at h }
  refine ⟨?_, ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _⟩,
    settles3 asRef cl inst EInst entropy _ ⟨hinv.shape.started_le, hinv.now_le⟩⟩
  apply recv_round asRef inst EInst config vals entropy g T c c₁ msg hinv hpre.nonempty hsend rfl
  · rw [hg, hst]
    exact Dhcp.ClientStep.informAck s msg false c.now.val (by simp [hs, stateOf, hp, phaseOf]) hm hack
  · exact quiet_expiry asRef inst c g _ rfl (fun l hl => (hpre.lease l hl).1)
  · exact quiet_timers asRef inst c g _ _ rfl (fun l hl => (hpre.lease l hl).2)
  · exact quiet_deadline asRef inst EInst c g T hinv hpre.next
  · rw [hg, hst]
    intro hw
    rw [waiting_false _ (Or.inr (Or.inl rfl))] at hw
    cases hw
  · rfl
  · exact hinv.config_eq
  · exact hinv.values
  · rw [hitems]; exact hq
  · have h1 := unchecked_le c₁
    have h2 := hpre.room
    rw [hitems, List.length_append]
    omega
  · exact hshape
  · exact hfl
  · rw [hg]; exact hinv.no_reuse
  · intro h
    simp [c₁] at h

/-- What `Client.restart` leaves, from a client `X` that has the clock and
start times of `c`. -/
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

end Back

end DhcpClientRecv
