import DhcpEngine.Lemmas.Client.Stage.Choose.Code

/-! # Facts a choice step uses

A held offer is one of the spec's offers, the limited broadcast address
read as a `U32`, the retransmission deadline of a step that leaves the
waiting phase, and the invariant of a choice that finds no acceptable
offer (it only closes the collection window). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpClientView

namespace DhcpClientStart

/-- An address is the limited broadcast address exactly when it is
`BROADCAST`. -/
theorem beq_broadcast (x : U32) :
    (ofU32 x == Dhcp.limitedBroadcast) = decide (x = BROADCAST) := by
  by_cases hx : x = BROADCAST
  · subst hx
    have : ofU32 BROADCAST = Dhcp.limitedBroadcast := DhcpEngineSend.u32Of_broadcast
    simp [this]
  · have : ofU32 x ≠ Dhcp.limitedBroadcast :=
      fun h => hx ((DhcpEngineSend.u32Of_eq_limitedBroadcast x).1 h)
    simp [this, hx]

section Facts

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A held offer is one of the offers the RFC reads. -/
theorem mem_offersOf (c : Client B M V D W S OFFERS OUT) (row : Nat) (o : Offer B)
    (hrow : c.offers.val[row]? = some (some o)) (hlt : row < c.offer_count.val) :
    msgOf asRef o.message ∈ offersOf asRef c := by
  unfold offersOf
  apply List.mem_map_of_mem
  rw [List.mem_filterMap]
  refine ⟨some o, ?_, rfl⟩
  rw [List.mem_iff_getElem?]
  exact ⟨row, by rw [List.getElem?_take, ite_eq_left hlt]; exact hrow⟩

/-- A step that leaves the waiting phase, sending a request or not, meets
`Dhcp.ClientRetryDeadlineMust`: it comes no later than the deadline the
invariant keeps. -/
theorem retry_leaves {config : ClientConfig} {vals : Slice U8} (entropy : E)
    {c : Client B M V D W S OFFERS OUT} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))}
    (hI : Inv asRef inst EInst config vals entropy c g T) (hT : T ≠ [])
    (r : Dhcp.ClientRunStep) (st : Stage (Client B M V D W S OFFERS OUT))
    (hrs : r.s = stateOf asRef inst c g) (hrt : r.e.time = c.now.val)
    (hre : r.e.isRetransmit = false) (hgu : ∀ t, r.e ≠ .giveUp t)
    (hph : r.s'.phase ≠ r.s.phase) :
    Dhcp.ClientRetryDeadlineMust (srcOf EInst entropy (T ++ [(r, st)])) pol (T.map (·.1)) r := by
  unfold Dhcp.ClientRetryDeadlineMust
  cases hctx : Dhcp.clientRetryContext (T.map (·.1)) with
  | none => trivial
  | some v =>
    obtain ⟨start, count, sent⟩ := v
    dsimp only
    intro hw
    have hj := srcOf_jitter_ctx EInst entropy T [(r, st)] T.length le_rfl start count sent
      (by rw [List.take_of_length_le (by simp)]; exact hctx)
    rw [hj]
    obtain ⟨r0, hr0, hs0, -⟩ := last_step asRef inst EInst hI hT
    obtain ⟨-, -, h3⟩ := hI.due r0 (by rw [hr0]; rfl)
    have hnow := h3 (by rw [hs0, ← hrs]; exact hw) start count sent hctx
    rw [hrt]
    refine ⟨hnow, (fun h => by rw [hre] at h; cases h), (fun h => absurd h (hgu _)),
      (fun _ => Or.inr (Or.inr (Or.inr (Or.inl hph))))⟩

/-- Closing the collection window keeps the invariant: no field it reads
changes. -/
theorem inv_choose_at {config : ClientConfig} {vals : Slice U8} {entropy : E}
    {c : Client B M V D W S OFFERS OUT} {g : Ghost}
    {T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))}
    (hI : Inv asRef inst EInst config vals entropy c g T) :
    Inv asRef inst EInst config vals entropy { c with choose_at := none } g T :=
  { config_eq := hI.config_eq
    values := hI.values
    sound := hI.sound
    offers_pos := hI.offers_pos
    queue := hI.queue
    queue_room := hI.queue_room
    shape :=
      { lease_phase := hI.shape.lease_phase
        candidate_phase := hI.shape.candidate_phase
        offer_count_le := hI.shape.offer_count_le
        lease_times := hI.shape.lease_times
        candidate_times := hI.shape.candidate_times
        remembered_times := hI.shape.remembered_times
        started_le := hI.shape.started_le
        request_le := hI.shape.request_le
        init_clean := hI.shape.init_clean
        reboot_offers := hI.shape.reboot_offers
        lease_clean := hI.shape.lease_clean
        stopped_clean := fun hp =>
          let hs := hI.shape.stopped_clean hp
          { lease := hs.lease, remembered := hs.remembered, candidate := hs.candidate,
            offer_count := hs.offer_count, chosen := hs.chosen }
        requesting_chosen := hI.shape.requesting_chosen
        rebooting_remembered := hI.shape.rebooting_remembered
        renewing_lease := hI.shape.renewing_lease
        informing_address := hI.shape.informing_address
        inform_phase := hI.shape.inform_phase
        reboot_ok := hI.shape.reboot_ok
        known_dst := hI.shape.known_dst
        server_host := hI.shape.server_host
        xid_last := hI.shape.xid_last
        offer_rows := hI.shape.offer_rows
        chosen_ok := hI.shape.chosen_ok }
    accepted := hI.accepted
    start := hI.start
    last_state := hI.last_state
    last_xid := hI.last_xid
    retry := hI.retry
    due := hI.due
    no_reuse := hI.no_reuse
    tried := hI.tried
    ctx_some := hI.ctx_some
    scratch_room := hI.scratch_room
    now_le := hI.now_le }

end Facts

end DhcpClientStart
