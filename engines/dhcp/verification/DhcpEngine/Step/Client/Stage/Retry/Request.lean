import DhcpEngine.Step.Client.Stage.Retry.Ctx

/-! # Retransmission in REQUESTING

The DHCPREQUEST that selects an offer is retransmitted at the backoff's
moment, broadcast (RFC 2131 §3.1 step 3, §4.1, §4.4.4), with the 'xid' the
retransmission picks; the step is `Dhcp.ClientStep.retransmitRequest`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientStageRenew

open DhcpClientView

section RetryRequest

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

theorem resend_requesting (c : Client B M V D W S OFFERS OUT) (o : Offer B)
    (hp : c.phase = .Requesting) (ho : c.chosen = some o) :
    Client.resend asRef cl inst c = ok (.Backoff (.Select o.message.reading.header.xid o.server
      o.message.reading.header.yiaddr)) := by
  unfold Client.resend
  rw [hp, ho]

/-- The client a waiting phase's retransmission leaves: `retryClient` with
its message queued and the next backoff moment drawn. -/
theorem retry_backoff_inv (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (x : U32)
    (i ei2 : U64) (kind : Kind) (hk : kind ≠ .Discover)
    (hq : QueueProofs.Holds c.outputs (itemsOf c.outputs))
    (hroom : (itemsOf c.outputs).length < OUT.val)
    (hn : c.now.val ≤ 2 ^ 62) (he : ei2.val < 2 ^ 63) (hi : i.val = c.tries.val + 1)
    (hsend : Client.retry_send asRef cl inst EInst (retryClient c x i ei2) entropy c.xid = ok c₁)
    (hph : c.phase ≠ .Selecting)
    (hres : Client.resend asRef cl inst (retryClient c x i ei2) = ok (.Backoff kind)) :
    ∃ send q' t ei' xb,
      c₁ = { c with
        xid := x, last_xid := some x, entropy_index := ei', tries := i,
        request_at := retryOrigin c x, known_tried := true, outputs := q', next_at := some t } ∧
      Client.message asRef cl inst (retryClient c x i ei2) kind = ok send ∧
      QueueProofs.Holds q' (itemsOf c.outputs ++ [.Send send]) ∧
      ei'.val = ei2.val + 1 ∧ EInst.bounded entropy ei2 2000#u64 = ok xb ∧
      t.val = c.now.val + retryCenter c.tries.val - 1000 + min xb.val 2000 := by
  obtain ⟨c₃, r, hc₃, -, hr, hback, -, -⟩ := retry_send_split asRef cl inst EInst entropy
    (retryClient c x i ei2) c₁ c.xid hsend
  obtain rfl := hc₃ hph
  rw [hres] at hr
  obtain ⟨c₄, he4, hsr⟩ := hback _ (ok_inj hr).symm
  obtain ⟨send, q', hm, rfl, hq'⟩ := emit_inv asRef cl inst (retryClient c x i ei2) c₄ kind
    (itemsOf c.outputs) hq hroom hk he4
  obtain ⟨t, ei', xb, hc₁, hei', hb, ht⟩ := schedule_retry_inv asRef cl inst EInst entropy
    { retryClient c x i ei2 with outputs := q' } c₁ hn he hsr
  refine ⟨send, q', t, ei', xb, by rw [hc₁]; rfl, hm, hq', hei', hb, ?_⟩
  rw [ht]
  show c.now.val + retryCenter (i.val - 1) - 1000 + min xb.val 2000 = _
  rw [hi, Nat.add_sub_cancel]

/-- A waiting phase's state with no lease under check waits for an answer. -/
theorem waiting_of (c : Client B M V D W S OFFERS OUT) (g : Ghost) (hc : c.candidate = none)
    (hp : c.phase = .Selecting ∨ c.phase = .Requesting ∨ c.phase = .Rebooting ∨
      c.phase = .Informing) : (stateOf asRef inst c g).retryWaiting = true := by
  rcases hp with hp | hp | hp | hp <;>
    simp [stateOf, hp, hc, phaseOf, Dhcp.ClientState.retryWaiting]

/-- A retransmission in REQUESTING (`Timer.Retry`) meets its round's
contract. -/
theorem retry_requesting_ok
    (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hfresh : Fresh c)
    (x : U32) (i ei2 : U64) (hst : RetryStart asRef cl inst EInst entropy c c₁ x i ei2)
    (hp : c.phase = .Requesting) :
    StageConcl asRef inst EInst config vals entropy g T ⟨c, some (.retransmit c.now.val), c₁⟩ ∧
      Grow c c₁ := by
  have hcfg := hinv.config_eq
  subst hcfg
  obtain ⟨o, ho⟩ : ∃ o, c.chosen = some o := by
    cases h : c.chosen with
    | none => have := hinv.shape.requesting_chosen hp; rw [h] at this; cases this
    | some o => exact ⟨o, rfl⟩
  have hwait := waiting_of asRef inst c g hst.cand (Or.inr (Or.inl hp))
  obtain ⟨start, count, sent, hctx, htc, -⟩ :=
    retry_due asRef inst EInst c.config vals entropy c g T hinv hwait hst.next
  have hroom : (itemsOf c.outputs).length < OUT.val := by have := hst.room; omega
  have he2 : ei2.val < 2 ^ 63 := by
    have := hfresh.2.1; rw [hst.draws]; unfold retryDraws; split <;> omega
  obtain ⟨send, q', t, ei', xb, hc₁, hm, hq', hei', hb, ht⟩ :=
    retry_backoff_inv asRef cl inst EInst entropy c c₁ x i ei2
      (.Select o.message.reading.header.xid o.server o.message.reading.header.yiaddr) nofun
      hinv.queue hroom hinv.now_le he2 hst.tries hst.send (by rw [hp]; nofun)
      (resend_requesting asRef cl inst (retryClient c x i ei2) o hp ho)
  have hq₁ : QueueProofs.Holds c₁.outputs (itemsOf c.outputs ++ [.Send send]) := by
    rw [hc₁]; exact hq'
  have hvals := valsOf_eq inst c vals hinv.values
  obtain ⟨secs, hsend, -⟩ := message_eq asRef cl inst _ _ _ hm
  have hsends := sendsIn_one c c₁ (itemsOf c.outputs) send hinv.queue hq₁
  have hiv : i.val = count + 2 := by rw [hst.tries, htc]
  have hne1 : i ≠ 1#u64 := fun h => by rw [h] at hiv; simp at hiv
  have hgt : i > 1#u64 := (UScalar.lt_equiv _ _).2 (by show 1 < i.val; omega)
  have hbc : ofU32 BROADCAST = Dhcp.limitedBroadcast := DhcpEngineSend.u32Of_broadcast
  have hdst : send.destination = BROADCAST := by
    rw [hsend]; simp [DhcpEngineSend.expectedSend, DhcpEngineSend.selectDest, retryClient, hgt]
  have hxs : send.xid = x := by
    rw [hsend]; simp [DhcpEngineSend.expectedSend, retryClient, hne1]
  have hmx : (DhcpEngineSend.sendToMessage c.config vals.val send).xid = ofU32 x := by
    show DhcpEngineSend.u32Of send.xid = _; rw [hxs]; rfl
  have hmdst : (DhcpEngineSend.sendToDest send).dstIp = Dhcp.limitedBroadcast := by
    show DhcpEngineSend.u32Of send.destination = _; rw [hdst]; exact hbc
  have hprl : send.prl = .Configured := by rw [hsend]; rfl
  have hsph : (stateOf asRef inst c g).phase = .requesting := by simp [stateOf, hp, phaseOf]
  have hsch : (stateOf asRef inst c g).chosen = some (msgOf asRef o.message) := by
    simp [stateOf, ho]
  have hsck : (stateOf asRef inst c g).checking = none := by simp [stateOf, hst.cand]
  have hlbl : labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send =
      .requestSelecting (msgOf asRef o.message) (stateOf asRef inst c g).discoverSecs
        Dhcp.limitedBroadcast true := by
    simp [labelOf, hsph, hsch, hdst, hbc]
  have hg : ghostNext g (stateOf asRef inst c g) (.retransmit c.now.val) c₁
      (outsOf c.config vals (stateOf asRef inst c g) (.retransmit c.now.val) [send]) =
      { g with lastDst := Dhcp.limitedBroadcast, broadcastTried := true } := by
    simp [ghostNext, outsOf, hlbl, initSend, Dhcp.ClientEvent.isRetransmit, hmdst]
  have hstate : stateOf asRef inst c₁ { g with lastDst := Dhcp.limitedBroadcast, broadcastTried := true } =
      { stateOf asRef inst c g with
        xid := ofU32 x,
        sentAt := if ofU32 x = (stateOf asRef inst c g).xid then (stateOf asRef inst c g).sentAt
          else c.now.val,
        unicastLeft := if Dhcp.limitedBroadcast = Dhcp.limitedBroadcast then 0
          else (stateOf asRef inst c g).unicastLeft - 1,
        lastDst := Dhcp.limitedBroadcast,
        broadcastTried := (stateOf asRef inst c g).broadcastTried ||
          Dhcp.limitedBroadcast == Dhcp.limitedBroadcast } := by
    rw [hc₁]
    by_cases hxe : x = c.xid
    · subst hxe
      simp [stateOf, retryOrigin, hp, offersOf, valsOf]
    · have hne : ofU32 x ≠ ofU32 c.xid := fun h => hxe (DhcpEngineClient.ofU32_inj h)
      simp [stateOf, retryOrigin, hp, hxe, hne, offersOf, valsOf]
  have hnow : c₁.now = c.now := by rw [hc₁]
  have hcid : (stateOf asRef inst c g).clientId = sessionCid c.config vals := by
    simp only [stateOf, hvals]; rfl
  have hwait' : (stateOf asRef inst c₁
      { g with lastDst := Dhcp.limitedBroadcast, broadcastTried := true }).retryWaiting = true := by
    rw [hstate]; simpa [Dhcp.ClientState.retryWaiting] using hwait
  have hkts : DhcpEngineSend.kindToClientSend (retryClient c x i ei2) (msgOf asRef o.message)
      (.Select o.message.reading.header.xid o.server o.message.reading.header.yiaddr) =
      .requestSelecting (msgOf asRef o.message) (stateOf asRef inst c g).discoverSecs
        Dhcp.limitedBroadcast true := by
    simp [DhcpEngineSend.kindToClientSend, DhcpEngineSend.selectDest, retryClient, hgt, hne1,
      stateOf, DhcpEngineSend.u16Of, DhcpEngineSend.u32Of_broadcast]
  have hoffer := (hinv.shape.chosen_ok o ho).1
  refine ⟨stageConcl_one asRef inst EInst c.config vals entropy g T c c₁ _ ?inv ?step, ?grow⟩
  case grow =>
    rw [hc₁]
    refine ⟨rfl, ?_, ?_⟩
    · show ei'.val ≤ c.entropy_index.val + 4
      rw [hei', hst.draws]; unfold retryDraws; split <;> omega
    · show i.val ≤ c.tries.val + 4
      rw [hst.tries]; omega
  all_goals rw [stepsOf_one]
  all_goals simp only [hsends, hvals, hg]
  case inv =>
    obtain ⟨hretry', hsome', hsent'⟩ := retry_next asRef inst EInst c.config vals entropy c c₁ g T hinv
      hwait hst.next
      ⟨stateOf asRef inst c g, .retransmit c.now.val,
        stateOf asRef inst c₁ { g with lastDst := Dhcp.limitedBroadcast, broadcastTried := true },
        outsOf c.config vals (stateOf asRef inst c g) (.retransmit c.now.val) [send]⟩
      rfl rfl hwait' ⟨c, some (.retransmit c.now.val), c₁⟩ ei2 xb t
      (by show c₁.entropy_index.val = _; rw [hc₁]; exact hei') hb
      (by rw [hc₁]; exact hst.tries) (by rw [hc₁]; exact hst.cand) (by rw [hc₁]) ht
    have hp1 : c₁.phase = .Requesting := by rw [hc₁]; exact hp
    exact {
      config_eq := by rw [hc₁]
      values := by rw [hc₁]; exact hinv.values
      sound := hinv.sound
      offers_pos := hinv.offers_pos
      queue := by rw [itemsOf_of_holds _ _ hq₁]; exact hq₁
      queue_room := by
        have h := hst.room
        rw [itemsOf_of_holds _ _ hq₁]
        have hu : unchecked c₁ = 0 := by
          have hl : c.lease = none := by
            cases h' : c.lease with
            | none => rfl
            | some _ =>
              have := hinv.shape.lease_phase (by simp [h'])
              rw [hp] at this; cases this
          rw [hc₁]; simp [unchecked, hl]
        rw [hu]
        simp only [List.length_append, List.length_singleton]
        omega
      shape := {
        lease_phase := by rw [hc₁]; exact hinv.shape.lease_phase
        candidate_phase := fun h => by rw [hc₁] at h; simp [hst.cand] at h
        offer_count_le := by rw [hc₁]; exact hinv.shape.offer_count_le
        lease_times := by rw [hc₁]; exact hinv.shape.lease_times
        candidate_times := by rw [hc₁]; exact hinv.shape.candidate_times
        remembered_times := by rw [hc₁]; exact hinv.shape.remembered_times
        started_le := by rw [hc₁]; exact hinv.shape.started_le
        request_le := by rw [hc₁]; exact retryOrigin_le c x hinv.shape.request_le
        init_clean := by intro h; rw [hp1] at h; rcases h with h | h <;> cases h
        reboot_offers := by intro h; rw [hp1] at h; cases h
        lease_clean := by intro h; rw [hp1] at h; cases h
        stopped_clean := by intro h; rw [hp1] at h; cases h
        requesting_chosen := by rw [hc₁]; exact hinv.shape.requesting_chosen
        rebooting_remembered := by intro h; rw [hp1] at h; cases h
        renewing_lease := by intro h; rw [hp1] at h; rcases h with h | h <;> cases h
        informing_address := by intro h; rw [hp1] at h; cases h
        inform_phase := by rw [hc₁]; exact hinv.shape.inform_phase
        reboot_ok := by intro h; rw [hp1] at h; rcases h with h | h <;> cases h
        known_dst := by intro h; rw [hp1] at h; cases h
        server_host := by rw [hc₁]; exact hinv.shape.server_host
        xid_last := fun _ => by rw [hc₁]
        offer_rows := by intro h; rw [hp1] at h; cases h
        chosen_ok := by rw [hc₁]; exact hinv.shape.chosen_ok }
      accepted := hinv.accepted
      start := fun h => by simp at h
      last_state := by
        intro r' hr'
        simp at hr'
        subst hr'
        exact ⟨rfl, by rw [hnow]; exact le_refl _⟩
      last_xid := by
        rw [List.map_append, List.map_singleton, lastXid_concat]
        simp [outsOf, hlbl, Dhcp.ClientSend.picksXid, Dhcp.ClientEvent.isStart, hmx, hc₁]
      retry := hretry'
      due := by
        intro r' hr'
        simp at hr'
        subst hr'
        rw [hnow]
        refine ⟨fun l' _ => ⟨fun _ t _ => le_max_left _ _, fun _ t _ => le_max_left _ _,
          fun _ t _ => le_max_left _ _⟩, fun _ _ _ _ => le_max_left _ _, fun _ st ct snt h => ?_⟩
        rw [hsent' st ct snt h]
        exact Nat.le_add_right _ _
      no_reuse := by rw [hc₁]; exact hinv.no_reuse
      tried := by
        intro _
        simp [triedOf, hc₁]
      ctx_some := fun _ => hsome'
      now_le := by rw [hnow]; exact hinv.now_le
      scratch_room := by rw [hc₁]; exact hinv.scratch_room }
  case step =>
    intro hi
    refine stepOk_last EInst c.config vals entropy T _ _ ?_ ?_ ?_ ?_ ?_ ?_ hi
    · refine ⟨?_, ⟨rfl, rfl⟩, ?_, ⟨?_, ?_⟩, ?_⟩
      · show Dhcp.ClientStep (stateOf asRef inst c g) (.retransmit c.now.val)
          (stateOf asRef inst c₁ { g with lastDst := Dhcp.limitedBroadcast, broadcastTried := true })
          [(labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send,
            DhcpEngineSend.sendToMessage c.config vals.val send)]
        rw [hlbl, hstate, ← hmx]
        exact Dhcp.ClientStep.retransmitRequest _ (msgOf asRef o.message) c.now.val _ _ hsph hsch
          (Or.inl rfl) hsck
      · intro _ _ hu
        simp [stateOf, hp, phaseOf, Dhcp.ClientState.usesAddress] at hu
      · intro _ _ h
        rw [hsph] at h
        cases h
      · intro _ _ h
        rw [hsph] at h
        cases h
      · intro y hy
        simp only [outsOf, List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy
        refine ⟨?_, (sendsOk_of_accepted asRef cl inst c.config vals hinv.accepted _ _ send hm rfl).1, ?_, (sendsOk_of_accepted asRef cl inst c.config vals hinv.accepted _ _ send hm rfl).2,
          ?_, ?_, ?_⟩
        · show Dhcp.ClientSendMust _ _ (labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send) _
          rw [hlbl, ← hkts]
          exact DhcpEngineSend.message_client_send_must asRef cl inst _ _ (msgOf asRef o.message)
            send vals.val (fun a b d h => by
              cases h
              exact ⟨hoffer.2.2.2, hoffer.2.2.1, hoffer.2.1⟩) hm
        · show Dhcp.ClientDestOk (labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send) _ _
          rw [hlbl, ← hkts]
          refine DhcpEngineSend.message_client_dest_ok asRef cl inst _ _ (msgOf asRef o.message)
            send ?_ ?_ hm
          · exact fun a ha => known_host c.config OUT hinv.sound a ha
          · intro a s h
            rcases h with h | h <;> cases h
        · exact (session_of_request c.config vals send hprl).1.trans hcid.symm
        · intro _
          rw [hstate]
          exact hmdst
        · show match labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send with
            | .requestSelecting .. => True
            | _ => _
          rw [hlbl]
          trivial
    · intro y hy
      simp only [outsOf, List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy
      exact session_of_request c.config vals send hprl
    · rw [hinv.last_xid]
      exact xidMust_of_retry EInst entropy c x hst.pick
        (hinv.shape.xid_last (by rw [hp]; simp)) _ rfl rfl rfl (fun y hy _ => by
          simp only [outsOf, List.map_cons, List.map_nil, List.mem_singleton] at hy
          subst hy
          exact hmx)
    · exact retry_deadline asRef inst EInst c.config vals entropy c g T hinv hwait hst.next _ _ rfl
    · exact head_of_inv asRef inst EInst c.config vals entropy c g T hinv (by rw [hp]; nofun) _
    · exact link_of_inv asRef inst EInst c.config vals entropy c g T hinv _ rfl rfl

end RetryRequest

end DhcpClientStageRenew
