import DhcpEngine.Lemmas.Client.Stage.Retry.Ctx

/-! # Retransmission in INFORMING

The DHCPINFORM is retransmitted at the backoff's moment,
broadcast (RFC 2131 §4.1, §4.4.3, §4.4.4); the step is
`Dhcp.ClientStep.retransmitInform`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientStageRenew

open DhcpClientView

section RetryInform

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A DHCPINFORM carries the run's client identifier; the parameter request
list rule is for DHCPDISCOVER and DHCPREQUEST only. -/
theorem session_of_inform (config : ClientConfig) (vals : Slice U8) (send : Send)
    (hk : send.kind = .Inform) :
    SessionFacts (sessionCid config vals) (sessionPrl config vals)
      (DhcpEngineSend.sendToMessage config vals.val send) := by
  refine ⟨by simp [DhcpEngineSend.sendToMessage, sessionCid], fun h => ?_⟩
  exfalso
  simp [Dhcp.Message.msgType, Dhcp.Message.value, Dhcp.kindOf, Dhcp.Kind.decode,
    Dhcp.Kind.lengthOk, DhcpEngineSend.sendToMessage, DhcpEngineSend.sendTypeToMessageType, hk,
    Dhcp.MessageType.code, Dhcp.MessageType.ofCode, Dhcp.byteAt] at h

theorem resend_informing (c : Client B M V D W S OFFERS OUT) (a : U32)
    (hp : c.phase = .Informing) (ha : c.inform_address = some a) :
    Client.resend asRef cl inst c = ok (.Backoff (.Inform a)) := by
  unfold Client.resend
  rw [hp, ha]

/-- A retransmission in INFORMING (`Timer.Retry`) meets its round's
contract. -/
theorem retry_informing_ok
    (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hfresh : Fresh c)
    (x : U32) (i ei2 : U64) (hst : RetryStart asRef cl inst EInst entropy c c₁ x i ei2)
    (hp : c.phase = .Informing) :
    StageConcl asRef inst EInst config vals entropy g T ⟨c, some (.retransmit c.now.val), c₁⟩ ∧
      Grow c c₁ := by
  have hcfg := hinv.config_eq
  subst hcfg
  obtain ⟨a, ha⟩ : ∃ a, c.inform_address = some a := by
    cases h : c.inform_address with
    | none => have := hinv.shape.informing_address hp; rw [h] at this; cases this
    | some a => exact ⟨a, rfl⟩
  have hwait := waiting_of asRef inst c g hst.cand (Or.inr (Or.inr (Or.inr hp)))
  obtain ⟨start, count, sent, ⟨hctx, htc, -⟩⟩ :=
    retry_due asRef inst EInst c.config vals entropy c g T hinv hwait hst.next
  have hroom : (itemsOf c.outputs).length < OUT.val := by have := hst.room; omega
  have he2 : ei2.val < 2 ^ 63 := by
    have := hfresh.2.1; rw [hst.draws]; unfold retryDraws; split <;> omega
  obtain ⟨rb⟩ :=
    retry_backoff_inv asRef cl inst EInst entropy c c₁ x i ei2
      (.Inform a) nofun
      hinv.queue hroom hinv.now_le he2 hst.tries hst.send (by rw [hp]; nofun)
      (resend_informing asRef cl inst (retryClient c x i ei2) a hp ha)
  have hc₁ := rb.client_eq
  have hm := rb.message
  have hq' := rb.queue_holds
  have hei' := rb.ei'_val
  have hb := rb.bounded_ok
  have ht := rb.next_at_val
  set send := rb.send
  set q' := rb.outputs
  set t := rb.next_at
  set ei' := rb.ei'
  set xb := rb.draw
  have hq₁ : QueueProofs.Holds c₁.outputs (itemsOf c.outputs ++ [.Send send]) := by
    rw [hc₁]; exact hq'
  have hvals := valsOf_eq inst c vals hinv.values
  obtain ⟨secs, hsend, hsecs⟩ := message_eq asRef cl inst _ _ _ hm
  have hsends := sendsIn_one c c₁ (itemsOf c.outputs) send hinv.queue hq₁
  have hbc : ofU32 BROADCAST = Dhcp.limitedBroadcast := DhcpEngineSend.u32Of_broadcast
  have hdst : send.destination = BROADCAST := by
    rw [hsend]; simp [DhcpEngineSend.expectedSend, DhcpEngineSend.knownDest, retryClient]
  have hxs : send.xid = x := by rw [hsend]; rfl
  have hmx : (DhcpEngineSend.sendToMessage c.config vals.val send).xid = ofU32 x := by
    show DhcpEngineSend.u32Of send.xid = _; rw [hxs]; rfl
  have hmdst : (DhcpEngineSend.sendToDest send).dstIp = Dhcp.limitedBroadcast := by
    show DhcpEngineSend.u32Of send.destination = _; rw [hdst]; exact hbc
  have hkind : send.kind = .Inform := by rw [hsend]; rfl
  have hsph : (stateOf asRef inst c g).phase = .informing := by simp [stateOf, hp, phaseOf]
  have hsia : (stateOf asRef inst c g).informAddr = some (ofU32 a) := by
    simp [stateOf, ha]
  have hsck : (stateOf asRef inst c g).checking = none := by simp [stateOf, hst.cand]
  have hlbl : labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send =
      .inform (ofU32 a) := by
    simp [labelOf, hsph, hsia]
  have hg : ghostNext g (stateOf asRef inst c g) (.retransmit c.now.val) c₁
      (outsOf c.config vals (stateOf asRef inst c g) (.retransmit c.now.val) [send]) =
      { g with lastDst := Dhcp.limitedBroadcast, broadcastTried := true } := by
    simp [ghostNext, outsOf, hlbl, initSend, Dhcp.ClientEvent.isRetransmit, hmdst]
  have hstate : stateOf asRef inst c₁ { g with lastDst := Dhcp.limitedBroadcast, broadcastTried := true } =
      { stateOf asRef inst c g with
        xid := ofU32 x,
        unicastLeft := if Dhcp.limitedBroadcast = Dhcp.limitedBroadcast then 0
          else (stateOf asRef inst c g).unicastLeft - 1,
        lastDst := Dhcp.limitedBroadcast,
        broadcastTried := (stateOf asRef inst c g).broadcastTried ||
          Dhcp.limitedBroadcast == Dhcp.limitedBroadcast } := by
    rw [hc₁]
    simp [stateOf, retryOrigin, hp, offersOf, valsOf]
  have hnow : c₁.now = c.now := by rw [hc₁]
  have hcid : (stateOf asRef inst c g).clientId = sessionCid c.config vals := by
    simp only [stateOf, hvals]; rfl
  have hwait' : (stateOf asRef inst c₁
      { g with lastDst := Dhcp.limitedBroadcast, broadcastTried := true }).retryWaiting = true := by
    rw [hstate]; simpa [Dhcp.ClientState.retryWaiting] using hwait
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
    have hp1 : c₁.phase = .Informing := by rw [hc₁]; exact hp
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
        requesting_chosen := by intro h; rw [hp1] at h; cases h
        rebooting_remembered := by intro h; rw [hp1] at h; cases h
        renewing_lease := by intro h; rw [hp1] at h; rcases h with h | h <;> cases h
        informing_address := by rw [hc₁]; exact hinv.shape.informing_address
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
    · refine ⟨?_, ⟨rfl, rfl⟩, ?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · show Dhcp.ClientStep (stateOf asRef inst c g) (.retransmit c.now.val)
          (stateOf asRef inst c₁ { g with lastDst := Dhcp.limitedBroadcast, broadcastTried := true })
          [(labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send,
            DhcpEngineSend.sendToMessage c.config vals.val send)]
        rw [hlbl, hstate, ← hmx]
        exact Dhcp.ClientStep.retransmitInform _ (ofU32 a) c.now.val _ _ hsph hsia (Or.inl rfl)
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
        refine ⟨?_, (sendsOk_of_accepted asRef cl inst c.config vals hinv.accepted _ _ send hm rfl).1, ?_, ⟨(sendsOk_of_accepted asRef cl inst c.config vals hinv.accepted _ _ send hm rfl).2,
          ?_, ?_, ?_⟩⟩
        · show Dhcp.ClientSendMust _ _ (labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send) _
          rw [hlbl]
          exact DhcpEngineSend.message_client_send_must asRef cl inst _ _ Dhcp.Examples.discoverMessage
            send vals.val (fun _ _ _ h => by cases h) hm
        · show Dhcp.ClientDestOk (labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send) _ _
          rw [hlbl]
          refine DhcpEngineSend.message_client_dest_ok asRef cl inst _ _ Dhcp.Examples.discoverMessage
            send ?_ ?_ hm
          · exact fun a ha => known_host c.config OUT hinv.sound a ha
          · intro a s h
            rcases h with h | h <;> cases h
        · exact (session_of_inform c.config vals send hkind).1.trans hcid.symm
        · intro _
          rw [hstate]
          exact hmdst
        · show match labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send with
            | .requestSelecting .. => True
            | _ => _
          rw [hlbl, hstate]
          rw [hsend]
          simp only [DhcpEngineSend.sendToMessage, DhcpEngineSend.expectedSend, DhcpEngineSend.u16Of]
          rcases hsecs with h0 | h0
          · left
            simp [h0]
          · right
            have hlt : secs.val < 65536 := secs.hBounds
            have h0' : secs.val = (c.now.val - c.started_at.val) / 1000 := h0
            rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (lt_of_lt_of_eq hlt (by decide))]
            show secs.val = min 65535 ((c.now.val - c.started_at.val) / 1000)
            omega
    · intro y hy
      simp only [outsOf, List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy
      exact session_of_inform c.config vals send hkind
    · rw [hinv.last_xid]
      exact xidMust_of_retry EInst entropy c x hst.pick
        (hinv.shape.xid_last (by rw [hp]; simp)) _ rfl rfl rfl (fun y hy _ => by
          simp only [outsOf, List.map_cons, List.map_nil, List.mem_singleton] at hy
          subst hy
          exact hmx)
    · exact retry_deadline asRef inst EInst c.config vals entropy c g T hinv hwait hst.next _ _ rfl
    · exact head_of_inv asRef inst EInst c.config vals entropy c g T hinv (by rw [hp]; nofun) _
    · exact link_of_inv asRef inst EInst c.config vals entropy c g T hinv _ rfl rfl

end RetryInform

end DhcpClientStageRenew
