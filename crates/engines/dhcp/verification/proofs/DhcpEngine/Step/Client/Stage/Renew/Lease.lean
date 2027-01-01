import DhcpEngine.Lemmas.Client.Stage.Sent
import DhcpEngine.Lemmas.Client.Stage.Renew.Facts
import DhcpEngine.Inv.Client.Frame

/-! # T1 and T2: the stages that begin a renewal

At T1 in BOUND the client moves to RENEWING and unicasts a DHCPREQUEST to
the leasing server (`Dhcp.ClientStep.renew`); at T2 in RENEWING it moves to
REBINDING and broadcasts one (`Dhcp.ClientStep.rebind`), RFC 2131 §4.4.5.
`renew_ok` and `rebind_ok` prove `RenewOk` and `RebindOk`, with the octets of
every send from the encoder (`Inv.sent`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientStageRenew

open DhcpClientView

section Lease

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- T1 in BOUND (`Timer.Renew`) meets its contract. -/
theorem renew_ok :
    RenewOk (OUT := OUT) asRef cl inst EInst := by
  intro _ config vals entropy c c₁ g T hinv hfresh ht hf
  have hcfg := hinv.config_eq
  subst hcfg
  obtain ⟨hp, l, hl, ⟨hexp, -⟩⟩ := timer_renew_inv asRef cl inst c ht
  have hbeg := fire_begin asRef cl inst EInst entropy c c₁ .Renew false (Or.inl ⟨rfl, rfl⟩) ht hf
  have hroom : (itemsOf inst c.outputs).length < OUT := by
    have h := hinv.queue_room
    simp only [unchecked, hl, hp] at h
    omega
  have he : c.entropy_index.val < 2 ^ 63 := by have := hfresh.2.1; omega
  obtain ⟨rb⟩ :=
    begin_renew_inv asRef cl inst EInst entropy c c₁ l _ hinv.queue hroom hl hp he hbeg
  have hc₁ := rb.client_eq
  have hei := rb.ei_next_le
  have hx := rb.xid_pick
  have hm := rb.message
  have hq' := rb.queue_holds
  set x := rb.xid
  set ei' := rb.ei_next
  set send := rb.send
  set q' := rb.outputs
  set n := rb.next_at
  have hq₁ : Queued inst OUT c₁.outputs (itemsOf inst c.outputs ++ [.Send send]) := by
    rw [hc₁]; exact hq'
  have hcand : c.candidate = none := by
    cases hc : c.candidate with
    | none => rfl
    | some _ =>
      have := (hinv.shape.candidate_phase (by simp [hc])).1
      rw [hp] at this
      rcases this with h | h <;> cases h
  have hvals := valsOf_eq inst c vals hinv.values
  obtain ⟨secs, hsend, hsecs⟩ := message_eq asRef cl inst _ _ _ hm
  have hsecs0 : secs.val = 0 := by clear hsend; rcases hsecs with h | h <;> simp_all
  have hsends := sendsIn_one inst c c₁ (itemsOf inst c.outputs) send hinv.queue hq₁
  have hev : eventOf asRef inst c .Renew = some (.timeT1 c.now.val) := rfl
  rw [hev]
  -- the step
  have hsl : (stateOf asRef inst c g).lease = some (leaseOf l) := by simp [stateOf, hl]
  have hsph : (stateOf asRef inst c g).phase = .bound := by simp [stateOf, hp, phaseOf]
  have hlbl : labelOf (stateOf asRef inst c g) (.timeT1 c.now.val) send =
      .requestRenewing (leaseOf l).addr (leaseOf l).server := by
    simp [labelOf, hsl]
  have hg : ghostNext g (stateOf asRef inst c g) (.timeT1 c.now.val) c₁
      (outsOf inst c vals (stateOf asRef inst c g) (.timeT1 c.now.val) [send]) = g := by
    simp [ghostNext, outsOf, hlbl, initSend]
  have hstate : stateOf asRef inst c₁ g =
      { stateOf asRef inst c g with
        phase := .renewing, xid := ofU32 x, sentAt := c.now.val, processStartedAt := c.now.val } := by
    rw [hc₁]
    simp [stateOf, hp, hl, usesLease, phaseOf, holdsOffers, valsOf]
  have hmx : (DhcpEngineSend.sendToMessage c.config vals.val send).xid = ofU32 x := by
    rw [hsend]; rfl
  have hprl : send.prl = .Configured := by rw [hsend]; rfl
  have hnow : c₁.now = c.now := by rw [hc₁]
  have hcid : (stateOf asRef inst c g).clientId = sessionCid c.config vals := by
    simp only [stateOf, hvals]; rfl
  have hwait : (stateOf asRef inst c₁ g).retryWaiting = false := by
    rw [hstate]; simp [Dhcp.ClientState.retryWaiting]
  refine ⟨stageConcl_one asRef inst EInst c.config vals entropy g T c c₁ _ ?inv ?step, ?grow⟩
  case grow =>
    rw [hc₁]
    refine ⟨rfl, ?_, ?_⟩
    · show ei'.val ≤ c.entropy_index.val + 4
      omega
    · show (1#u64).val ≤ c.tries.val + 4
      simp
  all_goals rw [stepsOf_one]
  all_goals simp only [hsends, hvals, hg]
  case inv =>
    exact DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hinv
      [.phase, .startedAt, .lease, .xid, .lastXid, .entropyIndex, .tries, .requestAt, .outputs, .nextAt]
      (by intro p hp; cases p <;> first | exact absurd (by decide) hp | (rw [hc₁]; rfl))
      true (fun _ => rfl) false (fun h => by cases h)
      (by
        intro sf hsf
        rw [hc₁]
        cases sf with
          | leasePhase => exact fun _ => rfl
          | candidatePhase => exact fun h => by simp [hcand] at h
          | leaseTimes =>
            exact (fun l' h => by
              obtain rfl := Option.some.inj h
              exact hinv.shape.lease_times l hl)
          | startedLe =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            show c.now.val ≤ c.now.val; exact le_refl _
          | requestLe =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            show c.now.val ≤ c.now.val; exact le_refl _
          | initClean =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; rcases h with h | h <;> cases h
          | rebootOffers =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | leaseClean => exact fun _ => hinv.shape.lease_clean (by rw [hp]; rfl)
          | stoppedClean =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | requestingChosen =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | rebootingRemembered =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | renewingLease => exact fun _ => rfl
          | informingAddress =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | informPhase =>
            exact (fun h => absurd (hinv.shape.inform_phase h) (by
              rw [hp]; rintro (h | h) <;> cases h))
          | rebootOk =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; rcases h with h | h <;> cases h
          | knownDst =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | serverHost =>
            exact (fun l' h => hinv.shape.server_host l' (by
              rcases h with h | h | h
              · exact Or.inl (hl.trans h)
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)))
          | xidLast => exact fun _ => rfl
          | offerRows =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | _ => exact absurd hsf (by decide))
      (by
        intro f hf
        cases f with
          | queue =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            rw [itemsOf_of_queued hq₁]; exact hq₁
          | queueRoom =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            have h := hinv.queue_room
            rw [itemsOf_of_queued hq₁, hc₁]
            simp only [unchecked, hl, hp, List.length_append, List.length_singleton] at h ⊢
            omega
          | start => exact fun h => by simp at h
          | lastState =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            intro r' hr'
            simp at hr'
            subst hr'
            exact ⟨rfl, by rw [hnow]; exact le_refl _⟩
          | lastXid =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            rw [List.map_append, List.map_singleton, lastXid_concat]
            simp [outsOf, hlbl, Dhcp.ClientSend.picksXid, Dhcp.ClientEvent.isStart, hmx, hc₁]
          | retry =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            intro st' ct snt h
            rw [List.map_append, List.map_singleton, clientRetryContext_concat] at h
            simp [ctxStep, hwait] at h
          | due =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            intro r' hr'
            simp at hr'
            subst hr'
            rw [hnow]
            refine ⟨fun l' _ => ⟨fun _ t _ => le_max_left _ _, fun _ t _ => le_max_left _ _,
              fun _ t _ => le_max_left _ _⟩, fun _ _ _ _ => le_max_left _ _, fun h => ?_⟩
            rw [hwait] at h
            cases h
          | tried =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            rw [hc₁]; intro h; rcases h with h | h | h | h <;> cases h
          | collected => exact fun h => by rw [hc₁] at h; cases h
          | ctxSome =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            intro h; rw [hwait] at h; cases h
          | waits =>
            rw [hc₁]
            exact ⟨fun _ t next => by cases next; exact rb.next_at_later.le, by simp⟩
          | _ => exact absurd hf (by decide))
  case step =>
    intro hi
    refine stepOk_last EInst c.config vals entropy T _ _ ?_ ?_ ?_ ?_ ?_ ?_ hi
    · refine ⟨?_, ⟨rfl, rfl⟩, expiry_must_of _ _ l c.now hsl hexp rfl, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · show Dhcp.ClientStep (stateOf asRef inst c g) (.timeT1 c.now.val) (stateOf asRef inst c₁ g)
          [(labelOf (stateOf asRef inst c g) (.timeT1 c.now.val) send,
            DhcpEngineSend.sendToMessage c.config vals.val send)]
        rw [hlbl, hstate, ← hmx]
        exact Dhcp.ClientStep.renew _ (leaseOf l) c.now.val _ hsph hsl
      · intro _ _ _ _ _ _ _
        rw [hstate]
        simp
      · intro _ _ h
        rw [hsph] at h
        cases h
      · intro y hy
        simp only [outsOf, List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy
        refine ⟨?_, (hinv.sent cl (by rfl) hm none).1, ?_, ⟨(hinv.sent cl (by rfl) hm none).2,
          ?_, ?_, ?_⟩⟩
        · show Dhcp.ClientSendMust _ _ (labelOf (stateOf asRef inst c g) (.timeT1 c.now.val) send) _
          rw [hlbl]
          exact DhcpEngineSend.message_client_send_must asRef cl inst _ _ Dhcp.Examples.discoverMessage
            send vals.val (fun _ _ _ h => by cases h) hm
        · show Dhcp.ClientDestOk (labelOf (stateOf asRef inst c g) (.timeT1 c.now.val) send) _ _
          rw [hlbl]
          refine DhcpEngineSend.message_client_dest_ok asRef cl inst _ _ Dhcp.Examples.discoverMessage
            send ?_ ?_ hm
          · exact fun a ha => hinv.known a ha
          · intro a s h
            rcases h with h | h <;> cases h
            exact server_ne c l hl hinv.shape.server_host
        · exact (session_of_request c.config vals send hprl).1.trans hcid.symm
        · intro h
          rw [hstate] at h
          simp at h
        · show match labelOf (stateOf asRef inst c g) (.timeT1 c.now.val) send with
            | .requestSelecting .. => True
            | _ => _
          rw [hlbl]
          left
          rw [hsend]
          simp [DhcpEngineSend.sendToMessage, DhcpEngineSend.expectedSend, DhcpEngineSend.u16Of, hsecs0]
    · intro y hy
      simp only [outsOf, List.map_cons, List.map_nil, List.mem_singleton] at hy
      subst hy
      exact session_of_request c.config vals send hprl
    · rw [hinv.last_xid]
      exact xidMust_of_pick EInst entropy c x hx _ rfl (fun y hy _ => by
        simp only [outsOf, List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy
        exact hmx)
    · exact retry_free _ _ _ (by simp [Dhcp.ClientState.retryWaiting, hsph])
    · exact head_of_inv asRef inst EInst c.config vals entropy c g T hinv (by rw [hp]; nofun) _
    · exact link_of_inv asRef inst EInst c.config vals entropy c g T hinv _ rfl rfl

/-- T2 in RENEWING (`Timer.Rebind`) meets its contract. -/
theorem rebind_ok :
    RebindOk (OUT := OUT) asRef cl inst EInst := by
  intro _ config vals entropy c c₁ g T hinv hfresh ht hf
  have hcfg := hinv.config_eq
  subst hcfg
  obtain ⟨hp, l, hl, ⟨hexp, ht2⟩⟩ := timer_rebind_inv asRef cl inst c ht
  have hbeg := fire_begin asRef cl inst EInst entropy c c₁ .Rebind true (Or.inr ⟨rfl, rfl⟩) ht hf
  have hroom : (itemsOf inst c.outputs).length < OUT := by
    have h := hinv.queue_room
    simp only [unchecked, hl, hp] at h
    omega
  have he : c.entropy_index.val < 2 ^ 63 := by have := hfresh.2.1; omega
  obtain ⟨rb⟩ :=
    begin_rebind_inv asRef cl inst EInst entropy c c₁ l _ hinv.queue hroom hl hp he hbeg
  have hc₁ := rb.client_eq
  have hei := rb.ei_next_le
  have hx := rb.xid_pick
  have hm := rb.message
  have hq' := rb.queue_holds
  set x := rb.xid
  set ei' := rb.ei_next
  set send := rb.send
  set q' := rb.outputs
  set n := rb.next_at
  have hq₁ : Queued inst OUT c₁.outputs (itemsOf inst c.outputs ++ [.Send send]) := by
    rw [hc₁]; exact hq'
  have hcand : c.candidate = none := by
    cases hc : c.candidate with
    | none => rfl
    | some _ =>
      have := (hinv.shape.candidate_phase (by simp [hc])).1
      rw [hp] at this
      rcases this with h | h <;> cases h
  have hvals := valsOf_eq inst c vals hinv.values
  obtain ⟨secs, hsend, hsecs⟩ := message_eq asRef cl inst _ _ _ hm
  have hsends := sendsIn_one inst c c₁ (itemsOf inst c.outputs) send hinv.queue hq₁
  have hev : eventOf asRef inst c .Rebind = some (.timeT2 c.now.val) := rfl
  rw [hev]
  have hsl : (stateOf asRef inst c g).lease = some (leaseOf l) := by simp [stateOf, hl]
  have hsph : (stateOf asRef inst c g).phase = .renewing := by simp [stateOf, hp, phaseOf]
  have hlbl : labelOf (stateOf asRef inst c g) (.timeT2 c.now.val) send =
      .requestRebinding (leaseOf l).addr := by
    simp [labelOf, hsl]
  have hg : ghostNext g (stateOf asRef inst c g) (.timeT2 c.now.val) c₁
      (outsOf inst c vals (stateOf asRef inst c g) (.timeT2 c.now.val) [send]) = g := by
    simp [ghostNext, outsOf, hlbl, initSend]
  have hstate : stateOf asRef inst c₁ g =
      { stateOf asRef inst c g with
        phase := .rebinding, xid := ofU32 x, sentAt := c.now.val } := by
    rw [hc₁]
    simp [stateOf, hp, hl, usesLease, phaseOf, holdsOffers, valsOf]
  have hmx : (DhcpEngineSend.sendToMessage c.config vals.val send).xid = ofU32 x := by
    rw [hsend]; rfl
  have hprl : send.prl = .Configured := by rw [hsend]; rfl
  have hnow : c₁.now = c.now := by rw [hc₁]
  have hcid : (stateOf asRef inst c g).clientId = sessionCid c.config vals := by
    simp only [stateOf, hvals]; rfl
  have hwait : (stateOf asRef inst c₁ g).retryWaiting = false := by
    rw [hstate]; simp [Dhcp.ClientState.retryWaiting]
  have hdue2 : ∃ t, (leaseOf l).t2 = some t ∧ t ≤ c.now.val := by
    obtain ⟨t, ht, hle⟩ := reachedB_true c.now l.t2 ht2
    exact ⟨t.val, by simp [leaseOf, ht], hle⟩
  refine ⟨stageConcl_one asRef inst EInst c.config vals entropy g T c c₁ _ ?inv ?step, ?grow⟩
  case grow =>
    rw [hc₁]
    refine ⟨rfl, ?_, ?_⟩
    · show ei'.val ≤ c.entropy_index.val + 4
      omega
    · show (1#u64).val ≤ c.tries.val + 4
      simp
  all_goals rw [stepsOf_one]
  all_goals simp only [hsends, hvals, hg]
  case inv =>
    exact DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hinv
      [.phase, .lease, .xid, .lastXid, .entropyIndex, .tries, .requestAt, .outputs, .nextAt]
      (by intro p hp; cases p <;> first | exact absurd (by decide) hp | (rw [hc₁]; rfl))
      true (fun _ => rfl) false (fun h => by cases h)
      (by
        intro sf hsf
        rw [hc₁]
        cases sf with
          | leasePhase => exact fun _ => rfl
          | candidatePhase => exact fun h => by simp [hcand] at h
          | leaseTimes =>
            exact (fun l' h => by
              obtain rfl := Option.some.inj h
              exact hinv.shape.lease_times l hl)
          | requestLe =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            show c.now.val ≤ c.now.val; exact le_refl _
          | initClean =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; rcases h with h | h <;> cases h
          | rebootOffers =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | leaseClean => exact fun _ => hinv.shape.lease_clean (by rw [hp]; rfl)
          | stoppedClean =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | requestingChosen =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | rebootingRemembered =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | renewingLease => exact fun _ => rfl
          | informingAddress =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | informPhase =>
            exact (fun h => absurd (hinv.shape.inform_phase h) (by
              rw [hp]; rintro (h | h) <;> cases h))
          | rebootOk =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; rcases h with h | h <;> cases h
          | knownDst =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | serverHost =>
            exact (fun l' h => hinv.shape.server_host l' (by
              rcases h with h | h | h
              · exact Or.inl (hl.trans h)
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)))
          | xidLast => exact fun _ => rfl
          | offerRows =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; cases h
          | _ => exact absurd hsf (by decide))
      (by
        intro f hf
        cases f with
          | queue =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            rw [itemsOf_of_queued hq₁]; exact hq₁
          | queueRoom =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            have h := hinv.queue_room
            rw [itemsOf_of_queued hq₁, hc₁]
            simp only [unchecked, hl, hp, List.length_append, List.length_singleton] at h ⊢
            omega
          | start => exact fun h => by simp at h
          | lastState =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            intro r' hr'
            simp at hr'
            subst hr'
            exact ⟨rfl, by rw [hnow]; exact le_refl _⟩
          | lastXid =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            rw [List.map_append, List.map_singleton, lastXid_concat]
            simp [outsOf, hlbl, Dhcp.ClientSend.picksXid, Dhcp.ClientEvent.isStart, hmx, hc₁]
          | retry =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            intro st' ct snt h
            rw [List.map_append, List.map_singleton, clientRetryContext_concat] at h
            simp [ctxStep, hwait] at h
          | due =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            intro r' hr'
            simp at hr'
            subst hr'
            rw [hnow]
            refine ⟨fun l' _ => ⟨fun _ t _ => le_max_left _ _, fun _ t _ => le_max_left _ _,
              fun _ t _ => le_max_left _ _⟩, fun _ _ _ _ => le_max_left _ _, fun h => ?_⟩
            rw [hwait] at h
            cases h
          | tried =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            rw [hc₁]; intro h; rcases h with h | h | h | h <;> cases h
          | collected => exact fun h => by rw [hc₁] at h; cases h
          | ctxSome =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            intro h; rw [hwait] at h; cases h
          | waits =>
            rw [hc₁]
            exact ⟨fun _ t next => by cases next; exact rb.next_at_later.le, by simp⟩
          | _ => exact absurd hf (by decide))
  case step =>
    intro hi
    refine stepOk_last EInst c.config vals entropy T _ _ ?_ ?_ ?_ ?_ ?_ ?_ hi
    · refine ⟨?_, ⟨rfl, rfl⟩, expiry_must_of _ _ l c.now hsl hexp rfl, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · show Dhcp.ClientStep (stateOf asRef inst c g) (.timeT2 c.now.val) (stateOf asRef inst c₁ g)
          [(labelOf (stateOf asRef inst c g) (.timeT2 c.now.val) send,
            DhcpEngineSend.sendToMessage c.config vals.val send)]
        rw [hlbl, hstate, ← hmx]
        exact Dhcp.ClientStep.rebind _ (leaseOf l) c.now.val _ hsph hsl hdue2
      · intro _ _ h
        rw [hsph] at h
        cases h
      · intro _ _ _ _ _ _ _
        rw [hstate]
        simp
      · intro y hy
        simp only [outsOf, List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy
        refine ⟨?_, (hinv.sent cl (by rfl) hm none).1, ?_, ⟨(hinv.sent cl (by rfl) hm none).2,
          ?_, ?_, ?_⟩⟩
        · show Dhcp.ClientSendMust _ _ (labelOf (stateOf asRef inst c g) (.timeT2 c.now.val) send) _
          rw [hlbl]
          exact DhcpEngineSend.message_client_send_must asRef cl inst _ _ Dhcp.Examples.discoverMessage
            send vals.val (fun _ _ _ h => by cases h) hm
        · show Dhcp.ClientDestOk (labelOf (stateOf asRef inst c g) (.timeT2 c.now.val) send) _ _
          rw [hlbl]
          refine DhcpEngineSend.message_client_dest_ok asRef cl inst _ _ Dhcp.Examples.discoverMessage
            send ?_ ?_ hm
          · exact fun a ha => hinv.known a ha
          · intro a s h
            rcases h with h | h <;> cases h
        · exact (session_of_request c.config vals send hprl).1.trans hcid.symm
        · intro h
          rw [hstate] at h
          simp at h
        · show match labelOf (stateOf asRef inst c g) (.timeT2 c.now.val) send with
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
      exact session_of_request c.config vals send hprl
    · rw [hinv.last_xid]
      exact xidMust_of_pick EInst entropy c x hx _ rfl (fun y hy _ => by
        simp only [outsOf, List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy
        exact hmx)
    · exact retry_free _ _ _ (by simp [Dhcp.ClientState.retryWaiting, hsph])
    · exact head_of_inv asRef inst EInst c.config vals entropy c g T hinv (by rw [hp]; nofun) _
    · exact link_of_inv asRef inst EInst c.config vals entropy c g T hinv _ rfl rfl

end Lease

end DhcpClientStageRenew
