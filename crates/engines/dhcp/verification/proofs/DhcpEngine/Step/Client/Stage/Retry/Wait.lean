import DhcpEngine.Lemmas.Client.Stage.Sent
import DhcpEngine.Lemmas.Client.Stage.Retry.Start
import DhcpEngine.Inv.Client.Frame

/-! # Retransmission in RENEWING and REBINDING

A DHCPREQUEST in RENEWING or REBINDING is retransmitted at the moment
`Client.schedule_renewal` set (RFC 2131 §4.4.5: half the time left to T2 or
to the expiry, at least a minute); the step is `Dhcp.ClientStep.retransmitRenew`
or `Dhcp.ClientStep.retransmitRebind`. The backoff of §4.1 does not apply to
these phases (`Dhcp.ClientState.retryWaiting` is false). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientStageRenew

open DhcpClientView

section RetryWait

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- A retransmission in RENEWING (`Timer.Retry`) meets its round's
contract. -/
theorem retry_renewing_ok
    (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T)
    (x : U32) (i ei2 : U64) (hst : RetryStart (OUT := OUT) asRef cl inst EInst entropy c c₁ x i ei2)
    (hp : c.phase = .Renewing) :
    StageConcl asRef inst OUT EInst config vals entropy g T ⟨c, some (.retransmit c.now.val), c₁⟩ ∧
      Grow c c₁ := by
  have hcfg := hinv.config_eq
  subst hcfg
  obtain ⟨l, hl⟩ : ∃ l, c.lease = some l := by
    cases h : c.lease with
    | none => have := hinv.shape.renewing_lease (Or.inl hp); rw [h] at this; cases this
    | some l => exact ⟨l, rfl⟩
  obtain ⟨hexp, ht2⟩ := hst.lease l hl
  obtain ⟨rsp⟩ := retry_send_split asRef cl inst EInst entropy
    (retryClient c x i ei2) c₁ c.xid hst.send
  have hc₃ : rsp.prepared = retryClient c x i ei2 :=
    rsp.non_selecting (by show c.phase ≠ _; rw [hp]; nofun)
  have hr := rsp.resend_ok
  rw [hc₃, resend_renewing asRef cl inst (retryClient c x i ei2) l hp hl] at hr
  obtain ⟨c₄, he4, hsr⟩ := rsp.renewal_branch _ _ (ok_inj hr).symm
  rw [hc₃] at he4
  have hroom : (itemsOf inst c.outputs).length < OUT := by have := hst.room; omega
  obtain ⟨send, q', hm, ⟨rfl, hq'⟩⟩ := emit_inv asRef cl inst (retryClient c x i ei2) c₄
    (.Renew l.configuration.address l.server) (itemsOf inst c.outputs) hinv.queue hroom nofun he4
  obtain ⟨n, ei3, hc₁', later, hei3⟩ := DhcpEffect.schedule_renewal_reads asRef cl inst EInst hsr
  have hc₁ : c₁ = { c with
      xid := x, last_xid := some x, entropy_index := ei3, tries := i,
      request_at := retryOrigin c x, known_tried := true, outputs := q', next_at := some n } := by
    rw [hc₁']; rfl
  have hp1 : c₁.phase = .Renewing := by rw [hc₁]; exact hp
  have hq₁ : Queued inst OUT c₁.outputs (itemsOf inst c.outputs ++ [.Send send]) := by
    rw [hc₁]; exact hq'
  have hvals := valsOf_eq inst c vals hinv.values
  obtain ⟨secs, hsend, hsecs⟩ := message_eq asRef cl inst _ _ _ hm
  have hsends := sendsIn_one inst c c₁ (itemsOf inst c.outputs) send hinv.queue hq₁
  have hsl : (stateOf asRef inst c g).lease = some (leaseOf l) := by simp [stateOf, hl]
  have hsph : (stateOf asRef inst c g).phase = .renewing := by simp [stateOf, hp, phaseOf]
  have hlbl : labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send =
      .requestRenewing (leaseOf l).addr (leaseOf l).server := by
    simp [labelOf, hsl, hsph]
  have hg : ghostNext g (stateOf asRef inst c g) (.retransmit c.now.val) c₁
      (outsOf inst c vals (stateOf asRef inst c g) (.retransmit c.now.val) [send]) = g := by
    simp [ghostNext, outsOf, hlbl, initSend, hsph]
  have hstate : stateOf asRef inst c₁ g =
      { stateOf asRef inst c g with
        xid := ofU32 x,
        sentAt := if ofU32 x = (stateOf asRef inst c g).xid then (stateOf asRef inst c g).sentAt
          else c.now.val } := by
    rw [hc₁]
    by_cases hxe : x = c.xid
    · subst hxe
      simp [stateOf, retryOrigin, hp, holdsOffers, valsOf]
    · have hne : ofU32 x ≠ ofU32 c.xid := fun h => hxe (DhcpEngineClient.ofU32_inj h)
      simp [stateOf, retryOrigin, hp, hxe, hne, holdsOffers, valsOf]
  have hmx : (DhcpEngineSend.sendToMessage c.config vals.val send).xid = ofU32 x := by
    rw [hsend]; rfl
  have hprl : send.prl = .Configured := by rw [hsend]; rfl
  have hnow : c₁.now = c.now := by rw [hc₁]
  have hcid : (stateOf asRef inst c g).clientId = sessionCid c.config vals := by
    simp only [stateOf, hvals]; rfl
  have hwait : (stateOf asRef inst c₁ g).retryWaiting = false := by
    rw [hstate]; simp [Dhcp.ClientState.retryWaiting, hsph]
  refine ⟨stageConcl_one asRef inst EInst c.config vals entropy g T c c₁ _ ?inv ?step, ?grow⟩
  case grow =>
    rw [hc₁]
    refine ⟨rfl, ?_, ?_⟩
    · show ei3.val ≤ c.entropy_index.val + 4
      have h2 : ei2.val ≤ c.entropy_index.val + 1 := by
        rw [hst.draws]; unfold retryDraws; split <;> omega
      have h3 : ei3.val ≤ ei2.val + 1 := hei3
      omega
    · show i.val ≤ c.tries.val + 4
      rw [hst.tries]; omega
  all_goals rw [stepsOf_one]
  all_goals simp only [hsends, hvals, hg]
  case inv =>
    exact DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hinv
      [.xid, .lastXid, .entropyIndex, .tries, .requestAt, .knownTried, .outputs, .nextAt]
      (by intro p hp; cases p <;> first | exact absurd (by decide) hp | (rw [hc₁]; rfl))
      true (fun _ => rfl) false (fun h => by cases h)
      (by
        intro sf hsf
        rw [hc₁]
        cases sf with
          | candidatePhase => exact fun h => by simp [hst.cand] at h
          | requestLe => exact retryOrigin_le c x hinv.shape.request_le
          | initClean =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; simp [hp] at h
          | knownDst =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; simp [hp] at h
          | xidLast => exact fun _ => rfl
          | offerRows =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; simp [hp] at h
          | _ => exact absurd hsf (by decide))
      (by
        intro f hf
        cases f with
          | queue =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            rw [itemsOf_of_queued hq₁]; exact hq₁
          | queueRoom =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            have h := hst.room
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
            intro h; rw [hp1] at h; rcases h with h | h | h | h <;> cases h
          | ctxSome =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            intro h; rw [hwait] at h; cases h
          | waits =>
            rw [hc₁]
            exact ⟨fun _ t next => by cases next; exact later.le, by simp [hp]⟩
          | _ => exact absurd hf (by decide))
  case step =>
    intro hi
    refine stepOk_last EInst c.config vals entropy T _ _ ?_ ?_ ?_ ?_ ?_ ?_ hi
    · refine ⟨?_, ⟨rfl, rfl⟩, expiry_must_of _ _ l c.now hsl hexp rfl, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · show Dhcp.ClientStep (stateOf asRef inst c g) (.retransmit c.now.val)
          (stateOf asRef inst c₁ g)
          [(labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send,
            DhcpEngineSend.sendToMessage c.config vals.val send)]
        rw [hlbl, hstate, ← hmx]
        exact Dhcp.ClientStep.retransmitRenew _ (leaseOf l) c.now.val _ hsph hsl
      · intro _ _ h
        rw [hsph] at h
        cases h
      · intro l' t _ hl' _ ht' hle
        rw [hsl] at hl'
        obtain rfl := Option.some.inj hl'
        have h2 := ht2 hp
        cases h2' : l.t2 with
        | none => simp [leaseOf, h2'] at ht'
        | some t0 =>
          simp only [leaseOf, h2', Option.map_some, Option.some.injEq] at ht'
          rw [h2'] at h2
          have := reachedB_false c.now t0 h2
          simp only [Dhcp.ClientEvent.time] at hle
          omega
      · intro y hy
        simp only [outsOf, List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy
        refine ⟨?_, (hinv.sent cl (by rfl) hm none).1, ?_, ⟨(hinv.sent cl (by rfl) hm none).2,
          ?_, ?_, ?_⟩⟩
        · show Dhcp.ClientSendMust _ _ (labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send) _
          rw [hlbl]
          exact DhcpEngineSend.message_client_send_must asRef cl inst _ _ Dhcp.Examples.discoverMessage
            send vals.val (fun _ _ _ h => by cases h) hm
        · show Dhcp.ClientDestOk (labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send) _ _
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
          simp [hsph] at h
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
      exact session_of_request c.config vals send hprl
    · rw [hinv.last_xid]
      exact xidMust_of_retry EInst entropy c x hst.pick
        (hinv.shape.xid_last (by rw [hp]; simp)) _ rfl rfl rfl (fun y hy _ => by
          simp only [outsOf, List.map_cons, List.map_nil, List.mem_singleton] at hy
          subst hy
          exact hmx)
    · exact retry_free _ _ _ (by simp [Dhcp.ClientState.retryWaiting, hsph])
    · exact head_of_inv asRef inst EInst c.config vals entropy c g T hinv (by rw [hp]; nofun) _
    · exact link_of_inv asRef inst EInst c.config vals entropy c g T hinv _ rfl rfl

end RetryWait

end DhcpClientStageRenew
