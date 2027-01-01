import DhcpEngine.Lemmas.Client.Stage.Sent
import DhcpEngine.Effect.Client.Resend
import DhcpEngine.Lemmas.Client.Stage.Retry.Ctx
import DhcpEngine.Lemmas.Client.Steps.Fire
import DhcpEngine.Inv.Client.Frame

/-! # Retransmission in SELECTING

The DHCPDISCOVER is retransmitted at the backoff's moment, broadcast (RFC
2131 §4.1, §4.4.4), with the 'xid' the retransmission picks. With a new
'xid' the offers of the old one are dropped and the message carries the
seconds since the start (§4.4.1: an offer whose 'xid' "does not match the
'xid' of the most recent DHCPDISCOVER message" is discarded); the step is
`Dhcp.ClientStep.retransmitDiscover`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientStageRenew

open DhcpClientView
open DhcpAddress (num)

section RetrySelect

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- Result of a `Selecting` retransmission: prepares the discover state, queues
`DHCPDISCOVER`, and schedules the next backoff moment. -/
structure RetryDiscoverInv (entropy : E) (c c₁ : Client B M O Q V W S) (x : U32)
    (i ei2 : U64) where
  discover_secs : U16
  offer_count : Usize
  offers : O
  choose_at : Option U64
  send : Send
  outputs : fictionet_core.queue.Ring (Output B) Q
  next_at : U64
  ei' : U64
  draw : U64
  client_eq : c₁ = { c with
    xid := x, last_xid := some x, entropy_index := ei', tries := i,
    request_at := retryOrigin c x, known_tried := true, discover_secs := discover_secs,
    offer_count := offer_count, offers := offers, choose_at := choose_at,
    discover_destination := DhcpAddress.broadcast, discover_sent := true, outputs := outputs,
    next_at := some next_at }
  message : Client.message asRef cl inst
    { retryClient c x i ei2 with
      discover_secs := discover_secs, offer_count := offer_count, offers := offers,
      choose_at := choose_at, discover_destination := DhcpAddress.broadcast } .Discover = ok send
  same_xid : x = c.xid → discover_secs = c.discover_secs ∧ offer_count = c.offer_count ∧
    offers = c.offers ∧ choose_at = c.choose_at
  new_xid : x ≠ c.xid → discover_secs = send.secs ∧ offer_count = 0#usize ∧ choose_at = none
  queue_holds : Queued inst OUT outputs (itemsOf inst c.outputs ++ [.Send send])
  ei'_val : ei'.val = ei2.val + 1
  bounded_ok : EInst.bounded entropy ei2 2000#u64 = ok draw
  next_at_val : next_at.val = c.now.val + retryCenter c.tries.val - 1000 + min draw.val 2000

/-- The client a retransmission in SELECTING leaves: `retryClient` after
`Client.prepare_discover` (the offers and the seconds of the old 'xid' kept
when the 'xid' is the same, dropped and taken anew when it is new; the
destination the limited broadcast address), its DHCPDISCOVER queued and the
next backoff moment drawn. -/
theorem retry_discover_inv (entropy : E) (c c₁ : Client B M O Q V W S) (x : U32)
    (i ei2 : U64)
    (hq : Queued inst OUT c.outputs (itemsOf inst c.outputs))
    (hroom : (itemsOf inst c.outputs).length < OUT)
    (hn : c.now.val ≤ 2 ^ 62) (he : ei2.val < 2 ^ 63) (hi : i.val = c.tries.val + 1)
    (hsend : Client.retry_send asRef cl inst EInst (retryClient c x i ei2) entropy c.xid = ok c₁)
    (hp : c.phase = .Selecting) :
    Nonempty (RetryDiscoverInv (OUT := OUT) asRef cl inst EInst entropy c c₁ x i ei2) := by
  obtain ⟨rsp⟩ := retry_send_split asRef cl inst EInst entropy
    (retryClient c x i ei2) c₁ c.xid hsend
  have hpd := rsp.selecting_prep hp
  obtain ⟨hsame, hnew⟩ := prepare_discover_inv asRef cl inst _ rsp.prepared c.xid hpd
  -- the client `Client.prepare_discover` leaves, uniformly
  obtain ⟨ds, oc, oa, ⟨ca, hc₃, hcase, hcase'⟩⟩ : ∃ (ds : U16) (oc : Usize)
      (oa : O) (ca : Option U64),
      rsp.prepared = { retryClient c x i ei2 with
        discover_secs := ds, offer_count := oc, offers := oa, choose_at := ca,
        discover_destination := DhcpAddress.broadcast } ∧
      (x = c.xid → ds = c.discover_secs ∧ oc = c.offer_count ∧ oa = c.offers ∧
        ca = c.choose_at) ∧
      (x ≠ c.xid → Client.elapsed asRef cl inst (retryClient c x i ei2) = ok ds ∧
        oc = 0#usize ∧ ca = none) := by
    by_cases hxe : x = c.xid
    · refine ⟨c.discover_secs, c.offer_count, c.offers, ⟨c.choose_at, ?_,
        fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd hxe h⟩⟩
      rw [hsame hxe]
      generalize DhcpAddress.broadcast = _b
      rfl
    · obtain ⟨secs, a, hs, h⟩ := hnew hxe
      exact ⟨secs, 0#usize, a, ⟨none, h, fun h => absurd h hxe, fun _ => ⟨hs, rfl, rfl⟩⟩⟩
  have hp3 : ({ retryClient c x i ei2 with
      discover_secs := ds, offer_count := oc, offers := oa, choose_at := ca,
      discover_destination := DhcpAddress.broadcast } : Client B M O Q V W S).phase =
        .Selecting := hp
  have hr := rsp.resend_ok
  rw [hc₃, resend_selecting asRef cl inst _ hp3] at hr
  obtain ⟨c₄, he4, hsr⟩ := rsp.backoff_branch _ (ok_inj hr).symm
  rw [hc₃] at he4
  obtain ⟨send, q', hm, ⟨hem, hq'⟩⟩ := DhcpEngineClient.emit_spec asRef cl inst
    { retryClient c x i ei2 with
      discover_secs := ds, offer_count := oc, offers := oa, choose_at := ca,
      discover_destination := DhcpAddress.broadcast } .Discover (itemsOf inst c.outputs) hq hroom
  rw [hem] at he4
  obtain rfl := ok_inj he4
  obtain ⟨t, ei', xb, ⟨hc₁, hei', hb, ht⟩⟩ := schedule_retry_inv asRef cl inst EInst entropy
    { retryClient c x i ei2 with
      discover_secs := ds, offer_count := oc, offers := oa, choose_at := ca,
      discover_destination := DhcpAddress.broadcast, discover_sent := true, outputs := q' } c₁
    hn he hsr
  exact ⟨{
    discover_secs := ds, offer_count := oc, offers := oa, choose_at := ca
    send := send, outputs := q', next_at := t, ei' := ei', draw := xb
    client_eq := by rw [hc₁]; generalize DhcpAddress.broadcast = _b; rfl
    message := hm
    same_xid := hcase
    new_xid := fun hxe => by
      obtain ⟨hs, hoc⟩ := hcase' hxe
      refine ⟨?_, hoc⟩
      have hm' := DhcpEngineSend.message_eq asRef cl inst
        { retryClient c x i ei2 with
          discover_secs := ds, offer_count := oc, offers := oa, choose_at := ca,
          discover_destination := DhcpAddress.broadcast } .Discover
      rw [hm] at hm'
      obtain rfl := ok_inj hm'
      rw [DhcpEffect.elapsed_eq] at hs
      exact (ok_inj hs).symm
    queue_holds := hq'
    ei'_val := hei'
    bounded_ok := hb
    next_at_val := by
      rw [ht]
      show c.now.val + retryCenter (i.val - 1) - 1000 + min xb.val 2000 = _
      rw [hi, Nat.add_sub_cancel]
  }⟩

/-- A retransmission in SELECTING (`Timer.Retry`) meets its round's
contract. -/
theorem retry_selecting_ok
    (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T) (hfresh : Fresh c)
    (x : U32) (i ei2 : U64) (hst : RetryStart (OUT := OUT) asRef cl inst EInst entropy c c₁ x i ei2)
    (hp : c.phase = .Selecting) :
    StageConcl asRef inst OUT EInst config vals entropy g T ⟨c, some (.retransmit c.now.val), c₁⟩ ∧
      Grow c c₁ := by
  have hcfg := hinv.config_eq
  subst hcfg
  have hwait := waiting_of asRef inst c g hst.cand (Or.inl hp)
  have hroom : (itemsOf inst c.outputs).length < OUT := by have := hst.room; omega
  have he2 : ei2.val < 2 ^ 63 := by
    have := hfresh.2.1; rw [hst.draws]; unfold retryDraws; split <;> omega
  obtain ⟨rd⟩ :=
    retry_discover_inv asRef cl inst EInst entropy c c₁ x i ei2 hinv.queue hroom hinv.now_le he2
      hst.tries hst.send hp
  have hc₁ := rd.client_eq
  have hm := rd.message
  have hsame := rd.same_xid
  have hnew := rd.new_xid
  have hq' := rd.queue_holds
  have hei' := rd.ei'_val
  have hb := rd.bounded_ok
  have ht := rd.next_at_val
  set ds := rd.discover_secs
  set oc := rd.offer_count
  set oa := rd.offers
  set ca := rd.choose_at
  set send := rd.send
  set q' := rd.outputs
  set t := rd.next_at
  set ei' := rd.ei'
  set xb := rd.draw
  have hq₁ : Queued inst OUT c₁.outputs (itemsOf inst c.outputs ++ [.Send send]) := by
    rw [hc₁]; exact hq'
  have hvals := valsOf_eq inst c vals hinv.values
  obtain ⟨secs, hsend, hsecs⟩ := message_eq asRef cl inst _ _ _ hm
  have hsends := sendsIn_one inst c c₁ (itemsOf inst c.outputs) send hinv.queue hq₁
  have hbc : ofU32 (num DhcpAddress.broadcast) = Dhcp.limitedBroadcast :=
    DhcpEngineSend.ipOf_broadcast
  have hdst : send.destination = DhcpAddress.broadcast := by
    rw [hsend]; simp [DhcpEngineSend.expectedSend, DhcpEngineSend.knownDest, retryClient]
  have hxs : send.xid = x := by rw [hsend]; generalize DhcpAddress.broadcast = _b; rfl
  have hss : send.secs = secs := by rw [hsend]; generalize DhcpAddress.broadcast = _b; rfl
  have hmx : (DhcpEngineSend.sendToMessage c.config vals.val send).xid = ofU32 x := by
    show DhcpEngineSend.u32Of send.xid = _; rw [hxs]; rfl
  have hmdst : (DhcpEngineSend.sendToDest send).dstIp = Dhcp.limitedBroadcast := by
    show DhcpEngineSend.u32Of (num send.destination) = _; rw [hdst]; exact hbc
  have hprl : send.prl = .Configured := by rw [hsend]; generalize DhcpAddress.broadcast = _b; rfl
  have hsph : (stateOf asRef inst c g).phase = .selecting := by simp [stateOf, hp, phaseOf]
  have hlbl : labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send =
      .discover Dhcp.limitedBroadcast := by
    simp [labelOf, hsph, hdst, Dhcp.limitedBroadcast]
  -- a new 'xid' starts the collection of offers again
  let g' : Ghost := { g with
    lastDst := Dhcp.limitedBroadcast, broadcastTried := true,
    offers := if ofU32 x = ofU32 c.xid then g.offers else [] }
  have hg : ghostNext g (stateOf asRef inst c g) (.retransmit c.now.val) c₁
      (outsOf inst c vals (stateOf asRef inst c g) (.retransmit c.now.val) [send]) =
      g' := by
    have hx1 : c₁.xid = x := by rw [hc₁]
    have hx0 : (stateOf asRef inst c g).xid = ofU32 c.xid := rfl
    simp [ghostNext, outsOf, hlbl, initSend, Dhcp.ClientEvent.isRetransmit, hmdst, hsph, hx1, hx0, g']
  have hstate : stateOf asRef inst c₁ g' =
      { stateOf asRef inst c g with
        xid := ofU32 x,
        sentAt := if ofU32 x = (stateOf asRef inst c g).xid then (stateOf asRef inst c g).sentAt
          else c.now.val,
        discoverDst := Dhcp.limitedBroadcast,
        discoverSecs := if ofU32 x = (stateOf asRef inst c g).xid
          then (stateOf asRef inst c g).discoverSecs
          else (DhcpEngineSend.sendToMessage c.config vals.val send).secs,
        offers := if ofU32 x = (stateOf asRef inst c g).xid then (stateOf asRef inst c g).offers
          else [],
        unicastLeft := if Dhcp.limitedBroadcast = Dhcp.limitedBroadcast then 0
          else (stateOf asRef inst c g).unicastLeft - 1,
        lastDst := Dhcp.limitedBroadcast,
        broadcastTried := (stateOf asRef inst c g).broadcastTried ||
          Dhcp.limitedBroadcast == Dhcp.limitedBroadcast } := by
    rw [hc₁]
    by_cases hxe : x = c.xid
    · obtain ⟨hds, hoc, hoa, -⟩ := hsame hxe
      rw [hds, hoc, hoa]
      subst hxe
      simp [stateOf, retryOrigin, hp, holdsOffers, valsOf, Dhcp.limitedBroadcast, g']
    · rw [(hnew hxe).1]
      have hne : ofU32 x ≠ ofU32 c.xid := fun h => hxe (DhcpEngineClient.ofU32_inj h)
      simp [stateOf, retryOrigin, hp, hxe, hne, valsOf, Dhcp.limitedBroadcast, g']
      rfl
  have hnow : c₁.now = c.now := by rw [hc₁]
  have hcid : (stateOf asRef inst c g).clientId = sessionCid c.config vals := by
    simp only [stateOf, hvals]; rfl
  have hwait' : (stateOf asRef inst c₁
      g').retryWaiting = true := by
    rw [hstate]; simpa [Dhcp.ClientState.retryWaiting] using hwait
  have hkts : DhcpEngineSend.kindToClientSend
      ({ retryClient c x i ei2 with
        discover_secs := ds, offer_count := oc, offers := oa, choose_at := ca,
        discover_destination := DhcpAddress.broadcast } : Client B M O Q V W S)
      Dhcp.Examples.discoverMessage .Discover =
      .discover Dhcp.limitedBroadcast := by
    simp [DhcpEngineSend.kindToClientSend, DhcpEngineSend.knownDest, retryClient,
      DhcpEngineSend.ipOf_broadcast]
  have hl : c.lease = none := by
    cases h' : c.lease with
    | none => rfl
    | some _ =>
      have := hinv.shape.lease_phase (by simp [h'])
      rw [hp] at this; cases this
  refine ⟨stageConcl_one asRef inst EInst c.config vals entropy g T c c₁ _ ?inv ?step, ?grow⟩
  case grow =>
    rw [hc₁]
    generalize DhcpAddress.broadcast = _b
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
        stateOf asRef inst c₁ g',
        outsOf inst c vals (stateOf asRef inst c g) (.retransmit c.now.val) [send]⟩
      rfl rfl hwait' ⟨c, some (.retransmit c.now.val), c₁⟩ ei2 xb t
      (by show c₁.entropy_index.val = _; rw [hc₁]; exact hei') hb
      (by rw [hc₁]; exact hst.tries) (by rw [hc₁]; exact hst.cand) (by rw [hc₁]) ht
    have hp1 : c₁.phase = .Selecting := by rw [hc₁]; exact hp
    exact DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hinv
      [.xid, .lastXid, .entropyIndex, .tries, .requestAt, .knownTried, .discoverSecs, .offerCount, .offers, .chooseAt, .discoverDestination, .discoverSent, .outputs, .nextAt]
      (by intro p hp; cases p <;> first | exact absurd (by decide) hp |
        (rw [hc₁]; generalize DhcpAddress.broadcast = _b; rfl))
      false (fun h => by cases h) false (fun h => by cases h)
      (by
        intro sf hsf
        cases sf with
          | candidatePhase => exact fun h => by rw [hc₁] at h; simp [hst.cand] at h
          | requestLe =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            rw [hc₁]; exact retryOrigin_le c x hinv.shape.request_le
          | initClean =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; rw [hp1] at h; rcases h with h | h <;> cases h
          | rebootOffers =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; rw [hp1] at h; cases h
          | leaseClean =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; rw [hp1] at h; cases h
          | stoppedClean =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro h; rw [hp1] at h; cases h
          | knownDst => exact fun _ _ => by rw [hc₁]
          | xidLast => exact fun _ => by rw [hc₁]
          | offerRows =>
            dsimp only [DhcpClientInvFrame.ShapeFld.holds]
            intro _ k hk
            rw [hc₁] at hk ⊢
            by_cases hxe : x = c.xid
            · obtain ⟨-, hoc, hoa, -⟩ := hsame hxe
              rw [hoc, hoa] at hk ⊢
              subst hxe
              exact hinv.shape.offer_rows hp k hk
            · rw [(hnew hxe).2.1] at hk
              exact absurd hk (Nat.not_lt_zero _)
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
            rw [itemsOf_of_queued hq₁]
            have hu : unchecked c₁ = 0 := by rw [hc₁]; simp [unchecked, hl]
            rw [hu]
            simp only [List.length_append, List.length_singleton]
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
          | retry => exact hretry'
          | due =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            intro r' hr'
            simp at hr'
            subst hr'
            rw [hnow]
            refine ⟨fun l' _ => ⟨fun _ t _ => le_max_left _ _, fun _ t _ => le_max_left _ _,
              fun _ t _ => le_max_left _ _⟩, fun _ _ _ _ => le_max_left _ _, fun _ st ct snt h => ?_⟩
            rw [hsent' st ct snt h]
            exact Nat.le_add_right _ _
          | noReuse =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            rw [hc₁]; exact hinv.no_reuse
          | tried =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            intro _
            simp [triedOf, hc₁, g']
          | collected =>
            dsimp only [DhcpClientInvFrame.Fld.holds]
            intro _ k hk o ho
            rw [hc₁] at hk ho
            by_cases hxe : x = c.xid
            · obtain ⟨-, hoc, hoa, -⟩ := hsame hxe
              rw [hoc] at hk
              rw [hoa] at ho
              simpa [g', hxe] using hinv.collected hp k hk o ho
            · rw [(hnew hxe).2.1] at hk
              exact absurd hk (Nat.not_lt_zero _)
          | ctxSome => exact fun _ => hsome'
          | waits =>
            rw [hc₁]
            refine ⟨by simp [hp], fun _ => ?_⟩
            by_cases hxe : x = c.xid
            · obtain ⟨-, hoc, -, hca⟩ := hsame hxe
              dsimp only
              rw [hoc, hca]
              exact hinv.waits.window hp
            · simp [(hnew hxe).2.2]
          | _ => exact absurd hf (by decide))
  case step =>
    intro hi
    refine stepOk_last EInst c.config vals entropy T _ _ ?_ ?_ ?_ ?_ ?_ ?_ hi
    · refine ⟨?_, ⟨rfl, rfl⟩, ?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
      · show Dhcp.ClientStep (stateOf asRef inst c g) (.retransmit c.now.val)
          (stateOf asRef inst c₁ g')
          [(labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send,
            DhcpEngineSend.sendToMessage c.config vals.val send)]
        rw [hlbl, hstate, ← hmx]
        exact Dhcp.ClientStep.retransmitDiscover _ c.now.val _ _ hsph (Or.inl rfl)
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
        have hsent := hinv.sent cl (by generalize DhcpAddress.broadcast = _b; rfl) hm none
        refine ⟨?_, hsent.1, ?_, ⟨hsent.2,
          ?_, ?_, ?_⟩⟩
        · show Dhcp.ClientSendMust _ _ (labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send) _
          rw [hlbl, ← hkts]
          exact DhcpEngineSend.message_client_send_must asRef cl inst _ _ Dhcp.Examples.discoverMessage
            send vals.val (fun _ _ _ h => by cases h) hm
        · show Dhcp.ClientDestOk (labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send) _ _
          rw [hlbl, ← hkts]
          refine DhcpEngineSend.message_client_dest_ok asRef cl inst _ _ Dhcp.Examples.discoverMessage
            send ?_ ?_ hm
          · exact fun a ha => hinv.known a ha
          · intro a s h
            rcases h with h | h <;> cases h
        · exact (session_of_request c.config vals send hprl).1.trans hcid.symm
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

end RetrySelect

end DhcpClientStageRenew
