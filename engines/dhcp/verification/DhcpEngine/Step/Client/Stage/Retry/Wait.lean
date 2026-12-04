import DhcpEngine.Lemmas.Client.Stage.Retry.Code
import DhcpEngine.Step.Client.Stage.Renew.Lease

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

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Client.output_room` answering true: room for six more outputs. -/
theorem output_room_inv (c : Client B M V D W S OFFERS OUT) (xs : List (Output B))
    (hq : QueueProofs.Holds c.outputs xs) (h : Client.output_room asRef cl inst c = ok true) :
    xs.length + 6 ≤ OUT.val := by
  unfold Client.output_room at h
  split at h
  · rename_i hge
    have hge' : 6 ≤ OUT.val := by
      have : (6#usize).val = 6 := rfl
      have := (UScalar.le_equiv _ _).1 hge
      omega
    obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec c.outputs xs hq
    rw [hn, bind_ok] at h
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.sub_spec (x := OUT) (y := 6#usize)
      (by have : (6#usize).val = 6 := rfl; omega))
    rw [hr, bind_ok] at h
    have hle : n ≤ r := of_decide_eq_true (ok_inj h)
    have hle' := (UScalar.le_equiv _ _).1 hle
    have : (6#usize).val = 6 := rfl
    omega
  · simp at h

/-- The 'xid' of a retransmission meets `Dhcp.XidMust`: the outstanding one,
the entropy word, or the next sequential one after the outstanding one, the
last the client picked. -/
theorem xidMust_of_retry (entropy : E) (c : Client B M V D W S OFFERS OUT) (x : U32)
    (hx : RetryPick EInst entropy c x) (hlast : c.last_xid = some c.xid)
    (r : Dhcp.ClientRunStep) (hre : r.e.isRetransmit = true) (hstart : r.e.isStart = false)
    (hs : r.s.xid = ofU32 c.xid)
    (hout : ∀ y ∈ r.out, y.1.picksXid = true → y.2.1.xid = ofU32 x) :
    Dhcp.XidMust id (wordAt EInst entropy c.entropy_index) (c.last_xid.map ofU32) r := by
  intro y hy hpick
  rw [hout y hy hpick]
  unfold RetryPick at hx
  split at hx
  · right; right
    exact ⟨hre, by rw [hs, hx]⟩
  · left
    unfold wordAt
    rw [hx, Result.match.ok]
    rfl
  · right; left
    refine ⟨hstart, ofU32 c.xid, by rw [hlast]; rfl, ?_⟩
    rw [hx]
    exact DhcpEngineSend.u32Of_wrapping_add_one c.xid

theorem resend_renewing (c : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hp : c.phase = .Renewing) (hl : c.lease = some l) :
    Client.resend asRef cl inst c = ok (.Renewal (.Renew l.configuration.address l.server) l.t2) := by
  unfold Client.resend
  rw [hp, hl]

theorem resend_rebinding (c : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hp : c.phase = .Rebinding) (hl : c.lease = some l) :
    Client.resend asRef cl inst c = ok (.Renewal (.Rebind l.configuration.address) l.expires) := by
  unfold Client.resend
  rw [hp, hl]

/-- What a due retransmission's round starts from: the timer's facts, the
room `Client.fire_ordinary` checked, and `Client.retry` up to its send. -/
structure RetryStart (entropy : E) (c c₁ : Client B M V D W S OFFERS OUT) (x : U32) (i ei2 : U64) :
    Prop where
  cand : c.candidate = none
  next : reachedB c.now c.next_at = true
  lease : ∀ l, c.lease = some l → reachedB c.now l.expires = false ∧
    (c.phase = .Renewing → reachedB c.now l.t2 = false)
  phase : c.phase = .Selecting ∨ c.phase = .Requesting ∨ c.phase = .Rebooting ∨
    c.phase = .Renewing ∨ c.phase = .Rebinding ∨ c.phase = .Informing
  room : (itemsOf c.outputs).length + 6 ≤ OUT.val
  pick : RetryPick EInst entropy c x
  tries : i.val = c.tries.val + 1
  draws : ei2.val = c.entropy_index.val + retryDraws c
  send : Client.retry_send asRef cl inst EInst
    (retryClient c x i ei2) entropy c.xid = ok c₁

theorem retry_start (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hfresh : Fresh c)
    (ht : Client.timer asRef cl inst c = ok (some .Retry))
    (hf : Client.fire asRef cl inst EInst c entropy = ok (true, c₁)) :
    ∃ x i ei2, RetryStart asRef cl inst EInst entropy c c₁ x i ei2 := by
  obtain ⟨hcand, hnext, hlease, hph⟩ := timer_retry_inv asRef cl inst c ht
  obtain ⟨hroom, hretry⟩ := fire_retry asRef cl inst EInst entropy c c₁ ht hf
  have he : c.entropy_index.val < 2 ^ 63 := by have := hfresh.2.1; omega
  have htr : c.tries.val < 2 ^ 63 := by have := hfresh.2.2; omega
  obtain ⟨x, i, ei2, hx, hi, hei, hs⟩ := retry_inv asRef cl inst EInst entropy c c₁ he htr hretry
  exact ⟨x, i, ei2, hcand, hnext, hlease, hph,
    output_room_inv asRef cl inst c _ hinv.queue hroom, hx, hi, hei, hs⟩

/-- A retransmission in RENEWING (`Timer.Retry`) meets its round's
contract. -/
theorem retry_renewing_ok
    (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (x : U32) (i ei2 : U64) (hst : RetryStart asRef cl inst EInst entropy c c₁ x i ei2)
    (hp : c.phase = .Renewing) :
    StageConcl asRef inst EInst config vals entropy g T ⟨c, some (.retransmit c.now.val), c₁⟩ ∧
      Grow c c₁ := by
  have hcfg := hinv.config_eq
  subst hcfg
  obtain ⟨l, hl⟩ : ∃ l, c.lease = some l := by
    cases h : c.lease with
    | none => have := hinv.shape.renewing_lease (Or.inl hp); rw [h] at this; cases this
    | some l => exact ⟨l, rfl⟩
  obtain ⟨hexp, ht2⟩ := hst.lease l hl
  obtain ⟨c₃, r, hc₃, -, hr, -, hren, -⟩ := retry_send_split asRef cl inst EInst entropy
    (retryClient c x i ei2) c₁ c.xid hst.send
  obtain rfl := hc₃ (by show c.phase ≠ _; rw [hp]; nofun)
  rw [resend_renewing asRef cl inst (retryClient c x i ei2) l hp hl] at hr
  obtain ⟨c₄, he4, hsr⟩ := hren _ _ (ok_inj hr).symm
  have hroom : (itemsOf c.outputs).length < OUT.val := by have := hst.room; omega
  obtain ⟨send, q', hm, rfl, hq'⟩ := emit_inv asRef cl inst (retryClient c x i ei2) c₄
    (.Renew l.configuration.address l.server) (itemsOf c.outputs) hinv.queue hroom nofun he4
  obtain ⟨n, hc₁'⟩ := schedule_renewal_inv asRef cl inst { retryClient c x i ei2 with outputs := q' }
    c₁ l.t2 hsr
  have hc₁ : c₁ = { c with
      xid := x, last_xid := some x, entropy_index := ei2, tries := i,
      request_at := retryOrigin c x, known_tried := true, outputs := q', next_at := n } := by
    rw [hc₁']; rfl
  have hp1 : c₁.phase = .Renewing := by rw [hc₁]; exact hp
  have hq₁ : QueueProofs.Holds c₁.outputs (itemsOf c.outputs ++ [.Send send]) := by
    rw [hc₁]; exact hq'
  have hvals := valsOf_eq inst c vals hinv.values
  obtain ⟨secs, hsend, hsecs⟩ := message_eq asRef cl inst _ _ _ hm
  have hsends := sendsIn_one c c₁ (itemsOf c.outputs) send hinv.queue hq₁
  have hsl : (stateOf asRef inst c g).lease = some (leaseOf l) := by simp [stateOf, hl]
  have hsph : (stateOf asRef inst c g).phase = .renewing := by simp [stateOf, hp, phaseOf]
  have hlbl : labelOf (stateOf asRef inst c g) (.retransmit c.now.val) send =
      .requestRenewing (leaseOf l).addr (leaseOf l).server := by
    simp [labelOf, hsl, hsph]
  have hg : ghostNext g (stateOf asRef inst c g) (.retransmit c.now.val) c₁
      (outsOf c.config vals (stateOf asRef inst c g) (.retransmit c.now.val) [send]) = g := by
    simp [ghostNext, outsOf, hlbl, initSend]
  have hstate : stateOf asRef inst c₁ g =
      { stateOf asRef inst c g with
        xid := ofU32 x,
        sentAt := if ofU32 x = (stateOf asRef inst c g).xid then (stateOf asRef inst c g).sentAt
          else c.now.val } := by
    rw [hc₁]
    by_cases hxe : x = c.xid
    · subst hxe
      simp [stateOf, retryOrigin, hp, offersOf, valsOf]
    · have hne : ofU32 x ≠ ofU32 c.xid := fun h => hxe (DhcpEngineClient.ofU32_inj h)
      simp [stateOf, retryOrigin, hp, hxe, hne, offersOf, valsOf]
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
    · show ei2.val ≤ c.entropy_index.val + 4
      rw [hst.draws]; unfold retryDraws; split <;> omega
    · show i.val ≤ c.tries.val + 4
      rw [hst.tries]; omega
  all_goals rw [stepsOf_one]
  all_goals simp only [hsends, hvals, hg]
  case inv =>
    exact {
      config_eq := by rw [hc₁]
      values := by rw [hc₁]; exact hinv.values
      sound := hinv.sound
      offers_pos := hinv.offers_pos
      queue := by rw [itemsOf_of_holds _ _ hq₁]; exact hq₁
      queue_room := by
        have h := hst.room
        rw [itemsOf_of_holds _ _ hq₁, hc₁]
        simp only [unchecked, hl, hp, List.length_append, List.length_singleton] at h ⊢
        omega
      shape := by
        rw [hc₁]
        exact {
          lease_phase := hinv.shape.lease_phase
          candidate_phase := fun h => by simp [hst.cand] at h
          offer_count_le := hinv.shape.offer_count_le
          lease_times := hinv.shape.lease_times
          candidate_times := hinv.shape.candidate_times
          remembered_times := hinv.shape.remembered_times
          started_le := hinv.shape.started_le
          request_le := retryOrigin_le c x hinv.shape.request_le
          init_clean := by intro h; simp [hp] at h
          reboot_offers := by intro h; simp [hp] at h
          lease_clean := hinv.shape.lease_clean
          stopped_clean := by intro h; simp [hp] at h
          requesting_chosen := by intro h; simp [hp] at h
          rebooting_remembered := by intro h; simp [hp] at h
          renewing_lease := hinv.shape.renewing_lease
          informing_address := by intro h; simp [hp] at h
          inform_phase := hinv.shape.inform_phase
          reboot_ok := by intro h; simp [hp] at h
          known_dst := by intro h; simp [hp] at h
          server_host := hinv.shape.server_host
          xid_last := fun _ => rfl
          offer_rows := by intro h; simp [hp] at h
          chosen_ok := hinv.shape.chosen_ok }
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
      retry := by
        intro st' ct snt h
        rw [List.map_append, List.map_singleton, clientRetryContext_concat] at h
        simp [ctxStep, hwait] at h
      due := by
        intro r' hr'
        simp at hr'
        subst hr'
        rw [hnow]
        refine ⟨fun l' _ => ⟨fun _ t _ => le_max_left _ _, fun _ t _ => le_max_left _ _,
          fun _ t _ => le_max_left _ _⟩, fun _ _ _ _ => le_max_left _ _, fun h => ?_⟩
        rw [hwait] at h
        cases h
      no_reuse := by rw [hc₁]; exact hinv.no_reuse
      tried := by intro h; rw [hp1] at h; rcases h with h | h | h | h <;> cases h
      ctx_some := by intro h; rw [hwait] at h; cases h
      now_le := by rw [hnow]; exact hinv.now_le
      scratch_room := by rw [hc₁]; exact hinv.scratch_room }
  case step =>
    intro hi
    refine stepOk_last EInst c.config vals entropy T _ _ ?_ ?_ ?_ ?_ ?_ ?_ hi
    · refine ⟨?_, ⟨rfl, rfl⟩, expiry_must_of _ _ l c.now hsl hexp rfl, ⟨?_, ?_⟩, ?_⟩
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
        refine ⟨?_, (sendsOk_of_accepted asRef cl inst c.config vals hinv.accepted _ _ send hm rfl).1, ?_, (sendsOk_of_accepted asRef cl inst c.config vals hinv.accepted _ _ send hm rfl).2,
          ?_, ?_, ?_⟩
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
