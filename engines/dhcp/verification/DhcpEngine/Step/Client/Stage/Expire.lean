import DhcpEngine.Lemmas.Client.Stage.Timers.Parts
import DhcpEngine.Inv.Client.Frame

/-! # The expiry rounds of the pump

`ExpireOk`: the lease's expiry has come in BOUND, RENEWING or REBINDING;
`Client.expire` stops the address (a `StopAddress` notice) and restarts:
`Dhcp.ClientStep.expire` (RFC 2131 §4.4.5 "If the lease expires before the
client receives a DHCPACK, the client moves to INIT state"). The state the
spec reads loses the lease, the remembered lease and the chosen offer, and
nothing else changes: no offer is held and no INFORM address is set while a
lease is in use.

`CandidateExpireOk`: the expiry of the lease under check has come in
REQUESTING or REBOOTING; `Client.restart`: `Dhcp.ClientStep.checkExpire`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientTimers

open DhcpClientView

section Expire

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The client state the spec reads after a restart: the lease, the
remembered lease, the chosen offer, the offers, the lease under check and the
INFORM address are gone; the rest stays. -/
theorem restart_state (c : Client B M V D W S OFFERS OUT) (g : Ghost) (t ei : U64)
    (a : Std.Array (Option (Offer B)) OFFERS) (q : fictionet_core.queue.Queue (Output B) OUT)
    (pa : Option U32) :
    stateOf asRef inst { c with
        previous_address := pa, outputs := q,
        next_at := some t, choose_at := none, phase := Phase.Init, entropy_index := ei,
        tries := 0#u64, known_tried := false, inform_address := none, offer_count := 0#usize,
        lease := none, candidate := none, chosen := none, remembered := none, offers := a } g =
      { stateOf asRef inst c g with
        phase := .init, lease := none, remembered := none, chosen := none, offers := [],
        informAddr := none, checking := none } := by
  have h0 : (0#usize).val = 0 := rfl
  simp [stateOf, offersOf, usesLease, phaseOf, valsOf, h0]

/-- An expiry, a lease under check's expiry or a restart adds no
retransmission context and keeps the last 'xid'. -/
theorem init_state_facts (c : Client B M V D W S OFFERS OUT) (g : Ghost) (t ei : U64)
    (a : Std.Array (Option (Offer B)) OFFERS) (q : fictionet_core.queue.Queue (Output B) OUT)
    (pa : Option U32) :
    let c₂ : Client B M V D W S OFFERS OUT := { c with
        previous_address := pa, outputs := q,
        next_at := some t, choose_at := none, phase := Phase.Init, entropy_index := ei,
        tries := 0#u64, known_tried := false, inform_address := none, offer_count := 0#usize,
        lease := none, candidate := none, chosen := none, remembered := none, offers := a }
    (stateOf asRef inst c₂ g).retryWaiting = false ∧ (stateOf asRef inst c₂ g).lease = none ∧
      (stateOf asRef inst c₂ g).checking = none ∧ (stateOf asRef inst c₂ g).phase = .init := by
  simp [stateOf, Dhcp.ClientState.retryWaiting, phaseOf]

/-- The `Inv` and `StepOk` of a round that restarts the client and pushes
the items `pushed` (none of them a send), as a spec step `r` from the
client's own state. -/
theorem restart_round (config : ClientConfig) (vals : Slice U8) (entropy : E) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (c : Client B M V D W S OFFERS OUT) (t ei : U64) (a : Std.Array (Option (Offer B)) OFFERS)
    (q : fictionet_core.queue.Queue (Output B) OUT) (pa : Option U32) (pushed : List (Output B))
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (hq : QueueProofs.Holds q (itemsOf c.outputs ++ pushed))
    (hroom : pushed.length ≤ unchecked c)
    (hnosend : ∀ x ∈ pushed, ∀ s, x ≠ .Send s)
    (ev : Dhcp.ClientEvent) (hev : ev = .expire c.now.val)
    (hstep : Dhcp.ClientStep (stateOf asRef inst c g) ev
      { stateOf asRef inst c g with
        phase := .init, lease := none, remembered := none, chosen := none, offers := [],
        informAddr := none, checking := none } [])
    (hexp : Dhcp.ClientExpiryMust (stateOf asRef inst c g) ev)
    (hwait : (stateOf asRef inst c g).retryWaiting = false)
    (hhead : T = [] → False) :
    let c₂ : Client B M V D W S OFFERS OUT := { c with
        previous_address := pa, outputs := q,
        next_at := some t, choose_at := none, phase := Phase.Init, entropy_index := ei,
        tries := 0#u64, known_tried := false, inform_address := none, offer_count := 0#usize,
        lease := none, candidate := none, chosen := none, remembered := none, offers := a }
    StageConcl asRef inst EInst config vals entropy g T ⟨c, some ev, c₂⟩ := by
  intro c₂
  subst hev
  have hit : itemsOf q = itemsOf c.outputs ++ pushed := items_of_holds q _ hq
  have hsend : sendsIn c c₂ = [] := by
    unfold sendsIn
    show ((itemsOf q).drop (itemsOf c.outputs).length).filterMap _ = []
    rw [hit, List.drop_left]
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    cases x with
    | Send s => exact absurd rfl (hnosend _ hx s)
    | _ => rfl
  have hg : ghostNext g (stateOf asRef inst c g) (.expire c.now.val) c₂ [] = g := by
    cases g; rfl
  have hs' := restart_state asRef inst c g t ei a q pa
  obtain ⟨hw', hl', hc', hp'⟩ := init_state_facts asRef inst c g t ei a q pa
  let r : Dhcp.ClientRunStep := ⟨stateOf asRef inst c g, .expire c.now.val, stateOf asRef inst c₂ g, []⟩
  have hst : stepsOf asRef inst g [⟨c, some (.expire c.now.val), c₂⟩] =
      ([(r, ⟨c, some (.expire c.now.val), c₂⟩)], g) := by
    simp only [stepsOf, hsend, outsOf, List.map_nil, hg]
    rfl
  unfold StageConcl
  rw [hst]
  simp only
  have hmap : (T ++ [(r, (⟨c, some (.expire c.now.val), c₂⟩ : Stage _))]).map (·.1) =
      T.map (·.1) ++ [r] := by simp
  refine ⟨?_, ?_⟩
  · exact DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hinv
            [.previousAddress, .outputs, .nextAt, .chooseAt, .phase, .entropyIndex, .tries, .knownTried, .informAddress, .offerCount, .lease, .candidate, .chosen, .remembered, .offers]
            (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
            true (fun _ => rfl) false (fun h => by cases h)
            (by
              intro sf hsf
              cases sf with
                | leasePhase => exact fun h => by simp [c₂] at h
                | candidatePhase => exact fun h => by simp [c₂] at h
                | offerCountLe =>
                  dsimp only [DhcpClientInvFrame.ShapeFld.holds]
                  show (0#usize).val ≤ OFFERS.val; simp
                | leaseTimes => exact fun l h => by simp [c₂] at h
                | candidateTimes => exact fun l h => by simp [c₂] at h
                | rememberedTimes => exact fun l h => by simp [c₂] at h
                | initClean => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
                | rebootOffers => exact fun h => by simp [c₂] at h
                | leaseClean => exact fun h => by simp [c₂, usesLease] at h
                | stoppedClean => exact fun h => by simp [c₂] at h
                | requestingChosen => exact fun h => by simp [c₂] at h
                | rebootingRemembered => exact fun h => by simp [c₂] at h
                | renewingLease => exact fun h => by simp [c₂] at h
                | informingAddress => exact fun h => by simp [c₂] at h
                | informPhase => exact fun h => by simp [c₂] at h
                | rebootOk => exact fun h => by simp [c₂] at h
                | knownDst => exact fun h => by simp [c₂] at h
                | serverHost => exact fun l h => by simp [c₂] at h
                | xidLast => exact fun h => by simp [c₂] at h
                | offerRows => exact fun h => by simp [c₂] at h
                | chosenOk => exact fun o h => by simp [c₂] at h
                | _ => exact absurd hsf (by decide))
            (by
              intro f hf
              cases f with
                | queue =>
                  dsimp only [DhcpClientInvFrame.Fld.holds]
                  show QueueProofs.Holds q (itemsOf q); rw [hit]; exact hq
                | queueRoom =>
                  dsimp only [DhcpClientInvFrame.Fld.holds]
                  have := hinv.queue_room
                  show (itemsOf q).length + unchecked c₂ ≤ OUT.val
                  rw [hit, List.length_append]
                  show (itemsOf c.outputs).length + pushed.length + 0 ≤ OUT.val
                  omega
                | start => exact fun h => by simp at h
                | lastState =>
                  dsimp only [DhcpClientInvFrame.Fld.holds]
                  rw [hmap]; intro r' hr'
                  simp at hr'
                  subst hr'
                  exact ⟨rfl, le_refl _⟩
                | lastXid =>
                  dsimp only [DhcpClientInvFrame.Fld.holds]
                  rw [hmap, lastXid_snoc _ r rfl rfl]
                  exact hinv.last_xid
                | retry =>
                  dsimp only [DhcpClientInvFrame.Fld.holds]
                  intro _ _ _ h
                  rw [hmap, retry_context_snoc _ r hw'] at h
                  cases h
                | due =>
                  dsimp only [DhcpClientInvFrame.Fld.holds]
                  rw [hmap]; intro r' hr'
                  simp at hr'
                  subst hr'
                  refine ⟨fun l hl => ?_, fun l _ hl => ?_, fun hw => ?_⟩
                  · rw [hl'] at hl; cases hl
                  · rw [hc'] at hl; cases hl
                  · rw [hw'] at hw; cases hw
                | tried => exact fun h => by simp [c₂] at h
                | ctxSome => exact fun h => by rw [hw'] at h; cases h
                | _ => exact absurd hf (by decide))
  · intro i hi hle
    have hi' := concat_index T _ i hi hle
    subst hi'
    have hx : (T ++ [(r, (⟨c, some (.expire c.now.val), c₂⟩ : Stage _))])[T.length]'hi =
        (r, ⟨c, some (.expire c.now.val), c₂⟩) := List.getElem_concat_length rfl hi
    have htake : ((T ++ [(r, (⟨c, some (.expire c.now.val), c₂⟩ : Stage _))]).map (·.1)).take
        T.length = T.map (·.1) := by simp
    refine {
      step := ?_
      session := ?_
      xid := ?_
      retry := ?_
      head := ?_
      link := ?_ }
    · rw [hx]
      refine ⟨?_, ⟨?_, ?_⟩, hexp, ⟨⟨?_, ?_⟩, fun x hx => by cases hx⟩⟩
      · show Dhcp.ClientStep _ _ (stateOf asRef inst c₂ g) _
        rw [hs']; exact hstep
      · show ofU8 c.config.htype = _; rw [hinv.config_eq]
      · show ofBytes (DhcpEngineSend.hwOf c.config) = _; rw [hinv.config_eq]
      · intro _ _ _ _ _ _ _; show (stateOf asRef inst c₂ g).phase ≠ _; rw [hp']; simp
      · intro _ _ _ _ _ _ _; show (stateOf asRef inst c₂ g).phase ≠ _; rw [hp']; simp
    · rw [hx]; intro x hx; cases hx
    · rw [hx]; intro x hx; cases hx
    · rw [hx, htake]
      unfold Dhcp.ClientRetryDeadlineMust
      split
      · trivial
      · intro _ hw; exact absurd (hw.symm.trans hwait) (by decide)
    · intro h0
      cases T with
      | nil => exact absurd rfl hhead
      | cons _ _ => simp at h0
    · intro j hj hji
      have hjT : j < T.length := by omega
      rw [List.getElem_append_left hjT, hx]
      have hr0 := getLast_map_index T j hjT hji
      obtain ⟨hs0, ht0⟩ := hinv.last_state _ hr0
      obtain ⟨hl1, -, -⟩ := hinv.due _ hr0
      refine ⟨hs0, ?_, ht0⟩
      intro l hl
      have hl' : (T[j]).1.s'.lease = some l := by rw [hs0]; exact hl
      obtain ⟨e1, e2, e3⟩ := hl1 l hl'
      refine ⟨fun t hp ht => e1 (by rw [hs0]; exact hp) t ht,
        fun t hp ht => e2 (by rw [hs0]; exact hp) t ht,
        fun t hp ht => e3 (by rw [hs0]; exact hp) t ht⟩

/-- A lease in use: BOUND, RENEWING or REBINDING, with no offer, no INFORM
address and no lease under check. -/
theorem lease_in_use (config : ClientConfig) (vals : Slice U8) (entropy : E) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (c : Client B M V D W S OFFERS OUT) (L : Lease B)
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hL : c.lease = some L) :
    (c.phase = .Bound ∨ c.phase = .Renewing ∨ c.phase = .Rebinding) ∧ c.offer_count = 0#usize ∧
      c.inform_address = none ∧ c.candidate = none := by
  have hu : usesLease c.phase = true := hinv.shape.lease_phase (by rw [hL]; rfl)
  have hph : c.phase = .Bound ∨ c.phase = .Renewing ∨ c.phase = .Rebinding := by
    cases hp : c.phase <;> rw [hp] at hu <;> simp [usesLease] at hu ⊢
  refine ⟨hph, (hinv.shape.lease_clean hu).1, ?_, ?_⟩
  · cases hi : c.inform_address with
    | none => rfl
    | some _ =>
      have := hinv.shape.inform_phase (by rw [hi]; rfl)
      rcases hph with h | h | h <;> rcases this with h' | h' <;> rw [h] at h' <;> cases h'
  · cases hc : c.candidate with
    | none => rfl
    | some _ =>
      have := (hinv.shape.candidate_phase (by rw [hc]; rfl)).1
      rcases hph with h | h | h <;> rcases this with h' | h' <;> rw [h] at h' <;> cases h'

/-- The lease expires: `Dhcp.ClientStep.expire`. -/
theorem expire_ok : ExpireOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  intro _ config vals entropy c c₁ g T hinv hfresh ht hf
  have hcalm : Calm c := ⟨hinv.shape.started_le, hinv.now_le⟩
  have htm := timer_of_timer asRef cl inst c _ hcalm ht
  obtain ⟨L, hL, hx⟩ := expire_due c htm
  obtain ⟨hph, hoff, hinf, hcand⟩ := lease_in_use asRef inst EInst config vals entropy g T c L hinv hL
  rw [fire_eq_some asRef cl inst EInst entropy c .Expire (calm_start c hcalm) htm] at hf
  unfold fireBody at hf
  obtain ⟨c₂, hc₂, hf⟩ := bind_ok_inv _ _ _ hf
  simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at hf
  subst hf
  obtain ⟨c₃, hn3, hr3⟩ := expire_parts asRef cl inst EInst c c₂ entropy _ hc₂
  have hun : 1 ≤ unchecked c := by
    unfold unchecked; rw [hL]
    rcases hph with h | h | h <;> simp [h]
  have hroom := hinv.queue_room
  obtain ⟨q', hq'eq, hq'h⟩ := DhcpEngineClient.notice_spec asRef cl inst
    { c with previous_address := some (addrOf c) } (itemsOf c.outputs) hinv.queue
    (Notice.StopAddress (addrOf c)) (by omega)
  rw [hq'eq] at hn3
  simp only [Result.ok.injEq] at hn3
  subst hn3
  obtain ⟨t, ei, a, ⟨rfl, htlt, hei⟩⟩ := restart_eq asRef cl inst EInst _ c₂ entropy 0#u64 hr3
  have hev : eventOf asRef cl inst c .Expire = some (.expire c.now.val) := rfl
  rw [hev]
  have hswait : (stateOf asRef inst c g).retryWaiting = false := by
    rcases hph with h | h | h <;> simp [stateOf, Dhcp.ClientState.retryWaiting, phaseOf, h]
  have hS : ({ stateOf asRef inst c g with
      phase := .init, lease := none, remembered := none, chosen := none, offers := [],
      informAddr := none, checking := none } : Dhcp.ClientState) =
      { stateOf asRef inst c g with
        phase := .init, lease := none, remembered := none, chosen := none } := by
    have h0 : (0#usize).val = 0 := rfl
    simp [stateOf, offersOf, hoff, hinf, hcand, h0]
  have hstep : Dhcp.ClientStep (stateOf asRef inst c g) (.expire c.now.val)
      { stateOf asRef inst c g with
        phase := .init, lease := none, remembered := none, chosen := none, offers := [],
        informAddr := none, checking := none } [] := by
    rw [hS]
    refine Dhcp.ClientStep.expire _ (leaseOf L) c.now.val ?_ ?_ ?_
    · rcases hph with h | h | h <;> simp [stateOf, phaseOf, h]
    · simp [stateOf, hL]
    · exact ltT_of_rch _ _ hx
  refine ⟨restart_round asRef inst EInst config vals entropy g T c t ei a q' (some (addrOf c))
    [.Notice (Notice.StopAddress (addrOf c))] hinv hq'h (by simpa using hun)
    (fun x hx s => by simp at hx; subst hx; simp) _ rfl hstep (fun _ _ _ _ _ _ => rfl) hswait
    (fun h => by have := (hinv.start h).2.1; rw [hL] at this; cases this), ?_⟩
  have hei' : ei.val = c.entropy_index.val + 1 := hei
  exact ⟨rfl, by show ei.val ≤ c.entropy_index.val + 4; omega, by show (0#u64).val ≤ _; simp⟩

/-- The lease under check expires: `Dhcp.ClientStep.checkExpire`. -/
theorem candidate_expire_ok : CandidateExpireOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  intro _ config vals entropy c c₁ g T hinv hfresh ht hf
  have hcalm : Calm c := ⟨hinv.shape.started_le, hinv.now_le⟩
  have htm := timer_of_timer asRef cl inst c _ hcalm ht
  obtain ⟨L, hL, hx⟩ := candidate_expire_due c htm
  have hph := (hinv.shape.candidate_phase (by rw [hL]; rfl)).1
  have hlease : c.lease = none := by
    cases hl : c.lease with
    | none => rfl
    | some _ =>
      have hu := hinv.shape.lease_phase (by rw [hl]; rfl)
      rcases hph with h | h <;> rw [h] at hu <;> cases hu
  have hinf : c.inform_address = none := by
    cases hi : c.inform_address with
    | none => rfl
    | some _ =>
      have := hinv.shape.inform_phase (by rw [hi]; rfl)
      rcases hph with h | h <;> rcases this with h' | h' <;> rw [h] at h' <;> cases h'
  rw [fire_eq_some asRef cl inst EInst entropy c .CandidateExpire (calm_start c hcalm) htm] at hf
  unfold fireBody at hf
  obtain ⟨c₂, hc₂, hf⟩ := bind_ok_inv _ _ _ hf
  simp only [Result.ok.injEq, Prod.mk.injEq, true_and] at hf
  subst hf
  obtain ⟨t, ei, a, ⟨rfl, htlt, hei⟩⟩ := restart_eq asRef cl inst EInst c c₂ entropy 0#u64 hc₂
  have hev : eventOf asRef cl inst c .CandidateExpire = some (.expire c.now.val) := rfl
  rw [hev]
  have hswait : (stateOf asRef inst c g).retryWaiting = false := by
    simp [stateOf, Dhcp.ClientState.retryWaiting, hL]
  have hS : ({ stateOf asRef inst c g with
      phase := .init, lease := none, remembered := none, chosen := none, offers := [],
      informAddr := none, checking := none } : Dhcp.ClientState) =
      { stateOf asRef inst c g with
        phase := .init, lease := none, remembered := none, chosen := none, offers := [],
        checking := none } := by
    simp [stateOf, hinf]
  have hstep : Dhcp.ClientStep (stateOf asRef inst c g) (.expire c.now.val)
      { stateOf asRef inst c g with
        phase := .init, lease := none, remembered := none, chosen := none, offers := [],
        informAddr := none, checking := none } [] := by
    rw [hS]
    refine Dhcp.ClientStep.checkExpire _ (leaseOf L) c.now.val ?_ ?_ ?_
    · rcases hph with h | h <;> simp [stateOf, phaseOf, h]
    · simp [stateOf, hL]
    · exact ltT_of_rch _ _ hx
  have hexp : Dhcp.ClientExpiryMust (stateOf asRef inst c g) (.expire c.now.val) :=
    fun _ _ _ _ _ _ => rfl
  have hc : ({ c with
        previous_address := c.previous_address, outputs := c.outputs,
        next_at := some t, choose_at := none, phase := Phase.Init, entropy_index := ei,
        tries := 0#u64, known_tried := false, inform_address := none, offer_count := 0#usize,
        lease := none, candidate := none, chosen := none, remembered := none, offers := a } :
          Client B M V D W S OFFERS OUT) =
      { c with
        next_at := some t, choose_at := none, phase := Phase.Init, entropy_index := ei,
        tries := 0#u64, known_tried := false, inform_address := none, offer_count := 0#usize,
        lease := none, candidate := none, chosen := none, remembered := none, offers := a } := rfl
  have hr := restart_round asRef inst EInst config vals entropy g T c t ei a c.outputs
    c.previous_address [] hinv (by rw [List.append_nil]; exact hinv.queue) (by simp)
    (fun x hx => by cases hx) _ rfl hstep hexp hswait
    (fun h => by have := (hinv.start h).2.2.1; rw [hL] at this; cases this)
  rw [hc] at hr
  exact ⟨hr, rfl, by show ei.val ≤ c.entropy_index.val + 4; omega, by show (0#u64).val ≤ _; simp⟩

end Expire

end DhcpClientTimers
