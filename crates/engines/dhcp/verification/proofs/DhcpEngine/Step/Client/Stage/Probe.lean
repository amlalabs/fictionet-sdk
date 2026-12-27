import DhcpEngine.Lemmas.Client.Steps.Fire
import DhcpEngine.Lemmas.Client.Cmd.Facts
import DhcpEngine.Lemmas.Client.Settle
import DhcpEngine.Inv.Client.Frame

/-! # The probe stages

The result of the check of the address under check (`Client.probe` after
its guards): clear binds the lease (`Client.bind`, `Dhcp.ClientStep.checkClear`),
in use sends a DHCPDECLINE and restarts (`Client.decline`,
`Dhcp.ClientStep.checkInUse`). Each is one step of the run; this module
proves its `StageConcl`, `Grow` and that the pump after it settles. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientView

section Probe

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The address under check is in use: the DHCPDECLINE and the restart are
one `checkInUse` step. -/
theorem decline_stage (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (l : Lease B)
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (hsends : SendsOk asRef cl inst (OFFERS := OFFERS) (OUT := OUT) config vals)
    (hw : Client.within asRef cl inst c = ok true)
    (hroom : Client.output_room asRef cl inst c = ok true)
    (hc : c.candidate = some l)
    (h : Client.decline asRef cl inst EInst c entropy = ok c₁) :
    StageConcl asRef inst EInst config vals entropy g T ⟨c, some (.checked true c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
  obtain ⟨hn, he, -⟩ := within_fresh asRef cl inst c hw
  have hq := hinv.queue
  have hlen := room_of_ok asRef cl inst c _ hq hroom
  obtain ⟨hph, -⟩ := hinv.shape.candidate_phase (by simp [hc])
  have hinf : c.inform_address = none := by
    cases hia : c.inform_address with
    | none => rfl
    | some a =>
      rcases hinv.shape.inform_phase (by simp [hia]) with h1 | h1 <;> rcases hph with h2 | h2 <;>
        rw [h1] at h2 <;> cases h2
  have hvals := valsOf_of inst c vals hinv.values
  have hcfg := hinv.config_eq
  subst hcfg
  obtain ⟨rd⟩ := decline_of_ok asRef cl inst EInst entropy c c₁ l hc _ hq (by omega) hn he h
  have hei1 := rd.ei1_val
  have hmsg := rd.message
  have hq' := rd.queue_holds
  have hc₁ := rd.client_eq
  have hei' := rd.ei'_val
  have ht1 := rd.delay_lo
  have ht2 := rd.delay_hi
  have hxid := rd.xid_rule
  set xid := rd.xid
  set ei1 := rd.ei1
  set send := rd.send
  set q' := rd.outputs
  set t := rd.next_at
  set ei' := rd.ei'
  set a := rd.offers
  rw [hc₁]
  -- The stage and its one step.
  let e : Dhcp.ClientEvent := .checked true c.now.val
  let R0 : Client B M V D W S OFFERS OUT := { c with last_xid := some xid, entropy_index := ei1 }
  let R1 : Client B M V D W S OFFERS OUT := { R0 with outputs := q' }
  let R : Client B M V D W S OFFERS OUT := { R1 with
    next_at := some t, choose_at := none, phase := Phase.Init, entropy_index := ei',
    tries := 0#u64, known_tried := false, inform_address := none, offer_count := 0#usize,
    lease := none, candidate := none, chosen := none, remembered := none, offers := a }
  let st : Stage (Client B M V D W S OFFERS OUT) := ⟨c, some e, R⟩
  let send' : Send := { send with xid := xid }
  let msg := DhcpEngineSend.sendToMessage c.config vals.val send'
  let lab : Dhcp.ClientSend := .decline (leaseOf l).addr (leaseOf l).server
  have hsendsIn : sendsIn c R = [send'] := by
    rw [sendsIn_of c R _ _ hq (by exact hq')]
    rfl
  have hout : (oneStep asRef inst g st e).1.out =
      [(lab, msg, bytesOf c.config vals send', DhcpEngineSend.sendToDest send')] := by
    show outsOf c.config (valsOf inst c) (stateOf asRef inst c g) e (sendsIn c R) = _
    rw [hsendsIn, hvals]
    simp [outsOf, labelOf, stateOf, hc, e, lab, msg]
  have hg' : (oneStep asRef inst g st e).2 = g := by
    show ghostNext g (stateOf asRef inst c g) e R (oneStep asRef inst g st e).1.out = g
    rw [hout]
    simp [ghostNext, initSend, lab, e]
  have hs' : (oneStep asRef inst g st e).1.s' =
      { stateOf asRef inst c g with
          phase := .init, lease := none, remembered := none,
          chosen := none, offers := [], checking := none } := by
    show stateOf asRef inst R (oneStep asRef inst g st e).2 = _
    rw [hg']
    simp [stateOf, R, R1, R0, hinf, holdsOffers, usesLease, phaseOf, valsOf]
  -- The step is a `checkInUse` step.
  let r := (oneStep asRef inst g st e).1
  have hck : (stateOf asRef inst c g).checking = some (leaseOf l) := by simp [stateOf, hc]
  have hphs : (stateOf asRef inst c g).phase = .requesting ∨
      (stateOf asRef inst c g).phase = .rebooting := by
    rcases hph with h1 | h1 <;> simp [stateOf, h1, phaseOf]
  have hspec : Dhcp.ClientStep r.s r.e r.s' (r.out.map fun x => (x.1, x.2.1)) := by
    show Dhcp.ClientStep (stateOf asRef inst c g) e (oneStep asRef inst g st e).1.s'
      ((oneStep asRef inst g st e).1.out.map fun x => (x.1, x.2.1))
    rw [hs', hout]
    exact Dhcp.ClientStep.checkInUse _ (leaseOf l) c.now.val msg hphs hck
  have hmust0 := DhcpEngineSend.message_client_send_must asRef cl inst R0
    (.Decline l.configuration.address l.server) noMessage send vals.val
    (fun _ _ _ h => by cases h) hmsg
  have hmust : Dhcp.ClientSendMust (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
      lab msg :=
    DhcpEngineClient.client_send_must_xid (s := .decline (leaseOf l).addr (leaseOf l).server)
      (m := DhcpEngineSend.sendToMessage c.config vals.val send) (ofU32 xid)
      (fun _ _ _ _ h => by cases h) hmust0
  have hknown := sound_known c.config OUT hinv.sound
  have hdest : Dhcp.ClientDestOk lab (c.config.known_server.map ofU32)
      (DhcpEngineSend.sendToDest send') :=
    DhcpEngineSend.message_client_dest_ok asRef cl inst R0
      (.Decline l.configuration.address l.server) noMessage send hknown
      (fun _ _ h => by rcases h with h | h <;> cases h) hmsg
  obtain ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, hmt, -, ⟨-, -, hsecs, -⟩⟩⟩⟩⟩ := id hmust
  have hconf : Dhcp.Conforms (bytesOf c.config vals send') msg ∧
      Dhcp.DatagramSizeOk (bytesOf c.config vals send') (DhcpEngineSend.sendToDest send') :=
    hsends R0 (.Decline l.configuration.address l.server) send (some xid) rfl hmsg
  have hstepok : Dhcp.ClientStepOk (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
      (c.config.known_server.map ofU32) r.s r.e r.s' r.out := by
    refine ⟨hspec, ⟨rfl, rfl⟩, ?_, ⟨?_, ?_⟩⟩
    · intro l' x hu
      change (stateOf asRef inst c g).usesAddress = true at hu
      rcases hphs with h1 | h1 <;> simp [Dhcp.ClientState.usesAddress, h1] at hu
    · refine ⟨fun l' t hb => ?_, fun l' t hb => ?_⟩ <;>
        change (stateOf asRef inst c g).phase = _ at hb <;>
        rcases hphs with h1 | h1 <;> rw [h1] at hb <;> cases hb
    · intro x hx
      have hx' : x = (lab, msg, bytesOf c.config vals send', DhcpEngineSend.sendToDest send') := by
        rw [hout] at hx; exact List.mem_singleton.1 hx
      subst hx'
      refine ⟨hmust, hconf.1, hdest, ⟨hconf.2, ?_, ?_, Or.inl hsecs⟩⟩
      · show (DhcpEngineSend.sendToMessage c.config vals.val send').opts 61 =
          (stateOf asRef inst c g).clientId
        simp [stateOf, hvals, sendToMessage_opts61]
      · intro h1
        rw [hs'] at h1
        rcases h1 with h1 | h1 | h1 | h1 <;> cases h1
  have hsess : ∀ x ∈ r.out,
      SessionFacts (sessionCid c.config vals) (sessionPrl c.config vals) x.2.1 := by
    intro x hx
    have hx' : x = (lab, msg, bytesOf c.config vals send', DhcpEngineSend.sendToDest send') := by
      rw [hout] at hx; exact List.mem_singleton.1 hx
    subst hx'
    refine ⟨rfl, fun hd => ?_⟩
    rw [hmt] at hd
    rcases hd with hd | hd <;> simp [lab, Dhcp.ClientSend.type] at hd
  have hxidm : Dhcp.XidMust id (wordAt EInst entropy c.entropy_index)
      (Dhcp.lastXid (T.map (·.1))) r := by
    intro x hx _
    have hx' : x = (lab, msg, bytesOf c.config vals send', DhcpEngineSend.sendToDest send') := by
      rw [hout] at hx; exact List.mem_singleton.1 hx
    subst hx'
    rcases hxid with hw | ⟨-, prev, hl, hxp⟩
    · left
      rw [wordAt_of EInst entropy _ xid hw]
      rfl
    · right; left
      refine ⟨rfl, ofU32 prev, ?_, ?_⟩
      · rw [hinv.last_xid, hl]; rfl
      · show ofU32 xid = ofU32 prev + 1
        rw [hxp, ofU32_succ]
  have hok := stepOk_one asRef inst EInst c.config vals entropy c g T hinv r st rfl rfl rfl
    hstepok hsess hxidm
    (fun hT => by have := (hinv.start hT).2.2.1; rw [hc] at this; cases this)
    rfl (fun _ h => by cases h)
    (Or.inr (Or.inl (by
      change (stateOf asRef inst c g).retryWaiting = false
      simp [Dhcp.ClientState.retryWaiting, hck])))
  -- `Inv` after the step.
  have hitems : itemsOf R.outputs = itemsOf c.outputs ++ [.Send send'] :=
    itemsOf_of_holds _ _ hq'
  have hwait : r.s'.retryWaiting = false := by
    rw [hs']; simp [Dhcp.ClientState.retryWaiting]
  have hinv' : Inv asRef inst EInst c.config vals entropy R (oneStep asRef inst g st e).2
      (T ++ [(r, st)]) := DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hinv
        [.lastXid, .entropyIndex, .outputs, .nextAt, .chooseAt, .phase, .tries, .knownTried, .informAddress, .offerCount, .lease, .candidate, .chosen, .remembered, .offers]
        (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
        true (fun _ => hg') false (fun h => by cases h)
        (by
          intro sf hsf
          cases sf with
            | leasePhase =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | candidatePhase =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | offerCountLe =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | leaseTimes =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | candidateTimes =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | rememberedTimes =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | initClean => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
            | rebootOffers => exact fun h => by simp [R] at h
            | leaseClean => exact fun h => by simp [R, usesLease] at h
            | stoppedClean => exact fun h => by simp [R] at h
            | requestingChosen => exact fun h => by simp [R] at h
            | rebootingRemembered => exact fun h => by simp [R] at h
            | renewingLease => exact fun h => by simp [R] at h
            | informingAddress => exact fun h => by simp [R] at h
            | informPhase => exact fun h => by simp [R] at h
            | rebootOk => exact fun h => by simp [R] at h
            | knownDst => exact fun h => by simp [R] at h
            | serverHost => exact fun l' h => by simp [R] at h
            | xidLast => exact fun h => by simp [R] at h
            | offerRows => exact fun h => by simp [R] at h
            | chosenOk => exact fun o h => by simp [R] at h
            | _ => exact absurd hsf (by decide))
        (by
          intro f hf
          cases f with
            | queue =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [hitems]; exact hq'
            | queueRoom =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [hitems]
              simp only [List.length_append, List.length_singleton, unchecked, R]
              omega
            | start => exact fun h => by simp at h
            | lastState =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append,
                List.getLast?_singleton, Option.some_or, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              exact ⟨rfl, le_refl _⟩
            | lastXid =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [List.map_append, List.map_singleton,
                lastXid_one_send _ r _ hout (by simp [lab, Dhcp.ClientSend.picksXid])]
              rfl
            | retry =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro start count sent hctx
              rw [List.map_append, List.map_singleton, retryContext_one_idle _ r hwait] at hctx
              cases hctx
            | due =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              simp only [List.map_append, List.map_cons, List.map_nil, List.getLast?_append,
                List.getLast?_singleton, Option.some_or, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              refine ⟨fun l' hl' => ?_, fun l' t hl' => ?_, fun hw' => ?_⟩
              · rw [hs'] at hl'; cases hl'
              · rw [hs'] at hl'; cases hl'
              · rw [hwait] at hw'; cases hw'
            | tried => exact fun h => by simp [R] at h
            | collected => exact fun h => by simp [R] at h
            | ctxSome =>
              exact (fun h => by
                rw [hg'] at h
                change (stateOf asRef inst R g).retryWaiting = true at h
                simp [stateOf, R, Dhcp.ClientState.retryWaiting, phaseOf] at h)
            | _ => exact absurd hf (by decide))
  have hsteps := stepsOf_one asRef inst g st e rfl
  refine ⟨stageConcl_one asRef inst EInst c.config vals entropy g T st e rfl hinv' hok, ?_, ?_⟩
  · refine ⟨rfl, ?_, ?_⟩
    · show ei'.val ≤ c.entropy_index.val + 4
      rw [hei']; omega
    · show (0#u64).val ≤ c.tries.val + 4
      simp
  · apply settles_of_quiet asRef cl inst EInst entropy R
    apply quiet_of_timer_none asRef cl inst EInst entropy R
    apply timer_none_of asRef cl inst R rfl rfl (by simp [R])
    intro t' ht'
    simp only [R, Option.some.injEq] at ht'
    subst ht'
    show c.now.val < t.val
    omega

/-- A quiet client's lease under check has not expired. -/
theorem quiet_candidate (entropy : E) (c : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hs : c.started_at.val + 60000 < 2 ^ 64) (hq : Quiet asRef cl inst EInst entropy c)
    (hl : c.lease = none) (hc : c.candidate = some l) :
    Dhcp.ltT (some c.now.val) (leaseOf l).expiry = true := by
  cases hr : DhcpClientTimers.rch c.now l.expires with
  | true =>
    have ht : DhcpClientTimers.timerOf c = some .CandidateExpire := by
      simp [DhcpClientTimers.timerOf, DhcpClientTimers.candOf, hl, hc, hr]
    have := DhcpClientTimers.fire_lease_true asRef cl inst EInst entropy c c _ hs ht rfl false hq
    cases this
  | false =>
    cases he : l.expires with
    | none => simp [leaseOf, he, Dhcp.ltT]
    | some x =>
      have hnot : ¬ (x.val ≤ c.now.val) := by
        intro hle
        have := (DhcpClientTimers.rch_iff c.now l.expires).2 ⟨x, he, hle⟩
        rw [hr] at this; cases this
      simp [leaseOf, he, Dhcp.ltT]
      omega

/-- The address under check is clear: the bind is one `checkClear` step. -/
theorem bind_stage (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (l : Lease B)
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (hw : Client.within asRef cl inst c = ok true)
    (hroom : Client.output_room asRef cl inst c = ok true)
    (hquiet : Quiet asRef cl inst EInst entropy c)
    (hc : c.candidate = some l)
    (h : Client.bind asRef cl inst c = ok c₁) :
    StageConcl asRef inst EInst config vals entropy g T ⟨c, some (.checked false c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
  obtain ⟨hn, he, -⟩ := within_fresh asRef cl inst c hw
  have hq := hinv.queue
  have hlen := room_of_ok asRef cl inst c _ hq hroom
  obtain ⟨hph, -⟩ := hinv.shape.candidate_phase (by simp [hc])
  have hnol : c.lease = none := by
    cases hlc : c.lease with
    | none => rfl
    | some l' =>
      have := hinv.shape.lease_phase (by simp [hlc])
      rcases hph with h1 | h1 <;> rw [h1] at this <;> cases this
  have hinf : c.inform_address = none := by
    cases hia : c.inform_address with
    | none => rfl
    | some a =>
      rcases hinv.shape.inform_phase (by simp [hia]) with h1 | h1 <;> rcases hph with h2 | h2 <;>
        rw [h1] at h2 <;> cases h2
  have hcfg := hinv.config_eq
  subst hcfg
  have hstart := hinv.shape.started_le
  have hlive := quiet_candidate asRef cl inst EInst entropy c l (by omega) hquiet hnol hc
  obtain ⟨a, q', new, ⟨hc₁, hq', hnew3, hnews⟩⟩ :=
    bind_of_ok asRef cl inst c c₁ l hc _ hq (by omega) h
  subst hc₁
  let e : Dhcp.ClientEvent := .checked false c.now.val
  let R : Client B M V D W S OFFERS OUT := { c with
    next_at := none, phase := Phase.Bound, lease := some l, candidate := none,
    chosen := none, remembered := none, choose_at := none, offer_count := 0#usize,
    previous_address := none, offers := a, outputs := q' }
  let st : Stage (Client B M V D W S OFFERS OUT) := ⟨c, some e, R⟩
  let nr : List Dhcp.IPv4 :=
    if (stateOf asRef inst c g).phase = .requesting then g.noReuse.filter (· ≠ (leaseOf l).addr)
    else g.noReuse
  have hsendsIn : sendsIn c R = [] := by
    rw [sendsIn_of c R _ _ hq (by exact hq')]
    exact sends_none new hnews
  have hout : (oneStep asRef inst g st e).1.out = [] := by
    show outsOf c.config (valsOf inst c) (stateOf asRef inst c g) e (sendsIn c R) = []
    rw [hsendsIn]
    rfl
  have hck : (stateOf asRef inst c g).checking = some (leaseOf l) := by simp [stateOf, hc]
  have hg' : (oneStep asRef inst g st e).2 = ⟨g.lastDst, g.broadcastTried, nr, g.offers⟩ := by
    show ghostNext g (stateOf asRef inst c g) e R (oneStep asRef inst g st e).1.out = _
    rw [hout]
    simp only [ghostNext, e, hck, nr, List.filter_nil, List.getLast?_nil]
  have hs' : (oneStep asRef inst g st e).1.s' =
      { stateOf asRef inst c g with
          phase := .bound, lease := some (leaseOf l), remembered := some (leaseOf l),
          checking := none, chosen := none, offers := [], noReuse := nr } := by
    show stateOf asRef inst R (oneStep asRef inst g st e).2 = _
    rw [hg']
    simp [stateOf, R, holdsOffers, usesLease, phaseOf, valsOf]
  let r := (oneStep asRef inst g st e).1
  have hphs : (stateOf asRef inst c g).phase = .requesting ∨
      (stateOf asRef inst c g).phase = .rebooting := by
    rcases hph with h1 | h1 <;> simp [stateOf, h1, phaseOf]
  have hspec : Dhcp.ClientStep r.s r.e r.s' (r.out.map fun x => (x.1, x.2.1)) := by
    show Dhcp.ClientStep (stateOf asRef inst c g) e (oneStep asRef inst g st e).1.s'
      ((oneStep asRef inst g st e).1.out.map fun x => (x.1, x.2.1))
    rw [hs', hout]
    exact Dhcp.ClientStep.checkClear _ (leaseOf l) c.now.val hphs hck hlive
  have hstepok : Dhcp.ClientStepOk (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
      (c.config.known_server.map ofU32) r.s r.e r.s' r.out := by
    refine ⟨hspec, ⟨rfl, rfl⟩, ?_, ⟨?_, ?_⟩⟩
    · intro l' x hu
      change (stateOf asRef inst c g).usesAddress = true at hu
      rcases hphs with h1 | h1 <;> simp [Dhcp.ClientState.usesAddress, h1] at hu
    · refine ⟨fun l' t hb => ?_, fun l' t hb => ?_⟩ <;>
        change (stateOf asRef inst c g).phase = _ at hb <;>
        rcases hphs with h1 | h1 <;> rw [h1] at hb <;> cases hb
    · intro x hx
      change x ∈ (oneStep asRef inst g st e).1.out at hx
      rw [hout] at hx; cases hx
  have hsess : ∀ x ∈ r.out,
      SessionFacts (sessionCid c.config vals) (sessionPrl c.config vals) x.2.1 := by
    intro x hx
    change x ∈ (oneStep asRef inst g st e).1.out at hx
    rw [hout] at hx; cases hx
  have hxidm : Dhcp.XidMust id (wordAt EInst entropy c.entropy_index)
      (Dhcp.lastXid (T.map (·.1))) r := by
    intro x hx
    change x ∈ (oneStep asRef inst g st e).1.out at hx
    rw [hout] at hx; cases hx
  have hok := stepOk_one asRef inst EInst c.config vals entropy c g T hinv r st rfl rfl rfl
    hstepok hsess hxidm
    (fun hT => by have := (hinv.start hT).2.2.1; rw [hc] at this; cases this)
    rfl (fun _ h => by cases h)
    (Or.inr (Or.inl (by
      change (stateOf asRef inst c g).retryWaiting = false
      simp [Dhcp.ClientState.retryWaiting, hck])))
  have hitems : itemsOf R.outputs = itemsOf c.outputs ++ new := itemsOf_of_holds _ _ hq'
  have hwait : r.s'.retryWaiting = false := by
    change (oneStep asRef inst g st e).1.s'.retryWaiting = false
    rw [hs']; simp [Dhcp.ClientState.retryWaiting]
  have hlast : ((T ++ [(r, st)]).map (·.1)).getLast? = some r := by simp
  have hinv' : Inv asRef inst EInst c.config vals entropy R (oneStep asRef inst g st e).2
      (T ++ [(r, st)]) := DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hinv
        [.nextAt, .phase, .lease, .candidate, .chosen, .remembered, .chooseAt, .offerCount,
          .previousAddress, .offers, .outputs]
        (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
        false (fun h => by cases h) false (fun h => by cases h)
        (by
          intro sf hsf
          cases sf with
            | leasePhase =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R, usesLease]
            | candidatePhase =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | offerCountLe =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | leaseTimes =>
              exact (fun l' h' => by
                simp only [R, Option.some.injEq] at h'
                subst h'
                exact hinv.shape.candidate_times l hc)
            | candidateTimes =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | rememberedTimes =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | initClean => exact fun h' => by rcases h' with h' | h' <;> simp [R] at h'
            | rebootOffers => exact fun h' => by simp [R] at h'
            | leaseClean => exact fun _ => ⟨rfl, rfl⟩
            | stoppedClean => exact fun h' => by simp [R] at h'
            | requestingChosen => exact fun h' => by simp [R] at h'
            | rebootingRemembered => exact fun h' => by simp [R] at h'
            | renewingLease => exact fun h' => by rcases h' with h' | h' <;> simp [R] at h'
            | informingAddress => exact fun h' => by simp [R] at h'
            | informPhase => exact fun h' => by simp [R, hinf] at h'
            | rebootOk => exact fun h' => by rcases h' with h' | h' <;> simp [R] at h'
            | knownDst => exact fun h' => by simp [R] at h'
            | serverHost =>
              exact (fun l' h' => by
                simp only [R] at h'
                rcases h' with h' | h' | h'
                · simp only [Option.some.injEq] at h'
                  subst h'
                  exact hinv.shape.server_host l (Or.inr (Or.inr hc))
                · cases h'
                · cases h')
            | xidLast =>
              exact (fun h' => by
                rcases h' with h' | h' | h' | h' | h' | h' <;> simp [R] at h')
            | offerRows => exact fun h' => by simp [R] at h'
            | chosenOk => exact fun o h' => by simp [R] at h'
            | _ => exact absurd hsf (by decide))
        (by
          intro f hf
          cases f with
            | queue =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [hitems]; exact hq'
            | queueRoom =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [hitems]
              simp only [List.length_append, unchecked, R]
              omega
            | start => exact fun h' => by simp at h'
            | lastState =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              rw [hlast, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              exact ⟨rfl, le_refl _⟩
            | lastXid =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              rw [List.map_append, List.map_singleton,
                lastXid_one_keep _ r rfl (fun x hx => by
                  change x ∈ (oneStep asRef inst g st e).1.out at hx
                  rw [hout] at hx; cases hx), hinv.last_xid]
            | retry =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro start count sent hctx
              rw [List.map_append, List.map_singleton, retryContext_one_idle _ r hwait] at hctx
              cases hctx
            | due =>
              dsimp only [DhcpClientInvFrame.Fld.holds]
              intro r' hr'
              rw [hlast, Option.mem_def, Option.some.injEq] at hr'
              subst hr'
              refine ⟨fun l' hl' => ?_, fun l' t hl' => ?_, fun hw' => ?_⟩
              · refine ⟨fun _ t _ => le_max_left _ _, fun _ t _ => le_max_left _ _,
                  fun _ t _ => le_max_left _ _⟩
              · change (oneStep asRef inst g st e).1.s'.checking = some l' at hl'
                rw [hs'] at hl'; cases hl'
              · rw [hwait] at hw'; cases hw'
            | noReuse =>
              exact (fun hrej => by
                rw [hg']
                show nr = []
                have h0 := hinv.no_reuse hrej
                simp only [nr, h0, List.filter_nil, ite_self])
            | tried =>
              exact (fun h' => by
                rcases h' with h' | h' | h' | h' <;> simp [R] at h')
            | collected => exact fun h => by simp [R] at h
            | ctxSome =>
              exact (fun h' => by
                change (stateOf asRef inst R _).retryWaiting = true at h'
                simp [stateOf, R, Dhcp.ClientState.retryWaiting, phaseOf] at h')
            | _ => exact absurd hf (by decide))
  refine ⟨stageConcl_one asRef inst EInst c.config vals entropy g T st e rfl hinv' hok, ?_, ?_⟩
  · exact ⟨rfl, by show c.entropy_index.val ≤ c.entropy_index.val + 4; omega,
      by show c.tries.val ≤ c.tries.val + 4; omega⟩
  · exact DhcpClientTimers.settles3 asRef cl inst EInst entropy R ⟨hstart, hn⟩

end Probe

end DhcpClientView
