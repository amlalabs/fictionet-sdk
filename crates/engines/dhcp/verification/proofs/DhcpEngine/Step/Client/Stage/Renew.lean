import DhcpEngine.Lemmas.Client.Stage.Sent
import DhcpEngine.Lemmas.Client.Cmd.Facts
import DhcpEngine.Lemmas.Client.Cmd.Send
import DhcpEngine.Lemmas.Client.Settle
import DhcpEngine.Inv.Client.Frame

/-! # The commands that end or renew a lease

`RenewEarly` from BOUND (`Client.begin_renewal`) is one
`Dhcp.ClientStep.renew` step: the DHCPREQUEST to the leasing server, before
T1 as RFC 2131 §4.4.5 allows ("A client MAY choose to renew or extend its
lease prior to T1"). `Release` (`Client.release`) is one
`Dhcp.ClientStep.release` step: the DHCPRELEASE, and the client stops. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpAddress (num)

namespace DhcpClientView

section Renew

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- The server of a lease the client holds is no broadcast address. -/
theorem server_not_broadcast (l : Lease B) (h : Dhcp.hostAddress (ofU32 (num l.server)) = true) :
    DhcpEngineSend.ipOf l.server ≠ Dhcp.limitedBroadcast := by
  rw [ne_eq, DhcpEngineSend.ipOf_eq_limitedBroadcast]
  intro hb
  rw [hb, broadcast_not_host] at h
  cases h

/-- The 'xid' a client picks meets `Dhcp.XidMust` for a step that is no
start: the entropy word, or the next sequential one after the last. -/
theorem picked_xid (entropy : E) (c : Client B M O Q V W S) (x : U32)
    (pre : List Dhcp.ClientRunStep) (hlast : Dhcp.lastXid pre = c.last_xid.map ofU32)
    (hx : EInst.word entropy c.entropy_index = ok x ∨
      (c.config.sequential_identifiers = true ∧
        ∃ prev, c.last_xid = some prev ∧ x = U32.wrapping_add prev 1#u32))
    (e : Dhcp.ClientEvent) (hs : e.isStart = false) :
    ofU32 x = id (wordAt EInst entropy c.entropy_index) ∨
      (e.isStart = false ∧ ∃ p, Dhcp.lastXid pre = some p ∧ ofU32 x = p + 1) := by
  rcases hx with hw | ⟨-, prev, hl, hxp⟩
  · left
    rw [wordAt_of EInst entropy _ x hw]
    rfl
  · right
    refine ⟨hs, ofU32 prev, by rw [hlast, hl]; rfl, ?_⟩
    rw [hxp, ofU32_succ]

/-- `RenewEarly` from BOUND is one `renew` step. -/
theorem renew_stage (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) (l : Lease B)
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T)
    (hw : Client.within asRef cl inst c = ok true)
    (hquiet : Quiet asRef cl inst EInst entropy c)
    (hp : c.phase = .Bound) (hl : c.lease = some l)
    (h : Client.begin_renewal asRef cl inst EInst c entropy false = ok c₁) :
    StageConcl asRef inst OUT EInst config vals entropy g T ⟨c, some (.timeT1 c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
  obtain ⟨hn, he, -⟩ := within_fresh asRef cl inst c hw
  have hq := hinv.queue
  have hroom0 := hinv.queue_room
  have hcfg := hinv.config_eq
  subst hcfg
  have hunc : unchecked c = 3 := by simp [unchecked, hl, hp]
  rw [hunc] at hroom0
  have hvals := valsOf_of inst c vals hinv.values
  have hknown := hinv.known
  have hsrvh := hinv.shape.server_host l (Or.inl hl)
  have hlive := quiet_lease asRef cl inst EInst entropy c l
    (by have := hinv.shape.started_le; omega) hquiet hl
  obtain ⟨hoff0, hcho0⟩ := hinv.shape.lease_clean (by simp [hp, usesLease])
  have hcand0 : c.candidate = none := by
    cases hcc : c.candidate with
    | none => rfl
    | some l' =>
      obtain ⟨h1, -⟩ := hinv.shape.candidate_phase (by simp [hcc])
      rcases h1 with h1 | h1 <;> rw [hp] at h1 <;> cases h1
  obtain ⟨rr⟩ :=
    renew_of_ok asRef cl inst EInst entropy c c₁ l hp hl _ hq (by omega) he h
  have hmsg := rr.message
  have hq' := rr.queue_holds
  have hc₁ := rr.client_eq
  have hei := rr.ei_next_le
  have hx := rr.xid_rule
  set x := rr.xid
  set ei := rr.ei
  set send := rr.send
  set q := rr.outputs
  set nt := rr.next_at
  set ei2 := rr.ei_next
  rw [hc₁]
  let cM : Client B M O Q V W S := { c with
    phase := Phase.Renewing, started_at := c.now, lease := some l, xid := x, last_xid := some x,
    entropy_index := ei, tries := 1#u64, request_at := c.now }
  let R : Client B M O Q V W S := { cM with
    outputs := q, next_at := some nt, entropy_index := ei2 }
  let e : Dhcp.ClientEvent := .timeT1 c.now.val
  let st : Stage (Client B M O Q V W S) := ⟨c, some e, R⟩
  let msg := DhcpEngineSend.sendToMessage c.config vals.val send
  let dst := DhcpEngineSend.sendToDest send
  let lab : Dhcp.ClientSend := .requestRenewing (leaseOf l).addr (leaseOf l).server
  have hsend : send = DhcpEngineSend.messageOf cM (.Renew l.configuration.address l.server) :=
    DhcpEffect.ok_inj (hmsg.symm.trans (DhcpEngineSend.message_eq asRef cl inst cM (.Renew l.configuration.address l.server)))
  have hsecs0 : (DhcpEffect.elapsedOf cM.now cM.started_at).val = 0 := by
    rw [DhcpEffect.elapsedOf_val]; simp [cM]
  have hsendsIn : sendsIn inst c R = [send] := by
    rw [sendsIn_of inst c R _ _ hq (by exact hq')]
    rfl
  have hout : (oneStep asRef inst g st e).1.out = [(lab, msg, bytesOf inst c send, dst)] := by
    show outsOf inst c (valsOf inst c) (stateOf asRef inst c g) e (sendsIn inst c R) = _
    rw [hsendsIn, hvals]
    simp [outsOf, labelOf, stateOf, hl, e, lab, msg, dst]
  have hg' : (oneStep asRef inst g st e).2 = g := by
    show ghostNext g (stateOf asRef inst c g) e R (oneStep asRef inst g st e).1.out = g
    rw [hout]
    simp [ghostNext, initSend, lab, e]
  have hmx : msg.xid = ofU32 x := by
    show (DhcpEngineSend.sendToMessage c.config vals.val send).xid = _
    rw [hsend]; rfl
  have hs' : (oneStep asRef inst g st e).1.s' =
      { stateOf asRef inst c g with
          phase := .renewing, xid := msg.xid, sentAt := c.now.val,
          processStartedAt := c.now.val } := by
    show stateOf asRef inst R (oneStep asRef inst g st e).2 = _
    rw [hg', hmx]
    simp [stateOf, R, cM, hl, hp, holdsOffers, usesLease, phaseOf, valsOf]
  let r := (oneStep asRef inst g st e).1
  have hsph : (stateOf asRef inst c g).phase = .bound := by simp [stateOf, hp, phaseOf]
  have hsl : (stateOf asRef inst c g).lease = some (leaseOf l) := by simp [stateOf, hl]
  have hspec : Dhcp.ClientStep r.s r.e r.s' (r.out.map fun x => (x.1, x.2.1)) := by
    show Dhcp.ClientStep (stateOf asRef inst c g) e (oneStep asRef inst g st e).1.s'
      ((oneStep asRef inst g st e).1.out.map fun x => (x.1, x.2.1))
    rw [hs', hout]
    exact Dhcp.ClientStep.renew _ (leaseOf l) c.now.val msg hsph hsl
  have hmust : Dhcp.ClientSendMust (ofU8 c.config.htype)
      (ofBytes (DhcpEngineSend.hwOf c.config)) lab msg :=
    DhcpEngineSend.message_client_send_must asRef cl inst cM
      (.Renew l.configuration.address l.server) noMessage send vals.val
      (fun _ _ _ h => by cases h) hmsg
  have hdest : Dhcp.ClientDestOk lab (c.config.known_server.map DhcpEngineSend.ipOf) dst :=
    DhcpEngineSend.message_client_dest_ok asRef cl inst cM
      (.Renew l.configuration.address l.server) noMessage send hknown
      (fun _ s' h => by
        rcases h with h | h <;> cases h
        exact server_not_broadcast l hsrvh) hmsg
  obtain ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, hmt, -, -⟩⟩⟩⟩ := id hmust
  have hconf : Dhcp.Conforms (bytesOf inst c send) msg ∧
      Dhcp.DatagramSizeOk (bytesOf inst c send) dst :=
    hinv.sent cl (by rfl) hmsg none
  have hmsecs : msg.secs = 0 := by
    show DhcpEngineSend.u16Of send.secs = 0
    rw [hsend]
    show UInt16.ofNat (DhcpEffect.elapsedOf cM.now cM.started_at).val = 0
    rw [hsecs0]; rfl
  have hstepok : Dhcp.ClientStepOk (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
      (c.config.known_server.map DhcpEngineSend.ipOf) r.s r.e r.s' r.out := by
    refine ⟨hspec, ⟨rfl, rfl⟩, ?_, ⟨?_, ?_⟩⟩
    · intro l' x' _ hl' hx' hle
      change (stateOf asRef inst c g).lease = some l' at hl'
      rw [hsl, Option.some.injEq] at hl'
      subst hl'
      change x' ≤ c.now.val at hle
      rw [hx'] at hlive
      simp [Dhcp.ltT] at hlive
      omega
    · refine ⟨fun l' t _ _ _ _ _ => ?_, fun l' t hb => ?_⟩
      · change (oneStep asRef inst g st e).1.s'.phase ≠ _
        rw [hs']; simp
      · change (stateOf asRef inst c g).phase = _ at hb
        rw [hsph] at hb; cases hb
    · intro y hy
      change y ∈ (oneStep asRef inst g st e).1.out at hy
      rw [hout] at hy
      have hy' := List.mem_singleton.1 hy
      subst hy'
      refine ⟨hmust, hconf.1, hdest, ⟨hconf.2, ?_, ?_, Or.inl hmsecs⟩⟩
      · show msg.opts 61 = (stateOf asRef inst c g).clientId
        simp [stateOf, hvals, msg, sendToMessage_opts61]
      · intro h1
        change (oneStep asRef inst g st e).1.s'.phase = _ ∨ _ ∨ _ ∨ _ at h1
        rw [hs'] at h1
        rcases h1 with h1 | h1 | h1 | h1 <;> cases h1
  have hsess : ∀ y ∈ r.out,
      SessionFacts (sessionCid c.config vals) (sessionPrl c.config vals) y.2.1 := by
    intro y hy
    change y ∈ (oneStep asRef inst g st e).1.out at hy
    rw [hout] at hy
    have hy' := List.mem_singleton.1 hy
    subst hy'
    refine ⟨rfl, fun _ => ?_⟩
    show (DhcpEngineSend.sendToMessage c.config vals.val send).opts 55 = _
    rw [hsend]
    rfl
  have hxidm : Dhcp.XidMust id (wordAt EInst entropy c.entropy_index)
      (Dhcp.lastXid (T.map (·.1))) r := by
    intro y hy _
    change y ∈ (oneStep asRef inst g st e).1.out at hy
    rw [hout] at hy
    have hy' := List.mem_singleton.1 hy
    subst hy'
    change msg.xid = _ ∨ _ ∨ _
    rw [hmx]
    rcases picked_xid EInst entropy c x (T.map (·.1)) hinv.last_xid hx e rfl with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  have hok := stepOk_one asRef inst EInst c.config vals entropy c g T hinv r st rfl rfl rfl
    hstepok hsess hxidm
    (fun hT => by have := (hinv.start hT).2.1; rw [hl] at this; cases this)
    rfl (fun _ h => by cases h)
    (Or.inr (Or.inl (by
      change (stateOf asRef inst c g).retryWaiting = false
      simp [Dhcp.ClientState.retryWaiting, hsph])))
  have hitems : itemsOf inst R.outputs = itemsOf inst c.outputs ++ [.Send send] := itemsOf_of_queued hq'
  have hwait : r.s'.retryWaiting = false := by
    change (oneStep asRef inst g st e).1.s'.retryWaiting = false
    rw [hs']; simp [Dhcp.ClientState.retryWaiting]
  have hlast : ((T ++ [(r, st)]).map (·.1)).getLast? = some r := by simp
  have hinv' : Inv asRef inst OUT EInst c.config vals entropy R (oneStep asRef inst g st e).2
      (T ++ [(r, st)]) := DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hinv
        [.phase, .startedAt, .lease, .xid, .lastXid, .entropyIndex, .tries, .requestAt, .outputs, .nextAt]
        (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
        true (fun _ => hg') false (fun h => by cases h)
        (by
          intro sf hsf
          cases sf with
            | leasePhase =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R, cM, usesLease]
            | candidatePhase =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R, cM, hcand0]
            | leaseTimes =>
              exact (fun l' h' => by
                simp only [R, cM, Option.some.injEq] at h'
                subst h'
                exact hinv.shape.lease_times l hl)
            | startedLe => exact le_refl _
            | requestLe => exact le_refl _
            | initClean => exact fun h' => by rcases h' with h' | h' <;> simp [R, cM] at h'
            | rebootOffers => exact fun h' => by simp [R, cM] at h'
            | leaseClean => exact fun _ => ⟨hoff0, hcho0⟩
            | stoppedClean => exact fun h' => by simp [R, cM] at h'
            | requestingChosen => exact fun h' => by simp [R, cM] at h'
            | rebootingRemembered => exact fun h' => by simp [R, cM] at h'
            | renewingLease => exact fun _ => rfl
            | informingAddress => exact fun h' => by simp [R, cM] at h'
            | informPhase =>
              exact (fun h' => by
                have := hinv.shape.inform_phase h'
                rcases this with h1 | h1 <;> rw [hp] at h1 <;> cases h1)
            | rebootOk => exact fun h' => by rcases h' with h' | h' <;> simp [R, cM] at h'
            | knownDst => exact fun h' => by simp [R, cM] at h'
            | serverHost =>
              exact (fun l' h' => by
                rcases h' with h' | h' | h'
                · simp only [R, cM, Option.some.injEq] at h'
                  subst h'
                  exact hsrvh
                · exact hinv.shape.server_host l' (Or.inr (Or.inl h'))
                · simp [R, cM, hcand0] at h')
            | xidLast => exact fun _ => rfl
            | offerRows => exact fun h' => by simp [R, cM] at h'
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
              simp only [List.length_append, List.length_singleton, unchecked, R, cM]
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
              rw [List.map_append, List.map_singleton, lastXid_one_send _ r _ hout rfl, hmx]
              rfl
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
              refine ⟨fun l' hl' => ⟨fun _ t _ => le_max_left _ _, fun _ t _ => le_max_left _ _,
                  fun _ t _ => le_max_left _ _⟩, fun l' t' hl' => ?_, fun hw' => ?_⟩
              · change (oneStep asRef inst g st e).1.s'.checking = some l' at hl'
                rw [hs'] at hl'
                simp [stateOf, hcand0] at hl'
              · rw [hwait] at hw'; cases hw'
            | tried => exact fun h' => by rcases h' with h' | h' | h' | h' <;> simp [R, cM] at h'
            | collected => exact fun h => by simp [R, cM] at h
            | ctxSome =>
              exact (fun h' => by
                rw [hg'] at h'
                change (stateOf asRef inst R g).retryWaiting = true at h'
                simp [stateOf, R, cM, Dhcp.ClientState.retryWaiting, phaseOf] at h')
            | waits => exact ⟨fun _ t next => by cases next; exact rr.next_at_later.le, by simp [R, cM]⟩
            | _ => exact absurd hf (by decide))
  refine ⟨stageConcl_one asRef inst EInst c.config vals entropy g T st e rfl hinv' hok, ?_, ?_⟩
  · exact ⟨rfl, by show ei2.val ≤ c.entropy_index.val + 4; omega,
      by show (1#u64).val ≤ c.tries.val + 4; simp⟩
  · exact DhcpClientTimers.settles3 asRef cl inst EInst entropy R ⟨le_refl _, hn⟩

end Renew

end DhcpClientView
