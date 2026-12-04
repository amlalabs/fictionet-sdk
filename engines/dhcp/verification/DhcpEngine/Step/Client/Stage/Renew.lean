import DhcpEngine.Lemmas.Client.Cmd.Facts
import DhcpEngine.Lemmas.Client.Cmd.Send
import DhcpEngine.Lemmas.Client.Settle

/-! # The commands that end or renew a lease

`RenewEarly` from BOUND (`Client.begin_renewal`) is one
`Dhcp.ClientStep.renew` step: the DHCPREQUEST to the leasing server, before
T1 as RFC 2131 §4.4.5 allows ("A client MAY choose to renew or extend its
lease prior to T1"). `Release` (`Client.release`) is one
`Dhcp.ClientStep.release` step: the DHCPRELEASE, and the client stops. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientView

section Renew

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The server of a lease the client holds is no broadcast address. -/
theorem server_not_broadcast (l : Lease B) (h : Dhcp.hostAddress (ofU32 l.server) = true) :
    l.server ≠ BROADCAST := by
  intro hb
  rw [hb, broadcast_not_host] at h
  cases h

/-- The 'xid' a client picks meets `Dhcp.XidMust` for a step that is no
start: the entropy word, or the next sequential one after the last. -/
theorem picked_xid (entropy : E) (c : Client B M V D W S OFFERS OUT) (x : U32)
    (pre : List Dhcp.ClientRunStep) (hlast : Dhcp.lastXid pre = c.last_xid.map ofU32)
    (hx : EInst.word entropy c.entropy_index = ok x ∨
      (c.config.transaction_identifiers = .Sequential ∧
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
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (l : Lease B)
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (hsends : SendsOk asRef cl inst (OFFERS := OFFERS) (OUT := OUT) config vals)
    (hw : Client.within asRef cl inst c = ok true)
    (hquiet : Quiet asRef cl inst EInst entropy c)
    (hp : c.phase = .Bound) (hl : c.lease = some l)
    (h : Client.begin_renewal asRef cl inst EInst c entropy false = ok c₁) :
    StageConcl asRef inst EInst config vals entropy g T ⟨c, some (.timeT1 c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
  obtain ⟨hn, he, -⟩ := within_fresh asRef cl inst c hw
  have hq := hinv.queue
  have hroom0 := hinv.queue_room
  have hcfg := hinv.config_eq
  subst hcfg
  have hunc : unchecked c = 3 := by simp [unchecked, hl, hp]
  rw [hunc] at hroom0
  have hvals := valsOf_of inst c vals hinv.values
  have hknown := sound_known c.config OUT hinv.sound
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
  have hei := rr.ei_val
  have hx := rr.xid_rule
  set x := rr.xid
  set ei := rr.ei
  set send := rr.send
  set q := rr.outputs
  set nt := rr.next_at
  rw [hc₁]
  let cM : Client B M V D W S OFFERS OUT := { c with
    phase := Phase.Renewing, started_at := c.now, lease := some l, xid := x, last_xid := some x,
    entropy_index := ei, tries := 1#u64, request_at := c.now }
  let R : Client B M V D W S OFFERS OUT := { cM with outputs := q, next_at := nt }
  let e : Dhcp.ClientEvent := .timeT1 c.now.val
  let st : Stage (Client B M V D W S OFFERS OUT) := ⟨c, some e, R⟩
  let msg := DhcpEngineSend.sendToMessage c.config vals.val send
  let dst := DhcpEngineSend.sendToDest send
  let lab : Dhcp.ClientSend := .requestRenewing (leaseOf l).addr (leaseOf l).server
  obtain ⟨secs, send', -, ⟨hmsg', hsecs, hsend⟩⟩ :=
    DhcpEngineSend.message_spec asRef cl inst cM (.Renew l.configuration.address l.server)
  rw [hmsg, Result.ok.injEq] at hmsg'
  subst hmsg'
  have hsecs0 : secs.val = 0 := by
    rcases hsecs with h0 | h0
    · exact h0
    · rw [h0]; simp [cM]
  have hsendsIn : sendsIn c R = [send] := by
    rw [sendsIn_of c R _ _ hq (by exact hq')]
    rfl
  have hout : (oneStep asRef inst g st e).1.out = [(lab, msg, bytesOf c.config vals send, dst)] := by
    show outsOf c.config (valsOf inst c) (stateOf asRef inst c g) e (sendsIn c R) = _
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
    simp [stateOf, R, cM, hl, hp, offersOf, usesLease, phaseOf, valsOf]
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
  have hdest : Dhcp.ClientDestOk lab (c.config.known_server.map ofU32) dst :=
    DhcpEngineSend.message_client_dest_ok asRef cl inst cM
      (.Renew l.configuration.address l.server) noMessage send hknown
      (fun _ s' h => by
        rcases h with h | h <;> cases h
        exact server_not_broadcast l hsrvh) hmsg
  obtain ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, hmt, -, -⟩⟩⟩⟩ := id hmust
  have hconf : Dhcp.Conforms (bytesOf c.config vals send) msg ∧
      Dhcp.DatagramSizeOk (bytesOf c.config vals send) dst :=
    hsends cM (.Renew l.configuration.address l.server) send none rfl hmsg
  have hmsecs : msg.secs = 0 := by
    show DhcpEngineSend.u16Of send.secs = 0
    rw [hsend]
    show UInt16.ofNat secs.val = 0
    rw [hsecs0]; rfl
  have hstepok : Dhcp.ClientStepOk (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
      (c.config.known_server.map ofU32) r.s r.e r.s' r.out := by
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
  have hitems : itemsOf R.outputs = itemsOf c.outputs ++ [.Send send] := itemsOf_of_holds _ _ hq'
  have hwait : r.s'.retryWaiting = false := by
    change (oneStep asRef inst g st e).1.s'.retryWaiting = false
    rw [hs']; simp [Dhcp.ClientState.retryWaiting]
  have hlast : ((T ++ [(r, st)]).map (·.1)).getLast? = some r := by simp
  have hinv' : Inv asRef inst EInst c.config vals entropy R (oneStep asRef inst g st e).2
      (T ++ [(r, st)]) := {
    config_eq := rfl
    values := hinv.values
    sound := hinv.sound
    offers_pos := hinv.offers_pos
    queue := by rw [hitems]; exact hq'
    queue_room := by
      rw [hitems]
      simp only [List.length_append, List.length_singleton, unchecked, R, cM]
      omega
    shape := {
      lease_phase := by simp [R, cM, usesLease]
      candidate_phase := by simp [R, cM, hcand0]
      offer_count_le := by simp [R, cM, hoff0]
      lease_times := fun l' h' => by
        simp only [R, cM, Option.some.injEq] at h'
        subst h'
        exact hinv.shape.lease_times l hl
      candidate_times := by simp [R, cM, hcand0]
      remembered_times := fun l' h' => hinv.shape.remembered_times l' h'
      started_le := le_refl _
      request_le := le_refl _
      init_clean := fun h' => by rcases h' with h' | h' <;> simp [R, cM] at h'
      reboot_offers := fun h' => by simp [R, cM] at h'
      lease_clean := fun _ => ⟨hoff0, hcho0⟩
      stopped_clean := fun h' => by simp [R, cM] at h'
      requesting_chosen := fun h' => by simp [R, cM] at h'
      rebooting_remembered := fun h' => by simp [R, cM] at h'
      renewing_lease := fun _ => rfl
      informing_address := fun h' => by simp [R, cM] at h'
      inform_phase := fun h' => by
        have := hinv.shape.inform_phase h'
        rcases this with h1 | h1 <;> rw [hp] at h1 <;> cases h1
      reboot_ok := fun h' => by rcases h' with h' | h' <;> simp [R, cM] at h'
      known_dst := fun h' => by simp [R, cM] at h'
      server_host := fun l' h' => by
        rcases h' with h' | h' | h'
        · simp only [R, cM, Option.some.injEq] at h'
          subst h'
          exact hsrvh
        · exact hinv.shape.server_host l' (Or.inr (Or.inl h'))
        · simp [R, cM, hcand0] at h'
      xid_last := fun _ => rfl
      offer_rows := fun h' => by simp [R, cM] at h'
      chosen_ok := fun o h' => by simp [R, cM, hcho0] at h' }
    accepted := hinv.accepted
    scratch_room := hinv.scratch_room
    now_le := hinv.now_le
    start := fun h' => by simp at h'
    last_state := by
      intro r' hr'
      rw [hlast, Option.mem_def, Option.some.injEq] at hr'
      subst hr'
      exact ⟨rfl, le_refl _⟩
    last_xid := by
      rw [List.map_append, List.map_singleton, lastXid_one_send _ r _ hout rfl, hmx]
      rfl
    retry := by
      intro start count sent hctx
      rw [List.map_append, List.map_singleton, retryContext_one_idle _ r hwait] at hctx
      cases hctx
    due := by
      intro r' hr'
      rw [hlast, Option.mem_def, Option.some.injEq] at hr'
      subst hr'
      refine ⟨fun l' hl' => ⟨fun _ t _ => le_max_left _ _, fun _ t _ => le_max_left _ _,
          fun _ t _ => le_max_left _ _⟩, fun l' t' hl' => ?_, fun hw' => ?_⟩
      · change (oneStep asRef inst g st e).1.s'.checking = some l' at hl'
        rw [hs'] at hl'
        simp [stateOf, hcand0] at hl'
      · rw [hwait] at hw'; cases hw'
    no_reuse := by rw [hg']; exact hinv.no_reuse
    tried := fun h' => by rcases h' with h' | h' | h' | h' <;> simp [R, cM] at h'
    ctx_some := fun h' => by
      rw [hg'] at h'
      change (stateOf asRef inst R g).retryWaiting = true at h'
      simp [stateOf, R, cM, Dhcp.ClientState.retryWaiting, phaseOf] at h' }
  refine ⟨stageConcl_one asRef inst EInst c.config vals entropy g T st e rfl hinv' hok, ?_, ?_⟩
  · exact ⟨rfl, by show ei.val ≤ c.entropy_index.val + 4; omega,
      by show (1#u64).val ≤ c.tries.val + 4; simp⟩
  · exact DhcpClientTimers.settles3 asRef cl inst EInst entropy R ⟨le_refl _, hn⟩

end Renew

end DhcpClientView
