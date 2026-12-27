import DhcpEngine.Effect.Client.Base
import DhcpEngine.Lemmas.Client.Steps.Fire
import DhcpEngine.Effect.Client.Rebooting
import DhcpEngine.Effect.Client.Nak
import DhcpEngine.Effect.Received.Clone
import DhcpEngine.Effect.Client.ClientInput
import DhcpEngine.Effect.Client.Answer
import DhcpEngine.Effect.Client.Probe
import DhcpEngine.Effect.Client.Bind
import DhcpEngine.Effect.Client.Decline
import DhcpEngine.Effect.Client.Command
import DhcpEngine.Effect.Client.Apply
import DhcpEngine.Effect.Client.Release
import DhcpEngine.Effect.Client.StartInform
import DhcpEngine.Effect.Client.ScheduleRetry
import DhcpEngine.Effect.Client.ConfigurationClone

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineClient

variable {B E M V D W S : Type}

/-! ## Receive state-machine steps (`Client.input`, `Client.receive`) -/

/-- `Client.input` on a matching `DHCPNAK` in `Requesting`, `Rebooting`, `Renewing`, or `Rebinding`
transitions to `Init`, clears `lease`/`chosen`/`remembered`/`offers`, sets `reboot_rejected`
in `Rebooting`, emits `StopAddress` if bound, and witnesses `Dhcp.ClientStep.nak` (RFC 2131 §3.1, §3.2, Figure 5). -/
theorem input_nak_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (message : Received B) (sl : Slice U8) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hasRef : asRef.as_ref message.payload = ok sl)
    (hdec : dhcp.decode sl = ok (.Ok message.reading))
    (hlaw : ScratchLawful inst)
    (hscr : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref self.arenas.scratch = ok sc →
      sl.val.length ≤ sc.val.length)
    (hvlaw : ValuesLawful inst)
    (hp : self.phase = Phase.Requesting ∨ self.phase = Phase.Rebooting ∨
          self.phase = Phase.Renewing ∨ self.phase = Phase.Rebinding)
    (hkind : message.reading.kind = dhcp.MessageType.Nak)
    (hxid : message.reading.header.xid = self.xid)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hnak : self.nak_backoff_ms.val ≤ 2 ^ 62)
    (x : U64) (hb : EInst.bounded entropy self.entropy_index 9000#u64 = ok x)
    (s : Dhcp.ClientState)
    (href : ClientRefines inst self s)
    (hmatchIn : ∀ rd : Dhcp.Reading, Dhcp.decode (ofBytes sl.val) = .ok rd → s.matches rd.msg) :
    Nonempty (InputNakResult asRef cl inst EInst self entropy message sl s) := by
  have hsp : s.phase = phaseOf self.phase := href.phase
  have hsht : s.htype = ofU8 self.config.htype := href.htype
  have hshw : s.hw = ofBytes (DhcpEngineSend.hwOf self.config) := href.hw
  obtain ⟨vals, -, hvals, -⟩ := hvlaw self.arenas.values
  have hscid : s.clientId = (DhcpEngineSend.clientIdOf self.config vals.val).map ofBytes :=
    href.client_id vals hvals
  obtain ⟨-, -, -, ⟨h240, hmax⟩⟩ := DhcpRfc.accepted sl message.reading hdec
  obtain ⟨idx', hbuild, -⟩ := DhcpIndex.build_spec self.index sl message.reading.overload h240 hmax
  obtain ⟨rd, b, scratch', ⟨hrd, hid, -, hbid⟩⟩ :=
    identified_spec asRef cl inst { self with index := idx' } message sl hasRef hdec self.index
      hbuild hlaw hscr vals hvals
  have hsm : s.matches rd.msg := hmatchIn rd hrd
  have hbtrue : b = true := by
    apply hbid.2
    have hm := hsm.2.2
    rw [hscid, hsht, hshw] at hm
    exact hm
  have hnakType : rd.msg.msgType = some .nak := by
    obtain ⟨r, hr, hv⟩ := DhcpRfc.decode_rfc sl
    rw [hdec, Result.ok.injEq] at hr; subst hr
    obtain ⟨rd2, hrd2, -, ⟨hmt, -⟩⟩ := hv
    rw [hrd, Except.ok.injEq] at hrd2; subst hrd2
    rw [hkind] at hmt
    exact hmt
  have hsp4 : s.phase = .requesting ∨ s.phase = .rebooting ∨ s.phase = .renewing ∨ s.phase = .rebinding := by
    rcases hp with h | h | h | h <;> rw [h] at hsp <;> simp [phaseOf] at hsp <;> simp [hsp]
  let s' : Dhcp.ClientState :=
    { s with phase := .init, lease := none, chosen := none, offers := [], checking := none,
             remembered := none,
             noReuse := (if s.phase = .rebooting then (s.remembered.map (·.addr)).toList
                         else []) ++ s.noReuse }
  have hstep : Dhcp.ClientStep s (.recv rd.msg false self.now.val) s' [] :=
    Dhcp.ClientStep.nak s rd.msg false self.now.val hsp4 hsm hnakType
  have hbranch : ∀ c', Client.nak asRef cl inst EInst
      { self with index := idx', arenas := { self.arenas with scratch := scratch' } } entropy = ok c' →
      Client.input asRef cl inst EInst self entropy message = ok c' := fun c' hn =>
    (DhcpEffect.input_effect asRef cl inst EInst _ _ _ _).mpr
      (.named hxid sl hasRef idx' hbuild _ (by rw [hbtrue] at hid; exact hid)
        (.answered (by rcases hp with h | h | h | h <;> simp [h])
          ((DhcpEffect.answer_effect asRef cl inst EInst _ _ _ _).mpr (.nak hkind hn))))
  have hreb : Client.rebooting asRef cl inst { self with index := idx', arenas := { self.arenas with scratch := scratch' } } =
      ok (match self.phase with | Phase.Rebooting => true | _ => false) := by
    rw [DhcpEffect.rebooting_eq]
    cases self.phase <;> rfl
  set isReb : Bool := match self.phase with | Phase.Rebooting => true | _ => false
  have hisReb : self.phase = Phase.Rebooting → isReb = true := fun h => by simp [isReb, h]
  have hfits : self.now.val + self.nak_backoff_ms.val + 10000 ≤ U64.max := by
    rw [U64.max_eq]; omega
  cases hls : self.lease with
  | none =>
    let self1 : Client B M V D W S OFFERS OUT := {
      self with
        index := idx', arenas := { self.arenas with scratch := scratch' },
        reboot_rejected := self.reboot_rejected || isReb,
        lease := none }
    obtain ⟨t, ei', a, ⟨hres, -, hlo, -⟩⟩ := DhcpEngineSend.restart_spec asRef cl inst EInst
      self1 entropy self.nak_backoff_ms hfits
      (DhcpEngineSend.index_fits he) x hb
    dsimp only [self1] at hlo
    let self' : Client B M V D W S OFFERS OUT := {
      self1 with
        next_at := some t, choose_at := none, phase := Phase.Init, entropy_index := ei',
        tries := 0#u64, known_tried := false, inform_address := none, offer_count := 0#usize,
        lease := none, candidate := none, chosen := none, remembered := none, offers := a,
        nak_backoff_ms := DhcpEffect.nakBackoffNext self.nak_backoff_ms
          self.config.nak_backoff_milliseconds_max }
    exact ⟨{
      decoded := rd
      client' := self'
      next_at := t
      state' := s'
      decode_ok := hrd
      result := by
        exact hbranch _ ((DhcpEffect.nak_effect asRef cl inst EInst _ _ entropy).mpr (.quiet hreb hls
          (by rw [DhcpEffect.nakCleared_none (c := { self with index := idx', arenas := { self.arenas with scratch := scratch' } }) hls]; exact hres)))
      refines := {
        phase := rfl
        htype := hsht
        hw := hshw
        client_id := href.client_id
        xid := href.xid
        lease := rfl
        inform_addr := fun h => by cases h }
      phase := rfl
      lease := rfl
      chosen := rfl
      remembered := rfl
      next_at_eq := rfl
      delay_lo := by omega
      timer_none := timer_none_after_init asRef cl inst self' t rfl rfl rfl rfl (by dsimp only [self', self1]; omega)
      reboot_rejected := fun h => by simp [self', self1, hisReb h]
      step := hstep
    }⟩
  | some l =>
    let self1 : Client B M V D W S OFFERS OUT := {
      self with
        index := idx', arenas := { self.arenas with scratch := scratch' },
        reboot_rejected := self.reboot_rejected || isReb,
        previous_address := some l.configuration.address, lease := some l }
    obtain ⟨q', hnot, -⟩ := notice_spec asRef cl inst
      self1 xs hq (.StopAddress l.configuration.address) hroom
    let self2 : Client B M V D W S OFFERS OUT := { self1 with outputs := q' }
    obtain ⟨t, ei', a, ⟨hres, -, hlo, -⟩⟩ := DhcpEngineSend.restart_spec asRef cl inst EInst
      self2 entropy self.nak_backoff_ms hfits
      (DhcpEngineSend.index_fits he) x hb
    dsimp only [self2, self1] at hlo
    let self' : Client B M V D W S OFFERS OUT := {
      self2 with
        next_at := some t, choose_at := none, phase := Phase.Init, entropy_index := ei',
        tries := 0#u64, known_tried := false, inform_address := none, offer_count := 0#usize,
        lease := none, candidate := none, chosen := none, remembered := none, offers := a,
        nak_backoff_ms := DhcpEffect.nakBackoffNext self.nak_backoff_ms
          self.config.nak_backoff_milliseconds_max }
    exact ⟨{
      decoded := rd
      client' := self'
      next_at := t
      state' := s'
      decode_ok := hrd
      result := by
        exact hbranch _ ((DhcpEffect.nak_effect asRef cl inst EInst _ _ entropy).mpr (.stopped hreb hls
          (by rw [DhcpEffect.nakCleared_some (c := { self with index := idx', arenas := { self.arenas with scratch := scratch' } }) hls]; exact hnot) hres))
      refines := {
        phase := rfl
        htype := hsht
        hw := hshw
        client_id := href.client_id
        xid := href.xid
        lease := rfl
        inform_addr := fun h => by cases h }
      phase := rfl
      lease := rfl
      chosen := rfl
      remembered := rfl
      next_at_eq := rfl
      delay_lo := by omega
      timer_none := timer_none_after_init asRef cl inst self' t rfl rfl rfl rfl (by dsimp only [self', self2, self1]; omega)
      reboot_rejected := fun h => by simp [self', self2, self1, hisReb h]
      step := hstep
    }⟩

/-! ## Probe transitions (`Client.probe`: Clear → `ackBound`, InUse → `ackDecline`) -/

/-- `Client.probe` with `ProbeResult.Clear` on a matching candidate address binds the lease,
transitions to `Phase.Bound`, queues `Notice.Initialized` and `Output.AnnounceAddress`
(`ClientAnnounceShould`), preserves `ClientRefines`, and witnesses `Dhcp.ClientStep.ackBound`
(RFC 2131 §3.1, §4.4.1). -/
theorem probe_clear_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (cand : Lease B) (xs : List (Output B))
    (hcl : ∀ b : B, cl.clone b = ok b)
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hcand : self.candidate = some cand)
    (hnotexp : Dhcp.ltT (some self.now.val) (cand.expires.map (·.val)) = true)
    (hnott2 : Dhcp.ltT (some self.now.val) (cand.t2.map (·.val)) = true)
    (hnott1 : Dhcp.ltT (some self.now.val) (cand.t1.map (·.val)) = true)
    (s : Dhcp.ClientState) (ack : Dhcp.Message)
    (href : ClientRefines inst self s)
    (hsp : s.phase = .requesting ∨ s.phase = .rebooting)
    (hsm : s.matches ack) (hmt : ack.msgType = some .ack)
    (hlo : s.LeaseOf ack (leaseOf cand))
    (hnoReuse : s.phase = .rebooting → (leaseOf cand).addr ∉ s.noReuse) :
    Nonempty (ProbeClearResult asRef cl inst EInst self entropy cand xs s ack) := by
  have hcfgClone : Configuration.Insts.CoreCloneClone.clone cl cand.configuration = ok cand.configuration := by
    cases hs : cand.configuration.source with
    | none => exact (DhcpEffect.configuration_clone_effect cl _ _).mpr (.none hs)
    | some r =>
      have hrc : Received.Insts.CoreCloneClone.clone cl r = ok r :=
        (DhcpEffect.received_clone_effect cl r r).mpr
          (.run (hcl r.payload) (DhcpDerived.message_clone r.reading))
      have h := (DhcpEffect.configuration_clone_effect cl _ _).mpr (.some hs hrc)
      rwa [show ({ cand.configuration with source := some r } : Configuration B) =
        cand.configuration by rw [← hs]] at h
  have hw := within_true asRef cl inst self hn he htries
  have hchk : DhcpEffect.probeChecks self cand.configuration.address = true := by
    simp [DhcpEffect.probeChecks, hcand]
  have hroom := output_room_spec asRef cl inst self xs hq hOUT hlen
  let selfB : Client B M V D W S OFFERS OUT := {
    self with
      next_at := none, phase := Phase.Bound, lease := some cand,
      candidate := none, chosen := none, remembered := none }
  have hclr := DhcpEngineSend.clear_offers_eq asRef cl inst selfB
  generalize Array.repeat OFFERS none = a at hclr
  let selfB1 : Client B M V D W S OFFERS OUT := {
    selfB with choose_at := none, offer_count := 0#usize, offers := a }
  obtain ⟨q1, hn1, hq1⟩ := notice_spec asRef cl inst selfB1 xs hq (.Initialized cand.configuration) (by omega)
  let selfB2 : Client B M V D W S OFFERS OUT := { selfB1 with outputs := q1 }
  obtain ⟨q2, hp2, hq2⟩ := push_spec asRef cl inst selfB2 (xs ++ [.Notice (.Initialized cand.configuration)])
    hq1 (.AnnounceAddress cand.configuration.address) (by simp; omega)
  have htimer : ∀ (q : fictionet_core.queue.Queue (Output B) OUT),
      Client.timer asRef cl inst { selfB2 with previous_address := none, outputs := q } = ok none := by
    intro q
    rw [DhcpClientTimers.timer_step]
    dsimp only [selfB2, selfB1, selfB]
    simp only [DhcpClientTimers.timerR, DhcpClientTimers.candR,
      rch_false_of_ltT _ _ hnotexp, rch_false_of_ltT _ _ hnott2, rch_false_of_ltT _ _ hnott1,
      Bool.false_eq_true, ↓reduceIte]
    rw [DhcpClientTimers.timer_after_expiry_step]
    simp [DhcpClientTimers.afterR, DhcpClientTimers.idleR, DhcpClientTimers.rch]
  have hbind : ∀ c₄ : Client B M V D W S OFFERS OUT,
      DhcpEffect.BindAnnounce asRef cl inst cand.configuration.address
        { selfB2 with outputs := q2 } c₄ →
      Client.bind asRef cl inst self = ok c₄ := fun c₄ hann =>
    (DhcpEffect.bind_effect asRef cl inst self c₄).mpr
      (.some hcand hcfgClone hclr hn1 hp2 hann)
  have hprobe : ∀ q : fictionet_core.queue.Queue (Output B) OUT,
      Client.bind asRef cl inst self = ok { selfB2 with previous_address := none, outputs := q } →
      Client.probe asRef cl inst EInst self entropy cand.configuration.address ProbeResult.Clear =
        ok (Answer.Consumed, { selfB2 with previous_address := none, outputs := q }) := fun q hb =>
    (DhcpEffect.probe_effect asRef cl inst EInst self entropy _ _ _).mpr
      (.clear hw hchk hroom hb (pump_idle asRef cl inst EInst _ entropy (htimer q)))
  let s' : Dhcp.ClientState :=
    { s with phase := .bound, lease := some (leaseOf cand),
             remembered := some (leaseOf cand),
             noReuse := if s.phase = .requesting
                        then s.noReuse.filter (· ≠ (leaseOf cand).addr)
                        else s.noReuse }
  have hstep : Dhcp.ClientStep s (.recv ack false self.now.val) s' [] :=
    Dhcp.ClientStep.ackBound s ack self.now.val (leaseOf cand) hsp hsm hmt hlo
      hnotexp hnoReuse
  have hann : Dhcp.ClientAnnounceShould (fun a => a = ofU32 cand.configuration.address) s
      (.recv ack false self.now.val) s' := by
    intro _ _ _ l' _ _ _ hl'
    simp only [s', Option.some.injEq] at hl'
    rw [← hl']
    rfl
  have hrefB : ∀ (q : fictionet_core.queue.Queue (Output B) OUT), ClientRefines inst
      { selfB2 with previous_address := none, outputs := q } s' := fun q =>
    { phase := rfl, htype := href.htype, hw := href.hw, client_id := href.client_id, xid := href.xid, lease := rfl, inform_addr := fun h => by cases h }
  cases hprev : self.previous_address with
  | none =>
    exact ⟨{
      client' := { selfB2 with previous_address := none, outputs := q2 }
      outputs := q2
      state' := s'
      result := hprobe q2 (hbind _ (.first hprev))
      refines := hrefB q2
      phase := rfl
      lease := rfl
      candidate := rfl
      outputs_eq := rfl
      queue_holds := Or.inl (by simpa [List.append_assoc] using hq2)
      step := hstep
      announce_should := hann
    }⟩
  | some old =>
    by_cases hne : old = cand.configuration.address
    · exact ⟨{
        client' := { selfB2 with previous_address := none, outputs := q2 }
        outputs := q2
        state' := s'
        result := hprobe q2 (hbind _ (.same hprev hne))
        refines := hrefB q2
        phase := rfl
        lease := rfl
        candidate := rfl
        outputs_eq := rfl
        queue_holds := Or.inl (by simpa [List.append_assoc] using hq2)
        step := hstep
        announce_should := hann
      }⟩
    · obtain ⟨q3, hn3, hq3⟩ := notice_spec asRef cl inst
        { selfB2 with previous_address := none, outputs := q2 }
        (xs ++ [.Notice (.Initialized cand.configuration)] ++ [.AnnounceAddress cand.configuration.address]) hq2
        (.AddressChanged old cand.configuration.address) (by simp; omega)
      exact ⟨{
        client' := { selfB2 with previous_address := none, outputs := q3 }
        outputs := q3
        state' := s'
        result := hprobe q3 (hbind _ (.changed hprev hne hn3))
        refines := hrefB q3
        phase := rfl
        lease := rfl
        candidate := rfl
        outputs_eq := rfl
        queue_holds := Or.inr ⟨old, hprev, hne, by simpa [List.append_assoc] using hq3⟩
        step := hstep
        announce_should := hann
      }⟩

/-- `Client.probe` with `ProbeResult.InUse` on a matching candidate address sends `DHCPDECLINE`,
restarts in `Phase.Init` after at least 10 seconds (`DeclineRestartShould`), preserves
`ClientRefines`, and satisfies `Dhcp.ClientStep.ackDecline`, `Dhcp.ClientSendMust`, and
`Dhcp.ClientDestOk` on the engine's actual emitted `send` (RFC 2131 §3.1 step 5, §3.2 step 3, §4.4.1). -/
theorem probe_in_use_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (cand : Lease B) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ofU32 a) = true)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val + 1 ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hcand : self.candidate = some cand)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (x : U64) (hb : ∀ ei : U64, ei.val = self.entropy_index.val + 1 →
      EInst.bounded entropy ei 9000#u64 = ok x)
    (s : Dhcp.ClientState) (ack : Dhcp.Message)
    (href : ClientRefines inst self s)
    (hsp : s.phase = .requesting ∨ s.phase = .rebooting)
    (hsm : s.matches ack) (hmt : ack.msgType = some .ack)
    (hleaseOf : s.LeaseOf ack (leaseOf cand))
    (hsrv : ack.serverId = some (ofU32 cand.server)) :
    Nonempty (ProbeInUseResult asRef cl inst EInst self entropy cand xs vals w s ack) := by
  have he0 : self.entropy_index.val ≤ 2 ^ 62 := by omega
  obtain ⟨xid, ei1, hsel, ⟨hei1, hxid⟩⟩ := select_xid_spec asRef cl inst EInst self entropy he0 w hw
  obtain ⟨send, q', hmsg, ⟨hemit, hq'⟩⟩ := emit_selected_spec asRef cl inst
    { self with last_xid := some xid, entropy_index := ei1 }
    (.Decline cand.configuration.address cand.server) xid xs hq (by omega)
  have hfields : send.kind = SendType.Decline ∧
      send.requested_ip = some cand.configuration.address ∧
      send.server_id = some cand.server := by
    have hm' := DhcpEngineSend.message_eq asRef cl inst
      { self with last_xid := some xid, entropy_index := ei1 }
      (.Decline cand.configuration.address cand.server)
    rw [hmsg] at hm'
    obtain rfl := DhcpEffect.ok_inj hm'
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨t, ei', a, ⟨hres, -, hlo, -⟩⟩ := DhcpEngineSend.restart_spec asRef cl inst EInst
    { self with last_xid := some xid, entropy_index := ei1, outputs := q' }
    entropy 10000#u64 (DhcpEngineSend.restart_fits hn (by decide))
      (DhcpEngineSend.index_fits (by dsimp only; omega)) x (hb ei1 hei1)
  dsimp only at hlo
  have h10k : (10000#u64).val = 10000 := rfl
  have hdec10 : Dhcp.DeclineRestartShould self.now.val t.val := by
    unfold Dhcp.DeclineRestartShould
    omega
  have hyi : DhcpEngineSend.u32Of cand.configuration.address = ack.yiaddr := hleaseOf.1.1
  let d : Dhcp.Message := DhcpEngineSend.sendToMessage self.config vals.val { send with xid := xid }
  have hmust := DhcpEngineSend.message_client_send_must asRef cl inst
    { self with last_xid := some xid, entropy_index := ei1 }
    (.Decline cand.configuration.address cand.server) ack send vals.val
    (fun _ _ _ hc => by cases hc) hmsg
  have hdest := DhcpEngineSend.message_client_dest_ok asRef cl inst
    { self with last_xid := some xid, entropy_index := ei1 }
    (.Decline cand.configuration.address cand.server) ack send hknown
    (fun _ _ h => by rcases h with h | h <;> cases h) hmsg
  simp only [DhcpEngineSend.kindToClientSend, hyi] at hmust hdest
  have hmust' := client_send_must_xid (DhcpEngineSend.u32Of xid)
    (fun _ _ _ _ h => by cases h) hmust
  let s' : Dhcp.ClientState :=
    { s with phase := .init, lease := none, remembered := none, chosen := none, offers := [] }
  let self' : Client B M V D W S OFFERS OUT := {
    self with
      last_xid := some xid, entropy_index := ei', outputs := q',
      next_at := some t, choose_at := none, phase := Phase.Init,
      tries := 0#u64, known_tried := false, inform_address := none, offer_count := 0#usize,
      lease := none, candidate := none, chosen := none, remembered := none, offers := a }
  exact ⟨{
    client' := self'
    send := { send with xid := xid }
    outputs := q'
    next_at := t
    state' := s'
    result := by
      have hda : DhcpEffect.declineAddress self = cand.configuration.address := by
        simp [DhcpEffect.declineAddress, hcand]
      have hds : DhcpEffect.declineServer self = cand.server := by
        simp [DhcpEffect.declineServer, hcand]
      have hdecl := (DhcpEffect.decline_effect asRef cl inst EInst self entropy _).mpr
        (.run hsel (by rw [hda, hds]; exact hemit) hres)
      exact (DhcpEffect.probe_effect asRef cl inst EInst self entropy _ _ _).mpr
        (.in_use (within_true asRef cl inst self hn he0 htries)
          (by simp [DhcpEffect.probeChecks, hcand])
          (output_room_spec asRef cl inst self xs hq hOUT hlen) hdecl
          (pump_idle asRef cl inst EInst self' entropy
            (timer_none_after_init asRef cl inst self' t rfl rfl rfl rfl (by dsimp only [self']; omega))))
    refines := {
      phase := rfl
      htype := href.htype
      hw := href.hw
      client_id := href.client_id
      xid := href.xid
      lease := rfl
      inform_addr := fun h => by cases h }
    phase := rfl
    lease := rfl
    candidate := rfl
    next_at_eq := rfl
    decline_restart := hdec10
    outputs_eq := rfl
    queue_holds := hq'
    send_kind := hfields.1
    send_requested_ip := hfields.2.1
    send_server_id := hfields.2.2
    step := Dhcp.ClientStep.ackDecline s ack self.now.val (ofU32 cand.server) d hsp hsm hmt
      ⟨leaseOf cand, hleaseOf⟩ hsrv
    send_must := hmust'
    dest_ok := hdest
    xid_rule := hxid
  }⟩

/-! ## Command transitions (`Client.command`: Release, Inform, RenewEarly) -/

/-- `Client.command` with `Command.Release` on a bound lease sends `DHCPRELEASE` to `l.server`,
drops `lease`, moves to `Stopped`, emits `StopAddress`, preserves `ClientRefines`, and satisfies
`Dhcp.ClientStep.release`, `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk` on the engine's actual
emitted `send` (RFC 2131 §3.1 step 6, §4.4.6). -/
theorem command_release_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (l : Lease B) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ofU32 a) = true)
    (hsrv : l.server ≠ BROADCAST)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hl : self.lease = some l)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (s : Dhcp.ClientState) (href : ClientRefines inst self s)
    (hsp : s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) :
    Nonempty (CommandReleaseResult asRef cl inst EInst self entropy l xs vals w s) := by
  obtain ⟨xid, ei1, hsel, ⟨hei1, hxid⟩⟩ := select_xid_spec asRef cl inst EInst
    { self with lease := none } entropy he w hw
  obtain ⟨msg, q1, hmsg, ⟨hemit, hq1⟩⟩ := emit_selected_spec asRef cl inst
    { self with lease := none, last_xid := some xid, entropy_index := ei1 }
    (.Release l.configuration.address l.server) xid xs hq (by omega)
  obtain ⟨qlen, hqlen, -⟩ := QueueProofs.len_spec q1 (xs ++ [.Send { msg with xid := xid }]) hq1
  let selfRel : Client B M V D W S OFFERS OUT := {
    self with
      next_at := none, phase := Phase.Stopped, lease := none, candidate := none,
      remembered := none, releasing := some l, release_ahead := qlen, outputs := q1,
      last_xid := some xid, entropy_index := ei1 }
  obtain ⟨q2, hnot, hq2⟩ := notice_spec asRef cl inst selfRel
    (xs ++ [.Send { msg with xid := xid }]) hq1 (.StopAddress l.configuration.address)
    (by simp; omega)
  have htimer : Client.timer asRef cl inst { selfRel with outputs := q2 } = ok none :=
    DhcpClientView.stopped_timer_none asRef cl inst _ rfl rfl rfl rfl
  have hfields : msg.kind = SendType.Release ∧ msg.destination = l.server ∧
      msg.ciaddr = l.configuration.address ∧ msg.server_id = some l.server := by
    have hm' := DhcpEngineSend.message_eq asRef cl inst
      { self with lease := none, last_xid := some xid, entropy_index := ei1 }
      (.Release l.configuration.address l.server)
    rw [hmsg] at hm'
    obtain rfl := DhcpEffect.ok_inj hm'
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hmkind, hmdest, hmci, hmsid⟩ := hfields
  have hslease : s.lease = some (leaseOf l) := by rw [href.lease, hl]; rfl
  let m : Dhcp.Message := DhcpEngineSend.sendToMessage self.config vals.val { msg with xid := xid }
  have hmust := DhcpEngineSend.message_client_send_must asRef cl inst
    { self with lease := none, last_xid := some xid, entropy_index := ei1 }
    (.Release l.configuration.address l.server) m msg vals.val
    (fun _ _ _ hc => by cases hc) hmsg
  have hdest := DhcpEngineSend.message_client_dest_ok asRef cl inst
    { self with lease := none, last_xid := some xid, entropy_index := ei1 }
    (.Release l.configuration.address l.server) m msg hknown
    (fun _ _ h => by rcases h with h | h <;> cases h; exact hsrv) hmsg
  have hmust' := client_send_must_xid (DhcpEngineSend.u32Of xid)
    (fun _ _ _ _ h => by cases h) hmust
  let s' : Dhcp.ClientState :=
    { s with phase := .init, lease := none, remembered := none, chosen := none }
  exact ⟨{
    client' := { selfRel with outputs := q2 }
    send := { msg with xid := xid }
    outputs := q2
    state' := s'
    result := (DhcpEffect.command_effect asRef cl inst EInst self entropy _ _).mpr
      (.consumed (within_true asRef cl inst self hn he htries)
        (output_room_spec asRef cl inst self xs hq hOUT hlen)
        ((DhcpEffect.apply_effect asRef cl inst EInst self entropy _ _).mpr
          (.release hl ((DhcpEffect.release_effect asRef cl inst EInst self entropy _).mpr
            (.some hl hsel hemit hqlen hnot))))
        (pump_idle asRef cl inst EInst { selfRel with outputs := q2 } entropy htimer))
    refines := {
      phase := rfl
      htype := href.htype
      hw := href.hw
      client_id := href.client_id
      xid := href.xid
      lease := rfl
      inform_addr := fun h => by cases h }
    phase := rfl
    lease := rfl
    outputs_eq := rfl
    queue_holds := by simpa [List.append_assoc] using hq2
    send_kind := hmkind
    send_ciaddr := hmci
    send_server_id := hmsid
    send_destination := hmdest
    step := Dhcp.ClientStep.release s (leaseOf l) self.now.val m hsp hslease
    send_must := hmust'
    dest_ok := hdest
    xid_rule := hxid
  }⟩

/-- `Client.command` with `Command.Inform addr` (for valid `Dhcp.hostAddress addr`) from `Stopped`
transitions to `Informing`, sends `DHCPINFORM`, schedules retry, preserves `ClientRefines`, and
satisfies `Dhcp.ClientStep.inform`, `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk` on the engine's
actual emitted `send` (RFC 2131 §4.4.3). -/
theorem command_inform_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (addr : U32) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ofU32 a) = true)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hp : self.phase = Phase.Stopped) (hl : self.lease = none) (hc : self.candidate = none)
    (hhost : Dhcp.hostAddress (ofU32 addr) = true)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (hbj : ∀ ei : U64, ei.val = self.entropy_index.val + 1 →
      ∃ xj, EInst.bounded entropy ei 2000#u64 = ok xj)
    (s : Dhcp.ClientState) (href : ClientRefines inst self s) :
    Nonempty (CommandInformResult asRef cl inst EInst self entropy addr xs vals s) := by
  have hha : host_address addr = ok true := by
    rw [DhcpEngineValues.host_address_spec addr]
    exact congrArg ok hhost
  let selfInf : Client B M V D W S OFFERS OUT := {
    self with
      phase := Phase.Informing, last_xid := none, started_at := self.now,
      known_tried := false, inform_address := some addr }
  obtain ⟨xid, ei1, hnt, ⟨hei1, -⟩⟩ := new_transaction_spec asRef cl inst EInst
    selfInf entropy he w hw
  let selfInf1 : Client B M V D W S OFFERS OUT := {
    selfInf with
      xid := xid, last_xid := some xid, entropy_index := ei1,
      tries := 1#u64, request_at := self.now }
  obtain ⟨send, q1, hmsg, ⟨hemit, hq1⟩⟩ := emit_spec asRef cl inst selfInf1 (.Inform addr) xs hq (by omega)
  dsimp only [selfInf] at hei1
  obtain ⟨xj, hxj⟩ := hbj ei1 hei1
  have hj := DhcpEffect.draw_of_bounded (upper := 2000#u64) hxj
  have hjv := DhcpEffect.drawn_le xj 2000#u64
  generalize DhcpEffect.drawn xj 2000#u64 = j at hj hjv
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (U64.add_spec (x := self.now) (y := 4000#u64) (by scalar_tac))
  have h4000 : (4000#u64).val = 4000 := rfl
  have h1000 : (1000#u64).val = 1000 := rfl
  have h2000 : (2000#u64).val = 2000 := rfl
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (U64.sub_spec (x := i1) (y := 1000#u64) (by omega))
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (U64.add_spec (x := i2) (y := j) (by scalar_tac))
  obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (U64.add_spec (x := ei1) (y := 1#u64) (by scalar_tac))
  let selfInf2 : Client B M V D W S OFFERS OUT := {
    selfInf1 with next_at := some i3, entropy_index := i4, outputs := q1 }
  have htimer : Client.timer asRef cl inst selfInf2 = ok none :=
    DhcpClientView.timer_none_of asRef cl inst selfInf2 hl hc (by simp [selfInf2, selfInf1, selfInf])
      (fun t ht => by
        simp only [selfInf2, Option.some.injEq] at ht
        subst ht
        simp only [selfInf2, selfInf1, selfInf]
        omega)
  have hfields : send.xid = xid ∧ send.kind = SendType.Inform ∧ send.ciaddr = addr ∧ send.source = addr := by
    have hm' := DhcpEngineSend.message_eq asRef cl inst selfInf1
      (.Inform addr)
    rw [hmsg] at hm'
    obtain rfl := DhcpEffect.ok_inj hm'
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hfx, hfk, hfc, hfs⟩ := hfields
  let m : Dhcp.Message := DhcpEngineSend.sendToMessage self.config vals.val send
  have hmust := DhcpEngineSend.message_client_send_must asRef cl inst selfInf1
    (.Inform addr) m send vals.val (fun _ _ _ hc => by cases hc) hmsg
  have hdest := DhcpEngineSend.message_client_dest_ok asRef cl inst selfInf1
    (.Inform addr) m send hknown (fun _ _ h => by rcases h with h | h <;> cases h) hmsg
  let dst : Dhcp.IPv4 := ofU32 send.destination
  let s' : Dhcp.ClientState :=
    { s with phase := .informing, xid := m.xid, sentAt := self.now.val,
             processStartedAt := self.now.val, informAddr := some (ofU32 addr),
             lease := none, remembered := none, chosen := none, offers := [],
             unicastLeft := 0, lastDst := dst, broadcastTried := dst == Dhcp.limitedBroadcast }
  have href' : ClientRefines inst selfInf2 s' :=
    { phase := rfl
      htype := href.htype
      hw := href.hw
      client_id := href.client_id
      xid := by change m.xid = ofU32 xid; rw [← hfx]; rfl
      lease := by simp [selfInf2, selfInf1, selfInf, hl, s']
      inform_addr := fun _ => rfl }
  exact ⟨{
    client' := selfInf2
    send := send
    outputs := q1
    next_at := i3
    state' := s'
    result := by
      have hc4 : DhcpClientView.retryCenter 0 = 4000 := by decide
      have hsr := (DhcpEffect.schedule_retry_effect asRef cl inst EInst _ entropy _).mpr
        (DhcpEffect.ScheduleRetryRun.run (c := { selfInf1 with outputs := q1 }) (at_ := i3)
          (index := i4) hj
          (by
            show self.now.val + DhcpClientView.retryCenter 0 ≤ U64.max
            rw [hc4]; scalar_tac)
          (by
            show i3.val = self.now.val + DhcpClientView.retryCenter 0 - 1000 + j.val
            rw [hc4]; omega)
          (by show i4.val = ei1.val + 1; scalar_tac))
      exact (DhcpEffect.command_effect asRef cl inst EInst self entropy _ _).mpr
        (.consumed (within_true asRef cl inst self hn he htries)
          (output_room_spec asRef cl inst self xs hq hOUT hlen)
          ((DhcpEffect.apply_effect asRef cl inst EInst self entropy _ _).mpr
            (.inform hp hha ((DhcpEffect.start_inform_effect asRef cl inst EInst self entropy _ _).mpr
              (.run hnt hemit hsr))))
          (pump_idle asRef cl inst EInst selfInf2 entropy htimer))
    refines := href'
    phase := rfl
    inform_address := rfl
    next_at_eq := rfl
    delay_lo := by omega
    outputs_eq := rfl
    queue_holds := hq1
    send_kind := hfk
    send_ciaddr := hfc
    send_source := hfs
    step := Dhcp.ClientStep.inform s (ofU32 addr) self.now.val dst 0 m hhost
    send_must := hmust
    dest_ok := hdest
  }⟩


end DhcpEngineClient
