import DhcpEngine.Lemmas.Client.Steps.Fire
import DhcpEngine.Step.Client.Stage.Probe
import DhcpEngine.Step.Client.Stage.Boot
import DhcpEngine.Step.Client.Stage.Inform
import DhcpEngine.Step.Client.Stage.Renew
import DhcpEngine.Lemmas.Client.Encode.Send
import DhcpEngine.Inv.Client.Frame

/-! # The release command and the probe and command stage contracts

`Release` on a client with a lease (`Client.release`) is one
`Dhcp.ClientStep.release` step: the DHCPRELEASE of the lease's address to
its server, with an 'xid' the client picks (RFC 2131 Table 5), then the
client stops using the address.

`probe_ok` and `command_ok` prove the stage contracts `ProbeOk` and
`CommandOk` from the one-step stages of this package's other modules,
and `sends_ok_all`: every send the client builds from a configuration
`Client.new` accepts conforms (the encoder's `send_conforms_view`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientView

section Release

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- `Release` on a client with a lease is one `release` step. -/
theorem release_stage (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (l : Lease B)
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (hsends : SendsOk asRef cl inst (OFFERS := OFFERS) (OUT := OUT) config vals)
    (hw : Client.within asRef cl inst c = ok true)
    (hroom : Client.output_room asRef cl inst c = ok true)
    (hquiet : Quiet asRef cl inst EInst entropy c)
    (hl : c.lease = some l)
    (h : Client.release asRef cl inst EInst c entropy = ok c₁) :
    StageConcl asRef inst EInst config vals entropy g T ⟨c, some (.release c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
  obtain ⟨hn, he, -⟩ := within_fresh asRef cl inst c hw
  have hq := hinv.queue
  have hlen := room_of_ok asRef cl inst c _ hq hroom
  have hcfg := hinv.config_eq
  subst hcfg
  have hvals := valsOf_of inst c vals hinv.values
  have hknown := sound_known c.config OUT hinv.sound
  have hsrvh := hinv.shape.server_host l (Or.inl hl)
  have hstart := hinv.shape.started_le
  have hlive := quiet_lease asRef cl inst EInst entropy c l (by omega) hquiet hl
  have hup : usesLease c.phase = true := hinv.shape.lease_phase (by simp [hl])
  obtain ⟨hoff0, hcho0⟩ := hinv.shape.lease_clean hup
  have hph : c.phase = .Bound ∨ c.phase = .Renewing ∨ c.phase = .Rebinding := by
    cases hp : c.phase <;> simp [hp, usesLease] at hup ⊢
  have hcand0 : c.candidate = none := by
    cases hcc : c.candidate with
    | none => rfl
    | some l' =>
      obtain ⟨h1, -⟩ := hinv.shape.candidate_phase (by simp [hcc])
      rcases h1 with h1 | h1 <;> rcases hph with h2 | h2 | h2 <;> rw [h2] at h1 <;> cases h1
  have hinf : c.inform_address = none := by
    cases hia : c.inform_address with
    | none => rfl
    | some a =>
      rcases hinv.shape.inform_phase (by simp [hia]) with h1 | h1 <;>
        rcases hph with h2 | h2 | h2 <;> rw [h2] at h1 <;> cases h1
  obtain ⟨rr⟩ :=
    release_of_ok asRef cl inst EInst entropy c c₁ l hl _ hq (by omega) he h
  have hmsg := rr.message
  have hq' := rr.queue_holds
  have hc₁ := rr.client_eq
  have hei := rr.ei_val
  have hx := rr.xid_rule
  set x := rr.xid
  set ei := rr.ei
  set send := rr.send
  set q := rr.outputs
  set i := rr.release_ahead
  rw [hc₁]
  let cM : Client B M V D W S OFFERS OUT :=
    { c with lease := none, last_xid := some x, entropy_index := ei }
  let R : Client B M V D W S OFFERS OUT := { cM with
    outputs := q, next_at := none, phase := Phase.Stopped, candidate := none,
    remembered := none, releasing := some l, release_ahead := i }
  let e : Dhcp.ClientEvent := .release c.now.val
  let st : Stage (Client B M V D W S OFFERS OUT) := ⟨c, some e, R⟩
  let send' : Send := { send with xid := x }
  let msg := DhcpEngineSend.sendToMessage c.config vals.val send'
  let dst := DhcpEngineSend.sendToDest send'
  let lab : Dhcp.ClientSend := .release (leaseOf l).addr (leaseOf l).server
  have hsendsIn : sendsIn c R = [send'] := by
    rw [sendsIn_of c R _ _ hq (by exact hq')]
    rfl
  have hout : (oneStep asRef inst g st e).1.out =
      [(lab, msg, bytesOf c.config vals send', dst)] := by
    show outsOf c.config (valsOf inst c) (stateOf asRef inst c g) e (sendsIn c R) = _
    rw [hsendsIn, hvals]
    simp [outsOf, labelOf, stateOf, hl, e, lab, msg, dst]
  have hg' : (oneStep asRef inst g st e).2 = g := by
    show ghostNext g (stateOf asRef inst c g) e R (oneStep asRef inst g st e).1.out = g
    rw [hout]
    simp [ghostNext, initSend, lab, e]
  have hs' : (oneStep asRef inst g st e).1.s' =
      { stateOf asRef inst c g with
          phase := .init, lease := none, remembered := none, chosen := none } := by
    show stateOf asRef inst R (oneStep asRef inst g st e).2 = _
    rw [hg']
    rcases hph with h | h | h <;>
      simp [stateOf, R, cM, hcho0, hcand0, holdsOffers, usesLease, phaseOf, valsOf, h]
  let r := (oneStep asRef inst g st e).1
  have hsl : (stateOf asRef inst c g).lease = some (leaseOf l) := by simp [stateOf, hl]
  have hsph : (stateOf asRef inst c g).phase = .bound ∨ (stateOf asRef inst c g).phase = .renewing ∨
      (stateOf asRef inst c g).phase = .rebinding := by
    rcases hph with h1 | h1 | h1 <;> simp [stateOf, h1, phaseOf]
  have hspec : Dhcp.ClientStep r.s r.e r.s' (r.out.map fun x => (x.1, x.2.1)) := by
    show Dhcp.ClientStep (stateOf asRef inst c g) e (oneStep asRef inst g st e).1.s'
      ((oneStep asRef inst g st e).1.out.map fun x => (x.1, x.2.1))
    rw [hs', hout]
    exact Dhcp.ClientStep.release _ (leaseOf l) c.now.val msg hsph hsl
  have hmust0 := DhcpEngineSend.message_client_send_must asRef cl inst cM
    (.Release l.configuration.address l.server) noMessage send vals.val
    (fun _ _ _ h => by cases h) hmsg
  have hmust : Dhcp.ClientSendMust (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
      lab msg :=
    DhcpEngineClient.client_send_must_xid (s := .release (leaseOf l).addr (leaseOf l).server)
      (m := DhcpEngineSend.sendToMessage c.config vals.val send) (ofU32 x)
      (fun _ _ _ _ h => by cases h) hmust0
  have hdest : Dhcp.ClientDestOk lab (c.config.known_server.map ofU32) dst :=
    DhcpEngineSend.message_client_dest_ok asRef cl inst cM
      (.Release l.configuration.address l.server) noMessage send hknown
      (fun _ s' h => by
        rcases h with h | h <;> cases h
        exact server_not_broadcast l hsrvh) hmsg
  obtain ⟨-, -, -, ⟨-, -, -, ⟨-, -, -, ⟨-, hmt, -, ⟨-, hsecs, -⟩⟩⟩⟩⟩ := id hmust
  have hconf : Dhcp.Conforms (bytesOf c.config vals send') msg ∧
      Dhcp.DatagramSizeOk (bytesOf c.config vals send') dst :=
    hsends cM (.Release l.configuration.address l.server) send (some x) rfl hmsg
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
    · refine ⟨fun l' t _ _ _ _ _ => ?_, fun l' t _ _ _ _ _ => ?_⟩ <;>
        change (oneStep asRef inst g st e).1.s'.phase ≠ _ <;> rw [hs'] <;> simp
    · intro y hy
      change y ∈ (oneStep asRef inst g st e).1.out at hy
      rw [hout] at hy
      have hy' := List.mem_singleton.1 hy
      subst hy'
      refine ⟨hmust, hconf.1, hdest, ⟨hconf.2, ?_, ?_, Or.inl hsecs⟩⟩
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
    refine ⟨rfl, fun hd => ?_⟩
    change msg.msgType = _ ∨ msg.msgType = _ at hd
    rw [hmt] at hd
    rcases hd with hd | hd <;> simp [lab, Dhcp.ClientSend.type] at hd
  have hmx : msg.xid = ofU32 x := rfl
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
      rcases hsph with h1 | h1 | h1 <;> simp [Dhcp.ClientState.retryWaiting, h1])))
  have hitems : itemsOf R.outputs =
      itemsOf c.outputs ++ [.Send send', .Notice (.StopAddress l.configuration.address)] :=
    itemsOf_of_holds _ _ hq'
  have hwait : r.s'.retryWaiting = false := by
    change (oneStep asRef inst g st e).1.s'.retryWaiting = false
    rw [hs']; simp [Dhcp.ClientState.retryWaiting]
  have hlast : ((T ++ [(r, st)]).map (·.1)).getLast? = some r := by simp
  have hinv' : Inv asRef inst EInst c.config vals entropy R (oneStep asRef inst g st e).2
      (T ++ [(r, st)]) := DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hinv
        [.lease, .lastXid, .entropyIndex, .outputs, .nextAt, .phase, .candidate, .remembered, .releasing, .releaseAhead]
        (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
        true (fun _ => hg') false (fun h => by cases h)
        (by
          intro sf hsf
          cases sf with
            | leasePhase =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R, cM]
            | candidatePhase =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | leaseTimes =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R, cM]
            | candidateTimes =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | rememberedTimes =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | initClean => exact fun h' => by rcases h' with h' | h' <;> simp [R] at h'
            | rebootOffers => exact fun h' => by simp [R] at h'
            | leaseClean => exact fun h' => by simp [R, usesLease] at h'
            | stoppedClean => exact fun _ =>
              { lease := rfl, remembered := rfl, candidate := rfl, offer_count := hoff0, chosen := hcho0 }
            | requestingChosen => exact fun h' => by simp [R] at h'
            | rebootingRemembered => exact fun h' => by simp [R] at h'
            | renewingLease => exact fun h' => by rcases h' with h' | h' <;> simp [R] at h'
            | informingAddress => exact fun h' => by simp [R] at h'
            | informPhase => exact fun h' => by simp [R, cM, hinf] at h'
            | rebootOk => exact fun h' => by rcases h' with h' | h' <;> simp [R] at h'
            | knownDst => exact fun h' => by simp [R] at h'
            | serverHost => exact fun l' h' => by rcases h' with h' | h' | h' <;> simp [R, cM] at h'
            | xidLast =>
              exact (fun h' => by
                rcases h' with h' | h' | h' | h' | h' | h' <;> simp [R] at h')
            | offerRows => exact fun h' => by simp [R] at h'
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
              simp only [List.length_append, List.length_cons, List.length_nil, unchecked, R, cM]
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
              refine ⟨fun l' hl' => ?_, fun l' t' hl' => ?_, fun hw' => ?_⟩
              · change (oneStep asRef inst g st e).1.s'.lease = some l' at hl'
                rw [hs'] at hl'; cases hl'
              · change (oneStep asRef inst g st e).1.s'.checking = some l' at hl'
                rw [hs'] at hl'
                simp [stateOf, hcand0] at hl'
              · rw [hwait] at hw'; cases hw'
            | tried => exact fun h' => by rcases h' with h' | h' | h' | h' <;> simp [R] at h'
            | collected => exact fun h => by simp [R] at h
            | ctxSome =>
              exact (fun h' => by
                rw [hg'] at h'
                change (stateOf asRef inst R g).retryWaiting = true at h'
                simp [stateOf, R, cM, Dhcp.ClientState.retryWaiting, phaseOf] at h')
            | _ => exact absurd hf (by decide))
  refine ⟨stageConcl_one asRef inst EInst c.config vals entropy g T st e rfl hinv' hok, ?_, ?_⟩
  · exact ⟨rfl, by show ei.val ≤ c.entropy_index.val + 4; omega,
      by show c.tries.val ≤ c.tries.val + 4; omega⟩
  · exact DhcpClientTimers.settles3 asRef cl inst EInst entropy R ⟨hstart, hn⟩

end Release


section Contracts

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The octets of every send conform, for every accepted configuration. -/
def SendsOkAll : Prop :=
  ∀ (config : ClientConfig) (vals : Slice U8), DhcpClientEncode.Accepted config vals.val →
    SendsOk asRef cl inst (OFFERS := OFFERS) (OUT := OUT) config vals

/-- Every send `Client.message` builds, with or without its 'xid' replaced,
encodes to octets that conform and fit their datagram
(`DhcpClientEncode.send_conforms_view`). -/
theorem sends_ok_all : SendsOkAll (OFFERS := OFFERS) (OUT := OUT) asRef cl inst := by
  intro config vals hacc c kind send x hc hmsg
  have hsh : DhcpClientEncode.Shaped config send := by
    rw [← hc]; exact DhcpClientEncode.message_shaped asRef cl inst c kind send hmsg
  cases x with
  | none => exact DhcpClientEncode.send_conforms_view config vals hacc send hsh
  | some x =>
    exact DhcpClientEncode.send_conforms_view config vals hacc _ (DhcpClientEncode.shaped_xid hsh x)

/-- The probe stage contract. -/
theorem probe_ok : ProbeOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  have hsends := sends_ok_all (OFFERS := OFFERS) (OUT := OUT) asRef cl inst
  intro _ config vals entropy c c₁ g T l r hinv _ hw hroom hquiet hc hr
  cases r with
  | Clear =>
    exact bind_stage asRef cl inst EInst config vals entropy c c₁ g T l hinv hw hroom hquiet hc hr
  | InUse =>
    exact decline_stage asRef cl inst EInst config vals entropy c c₁ g T l hinv
      (hsends config vals hinv.accepted) hw hroom hc hr

/-- The begin event a boot's result names. -/
theorem boot_event (cmd : Command B) (c c₁ : Client B M V D W S OFFERS OUT)
    (hcmd : cmd = .NetworkChanged ∨ ∃ s, cmd = .Boot s) (rs : Option Dhcp.Lease)
    (h1 : c₁.phase = .InitReboot → rs = c₁.remembered.map leaseOf)
    (h2 : c₁.phase ≠ .InitReboot → rs = none) :
    commandEvent cmd c c₁ = .begin rs c.now.val := by
  rcases hcmd with rfl | ⟨s, rfl⟩ <;>
    (unfold commandEvent
     by_cases hp : c₁.phase = .InitReboot
     · rw [h1 hp]; simp [hp]
     · rw [h2 hp]
       cases hc : c₁.phase <;> simp_all)

/-- The command stage contract. -/
theorem command_ok : CommandOk (OFFERS := OFFERS) (OUT := OUT) asRef cl inst EInst := by
  have hsends := sends_ok_all (OFFERS := OFFERS) (OUT := OUT) asRef cl inst
  intro _ config vals entropy c c₁ g T cmd hinv _ hw hroom hquiet happly
  have hq := hinv.queue
  have hlen := room_of_ok asRef cl inst c _ hq hroom
  cases cmd with
  | Boot saved =>
    obtain ⟨hp, hb⟩ := apply_boot_of_ok asRef cl inst EInst entropy c c₁ saved happly
    have hl0 := (hinv.shape.stopped_clean hp).lease
    have hself : ({ c with lease := none, outputs := c.outputs } : Client B M V D W S OFFERS OUT) =
        c := by rw [← hl0]
    rw [← hself] at hb
    obtain ⟨rb⟩ := boot_stage asRef cl inst EInst config vals entropy c c₁ g T
      saved c.outputs [] hinv hw hroom hquiet (by rw [List.append_nil]; exact hq) (by simp)
      (by simp) hb
    rw [boot_event (.Boot saved) c c₁ (Or.inr ⟨saved, rfl⟩) rb.remembered rb.init_reboot rb.not_init_reboot]
    exact ⟨rb.stage_concl, rb.grow, rb.settles⟩
  | NetworkChanged =>
    rcases apply_network_of_ok asRef cl inst EInst entropy c c₁ happly with
      ⟨hl0, hb⟩ | ⟨l, c', hl, ⟨hn, hb⟩⟩
    · have hself : ({ c with lease := none, outputs := c.outputs } :
          Client B M V D W S OFFERS OUT) = c := by rw [← hl0]
      rw [← hself] at hb
      obtain ⟨rb⟩ := boot_stage asRef cl inst EInst config vals entropy c c₁ g
        T none c.outputs [] hinv hw hroom hquiet (by rw [List.append_nil]; exact hq) (by simp)
        (by simp) hb
      rw [boot_event .NetworkChanged c c₁ (Or.inl rfl) rb.remembered rb.init_reboot rb.not_init_reboot]
      exact ⟨rb.stage_concl, rb.grow, rb.settles⟩
    · obtain ⟨q, rfl, hq'⟩ := notice_of_ok asRef cl inst _ c' _ (itemsOf c.outputs)
        (by exact hq) (by omega) hn
      obtain ⟨rb⟩ := boot_stage asRef cl inst EInst config vals entropy c c₁ g
        T (some l) q [.Notice (.StopAddress l.configuration.address)] hinv hw hroom hquiet hq'
        (by simp) (by simp) hb
      rw [boot_event .NetworkChanged c c₁ (Or.inl rfl) rb.remembered rb.init_reboot rb.not_init_reboot]
      exact ⟨rb.stage_concl, rb.grow, rb.settles⟩
  | Inform addr =>
    obtain ⟨hp, hhost, hi⟩ := apply_inform_of_ok asRef cl inst EInst entropy c c₁ addr happly
    exact inform_stage asRef cl inst EInst config vals entropy c c₁ g T addr hinv
      (hsends config vals hinv.accepted) hw hroom hp hhost hi
  | RenewEarly =>
    obtain ⟨hp, hls, hr⟩ := apply_renew_of_ok asRef cl inst EInst entropy c c₁ happly
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hls
    exact renew_stage asRef cl inst EInst config vals entropy c c₁ g T l hinv
      (hsends config vals hinv.accepted) hw hquiet hp hl hr
  | Release =>
    obtain ⟨⟨l, hl⟩, hr⟩ := apply_release_of_ok asRef cl inst EInst entropy c c₁ happly
    exact release_stage asRef cl inst EInst config vals entropy c c₁ g T l hinv
      (hsends config vals hinv.accepted) hw hroom hquiet hl hr

end Contracts

end DhcpClientView
