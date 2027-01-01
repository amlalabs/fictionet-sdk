import DhcpEngine.Lemmas.Client.Cmd.Facts
import DhcpEngine.Lemmas.Client.Settle
import DhcpEngine.Lemmas.Client.Cmd.Apply
import DhcpEngine.Inv.Client.Frame

/-! # The commands that boot

`Boot` (from STOPPED) and `NetworkChanged` (from any phase, after dropping
the lease with a notice) run `Client.boot`: a restart, then INIT-REBOOT
with the saved lease when its times are in order, its server a host
address and no DHCPNAK refused a remembered address, else INIT. Either is
one `Dhcp.ClientStep.begin` step, which sends nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientView

section Boot

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- Result of a boot stage: produces one `begin` step, grows the client within
bounds, and settles within three pump rounds. -/
structure BootStageResult (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S))) where
  remembered : Option Dhcp.Lease
  init_reboot : c₁.phase = .InitReboot → remembered = c₁.remembered.map leaseOf
  not_init_reboot : c₁.phase ≠ .InitReboot → remembered = none
  stage_concl : StageConcl asRef inst OUT EInst config vals entropy g T
    ⟨c, some (.begin remembered c.now.val), c₁⟩
  grow : Grow c c₁
  settles : Settles asRef cl inst EInst entropy 3 c₁

/-- A boot from `c`, after the lease is dropped and `new` (no send) queued:
one `begin` step. -/
theorem boot_stage (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M O Q V W S) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M O Q V W S)))
    (saved : Option (Lease B)) (q' : fictionet_core.queue.Ring (Output B) Q)
    (new : List (Output B))
    (hinv : Inv asRef inst OUT EInst config vals entropy c g T)
    (hw : Client.within asRef cl inst c = ok true)
    (hroom : Client.output_room asRef cl inst c = ok true)
    (hquiet : Quiet asRef cl inst EInst entropy c)
    (hq' : Queued inst OUT q' (itemsOf inst c.outputs ++ new)) (hnew : new.length ≤ 1)
    (hnews : ∀ o ∈ new, ∀ s, o ≠ .Send s)
    (h : Client.boot asRef cl inst EInst { c with lease := none, outputs := q' } entropy saved =
      ok c₁) :
    Nonempty (BootStageResult (OUT := OUT) asRef cl inst EInst config vals entropy c c₁ g T) := by
  obtain ⟨hn, he, -⟩ := within_fresh asRef cl inst c hw
  have hq := hinv.queue
  have hlen := room_of_ok asRef cl inst c _ hq hroom
  have hcfg := hinv.config_eq
  subst hcfg
  have hstart := hinv.shape.started_le
  obtain ⟨rb, t, ei', ⟨a, hc₁, hei', ⟨ht1, hrb⟩⟩⟩ :=
    boot_of_ok asRef cl inst EInst entropy _ c₁ saved (by exact hn) (by exact he) h
  subst hc₁
  let rs : Option Dhcp.Lease := if rb then saved.map leaseOf else none
  let R : Client B M O Q V W S := { ({ c with lease := none, outputs := q' } :
      Client B M O Q V W S) with
    last_xid := none,
    nak_backoff_ms := 0#u64,
    next_at := if rb then some c.now else some t,
    choose_at := none,
    phase := if rb then Phase.InitReboot else Phase.Init,
    entropy_index := ei',
    tries := 0#u64,
    known_tried := false,
    inform_address := none,
    offer_count := 0#usize,
    lease := none,
    candidate := none,
    chosen := none,
    remembered := if rb then saved else none,
    offers := a }
  let e : Dhcp.ClientEvent := .begin rs c.now.val
  let st : Stage (Client B M O Q V W S) := ⟨c, some e, R⟩
  have hsendsIn : sendsIn inst c R = [] := by
    rw [sendsIn_of inst c R _ _ hq (by exact hq')]
    exact sends_none new hnews
  have hout : (oneStep asRef inst g st e).1.out = [] := by
    show outsOf inst c (valsOf inst c) (stateOf asRef inst c g) e (sendsIn inst c R) = []
    rw [hsendsIn]
    rfl
  have hg' : (oneStep asRef inst g st e).2 = g := by
    show ghostNext g (stateOf asRef inst c g) e R (oneStep asRef inst g st e).1.out = g
    rw [hout]
    rfl
  have hrem : (if usesLease R.phase then R.lease.map leaseOf else R.remembered.map leaseOf) = rs := by
    cases rb <;> simp [R, rs, usesLease]
  have hs' : (oneStep asRef inst g st e).1.s' =
      { stateOf asRef inst c g with
          phase := if rs.isSome then .initReboot else .init, lease := none, remembered := rs,
          chosen := none, offers := [], checking := none, informAddr := none } := by
    show stateOf asRef inst R (oneStep asRef inst g st e).2 = _
    rw [hg']
    rcases hrb' : rb with _ | _
    · simp [stateOf, R, rs, hrb', holdsOffers, usesLease, phaseOf, valsOf]
    · obtain ⟨l, hsv, -⟩ := hrb hrb'
      simp [stateOf, R, rs, hrb', hsv, holdsOffers, usesLease, phaseOf, valsOf]
  let r := (oneStep asRef inst g st e).1
  have hpre : ∀ l', rs = some l' →
      Dhcp.LeaseTimesOk l'.t1 l'.t2 l'.expiry ∧ l'.addr ∉ (stateOf asRef inst c g).noReuse := by
    intro l' hl'
    cases hrb' : rb with
    | false => simp [rs, hrb'] at hl'
    | true =>
      obtain ⟨l, hsv, htok, ⟨-, hrej⟩⟩ := hrb hrb'
      simp only [rs, hrb', hsv, ↓reduceIte, Option.map_some, Option.some.injEq] at hl'
      subst hl'
      refine ⟨htok, ?_⟩
      have h0 := hinv.no_reuse hrej
      simp [stateOf, h0]
  have hspec : Dhcp.ClientStep r.s r.e r.s' (r.out.map fun x => (x.1, x.2.1)) := by
    show Dhcp.ClientStep (stateOf asRef inst c g) e (oneStep asRef inst g st e).1.s'
      ((oneStep asRef inst g st e).1.out.map fun x => (x.1, x.2.1))
    rw [hs', hout]
    exact Dhcp.ClientStep.begin _ rs c.now.val hpre
  have hstepok : Dhcp.ClientStepOk (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
      (c.config.known_server.map DhcpEngineSend.ipOf) r.s r.e r.s' r.out := by
    refine ⟨hspec, ⟨rfl, rfl⟩, ?_, ⟨?_, ?_⟩⟩
    · intro l' x hu hl' hx hle
      change (stateOf asRef inst c g).lease = some l' at hl'
      obtain ⟨L, hL, rfl⟩ : ∃ L, c.lease = some L ∧ leaseOf L = l' := by
        cases hcl : c.lease with
        | none => simp [stateOf, hcl] at hl'
        | some L => simp [stateOf, hcl] at hl'; exact ⟨L, rfl, hl'⟩
      have hlive := quiet_lease asRef cl inst EInst entropy c L (by omega) hquiet hL
      change x ≤ c.now.val at hle
      rw [hx] at hlive
      simp [Dhcp.ltT] at hlive
      omega
    · refine ⟨fun l' t hb _ _ _ _ => ?_, fun l' t hb _ _ _ _ => ?_⟩ <;>
        change (oneStep asRef inst g st e).1.s'.phase ≠ _ <;> rw [hs'] <;>
        cases hrs : rs.isSome <;> simp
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
    hstepok hsess hxidm (fun _ => rfl) rfl (fun _ h => by cases h) (Or.inl rfl)
  have hitems : itemsOf inst R.outputs = itemsOf inst c.outputs ++ new := itemsOf_of_queued hq'
  have hwait : r.s'.retryWaiting = false := by
    change (oneStep asRef inst g st e).1.s'.retryWaiting = false
    rw [hs']
    cases rs.isSome <;> simp [Dhcp.ClientState.retryWaiting]
  have hlast : ((T ++ [(r, st)]).map (·.1)).getLast? = some r := by simp
  have hrej : rb = true → c.reboot_rejected = false := fun h' => by
    obtain ⟨l, -, -, ⟨-, h0⟩⟩ := hrb h'
    exact h0
  have hinv' : Inv asRef inst OUT EInst c.config vals entropy R (oneStep asRef inst g st e).2
      (T ++ [(r, st)]) := DhcpClientInvFrame.inv_frame_with_shape asRef inst EInst hinv
        [.lease, .outputs, .lastXid, .nakBackoffMs, .nextAt, .chooseAt, .phase, .entropyIndex, .tries, .knownTried, .informAddress, .offerCount, .candidate, .chosen, .remembered, .offers]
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
            | leaseTimes =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | candidateTimes =>
              dsimp only [DhcpClientInvFrame.ShapeFld.holds]
              simp [R]
            | rememberedTimes =>
              exact (fun l' h' => by
                cases hrb' : rb with
                | false => simp [R, hrb'] at h'
                | true =>
                  obtain ⟨l, hsv, htok, ⟨-, -⟩⟩ := hrb hrb'
                  simp only [R, hrb', hsv, ↓reduceIte, Option.some.injEq] at h'
                  subst h'
                  exact htok)
            | initClean => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
            | rebootOffers => exact fun h' => by cases rb <;> simp [R] at h'
            | leaseClean => exact fun h' => by cases rb <;> simp [R, usesLease] at h'
            | stoppedClean => exact fun h' => by cases rb <;> simp [R] at h'
            | requestingChosen => exact fun h' => by cases rb <;> simp [R] at h'
            | rebootingRemembered => exact fun h' => by cases rb <;> simp [R] at h'
            | renewingLease => exact fun h' => by rcases h' with h' | h' <;> cases rb <;> simp [R] at h'
            | informingAddress => exact fun h' => by cases rb <;> simp [R] at h'
            | informPhase => exact fun h' => by simp [R] at h'
            | rebootOk =>
              exact (fun h' => by
                cases hrb' : rb with
                | false => rcases h' with h' | h' <;> simp [R, hrb'] at h'
                | true => exact hrej hrb')
            | knownDst => exact fun h' => by cases rb <;> simp [R] at h'
            | serverHost =>
              exact (fun l' h' => by
                rcases h' with h' | h' | h'
                · simp [R] at h'
                · cases hrb' : rb with
                  | false => simp [R, hrb'] at h'
                  | true =>
                    obtain ⟨l, hsv, -, ⟨hhost, -⟩⟩ := hrb hrb'
                    simp only [R, hrb', hsv, ↓reduceIte, Option.some.injEq] at h'
                    subst h'
                    exact hhost
                · simp [R] at h')
            | xidLast =>
              exact (fun h' => by
                rcases h' with h' | h' | h' | h' | h' | h' <;> cases rb <;> simp [R] at h')
            | offerRows => exact fun h' => by cases rb <;> simp [R] at h'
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
              rw [List.map_append, List.map_singleton, lastXid_one_start _ r rfl (by
                change (oneStep asRef inst g st e).1.out = []
                exact hout)]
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
                rw [hs'] at hl'; cases hl'
              · rw [hwait] at hw'; cases hw'
            | tried => exact fun h' => by rcases h' with h' | h' | h' | h' <;> cases rb <;> simp [R] at h'
            | collected => exact fun h => by cases rb <;> simp [R] at h
            | ctxSome =>
              exact (fun h' => by
                rw [hg'] at h'
                change (stateOf asRef inst R g).retryWaiting = true at h'
                cases rb <;> simp [stateOf, R, Dhcp.ClientState.retryWaiting, phaseOf] at h')
            | waits =>
              exact ⟨fun _ t' next => by cases rb <;> cases next <;> dsimp only [R] at ht1 ⊢ <;> omega,
                by cases rb <;> simp [R]⟩
            | _ => exact absurd hf (by decide))
  exact ⟨{
    remembered := rs
    init_reboot := fun hp => by
      cases hrb' : rb with
      | false => simp [hrb'] at hp
      | true => simp [rs, hrb']
    not_init_reboot := fun hp => by
      cases hrb' : rb with
      | false => simp [rs, hrb']
      | true => simp [hrb'] at hp
    stage_concl := stageConcl_one asRef inst EInst c.config vals entropy g T st e rfl hinv' hok
    grow := by
      have hei'' : ei'.val = c.entropy_index.val + 1 := hei'
      exact ⟨rfl, by show ei'.val ≤ c.entropy_index.val + 4; omega,
        by show (0#u64).val ≤ c.tries.val + 4; simp⟩
    settles := DhcpClientTimers.settles3 asRef cl inst EInst entropy R ⟨hstart, hn⟩
  }⟩

end Boot

end DhcpClientView
