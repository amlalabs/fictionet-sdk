import DhcpEngine.Step.Client.Stage.Probe
import DhcpEngine.Lemmas.Client.Cmd.Apply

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

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- A quiet client's lease has not expired. -/
theorem quiet_lease (entropy : E) (c : Client B M V D W S OFFERS OUT) (l : Lease B)
    (hs : c.started_at.val + 60000 < 2 ^ 64) (hq : Quiet asRef cl inst EInst entropy c)
    (hl : c.lease = some l) :
    Dhcp.ltT (some c.now.val) (leaseOf l).expiry = true := by
  cases hr : DhcpClientTimers.rch c.now l.expires with
  | true =>
    have ht : DhcpClientTimers.timerOf c = some .Expire := by
      simp [DhcpClientTimers.timerOf, hl, hr]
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

/-- A boot from `c`, after the lease is dropped and `new` (no send) queued:
one `begin` step. -/
theorem boot_stage (config : ClientConfig) (vals : Slice U8) (entropy : E)
    (c c₁ : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT)))
    (saved : Option (Lease B)) (q' : fictionet_core.queue.Queue (Output B) OUT)
    (new : List (Output B))
    (hinv : Inv asRef inst EInst config vals entropy c g T)
    (hw : Client.within asRef cl inst c = ok true)
    (hroom : Client.output_room asRef cl inst c = ok true)
    (hquiet : Quiet asRef cl inst EInst entropy c)
    (hq' : QueueProofs.Holds q' (itemsOf c.outputs ++ new)) (hnew : new.length ≤ 1)
    (hnews : ∀ o ∈ new, ∀ s, o ≠ .Send s)
    (h : Client.boot asRef cl inst EInst { c with lease := none, outputs := q' } entropy saved =
      ok c₁) :
    ∃ r : Option Dhcp.Lease,
      (c₁.phase = .InitReboot → r = c₁.remembered.map leaseOf) ∧
      (c₁.phase ≠ .InitReboot → r = none) ∧
      StageConcl asRef inst EInst config vals entropy g T ⟨c, some (.begin r c.now.val), c₁⟩ ∧
      Grow c c₁ ∧ Settles asRef cl inst EInst entropy 3 c₁ := by
  obtain ⟨hn, he, -⟩ := within_fresh asRef cl inst c hw
  have hq := hinv.queue
  have hlen := room_of_ok asRef cl inst c _ hq hroom
  have hcfg := hinv.config_eq
  subst hcfg
  have hstart := hinv.shape.started_le
  obtain ⟨rb, t, ei', a, hc₁, hei', ht1, hrb⟩ :=
    boot_of_ok asRef cl inst EInst entropy _ c₁ saved (by exact hn) (by exact he) h
  subst hc₁
  let rs : Option Dhcp.Lease := if rb then saved.map leaseOf else none
  let R : Client B M V D W S OFFERS OUT := { ({ c with lease := none, outputs := q' } :
      Client B M V D W S OFFERS OUT) with
    last_xid := none,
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
  let st : Stage (Client B M V D W S OFFERS OUT) := ⟨c, some e, R⟩
  have hsendsIn : sendsIn c R = [] := by
    rw [sendsIn_of c R _ _ hq (by exact hq')]
    exact sends_none new hnews
  have hout : (oneStep asRef inst g st e).1.out = [] := by
    show outsOf c.config (valsOf inst c) (stateOf asRef inst c g) e (sendsIn c R) = []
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
    · simp [stateOf, R, rs, hrb', offersOf, usesLease, phaseOf, valsOf]
    · obtain ⟨l, hsv, -⟩ := hrb hrb'
      simp [stateOf, R, rs, hrb', hsv, offersOf, usesLease, phaseOf, valsOf]
  let r := (oneStep asRef inst g st e).1
  have hpre : ∀ l', rs = some l' →
      Dhcp.LeaseTimesOk l'.t1 l'.t2 l'.expiry ∧ l'.addr ∉ (stateOf asRef inst c g).noReuse := by
    intro l' hl'
    cases hrb' : rb with
    | false => simp [rs, hrb'] at hl'
    | true =>
      obtain ⟨l, hsv, htok, -, hrej⟩ := hrb hrb'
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
      (c.config.known_server.map ofU32) r.s r.e r.s' r.out := by
    refine ⟨hspec, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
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
  have hitems : itemsOf R.outputs = itemsOf c.outputs ++ new := itemsOf_of_holds _ _ hq'
  have hwait : r.s'.retryWaiting = false := by
    change (oneStep asRef inst g st e).1.s'.retryWaiting = false
    rw [hs']
    cases rs.isSome <;> simp [Dhcp.ClientState.retryWaiting]
  have hlast : ((T ++ [(r, st)]).map (·.1)).getLast? = some r := by simp
  have hrej : rb = true → c.reboot_rejected = false := fun h' => by
    obtain ⟨l, -, -, -, h0⟩ := hrb h'
    exact h0
  have hinv' : Inv asRef inst EInst c.config vals entropy R (oneStep asRef inst g st e).2
      (T ++ [(r, st)]) := {
    config_eq := rfl
    values := hinv.values
    sound := hinv.sound
    offers_pos := hinv.offers_pos
    queue := by rw [hitems]; exact hq'
    queue_room := by
      rw [hitems]
      simp only [List.length_append, unchecked, R]
      omega
    shape := {
      lease_phase := by simp [R]
      candidate_phase := by simp [R]
      offer_count_le := by simp [R]
      lease_times := by simp [R]
      candidate_times := by simp [R]
      remembered_times := fun l' h' => by
        cases hrb' : rb with
        | false => simp [R, hrb'] at h'
        | true =>
          obtain ⟨l, hsv, htok, -, -⟩ := hrb hrb'
          simp only [R, hrb', hsv, ↓reduceIte, Option.some.injEq] at h'
          subst h'
          exact htok
      started_le := hstart
      request_le := hinv.shape.request_le
      init_clean := fun _ => ⟨rfl, rfl, rfl, rfl⟩
      reboot_offers := fun h' => by cases rb <;> simp [R] at h'
      lease_clean := fun h' => by cases rb <;> simp [R, usesLease] at h'
      stopped_clean := fun h' => by cases rb <;> simp [R] at h'
      requesting_chosen := fun h' => by cases rb <;> simp [R] at h'
      rebooting_remembered := fun h' => by cases rb <;> simp [R] at h'
      renewing_lease := fun h' => by rcases h' with h' | h' <;> cases rb <;> simp [R] at h'
      informing_address := fun h' => by cases rb <;> simp [R] at h'
      inform_phase := fun h' => by simp [R] at h'
      reboot_ok := fun h' => by
        cases hrb' : rb with
        | false => rcases h' with h' | h' <;> simp [R, hrb'] at h'
        | true => exact hrej hrb'
      known_dst := fun h' => by cases rb <;> simp [R] at h'
      server_host := fun l' h' => by
        rcases h' with h' | h' | h'
        · simp [R] at h'
        · cases hrb' : rb with
          | false => simp [R, hrb'] at h'
          | true =>
            obtain ⟨l, hsv, -, hhost, -⟩ := hrb hrb'
            simp only [R, hrb', hsv, ↓reduceIte, Option.some.injEq] at h'
            subst h'
            exact hhost
        · simp [R] at h'
      xid_last := fun h' => by
        rcases h' with h' | h' | h' | h' | h' | h' <;> cases rb <;> simp [R] at h'
      offer_rows := fun h' => by cases rb <;> simp [R] at h'
      chosen_ok := fun o h' => by simp [R] at h' }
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
      rw [List.map_append, List.map_singleton, lastXid_one_start _ r rfl (by
        change (oneStep asRef inst g st e).1.out = []
        exact hout)]
      rfl
    retry := by
      intro start count sent hctx
      rw [List.map_append, List.map_singleton, retryContext_one_idle _ r hwait] at hctx
      cases hctx
    due := by
      intro r' hr'
      rw [hlast, Option.mem_def, Option.some.injEq] at hr'
      subst hr'
      refine ⟨fun l' hl' => ?_, fun l' t' hl' => ?_, fun hw' => ?_⟩
      · change (oneStep asRef inst g st e).1.s'.lease = some l' at hl'
        rw [hs'] at hl'; cases hl'
      · change (oneStep asRef inst g st e).1.s'.checking = some l' at hl'
        rw [hs'] at hl'; cases hl'
      · rw [hwait] at hw'; cases hw'
    no_reuse := by rw [hg']; exact hinv.no_reuse
    tried := fun h' => by rcases h' with h' | h' | h' | h' <;> cases rb <;> simp [R] at h'
    ctx_some := fun h' => by
      rw [hg'] at h'
      change (stateOf asRef inst R g).retryWaiting = true at h'
      cases rb <;> simp [stateOf, R, Dhcp.ClientState.retryWaiting, phaseOf] at h' }
  refine ⟨rs, fun hp => ?_, fun hp => ?_,
    stageConcl_one asRef inst EInst c.config vals entropy g T st e rfl hinv' hok, ?_, ?_⟩
  · cases hrb' : rb with
    | false => simp [hrb'] at hp
    | true => simp [rs, hrb']
  · cases hrb' : rb with
    | false => simp [rs, hrb']
    | true => simp [hrb'] at hp
  · have hei'' : ei'.val = c.entropy_index.val + 1 := hei'
    exact ⟨rfl, by show ei'.val ≤ c.entropy_index.val + 4; omega,
      by show (0#u64).val ≤ c.tries.val + 4; simp⟩
  · exact DhcpClientTimers.settles3 asRef cl inst EInst entropy R ⟨hstart, hn⟩

end Boot

end DhcpClientView
