import DhcpEngine.Effect.Client.Emit
import DhcpEngine.Lemmas.Client.Steps.Results
import DhcpEngine.Effect.Client.FireTimer
import DhcpEngine.Effect.Client.PumpLoop
import DhcpEngine.Effect.Client.Tick
import DhcpEngine.Effect.Client.Expire
import DhcpEngine.Effect.Client.NewTransaction
import DhcpEngine.Effect.Client.ScheduleRenewal
import DhcpEngine.Effect.Client.BeginRenewal
import DhcpEngine.Effect.Client.EmitSelected

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineClient

variable {B E M V D W S : Type}

/-! ## Timer priority and `Client.pump` -/

/-- Whenever a lease has reached its expiry, `Client.timer` selects `Timer.Expire`
above every other timer (RFC 2131 §3.7, §4.4.5, `ClientExpiryMust`). -/
theorem timer_expire_priority {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (l : Lease B) (exp : U64)
    (hl : self.lease = some l) (hexp : l.expires = some exp) (hdue : exp.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Expire) := by
  have hle : exp ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  have hx : DhcpClientTimers.rch self.now l.expires = true := by
    simp [DhcpClientTimers.rch, hexp, hle]
  rw [DhcpClientTimers.timer_step]
  simp [DhcpClientTimers.timerR, hl, hx]

/-- The lease's expiry has not come, read as `reached`'s answer. -/
theorem rch_false_of_ltT (now : U64) (t : Option U64)
    (h : Dhcp.ltT (some now.val) (t.map (·.val)) = true) :
    DhcpClientTimers.rch now t = false := by
  have h1 := reached_iff_ltT now t
  rw [DhcpClientTimers.reached_eq, h] at h1
  simpa using DhcpEffect.ok_inj h1

/-- RFC 2131 §4.4.5 (`ClientExpiryMust`) directly on `Client.timer`: for ANY client
state refining `s`, whatever timer `t` `Client.timer` selects, the corresponding
`Dhcp.ClientEvent` at `self.now` obeys `Dhcp.ClientExpiryMust s` (because an expired
lease forces `Client.timer` to select `Timer.Expire`, never `Renew`/`Rebind`/`Retry`). -/
theorem timer_expiry_must_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (s : Dhcp.ClientState) (offer : Dhcp.Message) (t : Timer)
    (href : ClientRefines inst self s)
    (ht : Client.timer asRef cl inst self = ok (some t)) :
    Dhcp.ClientExpiryMust s
      ((fun x : Timer =>
        match x with
        | Timer.Expire => .expire self.now.val
        | Timer.CandidateExpire => .expire self.now.val
        | Timer.Rebind => .timeT2 self.now.val
        | Timer.Renew => .timeT1 self.now.val
        | Timer.Choose => .select offer self.now.val
        | Timer.Start => .boot none self.now.val
        | Timer.Retry => .retransmit self.now.val
        | Timer.GiveUp => .giveUp self.now.val) t) := by
  intro l x _ hsl hlexp hle
  have hselfLease := href.lease
  rw [hsl] at hselfLease
  cases hls : self.lease with
  | none => rw [hls] at hselfLease; cases hselfLease
  | some l_eng =>
    rw [hls, Option.map_some, Option.some.injEq] at hselfLease
    subst hselfLease
    cases hexp : l_eng.expires with
    | none => simp [leaseOf, hexp] at hlexp
    | some exp =>
      simp only [leaseOf, hexp, Option.map_some, Option.some.injEq] at hlexp
      have hdue : exp.val ≤ self.now.val := by
        cases t <;> simp only [Dhcp.ClientEvent.time] at hle <;> omega
      have hpri := timer_expire_priority asRef cl inst self l_eng exp hls hexp hdue
      rw [hpri, Result.ok.injEq, Option.some.injEq] at ht
      subst ht
      rfl

/-- In `Bound` before expiry, when `t1 ≤ now`, `Client.timer` selects `Timer.Renew`, T2 or not:
BOUND moves to RENEWING at T1, and only RENEWING moves to REBINDING (RFC 2131 Figure 5,
§4.4.5). -/
theorem timer_renew_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (l : Lease B) (t1 : U64)
    (hp : self.phase = Phase.Bound) (hl : self.lease = some l) (hc : self.candidate = none)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map (·.val)) = true)
    (ht1 : l.t1 = some t1) (hdue : t1.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Renew) := by
  have hle : t1 ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  have h1 : DhcpClientTimers.rch self.now l.t1 = true := by
    simp [DhcpClientTimers.rch, ht1, hle]
  rw [DhcpClientTimers.timer_step]
  simp only [DhcpClientTimers.timerR, DhcpClientTimers.candR, hl, hc,
    rch_false_of_ltT self.now l.expires hnotexp, h1, Bool.false_eq_true, ↓reduceIte]
  rw [DhcpClientTimers.timer_after_expiry_step]
  simp [DhcpClientTimers.afterR, hp]

/-- In `Renewing` before expiry, when `t2 ≤ now`, `Client.timer` selects `Timer.Rebind`. -/
theorem timer_rebind_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (l : Lease B) (t2 : U64)
    (hp : self.phase = Phase.Renewing) (hl : self.lease = some l) (hc : self.candidate = none)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map (·.val)) = true)
    (ht2 : l.t2 = some t2) (hdue : t2.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Rebind) := by
  have hle : t2 ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  have h2 : DhcpClientTimers.rch self.now l.t2 = true := by
    simp [DhcpClientTimers.rch, ht2, hle]
  rw [DhcpClientTimers.timer_step]
  simp only [DhcpClientTimers.timerR, DhcpClientTimers.candR, hl, hc,
    rch_false_of_ltT self.now l.expires hnotexp, h2, Bool.false_eq_true, ↓reduceIte]
  rw [DhcpClientTimers.timer_after_expiry_step]
  simp [DhcpClientTimers.afterR, hp]

/-- When no timer is due (`Client.timer = ok none`), `Client.fire` returns `ok (false, self)`. -/
theorem fire_none {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (ht : Client.timer asRef cl inst self = ok none) :
    Client.fire asRef cl inst EInst self entropy = ok (false, self) :=
  DhcpClientTimers.fire_none_of asRef cl inst EInst entropy self ht

/-- When no timer is due, `Client.pump` leaves `self` unchanged. -/
theorem pump_idle {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (ht : Client.timer asRef cl inst self = ok none) :
    Client.pump asRef cl inst EInst self entropy = ok self :=
  (DhcpEffect.pump_effect asRef cl inst EInst self entropy self).mpr
    (.idle (by decide) (fire_none asRef cl inst EInst self entropy ht) (.spent (by decide)))

/-- When `Client.fire` runs once from `self` to `self1` and `self1` has no due timer,
`Client.pump` finishes in one round and returns `ok self1`. -/
theorem pump_one {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self self1 : Client B M V D W S OFFERS OUT) (entropy : E)
    (hf : Client.fire asRef cl inst EInst self entropy = ok (true, self1))
    (ht1 : Client.timer asRef cl inst self1 = ok none) :
    Client.pump asRef cl inst EInst self entropy = ok self1 :=
  (DhcpEffect.pump_effect asRef cl inst EInst self entropy self1).mpr
    (.fired (r₁ := 2#u8) (by decide) hf (by decide)
      (.idle (by decide) (fire_none asRef cl inst EInst self1 entropy ht1) (.spent (by decide))))

/-- After `Client.restart` with `delay ≥ 0`, `Client.timer` is `none` because `next_at > now`. -/
theorem timer_none_after_init {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (t : U64)
    (hp : self.phase = Phase.Init) (hl : self.lease = none) (hc : self.candidate = none)
    (hnext : self.next_at = some t) (hgt : self.now.val < t.val) :
    Client.timer asRef cl inst self = ok none := by
  have hnle : ¬ (t ≤ self.now) := fun h => by have := (UScalar.le_equiv _ _).1 h; omega
  rw [DhcpClientTimers.timer_step]
  simp only [DhcpClientTimers.timerR, DhcpClientTimers.candR, hl, hc]
  rw [DhcpClientTimers.timer_after_expiry_step]
  simp [DhcpClientTimers.afterR, DhcpClientTimers.idleR, hp, DhcpClientTimers.rch, hnext, hnle]

/-! ## Concrete state-machine step refinements (`Client.fire`, `Client.tick`) -/

/-- `Client.fire` on an expired lease transitions to `Init`, clears `lease`/`candidate`/`chosen`,
emits `Notice.StopAddress`, preserves `ClientRefines`, and witnesses `Dhcp.ClientStep.expire`. -/
theorem fire_expire_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (l : Lease B) (exp : U64) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hl : self.lease = some l) (hexp : l.expires = some exp)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hdue : exp.val ≤ self.now.val)
    (x : U64) (hb : EInst.bounded entropy self.entropy_index 9000#u64 = ok x)
    (s : Dhcp.ClientState)
    (href : ClientRefines inst self s)
    (huse : s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) :
    Nonempty (FireExpireResult asRef cl inst EInst self entropy l xs s) := by
  have ht := timer_expire_priority asRef cl inst self l exp hl hexp hdue
  obtain ⟨q', hnot, hq'⟩ := notice_spec asRef cl inst
    ({ self with previous_address := some l.configuration.address }) xs hq
    (.StopAddress l.configuration.address) hroom
  obtain ⟨t, ei', a, ⟨hres, -, hlo, hhi⟩⟩ := DhcpEngineSend.restart_spec asRef cl inst EInst
    ({ self with previous_address := some l.configuration.address, outputs := q' })
    entropy 0#u64 (DhcpEngineSend.restart_fits hn (by decide))
      (DhcpEngineSend.index_fits he) x hb
  dsimp only at hlo hhi
  have hltFalse : Dhcp.ltT (some self.now.val) (leaseOf l).expiry = false := by
    simp only [leaseOf, hexp, Option.map_some, Dhcp.ltT]
    have : ¬ (self.now.val < exp.val) := by omega
    simp [this]
  have hslease : s.lease = some (leaseOf l) := by
    rw [href.lease, hl]; rfl
  have h0 : (0#u64).val = 0 := rfl
  let s' : Dhcp.ClientState :=
    { s with phase := .init, lease := none, remembered := none, chosen := none }
  have hstep : Dhcp.ClientStep s (.expire self.now.val) s' [] :=
    Dhcp.ClientStep.expire s (leaseOf l) self.now.val huse hslease hltFalse
  let self' : Client B M V D W S OFFERS OUT := {
    self with
      previous_address := some l.configuration.address,
      outputs := q',
      next_at := some t,
      choose_at := none,
      phase := Phase.Init,
      entropy_index := ei',
      tries := 0#u64,
      known_tried := false,
      inform_address := none,
      offer_count := 0#usize,
      lease := none,
      candidate := none,
      chosen := none,
      remembered := none,
      offers := a }
  exact ⟨{
    client' := self'
    outputs := q'
    next_at := t
    state' := s'
    result := by
      rw [DhcpClientTimers.fire_of_timer asRef cl inst EInst entropy self _ ht]
      simp only [DhcpClientTimers.fireBody, DhcpClientTimers.addrOf, hl]
      rw [(DhcpEffect.expire_effect asRef cl inst EInst self entropy _ _).mpr ⟨_, hnot, hres⟩,
        bind_ok]
    refines := {
      phase := rfl
      htype := href.htype
      hw := href.hw
      client_id := href.client_id
      xid := href.xid
      lease := rfl
      inform_addr := fun h => by cases h }
    now := rfl
    phase := rfl
    lease := rfl
    candidate := rfl
    chosen := rfl
    next_at_eq := rfl
    delay_lo := by omega
    delay_hi := by omega
    outputs_eq := rfl
    queue_holds := hq'
    timer_none := timer_none_after_init asRef cl inst self' t rfl rfl rfl rfl (by dsimp only [self']; omega)
    step := hstep
  }⟩

/-- `Client.tick` on an expiring lease immediately fires `Expire`, drops the lease,
moves to `Phase.Init`, emits `Notice.StopAddress`, preserves `ClientRefines`, and
witnesses `Dhcp.ClientStep.expire` (RFC 2131 §3.7, §4.4.5). -/
theorem tick_expire_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E) (elapsed : U64)
    (l : Lease B) (exp : U64) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hl : self.lease = some l) (hexp : l.expires = some exp)
    (hn : self.now.val + elapsed.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hdue : exp.val ≤ self.now.val + elapsed.val)
    (x : U64) (hb : EInst.bounded entropy self.entropy_index 9000#u64 = ok x)
    (s : Dhcp.ClientState)
    (href : ClientRefines inst self s)
    (huse : s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) :
    Nonempty (TickExpireResult asRef cl inst EInst self entropy elapsed l xs s) := by
  obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
    (U64.sub_spec (x := 4611686018427387904#u64) (y := self.now) (by rw [limit_val]; omega))
  have hngt : ¬ (elapsed > rem) := fun h => by
    have := (UScalar.lt_equiv _ _).1 h; rw [limit_val] at hremv; omega
  obtain ⟨now1, hnow1, hnow1v⟩ := Library.ok_of_spec
    (U64.add_spec (x := self.now) (y := elapsed) (by scalar_tac))
  have href1 : ClientRefines inst { self with now := now1 } s :=
    { phase := href.phase, htype := href.htype, hw := href.hw,
      client_id := href.client_id, xid := href.xid, lease := href.lease,
      inform_addr := href.inform_addr }
  obtain ⟨rf⟩ :=
    fire_expire_spec asRef cl inst EInst { self with now := now1 } entropy l exp xs hq hroom hl hexp
      (by rw [hnow1v]; omega) he (by rw [hnow1v]; omega) x hb s href1 huse
  have hpump := pump_one asRef cl inst EInst { self with now := now1 } rf.client' entropy rf.result rf.timer_none
  exact ⟨{
    client' := rf.client'
    outputs := rf.outputs
    state' := rf.state'
    result := (DhcpEffect.tick_effect asRef cl inst EInst self entropy elapsed _).mpr
      (.ticked (within_true asRef cl inst self (by omega) he htries) limit_eq
        (DhcpEffect.sub_val hrem) hngt (DhcpEffect.add_val hnow1) hpump)
    refines := rf.refines
    phase := rf.phase
    lease := rf.lease
    now := by rw [rf.now, hnow1v]
    outputs_eq := rf.outputs_eq
    queue_holds := rf.queue_holds
    step := by rw [rf.now]; exact rf.step
  }⟩

/-- `Client.select_xid` selects an 'xid' (RFC 2131 §4.1): the entropy word, or, when
identifiers are sequential and the client selected one since it started, the next after
that one. It records the 'xid' as the last selected and advances the entropy index. -/
theorem select_xid_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (he : self.entropy_index.val ≤ 2 ^ 62)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w) :
    ∃ xid ei',
      Client.select_xid asRef cl inst EInst self entropy =
        ok (xid, { self with last_xid := some xid, entropy_index := ei' }) ∧
      ei'.val = self.entropy_index.val + 1 ∧
      (xid = w ∨
        (self.config.transaction_identifiers = .Sequential ∧
          ∃ prev, self.last_xid = some prev ∧ xid = U32.wrapping_add prev 1#u32)) := by
  obtain ⟨i1, hi1, -⟩ := Library.ok_of_spec
    (U64.add_spec (x := self.entropy_index) (y := 1#u64) (by scalar_tac))
  have hv : i1.val = self.entropy_index.val + 1 := by
    have := DhcpEffect.add_val hi1
    simpa using this
  have hseq := DhcpEngineSend.transaction_sequence_eq asRef cl inst self
  have hword : Client.transaction_sequence asRef cl inst self = ok none →
      ∃ xid ei',
        Client.select_xid asRef cl inst EInst self entropy =
          ok (xid, { self with last_xid := some xid, entropy_index := ei' }) ∧
        ei'.val = self.entropy_index.val + 1 ∧ xid = w := fun h =>
    ⟨w, i1, (DhcpEffect.select_xid_effect asRef cl inst EInst self entropy _ _).mpr
      (.word h hw hv), hv, rfl⟩
  cases hpol : self.config.transaction_identifiers with
  | Random | Reuse =>
    rw [hpol] at hseq
    obtain ⟨xid, ei', h, hei, hx⟩ := hword hseq
    exact ⟨xid, ei', h, hei, Or.inl hx⟩
  | Sequential =>
    rw [hpol] at hseq
    cases hlast : self.last_xid with
    | none =>
      rw [hlast] at hseq
      obtain ⟨xid, ei', h, hei, hx⟩ := hword hseq
      exact ⟨xid, ei', h, hei, Or.inl hx⟩
    | some prev =>
      rw [hlast] at hseq
      exact ⟨_, i1, (DhcpEffect.select_xid_effect asRef cl inst EInst self entropy _ _).mpr
        (.next hseq hv), hv, Or.inr ⟨rfl, prev, rfl, rfl⟩⟩

/-- `Client.new_transaction` picks a fresh `xid`, records `request_at := now`, `tries := 1`. -/
theorem new_transaction_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (he : self.entropy_index.val ≤ 2 ^ 62)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w) :
    ∃ xid ei',
      Client.new_transaction asRef cl inst EInst self entropy =
        ok { self with
          xid := xid,
          last_xid := some xid,
          entropy_index := ei',
          tries := 1#u64,
          request_at := self.now } ∧
      ei'.val = self.entropy_index.val + 1 ∧
      (xid = w ∨
        (self.config.transaction_identifiers = .Sequential ∧
          ∃ prev, self.last_xid = some prev ∧ xid = U32.wrapping_add prev 1#u32)) := by
  obtain ⟨xid, ei', hsel, ⟨hei, hx⟩⟩ := select_xid_spec asRef cl inst EInst self entropy he w hw
  exact ⟨xid, ei', (DhcpEffect.new_transaction_effect asRef cl inst EInst self entropy _).mpr
    (.run hsel), ⟨hei, hx⟩⟩

theorem message_ok {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) :
    ∃ send, Client.message asRef cl inst self kind = ok send := by
  exact ⟨_, DhcpEngineSend.message_eq asRef cl inst self kind⟩

theorem emit_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ send q', Client.message asRef cl inst self kind = ok send ∧
      Client.emit asRef cl inst self kind =
        ok { self with
          discover_sent := match kind with | .Discover => true | _ => self.discover_sent,
          outputs := q' } ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) := by
  obtain ⟨send, hsend⟩ := message_ok asRef cl inst self kind
  cases kind with
  | Discover =>
    obtain ⟨q', hp, hq'⟩ := push_spec asRef cl inst ({ self with discover_sent := true }) xs hq (.Send send) hroom
    refine ⟨send, q', hsend, ⟨?_, hq'⟩⟩
    exact (DhcpEffect.emit_effect asRef cl inst _ _ _).mpr ⟨send, hsend, hp⟩
  | Select _ _ _ | Reboot _ | Renew _ _ | Rebind _ | Inform _ | Decline _ _ | Release _ _ =>
    obtain ⟨q', hp, hq'⟩ := push_spec asRef cl inst self xs hq (.Send send) hroom
    refine ⟨send, q', hsend, ⟨?_, hq'⟩⟩
    exact (DhcpEffect.emit_effect asRef cl inst _ _ _).mpr ⟨send, hsend, hp⟩

/-- `Client.emit_selected` queues the message of `kind` with the 'xid' the client selected
for it (RFC 2131 Table 5: DHCPDECLINE and DHCPRELEASE). -/
theorem emit_selected_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (xid : U32) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ send q', Client.message asRef cl inst self kind = ok send ∧
      Client.emit_selected asRef cl inst self kind xid = ok { self with outputs := q' } ∧
      QueueProofs.Holds q' (xs ++ [.Send { send with xid := xid }]) := by
  obtain ⟨send, hsend⟩ := message_ok asRef cl inst self kind
  obtain ⟨q', hp, hq'⟩ := push_spec asRef cl inst self xs hq (.Send { send with xid := xid }) hroom
  exact ⟨send, q', hsend, ⟨(DhcpEffect.emit_selected_effect asRef cl inst _ _ _ _).mpr
    (.run hsend hp), hq'⟩⟩

/-- The client MUSTs of Table 5 other than the DHCPREQUEST of SELECTING do not constrain the
'xid': a message that meets them still does with another 'xid'. -/
theorem client_send_must_xid {htype : UInt8} {hw : Dhcp.Bytes} {s : Dhcp.ClientSend}
    {m : Dhcp.Message} (x : UInt32) (hs : ∀ o secs d r, s ≠ .requestSelecting o secs d r)
    (h : Dhcp.ClientSendMust htype hw s m) :
    Dhcp.ClientSendMust htype hw s { m with xid := x } := by
  cases s <;> first
    | exact absurd rfl (hs _ _ _ _)
    | (unfold Dhcp.ClientSendMust at h ⊢; exact h)

/-- `Client.begin_renewal` (for both T1 renewal and T2 rebinding) transitions to
`Renewing`/`Rebinding`, emits `Kind.Renew`/`Kind.Rebind` via `Client.message`, and
schedules the next renewal retry. -/
theorem begin_renewal_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E) (rebinding : Bool)
    (l : Lease B) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hl : self.lease = some l)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (_ht2b : ∀ t, l.t2 = some t → t.val ≤ self.now.val + 2 ^ 61)
    (_hexpb : ∀ t, l.expires = some t → t.val ≤ self.now.val + 2 ^ 61)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (hdraw : (if rebinding then l.expires else l.t2) = none →
      ∀ i : U64, i.val = self.entropy_index.val + 1 →
        ∃ x, EInst.bounded entropy i 2000#u64 = ok x) :
    Nonempty (BeginRenewalResult asRef cl inst EInst self entropy rebinding l xs) := by
  let c0 : Client B M V D W S OFFERS OUT := { self with
    phase := DhcpEffect.renewPhase rebinding,
    started_at := DhcpEffect.renewStart self rebinding }
  obtain ⟨xid, ei', hnt, ⟨hei, -⟩⟩ := new_transaction_spec asRef cl inst EInst c0 entropy he w hw
  let self1 : Client B M V D W S OFFERS OUT := { c0 with
    xid := xid, last_xid := some xid, entropy_index := ei', tries := 1#u64,
    request_at := self.now }
  have hkind : DhcpEffect.renewKind self rebinding =
      (if rebinding then Kind.Rebind l.configuration.address
       else Kind.Renew l.configuration.address l.server) := by
    unfold DhcpEffect.renewKind; rw [hl]
  have htg : DhcpEffect.renewTarget self rebinding =
      (if rebinding then l.expires else l.t2) := by
    unfold DhcpEffect.renewTarget; rw [hl]
  obtain ⟨send, q', hmsg, ⟨hemit, hq'⟩⟩ := emit_spec asRef cl inst self1
    (if rebinding then Kind.Rebind l.configuration.address
     else Kind.Renew l.configuration.address l.server) xs hq hroom
  have hm' := DhcpEngineSend.message_eq asRef cl inst self1
    (if rebinding then Kind.Rebind l.configuration.address
     else Kind.Renew l.configuration.address l.server)
  rw [hmsg] at hm'
  have hs := DhcpEffect.ok_inj hm'
  have hfields : send.xid = xid ∧ send.kind = SendType.Request ∧
      send.ciaddr = l.configuration.address ∧ send.server_id = none ∧
      send.requested_ip = none ∧
      send.destination = (if rebinding then BROADCAST else l.server) ∧
      send.source = l.configuration.address := by
    rw [hs]
    unfold DhcpEngineSend.messageOf
    cases rebinding <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hxid, hkd, hci, hsid, hreq, hdest, hsrc⟩ := hfields
  generalize hE : ({ self1 with
      discover_sent := match (if rebinding then Kind.Rebind l.configuration.address
        else Kind.Renew l.configuration.address l.server) with
        | .Discover => true | _ => self1.discover_sent,
      outputs := q' } : Client B M V D W S OFFERS OUT) = cE at hemit
  have hEnow : cE.now = self.now := by rw [← hE]
  have hEei : cE.entropy_index = ei' := by rw [← hE]
  obtain ⟨c', hsr⟩ : ∃ c', Client.schedule_renewal asRef cl inst EInst cE entropy
      (if rebinding then l.expires else l.t2) = ok c' := by
    cases htgt : (if rebinding then l.expires else l.t2) with
    | none =>
      have hei' : ei'.val = self.entropy_index.val + 1 := hei
      obtain ⟨r⟩ := DhcpEngineSend.schedule_retry_backoff asRef cl inst EInst cE entropy
        (by rw [hEnow]; exact hn) (by rw [hEei]; omega) (by rw [hEei]; exact hdraw htgt ei' hei')
      exact ⟨_, r.result⟩
    | some t =>
      obtain ⟨t', h, -⟩ := DhcpEffect.schedule_renewal_some_ok asRef cl inst EInst cE entropy t
        (by rw [hEnow]; exact hn)
      exact ⟨_, h⟩
  obtain ⟨na, ei2, rfl, -⟩ := DhcpEffect.schedule_renewal_reads asRef cl inst EInst hsr
  exact ⟨{
    client' := { cE with next_at := some na, entropy_index := ei2 }
    send := send
    outputs := q'
    xid := xid
    msg_client := self1
    result := by
      rw [DhcpEffect.begin_renewal_eq, hnt, bind_ok, hkind, hemit, bind_ok, htg, hsr]
    phase := by subst hE; cases rebinding <;> rfl
    config := by subst hE; rfl
    arenas := by subst hE; rfl
    xid_eq := by subst hE; rfl
    request_at := by subst hE; rfl
    lease := by subst hE; exact hl
    outputs_eq := by subst hE; rfl
    queue_holds := hq'
    msg_config := rfl
    msg_arenas := rfl
    msg_xid := rfl
    message := hmsg
    send_xid := hxid
    send_kind := hkd
    send_ciaddr := hci
    send_server_id := hsid
    send_requested_ip := hreq
    send_destination := hdest
    send_source := hsrc
  }⟩

/-- `Client.fire` in `Bound` at T1 (before T2 and expiry) transitions to `Renewing`,
unicasts a `DHCPREQUEST` to `l.server`, preserves `ClientRefines`, and satisfies
`Dhcp.ClientStep.renew`, `Dhcp.ClientTimersMust`, `Dhcp.ClientSendMust`, and
`Dhcp.ClientDestOk` on the engine's actual emitted `send`. -/
theorem fire_renew_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (l : Lease B) (t1 : U64) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hp : self.phase = Phase.Bound) (hl : self.lease = some l) (hc : self.candidate = none)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ofU32 a) = true)
    (hsrv : l.server ≠ BROADCAST)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map (·.val)) = true)
    (ht1 : l.t1 = some t1) (hdue : t1.val ≤ self.now.val)
    (ht2b : ∀ t, l.t2 = some t → t.val ≤ self.now.val + 2 ^ 61)
    (hexpb : ∀ t, l.expires = some t → t.val ≤ self.now.val + 2 ^ 61)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (hdraw : l.t2 = none → ∀ i : U64, i.val = self.entropy_index.val + 1 →
      ∃ x, EInst.bounded entropy i 2000#u64 = ok x)
    (s : Dhcp.ClientState) (href : ClientRefines inst self s) :
    Nonempty (FireRenewResult asRef cl inst EInst self entropy l xs vals s) := by
  have ht := timer_renew_spec asRef cl inst self l t1 hp hl hc hnotexp ht1 hdue
  obtain ⟨rb⟩ :=
    begin_renewal_spec asRef cl inst EInst self entropy false l xs hq hroom
      hl hn he ht2b hexpb w hw hdraw
  have hsph : s.phase = .bound := by rw [href.phase, hp]; rfl
  have hslease : s.lease = some (leaseOf l) := by rw [href.lease, hl]; rfl
  let m : Dhcp.Message := DhcpEngineSend.sendToMessage self.config vals.val rb.send
  let s' : Dhcp.ClientState :=
    { s with phase := .renewing, xid := m.xid, sentAt := self.now.val,
             processStartedAt := self.now.val }
  have hmust := DhcpEngineSend.message_client_send_must asRef cl inst rb.msg_client
    (.Renew l.configuration.address l.server) m rb.send vals.val
    (fun _ _ _ hc => by cases hc) rb.message
  rw [rb.msg_config] at hmust
  have hdest := DhcpEngineSend.message_client_dest_ok asRef cl inst rb.msg_client
    (.Renew l.configuration.address l.server) m rb.send
    (by rw [rb.msg_config]; exact hknown)
    (fun _ _ h => by rcases h with h | h <;> cases h; exact hsrv) rb.message
  rw [rb.msg_config] at hdest
  have href' : ClientRefines inst rb.client' s' :=
    { phase := by rw [rb.phase]; rfl
      htype := by rw [rb.config]; exact href.htype
      hw := by rw [rb.config]; exact href.hw
      client_id := by rw [rb.config, rb.arenas]; exact href.client_id
      xid := by change m.xid = ofU32 rb.client'.xid; rw [rb.xid_eq, ← rb.send_xid]; rfl
      lease := by rw [rb.lease]; exact hslease
      inform_addr := fun h => by rw [rb.phase] at h; cases h }
  exact ⟨{
    client' := rb.client'
    send := rb.send
    outputs := rb.outputs
    state' := s'
    result := by
      rw [DhcpClientTimers.fire_of_timer asRef cl inst EInst entropy self _ ht]
      simp only [DhcpClientTimers.fireBody]
      rw [rb.result, bind_ok]
    refines := href'
    phase := rb.phase
    outputs_eq := rb.outputs_eq
    queue_holds := rb.queue_holds
    send_destination := rb.send_destination
    send_ciaddr := rb.send_ciaddr
    step := Dhcp.ClientStep.renew s (leaseOf l) self.now.val m hsph hslease
    timers_must := by
      constructor
      · intro _ _ _ _ _ _ _ h; cases h
      · intro _ _ h _ _ _ _; rw [hsph] at h; cases h
    send_must := hmust
    dest_ok := hdest
  }⟩

/-- `Client.fire` in `Renewing` at T2 (before expiry) transitions to `Rebinding`,
broadcasts a `DHCPREQUEST` to `BROADCAST`, preserves `ClientRefines`, and satisfies
`Dhcp.ClientStep.rebind`, `Dhcp.ClientTimersMust`, `Dhcp.ClientSendMust`, and
`Dhcp.ClientDestOk` on the engine's actual emitted `send`. -/
theorem fire_rebind_spec {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (l : Lease B) (t2 : U64) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hp : self.phase = Phase.Renewing) (hl : self.lease = some l) (hc : self.candidate = none)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ofU32 a) = true)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map (·.val)) = true)
    (ht2 : l.t2 = some t2) (hdue : t2.val ≤ self.now.val)
    (ht2b : ∀ t, l.t2 = some t → t.val ≤ self.now.val + 2 ^ 61)
    (hexpb : ∀ t, l.expires = some t → t.val ≤ self.now.val + 2 ^ 61)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (hdraw : l.expires = none → ∀ i : U64, i.val = self.entropy_index.val + 1 →
      ∃ x, EInst.bounded entropy i 2000#u64 = ok x)
    (s : Dhcp.ClientState) (href : ClientRefines inst self s) :
    Nonempty (FireRebindResult asRef cl inst EInst self entropy l xs vals s) := by
  have ht := timer_rebind_spec asRef cl inst self l t2 hp hl hc hnotexp ht2 hdue
  obtain ⟨rb⟩ :=
    begin_renewal_spec asRef cl inst EInst self entropy true l xs hq hroom
      hl hn he ht2b hexpb w hw hdraw
  have hsph : s.phase = .renewing := by rw [href.phase, hp]; rfl
  have hslease : s.lease = some (leaseOf l) := by rw [href.lease, hl]; rfl
  let m : Dhcp.Message := DhcpEngineSend.sendToMessage self.config vals.val rb.send
  let s' : Dhcp.ClientState :=
    { s with phase := .rebinding, xid := m.xid, sentAt := self.now.val }
  have hmust := DhcpEngineSend.message_client_send_must asRef cl inst rb.msg_client
    (.Rebind l.configuration.address) m rb.send vals.val
    (fun _ _ _ hc => by cases hc) rb.message
  rw [rb.msg_config] at hmust
  have hdest := DhcpEngineSend.message_client_dest_ok asRef cl inst rb.msg_client
    (.Rebind l.configuration.address) m rb.send
    (by rw [rb.msg_config]; exact hknown)
    (fun _ _ h => by rcases h with h | h <;> cases h) rb.message
  rw [rb.msg_config] at hdest
  have href' : ClientRefines inst rb.client' s' :=
    { phase := by rw [rb.phase]; rfl
      htype := by rw [rb.config]; exact href.htype
      hw := by rw [rb.config]; exact href.hw
      client_id := by rw [rb.config, rb.arenas]; exact href.client_id
      xid := by change m.xid = ofU32 rb.client'.xid; rw [rb.xid_eq, ← rb.send_xid]; rfl
      lease := by rw [rb.lease]; exact hslease
      inform_addr := fun h => by rw [rb.phase] at h; cases h }
  exact ⟨{
    client' := rb.client'
    send := rb.send
    outputs := rb.outputs
    state' := s'
    result := by
      rw [DhcpClientTimers.fire_of_timer asRef cl inst EInst entropy self _ ht]
      simp only [DhcpClientTimers.fireBody]
      rw [rb.result, bind_ok]
    refines := href'
    phase := rb.phase
    outputs_eq := rb.outputs_eq
    queue_holds := rb.queue_holds
    send_destination := rb.send_destination
    send_ciaddr := rb.send_ciaddr
    step := Dhcp.ClientStep.rebind s (leaseOf l) self.now.val m hsph hslease
      ⟨t2.val, by simp [leaseOf, ht2], hdue⟩
    timers_must := by
      constructor
      · intro _ _ h _ _ _ _; rw [hsph] at h; cases h
      · intro _ _ _ _ _ _ _ h; cases h
    send_must := hmust
    dest_ok := hdest
  }⟩


end DhcpEngineClient
