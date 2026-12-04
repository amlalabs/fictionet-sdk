import DhcpEngine.Effect.Client.Base
import DhcpEngine.Effect.Send.Message

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineClient

/-! ## Timer priority and `Client.pump` -/

/-- Whenever a lease has reached its expiry, `Client.timer` selects `Timer.Expire`
above every other timer (RFC 2131 §3.7, §4.4.5, `ClientExpiryMust`). -/
theorem timer_expire_priority {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (l : Lease B) (exp : U64)
    (hl : self.lease = some l) (hexp : l.expires = some exp) (hdue : exp.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Expire) := by
  unfold Client.timer
  rw [hl]; dsimp only
  rw [reached_spec, hexp]
  have hle : exp ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  simp [hle, reached_spec]

/-- RFC 2131 §4.4.5 (`ClientExpiryMust`) directly on `Client.timer`: for ANY client
state refining `s`, whatever timer `t` `Client.timer` selects, the corresponding
`Dhcp.ClientEvent` at `self.now` obeys `Dhcp.ClientExpiryMust s` (because an expired
lease forces `Client.timer` to select `Timer.Expire`, never `Renew`/`Rebind`/`Retry`). -/
theorem timer_expiry_must_spec {B M V D W S : Type} {OFFERS OUT : Usize}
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
  have hselfLease := href.2.2.2.2.2.1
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
theorem timer_renew_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (l : Lease B) (t1 : U64)
    (hp : self.phase = Phase.Bound) (hl : self.lease = some l) (hc : self.candidate = none)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map (·.val)) = true)
    (ht1 : l.t1 = some t1) (hdue : t1.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Renew) := by
  unfold Client.timer Client.timer_after_expiry
  rw [hl, hc]; dsimp only
  rw [reached_iff_ltT self.now l.expires, reached_spec self.now l.t2, reached_spec self.now l.t1,
    ht1, hnotexp]
  have hle : t1 ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  simp [hp, hle]

/-- In `Renewing` before expiry, when `t2 ≤ now`, `Client.timer` selects `Timer.Rebind`. -/
theorem timer_rebind_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (l : Lease B) (t2 : U64)
    (hp : self.phase = Phase.Renewing) (hl : self.lease = some l) (hc : self.candidate = none)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map (·.val)) = true)
    (ht2 : l.t2 = some t2) (hdue : t2.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Rebind) := by
  unfold Client.timer Client.timer_after_expiry
  rw [hl, hc]; dsimp only
  rw [reached_iff_ltT, reached_spec, reached_spec, ht2, hnotexp]
  have hle : t2 ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  simp [hp, hle]

/-- In `Init` with no lease/candidate and `next_at ≤ now`, `Client.timer` selects `Timer.Start`. -/
theorem timer_start_init_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (t : U64)
    (hp : self.phase = Phase.Init) (hl : self.lease = none) (hc : self.candidate = none)
    (hnext : self.next_at = some t) (hdue : t.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Start) := by
  unfold Client.timer Client.timer_after_expiry Client.retry_timer
  rw [hl, hc]; dsimp only
  rw [hp]; dsimp only
  rw [reached_spec, hnext]
  have hle : t ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  simp [hle]

/-- In `InitReboot` with no lease/candidate and `next_at ≤ now`, `Client.timer` selects `Timer.Start`. -/
theorem timer_start_reboot_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (t : U64)
    (hp : self.phase = Phase.InitReboot) (hl : self.lease = none) (hc : self.candidate = none)
    (hnext : self.next_at = some t) (hdue : t.val ≤ self.now.val) :
    Client.timer asRef cl inst self = ok (some Timer.Start) := by
  unfold Client.timer Client.timer_after_expiry Client.retry_timer
  rw [hl, hc]; dsimp only
  rw [hp]; dsimp only
  rw [reached_spec, hnext]
  have hle : t ≤ self.now := (UScalar.le_equiv _ _).2 hdue
  simp [hle]

/-- `Client.broadcast_tried` outside REQUESTING: the exchange has broadcast once it fell back
from the known server, or from its first message when no server is known (RFC 2131 §4.4.4). -/
theorem broadcast_tried_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (hp : self.phase ≠ Phase.Requesting) :
    Client.broadcast_tried asRef cl inst self =
      ok (self.known_tried || self.config.known_server.isNone) := by
  unfold Client.broadcast_tried
  cases hph : self.phase <;> cases hk : self.config.known_server <;> simp_all

/-- In `Informing` with no lease/candidate, at a retransmission moment (`next_at ≤ now`) when
`started_at + 60000 ≤ now` and the exchange has broadcast (RFC 2131 §4.4.3 "60 seconds or 4
tries", §4.4.4), `Client.timer` selects `Timer.GiveUp`. -/
theorem timer_inform_give_up_time_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT)
    (hp : self.phase = Phase.Informing) (hl : self.lease = none) (hc : self.candidate = none)
    (hst : self.started_at.val ≤ 2 ^ 62)
    (hdue : self.started_at.val + 60000 ≤ self.now.val)
    (t : U64) (hnext : self.next_at = some t) (hmoment : t.val ≤ self.now.val)
    (hbcast : self.known_tried = true ∨ self.config.known_server = none) :
    Client.timer asRef cl inst self = ok (some Timer.GiveUp) := by
  unfold Client.timer Client.timer_after_expiry Client.retry_timer
  rw [hl, hc]; dsimp only
  rw [hp]; dsimp only
  rw [reached_spec, hnext]
  have hle : t ≤ self.now := (UScalar.le_equiv _ _).2 hmoment
  obtain ⟨lim, hlim, hlimv⟩ := Library.ok_of_spec
    (U64.add_spec (x := self.started_at) (y := 60000#u64) (by scalar_tac))
  have h60k : (60000#u64).val = 60000 := rfl
  have hle2 : lim.val ≤ self.now.val := by omega
  rcases hbcast with h | h
  · simp [hle, hlim, hle2, h, broadcast_tried_spec asRef cl inst]
  · simp [hle, hlim, hle2, h, broadcast_tried_spec asRef cl inst]

/-- When no timer is due (`Client.timer = ok none`), `Client.fire` returns `ok (false, self)`. -/
theorem fire_none {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (ht : Client.timer asRef cl inst self = ok none) :
    Client.fire asRef cl inst EInst self entropy = ok (false, self) := by
  unfold Client.fire
  rw [ht, bind_ok]

private theorem u8_3_sub_1 : 3#u8 - 1#u8 = ok 2#u8 := by
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U8.sub_spec (x := 3#u8) (y := 1#u8) (by decide))
  rw [hz]; congr 1; apply UScalar.eq_of_val_eq; simpa using hzv

/-- When no timer is due, `Client.pump` leaves `self` unchanged. -/
theorem pump_idle {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (ht : Client.timer asRef cl inst self = ok none) :
    Client.pump asRef cl inst EInst self entropy = ok self := by
  unfold Client.pump
  conv_lhs => unfold Client.pump_loop
  have hgt : (3#u8 : U8) > 0#u8 := by decide
  simp only [hgt, ↓reduceIte, fire_none asRef cl inst EInst self entropy ht, bind_ok, uncurry, Bool.false_eq_true]
  conv_lhs => unfold Client.pump_loop
  have hngt : ¬ ((0#u8 : U8) > 0#u8) := by decide
  simp only [hngt, ↓reduceIte]

/-- When `Client.fire` runs once from `self` to `self1` and `self1` has no due timer,
`Client.pump` finishes in one round and returns `ok self1`. -/
theorem pump_one {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self self1 : Client B M V D W S OFFERS OUT) (entropy : E)
    (hf : Client.fire asRef cl inst EInst self entropy = ok (true, self1))
    (ht1 : Client.timer asRef cl inst self1 = ok none) :
    Client.pump asRef cl inst EInst self entropy = ok self1 := by
  unfold Client.pump
  conv_lhs => unfold Client.pump_loop
  have h3 : (3#u8 : U8) > 0#u8 := by decide
  simp only [h3, ↓reduceIte, hf, bind_ok, uncurry, u8_3_sub_1]
  conv_lhs => unfold Client.pump_loop
  have h2 : (2#u8 : U8) > 0#u8 := by decide
  simp only [h2, ↓reduceIte, fire_none asRef cl inst EInst self1 entropy ht1, bind_ok, uncurry, Bool.false_eq_true]
  conv_lhs => unfold Client.pump_loop
  have h0 : ¬ ((0#u8 : U8) > 0#u8) := by decide
  simp only [h0, ↓reduceIte]

/-- After `Client.restart` with `delay ≥ 0`, `Client.timer` is `none` because `next_at > now`. -/
theorem timer_none_after_init {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (t : U64)
    (hp : self.phase = Phase.Init) (hl : self.lease = none) (hc : self.candidate = none)
    (hnext : self.next_at = some t) (hgt : self.now.val < t.val) :
    Client.timer asRef cl inst self = ok none := by
  unfold Client.timer Client.timer_after_expiry
  rw [hl, hc]; dsimp only
  rw [hp]; dsimp only
  rw [reached_spec, hnext]
  have hnle : ¬ (t ≤ self.now) := fun h => by have := (UScalar.le_equiv _ _).1 h; omega
  simp [hnle]

/-! ## Concrete state-machine step refinements (`Client.fire`, `Client.tick`) -/

/-- `Client.fire` on an expired lease transitions to `Init`, clears `lease`/`candidate`/`chosen`,
emits `Notice.StopAddress`, preserves `ClientRefines`, and witnesses `Dhcp.ClientStep.expire`. -/
theorem fire_expire_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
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
    ∃ self' q' t s',
      Client.fire asRef cl inst EInst self entropy = ok (true, self') ∧
      ClientRefines inst self' s' ∧
      self'.now = self.now ∧
      self'.phase = Phase.Init ∧
      self'.lease = none ∧
      self'.candidate = none ∧
      self'.chosen = none ∧
      self'.next_at = some t ∧
      self.now.val + 1000 ≤ t.val ∧
      t.val ≤ self.now.val + 10000 ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Notice (.StopAddress l.configuration.address)]) ∧
      Client.timer asRef cl inst self' = ok none ∧
      Dhcp.ClientStep s (.expire self.now.val) s' [] := by
  have ht := timer_expire_priority asRef cl inst self l exp hl hexp hdue
  have hself : { self with lease := some l } = self := by cases self; cases hl; rfl
  unfold Client.fire
  simp only [ht, bind_ok, uncurry, hl, hself]
  unfold Client.expire
  obtain ⟨q', hnot, hq'⟩ := notice_spec asRef cl inst
    ({ self with previous_address := some l.configuration.address }) xs hq
    (.StopAddress l.configuration.address) hroom
  rw [hnot, bind_ok]
  obtain ⟨t, ei', a, hres, -, hlo, hhi⟩ := restart_spec asRef cl inst EInst
    ({ self with previous_address := some l.configuration.address, outputs := q' })
    entropy 0#u64 hn he (by decide) x hb
  rw [hres, bind_ok]
  dsimp only at hlo hhi
  have hltFalse : Dhcp.ltT (some self.now.val) (leaseOf l).expiry = false := by
    simp only [leaseOf, hexp, Option.map_some, Dhcp.ltT]
    have : ¬ (self.now.val < exp.val) := by omega
    simp [this]
  have hslease : s.lease = some (leaseOf l) := by
    rw [href.2.2.2.2.2.1, hl]; rfl
  have h0 : (0#u64).val = 0 := rfl
  let s' : Dhcp.ClientState :=
    { s with phase := .init, lease := none, remembered := none, chosen := none }
  have hstep : Dhcp.ClientStep s (.expire self.now.val) s' [] :=
    Dhcp.ClientStep.expire s (leaseOf l) self.now.val huse hslease hltFalse
  refine ⟨_, q', t, s', rfl,
    ⟨rfl, href.2.1, href.2.2.1, href.2.2.2.1, href.2.2.2.2.1, rfl, fun h => by cases h⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, by omega, by omega,
    rfl, hq', ?_, hstep⟩
  · exact timer_none_after_init asRef cl inst _ t rfl rfl rfl rfl (by dsimp only; omega)

/-- `Client.tick` on an expiring lease immediately fires `Expire`, drops the lease,
moves to `Phase.Init`, emits `Notice.StopAddress`, preserves `ClientRefines`, and
witnesses `Dhcp.ClientStep.expire` (RFC 2131 §3.7, §4.4.5). -/
theorem tick_expire_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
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
    ∃ self' q' s',
      Client.tick asRef cl inst EInst self entropy elapsed = ok (true, self') ∧
      ClientRefines inst self' s' ∧
      self'.phase = Phase.Init ∧
      self'.lease = none ∧
      self'.now.val = self.now.val + elapsed.val ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Notice (.StopAddress l.configuration.address)]) ∧
      Dhcp.ClientStep s (.expire self'.now.val) s' [] := by
  unfold Client.tick
  rw [within_true asRef cl inst self (by omega) he htries, bind_ok, limit_eq, bind_ok]
  obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec
    (U64.sub_spec (x := 4611686018427387904#u64) (y := self.now) (by rw [limit_val]; omega))
  rw [hrem, bind_ok]
  have hngt : ¬ (elapsed > rem) := fun h => by
    have := (UScalar.lt_equiv _ _).1 h; rw [limit_val] at hremv; omega
  simp only [hngt, ↓reduceIte]
  obtain ⟨now1, hnow1, hnow1v⟩ := Library.ok_of_spec
    (U64.add_spec (x := self.now) (y := elapsed) (by scalar_tac))
  rw [hnow1, bind_ok]
  obtain ⟨self', q', t, s', hfire, href', hnow', hp', hl', -, -, -, -, -, ho', hq', ht', hstep⟩ :=
    fire_expire_spec asRef cl inst EInst { self with now := now1 } entropy l exp xs hq hroom hl hexp
      (by rw [hnow1v]; omega) he (by rw [hnow1v]; omega) x hb s href huse
  have hpump := pump_one asRef cl inst EInst { self with now := now1 } self' entropy hfire ht'
  rw [hpump, bind_ok]
  exact ⟨self', q', s', rfl, href', hp', hl', by rw [hnow', hnow1v], ho', hq',
    by rw [hnow']; exact hstep⟩

/-- `Client.select_xid` selects an 'xid' (RFC 2131 §4.1): the entropy word, or, when
identifiers are sequential and the client selected one since it started, the next after
that one. It records the 'xid' as the last selected and advances the entropy index. -/
theorem select_xid_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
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
  unfold Client.select_xid
  rw [DhcpEngineSend.transaction_sequence_spec, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
    (U64.add_spec (x := self.entropy_index) (y := 1#u64) (by scalar_tac))
  have h1 : (1#u64).val = 1 := rfl
  cases hpol : self.config.transaction_identifiers with
  | Random | Reuse =>
    simp only [bind_ok, uncurry, hw, hi1]
    exact ⟨w, i1, rfl, by omega, Or.inl rfl⟩
  | Sequential =>
    cases hlast : self.last_xid with
    | none =>
      simp only [hw, bind_ok, uncurry, hi1]
      exact ⟨w, i1, rfl, by omega, Or.inl rfl⟩
    | some prev =>
      have hlift : lift (core.num.U32.wrapping_add prev 1#u32) = ok (U32.wrapping_add prev 1#u32) := rfl
      simp only [hlift, bind_ok, uncurry, hi1]
      exact ⟨U32.wrapping_add prev 1#u32, i1, rfl, by omega, Or.inr ⟨trivial, prev, rfl, rfl⟩⟩

/-- `Client.new_transaction` picks a fresh `xid`, records `request_at := now`, `tries := 1`. -/
theorem new_transaction_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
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
  obtain ⟨xid, ei', hsel, hei, hx⟩ := select_xid_spec asRef cl inst EInst self entropy he w hw
  refine ⟨xid, ei', ?_, hei, hx⟩
  unfold Client.new_transaction
  rw [hsel]
  simp only [bind_ok, uncurry_apply_pair]

/-- `Client.schedule_renewal` computes `next_at` when `target = some tg`. -/
theorem schedule_renewal_some_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (tg : U64)
    (hn : self.now.val ≤ 2 ^ 62) (htg : tg.val ≤ self.now.val + 2 ^ 61) :
    ∃ t, Client.schedule_renewal asRef cl inst self (some tg) = ok { self with next_at := some t } ∧
      t.val = self.now.val + max ((tg.val - self.now.val) / 2) 60000 := by
  unfold Client.schedule_renewal
  dsimp only
  have h60k : (60000#u64).val = 60000 := rfl
  have h2 : (2#u64).val = 2 := rfl
  by_cases hge : tg ≥ self.now
  · have hgev : self.now.val ≤ tg.val := (UScalar.le_equiv _ _).1 hge
    simp only [hge, ↓reduceIte]
    obtain ⟨diff, hdiff, hdiffv⟩ := Library.ok_of_spec (U64.sub_spec (x := tg) (y := self.now) hgev)
    rw [hdiff, bind_ok]
    obtain ⟨half, hhalf, hhalfv⟩ := Library.ok_of_spec (U64.div_spec (x := diff) (y := 2#u64) (by decide))
    rw [hhalf, bind_ok]
    have hhalf_eq : half.val = (tg.val - self.now.val) / 2 := by rw [hhalfv, hdiffv.1, h2]
    have hhalf_bd : half.val ≤ 2 ^ 61 := by omega
    by_cases h60 : half ≥ 60000#u64
    · have h60v : 60000 ≤ half.val := (UScalar.le_equiv _ _).1 h60
      simp only [h60, ↓reduceIte, bind_ok]
      obtain ⟨t, ht, htv⟩ := Library.ok_of_spec (U64.add_spec (x := self.now) (y := half) (by scalar_tac))
      rw [ht, bind_ok]
      exact ⟨t, rfl, by omega⟩
    · have h60v : half.val < 60000 := by
        have : ¬ (60000 ≤ half.val) := fun h => h60 ((UScalar.le_equiv _ _).2 h)
        omega
      simp only [h60, ↓reduceIte, bind_ok]
      obtain ⟨t, ht, htv⟩ := Library.ok_of_spec (U64.add_spec (x := self.now) (y := 60000#u64) (by scalar_tac))
      rw [ht, bind_ok]
      exact ⟨t, rfl, by omega⟩
  · have hlt : tg.val < self.now.val := by
      have : ¬ (self.now.val ≤ tg.val) := fun h => hge ((UScalar.le_equiv _ _).2 h)
      omega
    simp only [hge, ↓reduceIte, bind_ok]
    have hn60 : ¬ ((0#u64 : U64) ≥ 60000#u64) := by decide
    simp only [hn60, ↓reduceIte, bind_ok]
    obtain ⟨t, ht, htv⟩ := Library.ok_of_spec (U64.add_spec (x := self.now) (y := 60000#u64) (by scalar_tac))
    rw [ht, bind_ok]
    exact ⟨t, rfl, by omega⟩

theorem schedule_renewal_none_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.schedule_renewal asRef cl inst self none = ok { self with next_at := none } := by
  unfold Client.schedule_renewal; rfl

theorem elapsed_ok {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    ∃ s, Client.elapsed asRef cl inst self = ok s := by
  unfold Client.elapsed
  by_cases hge : self.now ≥ self.started_at
  · have hgev : self.started_at.val ≤ self.now.val := (UScalar.le_equiv _ _).1 hge
    simp only [hge, ↓reduceIte]
    obtain ⟨since, hsince, -⟩ := Library.ok_of_spec (U64.sub_spec (x := self.now) (y := self.started_at) hgev)
    rw [hsince, bind_ok]
    obtain ⟨secs, hsecs, -⟩ := Library.ok_of_spec (U64.div_spec (x := since) (y := 1000#u64) (by decide))
    rw [hsecs, bind_ok]
    split <;> exact ⟨_, rfl⟩
  · simp only [hge, ↓reduceIte, bind_ok]
    obtain ⟨secs, hsecs, -⟩ := Library.ok_of_spec (U64.div_spec (x := 0#u64) (y := 1000#u64) (by decide))
    rw [hsecs, bind_ok]
    split <;> exact ⟨_, rfl⟩

theorem message_ok {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) :
    ∃ send, Client.message asRef cl inst self kind = ok send := by
  unfold Client.message
  by_cases ht : self.known_tried
  · simp only [ht, ↓reduceIte, bind_ok, uncurry]
    obtain ⟨el', hel'⟩ := elapsed_ok asRef cl inst _
    rw [hel', bind_ok]
    cases kind with
    | Discover | Reboot _ | Renew _ _ | Rebind _ | Decline _ _ | Release _ _ =>
      simp only [bind_ok, uncurry]; exact ⟨_, rfl⟩
    | Select _ _ _ =>
      by_cases h1 : self.tries = 1#u64 <;> by_cases h2 : self.tries > 1#u64 <;> simp [h1, h2]
    | Inform _ =>
      by_cases hd : self.discover_sent <;> simp [hd]
  · cases hk : self.config.known_server with
    | none =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry]
      obtain ⟨el', hel'⟩ := elapsed_ok asRef cl inst _
      rw [hel', bind_ok]
      cases kind with
      | Discover | Reboot _ | Renew _ _ | Rebind _ | Decline _ _ | Release _ _ =>
        simp only [bind_ok, uncurry]; exact ⟨_, rfl⟩
      | Select _ _ _ =>
        by_cases h1 : self.tries = 1#u64 <;> by_cases h2 : self.tries > 1#u64 <;> simp [h1, h2]
      | Inform _ =>
        by_cases hd : self.discover_sent <;> simp [hd]
    | some s =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry]
      obtain ⟨el', hel'⟩ := elapsed_ok asRef cl inst _
      rw [hel', bind_ok]
      cases kind with
      | Discover | Reboot _ | Renew _ _ | Rebind _ | Decline _ _ | Release _ _ =>
        simp only [bind_ok, uncurry]; exact ⟨_, rfl⟩
      | Select _ _ _ =>
        by_cases h1 : self.tries = 1#u64 <;> by_cases h2 : self.tries > 1#u64 <;> simp [h1, h2]
      | Inform _ =>
        by_cases hd : self.discover_sent <;> simp [hd]

theorem emit_spec {B M V D W S : Type} {OFFERS OUT : Usize}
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
    refine ⟨send, q', hsend, ?_, hq'⟩
    unfold Client.emit
    rw [hsend, bind_ok]; dsimp only; rw [bind_ok]; exact hp
  | Select _ _ _ | Reboot _ | Renew _ _ | Rebind _ | Inform _ | Decline _ _ | Release _ _ =>
    obtain ⟨q', hp, hq'⟩ := push_spec asRef cl inst self xs hq (.Send send) hroom
    refine ⟨send, q', hsend, ?_, hq'⟩
    unfold Client.emit
    rw [hsend, bind_ok]; dsimp only; rw [bind_ok]; exact hp

/-- `Client.emit_selected` queues the message of `kind` with the 'xid' the client selected
for it (RFC 2131 Table 5: DHCPDECLINE and DHCPRELEASE). -/
theorem emit_selected_spec {B M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) (xid : U32) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val) :
    ∃ send q', Client.message asRef cl inst self kind = ok send ∧
      Client.emit_selected asRef cl inst self kind xid = ok { self with outputs := q' } ∧
      QueueProofs.Holds q' (xs ++ [.Send { send with xid := xid }]) := by
  obtain ⟨send, hsend⟩ := message_ok asRef cl inst self kind
  obtain ⟨q', hp, hq'⟩ := push_spec asRef cl inst self xs hq (.Send { send with xid := xid }) hroom
  refine ⟨send, q', hsend, ?_, hq'⟩
  unfold Client.emit_selected
  rw [hsend, bind_ok]
  exact hp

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
theorem begin_renewal_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (EInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E) (rebinding : Bool)
    (l : Lease B) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hl : self.lease = some l)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (ht2b : ∀ t, l.t2 = some t → t.val ≤ self.now.val + 2 ^ 61)
    (hexpb : ∀ t, l.expires = some t → t.val ≤ self.now.val + 2 ^ 61)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w) :
    ∃ self' send q' xid, ∃ selfMsg : Client B M V D W S OFFERS OUT,
      Client.begin_renewal asRef cl inst EInst self entropy rebinding = ok self' ∧
      self'.phase = (if rebinding then Phase.Rebinding else Phase.Renewing) ∧
      self'.config = self.config ∧
      self'.arenas = self.arenas ∧
      self'.xid = xid ∧
      self'.request_at = self.now ∧
      self'.lease = some l ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) ∧
      selfMsg.config = self.config ∧
      selfMsg.arenas = self.arenas ∧
      selfMsg.xid = xid ∧
      Client.message asRef cl inst selfMsg
        (if rebinding then Kind.Rebind l.configuration.address
         else Kind.Renew l.configuration.address l.server) = ok send ∧
      send.xid = xid ∧
      send.kind = SendType.Request ∧
      send.ciaddr = l.configuration.address ∧
      send.server_id = none ∧
      send.requested_ip = none ∧
      send.destination = (if rebinding then BROADCAST else l.server) ∧
      send.source = l.configuration.address := by
  unfold Client.begin_renewal
  simp only [hl, bind_ok, uncurry]
  suffices hbody : ∀ ks : Bool,
      ∃ self' send q' xid, ∃ selfMsg : Client B M V D W S OFFERS OUT,
        (do
          let i ← if ks then ok self.started_at else ok self.now
          let p ← if rebinding then ok Phase.Rebinding else ok Phase.Renewing
          let self1 ← Client.new_transaction asRef cl inst EInst
            { self with phase := p, started_at := i, lease := some l } entropy
          if rebinding then
            let self2 ← Client.emit asRef cl inst self1 (Kind.Rebind l.configuration.address)
            Client.schedule_renewal asRef cl inst self2 l.expires
          else
            let self2 ← Client.emit asRef cl inst self1 (Kind.Renew l.configuration.address l.server)
            Client.schedule_renewal asRef cl inst self2 l.t2) = ok self' ∧
        self'.phase = (if rebinding then Phase.Rebinding else Phase.Renewing) ∧
        self'.config = self.config ∧
        self'.arenas = self.arenas ∧
        self'.xid = xid ∧
        self'.request_at = self.now ∧
        self'.lease = some l ∧
        self'.outputs = q' ∧
        QueueProofs.Holds q' (xs ++ [.Send send]) ∧
        selfMsg.config = self.config ∧
        selfMsg.arenas = self.arenas ∧
        selfMsg.xid = xid ∧
        Client.message asRef cl inst selfMsg
          (if rebinding then Kind.Rebind l.configuration.address
           else Kind.Renew l.configuration.address l.server) = ok send ∧
        send.xid = xid ∧
        send.kind = SendType.Request ∧
        send.ciaddr = l.configuration.address ∧
        send.server_id = none ∧
        send.requested_ip = none ∧
        send.destination = (if rebinding then BROADCAST else l.server) ∧
        send.source = l.configuration.address by
    cases self.phase <;> simp only [bind_ok] <;> exact hbody _
  intro ks
  set st := if ks then self.started_at else self.now
  set ph := if rebinding then Phase.Rebinding else Phase.Renewing
  have hst : (if ks then ok self.started_at else ok self.now) = ok st := by
    cases ks <;> rfl
  have hph : (if rebinding then ok Phase.Rebinding else ok Phase.Renewing) = ok ph := by
    cases rebinding <;> rfl
  rw [hst, bind_ok, hph, bind_ok]
  obtain ⟨xid, ei', hnt, -, -⟩ := new_transaction_spec asRef cl inst EInst
    { self with phase := ph, started_at := st, lease := some l } entropy he w hw
  rw [hnt, bind_ok]
  let self1 : Client B M V D W S OFFERS OUT := {
    self with
      phase := ph, started_at := st, lease := some l,
      xid := xid, last_xid := some xid, entropy_index := ei',
      tries := 1#u64, request_at := self.now }
  cases rebinding with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨send, q', hmsg, hemit, hq'⟩ := emit_spec asRef cl inst self1 (Kind.Renew l.configuration.address l.server) xs hq hroom
    rw [hemit, bind_ok]
    have hfields : send.xid = xid ∧ send.kind = SendType.Request ∧ send.ciaddr = l.configuration.address ∧
        send.server_id = none ∧ send.requested_ip = none ∧ send.destination = l.server ∧
        send.source = l.configuration.address := by
      unfold Client.message at hmsg
      dsimp only [self1] at hmsg
      by_cases ht : self.known_tried
      · simp only [ht, ↓reduceIte, bind_ok, uncurry] at hmsg
        obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
        rw [hel, bind_ok, Result.ok.injEq] at hmsg
        rw [← hmsg]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases hk : self.config.known_server <;> (
          simp only [ht, hk, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry] at hmsg
          obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
          rw [hel, bind_ok, Result.ok.injEq] at hmsg
          rw [← hmsg]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    cases ht2 : l.t2 with
    | none =>
      rw [schedule_renewal_none_spec]
      exact ⟨_, send, q', xid, self1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hq', rfl, rfl, rfl,
        hmsg, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2.1,
        hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2⟩
    | some tg =>
      obtain ⟨t, hsr, -⟩ := schedule_renewal_some_spec asRef cl inst { self1 with outputs := q' } tg hn (ht2b tg ht2)
      rw [hsr]
      exact ⟨_, send, q', xid, self1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hq', rfl, rfl, rfl,
        hmsg, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2.1,
        hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨send, q', hmsg, hemit, hq'⟩ := emit_spec asRef cl inst self1 (Kind.Rebind l.configuration.address) xs hq hroom
    rw [hemit, bind_ok]
    have hfields : send.xid = xid ∧ send.kind = SendType.Request ∧ send.ciaddr = l.configuration.address ∧
        send.server_id = none ∧ send.requested_ip = none ∧ send.destination = BROADCAST ∧
        send.source = l.configuration.address := by
      unfold Client.message at hmsg
      dsimp only [self1] at hmsg
      by_cases ht : self.known_tried
      · simp only [ht, ↓reduceIte, bind_ok, uncurry] at hmsg
        obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
        rw [hel, bind_ok, Result.ok.injEq] at hmsg
        rw [← hmsg]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · cases hk : self.config.known_server <;> (
          simp only [ht, hk, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry] at hmsg
          obtain ⟨el, hel⟩ := elapsed_ok asRef cl inst _
          rw [hel, bind_ok, Result.ok.injEq] at hmsg
          rw [← hmsg]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    cases hex : l.expires with
    | none =>
      rw [schedule_renewal_none_spec]
      exact ⟨_, send, q', xid, self1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hq', rfl, rfl, rfl,
        hmsg, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2.1,
        hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2⟩
    | some tg =>
      obtain ⟨t, hsr, -⟩ := schedule_renewal_some_spec asRef cl inst { self1 with outputs := q' } tg hn (hexpb tg hex)
      rw [hsr]
      exact ⟨_, send, q', xid, self1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hq', rfl, rfl, rfl,
        hmsg, hfields.1, hfields.2.1, hfields.2.2.1, hfields.2.2.2.1, hfields.2.2.2.2.1,
        hfields.2.2.2.2.2.1, hfields.2.2.2.2.2.2⟩

/-- `Client.fire` in `Bound` at T1 (before T2 and expiry) transitions to `Renewing`,
unicasts a `DHCPREQUEST` to `l.server`, preserves `ClientRefines`, and satisfies
`Dhcp.ClientStep.renew`, `Dhcp.ClientTimersMust`, `Dhcp.ClientSendMust`, and
`Dhcp.ClientDestOk` on the engine's actual emitted `send`. -/
theorem fire_renew_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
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
    (s : Dhcp.ClientState) (href : ClientRefines inst self s) :
    ∃ self' send q' s',
      Client.fire asRef cl inst EInst self entropy = ok (true, self') ∧
      ClientRefines inst self' s' ∧
      self'.phase = Phase.Renewing ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) ∧
      send.destination = l.server ∧
      send.ciaddr = l.configuration.address ∧
      Dhcp.ClientStep s (.timeT1 self.now.val) s'
        [(.requestRenewing (leaseOf l).addr (leaseOf l).server,
          DhcpEngineSend.sendToMessage self.config vals.val send)] ∧
      Dhcp.ClientTimersMust s (.timeT1 self.now.val) s' ∧
      Dhcp.ClientSendMust (ofU8 self.config.htype) (ofBytes (DhcpEngineSend.hwOf self.config))
        (.requestRenewing (leaseOf l).addr (leaseOf l).server)
        (DhcpEngineSend.sendToMessage self.config vals.val send) ∧
      Dhcp.ClientDestOk (.requestRenewing (leaseOf l).addr (leaseOf l).server)
        (self.config.known_server.map ofU32)
        (DhcpEngineSend.sendToDest send) := by
  have ht := timer_renew_spec asRef cl inst self l t1 hp hl hc hnotexp ht1 hdue
  have hself : { self with lease := some l } = self := by cases self; cases hl; rfl
  unfold Client.fire
  simp only [ht, bind_ok, uncurry, hl, hself]
  obtain ⟨self', send, q', xid, selfMsg, hbr, hp', hcfg', hprl', hx', -, hl', ho', hq',
      hcfgM, hprlM, -, hmsg, hsxid, -, hci, -, -, hdst, -⟩ :=
    begin_renewal_spec asRef cl inst EInst self entropy false l xs hq hroom
      hl hn he ht2b hexpb w hw
  rw [hbr, bind_ok]
  have hsph : s.phase = .bound := by rw [href.1, hp]; rfl
  have hslease : s.lease = some (leaseOf l) := by rw [href.2.2.2.2.2.1, hl]; rfl
  let m : Dhcp.Message := DhcpEngineSend.sendToMessage self.config vals.val send
  let s' : Dhcp.ClientState :=
    { s with phase := .renewing, xid := m.xid, sentAt := self.now.val,
             processStartedAt := self.now.val }
  have hmust := DhcpEngineSend.message_client_send_must asRef cl inst selfMsg
    (.Renew l.configuration.address l.server) m send vals.val
    (fun _ _ _ hc => by cases hc) hmsg
  rw [hcfgM] at hmust
  have hdest := DhcpEngineSend.message_client_dest_ok asRef cl inst selfMsg
    (.Renew l.configuration.address l.server) m send
    (by rw [hcfgM]; exact hknown)
    (fun _ _ h => by rcases h with h | h <;> cases h; exact hsrv) hmsg
  rw [hcfgM] at hdest
  have href' : ClientRefines inst self' s' := by
    refine ⟨by rw [hp']; rfl, by rw [hcfg']; exact href.2.1, by rw [hcfg']; exact href.2.2.1,
      by rw [hcfg', hprl']; exact href.2.2.2.1, ?_, by rw [hl']; exact hslease, fun h => by rw [hp'] at h; cases h⟩
    change m.xid = ofU32 self'.xid
    rw [hx', ← hsxid]; rfl
  refine ⟨self', send, q', s', rfl, href', hp', ho', hq', hdst, hci,
    Dhcp.ClientStep.renew s (leaseOf l) self.now.val m hsph hslease, ?_, hmust, hdest⟩
  constructor
  · intro _ _ _ _ _ _ _ h; cases h
  · intro _ _ h _ _ _ _; rw [hsph] at h; cases h

/-- `Client.fire` in `Renewing` at T2 (before expiry) transitions to `Rebinding`,
broadcasts a `DHCPREQUEST` to `BROADCAST`, preserves `ClientRefines`, and satisfies
`Dhcp.ClientStep.rebind`, `Dhcp.ClientTimersMust`, `Dhcp.ClientSendMust`, and
`Dhcp.ClientDestOk` on the engine's actual emitted `send`. -/
theorem fire_rebind_spec {B E M V D W S : Type} {OFFERS OUT : Usize}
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
    (s : Dhcp.ClientState) (href : ClientRefines inst self s) :
    ∃ self' send q' s',
      Client.fire asRef cl inst EInst self entropy = ok (true, self') ∧
      ClientRefines inst self' s' ∧
      self'.phase = Phase.Rebinding ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) ∧
      send.destination = BROADCAST ∧
      send.ciaddr = l.configuration.address ∧
      Dhcp.ClientStep s (.timeT2 self.now.val) s'
        [(.requestRebinding (leaseOf l).addr,
          DhcpEngineSend.sendToMessage self.config vals.val send)] ∧
      Dhcp.ClientTimersMust s (.timeT2 self.now.val) s' ∧
      Dhcp.ClientSendMust (ofU8 self.config.htype) (ofBytes (DhcpEngineSend.hwOf self.config))
        (.requestRebinding (leaseOf l).addr)
        (DhcpEngineSend.sendToMessage self.config vals.val send) ∧
      Dhcp.ClientDestOk (.requestRebinding (leaseOf l).addr)
        (self.config.known_server.map ofU32)
        (DhcpEngineSend.sendToDest send) := by
  have ht := timer_rebind_spec asRef cl inst self l t2 hp hl hc hnotexp ht2 hdue
  have hself : { self with lease := some l } = self := by cases self; cases hl; rfl
  unfold Client.fire
  simp only [ht, bind_ok, uncurry, hl, hself]
  obtain ⟨self', send, q', xid, selfMsg, hbr, hp', hcfg', hprl', hx', -, hl', ho', hq',
      hcfgM, hprlM, -, hmsg, hsxid, -, hci, -, -, hdst, -⟩ :=
    begin_renewal_spec asRef cl inst EInst self entropy true l xs hq hroom
      hl hn he ht2b hexpb w hw
  rw [hbr, bind_ok]
  have hsph : s.phase = .renewing := by rw [href.1, hp]; rfl
  have hslease : s.lease = some (leaseOf l) := by rw [href.2.2.2.2.2.1, hl]; rfl
  let m : Dhcp.Message := DhcpEngineSend.sendToMessage self.config vals.val send
  let s' : Dhcp.ClientState :=
    { s with phase := .rebinding, xid := m.xid, sentAt := self.now.val }
  have hmust := DhcpEngineSend.message_client_send_must asRef cl inst selfMsg
    (.Rebind l.configuration.address) m send vals.val
    (fun _ _ _ hc => by cases hc) hmsg
  rw [hcfgM] at hmust
  have hdest := DhcpEngineSend.message_client_dest_ok asRef cl inst selfMsg
    (.Rebind l.configuration.address) m send
    (by rw [hcfgM]; exact hknown)
    (fun _ _ h => by rcases h with h | h <;> cases h) hmsg
  rw [hcfgM] at hdest
  have href' : ClientRefines inst self' s' := by
    refine ⟨by rw [hp']; rfl, by rw [hcfg']; exact href.2.1, by rw [hcfg']; exact href.2.2.1,
      by rw [hcfg', hprl']; exact href.2.2.2.1, ?_, by rw [hl']; exact hslease, fun h => by rw [hp'] at h; cases h⟩
    change m.xid = ofU32 self'.xid
    rw [hx', ← hsxid]; rfl
  refine ⟨self', send, q', s', rfl, href', hp', ho', hq', hdst, hci,
    Dhcp.ClientStep.rebind s (leaseOf l) self.now.val m hsph hslease
      ⟨t2.val, by simp [leaseOf, ht2], hdue⟩, ?_, hmust, hdest⟩
  constructor
  · intro _ _ h _ _ _ _; rw [hsph] at h; cases h
  · intro _ _ _ _ _ _ _ h; cases h


end DhcpEngineClient
