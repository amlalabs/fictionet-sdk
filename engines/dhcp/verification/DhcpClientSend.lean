import DhcpClientExpiry

/-! # Sends: the message, its destination, and the timers they set

`message_spec`: the translated `message` is the spec's `clientMessage` and
`clientDestination` for every one of the eight send kinds (RFC 2131
sections 3.1, 3.2, 4.1, 4.4, Tables 4 and 5). `emit_spec`: `emit` is
`emitClient`. `new_transaction_spec`, `schedule_retry_spec` and
`schedule_renewal_spec`: `newTransaction`, `scheduleRetry` (the
recommended backoff of RFC 2131 section 4.1) and `scheduleRenewal`
(section 4.4.5). Each is stated for every state `Related` to a spec
state. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-! ## Numbers -/

theorem w32_toNat (x : U32) : (w32 x).toNat = x.val := by
  simp only [w32]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem w32_eq_iff (x y : U32) : w32 x = w32 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg UInt32.toNat h
    rw [w32_toNat, w32_toNat] at this
    exact UScalar.eq_of_val_eq this
  · rintro rfl
    rfl

theorem w32_broadcast : w32 BROADCAST = 0xffffffff := by
  show UInt32.ofNat BROADCAST.val = _
  rw [broadcast_val]
  rfl

theorem w32_zero : w32 0#u32 = 0 := rfl

theorem w16_zero : w16 0#u16 = 0 := rfl

theorem w32_is_broadcast (x : U32) : (w32 x == 0xffffffff) = decide (x = BROADCAST) := by
  rw [← w32_broadcast]
  by_cases h : x = BROADCAST
  · simp [h]
  · have : w32 x ≠ w32 BROADCAST := fun e => h ((w32_eq_iff _ _).mp e)
    simp [h, this]

theorem w32_succ (x : U32) : w32 (core.num.U32.wrapping_add x 1#u32) = w32 x + 1 := by
  apply UInt32.toNat_inj.mp
  rw [w32_toNat, UInt32.toNat_add, w32_toNat]
  have hs : U32.size = 4294967296 := by simp [U32.size, U32.numBits]
  simp [core.num.U32.wrapping_add, hs]

/-- `elapsedSeconds`, from the two clock readings. -/
def elapsedOf (now startedAt : Nat) : UInt16 :=
  let seconds := (now - startedAt) / 1000
  if seconds ≤ 65535 then UInt16.ofNat seconds else 0

theorem elapsedSeconds_eq (a : DhcpEngineSpec.ClientState) :
    DhcpEngineSpec.elapsedSeconds a = elapsedOf a.now a.startedAt := rfl

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

theorem elapsed_spec (s : Client B OFFERS OUT) :
    ∃ x, Client.elapsed inst cl s = ok x ∧ w16 x = elapsedOf s.now.val s.started_at.val := by
  unfold Client.elapsed elapsedOf
  by_cases hge : s.started_at.val ≤ s.now.val
  · have hge' : s.now >= s.started_at := (UScalar.le_equiv _ _).mpr hge
    obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (U64.sub_spec (x := s.now) (y := s.started_at) hge)
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (U64.div_spec d (y := 1000#u64) (by simp))
    simp only [hge', ↓reduceIte, hd, bind_ok, hq]
    have hq' : q.val = (s.now.val - s.started_at.val) / 1000 := by rw [hqv, hdv]; rfl
    by_cases hs : q.val ≤ 65535
    · have : q <= 65535#u64 := (UScalar.le_equiv _ _).mpr hs
      refine ⟨UScalar.cast .U16 q, by simp only [this, ↓reduceIte], ?_⟩
      simp only [← hq', hs, ↓reduceIte, w16, UScalar.cast_val_eq]
      congr 1
      exact Nat.mod_eq_of_lt (by simp; omega)
    · have : ¬ q <= 65535#u64 := fun h => hs ((UScalar.le_equiv _ _).mp h)
      refine ⟨0#u16, by simp only [this, ↓reduceIte], ?_⟩
      simp only [← hq', hs, ↓reduceIte]
      rfl
  · have hge' : ¬ s.now >= s.started_at := fun h => hge ((UScalar.le_equiv _ _).mp h)
    have hz : s.now.val - s.started_at.val = 0 := by omega
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (U64.div_spec 0#u64 (y := 1000#u64) (by simp))
    have hq0 : q.val = 0 := by rw [hqv]; rfl
    have hle : q <= 65535#u64 := (UScalar.le_equiv _ _).mpr (by rw [hq0]; decide)
    refine ⟨UScalar.cast .U16 q, ?_, ?_⟩
    · simp only [hge', ↓reduceIte, bind_ok, hq, hle]
    · simp only [hz, w16, UScalar.cast_val_eq, hq0]
      rfl

theorem elapsed_config (s : Client B OFFERS OUT) (cfg : ClientConfig) :
    Client.elapsed inst cl { s with config := cfg } = Client.elapsed inst cl s := rfl

/-- The base 'broadcast' bit: set when the client cannot take unicast
before it is configured, or has no hardware address (RFC 2131 section 4.1). -/
theorem base_broadcast {cfg : ClientConfig} (hc : Corresponds OFFERS OUT cfg c) :
    (!c.canReceiveUnconfiguredUnicast || c.hwAddr.isEmpty) =
      (decide (¬ cfg.can_receive_unconfigured_unicast = true) ||
        decide (alloc.vec.Vec.len cfg.hw_addr = 0#usize)) := by
  rw [hc.unicast, hc.hwAddr]
  have : (octs cfg.hw_addr).isEmpty = decide (alloc.vec.Vec.len cfg.hw_addr = 0#usize) := by
    have e : (alloc.vec.Vec.len cfg.hw_addr = 0#usize) ↔ cfg.hw_addr.val.length = 0 := by
      rw [UScalar.eq_equiv]
      simp
    by_cases h0 : cfg.hw_addr.val.length = 0
    · simp [octs, List.length_eq_zero_iff.mp h0]
      rfl
    · have : ¬ (alloc.vec.Vec.len cfg.hw_addr = 0#usize) := fun x => h0 (e.mp x)
      simp only [this, decide_false, octs, List.isEmpty_map]
      simpa [List.isEmpty_iff, List.length_eq_zero_iff] using h0
  rw [this]
  cases cfg.can_receive_unconfigured_unicast <;> rfl

end Client

/-- A translated send kind stands for a spec send kind: the values the
Rust passes are the ones the spec reads from the offer or the lease. -/
def KindRel : Kind → DhcpEngineSpec.ClientSend → Prop
  | .Discover, .discover => True
  | .Select xid server address, .select o =>
      o.xid = w32 xid ∧ o.serverId = some (w32 server) ∧ o.yiaddr = w32 address
  | .Reboot a, .reboot b => b = w32 a
  | .Renew a srv, .renew l => l.configuration.address = w32 a ∧ l.server = w32 srv
  | .Rebind a, .rebind l => l.configuration.address = w32 a
  | .Inform a, .inform b => b = w32 a
  | .Decline a srv, .decline l => l.configuration.address = w32 a ∧ l.server = w32 srv
  | .Release a srv, .release l => l.configuration.address = w32 a ∧ l.server = w32 srv
  | _, _ => False

/-- `s'` keeps the collected offers, the chosen offer and the count
`release_ahead` of `s`. -/
structure Keeps {B : Type} {OFFERS OUT : Usize} (s s' : Client B OFFERS OUT) : Prop where
  chosen : s'.chosen = s.chosen
  offers : s'.offers = s.offers
  count : s'.offer_count = s.offer_count
  ahead : s'.release_ahead = s.release_ahead

theorem Keeps.refl {B : Type} {OFFERS OUT : Usize} (s : Client B OFFERS OUT) : Keeps s s :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {B : Type} {OFFERS OUT : Usize} {s1 s2 s3 : Client B OFFERS OUT}
    (h1 : Keeps s1 s2) (h2 : Keeps s2 s3) : Keeps s1 s3 :=
  ⟨h2.chosen.trans h1.chosen, h2.offers.trans h1.offers, h2.count.trans h1.count,
    h2.ahead.trans h1.ahead⟩

theorem Keeps.frame {B : Type} {OFFERS OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
    {c : DhcpEngineSpec.ClientConfig} {s s' : Client B OFFERS OUT} (h : Keeps s s') :
    Frame msg c s s' :=
  Frame.of_eq h.ahead h.offers (Or.inl h.chosen)

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig} {E : Type} {einst : Entropy E} {e : E}
  {r : DhcpEngineSpec.Entropy}

set_option maxHeartbeats 1000000 in
/-- `clientMessage` and `clientDestination`, for every send kind. -/
theorem message_spec {s : Client B OFFERS OUT} {xs : List (Output B)}
    (hc : Corresponds OFFERS OUT s.config c)
    (hf : s.prl_filtered.map octs = c.prl.map withoutLeaseCodes)
    {k : Kind} {ks : DhcpEngineSpec.ClientSend} (hk : KindRel k ks) :
    ∃ snd, Client.message inst cl s k = ok snd ∧
      send s.config s.prl_filtered snd =
        ⟨DhcpEngineSpec.clientMessage c (view msg s xs) ks,
          DhcpEngineSpec.clientDestination c (view msg s xs) ks⟩ := by
  obtain ⟨t, ht, htv⟩ := elapsed_spec (inst := inst) (cl := cl) s
  have hel : DhcpEngineSpec.elapsedSeconds (view msg s xs) = w16 t := by
    rw [elapsedSeconds_eq, htv]
    rfl
  have hb := base_broadcast hc
  have hfil : c.prl.map (fun ps => ps.filter (fun p => p != 51 && p != 58 && p != 59)) =
      s.prl_filtered.map octs := by rw [hf]; rfl
  have hfil' : s.prl_filtered.map octs =
      s.config.prl.map ((fun ps => ps.filter (fun p => p != 51 && p != 58 && p != 59)) ∘ octs) := by
    rw [← Option.map_map, ← hc.prl, hfil]
  have v1 : (view msg s xs).xid = w32 s.xid := rfl
  have v2 : (view msg s xs).tries = s.tries.val := rfl
  have v3 : (view msg s xs).knownTried = s.known_tried := rfl
  have v4 : (view msg s xs).discoverSecs = w16 s.discover_secs := rfl
  have v5 : (view msg s xs).discoverDestination = w32 s.discover_destination := rfl
  have v6 : (view msg s xs).discoverSent = s.discover_sent := rfl
  have ht1 : (s.tries = 1#u64) ↔ s.tries.val = 1 := by rw [UScalar.eq_equiv]; rfl
  have ht2 : (s.tries > 1#u64) ↔ 1 < s.tries.val := UScalar.lt_equiv _ _
  unfold Client.message
  simp only [elapsed_config, ht, bind_ok]
  simp only [← hb]
  cases k <;> cases ks <;> simp only [KindRel] at hk
  all_goals
    cases hkt : s.known_tried <;> cases hks : s.config.known_server <;>
    by_cases htr : s.tries.val = 1 <;> by_cases htg : 1 < s.tries.val <;>
    cases hds : s.discover_sent <;>
    simp [hkt, hks, ht1, ht2, htr, htg, hds, send, DhcpEngineSpec.clientMessage, DhcpEngineSpec.clientDestination,
      v1, v2, v3, v4, v5, v6,
      hc.htype, hc.hwAddr, hc.clientId, hc.prl, hc.vendorClass, hc.requestedIp,
      hc.requestedLease, hc.knownServer, hc.maximumSize, hel, hfil', hk, diagnostic,
      sendType, w32_is_broadcast, w32_broadcast, w32_zero, w16_zero]

/-- `emitClient`: the send is appended, and a DISCOVER is remembered. -/
theorem emit_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hroom : a.outputs.length < c.outputCapacity)
    {k : Kind} {ks : DhcpEngineSpec.ClientSend} (hk : KindRel k ks) :
    ∃ s', Client.emit inst cl s k = ok s' ∧
      Related msg c s' (DhcpEngineSpec.emitClient c a ks) ∧ Keeps s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  have hlen : xs.length < OUT.val := by
    simpa [view, h.fixed.config.outputCapacity] using hroom
  obtain ⟨snd, hm, hsv⟩ := message_spec (inst := inst) (cl := cl) (msg := msg) (xs := xs)
    h.fixed.config h.fixed.filtered hk
  cases k <;> cases ks <;> simp only [KindRel] at hk
  case Discover.discover =>
    obtain ⟨q, hpush, hq'⟩ := push_spec (inst := inst) (cl := cl)
      { s with discover_sent := true } xs hq hlen (Output.Send snd)
    refine ⟨{ s with discover_sent := true, outputs := q }, ?_, ⟨h.fixed, h.rows, _, hq', ?_⟩,
      ⟨rfl, rfl, rfl, rfl⟩⟩
    · simp only [Client.emit, hm, bind_ok]
      exact hpush
    · simp only [view, output, hsv, DhcpEngineSpec.emitClient, List.map_append, List.map_cons,
        List.map_nil, offers]
      simp
  all_goals
    obtain ⟨q, hpush, hq'⟩ := push_spec (inst := inst) (cl := cl) s xs hq hlen (Output.Send snd)
    refine ⟨{ s with outputs := q }, ?_, ⟨h.fixed, h.rows, _, hq', ?_⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
    · simp only [Client.emit, hm, bind_ok]
      exact hpush
    · simp only [view, output, hsv, DhcpEngineSpec.emitClient, List.map_append, List.map_cons,
        List.map_nil, offers]
      simp

/-- `s'` is `s` with a new transaction: only the identifiers, the entropy
index, the try count and the request time differ. -/
def Fresh (s s' : Client B OFFERS OUT) : Prop :=
  ∃ x lx i ra, s' = { s with xid := x, last_xid := lx, entropy_index := i, tries := 1#u64, request_at := ra }

theorem Fresh.keeps {s s' : Client B OFFERS OUT} (h : Fresh s s') : Keeps s s' := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `newTransaction`: a fresh identifier, from the entropy source or the
previous one plus one (RFC 2131 section 4.1). -/
theorem new_transaction_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a) :
    ∃ s', Client.new_transaction inst cl einst s e = ok s' ∧
      Related msg c s' (DhcpEngineSpec.newTransaction c r a) ∧ Fresh s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨-, hidx, -⟩ := within_view hw
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.entropy_index) (y := 1#u64)
    (by unfold limit at hidx; scalar_tac))
  have hpol := h.fixed.config.transactionIdentifiers
  obtain ⟨x, hx, hxv⟩ := he.word s.entropy_index
  unfold Client.new_transaction Client.transaction_sequence
  cases hp : s.config.transaction_identifiers
  case Sequential =>
    cases hl : s.last_xid with
    | none =>
      refine ⟨{ s with xid := x, last_xid := some x, entropy_index := i, tries := 1#u64, request_at := s.now }, by simp [hx, hi], ⟨h.fixed, h.rows,
        xs, hq, ?_⟩, _, _, _, _, rfl⟩
      simp [view, DhcpEngineSpec.newTransaction, hpol, hp, policy, hl, hxv, hiv, offers]
    | some p =>
      refine ⟨{ s with xid := core.num.U32.wrapping_add p 1#u32, last_xid := some (core.num.U32.wrapping_add p 1#u32), entropy_index := i, tries := 1#u64, request_at := s.now }, by simp [hi, lift], ⟨h.fixed, h.rows,
        xs, hq, ?_⟩, _, _, _, _, rfl⟩
      simp [view, DhcpEngineSpec.newTransaction, hpol, hp, policy, hl, hiv, w32_succ, offers]
  all_goals
    refine ⟨{ s with xid := x, last_xid := some x, entropy_index := i, tries := 1#u64, request_at := s.now }, by simp [hx, hi], ⟨h.fixed, h.rows,
      xs, hq, ?_⟩, _, _, _, _, rfl⟩
    simp [view, DhcpEngineSpec.newTransaction, hpol, hp, policy, hxv, hiv, offers]

theorem retry_center_spec (x : U64) :
    ∃ y, retry_center x = ok y ∧ y.val = DhcpEngineSpec.retryCenter x.val := by
  unfold retry_center
  split
  all_goals first
    | exact ⟨_, rfl, rfl⟩
    | (refine ⟨_, rfl, ?_⟩
       rename_i h0 h1 h2 h3
       have : 4 ≤ x.val := by
         by_contra hlt
         have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
         rcases this with e | e | e | e
         · exact h0 (UScalar.eq_of_val_eq e)
         · exact h1 (UScalar.eq_of_val_eq e)
         · exact h2 (UScalar.eq_of_val_eq e)
         · exact h3 (UScalar.eq_of_val_eq e)
       simp [DhcpEngineSpec.retryCenter, show ¬ x.val < 4 by omega])

/-- `scheduleRetry`: the recommended backoff, 4, 8, 16, 32 and then 64
seconds with a second of uniform jitter either way (RFC 2131 section 4.1). -/
theorem schedule_retry_spec (he : EntropyRel einst e r) {s : Client B OFFERS OUT}
    {a : DhcpEngineSpec.ClientState} (h : Related msg c s a) (hw : Within a) :
    ∃ s', Client.schedule_retry inst cl einst s e = ok s' ∧
      Related msg c s' (DhcpEngineSpec.scheduleRetry c r a) ∧ s'.outputs = s.outputs ∧
        Keeps s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨hnow, hidx, -⟩ := within_view hw
  unfold limit at hnow hidx
  obtain ⟨at', hat, hatv⟩ : ∃ y, (if s.tries = 0#u64 then ok 0#u64 else s.tries - 1#u64) = ok y ∧
      y.val = s.tries.val - 1 := by
    by_cases h0 : s.tries.val = 0
    · have : s.tries = 0#u64 := UScalar.eq_of_val_eq h0
      exact ⟨0#u64, by simp [this], by simp [h0]⟩
    · have : ¬ s.tries = 0#u64 := fun e => h0 (by rw [e]; rfl)
      obtain ⟨y, hy, hyv, -⟩ := ok_of_spec (U64.sub_spec (x := s.tries) (y := 1#u64)
        (by simp; omega))
      exact ⟨y, by simp [this, hy], by rw [hyv]; rfl⟩
  obtain ⟨j, hj, hjv⟩ := draw_spec he s.entropy_index 2000#u64
  have hjle : j.val ≤ 2000 := by
    have := (r.bounded s.entropy_index.val (2000#u64).val).isLt
    simp at this
    omega
  obtain ⟨cen, hcen, hcenv⟩ := retry_center_spec at'
  have hcb : 4000 ≤ cen.val ∧ cen.val ≤ 64000 := by
    rw [hcenv]
    unfold DhcpEngineSpec.retryCenter
    split
    · rename_i hlt
      have : at'.val = 0 ∨ at'.val = 1 ∨ at'.val = 2 ∨ at'.val = 3 := by omega
      rcases this with e | e | e | e <;> simp [e]
    · omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.add_spec (x := s.now) (y := cen) (by scalar_tac))
  obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec (U64.sub_spec (x := i1) (y := 1000#u64)
    (by simp; omega))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.add_spec (x := i2) (y := j) (by scalar_tac))
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (U64.add_spec (x := s.entropy_index) (y := 1#u64)
    (by scalar_tac))
  refine ⟨{ s with next_at := some i3, entropy_index := i4 }, ?_,
    ⟨h.fixed, h.rows, xs, hq, ?_⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
  · unfold Client.schedule_retry
    simp only [hat, hj, hcen, hi1, hi2, hi3, hi4, bind_ok]
  · have hn : i3.val = s.now.val + (DhcpEngineSpec.retryCenter (s.tries.val - 1) - 1000 +
        (r.bounded s.entropy_index.val (2000#u64).val).val) := by
      rw [hi3v, hi2v, hi1v, ← hjv, ← hatv, ← hcenv]
      have : (1000#u64).val = 1000 := rfl
      omega
    have hidx' : i4.val = s.entropy_index.val + 1 := by rw [hi4v]; rfl
    show _ = ({ view msg s xs with nextAt := some i3.val, entropyIndex := i4.val } :
      DhcpEngineSpec.ClientState)
    simp only [DhcpEngineSpec.scheduleRetry, h.fixed.config.retry, DhcpEngineSpec.recommendedBackoff_eq,
      hn, hidx']
    rfl

/-- `scheduleRenewal`: retry halfway to the target, at least a minute later
(RFC 2131 section 4.4.5). -/
theorem schedule_renewal_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hw : Within a) (target : Option U64) :
    ∃ s', Client.schedule_renewal inst cl s target = ok s' ∧
      Related msg c s' (DhcpEngineSpec.scheduleRenewal a (target.map (·.val))) ∧
      s'.outputs = s.outputs ∧ Keeps s s' := by
  obtain ⟨xs, hq, rfl⟩ := h.queue
  obtain ⟨hnow, -, -⟩ := within_view hw
  unfold limit at hnow
  unfold Client.schedule_renewal
  cases target with
  | none =>
    refine ⟨_, rfl, ⟨h.fixed, h.rows, xs, hq, ?_⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
    simp [view, DhcpEngineSpec.scheduleRenewal, offers]
  | some t =>
    obtain ⟨hf, hh, hhv⟩ : ∃ half, (if t >= s.now then (do let i ← t - s.now; i / 2#u64)
        else ok 0#u64) = ok half ∧ half.val = (t.val - s.now.val) / 2 := by
      by_cases hge : s.now.val ≤ t.val
      · have hge' : t >= s.now := (UScalar.le_equiv _ _).mpr hge
        obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (U64.sub_spec (x := t) (y := s.now) hge)
        obtain ⟨q, hq2, hqv⟩ := ok_of_spec (U64.div_spec d (y := 2#u64) (by simp))
        exact ⟨q, by simp [hge', hd, hq2], by rw [hqv, hdv]; rfl⟩
      · have hge' : ¬ t >= s.now := fun e => hge ((UScalar.le_equiv _ _).mp e)
        exact ⟨0#u64, by simp [hge'], by simp; omega⟩
    have hhb : hf.val ≤ U64.max / 2 := by rw [hhv]; scalar_tac
    obtain ⟨w, hw', hwv⟩ : ∃ w, (if hf >= 60000#u64 then ok hf else ok 60000#u64) = ok w ∧
        w.val = max hf.val 60000 := by
      by_cases hge : 60000 ≤ hf.val
      · have : hf >= 60000#u64 := (UScalar.le_equiv _ _).mpr hge
        exact ⟨hf, by simp [this], by simp; omega⟩
      · have : ¬ hf >= 60000#u64 := fun e => hge ((UScalar.le_equiv _ _).mp e)
        exact ⟨60000#u64, by simp [this], by simp; omega⟩
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.now) (y := w) (by scalar_tac))
    refine ⟨{ s with next_at := some i }, by simp only [hh, hw', hi, bind_ok], ⟨h.fixed, h.rows,
      xs, hq, ?_⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
    simp [view, DhcpEngineSpec.scheduleRenewal, offers, hiv, hwv, hhv]

end Client

end DhcpClient

#print axioms DhcpClient.message_spec
#print axioms DhcpClient.emit_spec
#print axioms DhcpClient.new_transaction_spec
#print axioms DhcpClient.schedule_retry_spec
#print axioms DhcpClient.schedule_renewal_spec
