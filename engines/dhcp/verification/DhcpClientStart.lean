import DhcpClientFallback
import DhcpValues
import DhcpDecode

/-! # The constructor starts in the spec's start state

`new_starts` is `Machines.Starts` for the client, over the translated
`Client.new` and stated over every Rust configuration: the constructor
returns; a client it makes stands for the spec's start state `{}` of a
spec configuration the Rust one is (`Configures`, built by `specConfig`),
and that configuration is sound (`ClientConfig.Sound`, which
`ClientRun.nil` needs); and it refuses exactly the configurations that
are no `Supported` spec configuration: a keepalive interval under two
hours (no spec host context has one), not sound, a collection time past
the clock bound `LIMIT` (2^62 milliseconds), or more explicit defaults
than a `usize` count holds with the catalog's eight rows. The last two
are machine limits. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

theorem limit_eq : LIMIT = ok 4611686018427387904#u64 := by
  unfold LIMIT
  rfl

theorem broadcast_val : BROADCAST.val = 4294967295 := by
  unfold BROADCAST
  rfl

theorem w8_injective_len (v : alloc.vec.Vec U8) : (octs v).length = v.val.length := by
  simp [octs]


/-- The octets `without_lease_codes` keeps, as the spec's filter. -/
theorem keep_w8 (x : U8) :
    (w8 x != 51 && w8 x != 58 && w8 x != 59) = (x != 51#u8 && x != 58#u8 && x != 59#u8) := by
  have h1 : w8 x = 51 ↔ x = 51#u8 := w8_lit x 51
  have h2 : w8 x = 58 ↔ x = 58#u8 := w8_lit x 58
  have h3 : w8 x = 59 ↔ x = 59#u8 := w8_lit x 59
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, h1, h2, h3]

theorem slice_len (s : Slice U8) : (Slice.len s).val = s.val.length := by simp

/-- The loop of `without_lease_codes` keeps every octet of the rest of
the list but 51, 58 and 59. -/
theorem without_loop_spec (prl : Slice U8) :
    ∀ (k : Nat) (kept : alloc.vec.Vec U8) (i : Usize),
      prl.val.length - i.val ≤ k → kept.val.length ≤ i.val →
      ∃ v, without_lease_codes_loop prl kept i = ok v ∧
        v.val.map w8 = kept.val.map w8 ++ withoutLeaseCodes ((prl.val.drop i.val).map w8) := by
  intro k
  induction k with
  | zero =>
    intro kept i hk _
    have hge : ¬ i < Slice.len prl := by
      rw [UScalar.lt_equiv, slice_len]
      omega
    refine ⟨kept, ?_, ?_⟩
    · rw [without_lease_codes_loop]
      simp only [hge, ↓reduceIte]
    · have : prl.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [this, withoutLeaseCodes]
  | succ k ih =>
    intro kept i hk hkept
    have hp := prl.property
    by_cases hi : i.val < prl.val.length
    · have hlt : i < Slice.len prl := by
        rw [UScalar.lt_equiv, slice_len]
        exact hi
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec prl i hi)
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hdrop : prl.val.drop i.val = x :: prl.val.drop i2.val := by
        rw [List.drop_eq_getElem_cons hi, ← hxv, hi2']
      by_cases hkeep : (x != 51#u8 && x != 58#u8 && x != 59#u8) = true
      · obtain ⟨kept1, hpush, hpv⟩ := ok_of_spec
          (alloc.vec.Vec.push_spec kept x (by scalar_tac))
        obtain ⟨v, hv, hvv⟩ := ih kept1 i2 (by scalar_tac)
          (by simp only [hpv, List.length_append, List.length_singleton]; scalar_tac)
        refine ⟨v, ?_, ?_⟩
        · rw [without_lease_codes_loop]
          simp only [hlt, ↓reduceIte, hx, bind_ok]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hkeep)]
          simp only [hpush, bind_ok, hi2]
          exact hv
        · rw [hvv, hpv, hdrop]
          simp [withoutLeaseCodes, keep_w8, hkeep]
      · obtain ⟨v, hv, hvv⟩ := ih kept i2 (by scalar_tac) (by scalar_tac)
        refine ⟨v, ?_, ?_⟩
        · rw [without_lease_codes_loop]
          simp only [hlt, ↓reduceIte, hx, bind_ok]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hkeep)]
          simp only [bind_ok, hi2]
          exact hv
        · rw [hvv, hdrop]
          have hkeep' : (x != 51#u8 && x != 58#u8 && x != 59#u8) = false := by
            cases h : (x != 51#u8 && x != 58#u8 && x != 59#u8) with
            | true => exact absurd h hkeep
            | false => rfl
          simp [withoutLeaseCodes, keep_w8, hkeep']
    · have hge : ¬ i < Slice.len prl := by
        rw [UScalar.lt_equiv, slice_len]
        omega
      refine ⟨kept, ?_, ?_⟩
      · rw [without_lease_codes_loop]
        simp only [hge, ↓reduceIte]
      · have : prl.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
        simp [this, withoutLeaseCodes]

theorem without_lease_codes_spec (prl : Slice U8) :
    ∃ v, without_lease_codes prl = ok v ∧ v.val.map w8 = withoutLeaseCodes (prl.val.map w8) := by
  obtain ⟨v, hv, hvv⟩ := without_loop_spec prl prl.val.length (alloc.vec.Vec.new U8) 0#usize
    (by simp) (by simp)
  exact ⟨v, hv, by simpa using hvv⟩

/-! ## The fallback parameters -/

/-- A row before the count is the first with the code; at the count, no
row has it. -/
theorem find_rowOf (l : List Parameter) (code : U8) :
    (rowOf l code < l.length → ∃ h : rowOf l code < l.length,
        l.find? (fun q => q.code == code) = some (l[rowOf l code]'h)) ∧
      (l.length ≤ rowOf l code → l.find? (fun q => q.code == code) = none) := by
  induction l with
  | nil => simp [rowOf]
  | cons x xs ih =>
    unfold rowOf at ih ⊢
    rw [List.findIdx_cons]
    by_cases hc : (x.code == code) = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.find?_cons]
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨fun h => ?_, fun h => ih2 (by omega)⟩
      obtain ⟨h', e⟩ := ih1 (by omega)
      exact ⟨by omega, by simpa using e⟩

/-- `fallback_broadcast`: a fallback parameter is a broadcast address. -/
theorem broadcast_fallback (l : List Parameter) :
    decide (rowOf l 28#u8 < l.length) = (l.map parameter).any (fun p => p.code == 28) := by
  rw [List.any_map]
  have hf : ((fun p : DhcpEngineSpec.Parameter => p.code == 28) ∘ parameter) =
      fun q => q.code == 28#u8 := by
    funext q; exact code_w8 q 28
  rw [hf]
  rcases Nat.lt_or_ge (rowOf l 28#u8) l.length with h | h
  · obtain ⟨h', e⟩ := (find_rowOf l 28#u8).1 h
    simp only [h, decide_true]
    exact (List.any_eq_true.mpr ⟨_, List.mem_of_find?_eq_some e, List.find?_some e⟩).symm
  · have e := (find_rowOf l 28#u8).2 h
    simp only [show ¬ rowOf l 28#u8 < l.length by omega, decide_false]
    rw [List.find?_eq_none] at e
    cases ha : l.any (fun q => q.code == 28#u8) with
    | false => rfl
    | true =>
      obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp ha
      exact absurd hp (e x hx)

/-- `first_mask` is the subnet mask among the fallback parameters. -/
theorem first_mask_spec (fb : Slice Parameter) :
    ∃ m, first_mask fb = ok m ∧ m.map w32 = fallbackMask (fb.val.map parameter) := by
  obtain ⟨r, hr, hrv⟩ := fallback_row_spec fb 1#u8
  have hlen : (Slice.len fb).val = fb.val.length := by simp
  have hf : ((fun p : DhcpEngineSpec.Parameter => p.code == 1) ∘ parameter) =
      fun q => q.code == 1#u8 := by
    funext q; exact code_w8 q 1
  unfold first_mask fallbackMask
  simp only [hr, bind_ok]
  rw [List.find?_map, hf]
  by_cases hge : r ≥ Slice.len fb
  · simp only [hge, ↓reduceIte]
    have hge' : fb.val.length ≤ rowOf fb.val 1#u8 := by
      rw [← hrv, ← hlen]; exact (UScalar.le_equiv _ _).mp hge
    rw [(find_rowOf fb.val 1#u8).2 hge']
    exact ⟨none, rfl, rfl⟩
  · simp only [hge, ↓reduceIte]
    have hlt : r.val < fb.val.length := by
      have := (UScalar.le_equiv _ _).not.mp hge; rw [hlen] at this; omega
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec fb r hlt)
    simp only [hx, bind_ok]
    obtain ⟨h', e⟩ := (find_rowOf fb.val 1#u8).1 (by rw [← hrv]; exact hlt)
    rw [e]
    have hxr : fb.val[rowOf fb.val 1#u8]'h' = x := by
      rw [hxv]; simp [← hrv]
    rw [hxr]
    cases hv : x.value <;> simp [parameter, value, hv]

/-! ## The constructor's check -/

/-- What `Client::new` accepts, in spec terms: a sound configuration
(`ClientConfig.Sound`) whose collection window fits the clock bound
`LIMIT` and whose explicit defaults, with the catalog's eight rows, fit a
`usize` count. The last two are machine limits only. -/
def Supported (c : DhcpEngineSpec.ClientConfig) : Prop :=
  c.Sound ∧ c.collectMilliseconds ≤ 4611686018427387904 ∧ c.defaults.length + 8 ≤ Usize.max

/-- `identity_sound` is the hardware address and client identifier part
of `ClientConfig.Sound`. -/
theorem identity_sound_spec {OFFERS OUT : Usize} {cfg : ClientConfig}
    {c : DhcpEngineSpec.ClientConfig} (hc : Corresponds OFFERS OUT cfg c) :
    ∃ b, identity_sound cfg = ok b ∧ (b = true ↔
      (c.hwAddr.length ≤ 16 ∧ (c.hwAddr = [] → c.clientId.isSome = true) ∧
        (c.hwAddr = [] → c.canReceiveUnconfiguredUnicast = false)) ∧
      ∀ id, c.clientId = some id → 2 ≤ id.length) := by
  have hl := w8_injective_len cfg.hw_addr
  have hn : octs cfg.hw_addr = [] ↔ cfg.hw_addr.val.length = 0 := by
    rw [← hl, List.length_eq_zero_iff]
  have hlen : (alloc.vec.Vec.len cfg.hw_addr).val = cfg.hw_addr.val.length := by simp
  rw [hc.hwAddr, hc.clientId, hc.unicast, hl, hn]
  unfold identity_sound
  cases h : cfg.client_id with
  | none =>
    simp only [bind_ok, ok.injEq, exists_eq_left']
    cases hu : cfg.can_receive_unconfigured_unicast <;>
      simp [UScalar.le_equiv, UScalar.eq_equiv, hlen]
  | some id =>
    have hid := w8_injective_len id
    simp only [bind_ok, ok.injEq, exists_eq_left']
    cases hu : cfg.can_receive_unconfigured_unicast <;>
      simp [UScalar.le_equiv, UScalar.eq_equiv, hlen, hid]
    all_goals exact fun _ => And.comm

theorem fresh_identifiers_spec (p : XidPolicy) :
    fresh_identifiers p = ok (decide (policy p ≠ .reuse)) := by
  cases p <;> simp [fresh_identifiers, policy]

theorem lease_request_sound_spec (l : Option Duration) :
    lease_request_sound l = ok ((l.map dur).all DhcpEngineSpec.wireDuration) := by
  unfold lease_request_sound
  rcases l with _ | ⟨n | _⟩
  · rfl
  · have hb : n.val ≤ 4294967295 := by scalar_tac
    simp only [Option.map_some, dur, Option.all_some, DhcpEngineSpec.wireDuration]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]
    constructor
    · intro h; have : n.val ≠ 4294967295 := fun e => h (by scalar_tac); omega
    · intro h e; rw [e] at h; simp at h
  · rfl

/-- `fallback_sound` on any configuration: a keepalive interval of at least
two hours (RFC 1122 section 4.2.3.6), the explicit defaults with the
catalog's eight rows within a `usize` count, and a configuration code for
every explicit default. -/
theorem fallback_sound_val (cfg : ClientConfig) :
    fallback_sound cfg = ok (decide (7200 ≤ cfg.host.keepalive_interval_seconds.val) &&
      decide (cfg.defaults.val.length + 8 ≤ Usize.max) &&
      decide (∀ p ∈ cfg.defaults.val.map parameter,
        DhcpEngineSpec.configurationCode p.code = true)) := by
  unfold fallback_sound
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (Usize.sub_spec (x := core.num.Usize.MAX)
    (y := Slice.len (Array.to_slice CATALOG)) (by simp; scalar_tac))
  have hmv' : m.val = Usize.max - 8 := by rw [hmv.1]; simp
  have h8 : 8 ≤ Usize.max := by scalar_tac
  have hd : (alloc.vec.Vec.deref cfg.defaults).val = cfg.defaults.val := by
    simp [alloc.vec.Vec.deref]
  simp only [lift, bind_ok, hm, configuration_codes_spec]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv, hmv', hd,
    alloc.vec.Vec.len_val]
  have hvl : alloc.vec.Vec.length cfg.defaults = cfg.defaults.val.length := rfl
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨⟨by simpa using h0, by omega⟩, h2⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨⟨by simpa using h0, by omega⟩, h2⟩

/-- The keepalive interval of a configuration that is `c` is at least two
hours: the spec's host context holds no shorter one. -/
theorem Configures.keepalive {OFFERS OUT : Usize} {cfg : ClientConfig}
    {c : DhcpEngineSpec.ClientConfig} (hc : Configures OFFERS OUT cfg c) :
    7200 ≤ cfg.host.keepalive_interval_seconds.val := by
  have h1 := c.hostContext.keepaliveInterval.property
  rw [hc.host.keepalive] at h1
  simpa [w32] using h1

/-- `fallback_sound` on a configuration that is `c`: its keepalive test
passes (`Configures.keepalive`), so it is the machine limit on the
explicit defaults and their configuration codes. -/
theorem fallback_sound_spec {OFFERS OUT : Usize} {cfg : ClientConfig}
    {c : DhcpEngineSpec.ClientConfig} (hc : Configures OFFERS OUT cfg c) :
    fallback_sound cfg = ok (decide (c.defaults.length + 8 ≤ Usize.max) &&
      decide (∀ p ∈ c.defaults, DhcpEngineSpec.configurationCode p.code = true)) := by
  rw [fallback_sound_val, hc.defaults, List.length_map]
  simp [hc.keepalive]

/-- The constructor's check, for a configuration that is `c` in every field
but the host context and at least one offer row: `Supported c` and a
keepalive interval of at least two hours. -/
theorem sound_val {OFFERS OUT : Usize} {cfg : ClientConfig} {c : DhcpEngineSpec.ClientConfig}
    (hc : Corresponds OFFERS OUT cfg c) (hd : c.defaults = cfg.defaults.val.map parameter)
    (h0 : 0 < OFFERS.val) :
    ∃ b, sound cfg OUT = ok b ∧
      (b = true ↔ Supported c ∧ 7200 ≤ cfg.host.keepalive_interval_seconds.val) := by
  obtain ⟨bi, hbi, hbi'⟩ := identity_sound_spec hc
  have hm : cfg.maximum_size >= 576#u16 ↔ 576 ≤ c.maximumSize.toNat := by
    rw [hc.maximumSize]
    have : (UInt16.ofNat cfg.maximum_size.val).toNat = cfg.maximum_size.val := by simp
    simp only [w16, this, ge_iff_le, UScalar.le_equiv]
    simp
  have ha : (cfg.request_attempts != 0#u64) = true ↔ 0 < c.requestAttempts := by
    rw [hc.requestAttempts]
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h; have : cfg.request_attempts.val ≠ 0 := fun e => h (by scalar_tac); omega
    · intro h e; rw [e] at h; simp at h
  have hcol : cfg.collect_milliseconds <= 4611686018427387904#u64 ↔
      c.collectMilliseconds ≤ 4611686018427387904 := by
    rw [hc.collectMilliseconds, UScalar.le_equiv]; simp
  have ho : OUT >= 6#usize ↔ 6 ≤ c.outputCapacity := by
    rw [hc.outputCapacity, ge_iff_le, UScalar.le_equiv]; simp
  have hoff : 0 < c.offerCapacity := by rw [hc.offerCapacity]; exact h0
  have hretry := hc.retry
  have hinit := hc.initialRetry
  unfold sound
  have hl : cfg.defaults.val.length = c.defaults.length := by rw [hd, List.length_map]
  rw [hbi, fresh_identifiers_spec, limit_eq, lease_request_sound_spec, fallback_sound_val]
  simp only [bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [← hc.transactionIdentifiers, ← hc.requestedLease, hl, ← hd]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hbi', hm, ha, hcol, ho]
  simp only [Supported, DhcpEngineSpec.ClientConfig.Sound, hretry, hinit]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hhw, hcid, hun⟩, hlen⟩, hmax⟩, hatt⟩, hxid⟩, hc1⟩, hw⟩,
      ⟨hk, hroom⟩, hcodes⟩, hout⟩
    exact ⟨⟨⟨hhw, hcid, hun, hmax, hatt, DhcpEngineSpec.ClientCapacity.recommended_sound,
      DhcpEngineSpec.ClientCapacity.recommended_interval, hxid, hlen, hcodes, hoff, hout, hw⟩,
      hc1, hroom⟩, hk⟩
  · rintro ⟨⟨⟨hhw, hcid, hun, hmax, hatt, -, -, hxid, hlen, hcodes, -, hout, hw⟩, hc1, hroom⟩,
      hk⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hhw, hcid, hun⟩, hlen⟩, hmax⟩, hatt⟩, hxid⟩, hc1⟩, hw⟩,
      ⟨hk, hroom⟩, hcodes⟩, hout⟩

/-- The constructor's check is `Supported`, for a configuration that is
`c` and at least one offer row. -/
theorem sound_spec {OFFERS OUT : Usize} {cfg : ClientConfig} {c : DhcpEngineSpec.ClientConfig}
    (hc : Configures OFFERS OUT cfg c) (h0 : 0 < OFFERS.val) :
    ∃ b, sound cfg OUT = ok b ∧ (b = true ↔ Supported c) := by
  obtain ⟨b, hb, hbs⟩ := sound_val hc.toCorresponds hc.defaults h0
  exact ⟨b, hb, by rw [hbs]; exact and_iff_left hc.keepalive⟩

/-! ## A spec configuration for every Rust configuration -/

/-- The spec configuration a Rust configuration is, with the host context
`ctx`: every field read from `cfg`, the recommended retransmission. -/
def specConfig (OFFERS OUT : Usize) (cfg : ClientConfig) (ctx : DhcpHostDefaults.Context) :
    DhcpEngineSpec.ClientConfig where
  htype := w8 cfg.htype
  hwAddr := octs cfg.hw_addr
  clientId := cfg.client_id.map octs
  prl := cfg.prl.map octs
  vendorClass := cfg.vendor_class.map octs
  requestedIp := cfg.requested_ip.map w32
  requestedLease := cfg.requested_lease.map dur
  knownServer := cfg.known_server.map w32
  maximumSize := w16 cfg.maximum_size
  canReceiveUnconfiguredUnicast := cfg.can_receive_unconfigured_unicast
  defaults := cfg.defaults.val.map parameter
  hostContext := ctx
  recognizedVendors := cfg.recognized_vendors.val.map octs
  acceptableServers := cfg.acceptable_servers.map (·.val.map w32)
  requiredOfferParameters := cfg.required_offer_parameters.val.map w8
  minimumOfferLease := dur cfg.minimum_offer_lease
  collectMilliseconds := cfg.collect_milliseconds.val
  requestAttempts := cfg.request_attempts.val
  rebootFallback := cfg.reboot_fallback
  transactionIdentifiers := policy cfg.transaction_identifiers
  retransmissionIdentifiers := policy cfg.retransmission_identifiers
  offerCapacity := OFFERS.val
  outputCapacity := OUT.val

theorem specConfig_corresponds (OFFERS OUT : Usize) (cfg : ClientConfig)
    (ctx : DhcpHostDefaults.Context) :
    Corresponds OFFERS OUT cfg (specConfig OFFERS OUT cfg ctx) where
  htype := rfl
  hwAddr := rfl
  clientId := rfl
  prl := rfl
  vendorClass := rfl
  requestedIp := rfl
  requestedLease := rfl
  knownServer := rfl
  maximumSize := rfl
  unicast := rfl
  recognizedVendors := rfl
  acceptableServers := rfl
  requiredOfferParameters := rfl
  minimumOfferLease := rfl
  collectMilliseconds := rfl
  requestAttempts := rfl
  rebootFallback := rfl
  transactionIdentifiers := rfl
  retransmissionIdentifiers := rfl
  initialRetry := rfl
  retry := rfl
  offerCapacity := rfl
  outputCapacity := rfl

/-- The Rust host capabilities as the spec's host context, for a keepalive
interval of at least two hours. -/
def hostOf (h : HostContext) (hk : 7200 ≤ h.keepalive_interval_seconds.val) :
    DhcpHostDefaults.Context where
  ethernet := h.ethernet
  tcpKeepalive := h.tcp_keepalive
  routerDiscovery := h.router_discovery
  multicast := h.multicast
  keepaliveInterval := ⟨w32 h.keepalive_interval_seconds, by
    have : h.keepalive_interval_seconds.val < 2 ^ 32 := by scalar_tac
    simp only [w32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt this]
    omega⟩

/-- Every Rust configuration with a keepalive interval of at least two
hours is a spec configuration. -/
theorem specConfig_configures {OFFERS OUT : Usize} {cfg : ClientConfig}
    (hk : 7200 ≤ cfg.host.keepalive_interval_seconds.val) :
    Configures OFFERS OUT cfg (specConfig OFFERS OUT cfg (hostOf cfg.host hk)) where
  toCorresponds := specConfig_corresponds OFFERS OUT cfg _
  defaults := rfl
  host := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `Corresponds` does not look at the explicit defaults. -/
theorem Corresponds.with_defaults {OFFERS OUT : Usize} {cfg : ClientConfig}
    {c : DhcpEngineSpec.ClientConfig} (hc : Corresponds OFFERS OUT cfg c)
    (pr : Option (alloc.vec.Vec U8)) (hpr : pr = cfg.prl) (v : alloc.vec.Vec Parameter) :
    Corresponds OFFERS OUT { cfg with prl := pr, defaults := v } c := by
  subst hpr
  cases hc
  constructor <;> assumption

/-- The client `new` builds from its configuration (with the request list
`pr` it hands back and the emptied defaults `d`), its fallback parameters
`fl`, offer rows, queue, scratch buffer, derived request list, what it
found in the fallback parameters (`fb`, `fm`) and the empty option index
`ix`. -/
def initial {B : Type} {OFFERS OUT : Usize} (cfg : ClientConfig)
    (pr : Option (alloc.vec.Vec U8)) (d fl : alloc.vec.Vec Parameter)
    (filtered : Option (alloc.vec.Vec U8)) (a : Array (Option (Offer B)) OFFERS)
    (q : fictionet_core.queue.Queue (Output B) OUT) (v : alloc.vec.Vec U8)
    (fb : Bool) (fm : Option U32) (ix : fictionet_proto_dhcp.dhcp.Index) :
    Client B OFFERS OUT :=
  { now := 0#u64, next_at := none, choose_at := none, phase := .Stopped, xid := 0#u32,
    last_xid := none, entropy_index := 0#u64, tries := 0#u64, started_at := 0#u64,
    request_at := 0#u64, discover_secs := 0#u16, discover_destination := BROADCAST,
    known_tried := false, discover_sent := false, reboot_rejected := false,
    inform_address := none, previous_address := none, offer_count := 0#usize, lease := none,
    candidate := none, chosen := none, remembered := none, releasing := none, release_ahead := 0#usize,
    offers := a,
    outputs := q, config := { cfg with prl := pr, defaults := d }, fallback := fl,
    prl_filtered := filtered,
    fallback_broadcast := fb, fallback_mask := fm, index := ix, scratch := v }

/-- The Rust-only bookkeeping of a new client: no DHCPRELEASE counted,
no chosen offer, every offer row empty. -/
def Blank {B : Type} {OFFERS OUT : Usize} (s : Client B OFFERS OUT) : Prop :=
  s.release_ahead = 0#usize ∧ s.chosen = none ∧
    ∀ j (hj : j < OFFERS.val), s.offers.val[j]'(by simp [s.offers.property, hj]) = none

theorem initial_related {B : Type} {OFFERS OUT : Usize}
    (msg : Received B → DhcpEngineSpec.Message) {cfg : ClientConfig}
    {c : DhcpEngineSpec.ClientConfig} (hc : Corresponds OFFERS OUT cfg c)
    {pr filtered : Option (alloc.vec.Vec U8)} (hpr : pr = cfg.prl)
    (hfl : filtered.map octs = c.prl.map withoutLeaseCodes)
    (d : alloc.vec.Vec Parameter) {fl : alloc.vec.Vec Parameter}
    (hf : c.fallback = fl.val.map parameter)
    {a : Array (Option (Offer B)) OFFERS} (ha : ∀ j (hj : j < a.val.length), a.val[j] = none)
    {q : fictionet_core.queue.Queue (Output B) OUT} (hq : QueueProofs.Holds q [])
    {v : alloc.vec.Vec U8} (hv : v.val.length = 65507)
    {fb : Bool} (hfb : fb = decide (rowOf fl.val 28#u8 < fl.val.length))
    {fm : Option U32} (hfm : fm.map w32 = fallbackMask (fl.val.map parameter))
    (hcol : cfg.collect_milliseconds.val ≤ 4611686018427387904)
    (ix : fictionet_proto_dhcp.dhcp.Index) :
    Related msg c (initial cfg pr d fl filtered a q v fb fm ix) {} := by
  refine ⟨⟨hc.with_defaults pr hpr d, hf, hfl, hv, ?_, ?_, hcol⟩, ?_, [], hq, ?_⟩
  · simp only [initial]; rw [hfb, hf]; exact broadcast_fallback _
  · simp only [initial]; rw [hfm, hf]
  · refine ⟨by simp [initial], fun i hi => ⟨fun h => by simp [initial] at h, fun _ => ?_⟩⟩
    exact ha i (by simpa [a.property] using hi)
  · simp [view, offers, initial, broadcast_val, w32, w16, phase]

/-- `new` on a configuration that is `c` (`Configures`): it returns; a
client it makes stands for the start state `{}`, with blank bookkeeping,
and `c` is `Supported`, so sound (`ClientRun.nil`); it refuses exactly
when `c` is not `Supported`. `new_starts` covers every configuration. -/
theorem new_configured {B : Type} (OFFERS OUT : Usize) (inst : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (msg : Received B → DhcpEngineSpec.Message)
    (cfg : ClientConfig) (c : DhcpEngineSpec.ClientConfig)
    (hc : Configures OFFERS OUT cfg c) :
    ∃ r, Client.new OFFERS OUT inst cl cfg = ok r ∧
      match r with
      | some s => Related msg c s {} ∧ Blank s ∧ Supported c
      | none => ¬ Supported c := by
  unfold Client.new
  by_cases h0 : OFFERS = 0#usize
  · refine ⟨none, by rw [ite_eq_left_of_eq_true _ _ (eq_true h0)], ?_⟩
    rintro ⟨hs, -⟩
    have := hs.2.2.2.2.2.2.2.2.2.2.1
    rw [hc.offerCapacity, h0] at this
    simp at this
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    have h0' : 0 < OFFERS.val := by
      have : OFFERS.val ≠ 0 := fun h => h0 (by scalar_tac)
      omega
    obtain ⟨b, hb, hbs⟩ := sound_spec hc h0'
    cases b with
    | false =>
      refine ⟨none, by simp [hb], ?_⟩
      intro hs
      simpa using hbs.mpr hs
    | true =>
      have hsup := hbs.mp rfl
      have hD : cfg.defaults.val.length + 8 ≤ Usize.max := by
        have := hsup.2.2
        rw [hc.defaults, List.length_map] at this
        exact this
      have hcol : cfg.collect_milliseconds.val ≤ 4611686018427387904 := by
        have := hsup.2.1
        rw [hc.collectMilliseconds] at this
        exact this
      obtain ⟨fl, hfl, hflv⟩ := host_fallback_spec hc.host cfg.defaults hc.defaults hD
      have hfrom := core.array.from_fn.spec OFFERS
        (Client.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionOffer OFFERS OUT inst cl) ()
        (fun _ _ => True) (fun _ (o : Option (Offer B)) => o = none) trivial
        (fun i g _ _ => by
          simp [Client.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionOffer.call_mut])
      obtain ⟨a, ha, hnone⟩ := ok_of_spec hfrom
      obtain ⟨q, hq, hqh⟩ := QueueProofs.new_spec (Output B) OUT
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8
        fictionet_proto_dhcp.dhcp.MAX_MESSAGE (by rfl))
      have hmax : v.val.length = 65507 := by
        rw [hvv.1, List.length_replicate, DhcpDecode.max_val]
      obtain ⟨r, hr, hrv⟩ := fallback_row_spec (alloc.vec.Vec.deref fl) 28#u8
      obtain ⟨m, hm, hmv⟩ := first_mask_spec (alloc.vec.Vec.deref fl)
      have hfb : decide (r < alloc.vec.Vec.len fl) =
          decide (rowOf fl.val 28#u8 < fl.val.length) := by
        rw [decide_eq_decide, UScalar.lt_equiv]
        simp only [alloc.vec.Vec.len_val, hrv, alloc.vec.Vec.deref]
        simp only [Slice.from_val, alloc.vec.Vec.length]
      have hmv' : m.map w32 = fallbackMask (fl.val.map parameter) := by
        simpa [alloc.vec.Vec.deref] using hmv
      cases hp : cfg.prl with
      | none =>
        refine ⟨some (initial cfg none (alloc.vec.Vec.new Parameter) fl none a q v
          (decide (r < alloc.vec.Vec.len fl))
          m (fictionet_proto_dhcp.dhcp.Index.mk (Array.repeat 256#usize 0#u8)
            (Array.repeat 256#usize 0#u16) (Array.repeat 256#usize 0#u8))), ?_, ?_⟩
        · simp only [hb, bind_ok, ↓reduceIte, hfl]
          simp only [bind_ok, ha, hq, hv, hr, hm,
            fictionet_proto_dhcp.dhcp.Index.new]
          rfl
        · exact ⟨initial_related msg hc.toCorresponds hp.symm (by rw [hc.prl, hp]; rfl) _ hflv
            hnone hqh hmax hfb hmv' hcol _, ⟨rfl, rfl,
            fun j hj => hnone j (by simpa [a.property] using hj)⟩, hsup⟩
      | some list =>
        obtain ⟨w, hw, hwv⟩ := without_lease_codes_spec (alloc.vec.Vec.deref list)
        refine ⟨some (initial cfg (some list) (alloc.vec.Vec.new Parameter) fl (some w) a q v
          (decide (r < alloc.vec.Vec.len fl))
          m (fictionet_proto_dhcp.dhcp.Index.mk (Array.repeat 256#usize 0#u8)
            (Array.repeat 256#usize 0#u16) (Array.repeat 256#usize 0#u8))), ?_, ?_⟩
        · simp only [hb, bind_ok, ↓reduceIte, hfl]
          simp only [bind_ok, hw, ha, hq, hv, hr, hm,
            fictionet_proto_dhcp.dhcp.Index.new]
          rfl
        · refine ⟨initial_related msg hc.toCorresponds hp.symm ?_ _ hflv
            hnone hqh hmax hfb hmv' hcol _, ⟨rfl, rfl,
            fun j hj => hnone j (by simpa [a.property] using hj)⟩, hsup⟩
          rw [hc.prl, hp]
          simp only [Option.map_some, octs, Option.some.injEq]
          rw [hwv]
          simp [alloc.vec.Vec.deref]

/-- `new` refuses a configuration whose keepalive interval is under two
hours (RFC 1122 section 4.2.3.6): no spec configuration has one. -/
theorem new_short_keepalive {B : Type} (OFFERS OUT : Usize)
    (inst : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (cfg : ClientConfig)
    (hk : ¬ 7200 ≤ cfg.host.keepalive_interval_seconds.val) :
    Client.new OFFERS OUT inst cl cfg = ok none := by
  unfold Client.new
  by_cases h0 : OFFERS = 0#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
    have h0' : 0 < OFFERS.val := by
      have : OFFERS.val ≠ 0 := fun h => h0 (by scalar_tac)
      omega
    obtain ⟨b, hb, hbs⟩ := sound_val (specConfig_corresponds OFFERS OUT cfg {}) rfl h0'
    cases b with
    | false => simp [hb]
    | true => exact absurd (hbs.mp rfl).2 hk

/-- `Machines.Starts` for the client, over every Rust configuration: `new`
returns; a client it makes stands for the start state `{}` of a spec
configuration `c` that `cfg` is, with blank bookkeeping, and `c` is
`Supported`, so sound (`ClientRun.nil`); it refuses exactly the
configurations that are no `Supported` spec configuration. -/
theorem new_starts {B : Type} (OFFERS OUT : Usize) (inst : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (msg : Received B → DhcpEngineSpec.Message)
    (cfg : ClientConfig) :
    ∃ r, Client.new OFFERS OUT inst cl cfg = ok r ∧
      match r with
      | some s => ∃ c, Configures OFFERS OUT cfg c ∧ Related msg c s {} ∧ Blank s ∧ Supported c
      | none => ∀ c, Configures OFFERS OUT cfg c → ¬ Supported c := by
  by_cases hk : 7200 ≤ cfg.host.keepalive_interval_seconds.val
  · obtain ⟨r, hr, hm⟩ := new_configured OFFERS OUT inst cl msg cfg _ (specConfig_configures hk)
    refine ⟨r, hr, ?_⟩
    cases r with
    | some s => exact ⟨_, specConfig_configures hk, hm⟩
    | none =>
      intro c hc
      obtain ⟨r', hr', hm'⟩ := new_configured OFFERS OUT inst cl msg cfg c hc
      rw [hr, ok.injEq] at hr'
      subst hr'
      exact hm'
  · exact ⟨none, new_short_keepalive OFFERS OUT inst cl cfg hk,
      fun _ hc => absurd hc.keepalive hk⟩

#print axioms new_configured
#print axioms new_starts

end DhcpClient
