import DhcpEngine.Effect.Client.Encode.Parts

/-! # What `Client::new` checks of a configuration

`sound` (with `sends_fit`), `spans_inside` and `values_sound` are the
checks `Client::new` makes before it accepts a configuration. This file
proves what each one returning `true` says about the configuration: the
spans lie in the values arena, the request list and the vendor class are
values option 55 and option 60 may hold (RFC 2132 sections 9.8 and 9.13),
and the longest message the client sends fits a datagram. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter

namespace DhcpClientEncode

/-- The octets an option value of `n` octets takes, as `option_octets`
counts them: one past the largest message for a value longer than it. -/
def octs (n : Nat) : Nat := if 65507 < n then 65508 else minTlvCost n

theorem octs_le (n : Nat) : octs n ≤ 66022 := by
  unfold octs minTlvCost
  split
  · omega
  · split <;> omega

theorem max_message_val : dhcp.MAX_MESSAGE.val = 65507 := by simp [dhcp.MAX_MESSAGE]

/-- The longest send `Client::new` allows (`MAX_SEND`): a 576-octet IPv4 datagram
less its 20-octet IP header and 8-octet UDP header (RFC 791 section 3.1). -/
theorem max_send_val : MAX_SEND.val = 548 := by simp [MAX_SEND]

theorem min_message_val : dhcp.MIN_MESSAGE.val = 240 := by simp [dhcp.MIN_MESSAGE]

/-- `option_octets`. -/
theorem option_octets_spec (n : Usize) :
    ∃ r, option_octets n = ok r ∧ r.val = octs n.val := by
  unfold option_octets octs
  by_cases hgt : n > dhcp.MAX_MESSAGE
  · have hgt' : 65507 < n.val := by have := (UScalar.lt_equiv _ _).1 hgt; rw [max_message_val] at this; omega
    simp only [hgt, ↓reduceIte, hgt']
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := dhcp.MAX_MESSAGE) (y := 1#usize) (by rw [max_message_val]; scalar_tac))
    exact ⟨r, hr, by rw [hrv, max_message_val]; rfl⟩
  · have hle : ¬ 65507 < n.val := by
      intro h; exact hgt ((UScalar.lt_equiv _ _).2 (by rw [max_message_val]; omega))
    simp only [hgt, ↓reduceIte, hle]
    obtain ⟨r, hr, hrv⟩ := min_tlv_cost_spec n (by unfold minTlvCost; split <;> scalar_tac)
    unfold dhcp.min_tlv_cost at hr
    exact ⟨r, hr, hrv⟩

/-- `span_option_octets`. -/
theorem span_option_octets_spec (sp : Option server.config.Span) :
    ∃ r, span_option_octets sp = ok r ∧ r.val = (match sp with
      | none => 0
      | some s => octs s.length.val) := by
  unfold span_option_octets
  cases sp with
  | none => exact ⟨0#usize, rfl, rfl⟩
  | some s => exact option_octets_spec s.length

/-- The octets of the client identifier option, as `sends_fit` counts them. -/
def idOcts (cfg : ClientConfig) : Nat :=
  match cfg.client_id with
  | .Absent => 0
  | .Hardware => octs (1 + (DhcpEngineSend.hwOf cfg).length)
  | .Octets sp => octs sp.length.val

/-- The octets of an optional span's option, as `sends_fit` counts them. -/
def spanOcts : Option server.config.Span → Nat
  | none => 0
  | some s => octs s.length.val

/-- The octets of option 51, when the configuration requests a lease. -/
def leaseOcts (cfg : ClientConfig) : Nat :=
  match cfg.requested_lease with
  | none => 0
  | some _ => 6

/-- The part of `sends_fit` after the client identifier's octets `idr`. -/
theorem sends_fit_tail (cfg : ClientConfig) (idr : Usize) (hid : idr.val = idOcts cfg) :
    ∃ b, (do
      let lease ←
        match cfg.requested_lease with
        | none => ok 0#usize
        | some _ => ok 6#usize
      let i ← 16#usize + lease
      let i1 ← span_option_octets cfg.prl
      let i2 ← i + i1
      let i3 ← span_option_octets cfg.vendor_class
      let select ← i2 + i3
      let rest ← if select > 28#usize then ok select else ok 28#usize
      let i4 ← dhcp.MIN_MESSAGE + 4#usize
      let i5 ← i4 + idr
      let i6 ← i5 + rest
      ok (i6 <= MAX_SEND) : Result Bool) = ok b ∧ (b = true ↔
      244 + idOcts cfg + max (16 + leaseOcts cfg + spanOcts cfg.prl + spanOcts cfg.vendor_class) 28
        ≤ 548) := by
  obtain ⟨lr, hlr, hlrv⟩ : ∃ lr, (match cfg.requested_lease with
      | none => ok 0#usize
      | some _ => ok 6#usize : Result Usize) = ok lr ∧ lr.val = leaseOcts cfg := by
    unfold leaseOcts; cases cfg.requested_lease
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  rw [hlr, bind_ok]
  have hpb : spanOcts cfg.prl ≤ 66022 := by unfold spanOcts; split <;> simp [octs_le]
  have hvb : spanOcts cfg.vendor_class ≤ 66022 := by unfold spanOcts; split <;> simp [octs_le]
  have hidb : idOcts cfg ≤ 66022 := by unfold idOcts; split <;> simp [octs_le]
  have hlb : leaseOcts cfg ≤ 6 := by unfold leaseOcts; split <;> simp
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := 16#usize) (y := lr)
    (by rw [hlrv]; scalar_tac))
  rw [hi, bind_ok]
  obtain ⟨p, hp, hpv⟩ := span_option_octets_spec cfg.prl
  have hpv' : p.val = spanOcts cfg.prl := by rw [hpv]; unfold spanOcts; cases cfg.prl <;> rfl
  rw [hp, bind_ok]
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := p)
    (by rw [hpv', hiv, hlrv]; scalar_tac))
  rw [hi2, bind_ok]
  obtain ⟨v, hv, hvv⟩ := span_option_octets_spec cfg.vendor_class
  have hvv' : v.val = spanOcts cfg.vendor_class := by
    rw [hvv]; unfold spanOcts; cases cfg.vendor_class <;> rfl
  rw [hv, bind_ok]
  obtain ⟨sel, hsel, hselv⟩ := Library.ok_of_spec (Usize.add_spec (x := i2) (y := v)
    (by rw [hvv', hi2v, hpv', hiv, hlrv]; scalar_tac))
  rw [hsel, bind_ok]
  have hselv' : sel.val = 16 + leaseOcts cfg + spanOcts cfg.prl + spanOcts cfg.vendor_class := by
    rw [hselv, hvv', hi2v, hpv', hiv, hlrv]; rfl
  set rest : Usize := if sel > 28#usize then sel else 28#usize with hrest
  have hrest_eval : (if sel > 28#usize then ok sel else ok 28#usize) = (ok rest : Result Usize) := by
    by_cases h : sel > 28#usize <;> simp [rest, h]
  have hrestv : rest.val = max sel.val 28 := by
    by_cases h : sel > 28#usize
    · have h1 : 28 < sel.val := h; simp [rest, h]; omega
    · have h1 : ¬ 28 < sel.val := h; simp [rest, h]; omega
  rw [hrest_eval, bind_ok]
  obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.add_spec (x := dhcp.MIN_MESSAGE)
    (y := 4#usize) (by rw [min_message_val]; scalar_tac))
  have hi4v' : i4.val = 244 := by rw [hi4v, min_message_val]; rfl
  rw [hi4, bind_ok]
  obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.add_spec (x := i4) (y := idr)
    (by rw [hi4v', hid]; scalar_tac))
  rw [hi5, bind_ok]
  obtain ⟨i6, hi6, hi6v⟩ := Library.ok_of_spec (Usize.add_spec (x := i5) (y := rest)
    (by rw [hi5v, hi4v', hid, hrestv, hselv']; scalar_tac))
  rw [hi6, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have h6 : i6.val = 244 + idOcts cfg + max (16 + leaseOcts cfg + spanOcts cfg.prl +
      spanOcts cfg.vendor_class) 28 := by
    rw [hi6v, hi5v, hi4v', hid, hrestv, hselv']
  simp only [decide_eq_true_eq, UScalar.le_equiv, max_send_val, h6]

/-- `sends_fit`: the longest message the client sends fits `MAX_SEND` octets, a 576-octet IPv4 datagram. -/
theorem sends_fit_spec (cfg : ClientConfig) :
    ∃ b, sends_fit cfg = ok b ∧ (b = true ↔
      244 + idOcts cfg + max (16 + leaseOcts cfg + spanOcts cfg.prl + spanOcts cfg.vendor_class) 28
        ≤ 548) := by
  unfold sends_fit
  cases hc : cfg.client_id with
  | Absent =>
    obtain ⟨b, hb, hiff⟩ := sends_fit_tail cfg 0#usize (by simp [idOcts, hc])
    exact ⟨b, by simp only [bind_ok]; exact hb, hiff⟩
  | Octets sp =>
    obtain ⟨r, hr, hrv⟩ := option_octets_spec sp.length
    obtain ⟨b, hb, hiff⟩ := sends_fit_tail cfg r (by simp [idOcts, hc, hrv])
    exact ⟨b, by simp only [hr, bind_ok]; exact hb, hiff⟩
  | Hardware =>
    obtain ⟨hw, hhw, hhwv⟩ := DhcpEngineClient.hardware_spec cfg
    have hle : hw.val.length ≤ 16 := by rw [hhwv]; exact DhcpEngineSend.hwOf_length_le cfg
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := 1#usize) (y := Slice.len hw) (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := option_octets_spec i1
    have hi1v' : i1.val = 1 + (DhcpEngineSend.hwOf cfg).length := by
      rw [hi1v, ← hhwv]; simp
    obtain ⟨b, hb, hiff⟩ := sends_fit_tail cfg r (by simp [idOcts, hc, hrv, hi1v'])
    exact ⟨b, by simp only [hhw, hi1, hr, bind_ok]; exact hb, hiff⟩

end DhcpClientEncode


/-! # `sound`, `values_sound` and `spans_inside` returning `true`

`Client::new` accepts a configuration only when `sound`, `spans_inside` and
`values_sound` return `true`. `Accepted` collects what that says about the
configuration and its values arena, and `accepted_of_checks` proves it from
the three checks. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter

namespace DhcpClientEncode

/-- A request list code that is pad or end. -/
def framingCode (c : U8) : Bool := decide (c = 0#u8) || decide (c = 255#u8)

/-- The loop of `request_list_sound`. -/
theorem request_list_sound_loop_spec (codes : Slice U8) :
    ∀ k (fr kp : Bool) (i : Usize), codes.val.length - i.val = k → i.val ≤ codes.val.length →
      request_list_sound_loop codes fr kp i =
        ok (fr || (codes.val.drop i.val).any framingCode,
          kp || (codes.val.drop i.val).any DhcpEngineSend.keptBeforeDiscover) := by
  intro k
  induction k with
  | zero =>
    intro fr kp i hk hi
    rw [request_list_sound_loop]
    have hnot : ¬ (i < Slice.len codes) := by change ¬ (i.val < codes.val.length); omega
    have hd : codes.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [hnot, hd]
  | succ k ih =>
    intro fr kp i hk hi
    rw [request_list_sound_loop]
    have hlt : i.val < codes.val.length := by omega
    have hlt_u : i < Slice.len codes := hlt
    simp only [hlt_u, ↓reduceIte]
    rw [DhcpEncode.slice_idx codes i hlt, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
    rw [hi2, bind_ok, ih _ _ i2 (by omega) (by omega), hi2v', List.drop_eq_getElem_cons hlt]
    simp only [List.any_cons, framingCode, DhcpEngineSend.keptBeforeDiscover, Bool.or_assoc]

/-- What `Client::new` checks of a configuration and its values arena,
as far as the messages the client sends need it. -/
structure Accepted (cfg : ClientConfig) (vals : List U8) : Prop where
  /-- At most 16 octets of hardware address (RFC 2131 section 2). -/
  hlen : cfg.hlen.val ≤ 16
  /-- A client identifier of at least two octets (RFC 2132 section 9.14). -/
  id_octets : ∀ sp, cfg.client_id = .Octets sp →
    2 ≤ sp.length.val ∧ sp.start.val + sp.length.val ≤ vals.length
  /-- An identifier from the hardware address has one to send. -/
  id_hardware : cfg.client_id = .Hardware → cfg.hlen.val ≠ 0
  /-- The request list lies in the arena, holds no pad or end, and keeps a
  code a DHCPINFORM before any DHCPDISCOVER sends. -/
  prl : ∀ sp, cfg.prl = some sp → sp.start.val + sp.length.val ≤ vals.length ∧
    (∀ c ∈ DhcpEngineSend.spanOctets vals sp, c ≠ 0#u8 ∧ c ≠ 255#u8) ∧
    (DhcpEngineSend.spanOctets vals sp).filter DhcpEngineSend.keptBeforeDiscover ≠ []
  /-- The vendor class lies in the arena and has at least one octet. -/
  vendor : ∀ sp, cfg.vendor_class = some sp →
    sp.start.val + sp.length.val ≤ vals.length ∧ sp.length.val ≠ 0
  /-- The maximum message size is at least 576 (RFC 2132 section 9.10). -/
  maximum_size : 576 ≤ cfg.maximum_size.val
  /-- The longest message the client sends fits `MAX_SEND` (548) octets. -/
  fits : 244 + idOcts cfg +
    max (16 + leaseOcts cfg + spanOcts cfg.prl + spanOcts cfg.vendor_class) 28 ≤ 548

/-- `sound` returning `true`. -/
theorem sound_true (cfg : ClientConfig) (out : Usize) (h : sound cfg out = ok true) :
    identity_sound cfg = ok true ∧ sends_fit cfg = ok true ∧ 576 ≤ cfg.maximum_size.val := by
  obtain ⟨b, hb, -⟩ := DhcpEngineSend.identity_sound_spec cfg
  obtain ⟨b1, hb1, -⟩ := sends_fit_spec cfg
  obtain ⟨b2, hb2, -⟩ := DhcpEngineSend.fresh_identifiers_spec cfg.transaction_identifiers
  obtain ⟨b3, hb3, -⟩ := DhcpEngineSend.lease_request_sound_spec cfg.requested_lease
  unfold sound at h
  obtain ⟨known, h⟩ : ∃ known : Bool, (do
      let b ← identity_sound cfg
      let b1 ← sends_fit cfg
      let b2 ← fresh_identifiers cfg.transaction_identifiers
      let i ← LIMIT
      let b3 ← lease_request_sound cfg.requested_lease
      ok ((((((((b && known) && b1) && (cfg.maximum_size >= 576#u16)) &&
        (cfg.request_attempts != 0#u64)) && b2) && (cfg.collect_milliseconds <= i)) && b3) &&
        (out >= 6#usize)) : Result Bool) = ok true := by
    split at h
    · rename_i heq
      have hcfg : ({ cfg with known_server := none } : ClientConfig) = cfg := by
        cases cfg; simp only at heq; subst heq; rfl
      rw [bind_ok₂, hcfg] at h
      exact ⟨true, h⟩
    · rename_i s heq
      rw [DhcpEngineValues.host_address_spec s, bind_ok, bind_ok₂] at h
      have hcfg : ({ cfg with known_server := cfg.known_server } : ClientConfig) = cfg := rfl
      rw [hcfg] at h
      exact ⟨_, h⟩
  rw [hb, bind_ok, hb1, bind_ok, hb2, bind_ok, DhcpEngineClient.limit_eq, bind_ok, hb3,
    bind_ok] at h
  simp only [Result.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb', -⟩, hb1'⟩, hmax⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  refine ⟨by rw [hb]; simp [hb'], by rw [hb1]; simp [hb1'], ?_⟩
  have := (UScalar.le_equiv _ _).1 hmax
  simpa using this

/-- `values_sound` returning `true`. -/
theorem values_sound_true (cfg : ClientConfig) (values : Slice U8)
    (h : values_sound cfg values = ok true) :
    (∀ sp, cfg.prl = some sp →
      (∀ c ∈ DhcpEngineSend.spanOctets values.val sp, c ≠ 0#u8 ∧ c ≠ 255#u8) ∧
      (DhcpEngineSend.spanOctets values.val sp).filter DhcpEngineSend.keptBeforeDiscover ≠ []) ∧
    (∀ sp, cfg.vendor_class = some sp → sp.length.val ≠ 0) := by
  unfold values_sound at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  simp only [Result.ok.injEq, Bool.and_eq_true] at h
  obtain ⟨hpt, hvt⟩ := h
  refine ⟨?_, ?_⟩
  · intro sp hsp
    rw [hsp] at hp
    obtain ⟨t, ht, htv⟩ := DhcpEngineClient.span_octets_spec values sp
    dsimp only at hp
    rw [ht, bind_ok] at hp
    unfold request_list_sound at hp
    rw [request_list_sound_loop_spec t t.val.length false false 0#usize (by simp) (by simp),
      bind_ok₂, Result.ok.injEq] at hp
    subst hp
    simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hpt
    obtain ⟨hkept, hfr⟩ := hpt
    rw [← htv]
    refine ⟨?_, ?_⟩
    · intro c hc
      have := List.any_eq_false.mp (by simpa using hfr) c hc
      simp only [framingCode, Bool.or_eq_true, decide_eq_true_eq, not_or] at this
      exact this
    · intro hnil
      rw [List.any_eq_true] at hkept
      obtain ⟨c, hc, hck⟩ := hkept
      have : c ∈ t.val.filter DhcpEngineSend.keptBeforeDiscover := List.mem_filter.mpr ⟨hc, hck⟩
      rw [hnil] at this
      cases this
  · intro sp hsp
    rw [hsp] at hv
    simp only [Result.ok.injEq] at hv
    rw [← hv] at hvt
    simpa using hvt

/-- A step of the loops of `spans_inside` keeps a `false` result `false`. -/
theorem spans_inside_loop0_true (values : Slice U8) (defaults : Slice Parameter) :
    ∀ k (all : Bool) (i : Usize) (r : Bool), defaults.val.length - i.val = k →
      spans_inside_loop0 values defaults all i = ok r → r = true → all = true := by
  intro k
  induction k with
  | zero =>
    intro all i r hk h hr
    rw [spans_inside_loop0] at h
    have hnot : ¬ (i < Slice.len defaults) := by change ¬ (i.val < defaults.val.length); omega
    simp only [hnot, ↓reduceIte, Result.ok.injEq] at h
    rw [h]; exact hr
  | succ k ih =>
    intro all i r hk h hr
    rw [spans_inside_loop0] at h
    have hlt_u : i < Slice.len defaults := by change i.val < defaults.val.length; omega
    simp only [hlt_u, ↓reduceIte] at h
    obtain ⟨p, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    have hi2v : i2.val = i.val + 1 := usize_add_of_ok hi2
    have := ih (all && b) i2 r (by omega) h hr
    simp only [Bool.and_eq_true] at this
    exact this.1

theorem spans_inside_loop1_true (values : Slice U8) (vendors : Slice server.config.Span) :
    ∀ k (all : Bool) (j : Usize) (r : Bool), vendors.val.length - j.val = k →
      spans_inside_loop1 values vendors all j = ok r → r = true → all = true := by
  intro k
  induction k with
  | zero =>
    intro all j r hk h hr
    rw [spans_inside_loop1] at h
    have hnot : ¬ (j < Slice.len vendors) := by change ¬ (j.val < vendors.val.length); omega
    simp only [hnot, ↓reduceIte, Result.ok.injEq] at h
    rw [h]; exact hr
  | succ k ih =>
    intro all j r hk h hr
    rw [spans_inside_loop1] at h
    have hlt_u : j < Slice.len vendors := by change j.val < vendors.val.length; omega
    simp only [hlt_u, ↓reduceIte] at h
    obtain ⟨p, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    obtain ⟨j2, hj2, h⟩ := bind_eq_ok h
    have hj2v : j2.val = j.val + 1 := usize_add_of_ok hj2
    have := ih (all && b) j2 r (by omega) h hr
    simp only [Bool.and_eq_true] at this
    exact this.1

/-- `spans_inside` returning `true`: the client identifier, request list and
vendor class lie in the values arena. -/
theorem spans_inside_true (cfg : ClientConfig) (values : Slice U8) (defaults : Slice Parameter)
    (vendors : Slice server.config.Span) (h : spans_inside cfg values defaults vendors = ok true) :
    (∀ sp, cfg.client_id = .Octets sp → sp.start.val + sp.length.val ≤ values.val.length) ∧
    (∀ sp, cfg.prl = some sp → sp.start.val + sp.length.val ≤ values.val.length) ∧
    (∀ sp, cfg.vendor_class = some sp → sp.start.val + sp.length.val ≤ values.val.length) := by
  unfold spans_inside at h
  obtain ⟨idb, hid, h⟩ := bind_eq_ok h
  obtain ⟨sv, -, h⟩ := bind_eq_ok h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨b2, -, h⟩ := bind_eq_ok h
  obtain ⟨all, hall, h⟩ := bind_eq_ok h
  have hall' := spans_inside_loop1_true values vendors _ all 0#usize true rfl h rfl
  rw [hall'] at hall
  have h0 := spans_inside_loop0_true values defaults _ _ 0#usize true rfl hall rfl
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨⟨⟨hidt, -⟩, hbt⟩, hb1t⟩, -⟩ := h0
  refine ⟨?_, ?_, ?_⟩
  · intro sp hsp
    rw [hsp] at hid
    dsimp only at hid
    rw [DhcpEngineClient.inside_spec, Result.ok.injEq] at hid
    rw [← hid] at hidt
    simpa using hidt
  · intro sp hsp
    rw [hsp] at hb
    unfold maybe_inside at hb
    dsimp only at hb
    rw [DhcpEngineClient.inside_spec, Result.ok.injEq] at hb
    rw [← hb] at hbt
    simpa using hbt
  · intro sp hsp
    rw [hsp] at hb1
    unfold maybe_inside at hb1
    dsimp only at hb1
    rw [DhcpEngineClient.inside_spec, Result.ok.injEq] at hb1
    rw [← hb1] at hb1t
    simpa using hb1t

/-- The span's octets have the span's length when it lies in the arena. -/
theorem spanOctets_length (vals : List U8) (sp : server.config.Span)
    (h : sp.start.val + sp.length.val ≤ vals.length) :
    (DhcpEngineSend.spanOctets vals sp).length = sp.length.val := by
  simp only [DhcpEngineSend.spanOctets, h, ↓reduceIte, List.length_take, List.length_drop]
  omega

/-- `Client::new`'s checks returning `true` give `Accepted`. -/
theorem accepted_of_checks (cfg : ClientConfig) (out : Usize) (values : Slice U8)
    (defaults : Slice Parameter) (vendors : Slice server.config.Span)
    (hsound : sound cfg out = ok true)
    (hspans : spans_inside cfg values defaults vendors = ok true)
    (hvalues : values_sound cfg values = ok true) :
    Accepted cfg values.val := by
  obtain ⟨hid, hfit, hmax⟩ := sound_true cfg out hsound
  obtain ⟨hidin, hprlin, hvin⟩ := spans_inside_true cfg values defaults vendors hspans
  obtain ⟨hprl, hven⟩ := values_sound_true cfg values hvalues
  obtain ⟨b, hb, hiff⟩ := DhcpEngineSend.identity_sound_spec cfg
  rw [hid, Result.ok.injEq] at hb
  obtain ⟨hl16, hidm, -⟩ := hiff.mp hb.symm
  obtain ⟨b1, hb1, hiff1⟩ := sends_fit_spec cfg
  rw [hfit, Result.ok.injEq] at hb1
  refine {
    hlen := hl16, id_octets := ?_, id_hardware := ?_,
    prl := fun sp hsp => ⟨hprlin sp hsp, hprl sp hsp⟩,
    vendor := fun sp hsp => ⟨hvin sp hsp, hven sp hsp⟩,
    maximum_size := hmax, fits := hiff1.mp hb1.symm }
  · intro sp hsp
    rw [hsp] at hidm
    exact ⟨hidm, hidin sp hsp⟩
  · intro hsp
    rw [hsp] at hidm
    exact hidm

end DhcpClientEncode
