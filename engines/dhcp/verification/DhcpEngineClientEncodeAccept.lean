import DhcpEngineClientEncodeConfig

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
  /-- The longest message the client sends fits a datagram. -/
  fits : 244 + idOcts cfg +
    max (16 + leaseOcts cfg + spanOcts cfg.prl + spanOcts cfg.vendor_class) 28 ≤ 65507

/-- `sound` returning `true`. -/
theorem sound_true (cfg : ClientConfig) (out : Usize) (h : sound cfg out = ok true) :
    identity_sound cfg = ok true ∧ sends_fit cfg = ok true ∧ 576 ≤ cfg.maximum_size.val := by
  obtain ⟨b, hb, -⟩ := DhcpEngineSend.identity_sound_spec cfg
  obtain ⟨b1, hb1, -⟩ := sends_fit_spec cfg
  obtain ⟨b2, hb2, -⟩ := DhcpEngineSend.fresh_identifiers_spec cfg.transaction_identifiers
  obtain ⟨b3, hb3, -⟩ := DhcpEngineSend.lease_request_sound_spec cfg.requested_lease
  unfold sound at h
  rw [hb, bind_ok, hb1, bind_ok, hb2, bind_ok, DhcpEngineClient.limit_eq, bind_ok, hb3,
    bind_ok] at h
  simp only [Result.ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hb', hb1'⟩, hmax⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  refine ⟨by rw [hb, hb'], by rw [hb1, hb1'], ?_⟩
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
  refine ⟨hl16, ?_, ?_, fun sp hsp => ⟨hprlin sp hsp, hprl sp hsp⟩,
    fun sp hsp => ⟨hvin sp hsp, hven sp hsp⟩, hmax, hiff1.mp hb1.symm⟩
  · intro sp hsp
    rw [hsp] at hidm
    exact ⟨hidm, hidin sp hsp⟩
  · intro hsp
    rw [hsp] at hidm
    exact hidm

end DhcpClientEncode
