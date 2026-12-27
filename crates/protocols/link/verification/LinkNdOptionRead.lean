import LinkNdRun
import LinkNdModel
import LinkNdOptionRfc
import LinkWire.Constants

/-! # How the ND parser reads one option, against RFC 4861 section 4.6

The steps `ndp::Message` takes for one option on receipt, each read
against `LinkWireSpec`: the option its type octet starts
(`option_started_spec`), what its length octet makes of it
(`option_sized_spec`), what `option_fixed::whole` reads from its fixed
fields (`whole_link`, `whole_prefix`, `whole_mtu`, `whole_redirect`), and
what the receiver's checks do with it (`received_spec`, `deliver_spec`).
`meaning` is the value in `Link.Nd.Option'` a delivered option stands for;
`delivered_meaning` says a delivered option means what `Link.Nd.interpret`
reads from its octets. -/

open Aeneas Aeneas.Std Result fictionet_proto_link fictionet_codec Wire LinkPz CodecMeaning

namespace LinkNdOptionRead

/-! ## The option a type octet starts -/

/-- The option `option_started` builds for a type octet. -/
def startedOf (k : U8) : ndp.NdOption :=
  if k.val = 1 then .SourceLinkLayer (Std.Array.repeat 6#usize 0#u8)
  else if k.val = 2 then .TargetLinkLayer (Std.Array.repeat 6#usize 0#u8)
  else if k.val = 3 then .PrefixInformation ⟨0#u8, false, false, 0#u32, 0#u32, 0#u128⟩
  else if k.val = 4 then .RedirectedHeader parse.Span.EMPTY
  else if k.val = 5 then .Mtu 0#u32
  else .Unknown k parse.Span.EMPTY

/-- A Router or Neighbor Solicitation. -/
def solicits : ndp.Header → Bool
  | .RouterSolicitation | .NeighborSolicitation _ => true
  | _ => false

theorem option_started_spec (src : U128) (h : ndp.Header) (k : U8) :
    ndp.option_started src h k =
      ok (if k.val = 1 ∧ src = 0#u128 ∧ solicits h = true then .Err .SourceLinkLayer
        else .Ok (startedOf k)) := by
  unfold ndp.option_started
  split
  · cases h <;> by_cases hs : src = 0#u128 <;>
      simp [hs, solicits, startedOf, uscalar_mk_val]
  all_goals simp_all [startedOf, UScalar.eq_equiv, uscalar_mk_val]

/-! ## What the length octet makes of it -/

theorem usize_large : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> scalar_tac

theorem checked_mul8 (u : U8) :
    ∃ m : Usize, Usize.checked_mul (core.convert.num.FromUsizeU8.from u) 8#usize = some m ∧
      m.val = 8 * u.val := by
  have hu : (core.convert.num.FromUsizeU8.from u).val = u.val :=
    core.convert.num.FromUsizeU8.from_val_eq _
  have hc := Usize.checked_mul_bv_spec (core.convert.num.FromUsizeU8.from u) 8#usize
  have hb : u.val < 256 := by scalar_tac
  have h8 : (8#usize : Usize).val = 8 := rfl
  have hmax := usize_large
  cases hm : Usize.checked_mul (core.convert.num.FromUsizeU8.from u) 8#usize with
  | none =>
    rw [hm] at hc
    simp only [hu, h8] at hc
    omega
  | some m =>
    rw [hm] at hc
    refine ⟨m, rfl, ?_⟩
    have := hc.2.1
    simp only [hu, h8] at this
    omega

/-- The spans a sized option carries: a Redirected Header's packet after its
first 8 octets, an unknown option's data after its first 2, both to the
option's end. -/
def Spanned (start : Usize) (size : Nat) : ndp.NdOption → ndp.NdOption → Prop
  | .RedirectedHeader _, .RedirectedHeader sp =>
      sp.start.val = start.val + 8 ∧ sp.end.val = start.val + size
  | .Unknown k _, .Unknown k' sp =>
      k' = k ∧ sp.start.val = start.val + 2 ∧ sp.end.val = start.val + size
  | .RedirectedHeader _, _ => False
  | .Unknown _ _, _ => False
  | o, o' => o' = o

/-- On receipt, for an option that fits in a `usize`: Length 0 is refused;
a Length the type's format allows keeps the option, with its spans; any
other is refused for a type the message uses, and kept as an unknown
option otherwise. -/
theorem option_sized_spec (h : ndp.Header) (o : ndp.NdOption) (start : Usize) (k u : U8)
    (hfit : start.val + 8 * u.val ≤ Usize.max) :
    ∃ r, ndp.option_sized false h o start k u = ok r ∧
      (u.val = 0 → r = .Err .OptionLength) ∧
      (u.val ≠ 0 → ¬ LinkNdFacts.LengthForm k.val u.val →
        ((LinkNdOptions.headerKind h).usesWithNonce true).contains k.val = true → r = .Err .OptionLength) ∧
      (u.val ≠ 0 → LinkNdFacts.LengthForm k.val u.val →
        ∃ sized size, r = .Ok (sized, size) ∧ size.val = 8 * u.val ∧ Spanned start size.val o sized) ∧
      (u.val ≠ 0 → ¬ LinkNdFacts.LengthForm k.val u.val →
        ((LinkNdOptions.headerKind h).usesWithNonce true).contains k.val = false →
        ∃ sized size, r = .Ok (sized, size) ∧ size.val = 8 * u.val ∧
          Spanned start size.val (.Unknown k parse.Span.EMPTY) sized) := by
  obtain ⟨m, hm, hmv⟩ := checked_mul8 u
  unfold ndp.option_sized
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [LinkNdOptions.receive_option_spec]
  by_cases hz : u.val = 0
  · simp [hz, Library.result_branch_err, Library.result_residual_same]
  have h8 : 8 ≤ 8 * u.val := by omega
  obtain ⟨e, he, hev⟩ := CodecMeaning.checked_add_ok start m (by omega)
  obtain ⟨s8, hs8, hs8v⟩ := CodecMeaning.checked_add_ok start 8#usize (by
    have : (8#usize : Usize).val = 8 := rfl; omega)
  obtain ⟨s2, hs2, hs2v⟩ := CodecMeaning.checked_add_ok start 2#usize (by
    have : (2#usize : Usize).val = 2 := rfl; omega)
  have v8 : (8#usize : Usize).val = 8 := rfl
  have v2 : (2#usize : Usize).val = 2 := rfl
  by_cases hs : LinkNdFacts.LengthForm k.val u.val
  · cases o <;>
      simp [hz, hs, Library.result_branch_ok, lift, hm, core.option.Option.ok_or, he, hs8, hs2,
        Spanned, hmv, hev, hs8v, hs2v, v8, v2]
  · by_cases hus : ((LinkNdOptions.headerKind h).usesWithNonce true).contains k.val = true
    · have hus2 : k.val ∈ (LinkNdOptions.headerKind h).usesWithNonce true := by simpa using hus
      simp [hz, hs, hus2, Library.result_branch_err, Library.result_residual_same]
    · have hus' : k.val ∉ (LinkNdOptions.headerKind h).usesWithNonce true := by simpa using hus
      simp [hz, hs, hus', Library.result_branch_ok, lift, hm, core.option.Option.ok_or, he, hs2,
        Spanned, hmv, hev, hs2v, v2]

/-- An option that runs past a `usize` is refused. -/
theorem option_sized_overflow (h : ndp.Header) (o : ndp.NdOption) (start : Usize) (k u : U8)
    (hover : Usize.max < start.val + 8 * u.val) :
    ∃ e, ndp.option_sized false h o start k u = ok (.Err e) := by
  obtain ⟨m, hm, hmv⟩ := checked_mul8 u
  have ha : Usize.checked_add start m = none := by
    have hc := Usize.checked_add_bv_spec start m
    cases h' : Usize.checked_add start m with
    | none => rfl
    | some c =>
      rw [h'] at hc
      have hv : c.val = start.val + m.val := by simpa using hc.2.1
      have : c.val ≤ Usize.max := by scalar_tac
      omega
  unfold ndp.option_sized
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [LinkNdOptions.receive_option_spec]
  split_ifs <;>
    simp [Library.result_branch_ok, Library.result_branch_err, Library.result_residual_same, lift,
      hm, ha, core.option.Option.ok_or]

/-- Whatever the length octet makes of an option, a kept option is
`8 * Length` octets of a nonzero Length. -/
theorem option_sized_size (h : ndp.Header) (o : ndp.NdOption) (start : Usize) (k u : U8)
    (sized : ndp.NdOption) (size : Usize)
    (hr : ndp.option_sized false h o start k u = ok (.Ok (sized, size))) :
    size.val = 8 * u.val ∧ u.val ≠ 0 := by
  by_cases hfit : start.val + 8 * u.val ≤ Usize.max
  · obtain ⟨r, hr', h0, h1, h2, h3⟩ := option_sized_spec h o start k u hfit
    rw [hr'] at hr
    simp only [ok.injEq] at hr
    subst hr
    by_cases hz : u.val = 0
    · simp at h0; exact absurd (h0 hz) (by simp)
    by_cases hs : LinkNdFacts.LengthForm k.val u.val
    · obtain ⟨sized', size', he, hsz, -⟩ := h2 hz hs
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at he
      rw [← he.2] at hsz
      exact ⟨hsz, hz⟩
    · cases hus : ((LinkNdOptions.headerKind h).usesWithNonce true).contains k.val
      · obtain ⟨sized', size', he, hsz, -⟩ := h3 hz hs hus
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at he
        rw [← he.2] at hsz
        exact ⟨hsz, hz⟩
      · exact absurd (h1 hz hs hus) (by simp)
  · obtain ⟨e, he⟩ := option_sized_overflow h o start k u (by omega)
    rw [he] at hr
    simp at hr

/-! ## What the fixed fields give -/

/-- The Prefix Information option a body's fixed fields give on receipt. -/
def prefixOf (w : ndp.option_fixed.PrefixBody) : ndp.PrefixInformation :=
  { prefix_len := w.prefix_len, on_link := (w.flags &&& 128#u8 != 0#u8),
    autonomous := (w.flags &&& 64#u8 != 0#u8),
    valid_lifetime := num32 w.valid_lifetime,
    preferred_lifetime := num32 w.preferred_lifetime,
    «prefix» := core.num.U128.from_be_bytes w.prefix }

theorem whole_source (a : Std.Array U8 6#usize) (fields : Slice U8)
    (hl : 6 ≤ fields.val.length) :
    ndp.option_fixed.whole (.SourceLinkLayer a) fields false =
      ok (some (.Ok (.SourceLinkLayer
        (ndp.option_fixed.LinkBody.ofBytes (LinkNdFixed.pad 6#usize fields.val)).address))) := by
  have h6 : ¬ fields.val.length < 6 := by omega
  simp [ndp.option_fixed.whole, ndp.option_fixed.LinkBody.read_from_prefix_eq,
    LinkNdFixed.read_pad, h6, ndp.option_fixed.link]

theorem whole_target (a : Std.Array U8 6#usize) (fields : Slice U8)
    (hl : 6 ≤ fields.val.length) :
    ndp.option_fixed.whole (.TargetLinkLayer a) fields false =
      ok (some (.Ok (.TargetLinkLayer
        (ndp.option_fixed.LinkBody.ofBytes (LinkNdFixed.pad 6#usize fields.val)).address))) := by
  have h6 : ¬ fields.val.length < 6 := by omega
  simp [ndp.option_fixed.whole, ndp.option_fixed.LinkBody.read_from_prefix_eq,
    LinkNdFixed.read_pad, h6, ndp.option_fixed.link]

theorem whole_prefix (p0 : ndp.PrefixInformation) (fields : Slice U8)
    (hl : 30 ≤ fields.val.length) :
    ndp.option_fixed.whole (.PrefixInformation p0) fields false =
      ok (some (.Ok (.PrefixInformation
        (prefixOf (ndp.option_fixed.PrefixBody.ofBytes (LinkNdFixed.pad 30#usize fields.val)))))) := by
  have h30 : ¬ fields.val.length < 30 := by omega
  simp [ndp.option_fixed.whole, ndp.option_fixed.PrefixBody.read_from_prefix_eq,
    LinkNdFixed.read_pad, h30, ndp.option_fixed.prefix, lift, Pz.u32_get, prefixOf]

theorem whole_mtu (m0 : U32) (fields : Slice U8) (hl : 6 ≤ fields.val.length) :
    ndp.option_fixed.whole (.Mtu m0) fields false =
      ok (some (.Ok (.Mtu
        (num32 (ndp.option_fixed.MtuBody.ofBytes (LinkNdFixed.pad 6#usize fields.val)).mtu)))) := by
  have h6 : ¬ fields.val.length < 6 := by omega
  simp [ndp.option_fixed.whole, ndp.option_fixed.MtuBody.read_from_prefix_eq,
    LinkNdFixed.read_pad, h6, ndp.option_fixed.mtu, Pz.u32_get]

theorem whole_redirect (sp : parse.Span) (fields : Slice U8) (hl : 6 ≤ fields.val.length) :
    ndp.option_fixed.whole (.RedirectedHeader sp) fields false =
      ok (some (.Ok (.RedirectedHeader sp))) := by
  have h6 : ¬ fields.val.length < 6 := by omega
  simp [ndp.option_fixed.whole, ndp.option_fixed.RedirectBody.read_from_prefix_eq,
    LinkNdFixed.read_pad, h6, ndp.option_fixed.redirect]

/-! ## What a body's octets mean -/

/-- The octets of a span of the message `D`. -/
def spanBytes (D : List U8) (sp : parse.Span) : Link.Bytes :=
  ((D.drop sp.start.val).take (sp.end.val - sp.start.val)).map Link.ofWire

/-- The value in `Link.Nd.Option'` a delivered option stands for, its spans
read from the message `D`. -/
def meaning (D : List U8) : ndp.NdOption → Link.Nd.Option'
  | .SourceLinkLayer m => .sourceLinkAddr (m.val.map Link.ofWire)
  | .TargetLinkLayer m => .targetLinkAddr (m.val.map Link.ofWire)
  | .PrefixInformation p => .prefixInfo
      { prefixLength := p.prefix_len.val, onLink := p.on_link, autonomous := p.autonomous,
        validLifetime := Link.Nd.lifetimeOf p.valid_lifetime.val,
        preferredLifetime := Link.Nd.lifetimeOf p.preferred_lifetime.val,
        prefixAddr := LinkNdOptionRfc.addr p.prefix }
  | .RedirectedHeader sp => .redirectedHeader (spanBytes D sp)
  | .Mtu m => .mtu m.val
  | .Unknown k sp => .unrecognized k.val (spanBytes D sp)

theorem link_address (body : List U8) (hl : body.length = 6) :
    (ndp.option_fixed.LinkBody.ofBytes (LinkNdFixed.pad 6#usize body)).address.val = body := by
  have hp := LinkNdFixed.pad_val 6#usize body (by show 6 ≤ body.length; omega)
  rw [show body.take (6#usize : Usize).val = body from List.take_of_length_le (by
    show body.length ≤ 6; omega)] at hp
  simp only [ndp.option_fixed.LinkBody.ofBytes, Std.Array.make, hp]
  match body, hl with
  | [a, b, c, d, e, f], _ => rfl

theorem mtu_value (body : List U8) (hl : body.length = 6) :
    (num32 (ndp.option_fixed.MtuBody.ofBytes (LinkNdFixed.pad 6#usize body)).mtu).val =
      Link.be32At (body.map Link.ofWire) 2 := by
  have field (i : Nat) (hi : i < 6) : (LinkNdFixed.pad 6#usize body).val[i]! = body[i]! :=
    LinkNdFixed.pad_get _ _ i (by simpa using hi) (by show 6 ≤ body.length; omega)
  rw [ndp.option_fixed.MtuBody.ofBytes]
  dsimp only
  rw [field 2 (by omega), field 3 (by omega), field 4 (by omega), field 5 (by omega)]
  exact be32_at body 2

/-- The fields of a Prefix Information body, as RFC 4861 section 4.6.2
reads them. -/
theorem prefix_fields (body : List U8) (hl : body.length = 30) :
    let p := prefixOf (ndp.option_fixed.PrefixBody.ofBytes (LinkNdFixed.pad 30#usize body))
    let b := body.map Link.ofWire
    p.prefix_len.val = Link.byteAt b 0 ∧
      p.on_link = (Link.byteAt b 1 / 128 % 2 == 1) ∧
      p.autonomous = (Link.byteAt b 1 / 64 % 2 == 1) ∧
      p.valid_lifetime.val = Link.be32At b 2 ∧ p.preferred_lifetime.val = Link.be32At b 6 ∧
      LinkWire.ip6 p.prefix.val = Link.Nd.ip6At b 14 := by
  have hle : (30#usize : Usize).val ≤ body.length := by show 30 ≤ body.length; omega
  have field (i : Nat) (hi : i < 30) : (LinkNdFixed.pad 30#usize body).val[i]! = body[i]! :=
    LinkNdFixed.pad_get _ _ i (by simpa using hi) hle
  have hflags : (ndp.option_fixed.PrefixBody.ofBytes (LinkNdFixed.pad 30#usize body)).flags.val =
      Link.byteAt (body.map Link.ofWire) 1 := by
    rw [ndp.option_fixed.PrefixBody.ofBytes]
    dsimp only
    rw [field 1 (by omega), LinkNdFixed.ofWire_byte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [prefixOf, ndp.option_fixed.PrefixBody.ofBytes]
    rw [field 0 (by omega), LinkNdFixed.ofWire_byte]
  · simp only [prefixOf]
    rw [LinkNdFixed.flag8_128, hflags]
  · simp only [prefixOf]
    rw [LinkNdFixed.flag8_64, hflags]
  · simp only [prefixOf, ndp.option_fixed.PrefixBody.ofBytes]
    rw [field 2 (by omega), field 3 (by omega), field 4 (by omega), field 5 (by omega)]
    exact be32_at body 2
  · simp only [prefixOf, ndp.option_fixed.PrefixBody.ofBytes]
    rw [field 6 (by omega), field 7 (by omega), field 8 (by omega), field 9 (by omega)]
    exact be32_at body 6
  · simp only [prefixOf]
    rw [← LinkNdFixed.ip6OfU128_eq]
    apply LinkNdFixed.ip6_slice body 14 (by omega)
    have hw := ndp.option_fixed.PrefixBody.read_write (LinkNdFixed.pad 30#usize body)
    rw [LinkNdFixed.pad_val _ _ hle, show (30#usize : Usize).val = 30 from rfl,
      List.take_of_length_le (by omega)] at hw
    have hd := congrArg (fun l => (l.drop 14).take 16) hw
    simp only [ndp.option_fixed.PrefixBody.bytes] at hd
    set w := ndp.option_fixed.PrefixBody.ofBytes (LinkNdFixed.pad 30#usize body)
    have hv : w.valid_lifetime.val.length = 4 := w.valid_lifetime.property
    have hp : w.preferred_lifetime.val.length = 4 := w.preferred_lifetime.property
    have hr : w.reserved.val.length = 4 := w.reserved.property
    have hx : w.prefix.val.length = 16 := w.prefix.property
    simp only [List.drop_append, hv, hp, hr, List.length_cons, List.length_nil] at hd
    rw [← hd]
    simp [hx]

/-! ## What the receiver does with an option -/

theorem ite_ok_false (c : Prop) [Decidable c] (b : Bool) :
    (if c then (ok false : Result Bool) else ok b) = ok (!decide c && b) := by
  by_cases hc : c <;> simp [hc]

theorem roleEq_host (r : Link.Nd.Role) :
    LinkNdHeader.roleEq (LinkNdHeader.roleView r) .Host = (r == .host) := by
  cases r <;> rfl

/-- `deliver_option` delivers exactly the options the message uses that
the receiver must not ignore (`Link.Nd.mustIgnoreConfigured`). -/
theorem deliver_spec (rx : Link.Nd.Receiver) (h : ndp.Header) (o : ndp.NdOption)
    (mtu : Option U32) (hmtu : mtu.map (fun x => x.val) = rx.configuredMtu) (D : List U8) :
    ndp.deliver_option h o (LinkNdHeader.roleView rx.role) mtu =
      ok (((LinkNdOptions.headerKind h).usesWithNonce true).contains (LinkNdOptions.optionNumber o) &&
        !Link.Nd.mustIgnoreConfigured rx (meaning D o)) := by
  obtain ⟨t, ht, htv⟩ := LinkNdOptions.option_type_spec o
  unfold ndp.deliver_option
  rw [ht, bind_ok, LinkNdOptions.uses_option_spec, bind_ok, htv]
  cases huse : ((LinkNdOptions.headerKind h).usesWithNonce true).contains (LinkNdOptions.optionNumber o)
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    cases o with
    | SourceLinkLayer _ => simp [meaning, Link.Nd.mustIgnoreConfigured]
    | TargetLinkLayer _ => simp [meaning, Link.Nd.mustIgnoreConfigured]
    | RedirectedHeader _ => simp [meaning, Link.Nd.mustIgnoreConfigured]
    | Unknown _ _ => simp [meaning, Link.Nd.mustIgnoreConfigured]
    | PrefixInformation p =>
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U128.ShiftRight_IScalar_spec p.prefix
        (118#i32 : I32) (by decide) (by decide))
      simp only [LinkNdHeader.role_eq_value, bind_ok, hv, roleEq_host]
      have hbound : p.prefix.val < 2 ^ 128 := by scalar_tac
      have hll : Link.Nd.isLinkLocal (LinkNdOptionRfc.addr p.prefix) =
          decide (p.prefix.val / 2 ^ 118 = 1018) := by
        rw [LinkNdOptionRfc.addr_ip6]
        exact LinkNdAddressFacts.linkLocal _ hbound
      have hvn : v.val = p.prefix.val / 2 ^ 118 := by
        have := hvv.1
        simp only [Nat.shiftRight_eq_div_pow] at this
        simpa using this
      have hv1018 : (v = 1018#u128) ↔ p.prefix.val / 2 ^ 118 = 1018 := by
        constructor
        · intro he; rw [← hvn, he]; rfl
        · intro he; exact UScalar.eq_of_val_eq (by rw [hvn, he]; rfl)
      have h10 : (p.prefix_len ≥ 10#u8) ↔ 10 ≤ p.prefix_len.val := by
        constructor <;> intro hh <;> scalar_tac
      have hll' : Link.Nd.isLinkLocal (LinkNdOptionRfc.addr p.prefix) = decide (v = 1018#u128) := by
        rw [hll]
        exact decide_eq_decide.mpr hv1018.symm
      simp only [meaning, Link.Nd.mustIgnoreConfigured, Link.Nd.PrefixInfo.isLinkLocal, hll',
        ite_ok_false]
      by_cases ha : p.prefix_len ≥ 10#u8
      · have ha' : p.prefix_len.val ≥ 10 := h10.mp ha
        cases hr : rx.role <;> cases hon : p.on_link <;> cases hau : p.autonomous <;>
          by_cases hb : v = 1018#u128 <;> simp [ha, ha', hb]
      · have ha' : ¬ p.prefix_len.val ≥ 10 := fun x => ha (h10.mpr x)
        cases hr : rx.role <;> cases hon : p.on_link <;> cases hau : p.autonomous <;>
          by_cases hb : v = 1018#u128 <;> simp [ha, ha', hb]
    | Mtu m =>
      simp only [LinkNdHeader.role_eq_value, bind_ok, roleEq_host]
      have h1 : (m < 1280#u32) ↔ m.val < 1280 := by constructor <;> intro hh <;> scalar_tac
      have h2 : (m > 1500#u32) ↔ m.val > 1500 := by constructor <;> intro hh <;> scalar_tac
      simp only [meaning, Link.Nd.mustIgnoreConfigured, Link.Nd.minLinkMtu, Link.Nd.maxEthernetMtu]
      have c1 : (m < 1280#u32 ∧ m.val < 1280) ∨ (¬ m < 1280#u32 ∧ ¬ m.val < 1280) := by
        by_cases ha : m < 1280#u32
        · exact Or.inl ⟨ha, h1.mp ha⟩
        · exact Or.inr ⟨ha, fun x => ha (h1.mpr x)⟩
      cases mtu with
      | none =>
        simp only [Option.map_none] at hmtu
        rw [← hmtu]
        have c2 : (m > 1500#u32 ∧ m.val > 1500) ∨ (¬ m > 1500#u32 ∧ ¬ m.val > 1500) := by
          by_cases ha : m > 1500#u32
          · exact Or.inl ⟨ha, h2.mp ha⟩
          · exact Or.inr ⟨ha, fun x => ha (h2.mpr x)⟩
        rcases c1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases c2 with ⟨_, b2⟩ | ⟨_, b2⟩ <;>
          cases hr : rx.role <;>
          simp [core.option.Option.unwrap_or, lift, a1, a2, b2]
      | some l =>
        simp only [Option.map_some] at hmtu
        rw [← hmtu]
        have h3 : (m > l) ↔ m.val > l.val := by constructor <;> intro hh <;> scalar_tac
        have c3 : (m > l ∧ m.val > l.val) ∨ (¬ m > l ∧ ¬ m.val > l.val) := by
          by_cases ha : m > l
          · exact Or.inl ⟨ha, h3.mp ha⟩
          · exact Or.inr ⟨ha, fun x => ha (h3.mpr x)⟩
        rcases c1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases c3 with ⟨_, d2⟩ | ⟨_, d2⟩ <;>
          cases hr : rx.role <;>
          simp [core.option.Option.unwrap_or, lift, a1, a2, d2]

/-- Every unknown option carried in a delivered event has a non-zero, in-bounds
span inside the message `D`. -/
def UnknownSpansOk (D : List U8) (o : ndp.NdOption) : Prop :=
  ∀ k sp, o = .Unknown k sp → 0 < sp.start.val ∧ sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ D.length

/-- The option a body's fixed fields give on receipt, by the option's
type, when its Length is the type's: the address, the Prefix Information
fields, the Redirected Header's packet, the MTU, or an unknown option's
data. -/
def FoundOf (D : List U8) (k : U8) (body : List U8) (found : ndp.NdOption) : Prop :=
  if k.val = 1 then ∃ mac, found = .SourceLinkLayer mac ∧ mac.val = body
  else if k.val = 2 then ∃ mac, found = .TargetLinkLayer mac ∧ mac.val = body
  else if k.val = 3 then
    found = .PrefixInformation
      (prefixOf (ndp.option_fixed.PrefixBody.ofBytes (LinkNdFixed.pad 30#usize body)))
  else if k.val = 4 then
    ∃ sp, found = .RedirectedHeader sp ∧ spanBytes D sp = (body.drop 6).map Link.ofWire
  else if k.val = 5 then
    found = .Mtu (num32 (ndp.option_fixed.MtuBody.ofBytes (LinkNdFixed.pad 6#usize body)).mtu)
  else ∃ sp, found = .Unknown k sp ∧ spanBytes D sp = body.map Link.ofWire ∧
    0 < sp.start.val ∧ sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ D.length

/-- The receiver's answers `delivered` reads: its role and configured MTU. -/
structure Answers {R : Type} (inst : ndp.ReceiverView R) (rcv : R) (rx : Link.Nd.Receiver) :
    Prop where
  role : inst.role rcv = ok (LinkNdHeader.roleView rx.role)
  mtu : ∃ m, inst.configured_mtu rcv = ok m ∧ m.map (fun x => x.val) = rx.configuredMtu

theorem uses_small (kd : Link.Nd.Kind) (t : Nat) (h : kd.uses.contains t = true) :
    1 ≤ t ∧ t ≤ 5 := by
  cases kd <;> simp [Link.Nd.Kind.uses, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
    Link.Nd.optPrefixInfo, Link.Nd.optRedirectedHeader, Link.Nd.optMtu] at h <;> omega

/-- `delivered`, for a receiver that answers, is `received_option` and
then `deliver_option`. -/
theorem delivered_some {R : Type} (inst : ndp.ReceiverView R) (rcv : R) (rx : Link.Nd.Receiver)
    (hans : Answers inst rcv rx) (h : ndp.Header) (found : ndp.NdOption) :
    ∃ m : Option U32, m.map (fun x => x.val) = rx.configuredMtu ∧
      ndp.delivered inst (some rcv) h found = (do
        let r ← ndp.received_option h found
        match r with
        | .Ok o2 => do
          let d ← ndp.deliver_option h o2 (LinkNdHeader.roleView rx.role) m
          ok (.Ok (o2, d))
        | .Err e => ok (.Err e)) := by
  obtain ⟨m, hm, hmv⟩ := hans.mtu
  refine ⟨m, hmv, ?_⟩
  unfold ndp.delivered
  simp only
  apply congrArg (Std.bind _)
  funext r
  cases r with
  | Ok o2 => simp [Library.result_branch_ok, hans.role, hm]
  | Err e => simp [Library.result_branch_err, Library.result_residual_same]

/-- `received_option` and then `deliver_option` on an option
`received_option` keeps. -/
theorem delivered_kept {R : Type} (inst : ndp.ReceiverView R) (rcv : R)
    (rx : Link.Nd.Receiver) (hans : Answers inst rcv rx) (h : ndp.Header) (D : List U8)
    (found o2 : ndp.NdOption) (hrec : ndp.received_option h found = ok (.Ok o2)) :
    ndp.delivered inst (some rcv) h found =
      ok (.Ok (o2, ((LinkNdOptions.headerKind h).usesWithNonce true).contains (LinkNdOptions.optionNumber o2) &&
        !Link.Nd.mustIgnoreConfigured rx (meaning D o2))) := by
  obtain ⟨m, hmv, hdel⟩ := delivered_some inst rcv rx hans h found
  rw [hdel, hrec, bind_ok]
  simp only [deliver_spec rx h o2 m hmv D, bind_ok]

/-- A used option's meaning on receipt: an option whose Length is its
type's is refused exactly when the message uses it and it is unusable
(here, a Prefix Length above 128), and otherwise it is delivered exactly
when the message uses it and the receiver must not ignore it, as what
`Link.Nd.interpret` reads from its octets. -/
theorem option_delivered {R : Type} (inst : ndp.ReceiverView R) (rcv : R)
    (rx : Link.Nd.Receiver) (hans : Answers inst rcv rx) (h : ndp.Header) (k u : U8)
    (body D : List U8) (found : ndp.NdOption)
    (hb : body.length = 8 * u.val - 2) (hshape : LinkNdFacts.LengthForm k.val u.val)
    (hf : FoundOf D k body found) :
    ∃ r, ndp.delivered inst (some rcv) h found = ok r ∧
      ((∃ e, r = .Err e) ↔
        (((LinkNdOptions.headerKind h).usesWithNonce true).contains k.val = true ∧
          Link.Nd.unusableOnEthernet
            (Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩) = true)) ∧
      ∀ o2 d, r = .Ok (o2, d) →
        d = (((LinkNdOptions.headerKind h).usesWithNonce true).contains k.val &&
          !Link.Nd.mustIgnoreConfigured rx (Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩)) ∧
        (d = true → meaning D o2 = Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩) ∧
        UnknownSpansOk D o2 := by
  obtain ⟨hlink, hpre⟩ := hshape
  unfold FoundOf at hf
  simp only [Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr, Link.Nd.optMtu,
    Link.Nd.optPrefixInfo] at hlink hpre
  -- An option received as it is, meaning what `interpret` reads.
  have kept : ∀ (t : Nat), t = k.val → LinkNdOptions.optionNumber found = t →
      ndp.received_option h found = ok (.Ok found) →
      meaning D found = Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩ →
      Link.Nd.unusableOnEthernet (Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩) = false →
      UnknownSpansOk D found →
      ∃ r, ndp.delivered inst (some rcv) h found = ok r ∧
        ((∃ e, r = .Err e) ↔
          (((LinkNdOptions.headerKind h).usesWithNonce true).contains k.val = true ∧
            Link.Nd.unusableOnEthernet
              (Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩) = true)) ∧
        ∀ o2 d, r = .Ok (o2, d) →
          d = (((LinkNdOptions.headerKind h).usesWithNonce true).contains k.val &&
            !Link.Nd.mustIgnoreConfigured rx (Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩)) ∧
          (d = true → meaning D o2 = Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩) ∧
          UnknownSpansOk D o2 := by
    intro t ht hn hrec hm hus hsp_ok
    refine ⟨_, delivered_kept inst rcv rx hans h D found found hrec, ?_, ?_⟩
    · simp [hus]
    · intro o2 d hr
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hn, ht, hm]
      exact ⟨rfl, fun _ => rfl, hsp_ok⟩
  by_cases k1 : k.val = 1
  · simp only [k1, ↓reduceIte] at hf
    obtain ⟨mac, rfl, hmac⟩ := hf
    have hl : body.length = 6 := by have := hlink (Or.inl k1); omega
    have hi : Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩ =
        .sourceLinkAddr (body.map Link.ofWire) := by
      simp [Link.Nd.interpret, k1, Link.Nd.optSourceLinkAddr]
    exact kept 1 k1.symm rfl rfl (by rw [hi]; simp [meaning, hmac])
      (by simp [hi, Link.Nd.unusableOnEthernet, Link.Nd.ethLinkAddr, hl]) (by intro _ _ h; cases h)
  by_cases k2 : k.val = 2
  · simp only [k2, ↓reduceIte] at hf
    obtain ⟨mac, rfl, hmac⟩ := hf
    have hl : body.length = 6 := by have := hlink (Or.inr (Or.inl k2)); omega
    have hi : Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩ =
        .targetLinkAddr (body.map Link.ofWire) := by
      simp [Link.Nd.interpret, k2, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr]
    exact kept 2 k2.symm rfl rfl (by rw [hi]; simp [meaning, hmac])
      (by simp [hi, Link.Nd.unusableOnEthernet, Link.Nd.ethLinkAddr, hl]) (by intro _ _ h; cases h)
  by_cases k3 : k.val = 3
  · simp only [k3, ↓reduceIte] at hf
    subst hf
    have hu : u.val = 4 := hpre k3
    have hl : body.length = 30 := by omega
    obtain ⟨f0, f1, f2, f3, f4, f5⟩ := prefix_fields body hl
    set P := prefixOf (ndp.option_fixed.PrefixBody.ofBytes (LinkNdFixed.pad 30#usize body))
    by_cases big : 128 < P.prefix_len.val
    · have hi : Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩ =
          .malformed 3 (body.map Link.ofWire) := by
        simp [Link.Nd.interpret, k3, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
          Link.Nd.optPrefixInfo, ← f0, big]
      have hlarge : P.prefix_len > 128#u8 := by scalar_tac
      cases huse : ((LinkNdOptions.headerKind h).usesWithNonce true).contains k.val
      · have hk : (3 : Nat) ∉ (LinkNdOptions.headerKind h).usesWithNonce true := by rw [← k3]; simpa using huse
        have hrec : ndp.received_option h (.PrefixInformation P) = ok (.Ok (.PrefixInformation P)) := by
          simp [ndp.received_option, hlarge, LinkNdOptions.uses_option_spec,
            LinkWire.option_prefix_information_eq, hk]
        refine ⟨_, delivered_kept inst rcv rx hans h D _ _ hrec, by simp, ?_⟩
        intro o2 d hr
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨by simp [LinkNdOptions.optionNumber, Link.Nd.optPrefixInfo, hk],
          fun h => by simp [LinkNdOptions.optionNumber, Link.Nd.optPrefixInfo, hk] at h,
          by intro _ _ h; cases h⟩
      · have hk : (3 : Nat) ∈ (LinkNdOptions.headerKind h).usesWithNonce true := by rw [← k3]; simpa using huse
        obtain ⟨m, hmv, hdel⟩ := delivered_some inst rcv rx hans h (.PrefixInformation P)
        refine ⟨.Err .OptionLength, by rw [hdel]; simp [ndp.received_option, hlarge,
          LinkNdOptions.uses_option_spec, LinkWire.option_prefix_information_eq, hk], ?_, ?_⟩
        · simp [hi, Link.Nd.unusableOnEthernet]
        · intro o2 d hr
          simp at hr
    · have hvalid : P.prefix_len.val ≤ 128 := by omega
      obtain ⟨value, hrec, hval⟩ := LinkNdPrefix.received_prefix_refines h P hvalid
      have hi : Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩ =
          meaning D (.PrefixInformation { P with «prefix» := value }) := by
        have hnb : ¬ Link.byteAt (body.map Link.ofWire) 0 > 128 := by omega
        simp only [Link.Nd.interpret, k3, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
          Link.Nd.optPrefixInfo, show ¬ (3 : Nat) = 1 by decide, show ¬ (3 : Nat) = 2 by decide,
          ↓reduceIte, hu, hnb, ne_eq, not_true_eq_false, or_self, meaning,
          LinkNdOptionRfc.addr_ip6, hval, f0, f1, f2, f3, f4, f5]
      refine ⟨_, delivered_kept inst rcv rx hans h D _ _ hrec, ?_, ?_⟩
      · simp only [reduceCtorEq, exists_false, false_iff, not_and, Bool.not_eq_true]
        intro _
        rw [hi]
        rfl
      · intro o2 d hr
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        refine ⟨?_, fun _ => hi.symm, by intro _ _ h; cases h⟩
        rw [← hi]
        simp [LinkNdOptions.optionNumber, Link.Nd.optPrefixInfo, ← k3]
  by_cases k4 : k.val = 4
  · simp only [k4, ↓reduceIte] at hf
    obtain ⟨sp, rfl, hsp⟩ := hf
    have hi : Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩ =
        .redirectedHeader ((body.drop 6).map Link.ofWire) := by
      simp [Link.Nd.interpret, k4, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
        Link.Nd.optPrefixInfo, Link.Nd.optRedirectedHeader, List.map_drop]
    exact kept 4 k4.symm rfl rfl (by rw [hi]; simp [meaning, hsp])
      (by simp [hi, Link.Nd.unusableOnEthernet]) (by intro _ _ h; cases h)
  by_cases k5 : k.val = 5
  · simp only [k5, ↓reduceIte] at hf
    subst hf
    have hu : u.val = 1 := hlink (Or.inr (Or.inr k5))
    have hl : body.length = 6 := by omega
    have hi : Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩ =
        .mtu (Link.be32At (body.map Link.ofWire) 2) := by
      simp [Link.Nd.interpret, k5, hu, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
        Link.Nd.optPrefixInfo, Link.Nd.optRedirectedHeader, Link.Nd.optMtu]
    exact kept 5 k5.symm rfl rfl (by rw [hi]; simp [meaning, mtu_value body hl])
      (by simp [hi, Link.Nd.unusableOnEthernet]) (by intro _ _ h; cases h)
  · simp only [k1, k2, k3, k4, k5, ↓reduceIte] at hf
    obtain ⟨sp, rfl, hsp, hbounds⟩ := hf
    have hi : Link.Nd.interpret ⟨k.val, u.val, body.map Link.ofWire⟩ =
        .unrecognized k.val (body.map Link.ofWire) := by
      simp [Link.Nd.interpret, k1, k2, k3, k4, k5, Link.Nd.optSourceLinkAddr,
        Link.Nd.optTargetLinkAddr, Link.Nd.optPrefixInfo, Link.Nd.optRedirectedHeader,
        Link.Nd.optMtu]
    exact kept k.val rfl rfl rfl (by rw [hi]; simp [meaning, hsp])
      (by simp [hi, Link.Nd.unusableOnEthernet]) (by intro _ _ h; cases h; exact hbounds)

end LinkNdOptionRead
