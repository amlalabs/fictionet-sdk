import LinkNdOptionNew
import LinkNdPrefixFacts

/-! # The options `PutOption` writes, read as RFC 4861 reads them

For each option `PutOption::new` encodes, the framed option it writes
(`Link.Nd.RawOption`): it meets the sender rules of RFC 4861 section 4.6
(`Link.Nd.optionSenderOk`), a Prefix Information option exactly when its
fields do, and a receiver reads it back as the option it was given
(`Link.Nd.interpret`). A refusal is for an option no sender may send. -/

open Aeneas Aeneas.Std Result Wire
open fictionet_proto_link fictionet_codec CodecMeaning Library LinkNdOptionWrites LinkNdOptionNew

namespace LinkNdOptionRfc

/-- An address read from its 16 octets. -/
abbrev addr (x : U128) : Link.Nd.Ip6 := Link.Nd.ip6At ((beBytes 16 x.val).map Link.ofWire) 0

/-- The framed option with the given type, length and body octets. -/
abbrev raw (t l : Nat) (body : List U8) : Link.Nd.RawOption := ⟨t, l, body.map Link.ofWire⟩

theorem raw_bytes (t l : Nat) (body : List U8) :
    (Link.Nd.RawOption.bytes (raw t l body)).map Link.toWire = [byte t, byte l] ++ body := by
  simp [Link.Nd.RawOption.bytes, List.map_map, Function.comp_def]

/-- The meaning RFC 4861 section 4.6.2 gives the fields of a Prefix
Information option, the prefix as given. -/
abbrev prefixMeaning (p : ndp.PrefixInformation) : Link.Nd.PrefixInfo :=
  { prefixLength := p.prefix_len.val, onLink := p.on_link, autonomous := p.autonomous,
    validLifetime := Link.Nd.lifetimeOf p.valid_lifetime.val,
    preferredLifetime := Link.Nd.lifetimeOf p.preferred_lifetime.val,
    prefixAddr := addr p.prefix }

/-- What `PutOption` writes for each option, as `Link.Nd.RawOption` reads
it: the sender rules and the meaning. -/
def Meets (bytes : Slice U8) (option : ndp.NdOption) (o : Link.Nd.RawOption) : Prop :=
  match option with
  | .SourceLinkLayer mac => Link.Nd.optionSenderOk o ∧
      Link.Nd.interpret o = .sourceLinkAddr (mac.val.map Link.ofWire)
  | .TargetLinkLayer mac => Link.Nd.optionSenderOk o ∧
      Link.Nd.interpret o = .targetLinkAddr (mac.val.map Link.ofWire)
  | .PrefixInformation p => Link.Nd.optionSenderOk o ∧
      Link.Nd.interpret o = .prefixInfo (prefixMeaning p)
  | .RedirectedHeader s => Link.Nd.optionSenderOk o ∧
      Link.Nd.interpret o = .redirectedHeader ((spanOf s bytes).map Link.ofWire)
  | .Mtu m => Link.Nd.optionSenderOk o ∧ Link.Nd.interpret o = .mtu m.val
  | .Unknown k s => Link.Nd.optionSenderOk o ∧
      Link.Nd.interpret o = .unrecognized k.val ((spanOf s bytes).map Link.ofWire)

/-- Why `PutOption` may refuse an option: no sender may send it. -/
def Refused (bytes : Slice U8) (option : ndp.NdOption) : Prop :=
  match option with
  | .PrefixInformation p => ∀ o, Link.Nd.optionSenderOk o →
      Link.Nd.interpret o ≠ .prefixInfo (prefixMeaning p)
  | .RedirectedHeader s => s.start.val ≤ s.end.val → s.end.val ≤ bytes.val.length →
      ∀ o, Link.Nd.optionSenderOk o →
        Link.Nd.interpret o ≠ .redirectedHeader ((spanOf s bytes).map Link.ofWire)
  | .Unknown k s => s.start.val ≤ s.end.val → s.end.val ≤ bytes.val.length →
      ∀ o, Link.Nd.optionSenderOk o →
        Link.Nd.interpret o ≠ .unrecognized k.val ((spanOf s bytes).map Link.ofWire)
  | _ => False

theorem link_meets (t : Nat) (mac : Std.Array U8 6#usize) (ht : t = 1 ∨ t = 2) :
    Link.Nd.optionSenderOk (raw t 1 mac.val) ∧
      Link.Nd.interpret (raw t 1 mac.val) =
        if t = 1 then .sourceLinkAddr (mac.val.map Link.ofWire)
        else .targetLinkAddr (mac.val.map Link.ofWire) := by
  have hl : mac.val.length = 6 := by simp
  rcases ht with rfl | rfl <;>
    simp [Link.Nd.optionSenderOk, Link.Nd.interpret, hl, Link.Nd.optSourceLinkAddr,
      Link.Nd.optTargetLinkAddr, Link.Nd.optPrefixInfo, Link.Nd.optRedirectedHeader,
      Link.Nd.optMtu]

theorem mtu_meets (m : U32) :
    Link.Nd.optionSenderOk (raw 5 1 (beBytes 2 0 ++ beBytes 4 m.val)) ∧
      Link.Nd.interpret (raw 5 1 (beBytes 2 0 ++ beBytes 4 m.val)) = .mtu m.val := by
  have hm : m.val < 4294967296 := by scalar_tac
  constructor
  · simp only [Link.Nd.optionSenderOk, Link.Nd.optSourceLinkAddr,
      Link.Nd.optTargetLinkAddr, Link.Nd.optPrefixInfo, Link.Nd.optRedirectedHeader,
      Link.Nd.optMtu]
    refine ⟨by decide, by decide, by decide, by simp, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨by simp, ?_, ?_⟩⟩ <;>
      octets
  · simp only [Link.Nd.interpret, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
      Link.Nd.optPrefixInfo, Link.Nd.optRedirectedHeader, Link.Nd.optMtu]
    simp only [show ¬ (5 : Nat) = 1 by decide, show ¬ (5 : Nat) = 2 by decide,
      show ¬ (5 : Nat) = 3 by decide, show ¬ (5 : Nat) = 4 by decide, ↓reduceIte, ne_eq,
      not_true_eq_false]
    congr 1
    octets
    exact LinkNdEmitRfc.be32_number _ hm

/-- The Prefix Information body `PutOption` writes. -/
abbrev prefixOctets (p : ndp.PrefixInformation) : List U8 :=
  [p.prefix_len, LinkNdFixed.raFlags p.on_link p.autonomous] ++
    (beBytes 4 p.valid_lifetime.val ++ (beBytes 4 p.preferred_lifetime.val ++
      (beBytes 4 0 ++ beBytes 16 p.prefix.val)))

theorem prefix_meets (p : ndp.PrefixInformation) :
    (Link.Nd.optionSenderOk (raw 3 4 (prefixOctets p)) ↔ p.prefix_len.val ≤ 128 ∧
        Link.Nd.maskPrefix (addr p.prefix) p.prefix_len.val = addr p.prefix ∧
        p.preferred_lifetime.val ≤ p.valid_lifetime.val) ∧
      (p.prefix_len.val ≤ 128 → Link.Nd.interpret (raw 3 4 (prefixOctets p)) = .prefixInfo
        { prefixLength := p.prefix_len.val, onLink := p.on_link, autonomous := p.autonomous,
          validLifetime := Link.Nd.lifetimeOf p.valid_lifetime.val,
          preferredLifetime := Link.Nd.lifetimeOf p.preferred_lifetime.val,
          prefixAddr := Link.Nd.maskPrefix (addr p.prefix) p.prefix_len.val }) := by
  have hv : p.valid_lifetime.val < 4294967296 := by scalar_tac
  have hp : p.preferred_lifetime.val < 4294967296 := by scalar_tac
  have hf := LinkNdEmitRfc.raFlags_val p.on_link p.autonomous
  have hlen : (prefixOctets p).map Link.ofWire = (prefixOctets p).map Link.ofWire := rfl
  have b0 : Link.byteAt ((prefixOctets p).map Link.ofWire) 0 = p.prefix_len.val := by octets
  have b1 : Link.byteAt ((prefixOctets p).map Link.ofWire) 1 =
      (if p.on_link then 128 else 0) + (if p.autonomous then 64 else 0) := by
    octets
    exact hf
  have b2 : Link.be32At ((prefixOctets p).map Link.ofWire) 2 = p.valid_lifetime.val := by
    octets
    exact LinkNdEmitRfc.be32_number _ hv
  have b6 : Link.be32At ((prefixOctets p).map Link.ofWire) 6 = p.preferred_lifetime.val := by
    octets
    exact LinkNdEmitRfc.be32_number _ hp
  have res : ∀ i, 10 ≤ i → i < 14 → Link.byteAt ((prefixOctets p).map Link.ofWire) i = 0 := by
    intro i h1 h2
    interval_cases i <;> octets
  have a14 : Link.Nd.ip6At ((prefixOctets p).map Link.ofWire) 14 = addr p.prefix := by
    simpa using LinkNdEmitRfc.ip6At_at ([p.prefix_len, LinkNdFixed.raFlags p.on_link p.autonomous] ++
      beBytes 4 p.valid_lifetime.val ++ beBytes 4 p.preferred_lifetime.val ++ beBytes 4 0) []
      p.prefix
  have hl : ((prefixOctets p).map Link.ofWire).length = 30 := by simp
  have f64 : ((if p.on_link then 128 else 0) + (if p.autonomous then 64 else 0)) % 64 = 0 := by
    cases p.on_link <;> cases p.autonomous <;> rfl
  constructor
  · simp only [Link.Nd.optionSenderOk, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
      Link.Nd.optPrefixInfo, Link.Nd.optRedirectedHeader, Link.Nd.optMtu, b0, b1, b2, b6, a14, hl,
      f64]
    constructor
    · rintro ⟨-, -, -, -, -, h3, -, -⟩
      obtain ⟨-, hle, -, -, hm, hpv⟩ := h3 trivial
      exact ⟨hle, hm, hpv⟩
    · rintro ⟨hle, hm, hpv⟩
      refine ⟨by decide, by decide, by decide, trivial, fun h => absurd h (by decide),
        fun _ => ⟨trivial, hle, trivial, res, hm, hpv⟩, fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩
  · intro hle
    simp only [Link.Nd.interpret, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
      Link.Nd.optPrefixInfo, show ¬ (3 : Nat) = 1 by decide, show ¬ (3 : Nat) = 2 by decide,
      ↓reduceIte, b0, b1, b2, b6, a14]
    split
    · rename_i hc
      exfalso
      simp only [ne_eq, not_true_eq_false, false_or] at hc
      omega
    congr 1
    congr 1
    · cases p.on_link <;> cases p.autonomous <;> rfl
    · cases p.on_link <;> cases p.autonomous <;> rfl

/-- The Redirected Header body `PutOption` writes. -/
abbrev redirectOctets (data : List U8) : List U8 := (beBytes 2 0 ++ beBytes 4 0) ++ data

theorem redirect_meets (units : U8) (data : List U8) (hu : 8 * units.val = data.length + 8) :
    Link.Nd.optionSenderOk (raw 4 units.val (redirectOctets data)) ∧
      Link.Nd.interpret (raw 4 units.val (redirectOctets data)) =
        .redirectedHeader (data.map Link.ofWire) := by
  have hb : units.val < 256 := by scalar_tac
  constructor
  · simp only [Link.Nd.optionSenderOk, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
      Link.Nd.optPrefixInfo, Link.Nd.optRedirectedHeader, Link.Nd.optMtu]
    refine ⟨by decide, by omega, hb, by simp; omega, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun _ i hi => ?_, fun h => absurd h (by decide)⟩
    interval_cases i <;> octets
  · simp only [Link.Nd.interpret, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
      Link.Nd.optPrefixInfo, Link.Nd.optRedirectedHeader, show ¬ (4 : Nat) = 1 by decide,
      show ¬ (4 : Nat) = 2 by decide, show ¬ (4 : Nat) = 3 by decide, ↓reduceIte]
    simp [beBytes]

theorem unknown_meets (k units : U8) (data : List U8) (hk : ¬ (1 ≤ k.val ∧ k.val ≤ 5))
    (hu : 8 * units.val = data.length + 2) :
    Link.Nd.optionSenderOk (raw k.val units.val data) ∧
      Link.Nd.interpret (raw k.val units.val data) = .unrecognized k.val (data.map Link.ofWire) := by
  have hb : units.val < 256 := by scalar_tac
  have hkb : k.val < 256 := by scalar_tac
  have h1 : k.val ≠ 1 := by omega
  have h2 : k.val ≠ 2 := by omega
  have h3 : k.val ≠ 3 := by omega
  have h4 : k.val ≠ 4 := by omega
  have h5 : k.val ≠ 5 := by omega
  constructor
  · simp only [Link.Nd.optionSenderOk, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
      Link.Nd.optPrefixInfo, Link.Nd.optRedirectedHeader, Link.Nd.optMtu]
    refine ⟨hkb, by omega, hb, by simp; omega, fun h => by omega, fun h => absurd h h3,
      fun h => absurd h h4, fun h => absurd h h5⟩
  · simp [Link.Nd.interpret, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
      Link.Nd.optPrefixInfo, Link.Nd.optRedirectedHeader, Link.Nd.optMtu, h1, h2, h3, h4, h5]

/-- The option type a receiver reads a framed option as. -/
theorem interpret_cases (o : Link.Nd.RawOption) :
    (o.type = 1 ∧ Link.Nd.interpret o = .sourceLinkAddr o.body) ∨
    (o.type = 2 ∧ Link.Nd.interpret o = .targetLinkAddr o.body) ∨
    (o.type = 3 ∧ ((∃ q, Link.Nd.interpret o = .prefixInfo q) ∨
      Link.Nd.interpret o = .malformed 3 o.body)) ∨
    (o.type = 4 ∧ Link.Nd.interpret o = .redirectedHeader (o.body.drop 6)) ∨
    (o.type = 5 ∧ ((∃ v, Link.Nd.interpret o = .mtu v) ∨
      Link.Nd.interpret o = .malformed 5 o.body)) ∨
    (¬ (1 ≤ o.type ∧ o.type ≤ 5) ∧ Link.Nd.interpret o = .unrecognized o.type o.body) := by
  unfold Link.Nd.interpret
  simp only [Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr, Link.Nd.optPrefixInfo,
    Link.Nd.optRedirectedHeader, Link.Nd.optMtu]
  by_cases t1 : o.type = 1
  · simp [t1]
  by_cases t2 : o.type = 2
  · simp [t2]
  by_cases t3 : o.type = 3
  · simp only [t3, ↓reduceIte, show ¬ (3 : Nat) = 1 by decide, show ¬ (3 : Nat) = 2 by decide]
    right; right; left
    refine ⟨trivial, ?_⟩
    split
    · exact Or.inr rfl
    · exact Or.inl ⟨_, rfl⟩
  by_cases t4 : o.type = 4
  · simp [t4]
  by_cases t5 : o.type = 5
  · simp only [t5, ↓reduceIte, show ¬ (5 : Nat) = 1 by decide, show ¬ (5 : Nat) = 2 by decide,
      show ¬ (5 : Nat) = 3 by decide, show ¬ (5 : Nat) = 4 by decide]
    right; right; right; right; left
    refine ⟨trivial, ?_⟩
    split
    · exact Or.inr rfl
    · exact Or.inl ⟨_, rfl⟩
  · simp only [t1, t2, t3, t4, t5, ↓reduceIte]
    right; right; right; right; right
    exact ⟨by omega, trivial⟩

/-- A sendable option a receiver reads as a Redirected Header has a body of
six octets and whole units of data. -/
theorem redirect_inverse (o : Link.Nd.RawOption) (x : Link.Bytes) (hok : Link.Nd.optionSenderOk o)
    (hi : Link.Nd.interpret o = .redirectedHeader x) :
    x.length % 8 = 0 ∧ (x.length + 8) / 8 ≤ 255 := by
  obtain ⟨-, hl1, hl2, hbody, -⟩ := hok
  rcases interpret_cases o with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, ⟨q, h⟩ | h⟩ | ⟨-, h⟩ | ⟨-, ⟨v, h⟩ | h⟩ | ⟨-, h⟩ <;>
    rw [h] at hi <;> try cases hi
  simp only [List.length_drop]
  omega

/-- A sendable option a receiver reads as unrecognized has a type no
defined option has, and a body of whole units less its two octets. -/
theorem unknown_inverse (o : Link.Nd.RawOption) (t : Nat) (x : Link.Bytes)
    (hok : Link.Nd.optionSenderOk o) (hi : Link.Nd.interpret o = .unrecognized t x) :
    ¬ (1 ≤ t ∧ t ≤ 5) ∧ (x.length + 2) % 8 = 0 ∧ (x.length + 2) / 8 ≤ 255 := by
  obtain ⟨-, hl1, hl2, hbody, -⟩ := hok
  rcases interpret_cases o with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, ⟨q, h⟩ | h⟩ | ⟨-, h⟩ | ⟨-, ⟨v, h⟩ | h⟩ |
    ⟨ht, h⟩ <;> rw [h] at hi <;> try cases hi
  refine ⟨ht, ?_, ?_⟩ <;> omega

theorem byte_u8 (x : U8) : byte x.val = x := byte_val_self x

/-- An address read from its 16 octets is `LinkWire.ip6` of its number. -/
theorem addr_ip6 (x : U128) : addr x = LinkWire.ip6 x.val := by
  apply Vector.ext
  intro i hi
  simp [Link.Nd.ip6At, LinkWire.ip6, List.getD_eq_getElem?_getD]

/-- A lifetime field's meaning names its value (RFC 4861 section 4.6.2). -/
theorem lifetimeOf_inj {a b : Nat} (h : Link.Nd.lifetimeOf a = Link.Nd.lifetimeOf b) : a = b := by
  unfold Link.Nd.lifetimeOf at h
  split at h <;> split at h <;> simp_all

/-- A sendable option a receiver reads as Prefix Information: a Prefix
Length of at most 128, no prefix bit after it, and a Preferred Lifetime no
greater than the Valid Lifetime. -/
theorem prefix_inverse (o : Link.Nd.RawOption) (q : Link.Nd.PrefixInfo)
    (hok : Link.Nd.optionSenderOk o) (hi : Link.Nd.interpret o = .prefixInfo q) :
    q.prefixLength ≤ 128 ∧ Link.Nd.maskPrefix q.prefixAddr q.prefixLength = q.prefixAddr ∧
      ∃ v pr, q.validLifetime = Link.Nd.lifetimeOf v ∧
        q.preferredLifetime = Link.Nd.lifetimeOf pr ∧ pr ≤ v := by
  obtain ⟨-, -, -, -, -, hprefix, -, -⟩ := hok
  have h3 : o.type = 3 := by
    rcases interpret_cases o with ⟨-, h⟩ | ⟨-, h⟩ | ⟨ht, -⟩ | ⟨-, h⟩ | ⟨-, ⟨v, h⟩ | h⟩ | ⟨-, h⟩
    · rw [h] at hi; cases hi
    · rw [h] at hi; cases hi
    · exact ht
    · rw [h] at hi; cases hi
    · rw [h] at hi; cases hi
    · rw [h] at hi; cases hi
    · rw [h] at hi; cases hi
  obtain ⟨-, hle, -, -, hmask, hlife⟩ := hprefix h3
  by_cases hc : o.len ≠ 4 ∨ Link.byteAt o.body 0 > 128
  · have hm : Link.Nd.interpret o = .malformed 3 o.body := by
      simp only [Link.Nd.interpret, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
        Link.Nd.optPrefixInfo, h3, show ¬ (3 : Nat) = 1 by decide,
        show ¬ (3 : Nat) = 2 by decide, ↓reduceIte, hc]
    rw [hm] at hi
    cases hi
  · have hp : Link.Nd.interpret o = .prefixInfo
        { prefixLength := Link.byteAt o.body 0
          onLink := Link.byteAt o.body 1 / 128 % 2 == 1
          autonomous := Link.byteAt o.body 1 / 64 % 2 == 1
          validLifetime := Link.Nd.lifetimeOf (Link.be32At o.body 2)
          preferredLifetime := Link.Nd.lifetimeOf (Link.be32At o.body 6)
          prefixAddr := Link.Nd.maskPrefix (Link.Nd.ip6At o.body 14) (Link.byteAt o.body 0) } := by
      simp only [Link.Nd.interpret, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
        Link.Nd.optPrefixInfo, h3, show ¬ (3 : Nat) = 1 by decide,
        show ¬ (3 : Nat) = 2 by decide, ↓reduceIte, hc]
    rw [hp] at hi
    cases hi
    exact ⟨hle, by rw [hmask, hmask], _, _, rfl, rfl, hlife⟩

/-- The fields of the Prefix Information body `PutOption` checks, and the
conditions RFC 4861 section 4.6.2 puts on them, for a given option. -/
theorem prefix_sendable_iff (p : ndp.PrefixInformation) :
    ndp.option_fixed.sent_prefix (prefixBody p) = ok (.Ok ()) ↔
      (p.prefix_len.val ≤ 128 ∧ Link.Nd.maskPrefix (addr p.prefix) p.prefix_len.val = addr p.prefix ∧
        p.preferred_lifetime.val ≤ p.valid_lifetime.val) := by
  have hf : (prefixBody p).flags.val % 64 = 0 := by
    have := LinkNdEmitRfc.raFlags_val p.on_link p.autonomous
    show (LinkNdFixed.raFlags p.on_link p.autonomous).val % 64 = 0
    rw [this]
    cases p.on_link <;> cases p.autonomous <;> rfl
  have hr : (LinkPz.num32 (prefixBody p).reserved).val = 0 := by
    simp [prefixBody]
  have hv : LinkNdSender.prefixValue (prefixBody p) = p.prefix.val := by
    simp [LinkNdSender.prefixValue, prefixBody, LinkNdSender.be128_from_to]
  have hn : p.prefix.val < 2 ^ 128 := by scalar_tac
  rw [LinkNdSender.sent_prefix_ok_iff _ hf hr, hv]
  simp only [prefixBody, LinkPz.num32_to]
  constructor
  · rintro ⟨hle, hbits, hlife⟩
    exact ⟨hle, by rw [addr_ip6]; exact (LinkNdPrefixFacts.maskPrefix_ip6_self _ _ hle hn).mpr hbits,
      hlife⟩
  · rintro ⟨hle, hmask, hlife⟩
    exact ⟨hle, (LinkNdPrefixFacts.maskPrefix_ip6_self _ _ hle hn).mp (by rw [← addr_ip6]; exact hmask),
      hlife⟩

/-- What `PutOption` does with a Prefix Information option: an option
that meets the sender rules and means what it was given, or, when no
sendable option means that, a refusal. -/
theorem prefix_put (p : ndp.PrefixInformation) (bytes : Slice U8) :
    ∃ r, ndp.PutOption.new (.PrefixInformation p) bytes = ok r ∧
      match r with
      | .Ok e => ∃ o, Writes putI e ((Link.Nd.RawOption.bytes o).map Link.toWire) ∧
          Meets bytes (.PrefixInformation p) o
      | .Err _ => Refused bytes (.PrefixInformation p) := by
  obtain ⟨r, he, hr⟩ := new_prefix p bytes
  refine ⟨r, he, ?_⟩
  obtain ⟨hok, hmeaning⟩ := prefix_meets p
  cases r with
  | Ok e =>
    obtain ⟨hs, hl⟩ := hr
    obtain ⟨hle, hmask, hlife⟩ := (prefix_sendable_iff p).mp hs
    refine ⟨raw 3 4 (prefixOctets p), put_writes e _ ?_, ?_⟩
    · rw [raw_bytes]; exact hl
    · show _ ∧ _
      refine ⟨hok.mpr ⟨hle, hmask, hlife⟩, ?_⟩
      rw [hmeaning hle, hmask]
  | Err err =>
    intro o hsend hi
    obtain ⟨hle, hmask, v, pr, hvl, hpl, hlife⟩ := prefix_inverse o _ hsend hi
    have hvv : p.valid_lifetime.val = v := lifetimeOf_inj hvl
    have hpp : p.preferred_lifetime.val = pr := lifetimeOf_inj hpl
    have hs := (prefix_sendable_iff p).mpr ⟨hle, hmask, by omega⟩
    rw [hr] at hs
    simp at hs

/-- `PutOption::new`, for every option: an emitter that writes a framed
option that `Meets` says, or a refusal that `Refused` says. -/
theorem put_option (option : ndp.NdOption) (bytes : Slice U8) :
    ∃ r, ndp.PutOption.new option bytes = ok r ∧
      match r with
      | .Ok e => ∃ o, Writes putI e ((Link.Nd.RawOption.bytes o).map Link.toWire) ∧
          Meets bytes option o
      | .Err _ => Refused bytes option := by
  cases option with
  | SourceLinkLayer mac =>
    obtain ⟨e, he, hl⟩ := new_link_source mac bytes
    refine ⟨_, he, raw 1 1 mac.val, put_writes e _ ?_, ?_⟩
    · rw [raw_bytes]; exact hl
    · show _ ∧ _
      simpa using link_meets 1 mac (Or.inl rfl)
  | TargetLinkLayer mac =>
    obtain ⟨e, he, hl⟩ := new_link_target mac bytes
    refine ⟨_, he, raw 2 1 mac.val, put_writes e _ ?_, ?_⟩
    · rw [raw_bytes]; exact hl
    · show _ ∧ _
      simpa using link_meets 2 mac (Or.inr rfl)
  | PrefixInformation p => exact prefix_put p bytes
  | Mtu m =>
    obtain ⟨e, he, hl⟩ := new_mtu m bytes
    refine ⟨_, he, raw 5 1 (beBytes 2 0 ++ beBytes 4 m.val), put_writes e _ ?_, mtu_meets m⟩
    rw [raw_bytes]; exact hl
  | RedirectedHeader sp =>
    obtain ⟨r, he, hr⟩ := new_redirected sp bytes
    refine ⟨r, he, ?_⟩
    cases r with
    | Ok e =>
      obtain ⟨units, hu, hl⟩ := hr
      refine ⟨raw 4 units.val (redirectOctets (spanOf sp bytes)), put_writes e _ ?_,
        redirect_meets units _ hu⟩
      rw [raw_bytes, byte_u8, show byte 4 = 4#u8 from rfl]
      simpa only [List.append_assoc] using hl
    | Err _ =>
      intro h1 h2 o hok hi
      have hx := redirect_inverse o _ hok hi
      simp only [List.length_map] at hx
      rcases hr h1 h2 with h | h <;> omega
  | Unknown k sp =>
    obtain ⟨r, he, hr⟩ := new_unknown k sp bytes
    refine ⟨r, he, ?_⟩
    cases r with
    | Ok e =>
      obtain ⟨hk, units, hu, hl⟩ := hr
      refine ⟨raw k.val units.val (spanOf sp bytes), put_writes e _ ?_,
        unknown_meets k units _ hk hu⟩
      rw [raw_bytes, byte_u8, byte_u8]
      exact hl
    | Err _ =>
      intro h1 h2 o hok hi
      have hx := unknown_inverse o _ _ hok hi
      simp only [List.length_map] at hx
      rcases hr h1 h2 with h | h | h <;> omega

end LinkNdOptionRfc
