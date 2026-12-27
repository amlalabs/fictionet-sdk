import LinkNdOptionRfc

/-! # What an option's meaning says about its octets

`Link.Nd.interpret` reads a framed option by its type. These lemmas go the
other way: from the meaning a receiver reads (and, where the option's
length matters, the sender rules `Link.Nd.optionSenderOk`), the type,
length and body octets of the option. They are about the spec only, and
let a theorem about what `PutOption::new` writes (`LinkRfc.nd_put_option_rfc`,
stated through `interpret`) be turned into a theorem about any rule of
RFC 4861 that reads the option's octets. -/

namespace LinkNdOptionInverse

open LinkNdOptionRfc

/-- An option read as a Source Link-Layer Address has type 1, and its body
is the address. -/
theorem source_inverse (o : Link.Nd.RawOption) (x : Link.Bytes)
    (hi : Link.Nd.interpret o = .sourceLinkAddr x) :
    o.type = Link.Nd.optSourceLinkAddr ∧ o.body = x := by
  rcases interpret_cases o with ⟨ht, h⟩ | ⟨-, h⟩ | ⟨-, ⟨q, h⟩ | h⟩ | ⟨-, h⟩ |
    ⟨-, ⟨v, h⟩ | h⟩ | ⟨-, h⟩ <;> rw [h] at hi <;> try cases hi
  exact ⟨ht, rfl⟩

/-- An option read as a Target Link-Layer Address has type 2, and its body
is the address. -/
theorem target_inverse (o : Link.Nd.RawOption) (x : Link.Bytes)
    (hi : Link.Nd.interpret o = .targetLinkAddr x) :
    o.type = Link.Nd.optTargetLinkAddr ∧ o.body = x := by
  rcases interpret_cases o with ⟨-, h⟩ | ⟨ht, h⟩ | ⟨-, ⟨q, h⟩ | h⟩ | ⟨-, h⟩ |
    ⟨-, ⟨v, h⟩ | h⟩ | ⟨-, h⟩ <;> rw [h] at hi <;> try cases hi
  exact ⟨ht, rfl⟩

/-- An option read as Prefix Information has type 3. -/
theorem prefix_type (o : Link.Nd.RawOption) (q : Link.Nd.PrefixInfo)
    (hi : Link.Nd.interpret o = .prefixInfo q) : o.type = Link.Nd.optPrefixInfo := by
  rcases interpret_cases o with ⟨-, h⟩ | ⟨-, h⟩ | ⟨ht, -⟩ | ⟨-, h⟩ |
    ⟨-, ⟨v, h⟩ | h⟩ | ⟨-, h⟩
  all_goals first | exact ht | (rw [h] at hi; cases hi)

/-- A sendable option read as Prefix Information has type 3, its Prefix
Length in body octet 0 and its prefix in body octets 14 to 29 (RFC 4861
section 4.6.2): the sender rules leave no bit after the Prefix Length, so
the prefix a receiver reads is the one in the octets. -/
theorem prefix_fields (o : Link.Nd.RawOption) (q : Link.Nd.PrefixInfo)
    (hok : Link.Nd.optionSenderOk o) (hi : Link.Nd.interpret o = .prefixInfo q) :
    o.type = Link.Nd.optPrefixInfo ∧ Link.byteAt o.body 0 = q.prefixLength ∧
      Link.Nd.ip6At o.body 14 = q.prefixAddr := by
  obtain ⟨-, -, -, -, -, hprefix, -, -⟩ := hok
  have h3 : o.type = 3 := prefix_type o q hi
  obtain ⟨-, -, -, -, hmask, -⟩ := hprefix h3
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
    exact ⟨h3, rfl, hmask.symm⟩

/-- A sendable option read as a Redirected Header has type 4, the quoted
octets after its six reserved octets, and a Length of the eight octets
before them and the quote, in units of 8 octets (RFC 4861 section 4.6.3). -/
theorem redirect_fields (o : Link.Nd.RawOption) (x : Link.Bytes)
    (hok : Link.Nd.optionSenderOk o) (hi : Link.Nd.interpret o = .redirectedHeader x) :
    o.type = Link.Nd.optRedirectedHeader ∧ o.body.drop 6 = x ∧ 8 * o.len = x.length + 8 := by
  obtain ⟨-, hl1, -, hbody, -⟩ := hok
  rcases interpret_cases o with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, ⟨q, h⟩ | h⟩ | ⟨ht, h⟩ |
    ⟨-, ⟨v, h⟩ | h⟩ | ⟨-, h⟩ <;> rw [h] at hi <;> try cases hi
  refine ⟨ht, rfl, ?_⟩
  simp only [List.length_drop]
  omega

/-- An option read as an MTU option has type 5. -/
theorem mtu_type (o : Link.Nd.RawOption) (v : Nat)
    (hi : Link.Nd.interpret o = .mtu v) : o.type = Link.Nd.optMtu := by
  rcases interpret_cases o with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, ⟨q, h⟩ | h⟩ | ⟨-, h⟩ |
    ⟨ht, -⟩ | ⟨-, h⟩
  all_goals first | exact ht | (rw [h] at hi; cases hi)

/-- An option read as unrecognized of type `t` has type `t`, which is none
of the five types RFC 4861 defines. -/
theorem unknown_type (o : Link.Nd.RawOption) (t : Nat) (x : Link.Bytes)
    (hi : Link.Nd.interpret o = .unrecognized t x) : o.type = t ∧ ¬ (1 ≤ t ∧ t ≤ 5) := by
  rcases interpret_cases o with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, ⟨q, h⟩ | h⟩ | ⟨-, h⟩ |
    ⟨-, ⟨v, h⟩ | h⟩ | ⟨ht, h⟩ <;> rw [h] at hi <;> try cases hi
  exact ⟨rfl, ht⟩

end LinkNdOptionInverse
