import TlsProtoSpec

/-! # The TLS presentation-language grammars are prefix-free

RFC 8446 section 3 builds every structure from fixed-width numbers,
length-prefixed vectors and concatenation. Such encodings are prefix-free:
no valid encoding is a proper prefix of another valid encoding of the same
type. `Grammar.PrefixFree` states this, and `Grammar.PrefixFree.unique`
draws the consequence that a byte string parses to at most one value.

The extension grammars a ClientHello, ServerHello and EncryptedExtensions
carry are proved prefix-free here, so a decoder's value for an extension
is the protocol's only value for it.
-/

namespace Tls

/-- No valid encoding is a prefix of a different valid encoding, and the
rest after a valid encoding is determined. -/
def Grammar.PrefixFree {α : Type} (g : Grammar α) : Prop :=
  ∀ x y s t, g.syn x → g.syn y → g.enc x ++ s = g.enc y ++ t → x = y ∧ s = t

/-- A prefix-free grammar parses a byte string to at most one value. -/
theorem Grammar.PrefixFree.unique {α : Type} {g : Grammar α} (pf : g.PrefixFree)
    {b : Bytes} {x y : α} (hx : g.Parses b x) (hy : g.Parses b y) : x = y :=
  (pf x y [] [] hx.1 hy.1 (by rw [List.append_nil, List.append_nil, hx.2, hy.2])).1

/-! ## Numbers -/

theorem length_be (w n : Nat) : (be w n).length = w := by simp [be]

theorem be_digits {w n m : Nat} (h : be w n = be w m) :
    ∀ i < w, n / 256 ^ i % 256 = m / 256 ^ i % 256 := by
  intro i hi
  have h' := congrArg List.reverse h
  simp only [be, List.map_reverse, List.reverse_reverse] at h'
  have h'' := congrArg (fun l => l[i]?) h'
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at h''
  have h3 := congrArg UInt8.toNat h''
  simpa [UInt8.toNat_ofNat, Nat.mod_mod] using h3

theorem mod_of_digits {w n m : Nat} (h : ∀ i < w, n / 256 ^ i % 256 = m / 256 ^ i % 256) :
    n % 256 ^ w = m % 256 ^ w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul, ih (fun i hi => h i (by omega)), h w (by omega)]

theorem be_inj {w n m : Nat} (hn : n < 256 ^ w) (hm : m < 256 ^ w) (h : be w n = be w m) :
    n = m := by
  have := mod_of_digits (be_digits h)
  rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at this

theorem u8_prefix {x y : UInt8} {s t : Bytes} (h : u8 x ++ s = u8 y ++ t) : x = y ∧ s = t := by
  simpa [u8] using h

theorem u16_prefix {x y : UInt16} {s t : Bytes} (h : u16 x ++ s = u16 y ++ t) :
    x = y ∧ s = t := by
  obtain ⟨hl, hr⟩ := List.append_inj h (by simp [u16, length_be])
  refine ⟨?_, hr⟩
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  exact UInt16.toNat_inj.mp (be_inj (w := 2) (by simpa using hx) (by simpa using hy) hl)

theorem u32_prefix {x y : UInt32} {s t : Bytes} (h : u32 x ++ s = u32 y ++ t) :
    x = y ∧ s = t := by
  obtain ⟨hl, hr⟩ := List.append_inj h (by simp [u32, length_be])
  refine ⟨?_, hr⟩
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  exact UInt32.toNat_inj.mp (be_inj (w := 4) (by simpa using hx) (by simpa using hy) hl)

/-! ## Vectors -/

/-- The length field has room for the ceiling (RFC 8446 section 3.4). -/
abbrev Bound.Fits (r : Bound) : Prop := r.ceiling < 256 ^ lenWidth r.ceiling

theorem vec_prefix {r : Bound} (cap : r.Fits) {a b s t : Bytes}
    (ha : r.Holds a) (hb : r.Holds b) (h : vec r a ++ s = vec r b ++ t) : a = b ∧ s = t := by
  simp only [vec, List.append_assoc] at h
  obtain ⟨hl, rest⟩ := List.append_inj h (by simp [length_be])
  have len : a.length = b.length :=
    be_inj (by have := ha.2; unfold Bound.Fits at cap; omega)
      (by have := hb.2; unfold Bound.Fits at cap; omega) hl
  exact List.append_inj rest len

theorem flatMap_inj {α : Type} {g : Grammar α} (pf : g.PrefixFree)
    (ne : ∀ x, g.syn x → g.enc x ≠ []) :
    ∀ {xs ys : List α}, (∀ x ∈ xs, g.syn x) → (∀ y ∈ ys, g.syn y) →
      xs.flatMap g.enc = ys.flatMap g.enc → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, hy, h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 (ne y (hy y (by simp)))
  | x :: _, [], hx, _, h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (ne x (hx x (by simp)))
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨hxy, rest⟩ := pf x y _ _ (hx x (by simp)) (hy y (by simp)) h
    rw [hxy, flatMap_inj pf ne (fun z hz => hx z (by simp [hz]))
      (fun z hz => hy z (by simp [hz])) rest]

theorem listVec_prefixFree {α : Type} {r : Bound} {g : Grammar α} (cap : r.Fits)
    (pf : g.PrefixFree) (ne : ∀ x, g.syn x → g.enc x ≠ []) : (listVec r g).PrefixFree := by
  intro xs ys s t hx hy h
  obtain ⟨body, rest⟩ := vec_prefix cap hx.2 hy.2 h
  exact ⟨flatMap_inj pf ne hx.1 hy.1 body, rest⟩

theorem opaqueVec_prefixFree {r : Bound} (cap : r.Fits) : (opaqueVec r).PrefixFree :=
  fun _ _ _ _ hx hy h => vec_prefix cap hx hy h

theorem u8Vec_prefixFree {r : Bound} (cap : r.Fits) : (u8Vec r).PrefixFree :=
  fun _ _ _ _ hx hy h => vec_prefix cap hx hy h

theorem u16G_prefixFree : u16G.PrefixFree := fun _ _ _ _ _ _ h => u16_prefix h

theorem u16Vec_prefixFree {r : Bound} (cap : r.Fits) : (u16Vec r).PrefixFree := by
  intro xs ys s t hx hy h
  obtain ⟨body, rest⟩ := vec_prefix cap hx hy h
  refine ⟨flatMap_inj (g := u16G) u16G_prefixFree
    (fun x _ h => by simp [u16G, u16, be] at h) (fun _ _ => trivial) (fun _ _ => trivial) body, rest⟩

theorem opaqueVec_ne {r : Bound} (cap : 0 < lenWidth r.ceiling) (x : Bytes) :
    (opaqueVec r).enc x ≠ [] := by
  simp only [opaqueVec, vec]
  intro h
  have := congrArg List.length (List.append_eq_nil_iff.mp h).1
  simp [length_be] at this
  omega

/-! ## Structures -/

theorem keyShareEntryG_prefixFree : keyShareEntryG.PrefixFree := by
  intro x y s t hx hy h
  simp only [keyShareEntryG, List.append_assoc] at h
  obtain ⟨hg, rest⟩ := u16_prefix h
  obtain ⟨hk, st⟩ := vec_prefix (by decide) hx hy rest
  cases x; cases y
  simp_all

theorem pskIdentityG_prefixFree : pskIdentityG.PrefixFree := by
  intro x y s t hx hy h
  simp only [pskIdentityG, List.append_assoc] at h
  obtain ⟨hi, rest⟩ := vec_prefix (by decide) hx hy h
  obtain ⟨ha, st⟩ := u32_prefix rest
  cases x; cases y
  simp_all

theorem serverNameG_prefixFree : serverNameG.PrefixFree := by
  intro x y s t hx hy h
  simp only [serverNameG, List.append_assoc] at h
  obtain ⟨ht, rest⟩ := u8_prefix h
  obtain ⟨hn, st⟩ := vec_prefix (by decide) hx.1 hy.1 rest
  cases x; cases y
  simp_all

theorem identitiesG_prefixFree : identitiesG.PrefixFree :=
  listVec_prefixFree (by decide) pskIdentityG_prefixFree
    (fun x _ h => by simp [pskIdentityG, u32, be] at h)

theorem bindersG_prefixFree : bindersG.PrefixFree :=
  listVec_prefixFree (by decide) (opaqueVec_prefixFree (by decide))
    (fun x _ => opaqueVec_ne (by decide) x)

theorem offeredPsksG_prefixFree : offeredPsksG.PrefixFree := by
  intro x y s t hx hy h
  simp only [offeredPsksG, List.append_assoc] at h
  obtain ⟨hi, rest⟩ := identitiesG_prefixFree _ _ _ _ hx.1 hy.1 h
  obtain ⟨hb, st⟩ := bindersG_prefixFree _ _ _ _ hx.2 hy.2 rest
  cases x; cases y
  simp_all

/-! ## The extension grammars -/

theorem supportedVersionsCH_prefixFree : supportedVersionsCH.PrefixFree :=
  u16Vec_prefixFree (by decide)

theorem signatureSchemeListG_prefixFree : signatureSchemeListG.PrefixFree :=
  u16Vec_prefixFree (by decide)

theorem namedGroupListG_prefixFree : namedGroupListG.PrefixFree :=
  u16Vec_prefixFree (by decide)

theorem keyShareCH_prefixFree : keyShareCH.PrefixFree :=
  listVec_prefixFree (by decide) keyShareEntryG_prefixFree
    (fun x _ h => by simp [keyShareEntryG, u16, be] at h)

theorem pskModesG_prefixFree : pskModesG.PrefixFree := u8Vec_prefixFree (by decide)

theorem certificateTypesG_prefixFree : certificateTypesG.PrefixFree := u8Vec_prefixFree (by decide)

theorem serverNameListG_prefixFree : serverNameListG.PrefixFree :=
  listVec_prefixFree (by decide) serverNameG_prefixFree
    (fun x _ h => by simp [serverNameG, u8] at h)

theorem protocolNameListG_prefixFree : protocolNameListG.PrefixFree :=
  listVec_prefixFree (by decide) (opaqueVec_prefixFree (by decide))
    (fun x _ => opaqueVec_ne (by decide) x)

theorem keyShareSH_prefixFree : keyShareSH.PrefixFree := keyShareEntryG_prefixFree

theorem supportedVersionsSH_prefixFree : supportedVersionsSH.PrefixFree := u16G_prefixFree

theorem preSharedKeySH_prefixFree : preSharedKeySH.PrefixFree := u16G_prefixFree

theorem keyShareHRR_prefixFree : keyShareHRR.PrefixFree := u16G_prefixFree

/-! ## Extensions and the ClientHello -/

theorem extensionG_prefixFree : extensionG.PrefixFree := by
  intro x y s t hx hy h
  simp only [extensionG, List.append_assoc] at h
  obtain ⟨ht, rest⟩ := u16_prefix h
  obtain ⟨hd, st⟩ := vec_prefix (by decide) hx hy rest
  cases x; cases y
  simp_all

theorem extsG_prefixFree : (extsG ⟨0, 2 ^ 16 - 1⟩).PrefixFree :=
  listVec_prefixFree (by decide) extensionG_prefixFree
    (fun x _ h => by simp [extensionG, u16, be] at h)

/-- RFC 8446 section 4.1.2: a ClientHello encoding names one ClientHello.
(The grammar is not prefix-free, since the extension block may be absent,
but two whole encodings agree only for the same hello.) -/
theorem clientHelloG_inj {x y : ClientHello} (hx : clientHelloG.syn x) (hy : clientHelloG.syn y)
    (h : clientHelloG.enc x = clientHelloG.enc y) : x = y := by
  obtain ⟨v1, r1, s1, c1, m1, e1⟩ := x
  obtain ⟨v2, r2, s2, c2, m2, e2⟩ := y
  obtain ⟨rx, sx, cx, mx, ex⟩ := hx
  obtain ⟨ry, sy, cy, my, ey⟩ := hy
  simp only [clientHelloG, List.append_assoc] at h rx ry ex ey
  obtain ⟨hv, h⟩ := u16_prefix h
  obtain ⟨hr, h⟩ := List.append_inj h (by rw [rx, ry])
  obtain ⟨hs, h⟩ := vec_prefix (by decide) sx sy h
  obtain ⟨hc, h⟩ := vec_prefix (by decide) cx cy h
  obtain ⟨hm, h⟩ := vec_prefix (by decide) mx my h
  have suites := flatMap_inj (g := u16G) u16G_prefixFree
    (fun x _ h => by simp [u16G, u16, be] at h) (fun _ _ => trivial) (fun _ _ => trivial) hc
  have exts : e1 = e2 := by
    cases e1 with
    | none =>
      cases e2 with
      | none => rfl
      | some es => exact absurd h.symm (opaqueVec_ne (r := ⟨0, 2 ^ 16 - 1⟩) (by decide) _)
    | some es =>
      cases e2 with
      | none => exact absurd h (opaqueVec_ne (r := ⟨0, 2 ^ 16 - 1⟩) (by decide) _)
      | some fs =>
        exact congrArg some (extsG_prefixFree es fs [] [] ex ey (by simpa using h)).1
  subst hv hr hs hm suites exts
  rfl


/-- RFC 8446 section 4.1.3: a ServerHello encoding names one ServerHello. -/
theorem serverHelloG_inj {x y : ServerHello} (hx : serverHelloG.syn x) (hy : serverHelloG.syn y)
    (h : serverHelloG.enc x = serverHelloG.enc y) : x = y := by
  obtain ⟨v1, r1, s1, c1, m1, e1⟩ := x
  obtain ⟨v2, r2, s2, c2, m2, e2⟩ := y
  obtain ⟨rx, sx, ex⟩ := hx
  obtain ⟨ry, sy, ey⟩ := hy
  simp only [serverHelloG, List.append_assoc] at h rx ry ex ey
  obtain ⟨hv, h⟩ := u16_prefix h
  obtain ⟨hr, h⟩ := List.append_inj h (by rw [rx, ry])
  obtain ⟨hs, h⟩ := vec_prefix (by decide) sx sy h
  obtain ⟨hc, h⟩ := u16_prefix h
  obtain ⟨hm, h⟩ := u8_prefix h
  have exts : e1 = e2 := by
    cases e1 with
    | none =>
      cases e2 with
      | none => rfl
      | some es => exact absurd h.symm (opaqueVec_ne (r := ⟨0, 2 ^ 16 - 1⟩) (by decide) _)
    | some es =>
      cases e2 with
      | none => exact absurd h (opaqueVec_ne (r := ⟨0, 2 ^ 16 - 1⟩) (by decide) _)
      | some fs =>
        exact congrArg some (extsG_prefixFree es fs [] [] ex ey (by simpa using h)).1
  subst hv hr hs hc hm exts
  rfl

/-! ## Handshake framing -/

/-- RFC 8446 section 4: the handshake framing is prefix-free. A message's
type and 24-bit length fix where it ends in the byte stream. -/
theorem handshakeG_prefixFree : handshakeG.PrefixFree := by
  intro x y s t hx hy h
  simp only [handshakeG, List.append_assoc] at h
  obtain ⟨ht, rest⟩ := u8_prefix h
  obtain ⟨hl, rest'⟩ := List.append_inj rest (by simp [length_be])
  have len : x.body.length = y.body.length :=
    be_inj (w := 3) (by simpa [handshakeG] using hx) (by simpa [handshakeG] using hy) hl
  obtain ⟨hb, st⟩ := List.append_inj rest' len
  cases x; cases y
  simp_all

/-- RFC 8446 sections 4 and 5.1: a handshake byte stream splits into
messages in exactly one way. -/
theorem handshake_stream_unique {ms ns : List Handshake}
    (hm : ∀ m ∈ ms, handshakeG.syn m) (hn : ∀ n ∈ ns, handshakeG.syn n)
    (h : ms.flatMap handshakeG.enc = ns.flatMap handshakeG.enc) : ms = ns :=
  flatMap_inj handshakeG_prefixFree (fun x _ h => by simp [handshakeG, u8] at h) hm hn h


/-- RFC 8446 section 4.6.1: a NewSessionTicket encoding names one ticket. -/
theorem newSessionTicketG_inj {x y : NewSessionTicket} (hx : newSessionTicketG.syn x)
    (hy : newSessionTicketG.syn y) (h : newSessionTicketG.enc x = newSessionTicketG.enc y) :
    x = y := by
  obtain ⟨l1, a1, n1, t1, e1⟩ := x
  obtain ⟨l2, a2, n2, t2, e2⟩ := y
  simp only [newSessionTicketG, List.append_assoc] at h hx hy
  obtain ⟨hl, r1⟩ := u32_prefix h
  obtain ⟨ha, r2⟩ := u32_prefix r1
  obtain ⟨hn, r3⟩ := vec_prefix (by decide) hx.1 hy.1 r2
  obtain ⟨ht, r4⟩ := vec_prefix (by decide) hx.2.1 hy.2.1 r3
  have he := (listVec_prefixFree (r := ⟨0, 2 ^ 16 - 2⟩) (by decide) extensionG_prefixFree
    (fun x _ h => by simp [extensionG, u16, be] at h) e1 e2 [] [] hx.2.2 hy.2.2
    (by simpa [extsG] using r4)).1
  subst hl ha hn ht he
  rfl

/-! ## The other message bodies -/

/-- RFC 8446 section 4.3.1: an EncryptedExtensions encoding names one list. -/
theorem encryptedExtensionsG_inj {x y : List Extension} (hx : encryptedExtensionsG.syn x)
    (hy : encryptedExtensionsG.syn y) (h : encryptedExtensionsG.enc x = encryptedExtensionsG.enc y) :
    x = y :=
  (extsG_prefixFree x y [] [] hx hy (by simpa [encryptedExtensionsG] using h)).1

/-- RFC 8446 section 4.3.2: a CertificateRequest encoding names one request. -/
theorem certificateRequestG_inj {x y : CertificateRequest} (hx : certificateRequestG.syn x)
    (hy : certificateRequestG.syn y) (h : certificateRequestG.enc x = certificateRequestG.enc y) :
    x = y := by
  obtain ⟨c1, e1⟩ := x
  obtain ⟨c2, e2⟩ := y
  simp only [certificateRequestG] at h hx hy
  obtain ⟨hc, r⟩ := vec_prefix (by decide) hx.1 hy.1 h
  have he := (listVec_prefixFree (r := ⟨2, 2 ^ 16 - 1⟩) (by decide) extensionG_prefixFree
    (fun x _ h => by simp [extensionG, u16, be] at h) e1 e2 [] [] hx.2 hy.2
    (by simpa [extsG] using r)).1
  subst hc he
  rfl

/-- RFC 8446 section 4.4.2: certificate entries are prefix-free. -/
theorem certificateEntryG_prefixFree : certificateEntryG.PrefixFree := by
  intro x y s t hx hy h
  obtain ⟨d1, e1⟩ := x
  obtain ⟨d2, e2⟩ := y
  simp only [certificateEntryG, List.append_assoc] at h hx hy
  obtain ⟨hd, r⟩ := vec_prefix (by decide) hx.1 hy.1 h
  obtain ⟨he, st⟩ := extsG_prefixFree e1 e2 s t hx.2 hy.2 (by simpa [extsG] using r)
  subst hd he
  exact ⟨rfl, st⟩

/-- RFC 8446 section 4.4.2: a Certificate encoding names one Certificate. -/
theorem certificateG_inj {x y : Certificate} (hx : certificateG.syn x) (hy : certificateG.syn y)
    (h : certificateG.enc x = certificateG.enc y) : x = y := by
  obtain ⟨c1, l1⟩ := x
  obtain ⟨c2, l2⟩ := y
  simp only [certificateG] at h hx hy
  obtain ⟨hc, r⟩ := vec_prefix (by decide) hx.1 hy.1 h
  have hl := (listVec_prefixFree (r := ⟨0, 2 ^ 24 - 1⟩) (by decide) certificateEntryG_prefixFree
    (fun x _ h => by simp [certificateEntryG, vec, be, lenWidth] at h) l1 l2 [] [] hx.2 hy.2
    (by simpa using r)).1
  subst hc hl
  rfl

/-- RFC 8446 section 4.4.3: a CertificateVerify encoding names one message. -/
theorem certificateVerifyG_inj {x y : CertificateVerify} (hx : certificateVerifyG.syn x)
    (hy : certificateVerifyG.syn y) (h : certificateVerifyG.enc x = certificateVerifyG.enc y) :
    x = y := by
  obtain ⟨a1, s1⟩ := x
  obtain ⟨a2, s2⟩ := y
  simp only [certificateVerifyG] at h hx hy
  obtain ⟨ha, r⟩ := u16_prefix h
  obtain ⟨hs, _⟩ := vec_prefix (s := []) (t := []) (by decide) hx hy (by simpa using r)
  subst ha hs
  rfl

/-- RFC 8446 section 4: a well-formed handshake body is determined by its
type and its encoding. Every body grammar of section 4 is injective on
well-formed values (Finished under any hash, since its encoding is the
verify_data itself). -/
theorem body_inj {h h' : HashAlg} {b m : Body} (hb : Body.syn h b) (hm : Body.syn h' m)
    (ty : b.msgType = m.msgType) (enc : b.enc = m.enc) : b = m := by
  cases b <;> cases m <;>
    simp [Body.msgType, HsType.clientHello, HsType.serverHello, HsType.endOfEarlyData,
      HsType.encryptedExtensions, HsType.certificateRequest, HsType.certificate,
      HsType.certificateVerify, HsType.finished, HsType.newSessionTicket, HsType.keyUpdate] at ty <;>
    simp only [Body.syn, Body.enc] at hb hm enc ⊢
  · exact congrArg _ (clientHelloG_inj hb hm enc)
  · exact congrArg _ (serverHelloG_inj hb hm enc)
  · exact congrArg _ (encryptedExtensionsG_inj hb hm enc)
  · exact congrArg _ (certificateRequestG_inj hb hm enc)
  · exact congrArg _ (certificateG_inj hb hm enc)
  · exact congrArg _ (certificateVerifyG_inj hb hm enc)
  · exact congrArg _ enc
  · exact congrArg _ (newSessionTicketG_inj hb hm enc)
  · simpa [keyUpdateG, u8] using enc

end Tls
