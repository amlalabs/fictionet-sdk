import QuicHeaderProtection

/-!
# QUIC packet headers on the wire: one meaning

RFC 9000 section 17 gives the layout of every packet (`PacketImage`): the
first byte, the Version, the connection IDs, the type-specific fields, the
Length, the Packet Number and the payload. This file proves that the layout
leaves no choice: bytes that are the image of a packet are the image of
exactly one packet, with one Packet Number offset (`packetImage_unique`),
whatever kind of packet each reading takes them for.
-/

namespace QuicSpec.PacketWire

open QuicSpec

/-! ## Bytes -/

theorem ofNat_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : UInt8.ofNat a = UInt8.ofNat b) :
    a = b := by
  have := congrArg UInt8.toNat h
  simp only [UInt8.toNat_ofNat', Nat.reducePow] at this
  omega

theorem toNat_ofNat_lt {a : Nat} (ha : a < 256) : (UInt8.ofNat a).toNat = a := by
  simp only [UInt8.toNat_ofNat', Nat.reducePow]
  omega

theorem toWire_beBytes (k n : Nat) : toWire (beBytes k n) = Wire.beBytes k n := by
  simp only [toWire, beBytes, List.map_map]
  conv => rhs; rw [← List.map_id (Wire.beBytes k n)]
  rfl

@[simp] theorem length_beBytes (k n : Nat) : (beBytes k n).length = k := by
  simp [beBytes]

theorem beNat_beBytes (k n : Nat) : beNat (beBytes k n) = n % 256 ^ k := by
  rw [beNat, toWire_beBytes, Wire.beNat_beBytes]

/-- A big-endian number below `256 ^ k` has one `k`-byte encoding. -/
theorem beBytes_inj {k a b : Nat} (ha : a < 256 ^ k) (hb : b < 256 ^ k)
    (h : beBytes k a = beBytes k b) : a = b := by
  have := congrArg beNat h
  rwa [beNat_beBytes, beNat_beBytes, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- Two appended pairs whose first parts have the same length are the same
pairs. -/
theorem append_inj_len {a b c d : Bytes} (h : a ++ c = b ++ d) (len : a.length = b.length) :
    a = b ∧ c = d :=
  List.append_inj h len

/-- A one-byte length followed by that many bytes, as the connection ID
fields are written (17.2): the length byte fixes the field. -/
theorem lenPrefixed_inj {a b r r' : Bytes} (ha : a.length < 256) (hb : b.length < 256)
    (h : UInt8.ofNat a.length :: (a ++ r) = UInt8.ofNat b.length :: (b ++ r')) : a = b ∧ r = r' := by
  simp only [List.cons.injEq] at h
  have len := ofNat_inj ha hb h.1
  exact List.append_inj h.2 len

/-! ## Short headers (17.3.1) -/

/-- The first byte of a 1-RTT packet (17.3.1, Figure 19). -/
def shortByte0 (spin : Bool) (r : Nat) (kp : Bool) (pnLen : Nat) : Nat :=
  0x40 + 0x20 * spin.toNat + 8 * r + 4 * kp.toNat + (pnLen - 1)

theorem shortByte0_lt {spin kp : Bool} {r pnLen : Nat} (hr : r < 4) (h1 : 1 ≤ pnLen) (h4 : pnLen ≤ 4) :
    64 ≤ shortByte0 spin r kp pnLen ∧ shortByte0 spin r kp pnLen < 128 := by
  unfold shortByte0
  cases spin <;> cases kp <;> simp <;> omega

theorem shortByte0_inj {spin kp spin' kp' : Bool} {r pnLen r' pnLen' : Nat} (hr : r < 4)
    (h1 : 1 ≤ pnLen) (h4 : pnLen ≤ 4) (hr' : r' < 4) (h1' : 1 ≤ pnLen') (h4' : pnLen' ≤ 4)
    (h : shortByte0 spin r kp pnLen = shortByte0 spin' r' kp' pnLen') :
    spin = spin' ∧ r = r' ∧ kp = kp' ∧ pnLen = pnLen' := by
  unfold shortByte0 at h
  cases spin <;> cases kp <;> cases spin' <;> cases kp' <;> simp at h ⊢ <;> omega

/-! ## Long headers (17.2) -/

/-- The version-independent part of a long header (17.2, RFC 8999 5.1):
first byte, Version, then each connection ID after its one-byte length. -/
def longBytes (b0 w : Nat) (dcid scid rest : Bytes) : Bytes :=
  [UInt8.ofNat b0] ++ beBytes 4 w ++ [UInt8.ofNat dcid.length] ++ dcid ++
    [UInt8.ofNat scid.length] ++ scid ++ rest

theorem longBytes_inj {b0 w b0' w' : Nat} {dcid scid rest dcid' scid' rest' : Bytes}
    (hb : b0 < 256) (hb' : b0' < 256) (hw : w < 2 ^ 32) (hw' : w' < 2 ^ 32)
    (hd : dcid.length < 256) (hs : scid.length < 256) (hd' : dcid'.length < 256)
    (hs' : scid'.length < 256)
    (h : longBytes b0 w dcid scid rest = longBytes b0' w' dcid' scid' rest') :
    b0 = b0' ∧ w = w' ∧ dcid = dcid' ∧ scid = scid' ∧ rest = rest' := by
  simp only [longBytes, List.append_assoc, List.cons_append, List.cons.injEq] at h
  obtain ⟨h0, h⟩ := h
  have hver : beBytes 4 w = beBytes 4 w' ∧ _ := List.append_inj h (by simp)
  obtain ⟨hd0, hs0⟩ := lenPrefixed_inj hd hd' hver.2
  have := lenPrefixed_inj hs hs' hs0
  have pw : (2 : Nat) ^ 32 = 256 ^ 4 := by decide
  exact ⟨ofNat_inj hb hb' h0, beBytes_inj (by rw [← pw]; exact hw) (by rw [← pw]; exact hw') hver.1,
    hd0, this.1, this.2⟩

/-- The first byte of a long header with a version (17.2): Header Form and
Fixed Bit set, the Long Packet Type, and four type-specific bits. -/
theorem longByte0_inj {v : Version} {t t' : LongType} {low low' : Nat} (hl : low < 16)
    (hl' : low' < 16) (h : 0xC0 + 16 * t.bits v + low = 0xC0 + 16 * t'.bits v + low') :
    t = t' ∧ low = low' := by
  cases v <;> cases t <;> cases t' <;> simp [LongType.bits] at h ⊢ <;> omega

theorem bits_lt (v : Version) (t : LongType) : t.bits v < 4 := by
  cases v <;> cases t <;> simp [LongType.bits]

theorem wire_lt (v : Version) : v.wire < 2 ^ 32 := by
  cases v <;> simp [Version.wire]

theorem wire_pos (v : Version) : 0 < v.wire := by
  cases v <;> simp [Version.wire]

theorem wire_inj {v v' : Version} (h : v.wire = v'.wire) : v = v' := by
  cases v <;> cases v' <;> simp_all [Version.wire]

/-- The Length, Packet Number and Packet Payload fields that end an Initial,
0-RTT or Handshake packet (17.2.2 to 17.2.4): with the Packet Number Length
known from the first byte, they have one reading. -/
theorem pnTail_inj {pnLen pn pn' : Nat} {payload payload' lenEnc lenEnc' : Bytes}
    (hpn : pn < 2 ^ (8 * pnLen)) (hpn' : pn' < 2 ^ (8 * pnLen))
    (hl : VarintEnc (pnLen + payload.length) lenEnc) (hl' : VarintEnc (pnLen + payload'.length) lenEnc')
    (h : lenEnc ++ (beBytes pnLen pn ++ payload) = lenEnc' ++ (beBytes pnLen pn' ++ payload')) :
    lenEnc = lenEnc' ∧ pn = pn' ∧ payload = payload' := by
  obtain ⟨-, hlen, rest⟩ := varint_front hl hl' h
  obtain ⟨hb, hp⟩ := append_inj_len rest (by simp)
  have pow : 2 ^ (8 * pnLen) = 256 ^ pnLen := by rw [Nat.pow_mul]
  exact ⟨hlen, beBytes_inj (by rw [← pow]; exact hpn) (by rw [← pow]; exact hpn') hb, hp⟩

/-! ## The first five bytes -/

/-- The first byte of the image of a packet (17.2, 17.2.1, 17.2.5, 17.3.1). -/
def byte0Of : Packet → Nat
  | .versionNegotiation u .. => 0x80 + u
  | .initial v r _ _ _ pnLen .. => 0xC0 + 16 * LongType.bits v .initial + 4 * r + (pnLen - 1)
  | .zeroRtt v r _ _ pnLen .. => 0xC0 + 16 * LongType.bits v .zeroRtt + 4 * r + (pnLen - 1)
  | .handshake v r _ _ pnLen .. => 0xC0 + 16 * LongType.bits v .handshake + 4 * r + (pnLen - 1)
  | .retry v u .. => 0xC0 + 16 * LongType.bits v .retry + u
  | .oneRtt spin r kp _ pnLen .. => shortByte0 spin r kp pnLen

/-- The Version field of the image: 0 for Version Negotiation (17.2.1), the
version's identifier for the other long headers, none for a short header. -/
def versionOf? : Packet → Option Nat
  | .versionNegotiation .. => some 0
  | .initial v .. | .zeroRtt v .. | .handshake v .. | .retry v .. => some v.wire
  | .oneRtt .. => none

/-- A long header with a Packet Number (17.2.2 to 17.2.4) in the shape of
`longBytes`: the type-specific fields, the Length, the Packet Number and the
payload follow the Source Connection ID. -/
theorem longPn_shape {v : Version} {t : LongType} {r : Nat} {dcid scid ts : Bytes} {pnLen pn : Nat}
    {payload bs : Bytes} {o : Nat} (h : LongPnImage v t r dcid scid ts pnLen pn payload bs o) :
    0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1) < 256 ∧ r < 4 ∧ 1 ≤ pnLen ∧ pnLen ≤ 4 ∧
      pn < 2 ^ (8 * pnLen) ∧ dcid.length ≤ 20 ∧ scid.length ≤ 20 ∧
      ∃ lenEnc, VarintEnc (pnLen + payload.length) lenEnc ∧
        bs = longBytes (0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1)) v.wire dcid scid
          (ts ++ (lenEnc ++ (beBytes pnLen pn ++ payload))) ∧
        o = (longBytes (0xC0 + 16 * t.bits v + 4 * r + (pnLen - 1)) v.wire dcid scid
          (ts ++ lenEnc)).length := by
  obtain ⟨hr, h1, h4, hpn, hd, hs, -, lenEnc, henc, ho, hbs⟩ := h
  have := bits_lt v t
  refine ⟨by omega, hr, h1, h4, hpn, hd, hs, lenEnc, henc, ?_, ?_⟩
  · rw [hbs]
    simp only [longBytes, List.append_assoc]
  · rw [ho]
    simp only [longBytes, List.append_assoc]

/-- The first byte and the Version field of every image. -/
theorem image_head {cidLen : Nat} {p : Packet} {bs : Bytes} {o : Nat} (h : PacketImage cidLen p bs o) :
    byte0Of p < 256 ∧ bs.head? = some (UInt8.ofNat (byte0Of p)) ∧
      ∀ w, versionOf? p = some w → (bs.drop 1).take 4 = beBytes 4 w := by
  cases p with
  | versionNegotiation u dcid scid versions =>
    obtain ⟨hu, -, -, -, -, rfl⟩ := h
    refine ⟨by simp [byte0Of]; omega, by simp [byte0Of], ?_⟩
    intro w hw
    simp only [versionOf?, Option.some.injEq] at hw
    subst hw
    simp
  | initial v r dcid scid token pnLen pn payload =>
    obtain ⟨tl, -, h⟩ := h
    obtain ⟨hb, -, -, -, -, -, -, lenEnc, -, rfl, -⟩ := longPn_shape h
    refine ⟨hb, by simp [byte0Of, longBytes], ?_⟩
    intro w hw
    simp only [versionOf?, Option.some.injEq] at hw
    subst hw
    simp [longBytes]
  | zeroRtt v r dcid scid pnLen pn payload =>
    obtain ⟨hb, -, -, -, -, -, -, lenEnc, -, rfl, -⟩ := longPn_shape h
    refine ⟨hb, by simp [byte0Of, longBytes], ?_⟩
    intro w hw
    simp only [versionOf?, Option.some.injEq] at hw
    subst hw
    simp [longBytes]
  | handshake v r dcid scid pnLen pn payload =>
    obtain ⟨hb, -, -, -, -, -, -, lenEnc, -, rfl, -⟩ := longPn_shape h
    refine ⟨hb, by simp [byte0Of, longBytes], ?_⟩
    intro w hw
    simp only [versionOf?, Option.some.injEq] at hw
    subst hw
    simp [longBytes]
  | retry v u dcid scid token tag =>
    obtain ⟨hu, -, -, -, -, rfl⟩ := h
    have := bits_lt v .retry
    refine ⟨by simp [byte0Of]; omega, by simp [byte0Of, retryWithoutTag], ?_⟩
    intro w hw
    simp only [versionOf?, Option.some.injEq] at hw
    subst hw
    simp [retryWithoutTag]
  | oneRtt spin r kp dcid pnLen pn payload =>
    obtain ⟨hr, h1, h4, -, -, -, -, -, rfl⟩ := h
    refine ⟨by have := shortByte0_lt (spin := spin) (kp := kp) hr h1 h4; simp only [byte0Of]; omega, ?_, ?_⟩
    · simp [shortByte0, byte0Of]
    · intro w hw
      simp [versionOf?] at hw

/-- The version and Long Packet Type of a long header with a version of this
spec. -/
def typeOf? : Packet → Option (Version × LongType)
  | .initial v .. => some (v, .initial)
  | .zeroRtt v .. => some (v, .zeroRtt)
  | .handshake v .. => some (v, .handshake)
  | .retry v .. => some (v, .retry)
  | _ => none

theorem versionOf_of_typeOf {p : Packet} {v : Version} {t : LongType} (h : typeOf? p = some (v, t)) :
    versionOf? p = some v.wire := by
  cases p <;> simp only [typeOf?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    simp only [versionOf?, h.1]

/-- The first byte separates the header forms and, with the version, the long
packet types. -/
theorem image_class {cidLen : Nat} {p : Packet} {bs : Bytes} {o : Nat} (h : PacketImage cidLen p bs o) :
    ((∃ spin r kp dcid pnLen pn payload, p = .oneRtt spin r kp dcid pnLen pn payload) ↔
      byte0Of p < 128) ∧
    (∀ v t, typeOf? p = some (v, t) → ∃ low, low < 16 ∧ byte0Of p = 0xC0 + 16 * t.bits v + low) := by
  cases p with
  | versionNegotiation u =>
    refine ⟨⟨fun e => absurd e (by rintro ⟨_, _, _, _, _, _, _, e⟩; cases e),
      fun b => by simp only [byte0Of] at b; omega⟩, ?_⟩
    intro v t e
    simp [typeOf?] at e
  | initial v r dcid scid token pnLen pn payload =>
    obtain ⟨tl, -, h⟩ := h
    obtain ⟨-, hr, h1, h4, -⟩ := longPn_shape h
    refine ⟨⟨fun e => absurd e (by rintro ⟨_, _, _, _, _, _, _, e⟩; cases e),
      fun b => by simp only [byte0Of] at b; omega⟩, ?_⟩
    intro v' t' e
    simp only [typeOf?, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨4 * r + (pnLen - 1), by omega, by simp only [byte0Of]; omega⟩
  | zeroRtt v r dcid scid pnLen pn payload =>
    obtain ⟨-, hr, h1, h4, -⟩ := longPn_shape h
    refine ⟨⟨fun e => absurd e (by rintro ⟨_, _, _, _, _, _, _, e⟩; cases e),
      fun b => by simp only [byte0Of] at b; omega⟩, ?_⟩
    intro v' t' e
    simp only [typeOf?, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨4 * r + (pnLen - 1), by omega, by simp only [byte0Of]; omega⟩
  | handshake v r dcid scid pnLen pn payload =>
    obtain ⟨-, hr, h1, h4, -⟩ := longPn_shape h
    refine ⟨⟨fun e => absurd e (by rintro ⟨_, _, _, _, _, _, _, e⟩; cases e),
      fun b => by simp only [byte0Of] at b; omega⟩, ?_⟩
    intro v' t' e
    simp only [typeOf?, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨4 * r + (pnLen - 1), by omega, by simp only [byte0Of]; omega⟩
  | retry v u =>
    obtain ⟨hu, -⟩ := h
    refine ⟨⟨fun e => absurd e (by rintro ⟨_, _, _, _, _, _, _, e⟩; cases e),
      fun b => by simp only [byte0Of] at b; omega⟩, ?_⟩
    intro v' t' e
    simp only [typeOf?, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨u, hu, rfl⟩
  | oneRtt spin r kp dcid pnLen pn payload =>
    obtain ⟨hr, h1, h4, -⟩ := h
    refine ⟨⟨fun _ => ?_, fun _ => ⟨_, _, _, _, _, _, _, rfl⟩⟩, fun v t e => by simp [typeOf?] at e⟩
    have := shortByte0_lt (spin := spin) (kp := kp) hr h1 h4
    simp only [byte0Of]
    omega

/-- Version Negotiation lists 32-bit versions one after another (17.2.1):
the list has one reading. -/
theorem flatMap_beBytes_inj : ∀ {xs ys : List Nat}, (∀ x ∈ xs, x < 2 ^ 32) → (∀ y ∈ ys, y < 2 ^ 32) →
    xs.flatMap (beBytes 4) = ys.flatMap (beBytes 4) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by have := congrArg List.length h; simp at this
  | x :: xs, [], _, _, h => by have := congrArg List.length h; simp at this
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    have pw : (2 : Nat) ^ 32 = 256 ^ 4 := by decide
    rw [beBytes_inj (by rw [← pw]; exact hx x (by simp)) (by rw [← pw]; exact hy y (by simp)) h1,
      flatMap_beBytes_inj (fun z m => hx z (by simp [m])) (fun z m => hy z (by simp [m])) h2]

/-- RFC 9000 17: bytes that are the image of a packet are the image of
exactly one packet, and its Packet Number field starts at one offset. The
first byte separates short headers from long ones (17.2 Header Form), the
Version field separates Version Negotiation (Version 0, 17.2.1) from the
versions of this spec, the Long Packet Type bits of that version separate
the long packet types (17.2 Table 5, RFC 9369 3.2), and each field after
that is fixed by a length the bytes before it give. -/
theorem packetImage_unique {cidLen : Nat} {p q : Packet} {bs : Bytes} {o o' : Nat}
    (hp : PacketImage cidLen p bs o) (hq : PacketImage cidLen q bs o') : p = q ∧ o = o' := by
  obtain ⟨bp, headp, verp⟩ := image_head hp
  obtain ⟨bq, headq, verq⟩ := image_head hq
  have b0 : byte0Of p = byte0Of q := ofNat_inj bp bq (Option.some.inj (headp.symm.trans headq))
  have pw : (2 : Nat) ^ 32 = 256 ^ 4 := by decide
  have ver : ∀ w w', w < 2 ^ 32 → w' < 2 ^ 32 → versionOf? p = some w → versionOf? q = some w' →
      w = w' := fun w w' hw hw' ep eq =>
    beBytes_inj (by rw [← pw]; exact hw) (by rw [← pw]; exact hw') ((verp w ep).symm.trans (verq w' eq))
  obtain ⟨sp, lp⟩ := image_class hp
  obtain ⟨sq, lq⟩ := image_class hq
  -- Short against long: the Header Form bit.
  have short : (∃ spin r kp dcid pnLen pn payload, p = .oneRtt spin r kp dcid pnLen pn payload) ↔
      (∃ spin r kp dcid pnLen pn payload, q = .oneRtt spin r kp dcid pnLen pn payload) := by
    rw [sp, sq, b0]
  -- Two long headers with versions of this spec: the same version and type.
  have long : ∀ v t v' t', typeOf? p = some (v, t) → typeOf? q = some (v', t') → v = v' ∧ t = t' := by
    intro v t v' t' ep eq
    have hvw := versionOf_of_typeOf ep
    have hvw' := versionOf_of_typeOf eq
    have vv := wire_inj (ver _ _ (wire_lt v) (wire_lt v') hvw hvw')
    subst vv
    obtain ⟨low, hl, e⟩ := lp v t ep
    obtain ⟨low', hl', e'⟩ := lq v t' eq
    exact ⟨rfl, (longByte0_inj hl hl' (e.symm.trans (b0.trans e'))).1⟩
  have d4 : (2 : Nat) ^ 32 = 256 ^ 4 := by decide
  cases p <;> cases q
  all_goals try first
    | (exfalso; obtain ⟨_, _, _, _, _, _, _, e⟩ := short.mp ⟨_, _, _, _, _, _, _, rfl⟩; cases e; done)
    | (exfalso; obtain ⟨_, _, _, _, _, _, _, e⟩ := short.mpr ⟨_, _, _, _, _, _, _, rfl⟩; cases e; done)
    | (exfalso; exact absurd (ver _ _ (by decide) (wire_lt _) rfl rfl) (Nat.ne_of_lt (wire_pos _)))
    | (exfalso; exact absurd (ver _ _ (wire_lt _) (by decide) rfl rfl) (Nat.ne_of_lt (wire_pos _)).symm)
    | (exfalso; have := (long _ _ _ _ rfl rfl).2; cases this; done)
  case versionNegotiation.versionNegotiation u dcid scid vs u' dcid' scid' vs' =>
    obtain ⟨hu, hd, hs, hv, rfl, rfl⟩ := hp
    obtain ⟨hu', hd', hs', hv', ho', e⟩ := hq
    change longBytes (0x80 + u) 0 dcid scid (vs.flatMap (beBytes 4)) =
      longBytes (0x80 + u') 0 dcid' scid' (vs'.flatMap (beBytes 4)) at e
    obtain ⟨eb, -, rfl, rfl, erest⟩ :=
      longBytes_inj (by omega) (by omega) (by decide) (by decide) (by omega) (by omega) (by omega)
        (by omega) e
    obtain rfl : u = u' := by omega
    exact ⟨by rw [flatMap_beBytes_inj hv hv' erest], ho'.symm⟩
  case initial.initial v r dcid scid token pnLen pn payload v' r' dcid' scid' token' pnLen' pn' payload' =>
    obtain ⟨rfl, -⟩ := long _ _ _ _ rfl rfl
    obtain ⟨tl, htl, h⟩ := hp
    obtain ⟨tl', htl', h'⟩ := hq
    obtain ⟨hb, hr, h1, h4, hpn, hd, hs, lenEnc, hl, rfl, rfl⟩ := longPn_shape h
    obtain ⟨hb', hr', h1', h4', hpn', hd', hs', lenEnc', hl', e, rfl⟩ := longPn_shape h'
    obtain ⟨eb, -, rfl, rfl, erest⟩ :=
      longBytes_inj hb hb' (wire_lt _) (wire_lt _) (by omega) (by omega) (by omega) (by omega) e
    obtain ⟨rfl, rfl⟩ : r = r' ∧ pnLen = pnLen' := by omega
    simp only [List.append_assoc] at erest
    obtain ⟨tlen, etl, erest2⟩ := varint_front htl htl' erest
    obtain ⟨etok, erest3⟩ := List.append_inj erest2 tlen
    obtain ⟨elen, epn, epay⟩ := pnTail_inj hpn hpn' hl hl' erest3
    subst etl etok elen epn epay
    exact ⟨rfl, rfl⟩
  case zeroRtt.zeroRtt v r dcid scid pnLen pn payload v' r' dcid' scid' pnLen' pn' payload' =>
    obtain ⟨rfl, -⟩ := long _ _ _ _ rfl rfl
    obtain ⟨hb, hr, h1, h4, hpn, hd, hs, lenEnc, hl, rfl, rfl⟩ := longPn_shape hp
    obtain ⟨hb', hr', h1', h4', hpn', hd', hs', lenEnc', hl', e, rfl⟩ := longPn_shape hq
    obtain ⟨eb, -, rfl, rfl, erest⟩ :=
      longBytes_inj hb hb' (wire_lt _) (wire_lt _) (by omega) (by omega) (by omega) (by omega) e
    obtain ⟨rfl, rfl⟩ : r = r' ∧ pnLen = pnLen' := by omega
    simp only [List.nil_append] at erest
    obtain ⟨rfl, rfl, rfl⟩ := pnTail_inj hpn hpn' hl hl' erest
    exact ⟨rfl, rfl⟩
  case handshake.handshake v r dcid scid pnLen pn payload v' r' dcid' scid' pnLen' pn' payload' =>
    obtain ⟨rfl, -⟩ := long _ _ _ _ rfl rfl
    obtain ⟨hb, hr, h1, h4, hpn, hd, hs, lenEnc, hl, rfl, rfl⟩ := longPn_shape hp
    obtain ⟨hb', hr', h1', h4', hpn', hd', hs', lenEnc', hl', e, rfl⟩ := longPn_shape hq
    obtain ⟨eb, -, rfl, rfl, erest⟩ :=
      longBytes_inj hb hb' (wire_lt _) (wire_lt _) (by omega) (by omega) (by omega) (by omega) e
    obtain ⟨rfl, rfl⟩ : r = r' ∧ pnLen = pnLen' := by omega
    simp only [List.nil_append] at erest
    obtain ⟨rfl, rfl, rfl⟩ := pnTail_inj hpn hpn' hl hl' erest
    exact ⟨rfl, rfl⟩
  case retry.retry v u dcid scid token tag v' u' dcid' scid' token' tag' =>
    obtain ⟨rfl, -⟩ := long _ _ _ _ rfl rfl
    obtain ⟨hu, hd, hs, ht, rfl, rfl⟩ := hp
    obtain ⟨hu', hd', hs', ht', rfl, e⟩ := hq
    have bl := bits_lt v .retry
    change longBytes (0xC0 + 16 * LongType.bits v .retry + u) v.wire dcid scid token ++ tag =
      longBytes (0xC0 + 16 * LongType.bits v .retry + u') v.wire dcid' scid' token' ++ tag' at e
    obtain ⟨e1, etag⟩ := List.append_inj' e (ht.trans ht'.symm)
    obtain ⟨eb, -, ed, es, et⟩ :=
      longBytes_inj (by omega) (by omega) (wire_lt _) (wire_lt _) (by omega) (by omega) (by omega)
        (by omega) e1
    subst etag ed es et
    obtain rfl : u = u' := by omega
    exact ⟨rfl, rfl⟩
  case oneRtt.oneRtt spin r kp dcid pnLen pn payload spin' r' kp' dcid' pnLen' pn' payload' =>
    obtain ⟨hr, h1, h4, hpn, hd, -, -, rfl, rfl⟩ := hp
    obtain ⟨hr', h1', h4', hpn', hd', -, -, rfl, e⟩ := hq
    simp only [List.append_assoc, List.singleton_append] at e
    change UInt8.ofNat (shortByte0 spin r kp pnLen) :: (dcid ++ (beBytes pnLen pn ++ payload)) =
      UInt8.ofNat (shortByte0 spin' r' kp' pnLen') :: (dcid' ++ (beBytes pnLen' pn' ++ payload')) at e
    obtain ⟨eb, e2⟩ := List.cons.inj e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := shortByte0_inj hr h1 h4 hr' h1' h4'
      (ofNat_inj (shortByte0_lt hr h1 h4 |>.2.trans (by decide))
        (shortByte0_lt hr' h1' h4' |>.2.trans (by decide)) eb)
    obtain ⟨ed, e3⟩ := List.append_inj e2 (hd.trans hd'.symm)
    obtain ⟨eb2, ep⟩ := List.append_inj e3 (by simp)
    subst ed ep
    have pow : 2 ^ (8 * pnLen) = 256 ^ pnLen := by rw [Nat.pow_mul]
    obtain rfl := beBytes_inj (by rw [← pow]; exact hpn) (by rw [← pow]; exact hpn') eb2
    exact ⟨rfl, rfl⟩

#print axioms packetImage_unique

end QuicSpec.PacketWire
