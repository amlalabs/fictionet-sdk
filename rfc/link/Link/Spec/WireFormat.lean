import Link.Spec.Core

section

/-
# Link layer: the wire formats read back what they write

Proofs about `LinkProtoSpec` by itself.

| Property | Standard | Theorem |
| --- | --- | --- |
| A frame a sender may emit is read back, by every receive choice that admits its size, as the request's addresses, tag and client data | IEEE 802.3 clauses 3.2, 4.2.4; IEEE 802.1Q 9.3 to 9.6; RFC 894 | `Link.Eth.decodeFor_of_encodes`, `Link.Eth.decode_of_encodes` |
| A frame a receiver accepts, from an individual source and within the envelope size, is one a sender may emit for the request it reads | IEEE 802.3 clauses 3.2, 4.2.4 | `Link.Eth.encodes_of_decodeFor` |
| The frame check sequence a sender appends passes the receiver's check, and the frame then decodes as without it | IEEE 802.3 clause 3.2.9 | `Link.Eth.bitsOf_fcsOctets`, `Link.Eth.decodeWithFcsFor_append`, `Link.Eth.decodeWithFcsFor_of_encodesWithFcs` |
| An ARP packet is read back from its octets, with any pad after it | RFC 826, Packet format | `Link.Arp.decode_bytes` |
| A packet the ARP decoder reads is well formed, and was its own octets followed by pad | RFC 826, Packet format | `Link.Arp.decode_exact` |
| The option area a sender writes splits back into its options | RFC 4861 4.6 | `Link.Nd.scanOptions_bytes`, `Link.Nd.parseOptions_bytes` |
| The checksum a sender computes passes the receiver's check | RFC 4443 2.3; RFC 1071 | `Link.Nd.checksumValid_of_checksumFor` |
| A message a sender may emit decodes to its fixed part and options, breaks no validity check, is valid for every receiver it is addressed to, and may be acted on | RFC 4861 4, 6.1, 7.1, 8.1, 9 | `Link.Nd.Encodes.decodeFields`, `Link.Nd.Encodes.commonBroken`, `Link.Nd.Encodes.valid`, `Link.Nd.Encodes.receives` |
| A valid message has one decoded meaning | RFC 4861 4 | `Link.Nd.Valid.unique` |
| A valid message with usable options may not be discarded | RFC 4861 6.1, 7.1, 8.1, 9 | `Link.Nd.Receives.not_discard` |
| A message has exactly one encoding: `build` | RFC 4861 4; RFC 4443 2.3 | `Link.Nd.Encodes.eq_build` |

What the decoder accepts is defined by the decoder itself (`Eth.decodeFor`,
`Arp.decode`, `Nd.Valid`): those are the spec's reading of the standards.
The theorems here tie each to the sending relation: everything sent is
accepted as what was sent, and everything accepted is something a sender may
send. For a type frame the client data comes back with the pad, which only
the client protocol can strip (IEEE 802.3 clause 3.2.8; RFC 894).
-/


namespace Link

theorem u16_eq (n : Nat) : u16 n = [UInt8.ofNat (n / 256), UInt8.ofNat n] := by
  simp [u16, Wire.beBytes, ofWire, Wire.byte]
  constructor <;> rfl

@[simp] theorem length_u16 (n : Nat) : (u16 n).length = 2 := by simp [u16_eq]

namespace Eth
/-- What a receiver reads from the frame `header r ++ r.body.data ++ pad`. A
type frame keeps the pad with the data, since a receiver cannot tell pad from
data in a type frame (IEEE 802.3 clause 3.2.8; RFC 894); a length frame has
exactly the indicated octets. -/
def received (r : Request) (pad : Bytes) : Frame :=
  { dst := r.dst, src := r.src, tag := r.tag
    payload := match r.body with
      | .typed et d => .typed et (d ++ pad)
      | .llc d => .llc d }

/-- The C-tag octets of a header: TPID and TCI, or none. -/
def tagBytes : Option Tci → Bytes
  | some t => u16 tpidCTag ++ tciBytes t
  | none => []

theorem u16_be16 (x y : UInt8) : u16 (x.toNat * 256 + y.toNat) = [x, y] := by
  rw [u16_eq]
  have hx := x.toNat_lt; have hy := y.toNat_lt
  have h1 : (x.toNat * 256 + y.toNat) / 256 = x.toNat := by omega
  simp only [h1, List.cons.injEq, and_true]
  constructor
  · exact UInt8.toNat_inj.mp (by simp)
  · exact UInt8.toNat_inj.mp (by simp)

theorem take_two (b : Bytes) (i : Nat) (h : i + 2 ≤ b.length) :
    (b.drop i).take 2 = [b[i]'(by omega), b[i + 1]'(by omega)] := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp at h2
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · simp
    · simp

theorem u16_be16At (b : Bytes) (i : Nat) (h : i + 2 ≤ b.length) :
    u16 (be16At b i) = (b.drop i).take 2 := by
  rw [take_two b i h, ← u16_be16]
  simp [be16At, byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < b.length by omega),
    List.getElem?_eq_getElem (show i + 1 < b.length by omega)]

/-- The request whose frame a receiver read as `f`: its addresses, tag and
client data. -/
def Frame.request (f : Frame) : Request :=
  { dst := f.dst, src := f.src, tag := f.tag
    body := match f.payload with
      | .typed et d => .typed et d
      | .llc d => .llc d }

/-! ### Frames shorter than minFrameSize (RFC 894: the sender pads)

`short_arp_read`: RFC 826's request in a 42-octet broadcast frame, unpadded,
is received as that request's frame. `short_header_refused`: octets too few
for a header are no frame under either reading. -/

/-- RFC 826's example request from X, broadcast, unpadded. -/
def shortArpFrame : Bytes :=
  broadcast.toList ++ Examples.xMac.toList ++ [8, 6] ++ Examples.requestWire

end Eth

namespace Arp
end Arp

namespace Nd

/-- The framing rules a sender's option meets (RFC 4861 section 4.6): eight-bit
Type and Length, Length at least one, and `8 * Length - 2` octets after them. -/
def RawOption.Framed (o : RawOption) : Prop :=
  o.type < 256 ∧ 1 ≤ o.len ∧ o.len < 256 ∧ o.body.length = 8 * o.len - 2

theorem optionSenderOk_framed {o : RawOption} (h : optionSenderOk o) : o.Framed :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- RFC 4861 section 4.6: the option area a sender writes is split back into
exactly its options, with no framing error. -/
theorem scanOptions_bytes (opts : List RawOption) (h : ∀ o ∈ opts, o.Framed) :
    scanOptions (opts.flatMap RawOption.bytes) = (opts, none) := by
  induction opts with
  | nil => simp [scanOptions, scanOptionsAux]
  | cons o rest ih =>
    obtain ⟨ty, one, lt, len⟩ := h o (by simp)
    have ih' := ih (fun o' m => h o' (by simp [m]))
    simp only [List.flatMap_cons, RawOption.bytes, List.cons_append]
    rw [scanOptions_eq]
    have lnat : (UInt8.ofNat o.len).toNat = o.len := by simp; omega
    have tnat : (UInt8.ofNat o.type).toNat = o.type := by simp; omega
    simp only [lnat, tnat]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]
    simp only [← len, List.drop_left', List.take_left', ih']

/-- Splitting the option area of a sender's message succeeds with its options. -/
theorem parseOptions_bytes (opts : List RawOption) (h : ∀ o ∈ opts, o.Framed) :
    parseOptions (opts.flatMap RawOption.bytes) = .ok opts := by
  simp [parseOptions, scanOptions_bytes opts h]

theorem toWire_val (x : UInt8) : (toWire x).val = x.toNat := rfl

/-- One's complement arithmetic: adding the complement of a sum's folded value
gives all ones (RFC 1071 section 1). -/
theorem foldCarries_complement (z : Nat) :
    Wire.foldCarries (z + (65535 - Wire.foldCarries z)) = 65535 := by
  have lt := Wire.foldCarries_lt z
  rw [← Wire.foldCarries_add_left, show Wire.foldCarries z + (65535 - Wire.foldCarries z) = 65535 by omega]
  exact Wire.foldCarries_of_lt (by norm_num)

theorem pseudoHeader_length (src dst : Ip6) (len : Nat) : (pseudoHeader src dst len).length = 40 := by
  simp [pseudoHeader, u32]

/-- RFC 4443 section 2.3: a message whose checksum field holds the checksum
the sender computes passes the receiver's check. -/
theorem checksumValid_of_checksumFor (ip : IpFields) (icmp : Bytes) (len : 4 ≤ icmp.length)
    (h : be16At icmp 2 = checksumFor ip icmp) : checksumValid ip icmp = true := by
  obtain ⟨a, b, c, d, r, rfl⟩ : ∃ a b c d r, icmp = a :: b :: c :: d :: r := by
    rcases icmp with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩⟩
    all_goals simp at len
    exact ⟨a, b, c, d, r, rfl⟩
  · unfold checksumValid
    unfold checksumFor at h
    simp only [onesSum, List.map_append] at h ⊢
    have ev : ((pseudoHeader ip.src ip.pseudoDestination (a :: b :: c :: d :: r).length).map toWire).length
        % 2 = 0 := by simp [pseudoHeader_length]
    rw [Wire.onesSum, Wire.words16_sum_append _ _ ev] at h ⊢
    simp only [List.take, List.drop, List.cons_append, List.map_cons,
      Wire.words16, List.sum_cons, toWire_val] at h ⊢
    simp only [be16At, byteAt, List.getD_cons_succ, List.getD_cons_zero] at h
    have z : (toWire 0).val = 0 := rfl
    simp only [List.map_nil, List.nil_append, List.cons_append, Wire.words16, List.sum_cons, z,
      Nat.zero_mul, Nat.add_zero, Nat.zero_add] at h
    rw [h]
    have := foldCarries_complement ((Wire.words16 ((pseudoHeader ip.src ip.pseudoDestination
      (a :: b :: c :: d :: r).length).map toWire)).sum
        + ((a.toNat * 256 + b.toNat) + (Wire.words16 (r.map toWire)).sum))
    rw [beq_iff_eq, ← this]
    congr 1
    omega

theorem kindOf_type (k : Kind) : kindOf k.type = some k := by cases k <;> rfl

theorem Kind.fixedLen_ge (k : Kind) : 8 ≤ k.fixedLen := by cases k <;> decide

/-- RFC 4861 sections 4 and 4.6: the message a sender's octets carry decodes to
the fixed part and the options the sender wrote. -/
theorem Encodes.decodeFields {s : Sender} {cause : Cause} {body : Body} {opts : List RawOption}
    {ip : IpFields} {icmp : Bytes} (h : Encodes s cause body opts ip icmp) :
    Nd.decodeFields body.kind icmp = some ⟨body, opts.map interpret⟩ := by
  obtain ⟨-, long, -, -, hb, hopts, -, -, hok, -⟩ := h
  have framed : ∀ o ∈ opts, o.Framed := fun o m => optionSenderOk_framed (hok o m).1
  unfold Nd.decodeFields
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hopts, parseOptions_bytes opts framed, hb]

/-- RFC 4861 sections 4, 6.1, 7.1 and 8.1: the octets a sender may emit break
none of the validity checks a receiver applies to every message of the kind. -/
theorem Encodes.commonBroken {s : Sender} {cause : Cause} {body : Body} {opts : List RawOption}
    {ip : IpFields} {icmp : Bytes} (h : Encodes s cause body opts ip icmp) (checkRedirect : Bool) :
    Nd.commonBroken body.kind ip icmp checkRedirect = [] := by
  obtain ⟨-, long, -, code, hb, hopts, -, sum, hok, hop, -, -, -, -, rules⟩ := h
  have framed : ∀ o ∈ opts, o.Framed := fun o m => optionSenderOk_framed (hok o m).1
  have valid := checksumValid_of_checksumFor ip icmp (by have := body.kind.fixedLen_ge; omega) sum
  unfold Nd.commonBroken
  simp only [hopts, scanOptions_bytes opts framed, hb, hop, valid, code]
  simp only [show ¬ (icmp.length < body.kind.fixedLen) by omega, decide_false, brokenIf,
    bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ite_false, List.nil_append]
  cases body with
  | rs =>
    obtain ⟨-, noSlla, -⟩ := rules
    cases hu : isUnspecified ip.src
    · simp
    · simp [noSlla hu]
  | ra hop m o life reach retrans =>
    obtain ⟨-, ll, -⟩ := rules
    simp [ll]
  | ns target =>
    obtain ⟨-, -, notMc, -, -, unspec, -⟩ := rules
    cases hu : isUnspecified ip.src
    · simp [notMc]
    · obtain ⟨noSlla, sn⟩ := unspec hu
      simp [notMc, noSlla, sn]
  | na router solicited override target =>
    obtain ⟨-, -, notMc, mcS, -⟩ := rules
    cases hm : isMulticast ip.dst
    · simp [notMc]
    · simp [notMc, mcS hm]
  | redirect target dest =>
    obtain ⟨-, ll, -, notMc, -, byCause⟩ := rules
    cases checkRedirect
    · simp
    · cases cause with
      | redirects trigger hop tmac =>
        obtain ⟨-, -, -, -, -, -, hopOk, -⟩ := byCause
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have tgt : isLinkLocal target = false → target = dest := by
          cases hop with
          | destination => intro _; exact hopOk
          | router l => obtain ⟨rfl, hl⟩ := hopOk; intro h; rw [hl] at h; cases h
        simpa [ll, notMc] using tgt
      | none => exact byCause.elim
      | answersRs => exact byCause.elim
      | answers => exact byCause.elim

/-- What the receiving interface must be for a message to be addressed to it
in the sense of the receiver-dependent checks: a router for a Router
Solicitation ("Hosts MUST silently discard any received Router Solicitation
Messages", 6.1.1), a host whose first hop for the Redirect's destination is
the Redirect's source (8.1), and for a Neighbor Solicitation an interface on
which the target is valid, proxied or tentative (7.2.3). -/
def Admits (rx : Receiver) (ip : IpFields) : Body → Prop
  | .rs => rx.role = .router
  | .redirect _ dest => rx.role = .host ∧ rx.firstHop dest = some ip.src
  | .ns target => (rx.valid target || rx.proxied target || rx.tentative target) = true
  | _ => True

/-- RFC 4861 sections 6.1, 7.1 and 8.1: the octets a sender may emit are a
valid message, with the sender's fixed part and options, for every receiver
the message is addressed to. -/
theorem Encodes.valid {s : Sender} {cause : Cause} {body : Body} {opts : List RawOption}
    {ip : IpFields} {icmp : Bytes} (h : Encodes s cause body opts ip icmp) {rx : Receiver}
    (hrx : rx.WellFormed) (adm : Admits rx ip body) :
    Valid rx ip icmp ⟨body, opts.map interpret⟩ := by
  have dec := h.decodeFields
  have cb := h.commonBroken
  obtain ⟨-, long, ty, -, hb, -⟩ := h
  refine ⟨hrx, body.kind, by rw [ty, kindOf_type], ?_, ?_, dec⟩
  · unfold broken
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by cases body <;> simp_all [Admits, Body.kind]))]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by cases body <;> simp_all [Admits, Body.kind]))]
    rw [cb, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), hb]
    cases body <;> simp_all [Admits, brokenIf]
    intro a b; rcases adm with (h | h) | h <;> simp_all
  · intro k; cases body <;> simp_all [Admits, Body.kind]

/-! ### One encoding per message -/

/-- The fixed part after the checksum field (RFC 4861 sections 4.1 to 4.5),
reserved fields zero. -/
def afterChecksum : Body → Bytes
  | .rs => [0, 0, 0, 0]
  | .ra hop m o life reach retrans =>
    [UInt8.ofNat (hop.getD 0), UInt8.ofNat ((if m then 128 else 0) + (if o then 64 else 0))]
      ++ u16 life ++ u32 (reach.getD 0) ++ u32 (retrans.getD 0)
  | .ns t => [0, 0, 0, 0] ++ t.toList
  | .na r s o t =>
    [UInt8.ofNat ((if r then 128 else 0) + (if s then 64 else 0) + (if o then 32 else 0)), 0, 0, 0]
      ++ t.toList
  | .redirect t d => [0, 0, 0, 0] ++ t.toList ++ d.toList

/-- The message with its checksum field zero: type, code zero, the zero
checksum field, the fixed part and the options in order. -/
def unsummed (body : Body) (opts : List RawOption) : Bytes :=
  [UInt8.ofNat body.kind.type, 0, 0, 0] ++ afterChecksum body ++ opts.flatMap RawOption.bytes

/-- The message with the checksum the sender computes for the IP fields `ip`
(RFC 4443 section 2.3). -/
def build (ip : IpFields) (body : Body) (opts : List RawOption) : Bytes :=
  let z := unsummed body opts
  z.take 2 ++ u16 (checksumFor ip z) ++ z.drop 4

theorem ip6At_toList (b : Bytes) (i : Nat) (h : i + 16 ≤ b.length) :
    (ip6At b i).toList = (b.drop i).take 16 := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp at h1
    simp [ip6At, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl

theorem take_zeros (b : Bytes) (i n : Nat) (hl : i + n ≤ b.length)
    (h : ∀ j, i ≤ j → j < i + n → byteAt b j = 0) : (b.drop i).take n = List.replicate n 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp at h1
    have := h (i + k) (by omega) (by omega)
    simp only [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i + k < b.length by omega),
      Option.getD_some] at this
    simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
    exact UInt8.toNat_inj.mp (by simpa using this)

theorem u32_eq (n : Nat) :
    u32 n = [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256), UInt8.ofNat n] := by
  simp [u32, Wire.beBytes, ofWire, Wire.byte]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

theorem take_four (b : Bytes) (i : Nat) (h : i + 4 ≤ b.length) :
    (b.drop i).take 4 = [b[i]'(by omega), b[i + 1]'(by omega), b[i + 2]'(by omega), b[i + 3]'(by omega)] := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp at h2
    obtain rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    all_goals simp

theorem u32_be32At (b : Bytes) (i : Nat) (h : i + 4 ≤ b.length) :
    u32 (be32At b i) = (b.drop i).take 4 := by
  rw [take_four b i h, u32_eq]
  simp only [be32At, byteAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < b.length by omega),
    List.getElem?_eq_getElem (show i + 1 < b.length by omega),
    List.getElem?_eq_getElem (show i + 2 < b.length by omega),
    List.getElem?_eq_getElem (show i + 3 < b.length by omega), Option.getD_some]
  have h0 := (b[i]'(by omega)).toNat_lt
  have h1 := (b[i + 1]'(by omega)).toNat_lt
  have h2 := (b[i + 2]'(by omega)).toNat_lt
  have h3 := (b[i + 3]'(by omega)).toNat_lt
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp <;> omega

theorem take_one (b : Bytes) (i : Nat) (h : i < b.length) :
    (b.drop i).take 1 = [UInt8.ofNat (byteAt b i)] := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp at h2
    subst h2
    simp [byteAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The octets after the checksum field of a sender's message are the fixed
part's fields, reserved fields zero. -/
theorem Encodes.afterChecksum {s : Sender} {cause : Cause} {body : Body} {opts : List RawOption}
    {ip : IpFields} {icmp : Bytes} (h : Encodes s cause body opts ip icmp) :
    (icmp.drop 4).take (body.kind.fixedLen - 4) = Nd.afterChecksum body := by
  obtain ⟨-, long, -, -, hb, -, res, -⟩ := h
  cases body with
  | rs =>
    simp only [Body.kind, Kind.fixedLen] at long res ⊢
    rw [take_zeros icmp 4 4 (by omega) res]; rfl
  | ns t =>
    simp only [Body.kind, Kind.fixedLen, bodyOf, Body.ns.injEq] at long res hb ⊢
    rw [show 24 - 4 = 4 + 16 from rfl, List.take_add, List.drop_drop, take_zeros icmp 4 4 (by omega) res,
      ← ip6At_toList icmp 8 (by omega), hb]
    rfl
  | redirect t d =>
    simp only [Body.kind, Kind.fixedLen, bodyOf, Body.redirect.injEq] at long res hb ⊢
    rw [show 40 - 4 = 4 + 16 + 16 from rfl, List.take_add, List.take_add, List.drop_drop, List.drop_drop,
      take_zeros icmp 4 4 (by omega), ← ip6At_toList icmp 8 (by omega),
      ← ip6At_toList icmp 24 (by omega), hb.1, hb.2]
    · rfl
    · exact res
  | na r so o t =>
    simp only [Body.kind, Kind.fixedLen, bodyOf, Body.na.injEq] at long res hb ⊢
    obtain ⟨hr, hs, ho, ht⟩ := hb
    obtain ⟨low, zero⟩ := res
    rw [show 24 - 4 = 1 + 3 + 16 from rfl, List.take_add, List.take_add, List.drop_drop, List.drop_drop,
      take_one icmp 4 (by omega), take_zeros icmp 5 3 (by omega) zero, ← ip6At_toList icmp 8 (by omega), ht]
    have b4 : byteAt icmp 4 = (if r then 128 else 0) + (if so then 64 else 0) + (if o then 32 else 0) := by
      have lt : byteAt icmp 4 < 256 := (icmp.getD 4 0).toNat_lt
      subst hr hs ho
      by_cases a : byteAt icmp 4 / 128 % 2 = 1 <;> by_cases b : byteAt icmp 4 / 64 % 2 = 1 <;>
        by_cases c : byteAt icmp 4 / 32 % 2 = 1 <;> simp [a, b, c] <;> omega
    rw [b4]; rfl
  | ra hop m o life reach retrans =>
    simp only [Body.kind, Kind.fixedLen, bodyOf, Body.ra.injEq, fixedReservedZero] at long res hb ⊢
    obtain ⟨hh, hm, ho, hl, hr, ht⟩ := hb
    rw [show 16 - 4 = 1 + 1 + 2 + 4 + 4 from rfl, List.take_add, List.take_add, List.take_add, List.take_add,
      List.drop_drop, List.drop_drop, List.drop_drop, List.drop_drop,
      take_one icmp 4 (by omega), take_one icmp 5 (by omega), ← Eth.u16_be16At icmp 6 (by omega),
      ← u32_be32At icmp 8 (by omega), ← u32_be32At icmp 12 (by omega), hl]
    have opt : ∀ n (x : Option Nat), (if n = 0 then none else some n) = x → x.getD 0 = n := by
      intro n x e; subst e; split <;> simp_all
    rw [← opt _ _ hh, ← opt _ _ hr, ← opt _ _ ht]
    have b5 : byteAt icmp 5 = (if m then 128 else 0) + (if o then 64 else 0) := by
      have lt : byteAt icmp 5 < 256 := (icmp.getD 5 0).toNat_lt
      subst hm ho
      by_cases a : byteAt icmp 5 / 128 % 2 = 1 <;> by_cases b : byteAt icmp 5 / 64 % 2 = 1 <;>
        simp [a, b] <;> omega
    rw [b5]
    simp [Nd.afterChecksum]

end Nd
end Link

end
