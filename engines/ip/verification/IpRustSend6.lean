import IpRustTransmit4

/-! # Queueing a whole IPv6 packet

`transmit6_spec`: `send.Ip.transmit` on an IPv6 head, no ICMP header and
nothing freed, for either extension header of a whole send: none, or the
eight-octet Jumbo Hop-by-Hop header the engine inserts for an upper-layer
payload over 65,535 octets (RFC 2675 2-3, `head.ext6 = Ext6::Jumbo`). It
writes the packet `Emits6` asks for (`frame_of6_spec`, over
`write_head6_spec`): version 6, the Traffic Class, the Payload Length (zero
and a Jumbo option naming the length past 65,535), the Next Header, the Hop
Limit and the addresses (RFC 8200 3). A request that brings its own
Hop-by-Hop header past 65,535 octets needs that header's Jumbo option to
name the payload's length as a receiver reads it (`suppliedJumbo6`, RFC
2675 3). When `transmit` returns true the spec's `Transition.send6`
successor for that packet, the engine's next hop and route cache
(`NextHop`), fits and is related to the new engine state; an IPv6 packet
takes no Identification, so the stream is unchanged. When it returns false
the engine is unchanged and no successor of any packet `Emits6` admits
through any next hop fits (`sent6_fits_iff`). The commit is
`IpRustCommit`'s, which the IPv4 send shares. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (natBytes byteAt)

set_option linter.unusedSimpArgs false

namespace IpRust

/-! ## The spec side -/

/-- RFC 2675 3: the Jumbo Payload length a receiver reads from the
Hop-by-Hop header a request brings at the front of its payload: the
`jumboField6` of any packet with base Next Header 0 that carries the
payload (`jumboField6_supplied`). -/
def suppliedJumbo6 (payload : List UInt8) : Option Nat :=
  if 8 + 8 * byteAt payload 1 ≤ payload.length then
    (FictionetSpec.Ip.findJumboPayload 42
      (FictionetSpec.Ip.slice payload 2 (6 + 8 * byteAt payload 1))).map Prod.snd
  else none

theorem jumboField6_supplied (H pl : List UInt8) (hl : H.length = 40) (h6 : byteAt H 6 = 0) :
    IpSpec.jumboField6 (H ++ pl) = suppliedJumbo6 pl := by
  have b6 : byteAt (H ++ pl) 6 = 0 := by
    rw [IpSpec.Interface.byteAt_append_left _ _ _ (by omega)]; exact h6
  have b41 : byteAt (H ++ pl) 41 = byteAt pl 1 := by
    rw [IpSpec.Interface.byteAt_append_right _ _ _ (by omega), hl]
  have sl : ∀ n, FictionetSpec.Ip.slice (H ++ pl) 42 n = FictionetSpec.Ip.slice pl 2 n := by
    intro n
    simp only [FictionetSpec.Ip.slice, List.drop_append, hl, List.drop_eq_nil_of_le
      (show H.length ≤ 42 by omega), List.nil_append]
  unfold IpSpec.jumboField6 FictionetSpec.Ip.v6JumboField suppliedJumbo6
  simp only [FictionetSpec.Ip.v6NextHeader, b6, b41, sl, List.length_append, hl, true_and]
  by_cases c : 8 + 8 * byteAt pl 1 ≤ pl.length
  · rw [ite_yes (show 40 + pl.length ≥ 48 + 8 * byteAt pl 1 by omega), ite_yes c]
  · rw [ite_no (show ¬ 40 + pl.length ≥ 48 + 8 * byteAt pl 1 by omega), ite_no c]
    rfl

/-- The state after `Transition.send6` with octets `P`, next hop `hop` and
route cache `routes`. -/
def sent6 (cfg : IpSpec.Config) (m : IpSpec.Machine) (P hop : List UInt8)
    (routes : List IpSpec.Route) : IpSpec.Machine :=
  { m with transmitted := m.transmitted ++ [⟨hop, P⟩], routes := routes,
           sent := m.record cfg true [P] }

theorem sent6_sentOne (cfg : IpSpec.Config) (m : IpSpec.Machine) (P hop : List UInt8)
    (rs : List IpSpec.Route) : sent6 cfg m P hop rs = sentOne cfg m true ⟨hop, P⟩ m.recent rs :=
  rfl

/-- RFC 8200 3: every packet `Emits6` admits for one request has one
length. -/
theorem emits6_same_length {m : IpSpec.Machine} {r : IpSpec.Send} {p q : List UInt8}
    (hp : IpSpec.Emits6 m r p) (hq : IpSpec.Emits6 m r q) : p.length = q.length :=
  hp.1.trans hq.1.symm

theorem record6_one_same (cfg : IpSpec.Config) (m : IpSpec.Machine) (p q : List UInt8)
    (len : p.length = q.length) :
    IpSpec.storageList (fun x => x.bytes.length) (m.record cfg true [p]) =
        IpSpec.storageList (fun x => x.bytes.length) (m.record cfg true [q]) ∧
      (m.record cfg true [p]).length = (m.record cfg true [q]).length := by
  unfold IpSpec.Machine.record
  by_cases d : cfg.discover6 = true
  · simp only [↓reduceIte, d, List.map_cons, List.map_nil]
    exact IpSpec.storageList_keepNewest_last _ _ _ _ _ (by simp [len])
  · simp only [↓reduceIte, d]
    simp

/-- Every next hop of an IPv6 destination with sixteen-octet route gateways
and defaults is sixteen octets, and the route caches the choices leave have
one length and one cost. -/
theorem nextHop6_same {cfg : IpSpec.Config} {m : IpSpec.Machine} {src dst : List UInt8}
    {tos : Nat} (d16 : dst.length = 16)
    (fam : ∀ r ∈ m.routes, r.gateway.length = if r.ipv6 then 16 else 4)
    (defaults : ∀ g ∈ IpSpec.gateways cfg true, g.length = 16)
    {h1 h2 : List UInt8} {r1 r2 : List IpSpec.Route}
    (n1 : IpSpec.NextHop cfg m true src dst tos h1 r1)
    (n2 : IpSpec.NextHop cfg m true src dst tos h2 r2) :
    h1.length = 16 ∧ h2.length = 16 ∧ r1.length = r2.length ∧
      IpSpec.storageList (fun r => r.destination.length + r.gateway.length) r1 =
        IpSpec.storageList (fun r => r.destination.length + r.gateway.length) r2 := by
  have cachedLen : ∀ g, m.route true dst tos = some g → g.length = 16 := by
    intro g found
    simp only [IpSpec.Machine.route, Option.map_eq_some_iff] at found
    obtain ⟨r, hr, rfl⟩ := found
    have mem := List.mem_of_find?_eq_some hr
    have on := List.find?_some hr
    simp only [IpSpec.Route.on, Bool.and_eq_true, beq_iff_eq] at on
    have := fam r mem
    rw [on.1.1] at this
    simpa using this
  cases n1 with
  | direct here =>
    cases n2 with
    | direct => exact ⟨d16, d16, rfl, rfl⟩
    | cached _ remote => rw [here] at remote; cases remote
    | default _ remote => rw [here] at remote; cases remote
  | cached g remote found =>
    cases n2 with
    | direct here => rw [here] at remote; cases remote
    | cached g' _ found' => exact ⟨cachedLen h1 found, cachedLen h2 found', rfl, rfl⟩
    | default _ _ absent => rw [found] at absent; cases absent
  | default g remote absent usable =>
    cases n2 with
    | direct here => rw [here] at remote; cases remote
    | cached _ _ found => rw [found] at absent; cases absent
    | default g' _ _ usable' =>
      have l1 := defaults h1 usable.1
      have l2 := defaults h2 usable'.1
      refine ⟨l1, l2, by simp, ?_⟩
      simp [IpSpec.storageList_append_one, l1, l2]

/-- Every two choices of a whole IPv6 send fit alike: the packet `Emits6`
admits and the next hop. -/
theorem sent6_fits_iff {cfg : IpSpec.Config} {m : IpSpec.Machine} {req : IpSpec.Send}
    (d16 : req.destination.length = 16)
    (fam : ∀ r ∈ m.routes, r.gateway.length = if r.ipv6 then 16 else 4)
    (defaults : ∀ g ∈ IpSpec.gateways cfg true, g.length = 16)
    {p q h1 h2 : List UInt8} {r1 r2 : List IpSpec.Route}
    (ep : IpSpec.Emits6 m req p) (eq : IpSpec.Emits6 m req q)
    (n1 : IpSpec.NextHop cfg m true req.source req.destination req.tos h1 r1)
    (n2 : IpSpec.NextHop cfg m true req.source req.destination req.tos h2 r2) :
    (sent6 cfg m p h1 r1).Fits cfg ↔ (sent6 cfg m q h2 r2).Fits cfg := by
  obtain ⟨l1, l2, rows, cost⟩ := nextHop6_same d16 fam defaults n1 n2
  have len := emits6_same_length ep eq
  obtain ⟨rs, rl⟩ := record6_one_same cfg m p q len
  have st : (sent6 cfg m p h1 r1).storage = (sent6 cfg m q h2 r2).storage := by
    simp only [IpSpec.Machine.storage, sent6, IpSpec.storageList_append_one, rs, cost, len, l1, l2]
  unfold IpSpec.Machine.Fits
  rw [st]
  simp only [sent6, List.length_append, List.length_singleton, rl, rows]

/-- The storage of `sent6`: the frame, the history and the route cache as
they become. -/
theorem sent6_storage_sum (cfg : IpSpec.Config) (m : IpSpec.Machine) (p hop : List UInt8)
    (rs : List IpSpec.Route) :
    (sent6 cfg m p hop rs).storage + IpSpec.storageList (fun p => p.bytes.length) m.sent +
        IpSpec.storageList (fun r => r.destination.length + r.gateway.length) m.routes =
      m.storage + (1 + (hop.length + p.length)) +
        IpSpec.storageList (fun p => p.bytes.length) (m.record cfg true [p]) +
        IpSpec.storageList (fun r => r.destination.length + r.gateway.length) rs := by
  simp only [IpSpec.Machine.storage, sent6, IpSpec.storageList_append_one, IpSpec.Frame.nextHop,
    IpSpec.Frame.bytes]
  omega

/-! ## The IPv6 header -/

theorem slice_mid (A X C : List UInt8) (k n : Nat) (hk : A.length = k) (hn : X.length = n) :
    FictionetSpec.Ip.slice (A ++ X ++ C) k n = X := by
  subst hk hn
  simp only [FictionetSpec.Ip.slice, List.append_assoc, List.drop_left, List.take_left]

theorem beNat_append_right (A B : List UInt8) (i n : Nat) (h : A.length ≤ i) :
    FictionetSpec.Ip.beNat (A ++ B) i n = FictionetSpec.Ip.beNat B (i - A.length) n := by
  unfold FictionetSpec.Ip.beNat
  congr 1
  funext acc k
  rw [IpSpec.Interface.byteAt_append_right _ _ _ (by omega),
    show i + k - A.length = i - A.length + k by omega]

theorem beNat_append_left (A B : List UInt8) (i n : Nat) (h : i + n ≤ A.length) :
    FictionetSpec.Ip.beNat (A ++ B) i n = FictionetSpec.Ip.beNat A i n := by
  unfold FictionetSpec.Ip.beNat
  apply List.foldl_ext
  intro acc k mem
  have := List.mem_range.mp mem
  rw [IpSpec.Interface.byteAt_append_left _ _ _ (by omega)]

theorem be_natBytes (n x : Nat) (small : x < 256 ^ n) :
    FictionetSpec.Ip.beNat (natBytes n x) 0 n = x := by
  unfold FictionetSpec.Ip.beNat
  rw [beNat_natBytes_prefix n x n (le_refl _)]
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_eq_of_lt small

/-- The first two octets of an IPv6 header for Traffic Class `tos`: version
6 and the Traffic Class across the octet boundary. -/
theorem tos_octets (tos : U8) :
    ∃ i i1 i2 i3 : U8, tos >>> 4#i32 = ok i ∧ lift (96#u8 ||| i) = ok i1 ∧
      lift (tos &&& 15#u8) = ok i2 ∧ i2 <<< 4#i32 = ok i3 ∧
      i1.val = 96 + tos.val / 16 ∧ i3.val = tos.val % 16 * 16 := by
  have tlt : tos.val < 256 := by scalar_tac
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec (x := tos) (y := 4#i32)
    (by decide) (by decide))
  have iv : i.val = tos.val / 16 := by
    rw [hiv.1, Nat.shiftRight_eq_div_pow]; rfl
  have i2v : (tos &&& 15#u8).val = tos.val % 16 := by
    rw [UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U8.ShiftLeft_IScalar_spec (x := tos &&& 15#u8)
    (y := 4#i32) (by decide) (by decide))
  refine ⟨i, 96#u8 ||| i, tos &&& 15#u8, i3, hi, rfl, rfl, hi3, ?_, ?_⟩
  · rw [UScalar.val_or, iv, show (96#u8).val = 6 <<< 4 from rfl]
    rw [shift_or 6 (tos.val / 16) 4 (by omega)]
    omega
  · rw [hi3v.1, i2v, Nat.shiftLeft_eq, show U8.size = 256 by simp [U8.size, U8.numBits],
      show (4#i32).toNat = 4 from rfl]
    have : tos.val % 16 < 16 := Nat.mod_lt _ (by omega)
    omega

theorem set_val_none (a : Array U8 72#usize) (j : Usize) (x : U8) (i : Nat) (hj : j.val < 72)
    (ne : j.val ≠ i) : ((a.set j x).val[i]?).map UScalar.val = (a.val[i]?).map UScalar.val := by
  rw [set_get_val a j x i hj, ite_no ne]

/-- The octets `write_head6` leaves at offsets 0 to 39 after its common
part: version and Traffic Class, zero Flow Label, the Hop Limit and the
two addresses. -/
theorem common6_octets (o0 o6 o7 : Array U8 72#usize) (b0 b1 hop : U8) (src dst : U128)
    (p6 : Put (((((o0.set 0#usize b0).set 1#usize b1).set 2#usize 0#u8).set 3#usize 0#u8).set
      7#usize hop).val o6.val 8 16 src.val)
    (p7 : Put o6.val o7.val 24 16 dst.val) (i : Nat) :
    (o7.val[i]?).map UScalar.val =
      if i = 0 then some b0.val else if i = 1 then some b1.val
      else if i = 2 ∨ i = 3 then some 0 else if i = 7 then some hop.val
      else if 8 ≤ i ∧ i < 24 then some (src.val / 256 ^ (23 - i) % 256)
      else if 24 ≤ i ∧ i < 40 then some (dst.val / 256 ^ (39 - i) % 256)
      else (o0.val[i]?).map UScalar.val := by
  rw [p7 i, p6 i]
  by_cases a : 24 ≤ i ∧ i < 40
  · rw [ite_yes a]
    simp only [show ¬ i = 0 by omega, show ¬ i = 1 by omega, show ¬ (i = 2 ∨ i = 3) by omega,
      show ¬ i = 7 by omega, show ¬ (8 ≤ i ∧ i < 24) by omega, a, and_self, ↓reduceIte]
  rw [ite_no a]
  by_cases b : 8 ≤ i ∧ i < 8 + 16
  · rw [ite_yes b]
    simp only [show ¬ i = 0 by omega, show ¬ i = 1 by omega, show ¬ (i = 2 ∨ i = 3) by omega,
      show ¬ i = 7 by omega, show (8 ≤ i ∧ i < 24) by omega, and_self, ↓reduceIte]
  rw [ite_no b]
  rw [set_get_val _ 7#usize _ i (by simp), set_get_val _ 3#usize _ i (by simp),
    set_get_val _ 2#usize _ i (by simp), set_get_val _ 1#usize _ i (by simp),
    set_get_val _ 0#usize _ i (by simp)]
  by_cases e0 : i = 0
  · subst e0; simp
  by_cases e1 : i = 1
  · subst e1; simp
  by_cases e2 : i = 2
  · subst e2; simp
  by_cases e3 : i = 3
  · subst e3; simp
  by_cases e7 : i = 7
  · subst e7; simp
  simp only [show (7#usize).val ≠ i by simp; omega, show (3#usize).val ≠ i by simp; omega,
    show (2#usize).val ≠ i by simp; omega, show (1#usize).val ≠ i by simp; omega,
    show (0#usize).val ≠ i by simp; omega, ↓reduceIte, e0, e1, show ¬ (i = 2 ∨ i = 3) by omega,
    e7, show ¬ (8 ≤ i ∧ i < 24) by omega, show ¬ (24 ≤ i ∧ i < 40) by omega]

/-- An octet of a list of octets, as `octets` maps it. -/
theorem octets_some (l : List U8) (i v : Nat) (h : (l[i]?).map UScalar.val = some v) :
    (octets l)[i]? = some (UInt8.ofNat v) := by
  rw [octets_getElem?, h]; rfl

/-- The header `write_head6` writes with no extension header: Payload
Length `len`, Next Header `proto`. -/
theorem plain6_octets (o0 o6 o7 o8 : Array U8 72#usize) (b0 b1 hop proto : U8) (src dst : U128)
    (len : U16)
    (p6 : Put (((((o0.set 0#usize b0).set 1#usize b1).set 2#usize 0#u8).set 3#usize 0#u8).set
      7#usize hop).val o6.val 8 16 src.val)
    (p7 : Put o6.val o7.val 24 16 dst.val) (p8 : Put o7.val o8.val 4 2 len.val) :
    (octets (o8.set 6#usize proto).val).take 40 =
      [octet b0, octet b1, 0, 0, UInt8.ofNat (len.val / 256 % 256), UInt8.ofNat (len.val % 256),
        octet proto, octet hop] ++ a16 src ++ a16 dst := by
  have common := common6_octets o0 o6 o7 b0 b1 hop src dst p6 p7
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, octets_getElem?]
  by_cases hi : i < 40
  · rw [ite_yes hi, set_get_val _ 6#usize _ i (by simp), p8 i]
    by_cases e6 : i = 6
    · subst e6; simp [octet_eq]
    rw [ite_no (show ¬ (6#usize).val = i by simp; omega)]
    by_cases e45 : 4 ≤ i ∧ i < 4 + 2
    · rw [ite_yes e45]
      rcases (by omega : i = 4 ∨ i = 5) with e | e <;> subst e <;> simp [UInt8.ofNat_mod]
    rw [ite_no e45, common i]
    simp only [a16, List.getElem?_append, List.length_append, natBytes_length,
      natBytes_getElem?, List.length_cons, List.length_nil]
    by_cases a : i < 8
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7) with e | e | e | e | e <;>
        subst e <;> simp [octet_eq]
    by_cases b : i < 24
    · simp [a, b, show 8 ≤ i by omega, show i - 8 < 16 by omega,
        show 16 - 1 - (i - 8) = 23 - i by omega, show ¬ i = 0 by omega, show ¬ i = 1 by omega,
        show ¬ i = 2 by omega, show ¬ i = 3 by omega, show ¬ i = 7 by omega]
    · simp [a, b, show 24 ≤ i by omega, show i - 8 - 16 < 16 by omega, hi,
        show i - 24 < 16 by omega, show 15 - (i - 24) = 39 - i by omega,
        show 16 - 1 - (i - 8 - 16) = 39 - i by omega, show ¬ i = 0 by omega,
        show ¬ i = 1 by omega, show ¬ i = 2 by omega, show ¬ i = 3 by omega,
        show ¬ i = 7 by omega]
  · rw [ite_no hi]
    symm
    apply List.getElem?_eq_none
    simp [a16, natBytes_length]
    omega

/-- The header `write_head6` writes with an inserted Jumbo Hop-by-Hop
header: Payload Length zero, Next Header 0, then the protocol, a zero Hdr
Ext Len and the Jumbo option (type 194, length 4) holding `w`. -/
theorem jumbo6_octets (o0 o6 o7 o8 o13 o14 : Array U8 72#usize) (b0 b1 hop proto : U8)
    (src dst : U128) (w : U32)
    (p6 : Put (((((o0.set 0#usize b0).set 1#usize b1).set 2#usize 0#u8).set 3#usize 0#u8).set
      7#usize hop).val o6.val 8 16 src.val)
    (p7 : Put o6.val o7.val 24 16 dst.val) (p8 : Put o7.val o8.val 4 2 0)
    (h13 : o13 = ((((o8.set 6#usize 0#u8).set 40#usize proto).set 41#usize 0#u8).set
      42#usize 194#u8).set 43#usize 4#u8)
    (p14 : Put o13.val o14.val 44 4 w.val) :
    (octets o14.val).take 48 =
      [octet b0, octet b1, 0, 0, 0, 0, 0, octet hop] ++ a16 src ++ a16 dst ++
        [octet proto, 0, 194, 4] ++ natBytes 4 w.val := by
  have common := common6_octets o0 o6 o7 b0 b1 hop src dst p6 p7
  subst h13
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, octets_getElem?]
  by_cases hi : i < 48
  · rw [ite_yes hi, p14 i]
    by_cases hw : 44 ≤ i ∧ i < 44 + 4
    · rw [ite_yes hw]
      simp only [a16, List.getElem?_append, List.length_append, natBytes_length,
        natBytes_getElem?, List.length_cons, List.length_nil]
      simp [show ¬ i < 8 by omega, show ¬ i - 8 < 16 by omega, show ¬ i - 8 - 16 < 16 by omega,
        show ¬ i - 8 - 16 - 16 < 4 by omega, show i - 8 - 16 - 16 - 4 < 4 by omega,
        show ¬ i < 44 by omega, show i - 44 < 4 by omega, show 3 - (i - 44) = 47 - i by omega,
        show 4 - 1 - (i - 8 - 16 - 16 - 4) = 47 - i by omega, show 44 + 4 - 1 - i = 47 - i by omega]
    rw [ite_no hw, set_get_val _ 43#usize _ i (by simp), set_get_val _ 42#usize _ i (by simp),
      set_get_val _ 41#usize _ i (by simp), set_get_val _ 40#usize _ i (by simp),
      set_get_val _ 6#usize _ i (by simp)]
    by_cases e40 : 40 ≤ i
    · rcases (by omega : i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43) with e | e | e | e <;> subst e <;>
        simp [a16, natBytes_length, octet_eq]
    by_cases e6 : i = 6
    · subst e6; simp
    simp only [show ¬ (43#usize).val = i by simp; omega, show ¬ (42#usize).val = i by simp; omega,
      show ¬ (41#usize).val = i by simp; omega, show ¬ (40#usize).val = i by simp; omega,
      show ¬ (6#usize).val = i by simp; omega, ↓reduceIte]
    rw [p8 i]
    by_cases e45 : 4 ≤ i ∧ i < 4 + 2
    · rw [ite_yes e45]
      rcases (by omega : i = 4 ∨ i = 5) with e | e <;> subst e <;> simp
    rw [ite_no e45, common i]
    simp only [a16, List.getElem?_append, List.length_append, natBytes_length,
      natBytes_getElem?, List.length_cons, List.length_nil]
    by_cases a : i < 8
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7) with e | e | e | e | e <;>
        subst e <;> simp [octet_eq]
    by_cases b : i < 24
    · simp [a, b, show 8 ≤ i by omega, show i - 8 < 16 by omega,
        show 16 - 1 - (i - 8) = 23 - i by omega, show ¬ i = 0 by omega, show ¬ i = 1 by omega,
        show ¬ i = 2 by omega, show ¬ i = 3 by omega, show ¬ i = 7 by omega,
        show i < 44 by omega, show i < 40 by omega]
    · simp [a, b, show 24 ≤ i by omega, show i - 8 - 16 < 16 by omega,
        show 16 - 1 - (i - 8 - 16) = 39 - i by omega, show ¬ i = 0 by omega,
        show ¬ i = 1 by omega, show ¬ i = 2 by omega, show ¬ i = 3 by omega,
        show ¬ i = 7 by omega, show i < 40 by omega, show i < 44 by omega,
        show i - 24 < 16 by omega, show 15 - (i - 24) = 39 - i by omega]
  · rw [ite_no hi]
    symm
    apply List.getElem?_eq_none
    simp [a16, natBytes_length]
    omega

/-- The two octets of the version and Traffic Class read back as version 6
and `tos`. -/
theorem version_tos (tos b0 b1 : U8) (h0 : b0.val = 96 + tos.val / 16)
    (h1 : b1.val = tos.val % 16 * 16) :
    (octet b0).toNat / 16 = 6 ∧ (octet b0).toNat % 16 * 16 + (octet b1).toNat / 16 = tos.val := by
  have tlt : tos.val < 256 := by scalar_tac
  rw [octet_toNat, octet_toNat, h0, h1]
  omega

/-- `send.write_head` on an IPv6 head whose extension header is the one a
whole send of `req` takes (the inserted Jumbo header exactly when the
payload passes 65,535 octets and the request brings no Hop-by-Hop header
of its own) writes the header `Emits6` asks for. -/
theorem write_head6_spec (out : Array U8 72#usize) (h : send.Head) (body : Usize) (now : U64)
    (src dst : U128) (hs : h.source = .V6 src) (hd : h.destination = .V6 dst)
    (m : IpSpec.Machine) (req : IpSpec.Send)
    (rs : req.source = a16 src) (rd : req.destination = a16 dst)
    (rtos : req.tos = h.tos.val) (rproto : req.protocol = h.protocol.val)
    (rhop : req.hopLimit.getD m.hopLimit = h.hop_limit.val)
    (hext : h.ext6 = if 65535 < req.payload.length ∧ req.protocol ≠ 0 then .Jumbo else .None)
    (hbody : req.payload.length = body.val)
    (size : IpSpec.sendPayloadLength6 req < 2 ^ 32)
    (supplied : 65535 < req.payload.length → req.protocol = 0 →
      suppliedJumbo6 req.payload = some req.payload.length) :
    ∃ e out', send.write_head out h body now = ok (e, out') ∧ e.val ≤ 48 ∧
      IpSpec.Emits6 m req ((octets out'.val).take e.val ++ req.payload) := by
  obtain ⟨i, i1, i2, i3, hi, hi1, hi2, hi3, i1v, i3v⟩ := tos_octets h.tos
  have vt := version_tos h.tos i1 i3 i1v i3v
  let o5 := ((((out.set 0#usize i1).set 1#usize i3).set 2#usize 0#u8).set 3#usize 0#u8).set
    7#usize h.hop_limit
  obtain ⟨o6, h6, p6⟩ := put128_spec o5 8#usize src (by simp)
  obtain ⟨o7, h7, p7⟩ := put128_spec o6 24#usize dst (by simp)
  have common : send6.write_head6 out h src dst body =
      (match h.ext6 with
        | send.Ext6.None => do
          let declared ← if body > 65535#usize then ok 0#u16 else ok (UScalar.cast .U16 body)
          let out8 ← wire.put16 o7 4#usize declared
          let out9 ← Array.update out8 6#usize h.protocol
          ok (40#usize, out9)
        | send.Ext6.Jumbo => do
          let out8 ← wire.put16 o7 4#usize 0#u16
          let out9 ← Array.update out8 6#usize 0#u8
          let out10 ← Array.update out9 40#usize h.protocol
          let out11 ← Array.update out10 41#usize 0#u8
          let out12 ← Array.update out11 42#usize 194#u8
          let out13 ← Array.update out12 43#usize 4#u8
          let i4 ← 8#usize + body
          let i5 ← lift (UScalar.cast .U32 i4)
          let out14 ← wire.put32 out13 44#usize i5
          ok (48#usize, out14)
        | send.Ext6.Fragment id => do
          let i4 ← 8#usize + body
          let i5 ← lift (UScalar.cast .U16 i4)
          let out8 ← wire.put16 o7 4#usize i5
          let out9 ← Array.update out8 6#usize 44#u8
          let out10 ← Array.update out9 40#usize h.protocol
          let out11 ← Array.update out10 41#usize 0#u8
          let out12 ← wire.put16 out11 42#usize 0#u16
          let out13 ← wire.put32 out12 44#usize id
          ok (48#usize, out13)) := by
    unfold send6.write_head6
    simp only [hi, hi1, hi2, hi3, bind_ok]
    simp (disch := simp) only [update_ok, bind_ok]
    simp only [o5] at h6
    rw [h6, bind_ok, h7, bind_ok]
    rfl
  have head : send.write_head out h body now = send6.write_head6 out h src dst body := by
    unfold send.write_head
    simp only [hs, hd]
  have tlt : h.tos.val < 256 := by scalar_tac
  have L32 : req.payload.length < 2 ^ 32 := by
    have : req.payload.length ≤ IpSpec.sendPayloadLength6 req := by
      unfold IpSpec.sendPayloadLength6; omega
    omega
  have srcSlice : ∀ (A C : List UInt8), A.length = 8 →
      IpSpec.source6 (A ++ a16 src ++ a16 dst ++ C) = req.source := by
    intro A C hA
    rw [rs]; unfold IpSpec.source6
    rw [List.append_assoc (A ++ a16 src)]
    exact slice_mid A (a16 src) (a16 dst ++ C) 8 16 hA (length_a16 src)
  have dstSlice : ∀ (A C : List UInt8), A.length = 8 →
      IpSpec.destination6 (A ++ a16 src ++ a16 dst ++ C) = req.destination := by
    intro A C hA
    rw [rd]; unfold IpSpec.destination6
    exact slice_mid (A ++ a16 src) (a16 dst) C 24 16 (by simp [hA, length_a16]) (length_a16 dst)
  by_cases jumbo : 65535 < req.payload.length ∧ req.protocol ≠ 0
  · -- The inserted Jumbo header.
    have hx : h.ext6 = .Jumbo := by rw [hext, ite_yes jumbo]
    have spl : IpSpec.sendPayloadLength6 req = req.payload.length + 8 := by
      unfold IpSpec.sendPayloadLength6; rw [ite_yes jumbo]
    obtain ⟨o8, h8, p8⟩ := put16_spec o7 4#usize 0#u16 (by simp)
    let o13 := ((((o8.set 6#usize 0#u8).set 40#usize h.protocol).set 41#usize 0#u8).set
      42#usize 194#u8).set 43#usize 4#u8
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := body)
      (by scalar_tac))
    have i4v : i4.val = req.payload.length + 8 := by rw [hi4v, hbody]; simp; omega
    let w : U32 := UScalar.cast .U32 i4
    have wv : w.val = req.payload.length + 8 := by
      simp only [w, cast32_val, i4v]; apply Nat.mod_eq_of_lt; omega
    obtain ⟨o14, h14, p14⟩ := put32_spec o13 44#usize w (by simp)
    have oct := jumbo6_octets out o6 o7 o8 o13 o14 i1 i3 h.hop_limit h.protocol src dst w p6 p7
      p8 rfl p14
    refine ⟨48#usize, o14, ?_, by simp, ?_⟩
    · rw [head, common, hx]
      simp only [h8, bind_ok, hi4, lift]
      simp (disch := simp) only [update_ok, bind_ok]
      simp only [o13] at h14
      rw [h14, bind_ok]
    · rw [show (48#usize).val = 48 from rfl, oct]
      have nb : natBytes 4 w.val = [UInt8.ofNat (w.val / 16777216 % 256),
          UInt8.ofNat (w.val / 65536 % 256), UInt8.ofNat (w.val / 256 % 256),
          UInt8.ofNat (w.val % 256)] := by
        simp [natBytes, List.range_succ]
      let A : List UInt8 := [octet i1, octet i3, 0, 0, 0, 0, 0, octet h.hop_limit]
      let T : List UInt8 := [octet h.protocol, 0, 194, 4] ++ natBytes 4 w.val
      have AL : A.length = 8 := rfl
      have TL : T.length = 8 := by simp [T, natBytes_length]
      have shape : A ++ a16 src ++ a16 dst ++ [octet h.protocol, 0, 194, 4] ++ natBytes 4 w.val ++
          req.payload = A ++ a16 src ++ a16 dst ++ (T ++ req.payload) := by
        simp [T, List.append_assoc]
      change IpSpec.Emits6 m req (A ++ a16 src ++ a16 dst ++ [octet h.protocol, 0, 194, 4] ++
        natBytes 4 w.val ++ req.payload)
      rw [shape]
      have HL : (A ++ a16 src ++ a16 dst).length = 40 := by simp [AL, length_a16]
      have at40 : ∀ k, k < 8 → byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) (40 + k) =
          byteAt T k := by
        intro k hk
        rw [IpSpec.Interface.byteAt_append_right _ _ _ (by omega), HL,
          show 40 + k - 40 = k by omega, IpSpec.Interface.byteAt_append_left _ _ _ (by omega)]
      have atA : ∀ k, k < 8 → byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) k =
          byteAt A k := by
        intro k hk
        rw [List.append_assoc A, List.append_assoc A,
          IpSpec.Interface.byteAt_append_left _ _ _ (by omega)]
      have wlt : w.val < 256 ^ 4 := by have := w.hBounds; simpa using this
      have b0 : byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 0 = (octet i1).toNat :=
        atA 0 (by omega)
      have b1 : byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 1 = (octet i3).toNat :=
        atA 1 (by omega)
      have b4 : byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 4 = 0 := atA 4 (by omega)
      have b5 : byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 5 = 0 := atA 5 (by omega)
      have b6 : byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 6 = 0 := atA 6 (by omega)
      have b7 : byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 7 =
          (octet h.hop_limit).toNat := atA 7 (by omega)
      have b40 : byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 40 =
          (octet h.protocol).toNat := at40 0 (by omega)
      have b41 : byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 41 = 0 := at40 1 (by omega)
      have b42 : byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 42 = 194 :=
        at40 2 (by omega)
      have b43 : byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 43 = 4 := at40 3 (by omega)
      have v6len : FictionetSpec.Ip.v6PayloadLength
          (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) = 0 := by
        unfold FictionetSpec.Ip.v6PayloadLength
        rw [IpSpec.Interface.be16_eq]
        simp only [Nat.reduceAdd]
        rw [b4, b5]
      have sl : FictionetSpec.Ip.slice (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 42 6 =
          [194, 4] ++ natBytes 4 w.val := by
        have : A ++ a16 src ++ a16 dst ++ (T ++ req.payload) =
            (A ++ a16 src ++ a16 dst ++ [octet h.protocol, 0]) ++ ([194, 4] ++ natBytes 4 w.val) ++
              req.payload := by simp [T, List.append_assoc]
        rw [this]
        exact slice_mid _ _ _ 42 6 (by simp [AL, length_a16]) (by simp [natBytes_length])
      have be44 : FictionetSpec.Ip.be32 (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 44 =
          w.val := by
        unfold FictionetSpec.Ip.be32
        have : A ++ a16 src ++ a16 dst ++ (T ++ req.payload) =
            (A ++ a16 src ++ a16 dst ++ [octet h.protocol, 0, 194, 4]) ++
              (natBytes 4 w.val ++ req.payload) := by simp [T, List.append_assoc]
        rw [this, beNat_append_right _ _ _ _ (by simp [AL, length_a16]),
          show 44 - (A ++ a16 src ++ a16 dst ++ [octet h.protocol, 0, 194, 4]).length = 0 by
            simp [AL, length_a16],
          beNat_append_left _ _ _ _ (by simp [natBytes_length]), be_natBytes 4 w.val wlt]
      have jf : FictionetSpec.Ip.v6JumboField (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) =
          some (42, w.val) := by
        unfold FictionetSpec.Ip.v6JumboField
        have cond : FictionetSpec.Ip.v6NextHeader (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) = 0 ∧
            (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)).length ≥
              48 + 8 * byteAt (A ++ a16 src ++ a16 dst ++ (T ++ req.payload)) 41 := by
          refine ⟨b6, ?_⟩
          rw [b41]
          simp [AL, length_a16, TL]; omega
        rw [ite_yes cond, b41, sl]
        show FictionetSpec.Ip.findJumboPayload 42 ((194 : UInt8) :: 4 :: natBytes 4 w.val) =
          some (42, w.val)
        unfold FictionetSpec.Ip.findJumboPayload
        simp [natBytes_length, FictionetSpec.Ip.be32, be_natBytes 4 w.val wlt]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [AL, TL, length_a16, spl]; omega
      · rw [b0]; exact vt.1
      · rw [b0, b1, rtos]; exact vt.2
      · unfold IpSpec.payloadLength6 FictionetSpec.Ip.v6PacketPayloadLength
        rw [v6len, ite_yes rfl, jf, spl, ← wv]; rfl
      · rw [v6len, ite_yes jumbo.1]
      · rw [b7, rhop, octet_toNat]
      · exact srcSlice A _ AL
      · exact dstSlice A _ AL
      · rw [ite_yes jumbo]
        refine ⟨b6, by rw [b40, octet_toNat, rproto], b41, b42, b43, by rw [be44, wv, spl], ?_⟩
        rw [show A ++ a16 src ++ a16 dst ++ (T ++ req.payload) =
          (A ++ a16 src ++ a16 dst ++ T) ++ req.payload by simp [List.append_assoc]]
        exact List.drop_left' (by simp [AL, length_a16, TL])
  · -- No extension header.
    have hx : h.ext6 = .None := by rw [hext, ite_no jumbo]
    have spl : IpSpec.sendPayloadLength6 req = req.payload.length := by
      unfold IpSpec.sendPayloadLength6; rw [ite_no jumbo]; rfl
    obtain ⟨decl, hdecl, declv⟩ : ∃ decl : U16,
        (if body > 65535#usize then ok 0#u16 else ok (UScalar.cast .U16 body) : Result U16) =
          ok decl ∧ decl.val = if 65535 < req.payload.length then 0 else req.payload.length := by
      by_cases big : 65535 < req.payload.length
      · refine ⟨0#u16, ?_, by rw [ite_yes big]; rfl⟩
        have : body > 65535#usize := (UScalar.lt_equiv _ _).mpr (by simp; omega)
        simp [this]
      · refine ⟨UScalar.cast .U16 body, ?_, ?_⟩
        · have : ¬ body > 65535#usize := fun g => big (by
            have := (UScalar.lt_equiv _ _).mp g; simp at this; omega)
          simp [this]
        · rw [ite_no big, cast16_val, ← hbody]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨o8, h8, p8⟩ := put16_spec o7 4#usize decl (by simp)
    have oct := plain6_octets out o6 o7 o8 i1 i3 h.hop_limit h.protocol src dst decl p6 p7 p8
    refine ⟨40#usize, o8.set 6#usize h.protocol, ?_, by simp, ?_⟩
    · rw [head, common, hx]
      simp only [hdecl, h8, bind_ok]
      simp (disch := simp) only [update_ok, bind_ok]
    · rw [show (40#usize).val = 40 from rfl, oct]
      let A : List UInt8 := [octet i1, octet i3, 0, 0, UInt8.ofNat (decl.val / 256 % 256),
        UInt8.ofNat (decl.val % 256), octet h.protocol, octet h.hop_limit]
      have AL : A.length = 8 := rfl
      change IpSpec.Emits6 m req (A ++ a16 src ++ a16 dst ++ req.payload)
      have HL : (A ++ a16 src ++ a16 dst).length = 40 := by simp [AL, length_a16]
      have atA : ∀ k, k < 8 → byteAt (A ++ a16 src ++ a16 dst ++ req.payload) k = byteAt A k := by
        intro k hk
        rw [List.append_assoc A, List.append_assoc A,
          IpSpec.Interface.byteAt_append_left _ _ _ (by omega)]
      have b0 : byteAt (A ++ a16 src ++ a16 dst ++ req.payload) 0 = (octet i1).toNat :=
        atA 0 (by omega)
      have b1 : byteAt (A ++ a16 src ++ a16 dst ++ req.payload) 1 = (octet i3).toNat :=
        atA 1 (by omega)
      have b4 : byteAt (A ++ a16 src ++ a16 dst ++ req.payload) 4 =
          (UInt8.ofNat (decl.val / 256 % 256)).toNat := atA 4 (by omega)
      have b5 : byteAt (A ++ a16 src ++ a16 dst ++ req.payload) 5 =
          (UInt8.ofNat (decl.val % 256)).toNat := atA 5 (by omega)
      have b6 : byteAt (A ++ a16 src ++ a16 dst ++ req.payload) 6 = (octet h.protocol).toNat :=
        atA 6 (by omega)
      have b7 : byteAt (A ++ a16 src ++ a16 dst ++ req.payload) 7 = (octet h.hop_limit).toNat :=
        atA 7 (by omega)
      have dlt : decl.val < 65536 := by have := decl.hBounds; simpa using this
      have v6len : FictionetSpec.Ip.v6PayloadLength (A ++ a16 src ++ a16 dst ++ req.payload) =
          decl.val := by
        unfold FictionetSpec.Ip.v6PayloadLength
        rw [IpSpec.Interface.be16_eq]
        simp only [Nat.reduceAdd]
        rw [b4, b5]
        simp only [UInt8.toNat_ofNat', Nat.mod_mod]
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [AL, length_a16, spl]; omega
      · rw [b0]; exact vt.1
      · rw [b0, b1, rtos]; exact vt.2
      · unfold IpSpec.payloadLength6 FictionetSpec.Ip.v6PacketPayloadLength
        rw [v6len, declv, spl]
        by_cases big : 65535 < req.payload.length
        · -- The request's own Jumbo option names the length.
          have p0 : req.protocol = 0 := by
            by_contra ne; exact jumbo ⟨big, ne⟩
          rw [ite_yes big, ite_yes rfl]
          have j := jumboField6_supplied (A ++ a16 src ++ a16 dst) req.payload HL
            (by
              rw [List.append_assoc A, IpSpec.Interface.byteAt_append_left _ _ _ (by omega)]
              show (octet h.protocol).toNat = 0
              rw [octet_toNat, ← rproto, p0])
          unfold IpSpec.jumboField6 at j
          rw [j, supplied big p0]; rfl
        · rw [ite_no big]
          by_cases z : req.payload.length = 0
          · rw [ite_yes z, z]
            have none : FictionetSpec.Ip.v6JumboField (A ++ a16 src ++ a16 dst ++ req.payload) =
                none := by
              unfold FictionetSpec.Ip.v6JumboField
              have no : ¬ (FictionetSpec.Ip.v6NextHeader (A ++ a16 src ++ a16 dst ++ req.payload) = 0 ∧
                  (A ++ a16 src ++ a16 dst ++ req.payload).length ≥
                    48 + 8 * byteAt (A ++ a16 src ++ a16 dst ++ req.payload) 41) := by
                rintro ⟨-, big⟩
                simp only [List.length_append, AL, length_a16, z] at big
                omega
              rw [ite_no no]
            rw [none]; rfl
          · rw [ite_no z]
      · rw [v6len, declv]
      · rw [b7, rhop, octet_toNat]
      · exact srcSlice A _ AL
      · exact dstSlice A _ AL
      · rw [ite_no jumbo]
        refine ⟨by rw [b6, octet_toNat, rproto], ?_⟩
        rw [List.drop_left' HL]

/-! ## The frame and the commit -/

section Transmit6

variable {B : Type} (bytes : B → List U8)

/-- `frame_of` for an IPv6 head of a whole send with no ICMP header: the
frame for `next` holds the packet `Emits6` asks for. -/
theorem frame_of6_spec (inst : core.convert.AsRef B (Slice U8)) (next : types.Address)
    (h : send.Head) (body : types.Held B) (hb : HeldIn bytes body) (now : U64)
    (src dst : U128) (hs : h.source = .V6 src) (hd : h.destination = .V6 dst)
    (m : IpSpec.Machine) (req : IpSpec.Send)
    (rs : req.source = a16 src) (rd : req.destination = a16 dst)
    (rtos : req.tos = h.tos.val) (rproto : req.protocol = h.protocol.val)
    (rhop : req.hopLimit.getD m.hopLimit = h.hop_limit.val)
    (hext : h.ext6 = if 65535 < req.payload.length ∧ req.protocol ≠ 0 then .Jumbo else .None)
    (hbody : req.payload = held bytes body)
    (size : IpSpec.sendPayloadLength6 req < 2 ^ 32)
    (supplied : 65535 < req.payload.length → req.protocol = 0 →
      suppliedJumbo6 req.payload = some req.payload.length) :
    ∃ fr, send.frame_of inst next h body none now = ok fr ∧ FrameIn bytes fr ∧
      fr.next_hop = next ∧ IpSpec.Emits6 m req (frameBytes bytes fr) := by
  have L32 : req.payload.length < 2 ^ 32 := by
    have : req.payload.length ≤ IpSpec.sendPayloadLength6 req := by
      unfold IpSpec.sendPayloadLength6; omega
    omega
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst body hb
  have nv : n.val = req.payload.length := by rw [hnv, hbody]
  have hc : (UScalar.cast .Usize n).val = n.val := cast_usize_small n (by omega)
  obtain ⟨blen, hbl, hblv⟩ := ok_of_spec (Usize.add_spec (x := 0#usize)
    (y := UScalar.cast .Usize n) (by rw [hc]; scalar_tac))
  have blenv : blen.val = req.payload.length := by rw [hblv, hc, nv]; simp
  obtain ⟨e, a1, hw, e48, emits⟩ := write_head6_spec (Array.repeat 72#usize 0#u8) h blen now
    src dst hs hd m req rs rd rtos rproto rhop hext blenv.symm size supplied
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := e) (y := 0#usize) (by scalar_tac))
  have i3v : i3.val = e.val := by rw [hi3v]; simp
  have i4v : (UScalar.cast .U8 i3).val = e.val := by rw [cast_u8_small i3 (by omega), i3v]
  have fbytes : frameBytes bytes (engine.Frame.mk next a1 (UScalar.cast .U8 i3) body) =
      (octets a1.val).take e.val ++ req.payload := by
    show octets (a1.val.take (UScalar.cast .U8 i3).val) ++ held bytes body = _
    rw [i4v, hbody]; simp only [octets, List.map_take]
  refine ⟨engine.Frame.mk next a1 (UScalar.cast .U8 i3) body, ?_,
    ⟨by show (UScalar.cast .U8 i3).val ≤ 72; omega, hb⟩, rfl, by rw [fbytes]; exact emits⟩
  simp [send.frame_of, hn, lift, hbl, hw, hi3]

/-- The IPv6 history after a send of the packet from frame `fr`: with
discovery on, `keep_sent` and the oldest charge `evc` as the spec's
`record`; off, unchanged. -/
theorem kept6_record {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (fr : engine.Frame B) (fin : FrameIn bytes fr) (kept evc : U64)
    (hkv : kept.val = if s.config.discover6 = true then
      1 + ((frameBytes bytes fr).take (IpSpec.quoteRoom true)).length else 0)
    (hevcv : ∀ ys, DequeProofs.Holds s.sent ys → evc.val =
      if s.config.discover6 = true ∧ H.val ≤ ys.length then
        ((ys.head?.map (fun q => 1 + (sentBytes bytes q).length)).getD 0) else 0) :
    ∃ D : fictionet_core.deque.Deque (engine.Sent B) H,
      (∀ s1 : engine.Ip B Q S F H, s1.sent = s.sent → s1.now = s.now →
        (if s.config.discover6 = true then send.Ip.keep_sent inst s1 fr true else ok s1) =
          ok { s1 with sent := D }) ∧
      (∃ zs, DequeProofs.Holds D zs ∧
        m.record (conf s.config Q S F H) true [frameBytes bytes fr] =
          zs.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) ∧
        zs.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ (∀ p ∈ zs, SentIn bytes p) ∧
        ∀ p ∈ zs, p.at.val ≤ s.now.val) ∧
      IpSpec.storageList (fun x => x.bytes.length)
          (m.record (conf s.config Q S F H) true [frameBytes bytes fr]) + evc.val =
        IpSpec.storageList (fun x => x.bytes.length) m.sent + kept.val := by
  obtain ⟨ys, hys, hmys, ordered, sin, before⟩ := rel.sent
  have ysH : ys.length ≤ H.val := hys.2.1
  have evv := hevcv ys hys
  by_cases d : s.config.discover6 = true
  · obtain ⟨p, hp, pin, pat, pv6, pbytes⟩ := sent_prefix_spec bytes inst laws fr fin true s.now
    obtain ⟨r0, D, hpush, hholds, -⟩ := push_over_spec s.sent ys hys p
    have pos : 0 < H.val := by
      have := rel.valid.history (.inr d); simpa [conf] using this
    have rows := sent_push_rows bytes (2 * (conf s.config Q S F H).mdl) ys p H.val
    have row : sentRow bytes (2 * (conf s.config Q S F H).mdl) p =
        ⟨true, (frameBytes bytes fr).take (IpSpec.quoteRoom true),
          m.now + 2 * (conf s.config Q S F H).mdl⟩ := by
      simp only [sentRow, pv6, pbytes, pat, rel.now]
    have record : m.record (conf s.config Q S F H) true [frameBytes bytes fr] =
        ((ys ++ [p]).drop (ys.length + 1 - H.val)).map
          (sentRow bytes (2 * (conf s.config Q S F H).mdl)) := by
      rw [rows, row]
      simp [IpSpec.Machine.record, conf, d, hmys]
    refine ⟨D, ?_, ⟨_, hholds, record, ?_, ?_, ?_⟩, ?_⟩
    · intro s1 h1 h2
      simp [send.Ip.keep_sent, d, h1, h2, hp, hpush]
    · apply List.Pairwise.drop
      rw [List.pairwise_append]
      refine ⟨ordered, by simp, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton.mp hb, pat]
      exact before a ha
    · intro q hq
      rcases List.mem_append.mp (List.mem_of_mem_drop hq) with hq | hq
      · exact sin q hq
      · rw [List.mem_singleton.mp hq]; exact pin
    · intro q hq
      rcases List.mem_append.mp (List.mem_of_mem_drop hq) with hq | hq
      · exact before q hq
      · rw [List.mem_singleton.mp hq, pat]
    · rw [record, evv, hkv]
      simp only [d, true_and, ↓reduceIte]
      rw [sent_push_storage bytes _ ys p H.val pos ysH, hmys, pbytes]
  · have off : (conf s.config Q S F H).discover6 = false := by simpa [conf] using d
    refine ⟨s.sent, ?_, ⟨ys, hys, ?_, ordered, sin, before⟩, ?_⟩
    · intro s1 h1 h2
      simp only [d, Bool.false_eq_true, ↓reduceIte]
      rw [← h1]
    · rw [← hmys]; simp [IpSpec.Machine.record, off]
    · rw [evv, hkv]; simp [IpSpec.Machine.record, off, d]

set_option maxHeartbeats 4000000 in
/-- `transmit` for a whole IPv6 packet, no ICMP header and nothing freed,
with the extension header a whole send of `req` takes: the packet written
is the one `Emits6` asks for; taken, the spec's `send6` successor through
the engine's next hop fits and is related, and the stream is unchanged
(an IPv6 packet sent whole takes no Identification); refused, the engine
is unchanged and no successor of any packet `Emits6` admits through any
next hop fits. -/
theorem transmit6_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (h : send.Head) (body : types.Held B) (hb : HeldIn bytes body)
    (src dst : U128) (hs : h.source = .V6 src) (hd : h.destination = .V6 dst)
    (req : IpSpec.Send) (rs : req.source = a16 src) (rd : req.destination = a16 dst)
    (rtos : req.tos = h.tos.val) (rproto : req.protocol = h.protocol.val)
    (rhop : req.hopLimit.getD m.hopLimit = h.hop_limit.val)
    (hext : h.ext6 = if 65535 < req.payload.length ∧ req.protocol ≠ 0 then .Jumbo else .None)
    (hbody : req.payload = held bytes body)
    (size : IpSpec.sendPayloadLength6 req < 2 ^ 32)
    (supplied : 65535 < req.payload.length → req.protocol = 0 →
      suppliedJumbo6 req.payload = some req.payload.length) :
    ∃ r s' P, send.Ip.transmit inst s h body none 0#u64 = ok (r, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧ IpSpec.Emits6 m req P ∧
      if r = true then
        ∃ hop routes, IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination
            req.tos hop routes ∧
          (sent6 (conf s.config Q S F H) m P hop routes).Fits (conf s.config Q S F H) ∧
          Rel bytes s' (sent6 (conf s.config Q S F H) m P hop routes) ∧ s'.ids = s.ids
      else s' = s ∧ ∀ P' hop routes, IpSpec.Emits6 m req P' →
        IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination req.tos
          hop routes →
        ¬ (sent6 (conf s.config Q S F H) m P' hop routes).Fits (conf s.config Q S F H) := by
  have frameFor := fun next => frame_of6_spec bytes inst.coreconvertAsRefSelfSliceU8Inst next h
    body hb s.now src dst hs hd m req rs rd rtos rproto rhop hext hbody size supplied
  obtain ⟨fr0, -, -, -, emits0⟩ := frameFor h.destination
  -- The refusal for any packet, from the refusal for one.
  have d16 : req.destination.length = 16 := by rw [rd]; exact length_a16 dst
  have defaults : ∀ g ∈ IpSpec.gateways (conf s.config Q S F H) true, g.length = 16 := by
    intro g mem
    rw [← gatewayList_addr s.config Q S F H] at mem
    obtain ⟨a, am, rfl⟩ := List.mem_map.mp mem
    rw [length_addr, gatewayList_family s.config true a am]; rfl
  have every : ∀ P hop routes, IpSpec.Emits6 m req P →
      IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination req.tos hop
        routes →
      ¬ (sent6 (conf s.config Q S F H) m P hop routes).Fits (conf s.config Q S F H) →
      ∀ P' hop' routes', IpSpec.Emits6 m req P' →
        IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination req.tos
          hop' routes' →
        ¬ (sent6 (conf s.config Q S F H) m P' hop' routes').Fits (conf s.config Q S F H) :=
    fun P hop routes e nh no P' hop' routes' e' nh' fits' =>
      no ((sent6_fits_iff d16 rel.routeFamily defaults e e' nh nh').mpr fits')
  -- The next hop.
  obtain ⟨o, ho, hop⟩ := next_hop_spec bytes inst s m rel h.source h.destination h.tos
    (by rw [hs, hd]; rfl)
  have src' : addr h.source = req.source := by rw [hs, rs]; rfl
  have dst' : addr h.destination = req.destination := by rw [hd, rd]; rfl
  have v6 : isV6 h.destination = true := by rw [hd]; rfl
  rw [src', dst', v6, ← rtos] at hop
  rcases o with _ | ⟨next, added⟩
  · -- No next hop: refused, and no next hop exists in the spec.
    refine ⟨false, s, _, by unfold send.Ip.transmit; rw [ho, bind_ok], rfl, HandlesStep.refl s,
      emits0, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun _ _ _ _ nh => (hop (routable_of_nextHop nh)).elim⟩
  obtain ⟨nh, nfam, nadd⟩ := hop
  have nlen : (addr next).length = 16 := by rw [length_addr, nfam]; rfl
  -- The frame.
  obtain ⟨fr, hfr, fin, fnext, emits⟩ := frameFor next
  generalize hP : frameBytes bytes fr = P at emits
  have fview : frame bytes fr = ⟨addr next, P⟩ := by
    show (⟨addr fr.next_hop, frameBytes bytes fr⟩ : IpSpec.Frame) = _
    rw [fnext, hP]
  have plen : P.length = 40 + IpSpec.sendPayloadLength6 req := emits.1
  obtain ⟨n6, hn6, hn6v⟩ := frame_charge bytes inst.coreconvertAsRefSelfSliceU8Inst fr fin
    (by rw [fview]; show (addr next).length + P.length < 2 ^ 64; rw [nlen, plen]; omega)
  have n6v : n6.val = 16 + P.length := by
    rw [hn6v, fview]; show (addr next).length + P.length = _; rw [nlen]
  -- An IPv6 packet takes no Identification.
  have hkey : send.taken_key h = ok none := by
    rw [taken_key_spec]; simp only [hs, hd]
  have hkc : send.key_charge none = ok 0#u64 := rfl
  -- What the history keeps and frees.
  obtain ⟨kept, hk, hkv⟩ : ∃ kept : U64,
      (if s.config.discover6 = true then
        send.kept_charge inst.coreconvertAsRefSelfSliceU8Inst fr true else ok 0#u64) = ok kept ∧
      kept.val = if s.config.discover6 = true then
        1 + ((frameBytes bytes fr).take (IpSpec.quoteRoom true)).length else 0 := by
    by_cases d : s.config.discover6 = true
    · obtain ⟨c, hc, hcv⟩ := kept_charge_spec bytes inst.coreconvertAsRefSelfSliceU8Inst fr fin
        true
      exact ⟨c, by simp only [d, ↓reduceIte, hc], by simp only [d, ↓reduceIte, hcv]⟩
    · exact ⟨0#u64, by simp only [d, Bool.false_eq_true, ↓reduceIte],
        by simp only [d, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  have keptSmall : kept.val ≤ 1233 := by
    rw [hkv]; split
    · simp only [List.length_take, IpSpec.quoteRoom, ↓reduceIte]; omega
    · omega
  obtain ⟨ys, hys, hmys, -, -, -⟩ := rel.sent
  obtain ⟨ys', hys', -, c, hc, hcv⟩ := oldest_sent_charge_spec bytes inst s m rel
  have same := DequeProofs.holds_unique s.sent ys ys' hys hys'
  subst same
  replace hcv : c.val = (ys.head?.map (fun q => 1 + (sentBytes bytes q).length)).getD 0 := by
    rw [hcv]; clear hys hmys hys'; cases ys <;> rfl
  obtain ⟨i5, hi5, hi5v⟩ := DequeProofs.len_spec s.sent ys hys
  obtain ⟨evc, hevc, hevcv⟩ : ∃ evc : U64,
      (if (s.config.discover6 && decide (i5 ≥ H)) = true then send.Ip.oldest_sent_charge inst s
        else ok 0#u64) = ok evc ∧
      evc.val = if s.config.discover6 = true ∧ H.val ≤ ys.length then
        ((ys.head?.map (fun q => 1 + (sentBytes bytes q).length)).getD 0) else 0 := by
    by_cases d : s.config.discover6 = true ∧ H.val ≤ ys.length
    · have ge : i5 ≥ H := (UScalar.le_equiv _ _).mpr (by omega)
      exact ⟨c, by simp [d.1, ge, hc], by rw [ite_yes d, hcv]⟩
    · refine ⟨0#u64, ?_, by rw [ite_no d]; rfl⟩
      by_cases d6 : s.config.discover6 = true
      · have : ¬ i5 ≥ H := fun g => d ⟨d6, by have := (UScalar.le_equiv _ _).mp g; omega⟩
        simp [d6, this]
      · simp [d6]
  have sentStorage : IpSpec.storageList (fun x => x.bytes.length) m.sent ≤ s.storage.val := by
    rw [← rel.storage]; exact sent_le_storage m
  have evcle : evc.val ≤ s.storage.val := by
    rw [hevcv]; split
    · cases ys with
      | nil => simp
      | cons q rest =>
        rw [hmys, List.map_cons, IpSpec.storageList_cons] at sentStorage
        simp only [sentRow] at sentStorage
        simp only [List.head?_cons, Option.map_some, Option.getD_some]
        omega
    · omega
  obtain ⟨D, hist, hD, hcost⟩ := kept6_record bytes inst laws s m rel fr fin kept evc hkv
    (fun ys2 h2 => by rw [DequeProofs.holds_unique s.sent ys2 ys h2 hys]; exact hevcv)
  rw [hP] at hD hcost
  -- The charge.
  obtain ⟨rc, hrc, hrcv⟩ := route_charge_spec added
  have rcle : rc.val ≤ 33 := by
    rw [hrcv]; rcases added with _ | r
    · simp
    · simp only [Option.map_some, Option.getD_some, route, length_addr]
      split <;> split <;> omega
  have n6small : n6.val < 2 ^ 34 := by rw [n6v, plen]; omega
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := n6) (by scalar_tac))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.add_spec (x := i2) (y := kept) (by scalar_tac))
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (U64.add_spec (x := i3) (y := rc) (by scalar_tac))
  obtain ⟨charge, hch, hchv⟩ := ok_of_spec (U64.add_spec (x := i4) (y := 0#u64) (by scalar_tac))
  obtain ⟨rel0, hrel0, hrel0v⟩ := ok_of_spec (U64.add_spec (x := evc) (y := 0#u64) (by scalar_tac))
  have rel0v : rel0.val = evc.val := by rw [hrel0v]; simp
  have chv : charge.val = 1 + (16 + P.length) + kept.val + rc.val := by
    have one : (1#u64 : U64).val = 1 := rfl
    have zero : (0#u64 : U64).val = 0 := rfl
    omega
  -- The spec successor's storage.
  have routesCost : IpSpec.storageList (fun r => r.destination.length + r.gateway.length)
      (m.routes ++ (added.map route).toList) =
      IpSpec.storageList (fun r => r.destination.length + r.gateway.length) m.routes + rc.val := by
    rw [hrcv]; rcases added with _ | r
    · simp
    · simp [IpSpec.storageList_append_one]
  have st := sent6_storage_sum (conf s.config Q S F H) m P (addr next)
    (m.routes ++ (added.map route).toList)
  rw [routesCost, rel.storage, nlen] at st
  have stv : (sent6 (conf s.config Q S F H) m P (addr next)
      (m.routes ++ (added.map route).toList)).storage + evc.val =
        s.storage.val + charge.val := by
    omega
  -- The room the engine checks is the room the successor needs.
  obtain ⟨txs, htx, hmtx, txin⟩ := rel.transmitted
  obtain ⟨xs, hxs, hmxs⟩ := rel.routes
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have fitsIff : (sent6 (conf s.config Q S F H) m P (addr next)
      (m.routes ++ (added.map route).toList)).Fits (conf s.config Q S F H) ↔
      (s.storage.val - rel0.val + charge.val ≤ s.config.state_budget.val ∧
        m.transmitted.length + (1#u64 : U64).val ≤ Q.val ∧
        (false = true → m.recent.length < min H.val 65536) ∧
        (added.isSome = true → m.routes.length < H.val)) := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := rel.fits
    rw [rel0v]
    constructor
    · rintro ⟨g1, -, g3, -, -, -, -, -, g9, -⟩
      refine ⟨by rw [bv] at g1; omega, ?_, by simp, ?_⟩
      · simp only [sent6, List.length_append, List.length_singleton] at g3
        show _ + 1 ≤ _; exact g3
      · intro some
        simp only [sent6, List.length_append] at g9
        rcases added with _ | r
        · simp at some
        · simp only [Option.map_some, Option.toList_some, List.length_singleton, conf] at g9
          omega
    · rintro ⟨g1, g3, -, g9⟩
      refine ⟨by rw [bv]; omega, f2, ?_, f4, f5, f6, f7, f8, ?_, f10⟩
      · simp only [sent6, List.length_append, List.length_singleton]
        exact g3
      · simp only [sent6, List.length_append]
        rcases added with _ | r
        · simpa using f9
        · have := g9 rfl; simp only [Option.map_some, Option.toList_some, List.length_singleton,
            conf]; omega
  have hroom := room_for_spec bytes inst s m rel charge rel0 1#u64 false added.isSome
    (by rw [rel0v]; exact evcle)
  have tk : ∀ s1 : engine.Ip B Q S F H, send.Ip.take_id inst s1 none h.draws = ok s1 :=
    fun _ => rfl
  by_cases room : s.storage.val - rel0.val + charge.val ≤ s.config.state_budget.val ∧
      m.transmitted.length + (1#u64 : U64).val ≤ Q.val ∧
      (false = true → m.recent.length < min H.val 65536) ∧
      (added.isSome = true → m.routes.length < H.val)
  · -- Taken.
    have fitS := fitsIff.mpr room
    obtain ⟨r1, r2, r3, r4⟩ := room
    replace hroom : send.Ip.room_for inst s charge rel0 1#u64 false added.isSome = ok true := by
      rw [hroom]; exact congrArg ok (decide_eq_true ⟨r1, r2, r3, r4⟩)
    obtain ⟨rts, hadd, hrts⟩ := add_route_spec inst s xs hxs added (fun sm => by
      have := r4 sm; rw [hmxs, List.length_map] at this; exact this)
    obtain ⟨r0, q, hpush, cases⟩ := QueueProofs.push_spec s.transmitted txs htx fr
    rcases cases with ⟨_, rfl, hq⟩ | ⟨ge, -, -⟩
    swap; · rw [hmtx, List.length_map] at r2; simp at r2; omega
    obtain ⟨v, hv, hvv⟩ := account_spec inst
      { s with routes := rts, sent := D, transmitted := q } rel0 charge
      (by show rel0.val ≤ s.storage.val; rw [rel0v]; exact evcle) r1
    refine ⟨true, { s with routes := rts, sent := D, transmitted := q, storage := v },
      P, ?_, rfl, HandlesStep.of_same rfl rfl rfl rfl, emits, ?_⟩
    · unfold send.Ip.transmit
      simp only [ho, bind_ok, is_v6_spec, v6, hfr, hkey, ↓reduceIte, hk, hi5,
        hevc, hn6, hi2, hi3, hrc, hi4, hkc, hch, hrel0, is_some_eq, Option.isSome_none, hroom,
        hadd, tk, hist { s with routes := rts } rfl rfl, hpush]
      simp [hv]
    · simp only [↓reduceIte]
      refine ⟨addr next, m.routes ++ (added.map route).toList, nh, fitS, ?_, trivial⟩
      rw [sent6_sentOne, ← fview]
      refine sent_rel bytes s m rel true (frame bytes fr) m.recent _ rts s.recent s.ids D q v
        ⟨xs ++ added.toList, hrts, by rw [hmxs, List.map_append]; rcases added <;> rfl⟩
        (nh.routes_nodup rel.oneRoute)
        (nh.routes_family rel.routeFamily (fun g mem => by simpa using defaults g mem))
        rel.recent rel.ids (by rw [fview]; exact hD)
        ⟨txs ++ [fr], hq, by rw [hmtx, List.map_append, List.map_singleton], by
          intro f hf
          rcases List.mem_append.mp hf with hf | hf
          · exact txin f hf
          · rw [List.mem_singleton.mp hf]; exact fin⟩
        ?_ (by rw [fview, ← sent6_sentOne]; exact fitS)
      rw [fview, ← sent6_sentOne, hvv, rel0v]
      change _ = s.storage.val - evc.val + charge.val
      omega
  · -- Refused.
    replace hroom : send.Ip.room_for inst s charge rel0 1#u64 false added.isSome = ok false := by
      rw [hroom]; exact congrArg ok (decide_eq_false room)
    refine ⟨false, s, P, ?_, rfl, HandlesStep.refl s, emits, ?_⟩
    · unfold send.Ip.transmit
      simp only [ho, bind_ok, is_v6_spec, v6, hfr, hkey, ↓reduceIte, hk, hi5,
        hevc, hn6, hi2, hi3, hrc, hi4, hkc, hch, hrel0, is_some_eq, Option.isSome_none, hroom,
        Bool.false_eq_true]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, every P _ _ emits nh (fun f => room (fitsIff.mp f))⟩

end Transmit6

end IpRust

#print axioms IpRust.jumboField6_supplied
#print axioms IpRust.sent6_fits_iff
#print axioms IpRust.sent6_storage_sum
#print axioms IpRust.write_head6_spec
#print axioms IpRust.frame_of6_spec
#print axioms IpRust.kept6_record
#print axioms IpRust.transmit6_spec
