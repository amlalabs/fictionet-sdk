import IpRustNextHop
import IpRustPutOptions
import CodecMeaning.Checksum
import IpLeast

/-! # Receiving an IPv4 datagram: the checks before dispatch

`receive.Ip.packet4` first decides whether a datagram is well formed
(`IpSpec.WellFormed4`, RFC 791 3.1, RFC 1122 3.2.1.1, 3.2.1.2) and addressed
to this host (`IpSpec.Addressed4`, RFC 1122 3.2.1.3, 3.3.6). Under `Rel`
these are the spec's checks:

* `internet_spec`: the Internet checksum of a slice is zero exactly when the
  octets verify (`ChecksumVerifies`).
* `well_formed4_spec`: `well_formed4` returns the header length and Total
  Length exactly for a `WellFormed4` packet, none otherwise.
* `loopback4_spec`, `class_e4_spec`, `groups_conf`, `destined4_spec`,
  `valid_source4_spec`, `addressed4_spec`: the address checks are the
  configuration view's (`conf`).
* `single_host4_spec`, `may_report4_spec`: whether an error about the
  datagram may be sent is `IpSpec.mayReport4` (RFC 1122 3.2.2).
* `reportView`, `errorSource4_iff`, `error_source4_spec`,
  `quote_length4_spec`, `error_goes4_spec`: for an IPv4 report the engine's
  source is one `ErrorSource` permits (none exactly when there is none), its
  short quote is `IpSpec.shortQuote4` (the least `ErrorAction.send`
  permits, `IpLeast.lean`), its long quote at most 548 octets, and the
  message's charge is `9 +` the quote.
* `packet4_malformed`, `packet4_misaddressed`: the two silent discards of
  `packet4` as `LowerStep`s (`Receive4.malformed`, `Receive4.misaddressed`):
  the engine is unchanged and the spec admits the drop, which leaves the
  machine as it was (`Machine.drop`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt)

/-- The spec's view of how a datagram arrived. -/
def linkCast : types.LinkCast → IpSpec.LinkCast
  | .Unicast => .unicast
  | .Multicast => .multicast
  | .Broadcast => .broadcast

/-! ## Reading the header -/

theorem byteAt_octets_lt (l : List U8) (i : Nat) : byteAt (octets l) i < 256 := by
  unfold byteAt
  cases h : (octets l)[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt

@[step]
theorem be16_val (p : Slice U8) (i : Usize) (hi : i.val ≤ 64) :
    wire.be16 p i ⦃ v => v.val = byteAt (octets p.val) i.val * 256 +
      byteAt (octets p.val) (i.val + 1) ⦄ := by
  unfold wire.be16
  step*
  have hh : high.val = i1.val := by
    rw [high_post, UScalar.cast_val_eq]; have := i1.hBounds; simp at this ⊢; omega
  have hl : low.val = i3.val := by
    rw [low_post, UScalar.cast_val_eq]; have := i3.hBounds; simp at this ⊢; omega
  have b1 : i1.val < 256 := by have := i1.hBounds; simpa using this
  have b3 : i3.val < 2 ^ 8 := by have := i3.hBounds; simpa using this
  have h4 : i4.val = i1.val <<< 8 := by
    rw [i4_post, hh, Nat.shiftLeft_eq]
    have size : U16.size = 65536 := by simp [U16.size, U16.numBits]
    rw [size]
    apply Nat.mod_eq_of_lt
    omega
  rw [UScalar.val_or, h4, hl, shift_or _ _ _ b3, i1_post, i3_post, i2_post]
  rfl

/-- The Internet checksum of a slice is zero exactly when its octets verify
(RFC 1071; RFC 1122 3.2.1.2). -/
theorem internet_spec (bytes : Slice U8) :
    ∃ v, fictionet_codec.checksum.internet bytes = ok v ∧
      (v.val = 0 ↔ FictionetSpec.Ip.ChecksumVerifies (octets bytes.val)) := by
  let inst := fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8
  unfold fictionet_codec.checksum.internet
  rw [CodecMeaning.new_spec, bind_ok]
  obtain ⟨piece, tick, rest, creates, reads⟩ :=
    CodecMeaning.step_buffer id inst (fun _ => rfl) { sum := 0#u16, odd := none } (0#u64 : U64)
      bytes
  rw [creates, bind_ok, reads, bind_ok]
  have sum := CodecMeaning.holds_foldl bytes.val { sum := 0#u16, odd := none } []
    CodecMeaning.holds_new
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (CodecMeaning.value_holds _ _ (by simpa using sum))
  refine ⟨v, hv, ?_⟩
  rw [hvv, FictionetSpec.Ip.ChecksumVerifies, toWire_octets]
  unfold Wire.internetChecksum
  have range : Wire.onesSum bytes.val < 65536 := Wire.foldCarries_lt _
  omega

@[step]
theorem internet_step (bytes : Slice U8) :
    fictionet_codec.checksum.internet bytes ⦃ v =>
      v.val = 0 ↔ FictionetSpec.Ip.ChecksumVerifies (octets bytes.val) ⦄ := by
  obtain ⟨v, hv, hvv⟩ := internet_spec bytes
  rw [hv]
  simpa using hvv

/-- What `well_formed4` returns: none exactly for a datagram that is not
`WellFormed4`, else IHL times four and Total Length. -/
def WellFormedResult (p : List UInt8) : Option (Usize × Usize) → Prop
  | none => ¬ IpSpec.WellFormed4 p
  | some (ihl, total) => IpSpec.WellFormed4 p ∧
      ihl.val = FictionetSpec.Ip.v4Ihl p * 4 ∧ total.val = FictionetSpec.Ip.v4TotalLength p

theorem well_formed4_step (p : Slice U8) :
    receive.well_formed4 p ⦃ o => WellFormedResult (octets p.val) o ⦄ := by
  have hlen : (octets p.val).length = p.val.length := octets_length _
  have total4 : FictionetSpec.Ip.v4TotalLength (octets p.val) =
      byteAt (octets p.val) 2 * 256 + byteAt (octets p.val) 3 := by
    simp [FictionetSpec.Ip.v4TotalLength, FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat,
      List.range_succ]
  unfold receive.well_formed4
  step*
  · have : p.val.length < 20 := by scalar_tac
    simp only [WellFormedResult, IpSpec.WellFormed4]
    omega
  all_goals
    have b0 : byteAt (octets p.val) 0 = first.val := by
      have : 0 < p.val.length := by scalar_tac
      simp [byteAt, octets, List.getElem?_eq_getElem this, first_post, octet_toNat]
    have v1 : i1.val = first.val / 16 := by rw [i1_post, Nat.shiftRight_eq_div_pow]
  · have : i1.val ≠ 4 := by simpa [u_eq] using ‹(i1 != 4#u8) = true›
    simp only [WellFormedResult, IpSpec.WellFormed4]
    omega
  all_goals
    have version : first.val / 16 = 4 := by
      have := ‹¬ (i1 != 4#u8) = true›
      simp [u_eq] at this
      omega
    have v2 : ihl.val = FictionetSpec.Ip.v4Ihl (octets p.val) * 4 := by
      rw [ihl_post, i3_post, U8.cast_Usize_val_eq, i2_post, UScalar.val_and,
        show (15#u8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        FictionetSpec.Ip.v4Ihl, b0]
  · have : ihl.val < 20 := by scalar_tac
    simp only [WellFormedResult, IpSpec.WellFormed4]
    omega
  all_goals
    have big : 20 ≤ ihl.val := by scalar_tac
    have v3 : total.val = FictionetSpec.Ip.v4TotalLength (octets p.val) := by
      rw [total_post, U16.cast_Usize_val_eq, i4_post, total4]
  · have : total.val < ihl.val := by scalar_tac
    simp only [WellFormedResult, IpSpec.WellFormed4]
    omega
  · have : p.val.length < total.val := by scalar_tac
    simp only [WellFormedResult, IpSpec.WellFormed4]
    omega
  all_goals
    have hs : octets s.val = IpSpec.header4 (octets p.val) := by
      rw [s_post, List.slice_zero_j, IpSpec.header4, ← v2]
      simp [octets, List.map_take]
  · have : ¬ i6.val = 0 := by simpa [u_eq] using ‹(i6 != 0#u16) = true›
    rw [i6_post, hs] at this
    simp only [WellFormedResult, IpSpec.WellFormed4]
    intro w
    exact this w.2.2.2.2.2
  · have sum : i6.val = 0 := by simpa [u_eq] using ‹¬ (i6 != 0#u16) = true›
    rw [i6_post, hs] at sum
    have : total.val ≤ p.val.length := by scalar_tac
    have : ihl.val ≤ total.val := by scalar_tac
    simp only [WellFormedResult, IpSpec.WellFormed4]
    refine ⟨⟨by scalar_tac, by omega, by omega, by omega, by omega, sum⟩, v2, v3⟩

/-- Four octets at `i` read most significant first are the address `x`. -/
theorem slice_a4 (o : List UInt8) (i : Nat) (x : U32) (hi : 4 ≤ i) (h : i + 4 ≤ o.length)
    (hx : x.val = byteAt o i * 16777216 + byteAt o (i + 1) * 65536 + byteAt o (i + 2) * 256 +
      byteAt o (i + 3)) :
    FictionetSpec.Ip.slice o i 4 = a4 x := by
  have hm : x.val < 2 ^ 32 := by scalar_tac
  have e : FictionetSpec.Ip.slice o i 4 = FictionetSpec.Ip.slice (o.drop (i - 4)) 4 4 := by
    simp only [FictionetSpec.Ip.slice, List.drop_drop]
    congr 2
    omega
  have b : ∀ j, byteAt (o.drop (i - 4)) j = byteAt o (i - 4 + j) := by
    intro j
    simp [byteAt, List.getElem?_drop]
  rw [e, a4, slice4_eq _ _ hm (by simp; omega), b, b, b, b, hx,
    show i - 4 + 4 = i by omega, show i - 4 + 5 = i + 1 by omega,
    show i - 4 + 6 = i + 2 by omega, show i - 4 + 7 = i + 3 by omega]

/-! ## The address checks (RFC 1122 3.2.1.3, 3.3.6) -/

theorem loopback4_spec (a : U32) : engine.loopback4 a = ok (IpSpec.loopback4 (a4 a)) := by
  obtain ⟨y, hy, hv⟩ := shift24 a
  unfold engine.loopback4
  simp only [hy, bind_ok, IpSpec.loopback4, byte0_a4]
  congr 1
  rw [Bool.eq_iff_iff]
  simp [u_eq, hv]

theorem class_e4_spec (a : U32) : engine.class_e4 a = ok (IpSpec.classE4 (a4 a)) := by
  obtain ⟨y, hy, hv⟩ := shr32 a 28#i32 (by decide) (by decide)
  have av : a.val < 2 ^ 32 := by scalar_tac
  unfold engine.class_e4
  simp only [hy, bind_ok, IpSpec.classE4, byte0_a4]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [u_eq, hv, decide_eq_true_eq, beq_iff_eq]
  have : (28#i32).val.toNat = 28 := rfl
  rw [this]
  constructor <;> intro h <;> simp at h ⊢ <;> omega

theorem groups_conf (c : config.Config) (Q S F H : Usize) (x : U32) :
    (conf c Q S F H).groups4 (a4 x) = decide (x ∈ listed c.groups4) := by
  simp only [conf]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, e⟩; rw [a4_inj e]; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

/-- RFC 1122 3.2.1.3: the destinations this host takes (`IpSpec.destined4`). -/
theorem destined4_spec (c : config.Config) (Q S F H : Usize) (a : U32) :
    engine.Config.destined4 c a = ok (IpSpec.destined4 (conf c Q S F H) (a4 a)) := by
  unfold engine.Config.destined4
  simp only [loopback4_spec, local4_spec c Q S F H, broadcast_to4_spec c Q S F H,
    multicast4_spec, has32_spec, bind_ok, IpSpec.destined4, groups_conf]
  cases IpSpec.loopback4 (a4 a) <;> cases (conf c Q S F H).local4 (a4 a) <;>
    cases IpSpec.broadcastTo4 (conf c Q S F H) (a4 a) <;> simp

/-- RFC 1122 3.2.1.3: the sources this host accepts (`IpSpec.validSource4`). -/
theorem valid_source4_spec (c : config.Config) (Q S F H : Usize) (a : U32) :
    engine.Config.valid_source4 c a = ok (IpSpec.validSource4 (conf c Q S F H) (a4 a)) := by
  unfold engine.Config.valid_source4
  simp only [IpSpec.validSource4, limited4_a4, broadcast_conf, has32_spec, multicast4_spec,
    loopback4_spec, class_e4_spec, bind_ok]
  by_cases mx : a = core.num.U32.MAX
  · simp [mx]
  · simp only [mx, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and]
    cases decide (a ∈ listed c.broadcast4) <;> simp [Bool.and_assoc]

/-- RFC 1122 3.2.2: a source that defines a single host (`IpSpec.singleHost4`). -/
theorem single_host4_spec (c : config.Config) (Q S F H : Usize) (a : U32) :
    engine.Config.single_host4 c a = ok (IpSpec.singleHost4 (conf c Q S F H) (a4 a)) := by
  obtain ⟨y, hy, hv⟩ := shift24 a
  unfold engine.Config.single_host4
  rw [hy, bind_ok]
  have e : IpSpec.singleHost4 (conf c Q S F H) (a4 a) =
      (byteAt (a4 a) 0 != 0 && IpSpec.validSource4 (conf c Q S F H) (a4 a)) := by
    simp only [IpSpec.singleHost4, IpSpec.validSource4]
    cases IpSpec.loopback4 (a4 a) <;> cases IpSpec.limited4 (a4 a) <;>
      cases (conf c Q S F H).broadcast4 (a4 a) <;> cases IpSpec.multicast4 (a4 a) <;>
      cases IpSpec.classE4 (a4 a) <;> simp
  rw [e, byte0_a4]
  by_cases z : y = 0#u32
  · have : a.val / 16777216 = 0 := by rw [← hv, z]; rfl
    simp [z, this]
  · have : a.val / 16777216 ≠ 0 := by
      intro h; exact z (UScalar.eq_of_val_eq (by rw [hv, h]; rfl))
    have t : (a.val / 16777216 != 0) = true := by simpa using this
    simp only [z, ↓reduceIte]
    rw [valid_source4_spec c Q S F H, t, Bool.true_and]

section Receive

variable {B : Type} (bytes : B → List U8)

/-- `addressed4` is `IpSpec.Addressed4` of a datagram with that source and
destination (RFC 1122 3.2.1.3, 3.3.6). -/
theorem addressed4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (p : List UInt8) (src dst : U32) (link : types.LinkCast)
    (hs : IpSpec.source4 p = a4 src) (hd : IpSpec.destination4 p = a4 dst) :
    ∃ b, receive.Ip.addressed4 inst s src dst link = ok b ∧
      (b = true ↔ IpSpec.Addressed4 (conf s.config Q S F H) p (linkCast link)) := by
  unfold receive.Ip.addressed4
  simp only [destined4_spec s.config Q S F H, valid_source4_spec s.config Q S F H,
    broadcast_to4_spec s.config Q S F H, multicast4_spec, bind_ok,
    types.LinkCast.Insts.CoreCmpPartialEqLinkCast.eq, IpSpec.Addressed4, hs, hd]
  cases link <;>
    cases IpSpec.destined4 (conf s.config Q S F H) (a4 dst) <;>
    cases IpSpec.validSource4 (conf s.config Q S F H) (a4 src) <;>
    simp [linkCast, types.LinkCast.read_discriminant]

/-- A step that leaves the machine as it was: the spec's silent discards
(`Machine.drop` keeps the state) with no ICMP work left (`IcmpDrain.done`). -/
theorem drop_admitted {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) (p : List UInt8) (b : IpSpec.LinkCast)
    (receive : IpSpec.Receive4 (conf s.config Q S F H) m p b m) :
    IpSpec.Admitted (conf s.config Q S F H) m (.packet4 p b) m :=
  .accept (.packet4 m m m p b receive (.done m rel.controls rel.errors)) rel.fits

/-- The source and destination `packet4` reads are the spec's
(`IpSpec.source4`, `IpSpec.destination4`) once the header is there. -/
theorem addresses4 (sl : Slice U8) (long : 20 ≤ sl.val.length) :
    ∃ src dst, wire.be32 sl 12#usize = ok src ∧ wire.be32 sl 16#usize = ok dst ∧
      IpSpec.source4 (octets sl.val) = a4 src ∧ IpSpec.destination4 (octets sl.val) = a4 dst := by
  obtain ⟨src, hsrc, vs⟩ := ok_of_spec (be32_val sl 12#usize (by simp))
  obtain ⟨dst, hdst, vd⟩ := ok_of_spec (be32_val sl 16#usize (by simp))
  refine ⟨src, dst, hsrc, hdst, ?_, ?_⟩
  · exact slice_a4 _ 12 src (by omega) (by rw [octets_length]; omega) (by simpa using vs)
  · exact slice_a4 _ 16 dst (by omega) (by rw [octets_length]; omega) (by simpa using vd)

/-- RFC 1122 3.2.2: `may_report4` on a datagram of at least 20 octets with
header length `ihl` is `IpSpec.mayReport4`. -/
theorem may_report4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (d : Slice U8) (ihl : Usize) (link : types.LinkCast)
    (long : 20 ≤ d.val.length) (hihl : ihl.val = FictionetSpec.Ip.v4Ihl (octets d.val) * 4) :
    receive.Ip.may_report4 inst s d ihl link =
      ok (IpSpec.mayReport4 (conf s.config Q S F H) (octets d.val) (linkCast link)) := by
  obtain ⟨src, dst, hsrc, hdst, es, ed⟩ := addresses4 d long
  obtain ⟨pr, hpr, hprv⟩ := byte_at_spec d 9#usize
  obtain ⟨k, hk, hkv⟩ := byte_at_spec d ihl
  obtain ⟨f, hf, hfv⟩ := ok_of_spec (be16_val d 6#usize (by simp))
  have frag : (f &&& 8191#u16).val = FictionetSpec.Ip.v4FragmentOffset (octets d.val) := by
    rw [UScalar.val_and, show (8191#u16).val = 2 ^ 13 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, hfv]
    simp [FictionetSpec.Ip.v4FragmentOffset, FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat,
      List.range_succ]
  have fragb : (f &&& 8191#u16 != 0#u16) =
      (FictionetSpec.Ip.v4FragmentOffset (octets d.val) != 0) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, u_eq, frag]
    rfl
  unfold receive.Ip.may_report4
  simp only [hpr, hk, bind_ok, hdst, broadcast_to4_spec s.config Q S F H, multicast4_spec,
    types.LinkCast.Insts.CoreCmpPartialEqLinkCast.eq, hf, lift, hsrc,
    single_host4_spec s.config Q S F H, u_eq, hkv, hprv, fragb, hihl, IpSpec.mayReport4, ed, es,
    IpSpec.icmpError4, FictionetSpec.Ip.v4Protocol]
  simp only [show (9#usize).val = 9 from rfl, show (1#u8).val = 1 from rfl,
    show (3#u8).val = 3 from rfl, show (4#u8).val = 4 from rfl, show (5#u8).val = 5 from rfl,
    show (11#u8).val = 11 from rfl, show (12#u8).val = 12 from rfl]
  generalize byteAt (octets d.val) 9 = P
  generalize byteAt (octets d.val) (FictionetSpec.Ip.v4Ihl (octets d.val) * 4) = K
  generalize FictionetSpec.Ip.v4FragmentOffset (octets d.val) = Fo
  generalize IpSpec.singleHost4 (conf s.config Q S F H) (a4 src) = SH
  cases link <;>
    cases IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) <;>
    cases IpSpec.multicast4 (a4 dst) <;>
    simp [linkCast, types.LinkCast.read_discriminant]
  all_goals
    have : K = 3 ∨ K = 4 ∨ K = 5 ∨ K = 11 ∨ K = 12 ∨
        (K ≠ 3 ∧ K ≠ 4 ∧ K ≠ 5 ∧ K ≠ 11 ∧ K ≠ 12) := by omega
    rcases this with h | h | h | h | h | ⟨h3, h4, h5, h11, h12⟩ <;>
      by_cases hp : P = 1 <;> by_cases hf : Fo = 0 <;> cases SH <;> simp_all

/-- RFC 1122 3.2.1.1, 3.2.1.2 (`Receive4.malformed`): a datagram that is not
`WellFormed4` is silently discarded; the engine is unchanged. -/
theorem packet4_malformed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (draft : Draft → List U8) (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (packet : B)
    (link : types.LinkCast) (bad : ¬ IpSpec.WellFormed4 (octets (bytes packet))) :
    receive.Ip.packet4 inst s packet link = ok (true, s) ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s := by
  obtain ⟨sl, hsl, hv⟩ := laws.read packet
  obtain ⟨o, ho, hov⟩ := ok_of_spec (well_formed4_step sl)
  unfold receive.Ip.packet4
  rw [hsl, bind_ok, ho, bind_ok]
  rw [hv] at hov
  cases o with
  | some l => exact absurd hov.1 bad
  | none =>
    exact ⟨rfl, rfl, HandlesStep.refl s, m,
      drop_admitted bytes rel _ _ (.malformed m _ _ bad), rel⟩

/-- RFC 1122 3.2.1.3, 3.3.6 (`Receive4.misaddressed`): a well-formed
datagram not for this host, or from an invalid source, or a link broadcast
to a single host, is silently discarded; the engine is unchanged. -/
theorem packet4_misaddressed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (draft : Draft → List U8) (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (packet : B)
    (link : types.LinkCast) (ok_ : IpSpec.WellFormed4 (octets (bytes packet)))
    (bad : ¬ IpSpec.Addressed4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link)) :
    receive.Ip.packet4 inst s packet link = ok (true, s) ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s := by
  obtain ⟨sl, hsl, hv⟩ := laws.read packet
  obtain ⟨o, ho, hov⟩ := ok_of_spec (well_formed4_step sl)
  unfold receive.Ip.packet4
  rw [hsl, bind_ok, ho, bind_ok]
  rw [hv] at hov
  cases o with
  | none => exact absurd ok_ hov
  | some l =>
    obtain ⟨ihl, total⟩ := l
    have long : 20 ≤ sl.val.length := by
      have := ok_.1; rw [← hv, octets_length] at this; exact this
    obtain ⟨src, dst, hsrc, hdst, es, ed⟩ := addresses4 sl long
    rw [hv] at es ed
    obtain ⟨a, ha, hav⟩ := addressed4_spec inst s _ src dst link es ed
    have af : a = false := by
      cases a
      · rfl
      · exact absurd (hav.mp rfl) bad
    simp only [hsrc, hdst, ha, af, bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, HandlesStep.refl s, m,
      drop_admitted bytes rel _ _ (.misaddressed m _ _ ok_ bad), rel⟩

/-! ## The ICMP error a received IPv4 datagram raises -/

/-- The spec's view of a report the engine raises. -/
def reportView (r : engine.Report B) : IpSpec.Report :=
  { ipv6 := r.ipv6, kind := r.kind.val, code := r.code.val, pointer := r.pointer.val,
    invoking := held bytes r.invoking }

/-- RFC 1122 3.2.2: an IPv4 error is sent from an address of this host that
defines a single host, which are exactly the addresses a datagram may be
sent from (`Assignable`, RFC 1122 3.2.1.3). -/
theorem errorSource4_iff (cfg : IpSpec.Config) (r : IpSpec.Report) (v4 : r.ipv6 = false)
    (a : List UInt8) : IpSpec.ErrorSource cfg r a ↔ IpSpec.Assignable cfg false a := by
  unfold IpSpec.ErrorSource IpSpec.Assignable IpSpec.singleHost4 IpSpec.validSource4
    IpSpec.thisNetwork4
  simp only [v4, Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> simp_all [Bool.and_eq_true]

/-- The source `error_source` picks for an IPv4 report: one the spec
permits, or none when the spec has none (`ErrorAction.noSource`). -/
theorem error_source4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (r : engine.Report B)
    (v4 : r.ipv6 = false) :
    ∃ o, engine.Ip.error_source inst s r = ok o ∧
      match o with
      | some a => isV6 a = false ∧
          IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) (addr a)
      | none => ∀ a, ¬ IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a := by
  have v4' : (reportView bytes r).ipv6 = false := by simp [reportView, v4]
  obtain ⟨o, ho, hc⟩ := first_local4_spec s.config Q S F H rel.valid
  unfold engine.Ip.error_source
  simp only [v4, Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
  cases o with
  | none => exact ⟨none, rfl, fun a e => hc a ((errorSource4_iff _ _ v4' a).mp e)⟩
  | some a => exact ⟨some (.V4 a), rfl, rfl, (errorSource4_iff _ _ v4' _).mpr hc⟩

/-- The quote of an IPv4 error (`quote_length`): with `short`, the
invoking datagram's header and eight data octets (`shortQuote4`, the least
`ErrorAction.send` permits); otherwise up to 548 octets (576 in all). -/
theorem quote_length4_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) (r : engine.Report B)
    (v4 : r.ipv6 = false) (hin : HeldIn bytes r.invoking) (short : Bool) :
    ∃ q, engine.quote_length inst.coreconvertAsRefSelfSliceU8Inst r short = ok q ∧
      q.val = if short then (IpSpec.shortQuote4 (held bytes r.invoking)).length
        else min (held bytes r.invoking).length 548 := by
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst r.invoking hin
  unfold engine.quote_length
  simp only [hn, bind_ok, v4, Bool.false_eq_true, ↓reduceIte]
  cases short with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    by_cases lt : n < 548#u64
    · have : n.val < 548 := lt
      exact ⟨n, by simp [lt], by omega⟩
    · have : ¬ n.val < 548 := lt
      exact ⟨548#u64, by simp [lt], by simp; omega⟩
  | true =>
    obtain ⟨sl, hsl, hsv⟩ := held_bytes bytes laws r.invoking hin
    obtain ⟨b, hb, hbv⟩ := byte_at_spec sl 0#usize
    simp only [↓reduceIte, hsl, hb, bind_ok, lift]
    have b15 : (b &&& 15#u8).val = b.val % 16 := by
      rw [UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have small : b.val % 16 < 16 := Nat.mod_lt _ (by omega)
    have c : (UScalar.cast .U64 (b &&& 15#u8)).val = b.val % 16 := by
      rw [U8.cast_U64_val_eq, b15]
    obtain ⟨i3, h3, v3⟩ := ok_of_spec (U64.mul_spec (x := UScalar.cast .U64 (b &&& 15#u8))
      (y := 4#u64) (by scalar_tac))
    obtain ⟨cap, hcap, vcap⟩ := ok_of_spec (U64.add_spec (x := i3) (y := 8#u64) (by scalar_tac))
    simp only [h3, hcap, bind_ok]
    have capv : cap.val = FictionetSpec.Ip.v4Ihl (held bytes r.invoking) * 4 + 8 := by
      rw [vcap, v3, c, hbv, hsv]; rfl
    by_cases lt : n < cap
    · have : n.val < cap.val := lt
      exact ⟨n, by simp [lt], by simp [IpSpec.shortQuote4]; omega⟩
    · have : ¬ n.val < cap.val := lt
      exact ⟨cap, by simp [lt], by simp [IpSpec.shortQuote4]; omega⟩

/-- `error_goes` for an IPv4 report: none exactly when the spec has no
source (`ErrorAction.noSource`), else the octets the queued message takes,
`1 + 2 * 4` and the quote. -/
theorem error_goes4_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (r : engine.Report B)
    (v4 : r.ipv6 = false) (hin : HeldIn bytes r.invoking) (credit : U64) (short : Bool) :
    ∃ o, engine.Ip.error_goes inst s r credit short = ok o ∧
      match o with
      | none => ∀ a, ¬ IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a
      | some n => ∃ a q, engine.Ip.error_source inst s r = ok (some a) ∧
          engine.quote_length inst.coreconvertAsRefSelfSliceU8Inst r short = ok q ∧
          n.val = 9 + q.val := by
  obtain ⟨o, ho, hc⟩ := error_source4_spec bytes inst s m rel r v4
  obtain ⟨q, hq, hqv⟩ := quote_length4_spec bytes laws r v4 hin short
  have qsmall : q.val ≤ 548 := by
    rw [hqv]
    split
    · simp only [IpSpec.shortQuote4, List.length_take]
      have : FictionetSpec.Ip.v4Ihl (held bytes r.invoking) < 16 := by
        unfold FictionetSpec.Ip.v4Ihl; omega
      omega
    · omega
  unfold engine.Ip.error_goes
  simp only [v4, Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
  cases o with
  | none => exact ⟨none, rfl, hc⟩
  | some a =>
    obtain ⟨n, hn, hnv⟩ := octets_addr a
    have four : n.val = 4 := by
      rw [hnv]; cases a with
      | V4 x => exact length_a4 x
      | V6 x => simp [isV6] at hc
    obtain ⟨i1, h1, v1⟩ := ok_of_spec (U64.mul_spec (x := 2#u64) (y := n) (by scalar_tac))
    obtain ⟨i2, h2, v2⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := i1) (by scalar_tac))
    obtain ⟨i4, h4, v4'⟩ := ok_of_spec (U64.add_spec (x := i2) (y := q) (by scalar_tac))
    simp only [hn, h1, h2, hq, h4, bind_ok]
    exact ⟨some i4, rfl, a, q, rfl, rfl, by rw [v4', v2, v1, four]; rfl⟩

end Receive

end IpRust

#print axioms IpRust.well_formed4_step
#print axioms IpRust.internet_spec
#print axioms IpRust.addressed4_spec
#print axioms IpRust.may_report4_spec
#print axioms IpRust.single_host4_spec
#print axioms IpRust.packet4_malformed
#print axioms IpRust.packet4_misaddressed
#print axioms IpRust.errorSource4_iff
#print axioms IpRust.error_source4_spec
#print axioms IpRust.quote_length4_spec
#print axioms IpRust.error_goes4_spec
