import TcpLayer.Effect.Cookie.Encode
import TcpLayer.Effect.Cookie.Validate
import TcpLayer.Effect.Cookie.CookieOf
import TcpSegmentRfc
import TcpProtoSpec.Cookie
import RfcFormTcpCookieTag

/-! # The cookie tag of a key, and what `encode` and `validate` mean in the spec

RFC 4987 §3.6 leaves the cookie's encoding to the implementation ("The exact
mechanism for encoding state into the SYN-ACK sequence number can be
implementation dependent"). The spec names it as a `Cookie.Tag`; this file
reads it from the translated code: `tcpCookieTag key` is `keyTag key`
(`RfcFormTcpCookieTag`), the low 32 bits of SipHash-2-4, keyed with `key`
folded to two words, over the octets `CookieCodec::encode` hashes
(`TcpEffect.Cookie.messageOf`: both addresses, local port, remote port, the
peer's ISN, the epoch, the bucket). `tcpCookieTag` hides that body behind an
opaque value: proofs read it as the tag function of the key, not as the
SipHash computation (`tcpCookieTag_def` states it).

* `encode_token`: `encode` answers the spec's `Cookie.token` of that tag.
* `tokenAt_of_validate`: `validate` of SEG.ACK-1 for an ISN answers what the
  spec's `Cookie.tokenAt` answers for that ISN, with the same MSS.
* `confirms_of_validate`, `confirms_of_validate_probe`: when `validate`
  accepts SEG.ACK-1 for SEG.SEQ-1 of an <ACK> with ACK set and SYN and RST
  clear, or not for SEG.SEQ-1 but for SEG.SEQ (a window probe), the spec's
  `Cookie.confirms` answers the same MSS and ISN at the same time.

Both read `encode_eq`, `validate_effect` and `tableOf_*` only. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieTag

theorem keyWords_eq {key : Std.Array U8 32#usize} {k : U64 × U64}
    (h : fictionet_core.siphash.fold_key key = ok k) : keyWords key = k :=
  Library.ok_inj ((Classical.choose_spec (EndpointsProofs.siphash_fold_key_total key)).symm.trans h)

theorem sipOf_eq {k0 k1 v : U64} {m : Slice U8}
    (h : fictionet_core.siphash.siphash24 k0 k1 m = ok v) : sipOf (k0, k1) m = v :=
  Library.ok_inj ((Classical.choose_spec (EndpointsProofs.siphash24_total k0 k1 m)).symm.trans h)

private structure CookieTagValue where
  tag : Std.Array U8 32#usize → Cookie.Tag
  equation : tag = keyTag

private noncomputable opaque tcpCookieTagValue : CookieTagValue :=
  { tag := keyTag, equation := rfl }

noncomputable def tcpCookieTag : Std.Array U8 32#usize → Cookie.Tag :=
  tcpCookieTagValue.tag

/-- `tcpCookieTag` is the reading `keyTag` statements name. -/
theorem tcpCookieTag_eq_keyTag : tcpCookieTag = keyTag :=
  tcpCookieTagValue.equation

theorem tcpCookieTag_def (key : Std.Array U8 32#usize) :
    tcpCookieTag key = (fun net lp rp isn e b =>
    UInt32.ofBitVec (UScalar.cast .U32 (sipOf (keyWords key)
      (TcpEffect.Cookie.messageSlice (nativeEnds net lp rp) ⟨isn.toBitVec⟩
        ⟨BitVec.ofNat 64 e⟩ ⟨BitVec.ofNat 32 b.val⟩))).bv) :=
  congrFun tcpCookieTagValue.equation key

theorem nativeEnds_of (ends : conn.Ends) :
    nativeEnds (TcpSegmentRfc.netOf ends.network) (UInt16.ofBitVec ends.local_port.bv)
      (UInt16.ofBitVec ends.remote_port.bv) = ends := by
  obtain ⟨n, lp, rp⟩ := ends
  cases n <;> rfl

private theorem u64_of_val (e : U64) : (⟨BitVec.ofNat 64 e.val⟩ : U64) = e := by
  cases e; simp [UScalar.val]

private theorem u32_of_val (b : U32) : (⟨BitVec.ofNat 32 b.val⟩ : U32) = b := by
  cases b; simp [UScalar.val]

/-- `encode` answers the spec's token of `tcpCookieTag` for the pair, the
peer's ISN, the epoch and a bucket below 4. -/
theorem encode_token (codec : cookie.CookieCodec) (ends : conn.Ends) (isn : U32) (e : U64)
    (b : U32) (hb : b.val < 4) {tok : U32}
    (h : cookie.CookieCodec.encode codec ends isn e b = ok tok) :
    tok.bv = (Cookie.token (tcpCookieTag codec.key) (TcpSegmentRfc.netOf ends.network)
      (UInt16.ofBitVec ends.local_port.bv) (UInt16.ofBitVec ends.remote_port.bv)
      (UInt32.ofBitVec isn.bv) e.val ⟨b.val, hb⟩).toBitVec := by
  rw [TcpEffect.Cookie.encode_eq] at h
  obtain ⟨⟨k0, k1⟩, hk⟩ := EndpointsProofs.siphash_fold_key_total codec.key
  obtain ⟨v, hv⟩ := EndpointsProofs.siphash24_total k0 k1
    (TcpEffect.Cookie.messageSlice ends isn e b)
  rw [hk, Library.bind_ok_pair, hv, bind_ok] at h
  cases Library.ok_inj h
  have tag : tcpCookieTag codec.key (TcpSegmentRfc.netOf ends.network)
      (UInt16.ofBitVec ends.local_port.bv) (UInt16.ofBitVec ends.remote_port.bv)
      (UInt32.ofBitVec isn.bv) e.val ⟨b.val, hb⟩ = UInt32.ofBitVec (UScalar.cast .U32 v).bv := by
    simp only [tcpCookieTag_def]
    rw [keyWords_eq hk, nativeEnds_of, u64_of_val, u32_of_val,
      show (⟨(UInt32.ofBitVec isn.bv).toBitVec⟩ : U32) = isn from rfl, sipOf_eq hv]
  unfold Cookie.token
  rw [tag]
  unfold TcpEffect.Cookie.tokenOf
  have hbv : (UInt32.ofNat b.val).toBitVec = b.bv := by
    show BitVec.ofNat 32 b.bv.toNat = b.bv
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt b.bv.isLt
  simp only [UScalar.bv_or, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, hbv]
  congr 1

/-- The flags of an <ACK> with ACK set and SYN and RST clear. -/
theorem ack_only_flags (fl : U8)
    (h : fl &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) = arrive.ACK) :
    (Flags.ofNat fl.val).ack = true ∧ (Flags.ofNat fl.val).syn = false ∧
      (Flags.ofNat fl.val).rst = false := by
  have hv : fl.val &&& 22 = 16 := by
    have := congrArg UScalar.val h
    rw [UScalar.val_and] at this
    simpa [arrive.SYN_eq, arrive.ACK_eq, arrive.RST_eq] using this
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (·.testBit 4) hv
    simp only [Nat.testBit_and] at this
    simp only [Flags.ofNat]
    revert this; cases fl.val.testBit 4 <;> decide
  · have := congrArg (·.testBit 1) hv
    simp only [Nat.testBit_and] at this
    simp only [Flags.ofNat]
    revert this; cases fl.val.testBit 1 <;> decide
  · have := congrArg (·.testBit 2) hv
    simp only [Nat.testBit_and] at this
    simp only [Flags.ofNat]
    revert this; cases fl.val.testBit 2 <;> decide

/-- What `validate` answers for SEG.ACK-1 and an ISN `isn`, `Cookie.tokenAt` answers for the
<ACK> `x` of the ends' pair and that ISN at the same time: whether it is a cookie, and the MSS
of its bucket when it is (RFC 4987 §3.6). -/
theorem tokenAt_of_validate (codec : cookie.CookieCodec) (ends : conn.Ends) (x : Segment)
    (isn ak : U32) (now : U64) (r : Option U16)
    (hsrc : x.header.srcPort = UInt16.ofNat ends.remote_port.val)
    (hdst : x.header.dstPort = UInt16.ofNat ends.local_port.val)
    (hack : x.header.ack = UInt32.ofNat ak.val)
    (hval : cookie.CookieCodec.validate codec ends isn (core.num.U32.wrapping_sub ak 1#u32) now =
      ok r) :
    Cookie.tokenAt (tcpCookieTag codec.key) (TcpSegmentRfc.netOf ends.network) now.val x
        (UInt32.ofBitVec isn.bv) (x.header.ack - 1) = r.isSome ∧
      ∀ mss, r = some mss → (Cookie.mssTable (TcpSegmentRfc.netOf ends.network).version).getD
        ((x.header.ack - 1).toNat % 4) 0 = mss.val := by
  let T := core.num.U32.wrapping_sub ak 1#u32
  have hbk : (TcpEffect.Cookie.bucketBits T).val < 4 := TcpEffect.Cookie.bucketBits_lt T
  have hc : x.header.ack - 1 = UInt32.ofBitVec T.bv := by
    rw [hack]; apply UInt32.toBitVec_inj.mp
    simp only [UInt32.toBitVec_sub, UInt32.toBitVec_ofNat, T, core.num.U32.wrapping_sub_bv_eq]
    congr 1
    exact BitVec.eq_of_toNat_eq (by
      show (BitVec.ofNat 32 ak.bv.toNat).toNat = ak.bv.toNat
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ak.bv.isLt)
  have hdp : x.header.dstPort = UInt16.ofBitVec ends.local_port.bv := by
    rw [hdst]; apply UInt16.toBitVec_inj.mp
    exact BitVec.eq_of_toNat_eq (by
      show (BitVec.ofNat 16 ends.local_port.bv.toNat).toNat = ends.local_port.bv.toNat
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ends.local_port.bv.isLt)
  have hsp : x.header.srcPort = UInt16.ofBitVec ends.remote_port.bv := by
    rw [hsrc]; apply UInt16.toBitVec_inj.mp
    exact BitVec.eq_of_toNat_eq (by
      show (BitVec.ofNat 16 ends.remote_port.bv.toNat).toNat = ends.remote_port.bv.toNat
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ends.remote_port.bv.isLt)
  have hbucket : (⟨(UInt32.ofBitVec T.bv).toNat % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) =
      ⟨(TcpEffect.Cookie.bucketBits T).val, hbk⟩ := by
    apply Fin.ext
    show T.bv.toNat % 4 = (TcpEffect.Cookie.bucketBits T).val
    unfold TcpEffect.Cookie.bucketBits
    rw [UScalar.val_and, show (3#u32 : U32).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  -- `tokenOf` at an epoch `e` is whether `encode` there answers `T`.
  have tokenIs : ∀ (e : U64) (cur : U32),
      cookie.CookieCodec.encode codec ends isn e (TcpEffect.Cookie.bucketBits T) = ok cur →
      Cookie.tokenOf (tcpCookieTag codec.key) (TcpSegmentRfc.netOf ends.network) x
        (UInt32.ofBitVec isn.bv) e.val (x.header.ack - 1) = decide (T = cur) := by
    intro e cur enc
    have tk := encode_token codec ends _ e _ hbk enc
    unfold Cookie.tokenOf
    rw [hc, hdp, hsp, hbucket]
    have spec := UInt32.toBitVec_inj.mp (show _ = (UInt32.ofBitVec cur.bv).toBitVec from tk.symm)
    rw [spec]
    by_cases same : T = cur
    · rw [same]; simp
    · have ne : UInt32.ofBitVec T.bv ≠ UInt32.ofBitVec cur.bv := by
        intro h
        apply same
        have hb : T.bv = cur.bv := congrArg UInt32.toBitVec h
        exact UScalar.eq_of_val_eq (congrArg BitVec.toNat hb)
      simp [ne, same]
  have hmss : (Cookie.mssTable (TcpSegmentRfc.netOf ends.network).version).getD
      ((UInt32.ofBitVec T.bv).toNat % 4) 0 = (TcpEffect.Cookie.mssOf ends.network T).val := by
    have hidx : (UInt32.ofBitVec T.bv).toNat % 4 = (TcpEffect.Cookie.bucketBits T).val :=
      congrArg Fin.val hbucket
    rw [hidx]
    unfold TcpEffect.Cookie.mssOf
    obtain ⟨n, lp, rp⟩ := ends
    have h4 := hbk
    generalize (TcpEffect.Cookie.bucketBits T).val = i at h4 ⊢
    cases n with
    | V4 a b =>
      rw [TcpEffect.Cookie.tableOf_v4]
      rcases i with _ | _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    | V6 a b =>
      rw [TcpEffect.Cookie.tableOf_v6]
      rcases i with _ | _ | _ | _ | i
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
  have ep : Cookie.epoch now.val = (TcpEffect.Cookie.epochOf now).val := by
    rw [TcpEffect.Cookie.epochOf_val]; rfl
  have mssOk : ∀ mss, some (TcpEffect.Cookie.mssOf ends.network T) = some mss →
      (Cookie.mssTable (TcpSegmentRfc.netOf ends.network).version).getD
        ((x.header.ack - 1).toNat % 4) 0 = mss.val := by
    intro mss h
    cases h
    rw [hc]
    exact hmss
  unfold Cookie.tokenAt
  rw [ep]
  cases (TcpEffect.Cookie.validate_effect codec ends _ _ now _).mp hval with
  | thisEpoch encode same =>
    rw [tokenIs _ _ encode, decide_eq_true same]
    exact ⟨by simp, mssOk⟩
  | previousEpoch encode differs notFirst back encodeBefore sameBefore =>
    have hbefore := (Library.sub_iff _ _ _).mp back
    have pos : 0 < (TcpEffect.Cookie.epochOf now).val := by
      rcases Nat.eq_zero_or_pos (TcpEffect.Cookie.epochOf now).val with z | z
      · exact absurd (UScalar.eq_of_val_eq (by rw [z]; rfl)) notFirst
      · exact z
    have eb : (TcpEffect.Cookie.epochOf now).val - 1 = _ := (Nat.sub_eq_of_eq_add hbefore)
    rw [tokenIs _ _ encode, decide_eq_false differs, eb, tokenIs _ _ encodeBefore,
      decide_eq_true sameBefore, decide_eq_true pos]
    exact ⟨by simp, mssOk⟩
  | firstEpoch encode differs first =>
    have z : (TcpEffect.Cookie.epochOf now).val = 0 := by rw [first]; rfl
    rw [tokenIs _ _ encode, decide_eq_false differs, z]
    exact ⟨by simp, fun _ h => by cases h⟩
  | neither encode differs notFirst back encodeBefore differsBefore =>
    have hbefore := (Library.sub_iff _ _ _).mp back
    have eb : (TcpEffect.Cookie.epochOf now).val - 1 = _ := (Nat.sub_eq_of_eq_add hbefore)
    rw [tokenIs _ _ encode, decide_eq_false differs, eb, tokenIs _ _ encodeBefore,
      decide_eq_false differsBefore]
    exact ⟨by simp, fun _ h => by cases h⟩

theorem seq_ofNat_sub_one (x : Segment) (sq : U32) (hseq : x.header.seq = UInt32.ofNat sq.val) :
    x.header.seq - 1 = UInt32.ofBitVec (core.num.U32.wrapping_sub sq 1#u32).bv := by
  rw [hseq]; apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_sub, UInt32.toBitVec_ofNat, core.num.U32.wrapping_sub_bv_eq]
  congr 1
  exact BitVec.eq_of_toNat_eq (by
    show (BitVec.ofNat 32 sq.bv.toNat).toNat = sq.bv.toNat
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt sq.bv.isLt)

theorem seq_ofNat (x : Segment) (sq : U32) (hseq : x.header.seq = UInt32.ofNat sq.val) :
    x.header.seq = UInt32.ofBitVec sq.bv := by
  rw [hseq]; apply UInt32.toBitVec_inj.mp
  exact BitVec.eq_of_toNat_eq (by
    show (BitVec.ofNat 32 sq.bv.toNat).toNat = sq.bv.toNat
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt sq.bv.isLt)

/-- What `validate` accepts, `Cookie.confirms` accepts: an <ACK> (ACK set,
SYN and RST clear) of the ends' pair whose SEG.ACK-1 `validate` takes as the
token of SEG.SEQ-1 at `now` confirms the same MSS and the ISN SEG.SEQ-1 at
`now` (RFC 4987 §3.6). -/
theorem confirms_of_validate (codec : cookie.CookieCodec) (ends : conn.Ends) (x : Segment)
    (sq ak : U32) (fl : U8) (now : U64) (mss : U16)
    (hsrc : x.header.srcPort = UInt16.ofNat ends.remote_port.val)
    (hdst : x.header.dstPort = UInt16.ofNat ends.local_port.val)
    (hseq : x.header.seq = UInt32.ofNat sq.val)
    (hack : x.header.ack = UInt32.ofNat ak.val)
    (hfl : x.header.flags = Flags.ofNat fl.val)
    (hbits : fl &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) = arrive.ACK)
    (hval : cookie.CookieCodec.validate codec ends (core.num.U32.wrapping_sub sq 1#u32)
      (core.num.U32.wrapping_sub ak 1#u32) now = ok (some mss)) :
    Cookie.confirms (tcpCookieTag codec.key) (TcpSegmentRfc.netOf ends.network) now.val x =
      some (mss.val, x.header.seq - 1) := by
  obtain ⟨fAck, fSyn, fRst⟩ := ack_only_flags fl hbits
  obtain ⟨tok, hm⟩ := tokenAt_of_validate codec ends x _ ak now _ hsrc hdst hack hval
  have hs := seq_ofNat_sub_one x sq hseq
  unfold Cookie.confirms
  dsimp only
  rw [hfl, fAck, fSyn, fRst, hs, tok, hm mss rfl]
  simp

/-- A window probe confirms a cookie as `cookie_of` reads it: an <ACK> (ACK
set, SYN and RST clear) of the ends' pair whose SEG.ACK-1 `validate` does not
take as the token of SEG.SEQ-1 at `now`, but takes as the token of SEG.SEQ,
confirms that MSS and the ISN SEG.SEQ at `now`. -/
theorem confirms_of_validate_probe (codec : cookie.CookieCodec) (ends : conn.Ends) (x : Segment)
    (sq ak : U32) (fl : U8) (now : U64) (mss : U16)
    (hsrc : x.header.srcPort = UInt16.ofNat ends.remote_port.val)
    (hdst : x.header.dstPort = UInt16.ofNat ends.local_port.val)
    (hseq : x.header.seq = UInt32.ofNat sq.val)
    (hack : x.header.ack = UInt32.ofNat ak.val)
    (hfl : x.header.flags = Flags.ofNat fl.val)
    (hbits : fl &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) = arrive.ACK)
    (hnone : cookie.CookieCodec.validate codec ends (core.num.U32.wrapping_sub sq 1#u32)
      (core.num.U32.wrapping_sub ak 1#u32) now = ok none)
    (hval : cookie.CookieCodec.validate codec ends sq (core.num.U32.wrapping_sub ak 1#u32) now =
      ok (some mss)) :
    Cookie.confirms (tcpCookieTag codec.key) (TcpSegmentRfc.netOf ends.network) now.val x =
      some (mss.val, x.header.seq) := by
  obtain ⟨fAck, fSyn, fRst⟩ := ack_only_flags fl hbits
  obtain ⟨tok0, -⟩ := tokenAt_of_validate codec ends x _ ak now _ hsrc hdst hack hnone
  obtain ⟨tok, hm⟩ := tokenAt_of_validate codec ends x _ ak now _ hsrc hdst hack hval
  have hs := seq_ofNat_sub_one x sq hseq
  have hs' := seq_ofNat x sq hseq
  unfold Cookie.confirms
  dsimp only
  rw [hfl, fAck, fSyn, fRst, hs, tok0, hs', tok, hm mss rfl]
  simp

end TcpLayerCookieTag

/-- A host's cookie key: the 32 octets `set_cookie_key` installs. -/
abbrev TcpCookieKey : Type := Aeneas.Std.Array Aeneas.Std.U8 32#usize

/-- The cookie tag the TCP host form reads for a host whose cookie key is
`cookieKey` (none: a host that answers no SYN with a cookie). -/
@[reducible] noncomputable def tcpCookieTags : Option TcpCookieKey → Option TcpProtoSpec.Cookie.Tag
  | none => none
  | some k => some (TcpLayerCookieTag.tcpCookieTag k)

/-- The cookie codec `Tcp::set_cookie_key` installs for a key (`codecOf`
keeps its seed). -/
@[reducible] def tcpCodecs : Option TcpCookieKey → Option fictionet_layer_tcp.cookie.CookieCodec
  | none => none
  | some k => some { key := k }

@[simp] theorem tcpCookieTags_none : tcpCookieTags none = none := rfl

/-- The tags the host form reads are the keys' `keyTag`s. -/
theorem tcpCookieTags_eq_map (cookieKey : Option TcpCookieKey) :
    tcpCookieTags cookieKey = cookieKey.map TcpLayerCookieTag.keyTag := by
  cases cookieKey with
  | none => rfl
  | some k =>
    change some (TcpLayerCookieTag.tcpCookieTag k) = some (TcpLayerCookieTag.keyTag k)
    rw [TcpLayerCookieTag.tcpCookieTag_eq_keyTag]
@[simp] theorem tcpCodecs_none : tcpCodecs none = none := rfl

/-- The relation's cookie key is none: what a step still reads of a host
without a cookie key (the take hooks with no cookie outcome, the logs with no
rebuilt entry) carries this premise until it is proved for a key too. -/
class NoCookieKey (cookieKey : Option TcpCookieKey) : Prop where
  eq : cookieKey = none

instance : NoCookieKey none := ⟨rfl⟩
