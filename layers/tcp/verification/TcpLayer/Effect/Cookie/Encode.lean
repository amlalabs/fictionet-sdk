import FictionetLayerTcp.Groups.cookie_CookieCodec_encode
import TcpLayer.Effect.Cookie.Constants
import Endpoints

/-! # `CookieCodec::encode`, the one place proofs read it

`encode` makes a cookie token: the low 32 bits of SipHash-2-4, keyed with the
codec's key folded to two words (`siphash::fold_key`), over the message
`messageOf` (both addresses, local port, remote port, the peer's ISN and the
epoch, all big-endian, then the bucket as one octet), shifted left by the two
MSS bits with the bucket in them (`tokenOf`).

`encode_eq` states the call against the translated `fold_key` and `siphash24`
only. It is the only proof that unfolds `cookie.CookieCodec.encode`.

Note for unit S2: linking `encode` to the spec's `tcpCookieTag` is S2's. It
reads `encode_eq`: the spec's tag is `siphash24` of `messageOf`, and the
token's high 30 bits are that tag's low 30 bits (`tokenOf`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Cookie

/-- Both addresses of a pair, big-endian: 4 octets each on IPv4, 16 on IPv6,
in the order `ends.network` holds them. -/
def addressOctets : fictionet_proto_tcp.segment.Network → List U8
  | .V4 a b => (core.num.U32.to_be_bytes a).val ++ (core.num.U32.to_be_bytes b).val
  | .V6 a b => (core.num.U128.to_be_bytes a).val ++ (core.num.U128.to_be_bytes b).val

/-- The octets `encode` hashes. -/
def messageOf (ends : conn.Ends) (peerIsn : U32) (epoch : U64) (bucket : U32) : List U8 :=
  addressOctets ends.network ++ (core.num.U16.to_be_bytes ends.local_port).val ++
    (core.num.U16.to_be_bytes ends.remote_port).val ++ (core.num.U32.to_be_bytes peerIsn).val ++
    (core.num.U64.to_be_bytes epoch).val ++ [UScalar.cast .U8 bucket]

theorem messageOf_length (ends : conn.Ends) (peerIsn : U32) (epoch : U64) (bucket : U32) :
    (messageOf ends peerIsn epoch bucket).length =
      match ends.network with | .V4 _ _ => 25 | .V6 _ _ => 49 := by
  unfold messageOf addressOctets
  cases ends.network <;> simp

/-- `messageOf` as the slice `siphash24` reads. -/
def messageSlice (ends : conn.Ends) (peerIsn : U32) (epoch : U64) (bucket : U32) : Slice U8 :=
  Slice.from (messageOf ends peerIsn epoch bucket) (by
    rw [messageOf_length]; cases ends.network <;> scalar_tac)

theorem messageSlice_val (ends : conn.Ends) (peerIsn : U32) (epoch : U64) (bucket : U32) :
    (messageSlice ends peerIsn epoch bucket).val = messageOf ends peerIsn epoch bucket := by
  simp [messageSlice]

/-- The token of a SipHash value and a bucket: the value's low 32 bits shifted
left by two, the bucket in the low two bits. -/
def tokenOf (tag : U64) (bucket : U32) : U32 :=
  (⟨(UScalar.cast .U32 tag).bv.shiftLeft 2⟩ : U32) ||| bucket

/-- One write of `src` into `a[r.start..r.end]`. -/
private theorem write_eq {N : Usize} (a : Std.Array U8 N) (r : core.ops.range.Range Usize)
    (src : Slice U8) (h0 : r.start ≤ r.end) (h1 : r.end ≤ N)
    (hlen : src.length = r.end.val - r.start.val) :
    ∃ s back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) a r = ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = ok src ∧
      (back src).val = a.val.setSlice! r.start.val src.val := by
  obtain ⟨⟨s, back⟩, run, sv, sl, sb⟩ := Library.ok_of_spec
    (Array.index_mut_SliceIndexRangeUsizeSlice.step a r h0 h1)
  refine ⟨s, back, run, ?_, sb src⟩
  obtain ⟨c, crun, cv⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s src (by rw [sl, hlen]))
  rw [crun, cv]

/-- One write of `src` into `a[..r.end]`. -/
private theorem write_to_eq {N : Usize} (a : Std.Array U8 N) (r : core.ops.range.RangeTo Usize)
    (src : Slice U8) (h1 : r.end ≤ N) (hlen : src.length = r.end.val) :
    ∃ s back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a r = ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s src = ok src ∧
      (back src).val = a.val.setSlice! 0 src.val := by
  obtain ⟨⟨s, back⟩, run, sv, sl, sb⟩ := Library.ok_of_spec
    (Array.index_mut_SliceIndexRangeToUsizeSlice a r h1)
  refine ⟨s, back, run, ?_, sb src⟩
  obtain ⟨c, crun, cv⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s src (by rw [sl, hlen]))
  rw [crun, cv]

private theorem sum_eq (x y z : Usize) (h : x.val + y.val = z.val) : x + y = ok z :=
  (Library.add_iff _ _ _).mpr h.symm

private theorem shift_eq (x : U32) : x <<< cookie.MSS_BITS = ok ⟨x.bv.shiftLeft 2⟩ := by
  unfold cookie.MSS_BITS
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]; rfl

private theorem update_eq {N : Usize} (a : Std.Array U8 N) (i : Usize) (x : U8) (h : i.val < N.val) :
    a.update i x = ok (a.set i x) := by
  obtain ⟨v, run, value⟩ := Library.ok_of_spec (Array.update_spec a i x (by simp; omega))
  rw [run, value]

private theorem take_write (l w : List U8) (i n : Nat) (hn : i + w.length = n) (h : n ≤ l.length) :
    (l.setSlice! i w).take n = l.take i ++ w := by
  subst hn; exact Library.take_setSlice l w i h

/-- `m[..n]` of an array whose first `n` octets are `s`. -/
private theorem prefix_eq {N : Usize} (m : Std.Array U8 N) (n : Usize) (s : Slice U8)
    (h : n.val ≤ N.val) (take : m.val.take n.val = s.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
      m { «end» := n } = ok s := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨t, run, tv, tl⟩ := Library.ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
    { «end» := n } m.to_slice (by simp [Array.to_slice]; omega))
  rw [run]
  congr 1
  apply Slice.ext
  rw [tv, ← take]
  simp [Array.to_slice, List.slice]

/-- The effect lemma of `CookieCodec::encode`. -/
theorem encode_eq (codec : cookie.CookieCodec) (ends : conn.Ends) (peerIsn : U32) (epoch : U64)
    (bucket : U32) :
    cookie.CookieCodec.encode codec ends peerIsn epoch bucket =
      (do
        let (k0, k1) ← fictionet_core.siphash.fold_key codec.key
        let tag ← fictionet_core.siphash.siphash24 k0 k1 (messageSlice ends peerIsn epoch bucket)
        ok (tokenOf tag bucket)) := by
  obtain ⟨network, lp, rp⟩ := ends
  unfold cookie.CookieCodec.encode
  generalize hm : Array.repeat 49#usize 0#u8 = m0
  cases network with
  | V4 a b =>
    simp only [lift, bind_ok]
    obtain ⟨s0, back0, run0, copy0, val0⟩ := write_to_eq m0 { «end» := 4#usize }
      (core.num.U32.to_be_bytes a).to_slice (by decide) (by simp)
    rw [run0, Library.bind_ok_pair, copy0, bind_ok]
    obtain ⟨s1, back1, run1, copy1, val1⟩ := write_eq (back0 (core.num.U32.to_be_bytes a).to_slice)
      { start := 4#usize, «end» := 8#usize } (core.num.U32.to_be_bytes b).to_slice (by decide)
      (by decide) (by simp)
    rw [run1, Library.bind_ok_pair, copy1, bind_ok, Library.bind_ok_pair]
    rw [sum_eq 8#usize 2#usize 10#usize rfl, bind_ok]
    obtain ⟨s2, back2, run2, copy2, val2⟩ := write_eq (back1 (core.num.U32.to_be_bytes b).to_slice)
      { start := 8#usize, «end» := 10#usize } (core.num.U16.to_be_bytes lp).to_slice (by decide)
      (by decide) (by simp)
    rw [run2, Library.bind_ok_pair, copy2, bind_ok]
    rw [sum_eq 8#usize 4#usize 12#usize rfl, bind_ok]
    obtain ⟨s3, back3, run3, copy3, val3⟩ := write_eq (back2 (core.num.U16.to_be_bytes lp).to_slice)
      { start := 10#usize, «end» := 12#usize } (core.num.U16.to_be_bytes rp).to_slice (by decide)
      (by decide) (by simp)
    rw [run3, Library.bind_ok_pair, copy3, bind_ok]
    rw [sum_eq 8#usize 8#usize 16#usize rfl, bind_ok]
    obtain ⟨s4, back4, run4, copy4, val4⟩ := write_eq (back3 (core.num.U16.to_be_bytes rp).to_slice)
      { start := 12#usize, «end» := 16#usize } (core.num.U32.to_be_bytes peerIsn).to_slice (by decide)
      (by decide) (by simp)
    rw [run4, Library.bind_ok_pair, copy4, bind_ok]
    rw [sum_eq 8#usize 16#usize 24#usize rfl, bind_ok]
    obtain ⟨s5, back5, run5, copy5, val5⟩ := write_eq (back4 (core.num.U32.to_be_bytes peerIsn).to_slice)
      { start := 16#usize, «end» := 24#usize } (core.num.U64.to_be_bytes epoch).to_slice (by decide)
      (by decide) (by simp)
    rw [run5, Library.bind_ok_pair, copy5, bind_ok]
    rw [update_eq _ 24#usize _ (by decide), bind_ok]
    obtain ⟨⟨k0, k1⟩, hk⟩ := EndpointsProofs.siphash_fold_key_total codec.key
    rw [hk, Library.bind_ok_pair, Library.bind_ok_pair]
    rw [sum_eq 8#usize 17#usize 25#usize rfl, bind_ok]
    have message : (((back5 (core.num.U64.to_be_bytes epoch).to_slice).set 24#usize
        (UScalar.cast UScalarTy.U8 bucket)).val.take (25#usize : Usize).val) =
        (messageSlice ⟨.V4 a b, lp, rp⟩ peerIsn epoch bucket).val := by
      rw [Array.set_val_eq, show (25#usize : Usize).val = (24#usize : Usize).val + 1 from rfl,
        Library.take_set_succ _ _ _ (by simp)]
      rw [val5, take_write _ _ _ _ (by simp) (by simp)]
      rw [val4, take_write _ _ _ _ (by simp) (by simp)]
      rw [val3, take_write _ _ _ _ (by simp) (by simp)]
      rw [val2, take_write _ _ _ _ (by simp) (by simp)]
      rw [val1, take_write _ _ _ _ (by simp) (by simp)]
      rw [val0, take_write _ _ _ _ (by simp) (by simp)]
      simp [messageSlice, messageOf, addressOctets, Array.to_slice]
    rw [prefix_eq _ _ _ (by decide) message, bind_ok]
    obtain ⟨tag, ht⟩ :=
      EndpointsProofs.siphash24_total k0 k1 (messageSlice ⟨.V4 a b, lp, rp⟩ peerIsn epoch bucket)
    rw [ht, bind_ok, bind_ok, shift_eq, bind_ok]
    rfl
  | V6 a b =>
    simp only [lift, bind_ok]
    obtain ⟨s0, back0, run0, copy0, val0⟩ := write_to_eq m0 { «end» := 16#usize }
      (core.num.U128.to_be_bytes a).to_slice (by decide) (by simp)
    rw [run0, Library.bind_ok_pair, copy0, bind_ok]
    obtain ⟨s1, back1, run1, copy1, val1⟩ := write_eq (back0 (core.num.U128.to_be_bytes a).to_slice)
      { start := 16#usize, «end» := 32#usize } (core.num.U128.to_be_bytes b).to_slice (by decide)
      (by decide) (by simp)
    rw [run1, Library.bind_ok_pair, copy1, bind_ok, Library.bind_ok_pair]
    rw [sum_eq 32#usize 2#usize 34#usize rfl, bind_ok]
    obtain ⟨s2, back2, run2, copy2, val2⟩ := write_eq (back1 (core.num.U128.to_be_bytes b).to_slice)
      { start := 32#usize, «end» := 34#usize } (core.num.U16.to_be_bytes lp).to_slice (by decide)
      (by decide) (by simp)
    rw [run2, Library.bind_ok_pair, copy2, bind_ok]
    rw [sum_eq 32#usize 4#usize 36#usize rfl, bind_ok]
    obtain ⟨s3, back3, run3, copy3, val3⟩ := write_eq (back2 (core.num.U16.to_be_bytes lp).to_slice)
      { start := 34#usize, «end» := 36#usize } (core.num.U16.to_be_bytes rp).to_slice (by decide)
      (by decide) (by simp)
    rw [run3, Library.bind_ok_pair, copy3, bind_ok]
    rw [sum_eq 32#usize 8#usize 40#usize rfl, bind_ok]
    obtain ⟨s4, back4, run4, copy4, val4⟩ := write_eq (back3 (core.num.U16.to_be_bytes rp).to_slice)
      { start := 36#usize, «end» := 40#usize } (core.num.U32.to_be_bytes peerIsn).to_slice (by decide)
      (by decide) (by simp)
    rw [run4, Library.bind_ok_pair, copy4, bind_ok]
    rw [sum_eq 32#usize 16#usize 48#usize rfl, bind_ok]
    obtain ⟨s5, back5, run5, copy5, val5⟩ := write_eq (back4 (core.num.U32.to_be_bytes peerIsn).to_slice)
      { start := 40#usize, «end» := 48#usize } (core.num.U64.to_be_bytes epoch).to_slice (by decide)
      (by decide) (by simp)
    rw [run5, Library.bind_ok_pair, copy5, bind_ok]
    rw [update_eq _ 48#usize _ (by decide), bind_ok]
    obtain ⟨⟨k0, k1⟩, hk⟩ := EndpointsProofs.siphash_fold_key_total codec.key
    rw [hk, Library.bind_ok_pair, Library.bind_ok_pair]
    rw [sum_eq 32#usize 17#usize 49#usize rfl, bind_ok]
    have message : (((back5 (core.num.U64.to_be_bytes epoch).to_slice).set 48#usize
        (UScalar.cast UScalarTy.U8 bucket)).val.take (49#usize : Usize).val) =
        (messageSlice ⟨.V6 a b, lp, rp⟩ peerIsn epoch bucket).val := by
      rw [Array.set_val_eq, show (49#usize : Usize).val = (48#usize : Usize).val + 1 from rfl,
        Library.take_set_succ _ _ _ (by simp)]
      rw [val5, take_write _ _ _ _ (by simp) (by simp)]
      rw [val4, take_write _ _ _ _ (by simp) (by simp)]
      rw [val3, take_write _ _ _ _ (by simp) (by simp)]
      rw [val2, take_write _ _ _ _ (by simp) (by simp)]
      rw [val1, take_write _ _ _ _ (by simp) (by simp)]
      rw [val0, take_write _ _ _ _ (by simp) (by simp)]
      simp [messageSlice, messageOf, addressOctets, Array.to_slice]
    rw [prefix_eq _ _ _ (by decide) message, bind_ok]
    obtain ⟨tag, ht⟩ :=
      EndpointsProofs.siphash24_total k0 k1 (messageSlice ⟨.V6 a b, lp, rp⟩ peerIsn epoch bucket)
    rw [ht, bind_ok, bind_ok, shift_eq, bind_ok]
    rfl

end TcpEffect.Cookie
