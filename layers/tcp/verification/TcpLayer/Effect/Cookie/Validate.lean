import FictionetLayerTcp.Groups.cookie_CookieCodec_encode
import TcpLayer.Effect.Cookie.MssTable
import FictionetLayerTcp.Groups.cookie_CookieCodec_validate

/-! # `CookieCodec::validate`, the one place proofs read it

`validate` reads a token's two low bits as the MSS bucket (`bucketBits`) and
checks the token against `encode` of the pair, the peer's ISN and that bucket,
first in the epoch of `now` (`epochOf`), then, when that fails and the epoch
is not the first, in the epoch before. A match answers the bucket's entry of
the MSS table (`mssOf`); otherwise the token is not a cookie.

`validate_effect` states a run as `ValidateRun` (`thisEpoch`,
`previousEpoch`, `firstEpoch`, `neither`). It is the only proof that unfolds
`cookie.CookieCodec.validate`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Cookie

/-- The MSS bucket a token names: its two low bits. -/
def bucketBits (token : U32) : U32 := token &&& 3#u32

theorem bucketBits_lt (token : U32) : (bucketBits token).val < 4 := by
  unfold bucketBits
  rw [UScalar.val_and]
  have : (3#u32 : U32).val = 3 := rfl
  rw [this]
  have := Nat.and_le_right (n := token.val) (m := 3)
  omega

/-- The peer MSS a token names: its bucket's entry of the table. -/
def mssOf (network : fictionet_proto_tcp.segment.Network) (token : U32) : U16 :=
  (tableOf network).val[(bucketBits token).val]!

/-- A run of `CookieCodec::validate`, one constructor per outcome. -/
inductive ValidateRun (codec : cookie.CookieCodec) (ends : conn.Ends) (peerIsn token : U32)
    (now : U64) : Option U16 → Prop
  /-- The token is this epoch's. -/
  | thisEpoch {current : U32}
      (encode : cookie.CookieCodec.encode codec ends peerIsn (epochOf now) (bucketBits token) =
        ok current)
      (same : token = current) :
      ValidateRun codec ends peerIsn token now (some (mssOf ends.network token))
  /-- The token is the previous epoch's. -/
  | previousEpoch {current earlier : U32} {before : U64}
      (encode : cookie.CookieCodec.encode codec ends peerIsn (epochOf now) (bucketBits token) =
        ok current)
      (differs : token ≠ current) (notFirst : epochOf now ≠ 0#u64)
      (back : epochOf now - 1#u64 = ok before)
      (encodeBefore : cookie.CookieCodec.encode codec ends peerIsn before (bucketBits token) =
        ok earlier)
      (sameBefore : token = earlier) :
      ValidateRun codec ends peerIsn token now (some (mssOf ends.network token))
  /-- The token is not this epoch's, and this is the first epoch. -/
  | firstEpoch {current : U32}
      (encode : cookie.CookieCodec.encode codec ends peerIsn (epochOf now) (bucketBits token) =
        ok current)
      (differs : token ≠ current) (first : epochOf now = 0#u64) :
      ValidateRun codec ends peerIsn token now none
  /-- The token is neither this epoch's nor the previous one's. -/
  | neither {current earlier : U32} {before : U64}
      (encode : cookie.CookieCodec.encode codec ends peerIsn (epochOf now) (bucketBits token) =
        ok current)
      (differs : token ≠ current) (notFirst : epochOf now ≠ 0#u64)
      (back : epochOf now - 1#u64 = ok before)
      (encodeBefore : cookie.CookieCodec.encode codec ends peerIsn before (bucketBits token) =
        ok earlier)
      (differsBefore : token ≠ earlier) :
      ValidateRun codec ends peerIsn token now none

private theorem entry_eq (network : fictionet_proto_tcp.segment.Network) (token : U32) :
    Array.index_usize (tableOf network) (UScalar.cast .Usize (bucketBits token)) =
      ok (mssOf network token) := by
  have value : (UScalar.cast .Usize (bucketBits token)).val = (bucketBits token).val :=
    Library.cast_u32_usize_val _
  rw [tableOf_index network _ (by rw [value]; exact bucketBits_lt token), value]
  rfl

private theorem bucketBits_def (token : U32) : token &&& 3#u32 = bucketBits token := rfl

private theorem bne_false {a b : U32} (h : a = b) : (a != b) = false := by simp [h]

private theorem bne_true {a b : U32} (h : a ≠ b) : (a != b) = true := by simp [h]

/-- The effect lemma of `CookieCodec::validate`. -/
theorem validate_effect (codec : cookie.CookieCodec) (ends : conn.Ends) (peerIsn token : U32)
    (now : U64) (r : Option U16) :
    cookie.CookieCodec.validate codec ends peerIsn token now = ok r ↔
      ValidateRun codec ends peerIsn token now r := by
  unfold cookie.CookieCodec.validate
  simp only [cookie.MSS_MASK_eq, lift, bind_ok, epoch_eq, mss_table_eq, bucketBits_def, entry_eq]
  constructor
  · intro run
    obtain ⟨current, encode, run⟩ := Library.bind_ok_inv run
    by_cases same : token = current
    · simp only [bne_false same, Bool.false_eq_true, ↓reduceIte] at run
      cases Library.ok_inj run
      exact .thisEpoch encode same
    · simp only [bne_true same, ↓reduceIte] at run
      by_cases first : epochOf now = 0#u64
      · simp only [first, ↓reduceIte] at run
        cases Library.ok_inj run
        exact .firstEpoch encode same first
      · simp only [first, ↓reduceIte] at run
        obtain ⟨before, back, run⟩ := Library.bind_ok_inv run
        obtain ⟨earlier, encodeBefore, run⟩ := Library.bind_ok_inv run
        by_cases sameBefore : token = earlier
        · simp only [bne_false sameBefore, Bool.false_eq_true, ↓reduceIte] at run
          cases Library.ok_inj run
          exact .previousEpoch encode same first back encodeBefore sameBefore
        · simp only [bne_true sameBefore, ↓reduceIte] at run
          cases Library.ok_inj run
          exact .neither encode same first back encodeBefore sameBefore
  · intro run
    cases run with
    | thisEpoch encode same =>
      rw [encode, bind_ok]
      simp only [bne_false same, Bool.false_eq_true, ↓reduceIte]
    | previousEpoch encode differs notFirst back encodeBefore sameBefore =>
      rw [encode, bind_ok]
      simp only [bne_true differs, ↓reduceIte, notFirst, back, bind_ok, encodeBefore,
        bne_false sameBefore, Bool.false_eq_true]
    | firstEpoch encode differs first =>
      rw [encode, bind_ok]
      simp only [bne_true differs, ↓reduceIte, first]
    | neither encode differs notFirst back encodeBefore differsBefore =>
      rw [encode, bind_ok]
      simp only [bne_true differs, ↓reduceIte, notFirst, back, bind_ok, encodeBefore,
        bne_true differsBefore]

end TcpEffect.Cookie
