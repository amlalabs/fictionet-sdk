import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.Issue
import TcpLayer.Effect.Cookie.CookieOf
import TcpLayer.Effect.Cookie.Validate
import TcpLayer.Effect.Tcp.QueueOwed
import TcpProtoSpec.Cookie
import TcpLayer.Effect.Cookie.SentAt

/-! # When `cookie_overflow` answers what (RFC 4987 §3.6)

The facts `TcpLayerDispatch.cookie_admission_rfc` reads, each from the effect
lemmas of the calls `cookie_overflow` makes:

* `bucket_isSome`: the native bucket of a peer MSS (`bucketOf` over the
  address family's table) exists exactly when the spec's `Cookie.bucket`
  does;
* `advertised_ne_zero`: a route with room for 4 octets advertises a nonzero
  MSS;
* `synAck_isSome`: the cookie `<SYN,ACK>` is made exactly when the peer's MSS
  has a bucket (the advertised MSS being nonzero);
* `cookie_of_isSome`: `cookie_of` answers an MSS exactly when a cookie was
  sent under 120 s ago, the segment's SYN, ACK and RST bits are ACK alone, the
  host has a key and `validate` answers an MSS.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerCookieAdmission

open TcpEffect.Cookie

variable {M Bf Rn Rw Ow : Type}

private theorem le_v (a : U16) (n : Nat) (h : a.val = n) (mss : U16) : a ≤ mss ↔ n ≤ mss.val := by
  rw [UScalar.le_equiv, h]

/-- The native bucket of a peer MSS exists exactly when the spec's does. -/
theorem bucket_isSome (network : fictionet_proto_tcp.segment.Network) (mss : U16) :
    (bucketOf (tableOf network) mss).isSome =
      (Cookie.bucket (match network with | .V4 _ _ => IpVersion.v4 | .V6 _ _ => .v6)
        mss.val).isSome := by
  cases network with
  | V4 l r =>
    have t := tableOf_v4 l r
    have e3 : (tableOf (.V4 l r)).val[3]! ≤ mss ↔ 1460 ≤ mss.val := by
      rw [t]; exact le_v _ _ rfl mss
    have e2 : (tableOf (.V4 l r)).val[2]! ≤ mss ↔ 1440 ≤ mss.val := by
      rw [t]; exact le_v _ _ rfl mss
    have e1 : (tableOf (.V4 l r)).val[1]! ≤ mss ↔ 1300 ≤ mss.val := by
      rw [t]; exact le_v _ _ rfl mss
    have e0 : (tableOf (.V4 l r)).val[0]! ≤ mss ↔ 536 ≤ mss.val := by
      rw [t]; exact le_v _ _ rfl mss
    simp only [bucketOf, e3, e2, e1, e0, Cookie.bucket, Cookie.mssTable, List.getD_cons_succ,
      List.getD_cons_zero]
    split_ifs <;> rfl
  | V6 l r =>
    have t := tableOf_v6 l r
    have e3 : (tableOf (.V6 l r)).val[3]! ≤ mss ↔ 8940 ≤ mss.val := by
      rw [t]; exact le_v _ _ rfl mss
    have e2 : (tableOf (.V6 l r)).val[2]! ≤ mss ↔ 1440 ≤ mss.val := by
      rw [t]; exact le_v _ _ rfl mss
    have e1 : (tableOf (.V6 l r)).val[1]! ≤ mss ↔ 1420 ≤ mss.val := by
      rw [t]; exact le_v _ _ rfl mss
    have e0 : (tableOf (.V6 l r)).val[0]! ≤ mss ↔ 1220 ≤ mss.val := by
      rw [t]; exact le_v _ _ rfl mss
    simp only [bucketOf, e3, e2, e1, e0, Cookie.bucket, Cookie.mssTable, List.getD_cons_succ,
      List.getD_cons_zero]
    split_ifs <;> rfl

/-- The table of the ends of a segment is the table of the network it came
over: the two have the same address family. -/
theorem tableOf_ends {network : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {ends : conn.Ends} (h : ends_of network sp dp = ok ends) :
    tableOf ends.network = tableOf network := by
  cases network <;> cases Library.ok_inj h <;> rfl

/-- A route with room for 4 octets advertises a nonzero MSS. -/
theorem advertised_ne_zero {route : U64} (room : ¬ route < 4#u64) : advertisedOf route ≠ 0#u16 := by
  intro h
  have v := congrArg UScalar.val h
  have hr : 4 ≤ route.val := by scalar_tac
  have hm : (core.num.U16.MAX).val = 65535 := rfl
  have hz : (0#u16 : U16).val = 0 := rfl
  have hb : (2 : Nat) ^ UScalarTy.U16.numBits = 65536 := rfl
  simp only [advertisedOf, UScalar.cast_val_eq, core.cmp.impls.OrdU64.min_val,
    core.convert.num.FromU64U16.from_val_eq, hm, hz, hb] at v
  omega

/-- The cookie `<SYN,ACK>` is made exactly when the peer's MSS has a bucket,
once the advertised MSS is nonzero. -/
theorem synAck_isSome {codec : cookie.CookieCodec} {ends : conn.Ends} {isn : U32}
    {peerMss advertised : U16} {now : U64} {r : Option fictionet_proto_tcp.segment.Outgoing}
    (run : cookie.CookieCodec.syn_ack codec ends isn peerMss advertised now = ok r)
    (nonzero : advertised ≠ 0#u16) :
    r.isSome = (bucketOf (tableOf ends.network) peerMss).isSome := by
  cases (syn_ack_effect codec ends isn peerMss advertised now r).mp run with
  | zeroMss zero => exact absurd zero nonzero
  | noBucket _ issue =>
    cases (issue_effect codec ends isn peerMss now none).mp issue with
    | below bucket => rw [bucket]; rfl
  | reply _ issue =>
    cases (issue_effect codec ends isn peerMss now _).mp issue with
    | token bucket _ => rw [bucket]; rfl

/-- `cookie_of` answers an MSS exactly when a cookie was sent under 120 s
ago, the segment's SYN, ACK and RST bits are ACK alone, the host has a key
and `validate` answers an MSS for SEG.ACK-1 with ISN SEG.SEQ-1 (an ACK) or
with ISN SEG.SEQ (a window probe). -/
theorem cookie_of_isSome (mem : memory.Memory M Bf Rn Rw Ow) {s : Tcp M Bf Rn Rw Ow}
    {codec : cookie.CookieCodec} (keyed : s.cookies = some codec) {ends : conn.Ends}
    {seg : arrive.Seg} {now : U64} {r : Option (U16 × U32)}
    (run : cookie.Tcp.cookie_of mem s ends seg now = ok r) :
    r.isSome = true ↔
      ∃ sentAt, s.cookieSentAt = some sentAt ∧
        core.num.U64.saturating_sub now sentAt < 120000#u64 ∧
        seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST) = arrive.ACK ∧
        ∃ mss, (cookie.CookieCodec.validate codec ends (core.num.U32.wrapping_sub seg.seq 1#u32)
          (core.num.U32.wrapping_sub seg.ack 1#u32) now = ok (some mss) ∨
          cookie.CookieCodec.validate codec ends seg.seq
            (core.num.U32.wrapping_sub seg.ack 1#u32) now = ok (some mss)) := by
  cases (cookie_of_effect mem s ends seg now r).mp run with
  | noCookieSent never =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro t h; rw [show s.cookieSentAt = none from never] at h; cases h
  | wrongFlags sent flags =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro t _ _ h; exact absurd h flags
  | tooOld sent flags old =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro t h fresh
    rw [show s.cookieSentAt = some _ from sent] at h
    obtain rfl := Option.some.inj h
    simp only [cookieAge, UScalar.le_equiv] at old
    simp only [UScalar.lt_equiv] at fresh
    omega
  | noKey sent flags fresh noCodec =>
    rw [keyed] at noCodec; cases noCodec
  | @validated sentAt codec' mss sent flags fresh keyed' validate =>
    rw [keyed] at keyed'; cases keyed'
    exact ⟨fun _ => ⟨sentAt, sent, fresh, flags, mss, .inl validate⟩, fun _ => rfl⟩
  | @probed sentAt codec' mss sent flags fresh keyed' validate validateProbe =>
    rw [keyed] at keyed'; cases keyed'
    exact ⟨fun _ => ⟨sentAt, sent, fresh, flags, mss, .inr validateProbe⟩, fun _ => rfl⟩
  | @invalid sentAt codec' sent flags fresh keyed' validate validateProbe =>
    rw [keyed] at keyed'; cases keyed'
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro t _ _ _ mss v
    rcases v with v | v
    · rw [validate] at v; cases Library.ok_inj v
    · rw [validateProbe] at v; cases Library.ok_inj v

/-- `as_mut` of the owed ring is a function. -/
theorem as_mut_same (mem : memory.Memory M Bf Rn Rw Ow) {o : Ow} {p p' : Slice Owed}
    {b b' : Slice Owed → Ow}
    (h : mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut o = ok (p, b))
    (h' : mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut o = ok (p', b')) : p = p' := by
  rw [h] at h'
  cases Library.ok_inj h'
  rfl

end TcpLayerCookieAdmission
