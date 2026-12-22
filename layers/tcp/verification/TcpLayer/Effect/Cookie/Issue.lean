import FictionetLayerTcp.Groups.cookie_CookieCodec_encode
import TcpLayer.Effect.Cookie.MssTable
import FictionetLayerTcp.Groups.cookie_CookieCodec_issue

/-! # `CookieCodec::issue`, the one place proofs read it

`issue` picks the largest entry of the address family's MSS table not above
the peer's MSS (`bucketOf`, the cookie's two MSS bits) and answers the token
`encode` makes for the pair, the peer's ISN, the epoch of `now`
(`epochOf`) and that bucket. A peer MSS below the table's first entry gets no
cookie.

`issue_effect` states a run as `IssueRun` (`below`, `token`). It is the only
proof that unfolds `cookie.CookieCodec.issue`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Cookie

/-- The bucket of a peer MSS in a table: the index of the largest entry not
above it, or none below the first entry. -/
def bucketOf (table : Array U16 4#usize) (mss : U16) : Option U32 :=
  if table.val[3]! ≤ mss then some 3#u32
  else if table.val[2]! ≤ mss then some 2#u32
  else if table.val[1]! ≤ mss then some 1#u32
  else if table.val[0]! ≤ mss then some 0#u32
  else none

/-- A run of `CookieCodec::issue`, one constructor per outcome. -/
inductive IssueRun (codec : cookie.CookieCodec) (ends : conn.Ends) (peerIsn : U32) (peerMss : U16)
    (now : U64) : Option U32 → Prop
  /-- The peer's MSS is below every entry of the table: no cookie. -/
  | below (bucket : bucketOf (tableOf ends.network) peerMss = none) :
      IssueRun codec ends peerIsn peerMss now none
  /-- The token for bucket `b` in the epoch of `now`. -/
  | token {b token : U32} (bucket : bucketOf (tableOf ends.network) peerMss = some b)
      (encode : cookie.CookieCodec.encode codec ends peerIsn (epochOf now) b = ok token) :
      IssueRun codec ends peerIsn peerMss now (some token)

private theorem entry (network : fictionet_proto_tcp.segment.Network) (i : Usize) (k : Nat)
    (index : i.val = k) (below : k < 4) :
    Array.index_usize (tableOf network) i = ok (tableOf network).val[k]! := by
  rw [tableOf_index network i (by omega), index]

/-- The effect lemma of `CookieCodec::issue`. -/
theorem issue_effect (codec : cookie.CookieCodec) (ends : conn.Ends) (peerIsn : U32) (peerMss : U16)
    (now : U64) (r : Option U32) :
    cookie.CookieCodec.issue codec ends peerIsn peerMss now = ok r ↔
      IssueRun codec ends peerIsn peerMss now r := by
  unfold cookie.CookieCodec.issue
  simp only [mss_table_eq, bind_ok, entry ends.network 3#usize 3 rfl (by decide),
    entry ends.network 2#usize 2 rfl (by decide), entry ends.network 1#usize 1 rfl (by decide),
    entry ends.network 0#usize 0 rfl (by decide), epoch_eq]
  constructor
  · intro run
    by_cases h3 : (tableOf ends.network).val[3]! ≤ peerMss
    · simp only [h3, ↓reduceIte] at run
      obtain ⟨token, encode, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .token (by simp only [bucketOf, h3, ↓reduceIte]) encode
    by_cases h2 : (tableOf ends.network).val[2]! ≤ peerMss
    · simp only [h3, h2, ↓reduceIte] at run
      obtain ⟨token, encode, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .token (by simp only [bucketOf, h3, h2, ↓reduceIte]) encode
    by_cases h1 : (tableOf ends.network).val[1]! ≤ peerMss
    · simp only [h3, h2, h1, ↓reduceIte] at run
      obtain ⟨token, encode, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .token (by simp only [bucketOf, h3, h2, h1, ↓reduceIte]) encode
    by_cases h0 : (tableOf ends.network).val[0]! ≤ peerMss
    · simp only [h3, h2, h1, h0, ↓reduceIte] at run
      obtain ⟨token, encode, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .token (by simp only [bucketOf, h3, h2, h1, h0, ↓reduceIte]) encode
    · simp only [h3, h2, h1, h0, ↓reduceIte] at run
      cases Library.ok_inj run
      exact .below (by simp only [bucketOf, h3, h2, h1, h0, ↓reduceIte])
  · intro run
    cases run with
    | below bucket =>
      unfold bucketOf at bucket
      split at bucket <;> try cases bucket
      split at bucket <;> try cases bucket
      split at bucket <;> try cases bucket
      split at bucket <;> try cases bucket
      simp only [*, ↓reduceIte]
    | token bucket encode =>
      unfold bucketOf at bucket
      split at bucket
      · cases bucket; simp only [*, ↓reduceIte, bind_ok]
      split at bucket
      · cases bucket; simp only [*, ↓reduceIte, bind_ok]
      split at bucket
      · cases bucket; simp only [*, ↓reduceIte, bind_ok]
      split at bucket
      · cases bucket; simp only [*, ↓reduceIte, bind_ok]
      · cases bucket

end TcpEffect.Cookie
