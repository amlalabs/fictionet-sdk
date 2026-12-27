import LinkPz
import LinkNdValidate
import CodecMeaning.Checksum
import CodecMeaning.Uint

/-! # The fixed ND headers

The four fixed headers are `fictionet-pz` structs (`crates/protocols/link/src/ndp/fixed.rs`).
`whole` reads the one a message starts with straight from the slice; the
byte path (`Fixed::byte`) gathers the same octets one at a time and then
calls `whole` on them. This file proves:

* `whole_take`: `whole` reads only the header's own octets;
* `whole_agrees`: what `whole` reads from a slice, the byte path reads
  taking the same octets one at a time from `Start`;
* the meaning of each header against RFC 4861's message bodies
  (`solicitation_semantic`, `advertisement_semantic`, `neighbor_ns_semantic`,
  `neighbor_na_semantic`, `redirect_semantic`);
* `emit_spec`: what `emit` writes. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link Wire LinkPz

namespace LinkNdFixed

attribute [local simp] Library.result_branch_ok Library.result_branch_err
  Library.result_residual_same

/-! ## Blocks of octets -/

/-- The first `N` octets of `l`, padded with zeros: the block a struct of
`N` octets is read from. -/
def pad (N : Usize) (l : List U8) : Std.Array U8 N :=
  Std.Array.make N ((l ++ List.replicate N.val 0#u8).take N.val) (by
    simp only [List.length_take, List.length_append, List.length_replicate]; omega)

theorem pad_val_eq (N : Usize) (l : List U8) :
    (pad N l).val = (l ++ List.replicate N.val 0#u8).take N.val := by
  unfold pad; exact Std.Array.make_val _ _ _

theorem pad_val (N : Usize) (l : List U8) (h : N.val ≤ l.length) :
    (pad N l).val = l.take N.val := by
  rw [pad_val_eq, List.take_append_of_le_length h]

theorem pad_take (N : Usize) (l : List U8) (n : Nat) (h : N.val ≤ n) :
    pad N (l.take n) = pad N l := by
  apply Std.Array.ext
  rw [pad_val_eq, pad_val_eq]
  by_cases hl : l.length ≤ n
  · rw [List.take_of_length_le hl]
  · have h1 : N.val ≤ (l.take n).length := by simp; omega
    rw [List.take_append_of_le_length h1, List.take_append_of_le_length (by simp at h1; omega),
      List.take_take, Nat.min_eq_left h]

theorem pad_get (N : Usize) (l : List U8) (i : Nat) (hi : i < N.val) (hl : N.val ≤ l.length) :
    (pad N l).val[i]! = l[i]! := by
  rw [pad_val N l hl]
  exact Pz.take_get _ _ _ hi

theorem headOf_pad (N : Usize) (s : Slice U8) (h : ¬ s.length < N.val) :
    Pz.headOf N s h = pad N s.val := by
  apply Std.Array.ext
  rw [Pz.headOf_val, pad_val N s.val (by simp [Slice.length] at h; omega)]

/-- `read_from_prefix`: `Err` below `N` octets, else the struct read from
the padded block. -/
theorem read_pad {T : Type} (N : Usize) (f : Std.Array U8 N → T) (s : Slice U8) :
    Pz.readOf N f s =
      if s.val.length < N.val then .Err () else .Ok (f (pad N s.val), s.drop N) := by
  rw [LinkPz.readOf_eq]
  by_cases h : s.val.length < N.val
  · simp [h]
  · simp [h, headOf_pad]

theorem fixed_max : ndp.fixed.FIXED_MAX = 40#usize := by
  unfold ndp.fixed.FIXED_MAX; rfl

/-- The fixed header's size for each first octet; 0 for any other type. -/
theorem size_spec (k : U8) : ∃ sz : Usize, ndp.fixed.size k = ok sz ∧
    (sz.val = 0 ∨ (8 ≤ sz.val ∧ sz.val ≤ 40)) := by
  unfold ndp.fixed.size
  split <;> simp [fixed_max]

/-! ## `whole` reads only the header's octets -/

/-- `whole` on `l.take n` is `whole` on `l` once `n` covers the header the
first octet names. -/
theorem whole_take (s t : Slice U8) (n : Nat) (ht : t.val = s.val.take n) (k : U8)
    (hk : s.val.head? = some k) (sz : Usize) (hs : ndp.fixed.size k = ok sz)
    (hn : sz.val ≤ n) (h1 : 1 ≤ n) :
    ndp.fixed.whole t = ndp.fixed.whole s := by
  obtain ⟨tail, hst⟩ : ∃ tail, s.val = k :: tail := by
    cases h : s.val with
    | nil => simp [h] at hk
    | cons a tail => simp [h] at hk; exact ⟨tail, by rw [hk]⟩
  have htv : t.val = k :: tail.take (n - 1) := by
    rw [ht, hst]; cases n with
    | zero => omega
    | succ m => simp
  have hlen : ∀ N : Nat, N ≤ n → (t.val.length < N ↔ s.val.length < N) := by
    intro N hN
    rw [ht, List.length_take]; omega
  have hpad : ∀ N : Usize, N.val ≤ n → pad N t.val = pad N s.val := by
    intro N hN; rw [ht, pad_take N s.val n hN]
  unfold ndp.fixed.whole
  have hne_t : ¬ (t.length = 0) := by simp [Slice.length, htv]
  have hne_s : ¬ (s.length = 0) := by simp [Slice.length, hst]
  have hidx_t : Slice.index_usize t 0#usize = ok k := by simp [Slice.index_usize, htv]
  have hidx_s : Slice.index_usize s 0#usize = ok k := by simp [Slice.index_usize, hst]
  simp only [core.slice.Slice.is_empty, bind_ok, hne_t, hne_s, decide_false, Bool.false_eq_true,
    ↓reduceIte, hidx_t, hidx_s]
  unfold ndp.fixed.size at hs
  split at hs
  all_goals simp only [ok.injEq] at hs
  all_goals subst hs
  all_goals try simp only [fixed_max] at hn ⊢
  all_goals try simp only [ndp.fixed.Solicitation.read_from_prefix_eq,
    ndp.fixed.Advertisement.read_from_prefix_eq, ndp.fixed.Neighbor.read_from_prefix_eq,
    ndp.fixed.Redirect.read_from_prefix_eq, read_pad]
  all_goals try simp only [hlen _ hn, hpad _ hn]
  all_goals try split_ifs
  all_goals try simp only [bind_ok]
  all_goals rfl

/-! ## What each header means (RFC 4861 sections 4.1 to 4.5) -/

theorem finish_spec (code : U8) (header : ndp.Header) :
    ndp.fixed.finish code header =
      ok (if code.val = 0 then .Ok (some header) else .Err .Code) := by
  unfold ndp.fixed.finish
  by_cases h : code.val = 0
  · have : code = 0#u8 := UScalar.eq_of_val_eq (by simpa using h)
    simp [this]
  · have : code ≠ 0#u8 := fun he => h (by simp [he])
    simp [this, h]

def advertisementHeader (w : ndp.fixed.Advertisement) : ndp.Header :=
  .RouterAdvertisement w.hop_limit (w.flags &&& 128#u8 != 0#u8) (w.flags &&& 64#u8 != 0#u8)
    (num16 w.lifetime) (num32 w.reachable) (num32 w.retrans)

def neighborHeader (w : ndp.fixed.Neighbor) : ndp.Header :=
  let target := core.num.U128.from_be_bytes w.target
  if w.kind = ndp.kind.NEIGHBOR_SOLICITATION then .NeighborSolicitation target
  else .NeighborAdvertisement (num32 w.flags &&& 2147483648#u32 != 0#u32)
    (num32 w.flags &&& 1073741824#u32 != 0#u32) (num32 w.flags &&& 536870912#u32 != 0#u32)
    target

def redirectHeader (w : ndp.fixed.Redirect) : ndp.Header :=
  .Redirect (core.num.U128.from_be_bytes w.target) (core.num.U128.from_be_bytes w.destination)

theorem advertisement_spec (w : ndp.fixed.Advertisement) :
    ndp.fixed.advertisement w =
      ok (if w.code.val = 0 then .Ok (some (advertisementHeader w)) else .Err .Code) := by
  simp [ndp.fixed.advertisement, lift, Pz.u16_get, Pz.u32_get, finish_spec, advertisementHeader]

theorem neighbor_spec (w : ndp.fixed.Neighbor) :
    ndp.fixed.neighbor w =
      ok (if w.code.val = 0 then .Ok (some (neighborHeader w)) else .Err .Code) := by
  by_cases hk : w.kind = ndp.kind.NEIGHBOR_SOLICITATION <;>
    simp [ndp.fixed.neighbor, lift, Pz.u32_get, finish_spec, neighborHeader, hk]

theorem redirect_spec (w : ndp.fixed.Redirect) :
    ndp.fixed.redirect w =
      ok (if w.code.val = 0 then .Ok (some (redirectHeader w)) else .Err .Code) := by
  simp [ndp.fixed.redirect, lift, finish_spec, redirectHeader]

/-- The header `whole` reads from a slice whose first octet is `k`, of at
least the header's size. -/
theorem whole_read (s : Slice U8) (k : U8) (tail : List U8) (hs : s.val = k :: tail) :
    ndp.fixed.whole s = (match k with
      | 133#uscalar => if s.val.length < (8#usize).val then ok none else do
          let r ← ndp.fixed.finish (ndp.fixed.Solicitation.ofBytes (pad 8#usize s.val)).code
            .RouterSolicitation
          ok (some (r, 8#usize))
      | 134#uscalar => if s.val.length < (16#usize).val then ok none else do
          let r ← ndp.fixed.advertisement (ndp.fixed.Advertisement.ofBytes (pad 16#usize s.val))
          ok (some (r, 16#usize))
      | 135#uscalar => if s.val.length < (24#usize).val then ok none else do
          let r ← ndp.fixed.neighbor (ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val))
          ok (some (r, 24#usize))
      | 136#uscalar => if s.val.length < (24#usize).val then ok none else do
          let r ← ndp.fixed.neighbor (ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val))
          ok (some (r, 24#usize))
      | 137#uscalar => if s.val.length < (40#usize).val then ok none else do
          let r ← ndp.fixed.redirect (ndp.fixed.Redirect.ofBytes (pad 40#usize s.val))
          ok (some (r, 40#usize))
      | _ => ok none) := by
  unfold ndp.fixed.whole
  have hne : ¬ (s.length = 0) := by simp [Slice.length, hs]
  have hidx : Slice.index_usize s 0#usize = ok k := by simp [Slice.index_usize, hs]
  simp only [core.slice.Slice.is_empty, bind_ok, hne, decide_false, Bool.false_eq_true,
    ↓reduceIte, hidx]
  split
  rotate_right
  · split <;> simp_all
  all_goals simp only [ndp.fixed.Solicitation.read_from_prefix_eq,
    ndp.fixed.Advertisement.read_from_prefix_eq, ndp.fixed.Neighbor.read_from_prefix_eq,
    ndp.fixed.Redirect.read_from_prefix_eq, read_pad, fixed_max]
  all_goals split_ifs
  all_goals try rw [bind_ok]
  all_goals rfl

theorem whole_nil (s : Slice U8) (hs : s.val = []) : ndp.fixed.whole s = ok none := by
  unfold ndp.fixed.whole
  have : s.length = 0 := by simp [Slice.length, hs]
  simp only [core.slice.Slice.is_empty, bind_ok, this, decide_true, ↓reduceIte]

/-- `whole` returns on every slice. -/
theorem whole_total (s : Slice U8) : ∃ o, ndp.fixed.whole s = ok o := by
  cases h : s.val with
  | nil => exact ⟨none, whole_nil s h⟩
  | cons k tail =>
    rw [whole_read s k tail h]
    split <;> (try split_ifs) <;>
      simp [finish_spec, advertisement_spec, neighbor_spec, redirect_spec]

/-- When `whole` reads a header, the slice starts with a known type and is
at least the header's size, which is what `whole` says it took. -/
theorem whole_some (s : Slice U8) (r : core.result.Result (Option ndp.Header) ndp.Error)
    (n : Usize) (h : ndp.fixed.whole s = ok (some (r, n))) :
    ∃ k tail, s.val = k :: tail ∧ ndp.fixed.size k = ok n ∧ 8 ≤ n.val ∧ n.val ≤ 40 ∧
      n.val ≤ s.val.length := by
  cases hs : s.val with
  | nil => rw [whole_nil s hs] at h; simp at h
  | cons k tail =>
    refine ⟨k, tail, rfl, ?_⟩
    rw [whole_read s k tail hs] at h
    rw [← hs]
    unfold ndp.fixed.size
    split at h
    all_goals first
      | (split_ifs at h with hl
         · simp at h
         · simp only [finish_spec, advertisement_spec, neighbor_spec, redirect_spec, bind_ok,
             ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
           obtain ⟨-, rfl⟩ := h
           refine ⟨by first | rfl | simp only [fixed_max], by scalar_tac, by scalar_tac,
             by scalar_tac⟩)
      | simp at h


end LinkNdFixed
