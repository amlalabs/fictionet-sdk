import LinkPz
import LinkNdValidate
import CodecMeaning.Checksum
import CodecMeaning.Uint

/-! # The fixed ND headers

The four fixed headers are `fictionet-pz` structs (`protocols/link/src/ndp/fixed.rs`).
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

#print axioms whole_take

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

#print axioms whole_some

/-! ## The byte path -/

/-- The fixed header, octet by octet through `Fixed::byte`, until a result
other than "more". -/
def fixedRun : ndp.fixed.Fixed → Wire.Bytes →
    Result (core.result.Result (Option ndp.Header) ndp.Error × ndp.fixed.Fixed)
  | state, [] => ok (.Ok none, state)
  | state, byte :: rest => do
    let (result, next) ← ndp.fixed.Fixed.byte state byte
    match result with
    | .Ok none => fixedRun next rest
    | _ => ok (result, next)

theorem update_ok {n : Usize} (v : Std.Array U8 n) (i : Usize) (x : U8) (h : i.val < n.val) :
    Std.Array.update v i x = ok (v.set i x) := by
  obtain ⟨w, hw, hp⟩ := Library.ok_of_spec (Std.Array.update_spec v i x (by simp; omega))
  rw [hw, hp]

theorem take_set_succ (l : List U8) (a : Nat) (b : U8) (h : a < l.length) :
    (l.set a b).take (a + 1) = l.take a ++ [b] := by
  rw [List.take_add_one]
  simp [h, List.take_set_of_le]

theorem index0 (arr : Std.Array U8 40#usize) :
    Std.Array.index_usize arr 0#usize = ok (arr.val[0]!) := by
  simp [Std.Array.index_usize]

theorem get0_set (l : List U8) (a : Nat) (b : U8) (h : 0 < a) : (l.set a b)[0]! = l[0]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_set_ne (by omega)]

theorem first_set (arr : Std.Array U8 40#usize) (a : Usize) (b k : U8) (hk : arr.val[0]! = k)
    (ha : 1 ≤ a.val) : Std.Array.index_usize (arr.set a b) 0#usize = ok k := by
  rw [index0, Std.Array.set_val_eq, get0_set _ _ _ (by omega), hk]

theorem one_add : (0#usize + 1#usize : Result Usize) = ok 1#usize := by
  obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (UScalar.add_spec (x := 0#usize) (y := 1#usize)
    (by scalar_tac))
  rw [hc]
  congr 1
  apply UScalar.eq_of_val_eq
  simpa using hcv

/-- The first octet of a header: its type. A type that is none of the five
is refused; any other opens the header. -/
theorem start_byte (k : U8) (sz : Usize) (hs : ndp.fixed.size k = ok sz) :
    ndp.fixed.Fixed.byte .Start k =
      if sz.val = 0 then ok (.Err .Type, .Start)
      else ok (.Ok none, .Body 1#usize ((Std.Array.repeat 40#usize 0#u8).set 0#usize k)) := by
  obtain ⟨sz', hs', hb⟩ := size_spec k
  rw [hs] at hs'
  simp only [ok.injEq] at hs'
  subst hs'
  unfold ndp.fixed.Fixed.byte
  simp only [bind_ok, ↓reduceIte, hs, fixed_max]
  by_cases hz : sz.val = 0
  · have : sz = 0#usize := UScalar.eq_of_val_eq (by simpa using hz)
    simp [this]
  · have hz' : ¬ sz = 0#usize := fun h => hz (by simp [h])
    have h8 : 8 ≤ sz.val := by omega
    have hup := update_ok (Std.Array.repeat 40#usize 0#u8) 0#usize k (by simp)
    have hidx : Std.Array.index_usize ((Std.Array.repeat 40#usize 0#u8).set 0#usize k) 0#usize =
        ok k := by
      rw [index0]
      simp
    have hlt : (1#usize : Usize).val < sz.val := by scalar_tac
    have hle : ¬ sz.val ≤ 1 := by omega
    simp [hz, hz', hup, hidx, hs, hle, one_add]

#print axioms start_byte

/-- One octet into the header before its last. -/
theorem gather_byte (k b : U8) (a sz : Usize) (arr : Std.Array U8 40#usize)
    (hk : arr.val[0]! = k) (hs : ndp.fixed.size k = ok sz) (ha : 1 ≤ a.val)
    (hlt : a.val + 1 < sz.val) (h40 : sz.val ≤ 40) :
    ∃ c : Usize, c.val = a.val + 1 ∧
      ndp.fixed.Fixed.byte (.Body a arr) b = ok (.Ok none, .Body c (arr.set a b)) := by
  obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize)
    (by have := sz.hBounds; scalar_tac))
  refine ⟨c, by simpa using hcv, ?_⟩
  have hna : ¬ (a ≥ 40#usize) := by intro h; have : 40 ≤ a.val := h; omega
  have hup := update_ok arr a b (by simp; omega)
  have hidx := first_set arr a b k hk ha
  have hlt2 : c < sz := by scalar_tac
  unfold ndp.fixed.Fixed.byte
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, fixed_max, hna, hup, hc, hidx, hs, hlt2]

#print axioms gather_byte

/-- The header's last octet: `whole` reads the gathered octets. -/
theorem gather_last (k b : U8) (a sz : Usize) (arr : Std.Array U8 40#usize)
    (hk : arr.val[0]! = k) (hs : ndp.fixed.size k = ok sz) (ha : 1 ≤ a.val)
    (hlast : a.val + 1 = sz.val) (h40 : sz.val ≤ 40) :
    ∃ c : Usize, ∃ sl : Slice U8, sl.val = (arr.val.set a.val b).take (a.val + 1) ∧
      ndp.fixed.Fixed.byte (.Body a arr) b = (do
        let found ← ndp.fixed.whole sl
        ok (match found with
          | none => (.Err .Cut, .Body c (arr.set a b))
          | some (r, _) => (r, .Body c (arr.set a b)))) := by
  obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize)
    (by have := sz.hBounds; scalar_tac))
  have hcs : c = sz := UScalar.eq_of_val_eq (by simp at hcv; omega)
  subst hcs
  have hna : ¬ (a ≥ 40#usize) := by intro h; have : 40 ≤ a.val := h; omega
  have ha40 : a.val < 40 := by omega
  have hup := update_ok arr a b (by simp; omega)
  have hidx := first_set arr a b k hk ha
  have hsl : ((arr.val.set a.val b).take (a.val + 1)).length ≤ Usize.max := by
    have h1 := List.length_take_le (a.val + 1) (arr.val.set a.val b)
    have h2 : (arr.val.set a.val b).length = 40 := by simp
    scalar_tac
  refine ⟨c, Slice.from ((arr.val.set a.val b).take (a.val + 1)) hsl, Slice.from_val _ _, ?_⟩
  have hslice : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (arr.set a b) { «end» := c } =
      ok (Slice.from ((arr.val.set a.val b).take (a.val + 1)) hsl) := by
    simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, List.slice, hcv, ha40,
      Std.Array.to_slice]
  have hnlt : ¬ c < c := by scalar_tac
  unfold ndp.fixed.Fixed.byte
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, fixed_max, hna, hup, hc, hidx, hs, hnlt,
    hslice]
  apply congrArg (Std.bind _)
  funext found
  rcases found with _ | ⟨r, _⟩ <;> rfl

#print axioms gather_last

/-- Octets into the header that leave it open. -/
theorem gather_run (k : U8) (sz : Usize) (hs : ndp.fixed.size k = ok sz) (h40 : sz.val ≤ 40) :
    ∀ (l : List U8) (a : Usize) (arr : Std.Array U8 40#usize), arr.val[0]! = k → 1 ≤ a.val →
      a.val + l.length < sz.val →
      ∃ (a1 : Usize) (arr1 : Std.Array U8 40#usize), a1.val = a.val + l.length ∧
        arr1.val.take a1.val = arr.val.take a.val ++ l ∧ arr1.val[0]! = k ∧
        fixedRun (.Body a arr) l = ok (.Ok none, .Body a1 arr1) := by
  intro l
  induction l with
  | nil => intro a arr hk _ _; exact ⟨a, arr, by simp, by simp, hk, rfl⟩
  | cons b l ih =>
    intro a arr hk ha hlt
    obtain ⟨c, hcv, hb⟩ := gather_byte k b a sz arr hk hs ha (by simp at hlt; omega) h40
    have hk1 : (arr.set a b).val[0]! = k := by
      rw [Std.Array.set_val_eq, get0_set _ _ _ (by omega)]
      exact hk
    obtain ⟨a1, arr1, ha1, harr1, hk2, hrun⟩ := ih c (arr.set a b) hk1 (by omega)
      (by simp at hlt; omega)
    refine ⟨a1, arr1, by simp; omega, ?_, hk2, ?_⟩
    · rw [harr1, hcv]
      have hl : a.val < arr.val.length := by simp; simp at hlt; omega
      simp only [Std.Array.set_val_eq]
      rw [take_set_succ _ _ _ hl]
      simp
    · simp [fixedRun, hb, hrun]

#print axioms gather_run

/-- What `whole` reads, the byte path reads: from `Start`, the octets
before the last leave the header open, and the last gives the same result. -/
def WholeAgrees (bytes : Wire.Bytes) (r : core.result.Result (Option ndp.Header) ndp.Error)
    (n : Nat) : Prop :=
  0 < n ∧ n ≤ bytes.length ∧ ∃ f0 f,
    fixedRun .Start (bytes.take (n - 1)) = ok (.Ok none, f0) ∧
    ndp.fixed.Fixed.byte f0 (bytes.getD (n - 1) 0#u8) = ok (r, f)

theorem take_snoc (l : Wire.Bytes) (n : Nat) (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l.getD n 0#u8] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [List.getD, List.getElem?_eq_getElem h]

/-- `whole` reads what the byte path reads. -/
theorem whole_agrees (bytes : Slice U8) (r : core.result.Result (Option ndp.Header) ndp.Error)
    (n : Usize) (h : ndp.fixed.whole bytes = ok (some (r, n))) :
    WholeAgrees bytes.val r n.val := by
  obtain ⟨k, tail, hb, hs, h8, h40, hlen⟩ := whole_some bytes r n h
  have htl : bytes.val.length = tail.length + 1 := by simp [hb]
  refine ⟨by omega, hlen, ?_⟩
  -- The first octet opens the header.
  have hstart := start_byte k n hs
  simp only [show ¬ n.val = 0 by omega, ↓reduceIte] at hstart
  let arr0 := (Std.Array.repeat 40#usize 0#u8).set 0#usize k
  have hk0 : arr0.val[0]! = k := by simp [arr0]
  have htake0 : arr0.val.take 1 = [k] := by simp [arr0]
  -- The octets up to the last leave it open.
  obtain ⟨a1, arr1, ha1, harr1, hk1, hrun⟩ :=
    gather_run k n hs h40 (tail.take (n.val - 2)) 1#usize arr0 hk0 (by simp)
      (by simp; omega)
  have hpre : bytes.val.take (n.val - 1) = k :: tail.take (n.val - 2) := by
    rw [hb]
    obtain ⟨m, hm⟩ : ∃ m, n.val - 1 = m + 1 := ⟨n.val - 2, by omega⟩
    rw [hm]
    simp only [List.take_succ_cons, List.cons.injEq, true_and]
    congr 1; omega
  have hopen : fixedRun .Start (bytes.val.take (n.val - 1)) = ok (.Ok none, .Body a1 arr1) := by
    rw [hpre]
    simp only [fixedRun, hstart, bind_ok]
    exact hrun
  -- The last octet: `whole` on the gathered octets, which are the slice's first `n`.
  obtain ⟨c, sl, hsl, hlast⟩ := gather_last k (bytes.val.getD (n.val - 1) 0#u8) a1 n arr1 hk1 hs
    (by simp at ha1; omega) (by simp at ha1; omega) h40
  have hslv : sl.val = bytes.val.take n.val := by
    rw [hsl, take_set_succ _ _ _ (by simp at ha1 ⊢; omega), harr1]
    have hs1 := take_snoc bytes.val (n.val - 1) (by omega)
    rw [show n.val - 1 + 1 = n.val by omega] at hs1
    rw [hs1, hpre]
    simp [htake0]
  have hw : ndp.fixed.whole sl = ndp.fixed.whole bytes :=
    whole_take bytes sl n.val hslv k (by simp [hb]) n hs (le_refl _) (by omega)
  refine ⟨.Body a1 arr1, .Body c (arr1.set a1 (bytes.val.getD (n.val - 1) 0#u8)), hopen, ?_⟩
  rw [hlast, hw, h]
  simp only [bind_ok]

#print axioms whole_agrees

/-- A run that leaves the header open, then one more octet: the run over
both gives that octet's result. -/
theorem fixed_run_snoc (s f0 : ndp.fixed.Fixed) (pre : Wire.Bytes) (b : U8)
    (r : core.result.Result (Option ndp.Header) ndp.Error) (f : ndp.fixed.Fixed)
    (hpre : fixedRun s pre = ok (.Ok none, f0)) (hb : ndp.fixed.Fixed.byte f0 b = ok (r, f)) :
    fixedRun s (pre ++ [b]) = ok (r, f) := by
  induction pre generalizing s with
  | nil =>
    simp only [fixedRun, ok.injEq, Prod.mk.injEq] at hpre
    obtain ⟨-, rfl⟩ := hpre
    simp only [List.nil_append, fixedRun, hb, bind_ok]
    rcases r with (_ | _) | _ <;> rfl
  | cons c pre ih =>
    simp only [fixedRun] at hpre
    simp only [List.cons_append, fixedRun]
    cases hc : ndp.fixed.Fixed.byte s c with
    | ret pair =>
      obtain ⟨r0, n0⟩ := pair
      rw [hc] at hpre
      simp only [bind_ok] at hpre ⊢
      rcases r0 with (_ | _) | _
      · exact ih n0 hpre
      · simp at hpre
      · simp at hpre
    | vis e k => rw [hc] at hpre; simp at hpre
    | div => rw [hc] at hpre; simp at hpre

/-- A whole header, taken octet by octet from `Start`, gives what `whole`
reads from it. -/
theorem run_whole (bytes : Slice U8) (r : core.result.Result (Option ndp.Header) ndp.Error)
    (n : Usize) (h : ndp.fixed.whole bytes = ok (some (r, n))) (hl : bytes.val.length = n.val) :
    ∃ f, fixedRun .Start bytes.val = ok (r, f) := by
  obtain ⟨hpos, -, f0, f, hopen, hlast⟩ := whole_agrees bytes r n h
  refine ⟨f, ?_⟩
  have hs1 := take_snoc bytes.val (n.val - 1) (by omega)
  rw [show n.val - 1 + 1 = n.val by omega] at hs1
  have hfull : bytes.val = bytes.val.take (n.val - 1) ++ [bytes.val.getD (n.val - 1) 0#u8] := by
    rw [← hs1, ← hl, List.take_length]
  rw [hfull]
  exact fixed_run_snoc .Start f0 _ _ r f hopen hlast

#print axioms run_whole

theorem ofWire_byte (l : List U8) (i : Nat) : (l[i]!).val = Link.byteAt (l.map Link.ofWire) i :=
  getElem!_val l i

def ip6OfU128 (x : U128) : Link.Nd.Ip6 :=
  Vector.ofFn fun i => Link.ofWire ((beBytes 16 x.val).getD i.val 0#u8)

theorem ip6OfU128_eq (x : U128) : ip6OfU128 x = LinkWire.ip6 x.val := by
  apply Vector.ext
  intro i hi
  simp [ip6OfU128, LinkWire.ip6, List.getD_eq_getElem?_getD]

theorem ip6_array (a : Std.Array U8 16#usize) :
    ip6OfU128 (core.num.U128.from_be_bytes a) =
      Vector.ofFn (fun i => Link.ofWire (a.val.getD i.val 0#u8)) := by
  have hl : a.val.length = 16 := by simp
  have hb : beBytes 16 (beNat a.val) = a.val := by
    simpa [hl] using beBytes_beNat a.val
  apply Vector.ext
  intro i hi
  simp only [ip6OfU128, Vector.getElem_ofFn]
  change Link.ofWire (List.getD (beBytes 16 (core.num.U128.from_be_bytes a).val)
    i 0#u8) = Link.ofWire (a.val.getD i 0#u8)
  calc
    Link.ofWire (List.getD (beBytes 16 (core.num.U128.from_be_bytes a).val)
      i 0#u8) =
        Link.ofWire ((beBytes 16 (beNat a.val)).getD i 0#u8) := by
          exact congrArg
            (fun n => Link.ofWire ((beBytes 16 n).getD i 0#u8))
            (CodecMeaning.u128_from_be_bytes a)
    _ = Link.ofWire (a.val.getD i 0#u8) := by rw [hb]

theorem ip6_slice (l : Wire.Bytes) (i : Nat) (hi : i + 16 ≤ l.length)
    (a : Std.Array U8 16#usize) (ha : a.val = (l.drop i).take 16) :
    ip6OfU128 (core.num.U128.from_be_bytes a) =
      Link.Nd.ip6At (l.map Link.ofWire) i := by
  rw [ip6_array]
  apply Vector.ext
  intro j hj
  simp only [Link.Nd.ip6At, Vector.getElem_ofFn]
  rw [ha]
  have hj16 : j < 16 := by omega
  have hji : i + j < l.length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hj16, hji]

/-- The 16-octet address fields of a Neighbor and a Redirect header are
their octets of the block. -/
theorem nbr_target (a : Std.Array U8 24#usize) :
    (ndp.fixed.Neighbor.ofBytes a).target.val = a.val.drop 8 := by
  conv_rhs => rw [← ndp.fixed.Neighbor.read_write a]
  simp [ndp.fixed.Neighbor.bytes, List.drop_append]

theorem rdr_target (a : Std.Array U8 40#usize) :
    (ndp.fixed.Redirect.ofBytes a).target.val = (a.val.drop 8).take 16 := by
  conv_rhs => rw [← ndp.fixed.Redirect.read_write a]
  simp [ndp.fixed.Redirect.bytes, List.drop_append]

theorem rdr_destination (a : Std.Array U8 40#usize) :
    (ndp.fixed.Redirect.ofBytes a).destination.val = a.val.drop 24 := by
  conv_rhs => rw [← ndp.fixed.Redirect.read_write a]
  simp [ndp.fixed.Redirect.bytes, List.drop_append]


theorem flag8_128 (x : U8) :
    (x &&& 128#u8 != 0#u8) = (x.val / 128 % 2 == 1) := by
  cases x with
  | mk bits =>
    change (bits &&& (128#u8).bv != (0#u8).bv) =
      (bits.toNat / 128 % 2 == 1)
    have hb : (bits &&& (128#u8).bv != (0#u8).bv) =
        bits.getLsbD 7 := by
      simp only [UScalarTy.numBits] at bits ⊢
      change (bits &&& (128#8 : BitVec 8) != (0#8 : BitVec 8)) =
        bits.getLsbD 7
      rw [show (128#8 : BitVec 8) = BitVec.twoPow 8 7 by decide,
        BitVec.and_twoPow]
      cases bits.getLsbD 7 <;> decide
    rw [hb]
    have hlast : bits.getLsbD 7 = decide (128 ≤ bits.toNat) := by
      simpa only [UScalarTy.numBits, show 8 - 1 = 7 by decide] using
        (BitVec.getLsbD_last bits)
    rw [hlast]
    have hr : bits.toNat < 256 := bits.isLt
    rw [Bool.beq_eq_decide_eq]
    simp only [UScalarTy.numBits] at *
    by_cases h : 128 ≤ bits.toNat
    · have hd : bits.toNat / 128 % 2 = 1 := by omega
      simp [h, hd]
    · have hd : bits.toNat / 128 % 2 ≠ 1 := by omega
      simp [h, hd]

theorem flag8_64 (x : U8) :
    (x &&& 64#u8 != 0#u8) = (x.val / 64 % 2 == 1) := by
  cases x with
  | mk bits =>
    change (bits &&& (64#u8).bv != (0#u8).bv) =
      (bits.toNat / 64 % 2 == 1)
    have hb : (bits &&& (64#u8).bv != (0#u8).bv) =
        bits.getLsbD 6 := by
      simp only [UScalarTy.numBits] at bits ⊢
      change (bits &&& (64#8 : BitVec 8) != (0#8 : BitVec 8)) =
        bits.getLsbD 6
      rw [show (64#8 : BitVec 8) = BitVec.twoPow 8 6 by decide,
        BitVec.and_twoPow]
      cases bits.getLsbD 6 <;> decide
    rw [hb, Bool.beq_eq_decide_eq]
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

theorem flag32_31 (x : U32) :
    (x &&& 2147483648#u32 != 0#u32) =
      (x.val / 2147483648 % 2 == 1) := by
  cases x with
  | mk bits =>
    change (bits &&& (2147483648#u32).bv != (0#u32).bv) =
      (bits.toNat / 2147483648 % 2 == 1)
    have hb : (bits &&& (2147483648#u32).bv != (0#u32).bv) =
        bits.getLsbD 31 := by
      simp only [UScalarTy.numBits] at bits ⊢
      change (bits &&& (2147483648#32 : BitVec 32) != (0#32 : BitVec 32)) =
        bits.getLsbD 31
      rw [show (2147483648#32 : BitVec 32) = BitVec.twoPow 32 31 by decide,
        BitVec.and_twoPow]
      cases bits.getLsbD 31 <;> decide
    rw [hb, Bool.beq_eq_decide_eq]
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

theorem flag32_30 (x : U32) :
    (x &&& 1073741824#u32 != 0#u32) =
      (x.val / 1073741824 % 2 == 1) := by
  cases x with
  | mk bits =>
    change (bits &&& (1073741824#u32).bv != (0#u32).bv) =
      (bits.toNat / 1073741824 % 2 == 1)
    have hb : (bits &&& (1073741824#u32).bv != (0#u32).bv) =
        bits.getLsbD 30 := by
      simp only [UScalarTy.numBits] at bits ⊢
      change (bits &&& (1073741824#32 : BitVec 32) != (0#32 : BitVec 32)) =
        bits.getLsbD 30
      rw [show (1073741824#32 : BitVec 32) = BitVec.twoPow 32 30 by decide,
        BitVec.and_twoPow]
      cases bits.getLsbD 30 <;> decide
    rw [hb, Bool.beq_eq_decide_eq]
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

theorem flag32_29 (x : U32) :
    (x &&& 536870912#u32 != 0#u32) =
      (x.val / 536870912 % 2 == 1) := by
  cases x with
  | mk bits =>
    change (bits &&& (536870912#u32).bv != (0#u32).bv) =
      (bits.toNat / 536870912 % 2 == 1)
    have hb : (bits &&& (536870912#u32).bv != (0#u32).bv) =
        bits.getLsbD 29 := by
      simp only [UScalarTy.numBits] at bits ⊢
      change (bits &&& (536870912#32 : BitVec 32) != (0#32 : BitVec 32)) =
        bits.getLsbD 29
      rw [show (536870912#32 : BitVec 32) = BitVec.twoPow 32 29 by decide,
        BitVec.and_twoPow]
      cases bits.getLsbD 29 <;> decide
    rw [hb, Bool.beq_eq_decide_eq]
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

theorem high_word_div (n b k : Nat) (h : n / 16777216 = b) :
    n / (16777216 * k) = b / k := by
  rw [← Nat.div_div_eq_div_mul, h]

/-- A Router Solicitation (RFC 4861 section 4.1): the byte path reads the
header when Code is 0 and refuses it otherwise; its body is `rs`. -/
theorem solicitation_semantic (s : Slice U8) (rest : Wire.Bytes)
    (heq : s.val = (133#8#uscalar : U8) :: rest) (hlen : rest.length = 7) :
    ∃ f, fixedRun .Start s.val =
      ok (if Link.byteAt (s.val.map Link.ofWire) 1 = 0
        then .Ok (some .RouterSolicitation) else .Err .Code, f) ∧
      Link.Nd.bodyOf .routerSolicitation (s.val.map Link.ofWire) = .rs := by
  have hl : (8#usize).val ≤ s.val.length := by simp [heq, hlen]
  have hw := whole_read s _ rest heq
  simp only [show ¬ s.val.length < (8#usize).val by simp [heq, hlen], ↓reduceIte, finish_spec,
    bind_ok] at hw
  obtain ⟨f, hf⟩ := run_whole s _ _ hw (by simp [heq, hlen])
  have hc : (ndp.fixed.Solicitation.ofBytes (pad 8#usize s.val)).code.val =
      Link.byteAt (s.val.map Link.ofWire) 1 := by
    simp only [ndp.fixed.Solicitation.ofBytes]
    rw [pad_get _ _ 1 (by simp) hl, ofWire_byte]
  exact ⟨f, by simp only [hf, hc], rfl⟩

#print axioms solicitation_semantic

/-- A Router Advertisement (RFC 4861 section 4.2): read when Code is 0; the
header's fields are the body's. -/
theorem advertisement_semantic (s : Slice U8) (rest : Wire.Bytes)
    (heq : s.val = (134#8#uscalar : U8) :: rest) (hlen : rest.length = 15) :
    ∃ f, fixedRun .Start s.val =
      ok (if Link.byteAt (s.val.map Link.ofWire) 1 = 0 then
        .Ok (some (advertisementHeader (ndp.fixed.Advertisement.ofBytes (pad 16#usize s.val))))
      else .Err .Code, f) ∧
      Link.Nd.bodyOf .routerAdvertisement (s.val.map Link.ofWire) =
        LinkNdValidate.bodyView
          (advertisementHeader (ndp.fixed.Advertisement.ofBytes (pad 16#usize s.val))) := by
  have hl : (16#usize).val ≤ s.val.length := by simp [heq, hlen]
  have hw := whole_read s _ rest heq
  simp only [show ¬ s.val.length < (16#usize).val by simp [heq, hlen], ↓reduceIte, advertisement_spec,
    bind_ok] at hw
  obtain ⟨f, hf⟩ := run_whole s _ _ hw (by simp [heq, hlen])
  obtain ⟨w, hwd⟩ : ∃ w, ndp.fixed.Advertisement.ofBytes (pad 16#usize s.val) = w := ⟨_, rfl⟩
  rw [hwd] at hf ⊢
  have field (i : Nat) (hi : i < 16) : (pad 16#usize s.val).val[i]! = s.val[i]! :=
    pad_get _ _ i (by simpa using hi) hl
  have hc : w.code.val = Link.byteAt (s.val.map Link.ofWire) 1 := by
    rw [← hwd, ndp.fixed.Advertisement.ofBytes, field 1 (by omega), ofWire_byte]
  have hop : w.hop_limit.val = Link.byteAt (s.val.map Link.ofWire) 4 := by
    rw [← hwd, ndp.fixed.Advertisement.ofBytes, field 4 (by omega), ofWire_byte]
  have flags : w.flags.val = Link.byteAt (s.val.map Link.ofWire) 5 := by
    rw [← hwd, ndp.fixed.Advertisement.ofBytes, field 5 (by omega), ofWire_byte]
  have life : (num16 w.lifetime).val = Link.be16At (s.val.map Link.ofWire) 6 := by
    rw [← hwd, ndp.fixed.Advertisement.ofBytes]
    dsimp only
    rw [field 6 (by omega), field 7 (by omega)]
    exact be16_at s.val 6
  have reach : (num32 w.reachable).val = Link.be32At (s.val.map Link.ofWire) 8 := by
    rw [← hwd, ndp.fixed.Advertisement.ofBytes]
    dsimp only
    rw [field 8 (by omega), field 9 (by omega), field 10 (by omega), field 11 (by omega)]
    exact be32_at s.val 8
  have retr : (num32 w.retrans).val = Link.be32At (s.val.map Link.ofWire) 12 := by
    rw [← hwd, ndp.fixed.Advertisement.ofBytes]
    dsimp only
    rw [field 12 (by omega), field 13 (by omega), field 14 (by omega), field 15 (by omega)]
    exact be32_at s.val 12
  refine ⟨f, by simp only [hf, hc], ?_⟩
  have managed := flag8_128 w.flags
  have other := flag8_64 w.flags
  rw [flags] at managed other
  simp only [Link.Nd.bodyOf, advertisementHeader, LinkNdValidate.bodyView]
  rw [← hop, ← life, ← reach, ← retr, ← managed, ← other]

#print axioms advertisement_semantic

theorem neighbor_kind (s : Slice U8) (k : U8) (rest : Wire.Bytes) (heq : s.val = k :: rest)
    (hl : (24#usize).val ≤ s.val.length) :
    (ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val)).kind = k := by
  rw [ndp.fixed.Neighbor.ofBytes]
  dsimp only
  rw [pad_get _ _ 0 (by simp) hl, heq]
  rfl

theorem neighbor_target (s : Slice U8) (hl : (24#usize).val ≤ s.val.length) :
    (ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val)).target.val = (s.val.drop 8).take 16 := by
  rw [nbr_target, pad_val _ _ hl, List.drop_take]
  simp

theorem neighbor_fields (s : Slice U8) (hl : (24#usize).val ≤ s.val.length) :
    (ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val)).code.val =
      Link.byteAt (s.val.map Link.ofWire) 1 ∧
    (num32 (ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val)).flags).val =
      Link.be32At (s.val.map Link.ofWire) 4 := by
  have field (i : Nat) (hi : i < 24) : (pad 24#usize s.val).val[i]! = s.val[i]! :=
    pad_get _ _ i (by simpa using hi) hl
  constructor
  · rw [ndp.fixed.Neighbor.ofBytes]
    dsimp only
    rw [field 1 (by omega), ofWire_byte]
  · rw [ndp.fixed.Neighbor.ofBytes]
    dsimp only
    rw [field 4 (by omega), field 5 (by omega), field 6 (by omega), field 7 (by omega)]
    exact be32_at s.val 4

/-- A Neighbor Solicitation (RFC 4861 section 4.3): read when Code is 0; its
target is the body's. -/
theorem neighbor_ns_semantic (s : Slice U8) (rest : Wire.Bytes)
    (heq : s.val = (135#8#uscalar : U8) :: rest) (hlen : rest.length = 23) :
    ∃ f, fixedRun .Start s.val =
      ok (if Link.byteAt (s.val.map Link.ofWire) 1 = 0 then
        .Ok (some (neighborHeader (ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val))))
      else .Err .Code, f) ∧
      Link.Nd.bodyOf .neighborSolicitation (s.val.map Link.ofWire) =
        LinkNdValidate.bodyView
          (neighborHeader (ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val))) := by
  have hl : (24#usize).val ≤ s.val.length := by simp [heq, hlen]
  have hw := whole_read s _ rest heq
  simp only [show ¬ s.val.length < (24#usize).val by simp [heq, hlen], ↓reduceIte, neighbor_spec,
    bind_ok] at hw
  obtain ⟨f, hf⟩ := run_whole s _ _ hw (by simp [heq, hlen])
  have hk : (ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val)).kind =
      ndp.kind.NEIGHBOR_SOLICITATION := by
    rw [neighbor_kind s _ rest heq hl]
    decide +kernel
  have ht := neighbor_target s hl
  obtain ⟨hc, -⟩ := neighbor_fields s hl
  obtain ⟨w, hwd⟩ : ∃ w, ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val) = w := ⟨_, rfl⟩
  rw [hwd] at hf hk ht hc ⊢
  refine ⟨f, by simp only [hf, hc], ?_⟩
  simp only [neighborHeader, hk, ↓reduceIte, Link.Nd.bodyOf, LinkNdValidate.bodyView,
    ← ip6OfU128_eq]
  rw [ip6_slice s.val 8 (by simp at hl; omega) _ ht]

#print axioms neighbor_ns_semantic

/-- A Neighbor Advertisement (RFC 4861 section 4.4): read when Code is 0;
its flags and target are the body's. -/
theorem neighbor_na_semantic (s : Slice U8) (rest : Wire.Bytes)
    (heq : s.val = (136#8#uscalar : U8) :: rest) (hlen : rest.length = 23) :
    ∃ f, fixedRun .Start s.val =
      ok (if Link.byteAt (s.val.map Link.ofWire) 1 = 0 then
        .Ok (some (neighborHeader (ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val))))
      else .Err .Code, f) ∧
      Link.Nd.bodyOf .neighborAdvertisement (s.val.map Link.ofWire) =
        LinkNdValidate.bodyView
          (neighborHeader (ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val))) := by
  have hl : (24#usize).val ≤ s.val.length := by simp [heq, hlen]
  have hw := whole_read s _ rest heq
  simp only [show ¬ s.val.length < (24#usize).val by simp [heq, hlen], ↓reduceIte, neighbor_spec,
    bind_ok] at hw
  obtain ⟨f, hf⟩ := run_whole s _ _ hw (by simp [heq, hlen])
  have hk : ¬ (ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val)).kind =
      ndp.kind.NEIGHBOR_SOLICITATION := by
    rw [neighbor_kind s _ rest heq hl]
    decide +kernel
  have ht := neighbor_target s hl
  obtain ⟨hc, flags⟩ := neighbor_fields s hl
  obtain ⟨w, hwd⟩ : ∃ w, ndp.fixed.Neighbor.ofBytes (pad 24#usize s.val) = w := ⟨_, rfl⟩
  rw [hwd] at hf hk ht hc flags ⊢
  refine ⟨f, by simp only [hf, hc], ?_⟩
  have high : (num32 w.flags).val / 16777216 = Link.byteAt (s.val.map Link.ofWire) 4 := by
    rw [flags]
    exact LinkWire.be32_first_byte s.val 4
  have h31 : (num32 w.flags).val / 2147483648 = Link.byteAt (s.val.map Link.ofWire) 4 / 128 := by
    simpa using high_word_div _ _ 128 high
  have h30 : (num32 w.flags).val / 1073741824 = Link.byteAt (s.val.map Link.ofWire) 4 / 64 := by
    simpa using high_word_div _ _ 64 high
  have h29 : (num32 w.flags).val / 536870912 = Link.byteAt (s.val.map Link.ofWire) 4 / 32 := by
    simpa using high_word_div _ _ 32 high
  have router := flag32_31 (num32 w.flags)
  have solicited := flag32_30 (num32 w.flags)
  have overrides := flag32_29 (num32 w.flags)
  rw [h31] at router
  rw [h30] at solicited
  rw [h29] at overrides
  simp only [neighborHeader, hk, ↓reduceIte, Link.Nd.bodyOf, LinkNdValidate.bodyView,
    ← ip6OfU128_eq]
  rw [router, solicited, overrides, ip6_slice s.val 8 (by simp at hl; omega) _ ht]

#print axioms neighbor_na_semantic

/-- A Redirect (RFC 4861 section 4.5): read when Code is 0; its target and
destination are the body's. -/
theorem redirect_semantic (s : Slice U8) (rest : Wire.Bytes)
    (heq : s.val = (137#8#uscalar : U8) :: rest) (hlen : rest.length = 39) :
    ∃ f, fixedRun .Start s.val =
      ok (if Link.byteAt (s.val.map Link.ofWire) 1 = 0 then
        .Ok (some (redirectHeader (ndp.fixed.Redirect.ofBytes (pad 40#usize s.val))))
      else .Err .Code, f) ∧
      Link.Nd.bodyOf .redirect (s.val.map Link.ofWire) =
        LinkNdValidate.bodyView
          (redirectHeader (ndp.fixed.Redirect.ofBytes (pad 40#usize s.val))) := by
  have hl : (40#usize).val ≤ s.val.length := by simp [heq, hlen]
  have hw := whole_read s _ rest heq
  simp only [show ¬ s.val.length < (40#usize).val by simp [heq, hlen], ↓reduceIte, redirect_spec,
    bind_ok] at hw
  obtain ⟨f, hf⟩ := run_whole s _ _ hw (by simp [heq, hlen])
  have hc : (ndp.fixed.Redirect.ofBytes (pad 40#usize s.val)).code.val =
      Link.byteAt (s.val.map Link.ofWire) 1 := by
    rw [ndp.fixed.Redirect.ofBytes]
    dsimp only
    rw [pad_get _ _ 1 (by simp) hl, ofWire_byte]
  have ht : (ndp.fixed.Redirect.ofBytes (pad 40#usize s.val)).target.val =
      (s.val.drop 8).take 16 := by
    rw [rdr_target, pad_val _ _ hl, List.drop_take]
    simp [List.take_take]
  have hd : (ndp.fixed.Redirect.ofBytes (pad 40#usize s.val)).destination.val =
      (s.val.drop 24).take 16 := by
    rw [rdr_destination, pad_val _ _ hl, List.drop_take]
    simp
  obtain ⟨w, hwd⟩ : ∃ w, ndp.fixed.Redirect.ofBytes (pad 40#usize s.val) = w := ⟨_, rfl⟩
  rw [hwd] at hf hc ht hd ⊢
  refine ⟨f, by simp only [hf, hc], ?_⟩
  simp only [redirectHeader, Link.Nd.bodyOf, LinkNdValidate.bodyView, ← ip6OfU128_eq]
  rw [ip6_slice s.val 8 (by simp at hl; omega) _ ht, ip6_slice s.val 24 (by simp at hl; omega) _ hd]

#print axioms redirect_semantic

/-! ## What `emit` writes -/

def raFlags (managed other : Bool) : U8 :=
  CodecMeaning.uintOf .U8 ((if managed then 128 else 0) + (if other then 64 else 0))

theorem ra_flags_continuation {X : Type} (managed other : Bool) (next : U8 → Result X) :
    (do
      let i ← lift (core.convert.num.FromU8Bool.from managed)
      let i1 ← i <<< 7#i32
      let i2 ← lift (core.convert.num.FromU8Bool.from other)
      let i3 ← i2 <<< 6#i32
      let flags ← lift (i1 ||| i3)
      next flags) = next (raFlags managed other) := by
  cases managed <;> cases other <;>
    dsimp [raFlags, lift, core.convert.num.FromU8Bool.from,
      HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft, UScalar.or,
      CodecMeaning.uintOf] <;>
    simp only [bind_ok] <;> rfl

def naFlags (router solicited overrides : Bool) : U32 :=
  CodecMeaning.uintOf .U32 ((if router then 2147483648 else 0) +
    (if solicited then 1073741824 else 0) + (if overrides then 536870912 else 0))

theorem na_flags_continuation {X : Type} (router solicited overrides : Bool)
    (next : U32 → Result X) :
    (do
      let i ← lift (core.convert.num.FromU32Bool.from router)
      let i1 ← i <<< 31#i32
      let i2 ← lift (core.convert.num.FromU32Bool.from solicited)
      let i3 ← i2 <<< 30#i32
      let i4 ← lift (i1 ||| i3)
      let i5 ← lift (core.convert.num.FromU32Bool.from overrides)
      let i6 ← i5 <<< 29#i32
      let i7 ← lift (i4 ||| i6)
      next i7) = next (naFlags router solicited overrides) := by
  cases router <;> cases solicited <;> cases overrides <;>
    dsimp [naFlags, lift, core.convert.num.FromU32Bool.from,
      HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft, UScalar.or,
      CodecMeaning.uintOf] <;>
    simp only [bind_ok] <;> rfl

/-- The octets `emit` writes for each header, with the checksum and zero
reserved fields. -/
def wireOf (checksum : Std.U16) : ndp.Header → List U8
  | .RouterSolicitation => ndp.fixed.Solicitation.bytes
      { kind := ndp.kind.ROUTER_SOLICITATION, code := 0#u8,
        checksum := core.num.U16.to_be_bytes checksum,
        reserved := core.num.U32.to_be_bytes 0#u32 }
  | .RouterAdvertisement hop managed other lifetime reachable retrans =>
      ndp.fixed.Advertisement.bytes
      { kind := ndp.kind.ROUTER_ADVERTISEMENT, code := 0#u8,
        checksum := core.num.U16.to_be_bytes checksum, hop_limit := hop,
        flags := raFlags managed other, lifetime := core.num.U16.to_be_bytes lifetime,
        reachable := core.num.U32.to_be_bytes reachable,
        retrans := core.num.U32.to_be_bytes retrans }
  | .NeighborSolicitation target => ndp.fixed.Neighbor.bytes
      { kind := ndp.kind.NEIGHBOR_SOLICITATION, code := 0#u8,
        checksum := core.num.U16.to_be_bytes checksum,
        flags := core.num.U32.to_be_bytes 0#u32, target := core.num.U128.to_be_bytes target }
  | .NeighborAdvertisement router solicited overrides target => ndp.fixed.Neighbor.bytes
      { kind := ndp.kind.NEIGHBOR_ADVERTISEMENT, code := 0#u8,
        checksum := core.num.U16.to_be_bytes checksum,
        flags := core.num.U32.to_be_bytes (naFlags router solicited overrides),
        target := core.num.U128.to_be_bytes target }
  | .Redirect target destination => ndp.fixed.Redirect.bytes
      { kind := ndp.kind.REDIRECT, code := 0#u8,
        checksum := core.num.U16.to_be_bytes checksum,
        reserved := core.num.U32.to_be_bytes 0#u32,
        target := core.num.U128.to_be_bytes target,
        destination := core.num.U128.to_be_bytes destination }

/-- The fixed header's size for each message. -/
def wireLen : ndp.Header → Usize
  | .RouterSolicitation => 8#usize
  | .RouterAdvertisement .. => 16#usize
  | .NeighborSolicitation .. => 24#usize
  | .NeighborAdvertisement .. => 24#usize
  | .Redirect .. => 40#usize

theorem wireOf_length (checksum : Std.U16) (header : ndp.Header) :
    (wireOf checksum header).length = (wireLen header).val := by
  cases header <;> simp [wireOf, wireLen]

/-- `emit` writes the header's octets at the start of the room and gives
their count, or refuses a shorter room with `Length` and leaves it as it
was. -/
theorem emit_spec (header : ndp.Header) (checksum : Std.U16) (room : Slice U8) :
    ∃ room', ndp.fixed.emit header checksum room =
      ok (if room.length < (wireLen header).val then .Err .Length else .Ok (wireLen header),
        room') ∧
      (if room.length < (wireLen header).val then room' = room
       else room'.val = wireOf checksum header ++ room.val.drop (wireLen header).val) := by
  cases header with
  | RouterSolicitation =>
    obtain ⟨⟨r, d⟩, hw, hp⟩ := Library.ok_of_spec (ndp.fixed.Solicitation.write_to_prefix_spec
      { kind := ndp.kind.ROUTER_SOLICITATION, code := 0#u8,
        checksum := core.num.U16.to_be_bytes checksum,
        reserved := core.num.U32.to_be_bytes 0#u32 } room)
    refine ⟨d, ?_, ?_⟩ <;>
      by_cases hl : room.length < 8 <;> simp only [hl, ↓reduceIte] at hp <;>
      obtain ⟨rfl, hd⟩ := hp <;>
      simp [ndp.fixed.emit, Pz.u16_new, Pz.u32_new, hw, ndp.fixed.written, wireLen, wireOf, hl, hd]
  | RouterAdvertisement hop managed other lifetime reachable retrans =>
    obtain ⟨⟨r, d⟩, hw, hp⟩ := Library.ok_of_spec (ndp.fixed.Advertisement.write_to_prefix_spec
      { kind := ndp.kind.ROUTER_ADVERTISEMENT, code := 0#u8,
        checksum := core.num.U16.to_be_bytes checksum, hop_limit := hop,
        flags := raFlags managed other, lifetime := core.num.U16.to_be_bytes lifetime,
        reachable := core.num.U32.to_be_bytes reachable,
        retrans := core.num.U32.to_be_bytes retrans } room)
    have he : ndp.fixed.emit (.RouterAdvertisement hop managed other lifetime reachable retrans)
        checksum room = (do
          let (r, room1) ← ndp.fixed.Advertisement.Insts.Fictionet_pzIntoBytesArrayU816.write_to_prefix
            { kind := ndp.kind.ROUTER_ADVERTISEMENT, code := 0#u8,
              checksum := core.num.U16.to_be_bytes checksum, hop_limit := hop,
              flags := raFlags managed other, lifetime := core.num.U16.to_be_bytes lifetime,
              reachable := core.num.U32.to_be_bytes reachable,
              retrans := core.num.U32.to_be_bytes retrans } room
          let r1 ← ndp.fixed.written r 16#usize
          ok (r1, room1)) := by
      simp only [ndp.fixed.emit, Pz.u16_new, Pz.u32_new, bind_ok]
      exact ra_flags_continuation managed other (fun flags => do
        let (r, room1) ← ndp.fixed.Advertisement.Insts.Fictionet_pzIntoBytesArrayU816.write_to_prefix
          { kind := ndp.kind.ROUTER_ADVERTISEMENT, code := 0#u8,
            checksum := core.num.U16.to_be_bytes checksum, hop_limit := hop,
            flags := flags, lifetime := core.num.U16.to_be_bytes lifetime,
            reachable := core.num.U32.to_be_bytes reachable,
            retrans := core.num.U32.to_be_bytes retrans } room
        let r1 ← ndp.fixed.written r 16#usize
        ok (r1, room1))
    refine ⟨d, ?_, ?_⟩ <;>
      by_cases hl : room.length < 16 <;> simp only [hl, ↓reduceIte] at hp <;>
      obtain ⟨rfl, hd⟩ := hp <;>
      simp [he, hw, ndp.fixed.written, wireLen, wireOf, hl, hd]
  | NeighborSolicitation target =>
    obtain ⟨⟨r, d⟩, hw, hp⟩ := Library.ok_of_spec (ndp.fixed.Neighbor.write_to_prefix_spec
      { kind := ndp.kind.NEIGHBOR_SOLICITATION, code := 0#u8,
        checksum := core.num.U16.to_be_bytes checksum,
        flags := core.num.U32.to_be_bytes 0#u32, target := core.num.U128.to_be_bytes target } room)
    refine ⟨d, ?_, ?_⟩ <;>
      by_cases hl : room.length < 24 <;> simp only [hl, ↓reduceIte] at hp <;>
      obtain ⟨rfl, hd⟩ := hp <;>
      simp [ndp.fixed.emit, Pz.u16_new, Pz.u32_new, lift, hw, ndp.fixed.written, wireLen, wireOf,
        hl, hd]
  | NeighborAdvertisement router solicited overrides target =>
    obtain ⟨⟨r, d⟩, hw, hp⟩ := Library.ok_of_spec (ndp.fixed.Neighbor.write_to_prefix_spec
      { kind := ndp.kind.NEIGHBOR_ADVERTISEMENT, code := 0#u8,
        checksum := core.num.U16.to_be_bytes checksum,
        flags := core.num.U32.to_be_bytes (naFlags router solicited overrides),
        target := core.num.U128.to_be_bytes target } room)
    have he : ndp.fixed.emit (.NeighborAdvertisement router solicited overrides target)
        checksum room = (do
          let (r, room1) ← ndp.fixed.Neighbor.Insts.Fictionet_pzIntoBytesArrayU824.write_to_prefix
            { kind := ndp.kind.NEIGHBOR_ADVERTISEMENT, code := 0#u8,
              checksum := core.num.U16.to_be_bytes checksum,
              flags := core.num.U32.to_be_bytes (naFlags router solicited overrides),
              target := core.num.U128.to_be_bytes target } room
          let r1 ← ndp.fixed.written r 24#usize
          ok (r1, room1)) := by
      simp only [ndp.fixed.emit, Pz.u16_new, bind_ok]
      rw [na_flags_continuation router solicited overrides (fun flags => do
        let u ← fictionet_pz.byteorder.U32.new flags
        let a ← lift (core.num.U128.to_be_bytes target)
        let (r, room1) ← ndp.fixed.Neighbor.Insts.Fictionet_pzIntoBytesArrayU824.write_to_prefix
          { kind := ndp.kind.NEIGHBOR_ADVERTISEMENT, code := 0#u8,
            checksum := core.num.U16.to_be_bytes checksum, flags := u, target := a } room
        let r1 ← ndp.fixed.written r 24#usize
        ok (r1, room1))]
      simp [Pz.u32_new, lift]
    refine ⟨d, ?_, ?_⟩ <;>
      by_cases hl : room.length < 24 <;> simp only [hl, ↓reduceIte] at hp <;>
      obtain ⟨rfl, hd⟩ := hp <;>
      simp [he, hw, ndp.fixed.written, wireLen, wireOf, hl, hd]
  | Redirect target destination =>
    obtain ⟨⟨r, d⟩, hw, hp⟩ := Library.ok_of_spec (ndp.fixed.Redirect.write_to_prefix_spec
      { kind := ndp.kind.REDIRECT, code := 0#u8,
        checksum := core.num.U16.to_be_bytes checksum,
        reserved := core.num.U32.to_be_bytes 0#u32,
        target := core.num.U128.to_be_bytes target,
        destination := core.num.U128.to_be_bytes destination } room)
    refine ⟨d, ?_, ?_⟩ <;>
      by_cases hl : room.length < 40 <;> simp only [hl, ↓reduceIte] at hp <;>
      obtain ⟨rfl, hd⟩ := hp <;>
      simp [ndp.fixed.emit, Pz.u16_new, Pz.u32_new, lift, hw, ndp.fixed.written, fixed_max,
        wireLen, wireOf, hl, hd]

#print axioms emit_spec

end LinkNdFixed
