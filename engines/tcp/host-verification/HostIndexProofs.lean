module

public import HostIndex
import all Init.Data.Nat.Power2.Basic
import all Aeneas.Std.Array.Core
import all Aeneas.Std.Array.Array
import all Aeneas.Std.Scalar.Core
import all FictionetEngineTcp.Groups.host_index_hash_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

set_option backward.isDefEq.respectTransparency false

namespace TcpHostProofs

open TableProofs (ok_of_spec)

theorem array_read {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by simpa using hi)) := by
  have hl : i.val < a.val.length := by simpa using hi
  simp [Array.index_usize, List.getElem?_eq_getElem hl]

theorem array_write {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (hi : i.val < n.val) : Array.update a i x = ok (a.set i x) := by
  have hl : i.val < a.val.length := by simpa using hi
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hl]

/-- All accesses in a SipHash round are inside its four words. -/
theorem hash_round_total (v : Array U64 4#usize) :
    ∃ v', host.index.round v = ok v' := by
  unfold host.index.round
  simp only [array_read (n := 4#usize) _ 0#usize (by simp),
    array_read (n := 4#usize) _ 1#usize (by simp),
    array_read (n := 4#usize) _ 2#usize (by simp),
    array_read (n := 4#usize) _ 3#usize (by simp),
    array_write (n := 4#usize) _ 0#usize _ (by simp),
    array_write (n := 4#usize) _ 1#usize _ (by simp),
    array_write (n := 4#usize) _ 2#usize _ (by simp),
    array_write (n := 4#usize) _ 3#usize _ (by simp), lift, bind_ok]
  exact ⟨_, rfl⟩

/-- The message loop terminates after its remaining words. -/
theorem hash_loop_total (message : Array U64 5#usize) :
    ∀ (left : Nat) (v : Array U64 4#usize) (word : Usize),
      word.val + left = 5 → ∃ v', host.index.hash_loop message v word = ok v' := by
  intro left
  induction left with
  | zero =>
    intro v word hw
    have hn : ¬ word < 5#usize := by rw [UScalar.lt_equiv]; simp; omega
    refine ⟨v, ?_⟩
    rw [host.index.hash_loop.eq_def]
    simp [hn]
  | succ left ih =>
    intro v word hw
    have hy : word < 5#usize := by rw [UScalar.lt_equiv]; simp; omega
    have hb : word.val < (5#usize).val := by simp; omega
    obtain ⟨word', he, hv⟩ := ok_of_spec (Usize.add_spec (x := word) (y := 1#usize)
      (by scalar_tac))
    have hm : word.val < message.val.length := by simpa using hb
    let v₁ := v.set 3#usize (v.val[3] ^^^ message.val[word.val])
    obtain ⟨v₂, hr⟩ := hash_round_total v₁
    let v₃ := v₂.set 0#usize (v₂.val[0] ^^^ message.val[word.val])
    obtain ⟨v', ht⟩ := ih v₃ word' (by simp at hv; omega)
    refine ⟨v', ?_⟩
    rw [host.index.hash_loop.eq_def]
    simp only [hy, ↓reduceIte, array_read _ _ hb,
      array_read (n := 4#usize) _ 3#usize (by simp),
      array_read (n := 4#usize) _ 0#usize (by simp),
      array_write (n := 4#usize) _ 3#usize _ (by simp),
      array_write (n := 4#usize) _ 0#usize _ (by simp), lift, bind_ok]
    change (do let v₂ ← host.index.round v₁
               let word' ← word + 1#usize
               host.index.hash_loop message
                 (v₂.set 0#usize (v₂.val[0] ^^^ message.val[word.val])) word') = ok v'
    rw [hr, bind_ok, he, bind_ok]
    exact ht

theorem shift_left_total {ty : UScalarTy} (x : UScalar ty) (n : I32)
    (hn : 0 ≤ n.val ∧ n.val < ty.numBits) :
    x <<< n = ok ⟨x.bv.shiftLeft n.toNat⟩ := by
  change UScalar.shiftLeft_IScalar x n = _
  have hb : n.toNat < ty.numBits := by scalar_tac
  simp only [UScalar.shiftLeft_IScalar, hn.1, ↓reduceIte, UScalar.shiftLeft, hb]

theorem hash_words_total (a : net.header.Address) :
    ∃ words, host.index.words a = ok words := by
  cases a with
  | V4 a => simp only [host.index.words, lift, bind_ok]; exact ⟨_, rfl⟩
  | V6 a =>
    simp only [host.index.words]
    obtain ⟨v, hs, _⟩ := ok_of_spec (U128.ShiftRight_IScalar_spec a 64#i32 (by decide) (by decide))
    simp only [hs, bind_ok, lift]
    exact ⟨_, rfl⟩

/-- Hash values are unrestricted; only successful evaluation is needed. -/
theorem hash_total (k0 k1 : U64) (p : host.SocketPair) :
    ∃ value, host.index.hash k0 k1 p = ok value := by
  obtain ⟨⟨lh, ll, lf⟩, hl⟩ := hash_words_total p.local.address
  obtain ⟨⟨rh, rl, rf⟩, hr⟩ := hash_words_total p.remote.address
  have s16 (x : U64) : x <<< 16#i32 = ok ⟨x.bv.shiftLeft 16⟩ :=
    shift_left_total x 16#i32 (by decide)
  have s32 (x : U64) : x <<< 32#i32 = ok ⟨x.bv.shiftLeft 32⟩ :=
    shift_left_total x 32#i32 (by decide)
  have s33 (x : U64) : x <<< 33#i32 = ok ⟨x.bv.shiftLeft 33⟩ :=
    shift_left_total x 33#i32 (by decide)
  have s56 (x : U64) : x <<< 56#i32 = ok ⟨x.bv.shiftLeft 56⟩ :=
    shift_left_total x 56#i32 (by decide)
  let first := core.convert.num.FromU64U16.from p.local.port |||
    (⟨(core.convert.num.FromU64U16.from p.remote.port).bv.shiftLeft 16⟩ : U64) |||
    (⟨lf.bv.shiftLeft 32⟩ : U64) ||| (⟨rf.bv.shiftLeft 33⟩ : U64)
  let message := Array.make 5#usize [first, lh, ll, rh, rl]
  let initial := Array.make 4#usize [k0 ^^^ 8317987319222330741#u64,
    k1 ^^^ 7237128888997146477#u64, k0 ^^^ 7816392313619706465#u64,
    k1 ^^^ 8387220255154660723#u64]
  let last : U64 := ⟨(40#u64).bv.shiftLeft 56⟩
  obtain ⟨v, hv⟩ := hash_loop_total message 5 initial 0#usize (by simp)
  simp only [host.index.hash, hl, hr, lift, bind_ok, s16, s32, s33, s56, Aeneas.Std.uncurry]
  rw [hv, bind_ok]
  simp only [array_read (n := 4#usize) _ 3#usize (by simp),
    array_write (n := 4#usize) _ 3#usize _ (by simp), bind_ok]
  obtain ⟨v₂, h₂⟩ := hash_round_total (v.set 3#usize (v.val[(3#usize).val] ^^^ last))
  rw [h₂, bind_ok]
  simp only [array_read (n := 4#usize) _ 0#usize (by simp),
    array_read (n := 4#usize) _ 2#usize (by simp),
    array_write (n := 4#usize) _ 0#usize _ (by simp),
    array_write (n := 4#usize) _ 2#usize _ (by simp), bind_ok]
  let v₃ := v₂.set 0#usize (v₂.val[(0#usize).val] ^^^ last)
  obtain ⟨v₅, h₅⟩ := hash_round_total (v₃.set 2#usize (v₃.val[(2#usize).val] ^^^ 255#u64))
  rw [h₅, bind_ok]
  obtain ⟨v₆, h₆⟩ := hash_round_total v₅
  rw [h₆, bind_ok]
  obtain ⟨v₇, h₇⟩ := hash_round_total v₆
  rw [h₇, bind_ok]
  simp only [array_read (n := 4#usize) _ 1#usize (by simp), bind_ok]
  exact ⟨_, rfl⟩

/-- The hash is used only as an arbitrary, total function of its inputs. -/
noncomputable def hashValue (k0 k1 : U64) (p : host.SocketPair) : U64 :=
  Classical.choose (hash_total k0 k1 p)

theorem hashValue_spec (k0 k1 : U64) (p : host.SocketPair) :
    host.index.hash k0 k1 p = ok (hashValue k0 k1 p) :=
  Classical.choose_spec (hash_total k0 k1 p)

/-- Forward cyclic distance in the slot array. -/
def probeDistance (n start stop : Nat) : Nat :=
  if start ≤ stop then stop - start else n + stop - start

theorem probeDistance_lt {n start stop : Nat} (hs : start < n) (ht : stop < n) :
    probeDistance n start stop < n := by
  unfold probeDistance
  split <;> omega

@[simp] theorem probeDistance_self (n start : Nat) : probeDistance n start start = 0 := by
  simp [probeDistance]

theorem probeDistance_eq_zero {n start stop : Nat} (hs : start < n) (_ht : stop < n) :
    probeDistance n start stop = 0 ↔ start = stop := by
  unfold probeDistance
  split <;> omega

/-- Starting one slot later removes one remaining step, except at the home. -/
theorem probeDistance_step {n start stop : Nat} (hs : start < n) (ht : stop < n)
    (hne : start ≠ stop) :
    probeDistance n ((start + 1) % n) stop + 1 = probeDistance n start stop := by
  have hp : 0 < n := by omega
  have hw : (start + 1) % n = if start + 1 = n then 0 else start + 1 := by
    split
    · simp_all
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hw]
  unfold probeDistance
  split <;> split <;> split <;> omega

theorem probePath_step {n start stop i : Nat} (hs : start < n) (ht : stop < n)
    (hi : i < n) (hne : start ≠ stop)
    (hp : probeDistance n ((start + 1) % n) i <
      probeDistance n ((start + 1) % n) stop) :
    probeDistance n start i < probeDistance n start stop := by
  have hw : (start + 1) % n = if start + 1 = n then 0 else start + 1 := by
    split
    · simp_all
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hw] at hp
  unfold probeDistance at hp ⊢
  split at hp <;> split at hp <;> split at hp <;>
    split <;> split <;> omega

/-- The entries held by the slots, in physical slot order. -/
def held {H : Usize} (s : host.index.Hashed H) : Map := s.slots.val.filterMap id

/-- The home slot under this index's fixed key. -/
noncomputable def homeSlot {H : Usize} (s : host.index.Hashed H)
    (p : host.SocketPair) : Nat :=
  (UScalar.cast .Usize (hashValue s.k0 s.k1 p)).val % H.val

/-- Every slot before a held entry on its probe path is held. -/
def ProbeInvariant {H : Usize} (s : host.index.Hashed H) : Prop :=
  ∀ (j : Nat) (hj : j < H.val) (p : host.SocketPair) (r : Usize),
    (s.slots.val[j]'(by simpa using hj)) = some (p, r) →
    ∀ (i : Nat) (hi : i < H.val),
      probeDistance H.val (homeSlot s p) i < probeDistance H.val (homeSlot s p) j →
      (s.slots.val[i]'(by simpa using hi)) ≠ none

/-- Physical entries represent the map without prescribing their positions.
The key belongs to the index and is preserved by its operations. -/
structure HashedRel (H : Usize) (s : host.index.Hashed H) (m : Map) : Prop where
  entries : (held s).Perm m
  distinct : m.pairs.Nodup
  capacity : m.length ≤ H.val / 2
  probing : ProbeInvariant s

theorem slot_mask (H : Usize) (pow : ∃ k, H.val = 2 ^ k) :
    ∃ mask, H - 1#usize = ok mask ∧
      ∀ x : Usize, (x &&& mask).val = x.val % H.val := by
  have hp : 0 < H.val := Nat.pos_of_isPowerOfTwo (by simpa only [Nat.isPowerOfTwo] using pow)
  obtain ⟨mask, hm, hv⟩ := ok_of_spec (Usize.sub_spec (x := H) (y := 1#usize)
    (by simp; omega))
  refine ⟨mask, hm, ?_⟩
  intro x
  obtain ⟨k, hk⟩ := pow
  simp only [UScalar.val_and, hv]
  simp [hk, Nat.and_two_pow_sub_one_eq_mod]

theorem home_slot_spec {H : Usize} (pow : ∃ k, H.val = 2 ^ k)
    (s : host.index.Hashed H) (p : host.SocketPair) :
    ∃ pos, host.index.Hashed.home s p = ok pos ∧
      pos.val = homeSlot s p ∧ pos.val < H.val := by
  obtain ⟨mask, hm, hv⟩ := slot_mask H pow
  refine ⟨UScalar.cast .Usize (hashValue s.k0 s.k1 p) &&& mask, ?_, ?_, ?_⟩
  · simp only [host.index.Hashed.home, hashValue_spec, hm, lift, bind_ok]
  · exact hv _
  · rw [hv]
    exact Nat.mod_lt _ (Nat.pos_of_isPowerOfTwo (by simpa only [Nat.isPowerOfTwo] using pow))

theorem after_slot_spec (H : Usize) (pow : ∃ k, H.val = 2 ^ k)
    (pos : Usize) (ha : pos.val < H.val) :
    ∃ next, host.index.Hashed.after H pos = ok next ∧
      next.val = (pos.val + 1) % H.val ∧ next.val < H.val := by
  obtain ⟨mask, hm, hv⟩ := slot_mask H pow
  obtain ⟨next, hn, hnv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
    (by scalar_tac))
  refine ⟨next &&& mask, ?_, ?_, ?_⟩
  · simp [host.index.Hashed.after, hn, hm]
  · simp [hv, hnv]
  · rw [hv]
    exact Nat.mod_lt _ (Nat.pos_of_isPowerOfTwo (by simpa only [Nat.isPowerOfTwo] using pow))

theorem hashed_empty (H : Usize) (pow : ∃ k, H.val = 2 ^ k)
    (rows : Usize) (k0 k1 : U64) (hr : rows.val ≤ H.val / 2) :
    ∃ s, host.index.Hashed.empty H rows k0 k1 = ok (some s) ∧ HashedRel H s [] := by
  obtain ⟨half, hd, hv⟩ := ok_of_spec (Usize.div_spec (x := H) (y := 2#usize) (by simp))
  have hn : ¬ half < rows := by rw [UScalar.lt_equiv]; simp at hv; omega
  let s : host.index.Hashed H := ⟨k0, k1, Array.repeat H none⟩
  refine ⟨s, ?_, ?_⟩
  · simp [host.index.Hashed.empty, core.num.Usize.is_power_of_two,
      UScalar.is_power_of_two, show H.val.isPowerOfTwo by simpa only [Nat.isPowerOfTwo] using pow,
      hd, show ¬ half.val < rows.val by simpa only [UScalar.lt_equiv] using hn, s]
  · constructor
    · simp [held, s, Array.repeat]
    · simp [Map.pairs]
    · simp
    · intro j hj p r he
      simp [s, Array.repeat] at he

/-- A search either returns a slot holding the pair, or establishes absence. -/
def SearchResult {H : Usize} (s : host.index.Hashed H) (p : host.SocketPair) :
    Option Usize → Prop
  | none => ∀ (j : Nat) (hj : j < H.val) (r : Usize),
      (s.slots.val[j]'(by simpa using hj)) ≠ some (p, r)
  | some pos => ∃ hp : pos.val < H.val, ∃ r,
      s.slots.val[pos.val]'(by simpa using hp) = some (p, r)

/-- Every possible match lies on the remaining occupied probe path. -/
def SearchPath {H : Usize} (s : host.index.Hashed H) (p : host.SocketPair)
    (pos : Usize) (left : Nat) : Prop :=
  ∀ (j : Nat) (hj : j < H.val) (r : Usize),
    (s.slots.val[j]'(by simpa using hj)) = some (p, r) →
      probeDistance H.val pos.val j < left ∧
      ∀ (i : Nat) (hi : i < H.val),
        probeDistance H.val pos.val i < probeDistance H.val pos.val j →
        (s.slots.val[i]'(by simpa using hi)) ≠ none

theorem slot_search_loop {H : Usize} (pow : ∃ k, H.val = 2 ^ k)
    (s : host.index.Hashed H) (p : host.SocketPair) :
    ∀ (left : Nat) (pos tries : Usize), pos.val < H.val →
      tries.val + left = H.val → SearchPath s p pos left →
      ∃ found, host.index.Hashed.slot_of_loop s p pos tries = ok found ∧
        SearchResult s p found := by
  intro left
  induction left with
  | zero =>
    intro pos tries hp ht path
    have hn : ¬ tries < H := by rw [UScalar.lt_equiv]; omega
    refine ⟨none, ?_, ?_⟩
    · rw [host.index.Hashed.slot_of_loop.eq_def]
      simp [hn]
    · intro j hj r he
      have := (path j hj r he).1
      omega
  | succ left ih =>
    intro pos tries hp ht path
    have hy : tries < H := by rw [UScalar.lt_equiv]; omega
    have hl : pos.val < s.slots.val.length := by simpa using hp
    cases he : s.slots.val[pos.val] with
    | none =>
      refine ⟨none, ?_, ?_⟩
      · rw [host.index.Hashed.slot_of_loop.eq_def]
        simp only [hy, ↓reduceIte, array_read _ _ hp, he, bind_ok]
      · intro j hj r hjr
        obtain ⟨_, path'⟩ := path j hj r hjr
        by_cases eq : pos.val = j
        · subst j
          rw [he] at hjr
          cases hjr
        · exact path' pos.val hp (by
            have hd := probeDistance_eq_zero hp hj
            have hd' : probeDistance H.val pos.val j ≠ 0 := by
              intro hz; exact eq (hd.mp hz)
            simp only [probeDistance_self]; omega) he
    | some entry =>
      obtain ⟨key, row⟩ := entry
      by_cases eq : key = p
      · subst key
        refine ⟨some pos, ?_, hp, row, he⟩
        rw [host.index.Hashed.slot_of_loop.eq_def]
        simp only [hy, ↓reduceIte, array_read _ _ hp, he, bind_ok,
          Aeneas.Std.uncurry, socket_pair_same_spec, decide_true]
      · obtain ⟨next, hn, hnv, hnb⟩ := after_slot_spec H pow pos hp
        obtain ⟨tries', htr, htv⟩ := ok_of_spec (Usize.add_spec
          (x := tries) (y := 1#usize) (by scalar_tac))
        have nextPath : SearchPath s p next left := by
          intro j hj r hjr
          have hne : pos.val ≠ j := by
            intro hjp
            subst j
            rw [he] at hjr
            exact eq (congrArg Prod.fst (Option.some.inj hjr))
          obtain ⟨hd, paths⟩ := path j hj r hjr
          have step := probeDistance_step hp hj hne
          refine ⟨by rw [hnv]; omega, ?_⟩
          intro i hi hpath
          apply paths i hi
          apply probePath_step hp hj hi hne
          simpa only [hnv] using hpath
        obtain ⟨found, hf, hs⟩ := ih next tries' hnb (by simp at htv; omega) nextPath
        refine ⟨found, ?_, hs⟩
        rw [host.index.Hashed.slot_of_loop.eq_def]
        simp only [hy, ↓reduceIte, array_read _ _ hp, he, bind_ok,
          Aeneas.Std.uncurry, socket_pair_same_spec, eq, decide_false, Bool.false_eq_true, hn, htr]
        exact hf

#print axioms hash_total
#print axioms hashed_empty

end TcpHostProofs
