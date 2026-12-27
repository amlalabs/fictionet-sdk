import FictionetProtoDhcp
import CodecMeaning.Pull
import Proofs

/-! # The scan of one option area

`crates/protocols/dhcp/src/dhcp.rs` scans an option area with `Area`, a
`Bytewise` parser driven by the shared `pull`. Its byte transition takes a
code, a length, then the value octets (RFC 2132 §2); pads and 'end' are one
octet. `run` takes a run of pads with the codec's block scan `leading`, then
up to eight options, each value in one step.

This file gives one theorem per translated function, the pure transition
each one computes (`codeM`, `lengthM`, `valueM`, `byteM`), and
`area_lawful`: on every state the code reaches (`Inv`), `full` and `byte`
are those transitions and `run` takes bytes exactly as `byte` would one at
a time. `scan_spec` then says what the translated `scan` returns: the state
`feed` reaches over the area's bytes. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_dhcp CodecInputProofs CodecMeaning

namespace DhcpArea


/-! ## Numbers -/

/-- The octet holding `n` modulo 256. -/
def U8n (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩

/-- The `usize` holding `n` modulo the word size. -/
def Usn (n : Nat) : Usize := ⟨BitVec.ofNat _ n⟩

theorem U8n_val (n : Nat) : (U8n n).val = n % 256 := by
  show (BitVec.ofNat 8 n).toNat = _
  simp

theorem Usn_val (n : Nat) : (Usn n).val = n % 2 ^ System.Platform.numBits := by
  show (BitVec.ofNat _ n).toNat = _
  simp

theorem usize_big : 2 ^ 16 ≤ 2 ^ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem Usn_val_lt (n : Nat) (h : n < 2 ^ 16) : (Usn n).val = n := by
  rw [Usn_val]
  exact Nat.mod_eq_of_lt (by have := usize_big; omega)

theorem usize_lt (x : Usize) : x.val < 2 ^ System.Platform.numBits := x.hmax

theorem u8_lt (b : U8) : b.val < 256 := by
  have := b.hmax
  simpa [UScalarTy.numBits] using this

theorem cast_val (b : U8) : (UScalar.cast .Usize b : Usize).val = b.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := usize_big; have := u8_lt b; simp [UScalarTy.numBits]; omega)

theorem cast_u8 (n : Usize) (h : n.val < 256) : (UScalar.cast .U8 n : U8).val = n.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

theorem u8_eq_iff (a b : U8) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

/-! ## Joined values -/

/-- `n` more octets of a joined value, the first of them `first`: the length
counts up to 2, and the first octet is kept once there is one. -/
def addJ (j : dhcp.Joined) (first : U8) (n : Nat) : dhcp.Joined :=
  { seen := j.seen
    first := if j.len = 0#u8 then first else j.first
    len := U8n (min (j.len.val + n) 2) }

theorem joined_ext (a b : dhcp.Joined) (h1 : a.seen = b.seen) (h2 : a.first = b.first)
    (h3 : a.len.val = b.len.val) : a = b := by
  obtain ⟨_, _, al⟩ := a
  obtain ⟨_, _, bl⟩ := b
  simp only at h1 h2 h3
  subst h1 h2
  rw [UScalar.eq_of_val_eq h3]

theorem addJ_len (j : dhcp.Joined) (first : U8) (n : Nat) :
    (addJ j first n).len.val = min (j.len.val + n) 2 := by
  simp only [addJ, U8n_val]
  omega

/-- The value `Joined::add` builds, whichever way it found the length. -/
theorem add_result (j : dhcp.Joined) (first : U8) (n : Nat) (len : U8)
    (hlen : len.val = min (j.len.val + n) 2) :
    (if j.len = 0#u8 then ok ({ seen := j.seen, first := first, len := len } : dhcp.Joined)
      else ok { seen := j.seen, first := j.first, len := len }) =
      (ok (addJ j first n) : Result dhcp.Joined) := by
  split
  · rename_i hz
    congr 1
    apply joined_ext
    · rfl
    · simp [addJ, hz]
    · rw [addJ_len]; exact hlen
  · rename_i hz
    congr 1
    apply joined_ext
    · rfl
    · simp [addJ, hz]
    · rw [addJ_len]; exact hlen

theorem add_spec (j : dhcp.Joined) (first : U8) (n : Usize) (hn : n.val ≤ 255) :
    dhcp.Joined.add j first n = ok (addJ j first n.val) := by
  have hl := u8_lt j.len
  unfold dhcp.Joined.add
  by_cases h2 : n ≥ 2#usize
  · have hv : 2 ≤ n.val := by scalar_tac
    simp only [h2, ↓reduceIte, bind_ok]
    exact add_result j first n.val 2#u8 (by simp; omega)
  · have hv : n.val < 2 := by scalar_tac
    simp only [h2, ↓reduceIte]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := UScalar.cast .Usize j.len) (y := n)
        (by rw [cast_val]; have := usize_big; scalar_tac))
    rw [cast_val] at hi1v
    simp only [lift, bind_ok, hi1]
    by_cases h3 : i1 ≥ 2#usize
    · have : 2 ≤ j.len.val + n.val := by scalar_tac
      simp only [h3, ↓reduceIte, bind_ok]
      exact add_result j first n.val 2#u8 (by simp; omega)
    · have hlt : j.len.val + n.val < 2 := by scalar_tac
      have hcn := cast_u8 n (by omega)
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
        (U8.add_spec (x := j.len) (y := UScalar.cast .U8 n) (by rw [hcn]; scalar_tac))
      rw [hcn] at hi3v
      simp only [h3, ↓reduceIte, hi3, bind_ok]
      exact add_result j first n.val i3 (by omega)

#print axioms add_spec

/-- Adding octets in two pieces adds them at once. -/
theorem addJ_addJ (j : dhcp.Joined) (a b : U8) (n m : Nat) (hn : 1 ≤ n) :
    addJ (addJ j a n) b m = addJ j a (n + m) := by
  have hl := u8_lt j.len
  have hne : (addJ j a n).len ≠ 0#u8 := by
    intro h
    have := congrArg UScalar.val h
    rw [addJ_len] at this
    simp at this
    omega
  apply joined_ext
  · rfl
  · show (if (addJ j a n).len = 0#u8 then b else (addJ j a n).first) =
      (if j.len = 0#u8 then a else j.first)
    simp only [hne, ↓reduceIte]
    rfl
  · simp only [addJ_len]
    omega

theorem then_spec (a b : dhcp.Joined) (hb : b.len.val ≤ 255) :
    dhcp.Joined.then a b =
      ok (if b.len = 0#u8 then { a with seen := a.seen || b.seen }
        else { addJ a b.first b.len.val with seen := a.seen || b.seen }) := by
  unfold dhcp.Joined.then
  by_cases hz : b.len = 0#u8
  · simp [hz]
  · have hle : (UScalar.cast .Usize b.len : Usize).val ≤ 255 := by rw [cast_val]; exact hb
    simp only [hz, ↓reduceIte, lift, bind_ok, add_spec _ _ _ hle, cast_val]

theorem octet_spec (j : dhcp.Joined) :
    dhcp.Joined.octet j = ok (if j.len = 1#u8 then some j.first else none) := by
  unfold dhcp.Joined.octet
  split <;> rfl

/-! ## The transitions -/

/-- A code octet: a pad changes nothing, 'end' ends the area, any other
code waits for its length; 52 and 53 are marked seen. -/
def codeM (s : dhcp.Area) (b : U8) : dhcp.Area :=
  if b = 0#u8 then s
  else if b = 255#u8 then { s with phase := .Ended }
  else
    { s with
      phase := .Length
      code := b
      overload := if b = 52#u8 then { s.overload with seen := true } else s.overload
      kind := if b = 53#u8 then { s.kind with seen := true } else s.kind }

theorem code_spec (s : dhcp.Area) (b : U8) : dhcp.Area.impl.code s b = ok (codeM s b) := by
  unfold dhcp.Area.impl.code codeM
  by_cases h0 : b = 0#u8
  · simp [h0]
  · by_cases h1 : b = 255#u8
    · simp [h1]
    · by_cases h2 : b = 52#u8
      · subst h2
        simp
      · by_cases h3 : b = 53#u8
        · subst h3
          simp
        · simp [h0, h1, h2, h3]

/-- A length octet: the value's octet count; a value of none goes straight
back to a code. -/
def lengthM (s : dhcp.Area) (b : U8) : dhcp.Area :=
  { s with
    left := UScalar.cast .Usize b
    phase := if b = 0#u8 then .Code else .Value }

theorem length_spec (s : dhcp.Area) (b : U8) : dhcp.Area.length s b = ok (lengthM s b) := by
  unfold dhcp.Area.length lengthM
  by_cases h0 : b = 0#u8 <;> simp [h0, lift]

/-- `n` value octets, the first `first`: options 52 and 53 add them to their
joined values; the value ends when none is left. -/
def valueM (s : dhcp.Area) (first : U8) (n : Nat) : dhcp.Area :=
  let s' := { s with
    overload := if s.code = 52#u8 then addJ s.overload first n else s.overload
    kind := if s.code = 53#u8 then addJ s.kind first n else s.kind }
  if s.left.val ≤ n then { s' with phase := .Code, left := 0#usize }
  else { s' with left := Usn (s.left.val - n) }

theorem value_spec (s : dhcp.Area) (first : U8) (n : Usize) (hn : n.val ≤ 255) :
    dhcp.Area.value s first n = ok (valueM s first n.val) := by
  unfold dhcp.Area.value valueM
  have h52 : (if s.code = 52#u8 then dhcp.Joined.add s.overload first n else ok s.overload) =
      ok (if s.code = 52#u8 then addJ s.overload first n.val else s.overload) := by
    split <;> simp [add_spec _ _ _ hn]
  have h53 : (if s.code = 53#u8 then dhcp.Joined.add s.kind first n else ok s.kind) =
      ok (if s.code = 53#u8 then addJ s.kind first n.val else s.kind) := by
    split <;> simp [add_spec _ _ _ hn]
  rw [h52, bind_ok, h53, bind_ok]
  by_cases hl : n ≥ s.left
  · have : s.left.val ≤ n.val := by scalar_tac
    simp [hl, this]
  · have hlt : ¬ s.left.val ≤ n.val := by scalar_tac
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.sub_spec (x := s.left) (y := n) (by scalar_tac))
    have he : i = Usn (s.left.val - n.val) := by
      apply UScalar.eq_of_val_eq
      rw [hiv.1, Usn_val, Nat.mod_eq_of_lt (by have := usize_lt s.left; omega)]
    simp [hl, hlt, hi, he]

/-- The byte transition. -/
def byteM (s : dhcp.Area) (b : U8) : dhcp.Area :=
  match s.phase with
  | .Code => codeM s b
  | .Length => lengthM s b
  | .Value => valueM s b 1
  | .Ended => s

/-- The area has ended. -/
def fullM (s : dhcp.Area) : Bool :=
  match s.phase with
  | .Ended => true
  | _ => false

theorem full_spec (s : dhcp.Area) :
    dhcp.Area.Insts.Fictionet_codecParseBytewise.full s = ok (fullM s) := by
  unfold dhcp.Area.Insts.Fictionet_codecParseBytewise.full fullM
  cases s.phase <;> rfl

theorem byte_spec (s : dhcp.Area) (b : U8) :
    dhcp.Area.Insts.Fictionet_codecParseBytewise.byte s b = ok (byteM s b) := by
  unfold dhcp.Area.Insts.Fictionet_codecParseBytewise.byte byteM
  cases hp : s.phase
  · exact code_spec s b
  · exact length_spec s b
  · exact value_spec s b 1#usize (by simp)
  · rfl

/-- What every state the scan reaches keeps: a value count fits a length
octet, and a value under way has an octet left. -/
def Inv (s : dhcp.Area) : Prop :=
  s.left.val ≤ 255 ∧ (s.phase = .Value → 1 ≤ s.left.val)

theorem area_START_eq :
    dhcp.Area.START =
      { phase := .Code, code := 0#u8, left := 0#usize,
        overload := dhcp.Joined.NONE, kind := dhcp.Joined.NONE } := by
  unfold dhcp.Area.START
  rfl

theorem start_inv : Inv dhcp.Area.START := by
  simp [Inv, area_START_eq]

theorem codeM_left (s : dhcp.Area) (b : U8) : (codeM s b).left = s.left := by
  unfold codeM
  split_ifs <;> rfl

theorem codeM_not_value (s : dhcp.Area) (b : U8) (h : s.phase ≠ .Value) :
    (codeM s b).phase ≠ .Value := by
  unfold codeM
  split_ifs <;> simp [h]

theorem byte_inv (s : dhcp.Area) (hs : Inv s) (b : U8) : Inv (byteM s b) := by
  obtain ⟨h1, h2⟩ := hs
  unfold byteM
  cases hp : s.phase
  · exact ⟨by rw [codeM_left]; exact h1,
      fun hv => absurd hv (codeM_not_value s b (by rw [hp]; simp))⟩
  · unfold lengthM
    refine ⟨?_, ?_⟩
    · simp only [cast_val]; scalar_tac
    · intro hv
      simp only [cast_val]
      by_cases h0 : b = 0#u8
      · simp [h0] at hv
      · have : b.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
        omega
  · have hL := usize_lt s.left
    by_cases hl : s.left.val ≤ 1
    · simp [valueM, hl, Inv]
    · have hv : (Usn (s.left.val - 1)).val = s.left.val - 1 := by
        rw [Usn_val]; exact Nat.mod_eq_of_lt (by omega)
      simp only [valueM, hl, ↓reduceIte, Inv, hv]
      omega
  · exact ⟨h1, fun h => h2 (hp ▸ h)⟩

/-! ## Value octets taken in one step -/

theorem valueM_phase_mid (s : dhcp.Area) (b : U8) (n : Nat) (h : n < s.left.val) :
    (valueM s b n).phase = s.phase := by
  simp [valueM, show ¬ s.left.val ≤ n by omega]

theorem valueM_left_mid (s : dhcp.Area) (b : U8) (n : Nat) (h : n < s.left.val) :
    (valueM s b n).left.val = s.left.val - n := by
  have hL := usize_lt s.left
  simp only [valueM, show ¬ s.left.val ≤ n by omega, ↓reduceIte, Usn_val]
  exact Nat.mod_eq_of_lt (by omega)

theorem valueM_code (s : dhcp.Area) (b : U8) (n : Nat) : (valueM s b n).code = s.code := by
  unfold valueM; dsimp only; split_ifs <;> rfl

theorem valueM_valueM (s : dhcp.Area) (a b : U8) (n m : Nat) (hn : 1 ≤ n)
    (h : n < s.left.val) : valueM (valueM s a n) b m = valueM s a (n + m) := by
  have hL := usize_lt s.left
  have hv1 : (Usn (s.left.val - n)).val = s.left.val - n := by
    rw [Usn_val]; exact Nat.mod_eq_of_lt (by omega)
  have hnot : ¬ s.left.val ≤ n := by omega
  unfold valueM
  simp only [hnot, ↓reduceIte, hv1]
  by_cases hm : s.left.val ≤ n + m
  · have hm' : s.left.val - n ≤ m := by omega
    simp only [hm, hm', ↓reduceIte]
    by_cases h52 : s.code = 52#u8 <;> by_cases h53 : s.code = 53#u8 <;>
      simp [h52, h53, addJ_addJ _ _ _ _ _ hn]
  · have hm' : ¬ s.left.val - n ≤ m := by omega
    simp only [hm, hm', ↓reduceIte]
    have hv : Usn (s.left.val - n - m) = Usn (s.left.val - (n + m)) := by
      congr 1; omega
    by_cases h52 : s.code = 52#u8 <;> by_cases h53 : s.code = 53#u8 <;>
      simp [h52, h53, addJ_addJ _ _ _ _ _ hn, hv]

/-- Feeding value octets, as many as are left or fewer, is one `valueM`. -/
theorem feed_value (d : List U8) : ∀ (s : dhcp.Area) (b : U8), s.phase = .Value →
    d.length < s.left.val →
    feed fullM byteM s (b :: d) = (valueM s b (d.length + 1), []) := by
  induction d with
  | nil =>
    intro s b hp _
    simp [feed, fullM, hp, byteM]
  | cons c d ih =>
    intro s b hp hl
    have hmid : 1 < s.left.val := by simp at hl; omega
    have hf : fullM s = false := by simp [fullM, hp]
    rw [feed, hf]
    simp only [Bool.false_eq_true, ↓reduceIte, byteM, hp]
    have hp' : (valueM s b 1).phase = .Value := by rw [valueM_phase_mid _ _ _ hmid, hp]
    have hl' : d.length < (valueM s b 1).left.val := by
      rw [valueM_left_mid _ _ _ hmid]
      simp at hl
      omega
    rw [ih _ c hp' hl', valueM_valueM _ _ _ _ _ (le_refl 1) hmid]
    simp [Nat.add_comm]


theorem valueM_inv (s : dhcp.Area) (hs : Inv s) (b : U8) (n : Nat) : Inv (valueM s b n) := by
  have hL := usize_lt s.left
  by_cases hl : s.left.val ≤ n
  · simp [valueM, hl, Inv]
  · have hv : (Usn (s.left.val - n)).val = s.left.val - n := by
      rw [Usn_val]; exact Nat.mod_eq_of_lt (by omega)
    simp only [valueM, hl, ↓reduceIte, Inv, hv]
    have := hs.1
    omega

/-! ## Taking bytes from a position -/

/-- From `s`, the octets of `l` from `at` to `at + n` are taken whole and
leave `s'`. -/
def Takes (s : dhcp.Area) (l : List U8) (pos n : Nat) (s' : dhcp.Area) : Prop :=
  pos + n ≤ l.length ∧ feed fullM byteM s ((l.drop pos).take n) = (s', [])

theorem takes_zero (s : dhcp.Area) (l : List U8) (pos : Nat) (h : pos ≤ l.length) :
    Takes s l pos 0 s := ⟨by omega, by simp [feed]⟩

/-- Two takings in a row are one. -/
theorem takes_trans {s t u : dhcp.Area} {l : List U8} {x k : Nat}
    (h1 : Takes s l 0 x t) (h2 : Takes t l x k u) : Takes s l 0 (x + k) u := by
  refine ⟨by have := h2.1; omega, ?_⟩
  have e : (l.drop 0).take (x + k) = (l.drop 0).take x ++ (l.drop x).take k := by
    simp [List.take_add]
  rw [e, feed_append fullM byteM s t _ _ h1.2]
  exact h2.2

theorem idx (sl : Slice U8) (i : Usize) (h : i.val < sl.val.length) :
    Slice.index_usize sl i = ok sl.val[i.val] := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

theorem drop_cons (l : List U8) (i : Nat) (h : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons h]

theorem rest_spec (s : dhcp.Area) (hs : Inv s) (bytes : Slice U8) (pos : Usize)
    (hat : pos.val ≤ bytes.val.length) :
    ∃ n s', dhcp.Area.rest s bytes pos = ok (n, s') ∧ Inv s' ∧ Takes s bytes.val pos.val n.val s' ∧
      (s.phase ≠ .Value → n.val = 0 ∧ s' = s) := by
  unfold dhcp.Area.rest
  cases hp : s.phase
  · exact ⟨0#usize, s, rfl, hs, takes_zero s _ _ hat, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨0#usize, s, rfl, hs, takes_zero s _ _ hat, fun _ => ⟨rfl, rfl⟩⟩
  · simp only
    by_cases hge : pos ≥ Slice.len bytes
    · simp only [hge, ↓reduceIte]
      exact ⟨0#usize, s, rfl, hs, takes_zero s _ _ hat, fun h => absurd rfl h⟩
    · have hlt : pos.val < bytes.val.length := by scalar_tac
      simp only [hge, ↓reduceIte]
      obtain ⟨shown, hsh, hshv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := Slice.len bytes) (y := pos) (by scalar_tac))
      simp only [hsh, bind_ok]
      have hleft := hs.2 hp
      have hL := hs.1
      obtain ⟨n, hn, hnv⟩ : ∃ n : Usize,
          (if s.left < shown then ok s.left else ok shown : Result Usize) = ok n ∧
          n.val = min s.left.val (bytes.val.length - pos.val) := by
        split
        · rename_i h
          refine ⟨s.left, rfl, ?_⟩
          have : s.left.val < shown.val := h
          simp at hshv; omega
        · rename_i h
          refine ⟨shown, rfl, ?_⟩
          have : ¬ s.left.val < shown.val := h
          simp at hshv; omega
      have hn255 : n.val ≤ 255 := by omega
      rw [hn, bind_ok, idx bytes pos hlt, bind_ok, value_spec s _ n hn255, bind_ok]
      refine ⟨n, valueM s bytes.val[pos.val] n.val, rfl, valueM_inv s hs _ _, ?_,
        fun h => absurd rfl h⟩
      refine ⟨by omega, ?_⟩
      have hpos : 1 ≤ n.val := by omega
      obtain ⟨k, hk⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1, by omega⟩
      rw [drop_cons _ _ hlt, hk, List.take_succ_cons]
      have hlen : ((bytes.val.drop (pos.val + 1)).take k).length = k := by
        simp; omega
      rw [feed_value _ s _ hp (by rw [hlen]; omega), hlen]
  · exact ⟨0#usize, s, rfl, hs, takes_zero s _ _ hat, fun _ => ⟨rfl, rfl⟩⟩

theorem fullM_false {s : dhcp.Area} (h : s.phase ≠ .Ended) : fullM s = false := by
  unfold fullM; cases hp : s.phase <;> simp_all

theorem one_spec (s : dhcp.Area) (hs : Inv s) (bytes : Slice U8) (pos : Usize)
    (hat : pos.val ≤ bytes.val.length) :
    ∃ n s', dhcp.Area.one s bytes pos = ok (n, s') ∧ Inv s' ∧ Takes s bytes.val pos.val n.val s' := by
  unfold dhcp.Area.one
  by_cases hge : pos ≥ Slice.len bytes
  · simp only [hge, ↓reduceIte]
    exact ⟨0#usize, s, rfl, hs, takes_zero s _ _ hat⟩
  · have hlt : pos.val < bytes.val.length := by scalar_tac
    simp only [hge, ↓reduceIte]
    cases hp : s.phase
    · simp only
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := Slice.len bytes) (y := pos) (by scalar_tac))
      simp only [hi2, bind_ok]
      by_cases h2 : i2 < 2#usize
      · simp only [h2, ↓reduceIte]
        exact ⟨0#usize, s, rfl, hs, takes_zero s _ _ hat⟩
      · have hlt1 : pos.val + 1 < bytes.val.length := by simp at hi2v; scalar_tac
        simp only [h2, ↓reduceIte, idx bytes pos hlt, bind_ok]
        by_cases h0 : bytes.val[pos.val] = 0#u8
        · simp only [h0, ↓reduceIte]
          exact ⟨0#usize, s, rfl, hs, takes_zero s _ _ hat⟩
        by_cases h255 : bytes.val[pos.val] = 255#u8
        · simp only [h255, ↓reduceIte]
          exact ⟨0#usize, s, rfl, hs, takes_zero s _ _ hat⟩
        simp only [h0, h255, ↓reduceIte, code_spec, bind_ok]
        obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
          (by scalar_tac))
        have hi3l : i3.val < bytes.val.length := by simp at hi3v; omega
        simp only [hi3, bind_ok, idx bytes i3 hi3l, length_spec]
        obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 2#usize)
          (by scalar_tac))
        simp only [hi5, bind_ok]
        let c := bytes.val[pos.val]
        let t := lengthM (codeM s c) bytes.val[i3.val]
        have ht : Inv t := by
          refine ⟨?_, fun _ => ?_⟩
          · simp only [t, lengthM, cast_val]; have := u8_lt bytes.val[i3.val]; omega
          · simp only [t, lengthM, cast_val]
            rename_i hv
            by_cases hz : bytes.val[i3.val] = 0#u8
            · simp [t, lengthM, hz] at hv
            · have : bytes.val[i3.val].val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by simpa using h))
              omega
        obtain ⟨n, s', hr, hinv, htk, hnv⟩ := rest_spec t ht bytes i5 (by simp at hi5v; omega)
        obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (Usize.add_spec (x := 2#usize) (y := n)
          (by have := htk.1; simp at hi5v; scalar_tac))
        refine ⟨i7, s', by rw [hr, bind_ok]; simp [hi7], hinv, ?_, ?_⟩
        · have := htk.1; simp at hi5v hi7v; omega
        · simp at hi7v hi5v hi3v
          have hd : (bytes.val.drop pos.val).take i7.val =
              c :: bytes.val[i3.val] :: (bytes.val.drop i5.val).take n.val := by
            rw [drop_cons _ _ hlt, hi7v, show 2 + n.val = n.val + 1 + 1 by omega,
              List.take_succ_cons]
            rw [show pos.val + 1 = i3.val by omega, drop_cons _ _ hi3l, List.take_succ_cons,
              show i3.val + 1 = i5.val by omega]
          rw [hd]
          have hc : (codeM s c).phase = .Length := by
            simp [codeM, c, h0, h255]
          rw [feed, fullM_false (by rw [hp]; simp)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [byteM, hp]
          rw [feed, fullM_false (by rw [hc]; simp)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [byteM, hc]
          exact htk.2
    · simp only [idx bytes pos hlt, bind_ok, length_spec]
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
        (by scalar_tac))
      simp only [hi2, bind_ok]
      let t := lengthM s bytes.val[pos.val]
      have ht : Inv t := by
        refine ⟨?_, fun hv => ?_⟩
        · simp only [t, lengthM, cast_val]; have := u8_lt bytes.val[pos.val]; omega
        · simp only [t, lengthM, cast_val]
          by_cases hz : bytes.val[pos.val] = 0#u8
          · simp [t, lengthM, hz] at hv
          · have : bytes.val[pos.val].val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by simpa using h))
            omega
      obtain ⟨n, s', hr, hinv, htk, -⟩ := rest_spec t ht bytes i2 (by simp at hi2v; omega)
      obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.add_spec (x := 1#usize) (y := n)
        (by have := htk.1; simp at hi2v; scalar_tac))
      refine ⟨i4, s', by rw [hr, bind_ok]; simp [hi4], hinv, ?_, ?_⟩
      · have := htk.1; simp at hi2v hi4v; omega
      · simp at hi4v hi2v
        have hd : (bytes.val.drop pos.val).take i4.val =
            bytes.val[pos.val] :: (bytes.val.drop i2.val).take n.val := by
          rw [drop_cons _ _ hlt, hi4v, show 1 + n.val = n.val + 1 by omega, List.take_succ_cons,
            show pos.val + 1 = i2.val by omega]
        rw [hd, feed, fullM_false (by rw [hp]; simp)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [byteM, hp]
        exact htk.2
    · simp only
      obtain ⟨n, s', hr, hinv, htk, -⟩ := rest_spec s hs bytes pos hat
      exact ⟨n, s', hr, hinv, htk⟩
    · exact ⟨0#usize, s, rfl, hs, takes_zero s _ _ hat⟩


/-! ## Pads, the run, and the law -/

/-- The pad class: the octet 0. -/
def isPad (b : U8) : Bool := decide (b = 0#u8)

theorem pad_has (b : U8) : dhcp.Pad.Insts.Fictionet_codecAsciiClass.has b = ok (isPad b) := rfl

theorem feed_pads (l : List U8) : ∀ (s : dhcp.Area), s.phase = .Code →
    (∀ x ∈ l, isPad x = true) → feed fullM byteM s l = (s, []) := by
  induction l with
  | nil => intro s _ _; rfl
  | cons x l ih =>
    intro s hp hz
    have hx : x = 0#u8 := by simpa [isPad] using hz x (by simp)
    rw [feed, fullM_false (by rw [hp]; simp)]
    simp only [Bool.false_eq_true, ↓reduceIte, byteM, hp, codeM, hx]
    exact ih s hp (fun y hy => hz y (by simp [hy]))

theorem take_cnt (l : List U8) : ∀ x ∈ l.take (cnt isPad l), isPad x = true := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [cnt_cons]
    by_cases hb : isPad b = true
    · simp only [hb, ↓reduceIte, List.take_succ_cons, List.mem_cons]
      rintro x (rfl | hx)
      · exact hb
      · exact ih x hx
    · simp [hb]

theorem cnt_le (l : List U8) : cnt isPad l ≤ l.length := by
  induction l with
  | nil => simp [cnt]
  | cons b l ih =>
    rw [cnt_cons]
    split <;> simp only [List.length_cons] <;> omega

theorem pads_spec (s : dhcp.Area) (bytes : Slice U8) :
    ∃ p, dhcp.Area.pads s bytes = ok p ∧ Takes s bytes.val 0 p.val s := by
  unfold dhcp.Area.pads
  cases hp : s.phase
  · obtain ⟨n, hn, hv⟩ := leading_spec dhcp.Pad.Insts.Fictionet_codecAsciiClass isPad pad_has bytes
    refine ⟨n, hn, ⟨by rw [hv]; simpa using cnt_le bytes.val, ?_⟩⟩
    rw [hv, List.drop_zero]
    exact feed_pads _ s hp (take_cnt bytes.val)
  · exact ⟨0#usize, rfl, takes_zero s _ 0 (by simp)⟩
  · exact ⟨0#usize, rfl, takes_zero s _ 0 (by simp)⟩
  · exact ⟨0#usize, rfl, takes_zero s _ 0 (by simp)⟩

/-- One more option, from where the bytes taken so far end. -/
theorem step (s t : dhcp.Area) (bytes : Slice U8) (x : Usize)
    (hx : Takes s bytes.val 0 x.val t) (ht : Inv t) :
    ∃ i u y, dhcp.Area.one t bytes x = ok (i, u) ∧ x + i = ok y ∧
      Takes s bytes.val 0 y.val u ∧ Inv u := by
  obtain ⟨i, u, h1, hu, htk⟩ := one_spec t ht bytes x (by have := hx.1; omega)
  obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (Usize.add_spec (x := x) (y := i)
    (by have := htk.1; have := bytes.property; scalar_tac))
  refine ⟨i, u, y, h1, hy, ?_, hu⟩
  rw [hyv]
  exact takes_trans hx htk

theorem run_spec (s : dhcp.Area) (hs : Inv s) (bytes : Slice U8) :
    ∃ n s1, dhcp.Area.Insts.Fictionet_codecParseBytewise.run s bytes = ok (n, s1) ∧
      Takes s bytes.val 0 n.val s1 ∧ Inv s1 := by
  unfold dhcp.Area.Insts.Fictionet_codecParseBytewise.run
  obtain ⟨p, hp, hpt⟩ := pads_spec s bytes
  obtain ⟨i0, u0, y0, h0, a0, t0, v0⟩ := step s s bytes p hpt hs
  obtain ⟨i1, u1, y1, h1, a1, t1, v1⟩ := step s u0 bytes y0 t0 v0
  obtain ⟨i2, u2, y2, h2, a2, t2, v2⟩ := step s u1 bytes y1 t1 v1
  obtain ⟨i3, u3, y3, h3, a3, t3, v3⟩ := step s u2 bytes y2 t2 v2
  obtain ⟨i4, u4, y4, h4, a4, t4, v4⟩ := step s u3 bytes y3 t3 v3
  obtain ⟨i5, u5, y5, h5, a5, t5, v5⟩ := step s u4 bytes y4 t4 v4
  obtain ⟨i6, u6, y6, h6, a6, t6, v6⟩ := step s u5 bytes y5 t5 v5
  obtain ⟨i7, u7, y7, h7, a7, t7, v7⟩ := step s u6 bytes y6 t6 v6
  simp only [hp, h0, a0, h1, a1, h2, a2, h3, a3, h4, a4, h5, a5, h6, a6, h7, a7, bind_ok, uncurry]
  split
  · exact ⟨_, _, rfl, t0, v0⟩
  split
  · exact ⟨_, _, rfl, t1, v1⟩
  split
  · exact ⟨_, _, rfl, t2, v2⟩
  split
  · exact ⟨_, _, rfl, t3, v3⟩
  split
  · exact ⟨_, _, rfl, t4, v4⟩
  split
  · exact ⟨_, _, rfl, t5, v5⟩
  split
  · exact ⟨_, _, rfl, t6, v6⟩
  exact ⟨_, _, rfl, t7, v7⟩

#print axioms run_spec

/-- The scan is lawful on every state it reaches: `full` and `byte` are
`fullM` and `byteM`, and `run` takes bytes as `byteM` would one at a time. -/
theorem area_lawful :
    LawfulOn dhcp.Area.Insts.Fictionet_codecParseBytewise fullM byteM Inv where
  full_eq s _ := full_spec s
  byte_eq s _ b := byte_spec s b
  run_eq s hs r _ := by
    obtain ⟨n, s1, h, ht, -⟩ := run_spec s hs r
    refine ⟨n, s1, h, by have := ht.1; omega, ?_⟩
    have := ht.2
    simpa using this
  byte_inv s hs b := byte_inv s hs b

#print axioms area_lawful

/-- What the translated `scan` returns: the state `feed` reaches from the
start over the area's octets `bytes[start..end]`. -/
theorem scan_spec (bytes : Slice U8) (start stop : Usize) (h1 : start.val ≤ stop.val)
    (h2 : stop.val ≤ bytes.val.length) :
    dhcp.scan bytes start stop =
      ok (feed fullM byteM dhcp.Area.START (bytes.val.slice start.val stop.val)).1 := by
  unfold dhcp.scan
  have hix : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
      { start := start, «end» := stop } =
      ok (Slice.from (bytes.val.slice start.val stop.val) (by
        have := bytes.property; simp [List.slice]; omega)) := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
    split
    · rfl
    · rename_i hn
      exact absurd ⟨(UScalar.le_equiv _ _).mpr h1, h2⟩ hn
  rw [hix, bind_ok]
  let sl : Slice U8 := Slice.from (bytes.val.slice start.val stop.val) (by
    have := bytes.property; simp [List.slice]; omega)
  have hp := piece_new parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl sl (borrowed_as_ref sl)
  rw [hp, bind_ok]
  have hfifo := piece_fifo (fun s : Slice U8 => s)
    parse.Borrowed.Insts.CoreConvertAsRefSliceU8 borrowed_as_ref
  obtain ⟨did, s1, i1, hpull, -, hfeed⟩ :=
    feed_refines_on dhcp.Area.Insts.Fictionet_codecParseBytewise _ fullM byteM _ _ Inv
      area_lawful hfifo dhcp.Area.START start_inv ⟨sl, 0#usize, Slice.len sl⟩
      ⟨by simp, by simp⟩
  rw [hpull, bind_ok]
  have hheld : pieceHeld (fun s : Slice U8 => s) ⟨sl, 0#usize, Slice.len sl⟩ =
      bytes.val.slice start.val stop.val := by
    simp [pieceHeld, sl, List.slice]
  rw [hheld] at hfeed
  simp [uncurry, hfeed]

#print axioms scan_spec

end DhcpArea
