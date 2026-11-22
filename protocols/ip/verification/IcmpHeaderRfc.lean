import FictionetProtoIp
import PzBe
import IpProtoSpec

/-! # The ICMP and ICMPv6 header reader against RFC 792 and RFC 4443

`icmp::Header::parser` fed a message one octet at a time (the
`Bytewise` byte, as `pull` feeds it) and then read (`Source::next`),
stated against the message layout of `rfc/ip`: `icmp4Meaning`,
`icmp6Meaning`, and the receive errors `Icmp4HasError` and
`Icmp6HasError`.

The reader ends at the header: the message's data is the caller's, as is
the checksum over the whole message (`.badChecksum`), and the octets after
a fixed-length message (`.trailingOctets`). It reads every type RFC 792 and
RFC 4443 define, and any other type as an unknown message whose header is
its type, code and checksum, as the spec decodes it (`.unknown`,
`.otherError`, `.otherInformational`). It refuses no type. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace IcmpHeaderRfc

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- The reader's byte. -/
abbrev byte := icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.byte

/-! ## The reader part way through a header -/

/-- The reader has taken the octets `l` of a header it has not finished,
and holds them at the front of its buffer. -/
structure Pre (fam : icmp.Family) (l : List U8) (s : icmp.ReadHeader) : Prop where
  family : s.family = fam
  have_eq : s.have.val = l.length
  done : s.done = false
  out : s.out = none
  bytes : ∀ i, i < l.length → s.bytes.val[i]! = l[i]!
  start : l = [] → s.length = 8#usize
  length : ∀ t, l.head? = some t → icmp.header_length fam t = ok s.length

theorem pre_parser (fam : icmp.Family) :
    icmp.Header.parser fam ⦃ s => Pre fam [] s ⦄ := by
  unfold icmp.Header.parser
  rw [WP.spec_ok]
  exact ⟨rfl, rfl, rfl, rfl, fun _ h => absurd h (by simp), fun _ => rfl, fun _ h => by simp at h⟩

theorem set_opt_some (l : List U8) (i : Nat) (x : U8) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.set_opt, ih]

/-- Storing the octet at `have`. -/
theorem store (a : Std.Array U8 20#usize) (k : Usize) (x : U8) :
    (Array.from_slice a ((Array.to_slice a).set_opt k (some x))).val = a.val.set k.val x := by
  rw [Array.from_slice_val]
  · simp [Slice.set_opt, Array.to_slice, set_opt_some]
  · simp [Slice.set_opt, Array.to_slice]

/-- One past a position inside the header. -/
theorem checked_add_one (x : Usize) (h : x.val < 20) :
    Usize.checked_add x 1#usize = some (UScalar.ofNatCore (x.val + 1) (by scalar_tac)) := by
  have spec := Usize.checked_add_bv_spec x 1#usize
  cases hAdd : Usize.checked_add x 1#usize with
  | none => rw [hAdd] at spec; simp at spec; scalar_tac
  | some result =>
    rw [hAdd] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

theorem usize_ne (x y : Usize) : (x != y) = !decide (x.val = y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

/-- The header lengths of the reader. -/
theorem header_length_cases (fam : icmp.Family) (t : U8) (L : Usize)
    (h : icmp.header_length fam t = ok L) : L = 4#usize ∨ L = 8#usize ∨ L = 20#usize := by
  unfold icmp.header_length at h
  split at h <;> split at h <;> simp_all

/-- What `advance_byte` does in front of `header_byte`: it stores the octet. -/
theorem advance (s : icmp.ReadHeader) (x : U8) (h : s.have.val < 20) :
    icmp.ReadHeader.advance_byte s x = (do
      let (r, s1) ← icmp.ReadHeader.header_byte
        { s with bytes := Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt s.have (some x)) } x
      match r with
      | .Ok _ => icmp.ReadHeader.finish_byte s1
      | .Err e => ok (.Err e, s1)) := by
  unfold icmp.ReadHeader.advance_byte
  have hl : s.have.val < s.bytes.val.length := by simp; omega
  have hi : s.bytes.val[s.have.val]? = some (s.bytes.val[s.have.val]) :=
    List.getElem?_eq_getElem hl
  simp [lift, Array.to_slice_mut, core.slice.Slice.get_mut, hi]
  congr 1
  funext p
  obtain ⟨r, s1⟩ := p
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem full_pre {fam : icmp.Family} {l : List U8} {s : icmp.ReadHeader} (h : Pre fam l s) :
    icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.full s = ok false := by
  unfold icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.full
  simp [h.done, h.out, core.option.Option.is_some]

/-- A full reader takes nothing more. -/
theorem fold_full (s : icmp.ReadHeader) (hs : s.done = true) (l : List U8) :
    l.foldlM byte s = ok s := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldlM_cons]
    have : byte s x = ok s := by
      unfold byte icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.byte
        icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.full
      simp [hs]
    simp [this, ih]

theorem length_unique {fam : icmp.Family} {t : U8} {a b : Usize}
    (ha : icmp.header_length fam t = ok a) (hb : icmp.header_length fam t = ok b) :
    a = b := by
  rw [ha] at hb
  simpa using hb

/-- The first octet of a header the reader knows. -/
theorem step0 {fam : icmp.Family} {s : icmp.ReadHeader} (hs : Pre fam [] s) (x : U8) {L : Usize}
    (hL : icmp.header_length fam x = ok L) :
    byte s x ⦃ s' => Pre fam [x] s' ⦄ := by
  have h0 : s.have = 0#usize := UScalar.eq_of_val_eq (by simpa using hs.have_eq)
  have hcase := header_length_cases fam x L hL
  unfold byte icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.byte
  simp only [full_pre hs, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [advance s x (by rw [h0]; decide)]
  have hne : (1 : Nat) ≠ L.val := by rcases hcase with rfl | rfl | rfl <;> simp
  simp [icmp.ReadHeader.header_byte, h0, hs.family, hL, core.result.Result.Insts.CoreOpsTry.branch,
    icmp.ReadHeader.finish_byte, lift, checked_add_one 0#usize (by decide), core.option.Option.ok_or,
    usize_ne, hne]
  refine ⟨rfl, by simp, hs.done, hs.out, fun i hi => ?_, fun h => by simp at h, fun t ht => ?_⟩
  · have : i = 0 := by simp at hi; omega
    subst this
    rw [store]
    simp
  · simp at ht
    rw [← ht]
    exact hL

/-- The octets the buffer holds after storing one more. -/
theorem stored_prefix {fam : icmp.Family} {l : List U8} {s : icmp.ReadHeader} (hs : Pre fam l s)
    (x : U8) (hl : l.length < 20) (i : Nat) (hi : i < (l ++ [x]).length) :
    (Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt s.have (some x))).val[i]! =
      (l ++ [x])[i]! := by
  rw [store, hs.have_eq]
  have hlen : s.bytes.val.length = 20 := by simp
  simp only [List.length_append, List.length_singleton] at hi
  by_cases last : i = l.length
  · subst last
    simp [hlen, hl]
  · have hi' : i < l.length := by omega
    have old := hs.bytes i hi'
    simp only [List.getElem!_eq_getElem?_getD] at old ⊢
    rw [List.getElem?_set_ne (Ne.symm last), old, List.getElem?_append_left hi']

theorem index_stored {fam : icmp.Family} {l : List U8} {s : icmp.ReadHeader} (hs : Pre fam l s)
    (x : U8) (hl : l.length < 20) (i : Usize) (hi : i.val < l.length) :
    Array.index_usize (Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt s.have (some x))) i =
      ok l[i.val]! := by
  rw [Pz.arr_index _ _ (by simp; omega), stored_prefix hs x hl i.val (by simp; omega)]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

/-- The second octet: a code the reader takes. -/
theorem step1 {fam : icmp.Family} {t : U8} {s : icmp.ReadHeader} (hs : Pre fam [t] s) (x : U8)
    (hc : icmp.check_received_code fam t x = ok (.Ok ())) :
    byte s x ⦃ s' => Pre fam [t, x] s' ⦄ := by
  have h1 : s.have = 1#usize := UScalar.eq_of_val_eq (by simpa using hs.have_eq)
  have hcase := header_length_cases fam t s.length (hs.length t rfl)
  have hne : (2 : Nat) ≠ s.length.val := by rcases hcase with h | h | h <;> rw [h] <;> simp
  have hidx : Array.index_usize
      (Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt 1#usize (some x))) 0#usize =
      ok t := by
    have := index_stored hs x (by simp) 0#usize (by simp)
    rw [h1] at this
    simpa using this
  unfold byte icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.byte
  simp only [full_pre hs, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [advance s x (by rw [h1]; decide)]
  simp [icmp.ReadHeader.header_byte, h1, hs.family, hidx, hc,
    core.result.Result.Insts.CoreOpsTry.branch, icmp.ReadHeader.finish_byte, lift,
    checked_add_one 1#usize (by decide), core.option.Option.ok_or, usize_ne, hne]
  refine ⟨rfl, by simp, hs.done, hs.out, fun i hi => ?_, fun h => by simp at h, fun t' ht => ?_⟩
  · have := stored_prefix hs x (by simp) i hi
    rw [h1] at this
    simpa using this
  · simp at ht
    rw [← ht]
    exact hs.length t rfl

/-- An octet after the code that does not end the header. -/
theorem stepN {fam : icmp.Family} {l : List U8} {s : icmp.ReadHeader} (hs : Pre fam l s) (x : U8)
    (two : 2 ≤ l.length) (more : l.length + 1 < s.length.val) :
    byte s x ⦃ s' => Pre fam (l ++ [x]) s' ⦄ := by
  obtain ⟨t, rest, rfl⟩ : ∃ t rest, l = t :: rest := by
    cases l with
    | nil => simp at two
    | cons t rest => exact ⟨t, rest, rfl⟩
  have hcase := header_length_cases fam t s.length (hs.length t rfl)
  have hlen : s.length.val ≤ 20 := by rcases hcase with h | h | h <;> rw [h] <;> simp
  have hl : (t :: rest).length < 20 := by omega
  have hk : s.have.val = (t :: rest).length := hs.have_eq
  have hk2 : 2 ≤ s.have.val := by omega
  have n0 : s.have ≠ 0#usize := fun h => by rw [h] at hk2; simp at hk2
  have n1 : s.have ≠ 1#usize := fun h => by rw [h] at hk2; simp at hk2
  have hne : ¬ (s.have.val + 1 = s.length.val) := by omega
  unfold byte icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.byte
  simp only [full_pre hs, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [advance s x (by omega)]
  simp [icmp.ReadHeader.header_byte, n0, n1,
    core.result.Result.Insts.CoreOpsTry.branch, icmp.ReadHeader.finish_byte, lift,
    checked_add_one s.have (by omega), core.option.Option.ok_or, usize_ne, hne]
  refine ⟨hs.family, by simp [hk], hs.done, hs.out, fun i hi => stored_prefix hs x hl i hi,
    fun h => by simp at h, fun t' ht => ?_⟩
  simp at ht
  rw [← ht]
  exact hs.length t rfl

/-- Every header gives a message. -/
theorem read_ok (fam : icmp.Family) (b : Std.Array U8 20#usize) :
    ∃ msg, icmp.read_message fam b = ok msg := by
  unfold icmp.read_message
  simp (disch := decide) only [lift, bind_ok, Pz.arr_index]
  cases fam <;> simp only <;> split <;>
    first
    | (simp; done)
    | (simp [icmp.next_hop_mtu]; done)
    | (simp [icmp.next_hop_mtu]; split <;> simp)

/-- The octet that ends the header: the reader gives the message its
buffer holds. -/
theorem stepLast {fam : icmp.Family} {l : List U8} {s : icmp.ReadHeader} (hs : Pre fam l s)
    (x : U8) (two : 2 ≤ l.length) (last : l.length + 1 = s.length.val) :
    byte s x ⦃ s' => ∃ msg, (∀ i, i < (l ++ [x]).length → s'.bytes.val[i]! = (l ++ [x])[i]!) ∧
      icmp.read_message fam s'.bytes = ok msg ∧ s'.done = true ∧
      s'.out = some (.Ok (.Last
        { checksum := core.num.U16.from_be_bytes (Std.Array.make 2#usize [s'.bytes.val[2]!, s'.bytes.val[3]!]),
          message := msg })) ⦄ := by
  obtain ⟨t, rest, rfl⟩ : ∃ t rest, l = t :: rest := by
    cases l with
    | nil => simp at two
    | cons t rest => exact ⟨t, rest, rfl⟩
  have hL := hs.length t rfl
  have hcase := header_length_cases fam t s.length hL
  have hlen : s.length.val ≤ 20 := by rcases hcase with h | h | h <;> rw [h] <;> simp
  have hl : (t :: rest).length < 20 := by omega
  have hk : s.have.val = (t :: rest).length := hs.have_eq
  have hk2 : 2 ≤ s.have.val := by omega
  have n0 : s.have ≠ 0#usize := fun h => by rw [h] at hk2; simp at hk2
  have n1 : s.have ≠ 1#usize := fun h => by rw [h] at hk2; simp at hk2
  have heq : s.have.val + 1 = s.length.val := by omega
  have pre := stored_prefix hs x hl
  have h0 : (Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt s.have (some x))).val[0]! = t := by
    rw [pre 0 (by simp)]; simp
  obtain ⟨msg, hmsg⟩ := read_ok fam (Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt s.have (some x)))
  unfold byte icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.byte
  simp only [full_pre hs, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [advance s x (by omega)]
  simp [icmp.ReadHeader.header_byte, n0, n1,
    core.result.Result.Insts.CoreOpsTry.branch, icmp.ReadHeader.finish_byte, lift,
    checked_add_one s.have (by omega), core.option.Option.ok_or, usize_ne, heq, hs.family, hmsg,
    Pz.arr_index]
  intro i hi
  have := pre i (by simp; omega)
  simpa [List.getElem!_eq_getElem?_getD] using this

/-- A code the reader refuses. -/
theorem err1 {fam : icmp.Family} {t : U8} {s : icmp.ReadHeader} (hs : Pre fam [t] s) (x : U8)
    {e : icmp.Error} (hc : icmp.check_received_code fam t x = ok (.Err e)) :
    byte s x ⦃ s' => s'.done = true ∧ s'.out = some (.Err e) ⦄ := by
  have h1 : s.have = 1#usize := UScalar.eq_of_val_eq (by simpa using hs.have_eq)
  have hidx : Array.index_usize
      (Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt 1#usize (some x))) 0#usize =
      ok t := by
    have := index_stored hs x (by simp) 0#usize (by simp)
    rw [h1] at this
    simpa using this
  unfold byte icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.byte
  simp only [full_pre hs, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [advance s x (by rw [h1]; decide)]
  simp [icmp.ReadHeader.header_byte, h1, hs.family, hidx, hc,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-! ## The reader over a whole message -/

theorem pre_length {fam : icmp.Family} {l : List U8} {s s' : icmp.ReadHeader} (hs : Pre fam l s)
    (hs' : Pre fam (l ++ [x]) s') (hl : l ≠ []) : s'.length = s.length := by
  obtain ⟨t, rest, rfl⟩ : ∃ t rest, l = t :: rest := by
    cases l with
    | nil => exact absurd rfl hl
    | cons t rest => exact ⟨t, rest, rfl⟩
  exact length_unique (hs'.length t rfl) (hs.length t rfl)

/-- Octets after the code that do not end the header. -/
theorem fold_mid {fam : icmp.Family} (r : List U8) :
    ∀ (l : List U8) (s : icmp.ReadHeader), Pre fam l s → 2 ≤ l.length →
      l.length + r.length < s.length.val →
      r.foldlM byte s ⦃ s' => Pre fam (l ++ r) s' ∧ s'.length = s.length ⦄ := by
  induction r with
  | nil =>
    intro l s hs _ _
    rw [List.foldlM_nil]
    show WP.spec (ok s) _
    rw [WP.spec_ok]
    exact ⟨by simpa using hs, rfl⟩
  | cons x r ih =>
    intro l s hs two more
    rw [List.foldlM_cons, bind_tc_eq]
    apply WP.spec_bind (stepN hs x two (by simp at more; omega))
    intro s1 h1
    have len := pre_length hs h1 (by intro h; subst h; simp at two)
    have lenv := congrArg UScalar.val len
    apply WP.spec_mono (ih (l ++ [x]) s1 h1 (by simp; omega) (by simp at more ⊢; omega))
    intro s2 ⟨h2, e2⟩
    exact ⟨by simpa using h2, by rw [e2, len]⟩

theorem code_err (fam : icmp.Family) (t c : U8) (e : icmp.Error)
    (h : icmp.check_received_code fam t c = ok (.Err e)) : e = .Code := by
  unfold icmp.check_received_code at h
  split at h <;> split at h <;> (try split at h) <;> simp_all

theorem length_result (fam : icmp.Family) (t : U8) :
    ∃ L, icmp.header_length fam t = ok L := by
  unfold icmp.header_length
  split <;> split <;> simp

theorem code_result (fam : icmp.Family) (t c : U8) :
    ∃ r, icmp.check_received_code fam t c = ok r := by
  unfold icmp.check_received_code
  split <;> split <;> (try split) <;> simp

/-- What the reader holds after a whole message. -/
def Outcome (fam : icmp.Family) (m : List U8) (s : icmp.ReadHeader) : Prop :=
  (s.out = none ∧ (m = [] ∨ ∃ t L, m.head? = some t ∧ icmp.header_length fam t = ok L ∧
      m.length < L.val ∧ ∀ c, m[1]? = some c → icmp.check_received_code fam t c = ok (.Ok ()))) ∨
  (s.out = some (.Err .Code) ∧ ∃ t c L, m[0]? = some t ∧ m[1]? = some c ∧
      icmp.header_length fam t = ok L ∧ icmp.check_received_code fam t c = ok (.Err .Code)) ∨
  (∃ t c L msg, ∃ b : Std.Array U8 20#usize, m[0]? = some t ∧ m[1]? = some c ∧
      icmp.header_length fam t = ok L ∧ icmp.check_received_code fam t c = ok (.Ok ()) ∧
      L.val ≤ m.length ∧ (∀ i, i < L.val → b.val[i]! = m[i]!) ∧
      icmp.read_message fam b = ok msg ∧
      s.out = some (.Ok (.Last
        { checksum := core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[2]!, b.val[3]!]),
          message := msg })))

/-- The octets after the code: the header ends inside them or they run out. -/
theorem run_rest {fam : icmp.Family} {t c : U8} {s : icmp.ReadHeader} (hs : Pre fam [t, c] s)
    (L : Usize) (hL : icmp.header_length fam t = ok L)
    (hc : icmp.check_received_code fam t c = ok (.Ok ())) (r : List U8) :
    r.foldlM byte s ⦃ s' => Outcome fam (t :: c :: r) s' ⦄ := by
  have eL := length_unique (hs.length t rfl) hL
  have hcase := header_length_cases fam t L hL
  have hL20 : L.val ≤ 20 := by rcases hcase with h | h | h <;> rw [h] <;> simp
  have hL4 : 4 ≤ L.val := by rcases hcase with h | h | h <;> rw [h] <;> simp
  by_cases short : 2 + r.length < L.val
  · apply WP.spec_mono (fold_mid r [t, c] s hs (by simp) (by simp; rw [eL]; omega))
    intro s' ⟨h', _⟩
    exact Or.inl ⟨h'.out, Or.inr ⟨t, L, rfl, hL, by simp; omega, fun c' hc' => by
      simp at hc'; subst hc'; exact hc⟩⟩
  have k : L.val - 3 < r.length := by omega
  have split : r = r.take (L.val - 3) ++ r[L.val - 3] :: r.drop (L.val - 3 + 1) := by
    rw [← List.drop_eq_getElem_cons k, List.take_append_drop]
  rw [split, List.foldlM_append, bind_tc_eq]
  apply WP.spec_bind (fold_mid _ [t, c] s hs (by simp) (by simp; rw [eL]; omega))
  intro s1 ⟨h1, e1⟩
  rw [List.foldlM_cons, bind_tc_eq]
  have tl : (r.take (L.val - 3)).length = L.val - 3 := by simp; omega
  apply WP.spec_bind (stepLast h1 r[L.val - 3] (by simp) (by simp; rw [e1, eL]; omega))
  intro s2 ⟨msg, pre, hmsg, done, out⟩
  rw [fold_full s2 done, WP.spec_ok]
  refine Or.inr (Or.inr ⟨t, c, L, msg, s2.bytes, rfl, rfl, hL, hc, by simp; omega,
    fun i hi => ?_, hmsg, out⟩)
  have := pre i (by simp; omega)
  rw [this]
  have whole : t :: c :: (r.take (L.val - 3) ++ r[L.val - 3] :: r.drop (L.val - 3 + 1)) =
      ([t, c] ++ r.take (L.val - 3) ++ [r[L.val - 3]]) ++ r.drop (L.val - 3 + 1) := by simp
  have hi' : i < ([t, c] ++ r.take (L.val - 3) ++ [r[L.val - 3]]).length := by simp; omega
  conv_rhs => rw [whole]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi']

/-- The reader over a whole message. -/
theorem run (fam : icmp.Family) (m : List U8) :
    (do let p ← icmp.Header.parser fam; m.foldlM byte p) ⦃ s => Outcome fam m s ⦄ := by
  apply WP.spec_bind (pre_parser fam)
  intro p hp
  cases m with
  | nil =>
    show WP.spec (ok p) _
    rw [WP.spec_ok]
    exact Or.inl ⟨hp.out, Or.inl rfl⟩
  | cons t m' =>
    rw [List.foldlM_cons, bind_tc_eq]
    obtain ⟨L, hr⟩ := length_result fam t
    apply WP.spec_bind (step0 hp t hr)
    intro s1 h1
    cases m' with
    | nil =>
      show WP.spec (ok s1) _
      rw [WP.spec_ok]
      have hcase := header_length_cases fam t L hr
      refine Or.inl ⟨h1.out, Or.inr ⟨t, L, rfl, hr, ?_, fun c hc => by simp at hc⟩⟩
      rcases hcase with h | h | h <;> rw [h] <;> simp
    | cons c r =>
      rw [List.foldlM_cons, bind_tc_eq]
      obtain ⟨q, hq⟩ := code_result fam t c
      cases q with
      | Err e =>
        have := code_err fam t c e hq
        subst this
        apply WP.spec_bind (err1 h1 c hq)
        intro s2 ⟨d2, o2⟩
        rw [fold_full s2 d2, WP.spec_ok]
        exact Or.inr (Or.inl ⟨o2, t, c, L, rfl, rfl, hr, hq⟩)
      | Ok u =>
        cases u
        apply WP.spec_bind (step1 h1 c hq)
        intro s2 h2
        exact run_rest h2 L hr hq r

/-! ## The octets the reader holds, as the spec reads them -/

theorem byteAt_wire (l : List U8) (i : Nat) (h : i < l.length) :
    byteAt (wire l) i = l[i]!.val := by
  simp [byteAt, List.getElem?_eq_getElem h, getElem!_pos l i h]

theorem byteAt_lt (b : Bytes) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  cases b[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt

/-- The buffer holds the message's first `L` octets. -/
def Holds (m : List U8) (b : Std.Array U8 20#usize) (L : Nat) : Prop :=
  L ≤ m.length ∧ ∀ i, i < L → b.val[i]! = m[i]!

theorem held {m : List U8} {b : Std.Array U8 20#usize} {L : Nat} (h : Holds m b L) (i : Nat)
    (hi : i < L) : (b.val[i]!).val = byteAt (wire m) i := by
  rw [h.2 i hi, byteAt_wire m i (by have := h.1; omega)]

theorem held16 {m : List U8} {b : Std.Array U8 20#usize} {L : Nat} (h : Holds m b L) (i : Nat)
    (hi : i + 1 < L) :
    (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[i]!, b.val[i + 1]!])).val =
      be16 (wire m) i := by
  rw [Pz.be16_val, held h i (by omega), held h (i + 1) hi]
  simp [be16, beNat, List.range_succ]

theorem held32 {m : List U8} {b : Std.Array U8 20#usize} {L : Nat} (h : Holds m b L) (i : Nat)
    (hi : i + 3 < L) :
    (core.num.U32.from_be_bytes
        (Std.Array.make 4#usize [b.val[i]!, b.val[i + 1]!, b.val[i + 2]!, b.val[i + 3]!])).val =
      be32 (wire m) i := by
  rw [Pz.be32_val, held h i (by omega), held h (i + 1) (by omega), held h (i + 2) (by omega),
    held h (i + 3) hi]
  simp [be32, beNat, List.range_succ]

theorem held_gateway {m : List U8} {b : Std.Array U8 20#usize} {L : Nat} (h : Holds m b L)
    (hL : 8 ≤ L) :
    beNat (wire [b.val[4]!, b.val[5]!, b.val[6]!, b.val[7]!]) 0 4 = be32 (wire m) 4 := by
  have four : ∀ (c : Bytes) (i : Nat), beNat c i 4 =
      ((byteAt c i * 256 + byteAt c (i + 1)) * 256 + byteAt c (i + 2)) * 256 + byteAt c (i + 3) := by
    intro c i; simp [beNat, List.range_succ]
  unfold be32
  rw [four, four, ← held h 4 (by omega), ← held h 5 (by omega), ← held h 6 (by omega),
    ← held h 7 (by omega)]
  rfl

/-! ## ICMP for IPv4 -/

/-- The meaning a translated message gives an ICMP message of octets `M`
(the fields RFC 792 defines, the data after the header from `M`). -/
def meaning4 (M : Bytes) : icmp.Message → Option Icmp4Message
  | .V4EchoReply e =>
    some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (M.drop 8))
  | .V4DestinationUnreachable c n =>
    some (.destinationUnreachable (BitVec.ofNat 8 c.val)
      (match n with
       | .Unused => none
       | .Mtu v => some (BitVec.ofNat 16 v.val)) (M.drop 8))
  | .V4SourceQuench => some (.sourceQuench 0 (M.drop 8))
  | .V4Redirect c g =>
    some (.redirect (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 (beNat (wire g.val) 0 4)) (M.drop 8))
  | .V4EchoRequest e =>
    some (.echo 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (M.drop 8))
  | .V4TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) (M.drop 8))
  | .V4ParameterProblem c p =>
    some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 8 p.val) (M.drop 8))
  | .V4TimestampRequest t =>
    some (.timestamp 0 (BitVec.ofNat 16 t.echo.identifier.val) (BitVec.ofNat 16 t.echo.sequence.val)
      (BitVec.ofNat 32 t.originate.val) (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val))
  | .V4TimestampReply t =>
    some (.timestampReply 0 (BitVec.ofNat 16 t.echo.identifier.val)
      (BitVec.ofNat 16 t.echo.sequence.val) (BitVec.ofNat 32 t.originate.val)
      (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val))
  | .V4InformationRequest e =>
    some (.informationRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val))
  | .V4InformationReply e =>
    some (.informationReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val))
  | .V4Unknown k c => some (.unknown (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (M.drop 4))
  | _ => none

/-- A type RFC 792 does not define has the four-octet header. -/
theorem unknown_length4 (t : U8)
    (hk : ¬ (t.val = 0 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 5 ∨ t.val = 8 ∨ t.val = 11 ∨ t.val = 12 ∨
      t.val = 13 ∨ t.val = 14 ∨ t.val = 15 ∨ t.val = 16)) :
    icmp.header_length .V4 t = ok 4#usize := by
  unfold icmp.header_length
  simp only
  split <;> first | rfl | (simp [UScalar.val] at hk)

/-- A type RFC 792 defines has its format's header. -/
theorem known_length4 {t : U8} {L : Usize} (h : icmp.header_length .V4 t = ok L)
    (k : t.val = 0 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 5 ∨ t.val = 8 ∨ t.val = 11 ∨ t.val = 12 ∨
      t.val = 13 ∨ t.val = 14 ∨ t.val = 15 ∨ t.val = 16) :
    L.val = icmp4MinLength t.val ∧ 8 ≤ L.val := by
  rcases k with k | k | k | k | k | k | k | k | k | k | k
  · rw [show t = (0#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp4MinLength]
  · rw [show t = (3#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp4MinLength]
  · rw [show t = (4#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp4MinLength]
  · rw [show t = (5#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp4MinLength]
  · rw [show t = (8#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp4MinLength]
  · rw [show t = (11#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp4MinLength]
  · rw [show t = (12#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp4MinLength]
  · rw [show t = (13#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp4MinLength]
  · rw [show t = (14#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp4MinLength]
  · rw [show t = (15#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp4MinLength]
  · rw [show t = (16#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp4MinLength]

/-- The header length is the spec's least length of the type. -/
theorem len4 {t : U8} {L : Usize} (h : icmp.header_length .V4 t = ok L) :
    L.val = icmp4MinLength t.val := by
  by_cases k : t.val = 0 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 5 ∨ t.val = 8 ∨ t.val = 11 ∨ t.val = 12 ∨
      t.val = 13 ∨ t.val = 14 ∨ t.val = 15 ∨ t.val = 16
  · exact (known_length4 h k).1
  · rw [unknown_length4 t k] at h
    simp at h
    subst h
    simp only [not_or] at k
    simp [icmp4MinLength, k]

/-- The message of a header whose type RFC 792 does not define. -/
theorem read4_unknown (b : Std.Array U8 20#usize)
    (hk : ¬ (b.val[0]!.val = 0 ∨ b.val[0]!.val = 3 ∨ b.val[0]!.val = 4 ∨ b.val[0]!.val = 5 ∨
      b.val[0]!.val = 8 ∨ b.val[0]!.val = 11 ∨ b.val[0]!.val = 12 ∨ b.val[0]!.val = 13 ∨
      b.val[0]!.val = 14 ∨ b.val[0]!.val = 15 ∨ b.val[0]!.val = 16)) :
    icmp.read_message .V4 b = ok (.V4Unknown b.val[0]! b.val[1]!) := by
  unfold icmp.read_message
  simp (disch := decide) only [lift, bind_ok, Pz.arr_index]
  generalize ht : b.val[0]! = t at hk ⊢
  have ht' : b.val[(0#usize : Usize).val]! = t := ht
  rw [ht']
  split <;> first | rfl | (simp [UScalar.val] at hk)

theorem bv8 (x : U8) (n : Nat) (h : x.val = n) : x.bv = BitVec.ofNat 8 n := by
  subst h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt x.bv.isLt).symm

theorem bv16 (x : U16) (n : Nat) (h : x.val = n) : x.bv = BitVec.ofNat 16 n := by
  subst h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt x.bv.isLt).symm

theorem bv32 (x : U32) (n : Nat) (h : x.val = n) : x.bv = BitVec.ofNat 32 n := by
  subst h; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt x.bv.isLt).symm

theorem ok4 {m : List U8} {t c : U8} {L : Usize} {msg : icmp.Message} {b : Std.Array U8 20#usize}
    (h0 : m[0]? = some t) (h1 : m[1]? = some c)
    (hL : icmp.header_length .V4 t = ok L) (hc : icmp.check_received_code .V4 t c = ok (.Ok ()))
    (hb : Holds m b L.val) (hmsg : icmp.read_message .V4 b = ok msg) :
    icmp4Meaning (wire m) = meaning4 (wire m) msg := by
  have b0 : b.val[0]! = t := by
    rw [hb.2 0 (by have := header_length_cases .V4 t L hL; rcases this with h | h | h <;> rw [h] <;> simp)]
    simp [List.getElem!_eq_getElem?_getD, h0]
  by_cases kn : t.val = 0 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 5 ∨ t.val = 8 ∨ t.val = 11 ∨ t.val = 12 ∨
      t.val = 13 ∨ t.val = 14 ∨ t.val = 15 ∨ t.val = 16
  · have hL8 : 8 ≤ L.val := (known_length4 hL kn).2
    have b0 : b.val[(0#usize : Usize).val]! = t := by
      show b.val[0]! = t
      rw [hb.2 0 (by omega)]; simp [List.getElem!_eq_getElem?_getD, h0]
    have b1 : (b.val[(1#usize : Usize).val]!).val = byteAt (wire m) 1 := held hb 1 (by omega)
    have ty : byteAt (wire m) 0 = t.val := by rw [← held hb 0 (by omega)]; exact congrArg _ b0
    have i16 := held16 hb 4 (by omega)
    have i16' := held16 hb 6 (by omega)
    have i32 := held32 hb 4 (by omega)
    simp (disch := decide) only [icmp.read_message, lift, bind_ok, Pz.arr_index] at hmsg
    rw [b0] at hmsg
    unfold icmp.header_length at hL
    simp only at hL
    have hlen : ¬ (wire m).length < L.val := by simp; exact hb.1
    have code : byteAt (wire m) 1 = c.val := by
      rw [byteAt_wire m 1 (by have := hb.1; omega)]; simp [List.getElem!_eq_getElem?_getD, h1]
    have gw := held_gateway hb hL8
    have bc : b.val[1]! = c := by
      rw [hb.2 1 (by omega)]; simp [List.getElem!_eq_getElem?_getD, h1]
    have k4 := held hb 4 (by omega)
    split at hL
    all_goals (simp at hL; subst hL)
    all_goals (try (simp at hL8; done))
    all_goals (try have i8 := held32 hb 8 (by decide))
    all_goals (try have i12 := held32 hb 12 (by decide))
    all_goals (try have i16x := held32 hb 16 (by decide))
    all_goals (try simp [icmp.check_received_code] at hc)
    all_goals (simp [icmp.next_hop_mtu] at hmsg)
    all_goals (simp at i16 i16' i32 gw bc k4)
    all_goals (have j4 := bv8 _ _ k4)
    all_goals (try simp at i8)
    all_goals (try simp at i12)
    all_goals (try simp at i16x)
    all_goals (have j16 := bv16 _ _ i16)
    all_goals (have j16' := bv16 _ _ i16')
    all_goals (have j32 := bv32 _ _ i32)
    all_goals (try have j8 := bv32 _ _ i8)
    all_goals (try have j12 := bv32 _ _ i12)
    all_goals (try have j16x := bv32 _ _ i16x)
    all_goals (try (split at hmsg <;> simp at hmsg))
    all_goals (subst hmsg)
    all_goals (simp [UScalar.val] at ty)
    all_goals (simp [meaning4, icmp4Meaning, icmpType, icmpCode, ty, icmp4MinLength, code] at hlen ⊢)
    all_goals (try have k8 := bv8 c 0 hc)
    all_goals (try simp [k8])
    all_goals (try simp [hlen, j16, j16', bc, gw])
    all_goals (try simp [j4])
    all_goals (try simp [j8, j12, j16x])
    all_goals first
      | done
      | (rename_i hh; rw [bc] at hh; subst hh; rfl)
      | (rename_i hh; rw [bc] at hh; intro e; exact hh (UScalar.eq_of_val_eq (by rw [e]; rfl)))
  · have hL4 : L = 4#usize := by
      rw [unknown_length4 t kn] at hL
      simp at hL
      exact hL.symm
    have hle : 4 ≤ m.length := by have := hb.1; rw [hL4] at this; simpa using this
    have bc : b.val[1]! = c := by
      rw [hb.2 1 (by rw [hL4]; decide)]; simp [List.getElem!_eq_getElem?_getD, h1]
    rw [read4_unknown b (by rw [b0]; exact kn)] at hmsg
    simp only [ok.injEq] at hmsg
    subst hmsg
    rw [b0, bc]
    have ty : byteAt (wire m) 0 = t.val := by
      rw [byteAt_wire m 0 (by omega)]; simp [List.getElem!_eq_getElem?_getD, h0]
    have code : byteAt (wire m) 1 = c.val := by
      rw [byteAt_wire m 1 (by omega)]; simp [List.getElem!_eq_getElem?_getD, h1]
    have hlen : ¬ (wire m).length < 4 := by simp; omega
    simp only [not_or] at kn
    simp only [List.length_map, not_lt] at hlen
    simp [meaning4, icmp4Meaning, icmpType, icmpCode, ty, code, icmp4MinLength, kn]
    omega

theorem next_eq (s : icmp.ReadHeader) :
    icmp.ReadHeader.Insts.Fictionet_codecMachineSourceResultFedHeaderError.next s =
      ok (s.out, { s with out := none }) := rfl

theorem code4 {t c : U8} {e : icmp.Error} (h : icmp.check_received_code .V4 t c = ok (.Err e)) :
    icmp4CodeZeroTypes t.val = true ∧ c.val ≠ 0 := by
  unfold icmp.check_received_code at h
  simp only at h
  split at h <;> (try split at h) <;> simp at h <;>
    first
    | (rename_i hc; refine ⟨by simp [icmp4CodeZeroTypes, UScalar.val], fun z => hc ?_⟩
       exact UScalar.eq_of_val_eq (by rw [z]; rfl))

/-- RFC 792 and RFC 1122 3.2.2, receiving an ICMP message: the IPv4 header
reader, fed the message one octet at a time and then read, gives no header
only when the message is shorter than its type's format (`.truncated`);
refuses only a code other than 0 where the format says "Code 0"
(`.undefinedCode`, which a receiver may reject); and otherwise gives the
checksum field and a message that is the spec's meaning of the octets,
field by field, with the data after the header. A type the spec decodes as
unknown is read as unknown, for the caller to discard. -/
theorem icmp4_header_decode (m : List U8) :
    (do let p ← icmp.Header.parser .V4; m.foldlM icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.byte p)
      ⦃ s => icmp.ReadHeader.Insts.Fictionet_codecMachineSourceResultFedHeaderError.next s ⦃ r _ =>
        match r with
        | some (.Ok (.Last h)) =>
          h.checksum.val = be16 (wire m) 2 ∧
          icmp4Meaning (wire m) = (match h.message with
            | .V4EchoReply e =>
              some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
                ((wire m).drop 8))
            | .V4DestinationUnreachable c n =>
              some (.destinationUnreachable (BitVec.ofNat 8 c.val)
                (match n with
                 | .Unused => none
                 | .Mtu v => some (BitVec.ofNat 16 v.val)) ((wire m).drop 8))
            | .V4SourceQuench => some (.sourceQuench 0 ((wire m).drop 8))
            | .V4Redirect c g =>
              some (.redirect (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 (beNat (wire g.val) 0 4))
                ((wire m).drop 8))
            | .V4EchoRequest e =>
              some (.echo 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
                ((wire m).drop 8))
            | .V4TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) ((wire m).drop 8))
            | .V4ParameterProblem c p =>
              some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 8 p.val) ((wire m).drop 8))
            | .V4TimestampRequest t =>
              some (.timestamp 0 (BitVec.ofNat 16 t.echo.identifier.val)
                (BitVec.ofNat 16 t.echo.sequence.val) (BitVec.ofNat 32 t.originate.val)
                (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val))
            | .V4TimestampReply t =>
              some (.timestampReply 0 (BitVec.ofNat 16 t.echo.identifier.val)
                (BitVec.ofNat 16 t.echo.sequence.val) (BitVec.ofNat 32 t.originate.val)
                (BitVec.ofNat 32 t.receive.val) (BitVec.ofNat 32 t.transmit.val))
            | .V4InformationRequest e =>
              some (.informationRequest 0 (BitVec.ofNat 16 e.identifier.val)
                (BitVec.ofNat 16 e.sequence.val))
            | .V4InformationReply e =>
              some (.informationReply 0 (BitVec.ofNat 16 e.identifier.val)
                (BitVec.ofNat 16 e.sequence.val))
            | .V4Unknown k c =>
              some (.unknown (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire m).drop 4))
            | _ => none)
        | some (.Ok (.More _)) => False
        | some (.Err e) => e = .Code ∧ Icmp4HasError (wire m) .undefinedCode
        | none => Icmp4HasError (wire m) .truncated ⦄ ⦄ := by
  apply WP.spec_mono (run .V4 m)
  intro s hs
  rw [next_eq, WP.spec_ok, WP.uncurry'_pair]
  rcases hs with ⟨out, short⟩ | ⟨out, t, c, L, h0, h1, hL, hc⟩ |
    ⟨t, c, L, msg, b, h0, h1, hL, hc, hle, hb, hmsg, out⟩
  · rw [out]
    show (wire m).length < icmp4MinLength (icmpType (wire m))
    rcases short with rfl | ⟨t, L, ht, hL, hlen, _⟩
    · decide
    · obtain ⟨rest, rfl⟩ : ∃ rest, m = t :: rest := by
        cases m with
        | nil => simp at ht
        | cons x rest => simp at ht; exact ⟨rest, by rw [ht]⟩
      have : icmpType (wire (t :: rest)) = t.val := by simp [icmpType, byteAt]
      rw [this, ← len4 hL]
      simpa using hlen
  · rw [out]
    refine ⟨rfl, ?_⟩
    obtain ⟨z, nz⟩ := code4 hc
    obtain ⟨rest, rfl⟩ : ∃ rest, m = t :: c :: rest := by
      match m, h0, h1 with
      | x :: y :: rest, h0, h1 => simp at h0 h1; subst h0; subst h1; exact ⟨rest, rfl⟩
    refine ⟨by simp, ?_, ?_⟩
    · show icmp4CodeZeroTypes (byteAt _ 0) = true
      simpa [byteAt] using z
    · show byteAt _ 1 ≠ 0
      simpa [byteAt] using nz
  · rw [out]
    have hold : Holds m b L.val := ⟨hle, hb⟩
    refine ⟨?_, ok4 h0 h1 hL hc hold hmsg⟩
    have hL4 : 4 ≤ L.val := by
      rcases header_length_cases .V4 t L hL with h | h | h <;> rw [h] <;> simp
    exact held16 hold 2 (by omega)

/-! ## ICMPv6 -/

/-- The meaning a translated message gives an ICMPv6 message of octets `M`
(RFC 4443 sections 3 and 4). -/
def meaning6 (M : Bytes) : icmp.Message → Option Icmp6Message
  | .V6DestinationUnreachable c => some (.destinationUnreachable (BitVec.ofNat 8 c.val) (M.drop 8))
  | .V6PacketTooBig mtu => some (.packetTooBig (BitVec.ofNat 32 mtu.val) (M.drop 8))
  | .V6TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) (M.drop 8))
  | .V6ParameterProblem c p =>
    some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val) (M.drop 8))
  | .V6EchoRequest e =>
    some (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (M.drop 8))
  | .V6EchoReply e =>
    some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (M.drop 8))
  | .V6Unknown k c =>
    some (if k.val < 128 then .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (M.drop 4)
      else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (M.drop 4))
  | _ => none

/-- A type RFC 4443 does not define has the four-octet header. -/
theorem unknown_length6 (t : U8) (hk : ¬ (t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 128 ∨ t.val = 129)) :
    icmp.header_length .V6 t = ok 4#usize := by
  unfold icmp.header_length
  simp only
  split <;> first | rfl | (simp [UScalar.val] at hk)

/-- A type RFC 4443 defines has the eight-octet header. -/
theorem known_length6 {t : U8} {L : Usize} (h : icmp.header_length .V6 t = ok L)
    (k : t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 128 ∨ t.val = 129) :
    L.val = 8 ∧ icmp6IsKnown t.val = true := by
  rcases k with k | k | k | k | k | k
  · rw [show t = (1#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp6IsKnown]
  · rw [show t = (2#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp6IsKnown]
  · rw [show t = (3#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp6IsKnown]
  · rw [show t = (4#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp6IsKnown]
  · rw [show t = (128#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp6IsKnown]
  · rw [show t = (129#uscalar : U8) from UScalar.eq_of_val_eq (by rw [k]; rfl)] at h
    simp [icmp.header_length] at h; subst h; simp [k, icmp6IsKnown]

/-- The ICMPv6 reader's header lengths. -/
theorem len6 {t : U8} {L : Usize} (h : icmp.header_length .V6 t = ok L) :
    L.val = (if icmp6IsKnown t.val then 8 else 4) := by
  by_cases k : t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 128 ∨ t.val = 129
  · obtain ⟨e8, kn⟩ := known_length6 h k
    rw [kn, e8]
    rfl
  · rw [unknown_length6 t k] at h
    simp at h
    subst h
    simp only [not_or] at k
    simp [icmp6IsKnown, k]

/-- The message of a header whose type RFC 4443 does not define. -/
theorem read6_unknown (b : Std.Array U8 20#usize) (hk : ¬ (b.val[0]!.val = 1 ∨ b.val[0]!.val = 2 ∨ b.val[0]!.val = 3 ∨ b.val[0]!.val = 4 ∨ b.val[0]!.val = 128 ∨ b.val[0]!.val = 129)) :
    icmp.read_message .V6 b = ok (.V6Unknown b.val[0]! b.val[1]!) := by
  unfold icmp.read_message
  simp (disch := decide) only [lift, bind_ok, Pz.arr_index]
  generalize ht : b.val[0]! = t at hk ⊢
  have ht' : b.val[(0#usize : Usize).val]! = t := ht
  rw [ht']
  split <;> first | rfl | (simp [UScalar.val] at hk)

theorem ok6 {m : List U8} {t c : U8} {L : Usize} {msg : icmp.Message} {b : Std.Array U8 20#usize}
    (h0 : m[0]? = some t) (h1 : m[1]? = some c)
    (hL : icmp.header_length .V6 t = ok L) (hc : icmp.check_received_code .V6 t c = ok (.Ok ()))
    (hb : Holds m b L.val) (hmsg : icmp.read_message .V6 b = ok msg) :
    icmp6Meaning (wire m) = meaning6 (wire m) msg := by
  have b00 : b.val[0]! = t := by
    rw [hb.2 0 (by have := header_length_cases .V6 t L hL; rcases this with h | h | h <;> rw [h] <;> simp)]
    simp [List.getElem!_eq_getElem?_getD, h0]
  by_cases kn : t.val = 1 ∨ t.val = 2 ∨ t.val = 3 ∨ t.val = 4 ∨ t.val = 128 ∨ t.val = 129
  · have hL8 : 8 ≤ L.val := by have := (known_length6 hL kn).1; omega
    have b0 : b.val[(0#usize : Usize).val]! = t := by
      show b.val[0]! = t
      rw [hb.2 0 (by omega)]; simp [List.getElem!_eq_getElem?_getD, h0]
    have ty : byteAt (wire m) 0 = t.val := by rw [← held hb 0 (by omega)]; exact congrArg _ b0
    have i16 := held16 hb 4 (by omega)
    have i16' := held16 hb 6 (by omega)
    have i32 := held32 hb 4 (by omega)
    simp (disch := decide) only [icmp.read_message, lift, bind_ok, Pz.arr_index] at hmsg
    rw [b0] at hmsg
    unfold icmp.header_length at hL
    simp only at hL
    have hlen : ¬ (wire m).length < L.val := by simp; exact hb.1
    have code : byteAt (wire m) 1 = c.val := by
      rw [byteAt_wire m 1 (by have := hb.1; omega)]; simp [List.getElem!_eq_getElem?_getD, h1]
    have bc : b.val[1]! = c := by
      rw [hb.2 1 (by omega)]; simp [List.getElem!_eq_getElem?_getD, h1]
    split at hL
    all_goals (simp at hL; subst hL)
    all_goals (try (simp at hL8; done))
    all_goals (try simp [icmp.check_received_code] at hc)
    all_goals (simp at hmsg)
    all_goals (simp at i16 i16' i32 bc)
    all_goals (have j16 := bv16 _ _ i16)
    all_goals (have j16' := bv16 _ _ i16')
    all_goals (have j32 := bv32 _ _ i32)
    all_goals (subst hmsg)
    all_goals (simp [UScalar.val] at ty)
    all_goals (simp [meaning6, icmp6Meaning, icmpType, icmpCode, ty, icmp6IsKnown, code] at hlen ⊢)
    all_goals (try have k8 := bv8 c 0 hc)
    all_goals (try simp [k8])
    all_goals (try simp [hlen, j16, j16', j32, bc])
  · have hL4 : L = 4#usize := by
      rw [unknown_length6 t kn] at hL
      simp at hL
      exact hL.symm
    have hle : 4 ≤ m.length := by have := hb.1; rw [hL4] at this; simpa using this
    have bc : b.val[1]! = c := by
      rw [hb.2 1 (by rw [hL4]; decide)]; simp [List.getElem!_eq_getElem?_getD, h1]
    rw [read6_unknown b (by rw [b00]; exact kn)] at hmsg
    simp only [ok.injEq] at hmsg
    subst hmsg
    rw [b00, bc]
    have ty : byteAt (wire m) 0 = t.val := by
      rw [byteAt_wire m 0 (by omega)]; simp [List.getElem!_eq_getElem?_getD, h0]
    have code : byteAt (wire m) 1 = c.val := by
      rw [byteAt_wire m 1 (by omega)]; simp [List.getElem!_eq_getElem?_getD, h1]
    simp only [not_or] at kn
    have hlen : ¬ m.length < 4 := by omega
    simp [meaning6, icmp6Meaning, icmpType, icmpCode, ty, code, icmp6IsKnown, kn, hlen]
    split <;> rfl

theorem code6 {t c : U8} {e : icmp.Error} (h : icmp.check_received_code .V6 t c = ok (.Err e)) :
    (t.val = 128 ∨ t.val = 129) ∧ c.val ≠ 0 := by
  unfold icmp.check_received_code at h
  simp only at h
  split at h <;> (try split at h) <;> simp at h <;>
    first
    | (rename_i hc; refine ⟨by simp [UScalar.val], fun z => hc ?_⟩
       exact UScalar.eq_of_val_eq (by rw [z]; rfl))

/-- RFC 4443 2.4 and sections 3 and 4, receiving an ICMPv6 message: the
ICMPv6 header reader, fed the message one octet at a time and then read,
gives no header only when the message is shorter than its type's format
(`.truncated`, for every source and destination); refuses only a code
other than 0 in an Echo Request or Reply (`.undefinedCode`, which a
receiver may reject); and otherwise gives the checksum field and a message
that is the spec's meaning of the octets, field by field, with the data
after the header. A type the spec decodes as another error message is read
as one, for the upper layer (RFC 4443 2.4 (a)), and another informational
message likewise, for the caller to discard (2.4 (b)). -/
theorem icmp6_header_decode (m : List U8) :
    (do let p ← icmp.Header.parser .V6; m.foldlM icmp.ReadHeader.Insts.Fictionet_codecParseBytewise.byte p)
      ⦃ s => icmp.ReadHeader.Insts.Fictionet_codecMachineSourceResultFedHeaderError.next s ⦃ r _ =>
        match r with
        | some (.Ok (.Last h)) =>
          h.checksum.val = be16 (wire m) 2 ∧
          icmp6Meaning (wire m) = (match h.message with
            | .V6DestinationUnreachable c =>
              some (.destinationUnreachable (BitVec.ofNat 8 c.val) ((wire m).drop 8))
            | .V6PacketTooBig mtu => some (.packetTooBig (BitVec.ofNat 32 mtu.val) ((wire m).drop 8))
            | .V6TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) ((wire m).drop 8))
            | .V6ParameterProblem c p =>
              some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val) ((wire m).drop 8))
            | .V6EchoRequest e =>
              some (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
                ((wire m).drop 8))
            | .V6EchoReply e =>
              some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val)
                ((wire m).drop 8))
            | .V6Unknown k c =>
              some (if k.val < 128 then
                  .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire m).drop 4)
                else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) ((wire m).drop 4))
            | _ => none)
        | some (.Ok (.More _)) => False
        | some (.Err e) => e = .Code ∧ ∀ src dst, Icmp6HasError src dst (wire m) .undefinedCode
        | none => ∀ src dst, Icmp6HasError src dst (wire m) .truncated ⦄ ⦄ := by
  apply WP.spec_mono (run .V6 m)
  intro s hs
  rw [next_eq, WP.spec_ok, WP.uncurry'_pair]
  rcases hs with ⟨out, short⟩ | ⟨out, t, c, L, h0, h1, hL, hc⟩ |
    ⟨t, c, L, msg, b, h0, h1, hL, hc, hle, hb, hmsg, out⟩
  · rw [out]
    intro src dst
    show (wire m).length < (if icmp6IsKnown (icmpType (wire m)) then 8 else 4)
    rcases short with rfl | ⟨t, L, ht, hL, hlen, _⟩
    · simp only [List.map_nil, List.length_nil]
      split <;> omega
    · obtain ⟨rest, rfl⟩ : ∃ rest, m = t :: rest := by
        cases m with
        | nil => simp at ht
        | cons x rest => simp at ht; exact ⟨rest, by rw [ht]⟩
      have : icmpType (wire (t :: rest)) = t.val := by simp [icmpType, byteAt]
      rw [this, ← len6 hL]
      simpa using hlen
  · rw [out]
    refine ⟨rfl, ?_⟩
    obtain ⟨z, nz⟩ := code6 hc
    obtain ⟨rest, rfl⟩ : ∃ rest, m = t :: c :: rest := by
      match m, h0, h1 with
      | x :: y :: rest, h0, h1 => simp at h0 h1; subst h0; subst h1; exact ⟨rest, rfl⟩
    intro src dst
    refine ⟨by simp, ?_, ?_⟩
    · show byteAt _ 0 = 128 ∨ byteAt _ 0 = 129
      simpa [byteAt] using z
    · show byteAt _ 1 ≠ 0
      simpa [byteAt] using nz
  · rw [out]
    have hold : Holds m b L.val := ⟨hle, hb⟩
    refine ⟨?_, ok6 h0 h1 hL hc hold hmsg⟩
    have hL4 : 4 ≤ L.val := by
      rcases header_length_cases .V6 t L hL with h | h | h <;> rw [h] <;> simp
    exact held16 hold 2 (by omega)

end IcmpHeaderRfc
