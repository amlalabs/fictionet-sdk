import FictionetProtoHttp1
import Http1BridgeClass
import Http1Reference.SendCheck

/-! # Bridge: `send.rs`, names and octet lists

One theorem per translated function of `crates/protocols/http1/src/http1/send.rs`
that compares names or copies octets: the function returns `ok` on every
input, and its result is the reference function on the spec octets of the
slices (`sb`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes of_spec if_t if_f)

namespace Http1Bridge

/-! ## Checked arithmetic -/

theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val :=
  of_spec (Usize.add_spec h)

/-! ## `same`: `ciEq` -/

theorem send_same_loop_false (a b : Slice U8) (i : Usize) :
    http1.send.same_loop a b i false = ok false := by
  rw [http1.send.same_loop]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem send_same_loop_spec (a b : Slice U8) (hl : a.val.length = b.val.length) :
    ∀ (k : Nat) (i : Usize), i.val ≤ a.val.length → a.val.length - i.val = k →
      http1.send.same_loop a b i true =
        ok (decide (Http1Spec.lowerBytes (specBytes (a.val.drop i.val)) =
          Http1Spec.lowerBytes (specBytes (b.val.drop i.val)))) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have hnot : decide (i < Slice.len a) = false := by
      rw [decide_eq_false_iff_not]
      intro hlt
      have : i.val < a.val.length := by simpa [Slice.len] using hlt
      omega
    rw [http1.send.same_loop]
    simp only [hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i hi hk
    have hmax : a.val.length ≤ Usize.max := by scalar_tac
    have hia : i.val < a.val.length := by omega
    have hib : i.val < b.val.length := by omega
    have hlt : decide (i < Slice.len a) = true := by
      rw [decide_eq_true_eq]
      change i.val < (Slice.len a).val
      simpa [Slice.len] using hia
    obtain ⟨j, hj, hjv0⟩ := usize_add_ok i 1#usize (by simp; omega)
    have hjv : j.val = i.val + 1 := by rw [hjv0]; simp
    obtain ⟨la, hla, hlav⟩ := lower_spec a.val[i.val]
    obtain ⟨lb, hlb, hlbv⟩ := lower_spec b.val[i.val]
    rw [http1.send.same_loop]
    simp only [hlt, Bool.and_self, ↓reduceIte, at_lt a i hia, at_lt b i hib, bind_ok, lift,
      cast8_cast16, hla, hlb, hj]
    rw [← List.getElem_cons_drop hia, ← List.getElem_cons_drop hib]
    have hcons : ∀ (x y : U8) (s t : List U8),
        (Http1Spec.lowerBytes (specBytes (x :: s)) = Http1Spec.lowerBytes (specBytes (y :: t))) ↔
          (Http1Spec.lowerByte (specByte x) = Http1Spec.lowerByte (specByte y) ∧
            Http1Spec.lowerBytes (specBytes s) = Http1Spec.lowerBytes (specBytes t)) := by
      intro x y s t
      simp [specBytes, Http1Spec.lowerBytes]
    by_cases heq : la = lb
    · have hc : decide (la = lb) = true := by simp [heq]
      rw [hc, ih j (by omega) (by omega), hjv]
      congr 1
      rw [decide_eq_decide]
      rw [hcons, ← hlav, ← hlbv, heq]
      simp
    · have hc : decide (la = lb) = false := by simp [heq]
      rw [hc, send_same_loop_false]
      congr 1
      symm
      rw [decide_eq_false_iff_not, hcons, ← hlav, ← hlbv]
      exact fun h => heq (Http1ChunkLine.specByte_inj h.1)

/-- `send::same`: case-insensitive equality of two names (`ciEq`). -/
theorem send_same_spec (a b : Slice U8) :
    http1.send.same a b = ok (Http1Spec.ciEq (sb a) (sb b)) := by
  unfold http1.send.same
  by_cases hl : a.val.length = b.val.length
  · have hne : ¬ (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      apply UScalar.eq_of_val_eq
      simpa [Slice.len] using hl
    simp only [hne]
    rw [send_same_loop_spec a b hl _ 0#usize (by simp) rfl]
    simp [Http1Spec.ciEq, Bool.beq_eq_decide_eq]
  · have hne : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      have := congrArg UScalar.val h
      simp [Slice.len] at this
      exact hl this
    rw [if_t hne]
    congr 1
    symm
    rw [Http1Spec.ciEq, beq_eq_false_iff_ne]
    intro h
    have := congrArg List.length h
    simp [Http1Spec.lowerBytes, specBytes] at this
    exact hl this

/-- Closes `f (ciEq x L₁) … = f (ciEq x S₁) …` where each translated name
literal `Lᵢ` and spec name `Sᵢ` have the same lower case: the two sides are
split along their common shape down to `lowerBytes Lᵢ = lowerBytes Sᵢ`, which
is a closed fact. -/
macro "ci_names" : tactic =>
  `(tactic| (simp only [Http1Spec.ciEq]; repeat' (first | decide +kernel | congr 1)))

/-! ## `header_only`: `headerOnlyField` -/

section HeaderOnly

open Http1Spec

theorem ciEq_decide (n c : Bytes) : ciEq n c = decide (lowerBytes n = lowerBytes c) := by
  unfold ciEq
  cases h : decide (lowerBytes n = lowerBytes c)
  · exact beq_false_of_ne (of_decide_eq_false h)
  · exact beq_iff_eq.mpr (of_decide_eq_true h)

/-- A name is among `cs` exactly when it is among those of its length. -/
theorem any_len (L : Bytes) : ∀ cs : List Bytes,
    cs.any (fun c => decide (L = c)) =
      (cs.filter (fun c => c.length == L.length)).any (fun c => decide (L = c))
  | [] => rfl
  | c :: cs => by
    by_cases hl : c.length = L.length
    · simp [hl, any_len L cs]
    · have e : decide (L = c) = false := decide_eq_false (fun e => hl (by rw [e]))
      simp [hl, e, any_len L cs]

/-- `headerOnlyField` as a lookup among the names of the same length, in lower
case. -/
theorem headerOnlyField_lower (n : Bytes) :
    headerOnlyField n = ((headerOnlyNames.map lowerBytes).filter
      (fun c => c.length == (lowerBytes n).length)).any (fun c => decide (lowerBytes n = c)) := by
  unfold headerOnlyField
  rw [← any_len, List.any_map]
  simp only [Function.comp_def, ciEq_decide]

theorem headerOnly_len_1 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 1) =
      [str "*"] := by
  decide +kernel

theorem headerOnly_len_2 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 2) =
      [str "te"] := by
  decide +kernel

theorem headerOnly_len_3 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 3) =
      [str "via", str "age"] := by
  decide +kernel

theorem headerOnly_len_4 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 4) =
      [str "date", str "from", str "host", str "vary"] := by
  decide +kernel

theorem headerOnly_len_5 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 5) =
      [str "allow", str "range", str "close"] := by
  decide +kernel

theorem headerOnly_len_6 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 6) =
      [str "accept", str "expect", str "server", str "pragma"] := by
  decide +kernel

theorem headerOnly_len_7 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 7) =
      [str "referer", str "trailer", str "upgrade", str "expires", str "warning"] := by
  decide +kernel

theorem headerOnly_len_8 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 8) =
      [str "if-match", str "if-range", str "location"] := by
  decide +kernel

theorem headerOnly_len_10 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 10) =
      [str "connection", str "user-agent"] := by
  decide +kernel

theorem headerOnly_len_11 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 11) =
      [str "retry-after"] := by
  decide +kernel

theorem headerOnly_len_12 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 12) =
      [str "content-type", str "max-forwards", str "mime-version"] := by
  decide +kernel

theorem headerOnly_len_13 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 13) =
      [str "authorization", str "content-range", str "if-none-match", str "last-modified", str "cache-control"] := by
  decide +kernel

theorem headerOnly_len_14 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 14) =
      [str "accept-charset", str "content-length"] := by
  decide +kernel

theorem headerOnly_len_15 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 15) =
      [str "accept-encoding", str "accept-language"] := by
  decide +kernel

theorem headerOnly_len_16 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 16) =
      [str "content-encoding", str "content-language", str "content-location", str "www-authenticate"] := by
  decide +kernel

theorem headerOnly_len_17 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 17) =
      [str "if-modified-since", str "transfer-encoding"] := by
  decide +kernel

theorem headerOnly_len_18 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 18) =
      [str "proxy-authenticate"] := by
  decide +kernel

theorem headerOnly_len_19 :
    (headerOnlyNames.map lowerBytes).filter (fun c => c.length == 19) =
      [str "if-unmodified-since", str "proxy-authorization"] := by
  decide +kernel

theorem headerOnly_lens :
    (headerOnlyNames.map lowerBytes).all (fun c => [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19].contains c.length) = true := by
  decide +kernel

/-- Closes `ok (decide (L = sb w₁) || …) = ok ([str "w₁", …].any …)`, where each
translated literal `wᵢ` is the spec name: the two sides are split down to
`sb wᵢ = str "wᵢ"`, which is a closed fact. -/
macro "lower_names" : tactic =>
  `(tactic| (
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]
    repeat' (first | rfl | decide +kernel | congr 1)))

/-- `send::header_only`: the fields RFC 9110 6.5.1 keeps out of trailers
(`headerOnlyField`), found by length and then among the names of that length. -/
theorem header_only_spec (nm : Slice U8) :
    http1.send.header_only nm = ok (headerOnlyField (sb nm)) := by
  have hl : (lowerBytes (sb nm)).length = (Slice.len nm).val := by
    simp [lowerBytes, sb, specBytes, Slice.len]
  have hlen_of : ∀ k : Nat, (Slice.len nm).val = k → (Slice.len nm).val = k := fun _ h => h
  rw [headerOnlyField_lower, hl]
  unfold http1.send.header_only
  simp only [lift, bind_ok, same_spec]
  split
  · rw [hlen_of 1 (by assumption), headerOnly_len_1]
    lower_names
  · rw [hlen_of 2 (by assumption), headerOnly_len_2]
    lower_names
  · rw [hlen_of 3 (by assumption), headerOnly_len_3]
    lower_names
  · rw [hlen_of 4 (by assumption), headerOnly_len_4]
    lower_names
  · rw [hlen_of 5 (by assumption), headerOnly_len_5]
    lower_names
  · rw [hlen_of 6 (by assumption), headerOnly_len_6]
    lower_names
  · rw [hlen_of 7 (by assumption), headerOnly_len_7]
    lower_names
  · rw [hlen_of 8 (by assumption), headerOnly_len_8]
    lower_names
  · rw [hlen_of 10 (by assumption), headerOnly_len_10]
    lower_names
  · rw [hlen_of 11 (by assumption), headerOnly_len_11]
    lower_names
  · rw [hlen_of 12 (by assumption), headerOnly_len_12]
    lower_names
  · rw [hlen_of 13 (by assumption), headerOnly_len_13]
    lower_names
  · rw [hlen_of 14 (by assumption), headerOnly_len_14]
    lower_names
  · rw [hlen_of 15 (by assumption), headerOnly_len_15]
    lower_names
  · rw [hlen_of 16 (by assumption), headerOnly_len_16]
    lower_names
  · rw [hlen_of 17 (by assumption), headerOnly_len_17]
    lower_names
  · rw [hlen_of 18 (by assumption), headerOnly_len_18]
    lower_names
  · rw [hlen_of 19 (by assumption), headerOnly_len_19]
    lower_names
  · have hnil : (headerOnlyNames.map lowerBytes).filter
        (fun c => c.length == (Slice.len nm).val) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc
      have hc' := List.all_eq_true.mp headerOnly_lens c hc
      simp at hc'
      simp only [beq_iff_eq]
      rcases hc' with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp_all
    rw [hnil]
    rfl

end HeaderOnly

#print axioms send_same_spec
#print axioms header_only_spec

end Http1Bridge
