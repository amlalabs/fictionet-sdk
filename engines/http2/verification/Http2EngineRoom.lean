import Http2EngineClassifySpec

/-! # The scratch a request's origin keys take

`classify_request_spec` takes the scratch its origin-key comparison needs
as `RequestRoom`, in spec terms. This file bounds it by the size of the
field list, so a step theorem can discharge it from the scratch the engine
allocates (Fable round-12 finding, part 2):

- `keyRoom_le`: an origin key and the normalized authority before it take
  at most `3 * |v| + 52` octets (`pn_length`: percent-normalization never
  grows; `hostB_length`: at most two octets per octet, or the 49 octets of
  an IPv6 literal, whose words are 16-bit, `ipv6B_lt`, so at most four
  hexadecimal digits each; `keyB_length`: the
  port adds ":" and at most its own digits, `decimal_toString_le`).
- `requestRoom_of`: the ":authority" value and a Host value are two
  different fields, so their octets are distinct octets of the list
  (`decode_sum`, `two_values`); `3 * |octets| + 128` octets of scratch
  hold both keys.
- `classify_request_sized`: `classify_request_spec` with that bound in
  place of `RequestRoom`.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineClassify Http2EngineLength Http2EngineSection
open Http2EngineOriginSpec Http2EngineKey Http2EngineClassifySpec Http2EngineSplit Http2EngineIpv6

namespace Http2EngineRoom

open Http2Spec.Interface (percentNormalize lower ascii decimal)

/-! ## Lengths of the spec's normalizations -/

theorem lower_length (bs : List UInt8) : (lower bs).length = bs.length := by
  simp [lower]

theorem pn_length : ∀ v : List UInt8, (percentNormalize v).length ≤ v.length := by
  intro v
  induction v using Http2Spec.Interface.percentNormalize.induct <;>
    simp_all [percentNormalize, lower] <;> (try split) <;> simp_all <;> omega

theorem latin1_length (x : List UInt8) : (x.flatMap latin1).length ≤ 2 * x.length := by
  induction x with
  | nil => simp
  | cons b l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have : (latin1 b).length ≤ 2 := by unfold latin1; split <;> simp
    omega

theorem splitL_ne_nil8 (sep l : List UInt8) : splitL sep l ≠ [] := by
  cases l with
  | nil => simp [splitL_nil]
  | cons c cs =>
    rw [splitL_cons]
    split
    · simp
    · cases h : splitL sep cs <;> simp_all [splitL_ne_nil8 sep cs]
termination_by l.length
decreasing_by simp

/-- `splitL` cuts a list into parts that, joined by the separator, give it back. -/
theorem splitL_join (sep : List UInt8) (hsep : sep ≠ []) :
    ∀ (n : Nat) (l : List UInt8), l.length < n → sep.intercalate (splitL sep l) = l := by
  intro n
  induction n with
  | zero => intro l h; omega
  | succ n ih =>
    intro l hl
    cases l with
    | nil => rw [splitL_nil]; rfl
    | cons c cs =>
      rw [splitL_cons]
      by_cases h : sep ≠ [] ∧ sep.isPrefixOf (c :: cs) = true
      · rw [ite_yes h]
        have hne := splitL_ne_nil8 sep ((c :: cs).drop sep.length)
        obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 h.2
        have hd : (c :: cs).drop sep.length = t := by rw [← ht]; simp
        have hlen : sep.length ≥ 1 := List.length_pos_iff.mpr hsep
        rcases hX : splitL sep ((c :: cs).drop sep.length) with _ | ⟨x, xs⟩
        · exact absurd hX hne
        · rw [List.intercalate_cons_cons, List.nil_append, ← hX,
            ih _ (by simp at hl ⊢; omega), hd, ht]
      · rw [ite_no h]
        have hne := splitL_ne_nil8 sep cs
        rcases hX : splitL sep cs with _ | ⟨x, xs⟩
        · exact absurd hX hne
        · have := ih cs (by simp at hl; omega)
          rw [hX] at this
          cases xs with
          | nil => simp at this ⊢; rw [this]
          | cons y ys =>
            simp only [List.modifyHead_cons, List.intercalate_cons_cons] at this ⊢
            rw [← this]; rfl

theorem splitL_two (sep h p l : List UInt8) (hsep : sep ≠ []) (hs : splitL sep l = [h, p]) :
    h.length + sep.length + p.length = l.length := by
  have := splitL_join sep hsep _ l (Nat.lt_succ_self _)
  rw [hs] at this
  rw [← this]
  simp [List.intercalate_cons_cons]
  omega

/-! ## Decimal numbers as text -/

theorem utf8_digit (c : Char) (h : c.isDigit = true) : (String.utf8EncodeChar c).length = 1 := by
  rw [String.length_utf8EncodeChar]
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h9 : c.val.toNat ≤ 57 := h.2
  have h127 : c.val ≤ UInt32.ofNatLT 127 (by decide) := by
    rw [UInt32.le_iff_toNat_le]
    show c.val.toNat ≤ 127
    omega
  unfold Char.utf8Size
  dsimp only
  rw [ite_yes h127]

theorem ascii_toString_length (n : Nat) :
    (ascii (toString n)).length = (Nat.toDigits 10 n).length := by
  rw [Http2EnginePort.ascii_toString, List.length_flatMap]
  have : ∀ c ∈ Nat.toDigits 10 n, (String.utf8EncodeChar c).length = 1 :=
    fun c hc => utf8_digit c (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
  rw [List.map_congr_left this]
  simp

theorem toString_le (n k : Nat) (hk : 0 < k) (h : n < 10 ^ k) :
    (ascii (toString n)).length ≤ k := by
  rw [ascii_toString_length]
  exact (Nat.length_toDigits_le_iff (by decide) hk).mpr h

theorem fold_decimal_lt (p : List UInt8) (hp : p.all (fun b => 48 ≤ b.toNat && b.toNat ≤ 57) = true) :
    ∀ acc, p.foldl (fun n b => n * 10 + b.toNat - 48) acc < (acc + 1) * 10 ^ p.length := by
  induction p with
  | nil => intro acc; simp
  | cons b l ih =>
    intro acc
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [List.foldl_cons, List.length_cons, Nat.pow_succ]
    have := ih hp.2 (acc * 10 + b.toNat - 48)
    have hb : acc * 10 + b.toNat - 48 + 1 ≤ (acc + 1) * 10 := by omega
    calc _ < (acc * 10 + b.toNat - 48 + 1) * 10 ^ l.length := this
      _ ≤ ((acc + 1) * 10) * 10 ^ l.length := Nat.mul_le_mul_right _ hb
      _ = (acc + 1) * (10 ^ l.length * 10) := by rw [Nat.mul_assoc, Nat.mul_comm 10]

/-- A port's number takes no more digits than the port. -/
theorem decimal_toString_le (p : List UInt8) (k : Nat) (h : decimal p = some k) :
    (ascii (toString k)).length ≤ p.length := by
  unfold decimal at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hc
    simp only [Option.some.injEq] at h
    subst h
    have hne : 0 < p.length := by
      cases p with
      | nil => simp at hc
      | cons _ _ => simp
    apply toString_le _ _ hne
    have := fold_decimal_lt p (by simpa using hc.2) 0
    simpa using this

/-! ## The words of an IPv6 literal are 16-bit -/

theorem fold_hex_lt (l : List UInt8) :
    ∀ acc v, l.foldl hexStep (some acc) = some v → v < (acc + 1) * 16 ^ l.length := by
  induction l with
  | nil => intro acc v h; simp at h; subst h; simp
  | cons b l ih =>
    intro acc v h
    rw [List.foldl_cons] at h
    cases hb : Http2Spec.Interface.hexValue b with
    | none =>
      simp only [hexStep, hb, Option.bind_some, Option.map_none, foldl_hexStep_none] at h
      simp at h
    | some x =>
      simp only [hexStep, hb, Option.bind_some, Option.map_some] at h
      have hx := Http2EngineOrigin.hexValue_lt b x hb
      have := ih _ _ h
      rw [List.length_cons, Nat.pow_succ]
      have h16 : 16 * acc + x + 1 ≤ (acc + 1) * 16 := by omega
      calc v < (16 * acc + x + 1) * 16 ^ l.length := this
        _ ≤ ((acc + 1) * 16) * 16 ^ l.length := Nat.mul_le_mul_right _ h16
        _ = (acc + 1) * (16 ^ l.length * 16) := by rw [Nat.mul_assoc, Nat.mul_comm 16]

theorem hexB_lt (g : List UInt8) (v : Nat) (h : hexB g = some v) : v < 65536 := by
  unfold hexB at h
  split at h
  · simp at h
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    have := fold_hex_lt g 0 v h
    have hp : 16 ^ g.length ≤ 16 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    simp at this
    omega

theorem v4Words_lt (l ws : List Nat) (h : v4Words l = some ws) : ∀ w ∈ ws, w < 65536 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  · simp [v4Words] at h
  · simp [v4Words] at h
  · simp [v4Words] at h
  · simp [v4Words] at h
  · simp only [v4Words] at h
    split at h
    · rename_i hall
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq] at hall
      simp only [Option.some.injEq] at h
      subst h
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      omega
    · simp at h
  · simp [v4Words] at h

theorem mapM_flatten_lt {α : Type} (f : α → Option (List Nat)) (B : Nat)
    (hf : ∀ x r, f x = some r → ∀ w ∈ r, w < B) :
    ∀ (L : List α) (R : List (List Nat)), L.mapM f = some R → ∀ w ∈ R.flatten, w < B := by
  intro L
  induction L with
  | nil => intro R h; simp at h; subst h; simp
  | cons x L ih =>
    intro R h w hw
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => rw [hx] at h; simp at h
    | some r =>
      cases hL : L.mapM f with
      | none => rw [hx, hL] at h; simp at h
      | some R' =>
        rw [hx, hL] at h
        simp at h
        subst h
        simp only [List.flatten_cons, List.mem_append] at hw
        rcases hw with hw | hw
        · exact hf x r hx w hw
        · exact ih R' hL w (by simpa using hw)

theorem ipv6SideB_lt (allow : Bool) (z : List UInt8) (ws : List Nat)
    (h : ipv6SideB allow z = some ws) : ∀ w ∈ ws, w < 65536 := by
  unfold ipv6SideB at h
  split at h
  · simp at h; subst h; simp
  · simp only [Option.bind_eq_bind, Option.pure_def] at h
    cases hm : ((splitL [58] z).zipIdx.mapM (fun x => match x with
        | (part, i) => if part.contains 46 = true then
            (if (allow && i + 1 == (splitL [58] z).length) = true then ipv4B part else none)
          else Option.map List.singleton (hexB part))) with
    | none => rw [hm] at h; simp at h
    | some R =>
      rw [hm] at h
      simp at h
      subst h
      apply mapM_flatten_lt _ 65536 _ _ R hm
      rintro ⟨part, i⟩ r hr w hw
      simp only at hr
      split at hr
      · split at hr
        · rw [ipv4B_eq] at hr
          cases hv : (splitL [46] part).mapM Http2Spec.Interface.decimal with
          | none => rw [hv] at hr; simp at hr
          | some vs => rw [hv] at hr; exact v4Words_lt vs r hr w hw
        · simp at hr
      · cases hx : hexB part with
        | none => rw [hx] at hr; simp at hr
        | some v =>
          rw [hx] at hr
          simp at hr
          subst hr
          simp only [List.singleton, List.mem_cons, List.not_mem_nil, or_false] at hw
          rw [hw]
          exact hexB_lt part v hx


theorem ipv6B_lt (y : List UInt8) (ws : List Nat) (h : ipv6B y = some ws) :
    ws.length = 8 ∧ ∀ w ∈ ws, w < 65536 := by
  unfold ipv6B at h
  rcases hs : splitL [58, 58] y with _ | ⟨full, _ | ⟨right0, _ | ⟨x, rest⟩⟩⟩
  · rw [hs] at h; simp at h
  · rw [hs] at h
    dsimp only at h
    simp only [Option.bind_eq_bind] at h
    cases hf : ipv6SideB true full with
    | none => rw [hf] at h; simp at h
    | some fw =>
      rw [hf] at h
      simp only [Option.bind_some] at h
      split at h
      · rename_i h8
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨by simpa using h8, ipv6SideB_lt _ _ _ hf⟩
      · simp at h
  · rw [hs] at h
    dsimp only at h
    simp only [Option.bind_eq_bind] at h
    cases hl : ipv6SideB false full with
    | none => rw [hl] at h; simp at h
    | some left =>
      cases hr : ipv6SideB true right0 with
      | none => rw [hl, hr] at h; simp at h
      | some right =>
        rw [hl, hr] at h
        simp only [Option.bind_some] at h
        split at h
        · rename_i hlt
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨by simp; omega, ?_⟩
          intro w hw
          simp only [List.mem_append, List.mem_replicate] at hw
          rcases hw with (hw | ⟨_, hw⟩) | hw
          · exact ipv6SideB_lt _ _ _ hl w hw
          · omega
          · exact ipv6SideB_lt _ _ _ hr w hw
        · simp at h
  · rw [hs] at h; simp at h


/-! ## How long an origin key is -/

theorem colonWords_length (l : List Nat) (h : ∀ y ∈ l, y < 65536) :
    (colonWords l).length ≤ 6 * l.length := by
  induction l with
  | nil => simp [colonWords]
  | cons y l ih =>
    rw [colonWords_cons, List.length_cons, List.length_append, List.length_cons]
    have h1 := (Http2EnginePort.hexText_length y (h y List.mem_cons_self)).2
    have h2 := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    omega

/-- `canonicalHost` writes at most two octets per octet, or the 49 octets
of an IPv6 literal's eight words. -/
theorem hostB_length (x : List UInt8) : (hostB x).length ≤ 2 * x.length + 49 := by
  unfold hostB
  split
  · cases hv : ipv6B ((x.drop 1).dropLast) with
    | none => exact le_trans (latin1_length x) (by omega)
    | some ws =>
      obtain ⟨h8, hlt⟩ := ipv6B_lt _ ws hv
      rcases ws with _ | ⟨w0, rest⟩
      · simp at h8
      · simp only []
        rw [ascii_append, ascii_append, ascii_open, ascii_close, ascii_intercalate]
        have h1 := (Http2EnginePort.hexText_length w0 (hlt w0 List.mem_cons_self)).2
        have h2 := colonWords_length rest (fun z hz => hlt z (List.mem_cons_of_mem _ hz))
        simp only [List.length_cons] at h8
        simp only [List.length_append, List.length_singleton]
        omega
  · exact le_trans (latin1_length x) (by omega)

/-- RFC 3986 section 6.2.3: an origin key is at most two octets per octet
of the authority, plus 52. -/
theorem keyB_length (S A : List UInt8) : (keyB S A).length ≤ 2 * A.length + 52 := by
  have hn : (lower (percentNormalize A)).length ≤ A.length := by
    rw [lower_length]; exact pn_length A
  unfold keyB
  dsimp only
  generalize lower (percentNormalize A) = n at hn ⊢
  split
  · rename_i h p hs
    have hsep : (if (n.head? == some 91) = true then [93, 58] else [58] : List UInt8) ≠ [] := by
      split <;> simp
    have h2 := splitL_two _ h p n hsep hs
    have hh : (hostB (if (n.head? == some 91) = true then h ++ [93] else h)).length ≤
        2 * h.length + 51 := by
      have := hostB_length (if (n.head? == some 91) = true then h ++ [93] else h)
      by_cases hb : (n.head? == some 91) = true
      · simp only [hb, ↓reduceIte, List.length_append, List.length_singleton] at this ⊢
        omega
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at this ⊢
        omega
    have hsl : 1 ≤ (if (n.head? == some 91) = true then [93, 58] else [58] : List UInt8).length := by
      split <;> simp
    split
    · omega
    · split
      · rename_i k hk
        have := decimal_toString_le p k hk
        simp only [List.length_append, ascii_colon, List.length_singleton]
        omega
      · omega
  · have := hostB_length n; omega

/-- The scratch one origin key takes is at most three octets per octet of
the authority, plus 52. -/
theorem keyRoom_le (S v : List UInt8) : keyRoom S v ≤ 3 * v.length + 52 := by
  unfold keyRoom
  have h1 : (lower (percentNormalize v)).length ≤ v.length := by
    rw [lower_length]; exact pn_length v
  have h2 := keyB_length S v
  omega


/-! ## Two field values take distinct octets -/

theorem decode_sum : ∀ (L : List (Nat × Nat)) (bs : List UInt8),
    ((decode bs L).map (fun f => f.name.length + f.value.length)).sum ≤ bs.length
  | [], _ => by simp [decode]
  | (n, v) :: rest, bs => by
    have := decode_sum rest ((bs.drop n).drop v)
    simp only [decode, List.map_cons, List.sum_cons, List.length_take, List.length_drop] at this ⊢
    omega

theorem value_le (fs : List Http2Spec.Interface.Field) (nm : String) (h : List UInt8)
    (hh : h ∈ Http2Spec.Interface.values fs nm) :
    h.length ≤ (fs.map (fun f => f.value.length)).sum := by
  induction fs with
  | nil => simp [Http2Spec.Interface.values] at hh
  | cons f fs ih =>
    rw [values_cons] at hh
    rw [List.map_cons, List.sum_cons]
    simp only [List.mem_append] at hh
    rcases hh with hh | hh
    · split at hh
      · simp at hh; subst hh; omega
      · simp at hh
    · have := ih hh; omega

theorem two_values (fs : List Http2Spec.Interface.Field) (n1 n2 : String)
    (hne : ascii n1 ≠ ascii n2) (a h : List UInt8)
    (ha : a ∈ Http2Spec.Interface.values fs n1) (hh : h ∈ Http2Spec.Interface.values fs n2) :
    a.length + h.length ≤ (fs.map (fun f => f.value.length)).sum := by
  induction fs with
  | nil => simp [Http2Spec.Interface.values] at ha
  | cons f fs ih =>
    rw [values_cons] at ha hh
    rw [List.map_cons, List.sum_cons]
    simp only [List.mem_append] at ha hh
    rcases ha with ha | ha <;> rcases hh with hh | hh
    · split at ha <;> split at hh
      · rename_i h1 h2
        simp only [beq_iff_eq] at h1 h2
        exact absurd (h1.symm.trans h2) hne
      · simp at hh
      · simp at ha
      · simp at ha
    · split at ha
      · simp at ha; subst ha
        have := value_le fs n2 h hh; omega
      · simp at ha
    · split at hh
      · simp at hh; subst hh
        have := value_le fs n1 a ha; omega
      · simp at hh
    · have := ih ha hh; omega

theorem one_mem (fs : List Http2Spec.Interface.Field) (nm : String) (a : List UInt8)
    (h : Http2Spec.Interface.one fs nm = some a) : a ∈ Http2Spec.Interface.values fs nm := by
  unfold Http2Spec.Interface.one at h
  split at h
  · rename_i v hv; simp at h; subst h; rw [hv]; simp
  · simp at h

theorem values_sum_le (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) :
    ((Http2EngineClassify.fieldsOf o l).map (fun f => f.value.length)).sum ≤ o.val.length := by
  have := decode_sum (l.val.map fun x => (x.name.val, x.value.val)) (o.val.map octet)
  rw [List.length_map] at this
  refine le_trans ?_ this
  unfold Http2EngineClassify.fieldsOf
  generalize decode (o.val.map octet) (l.val.map fun x => (x.name.val, x.value.val)) = fs
  induction fs with
  | nil => simp
  | cons f fs ih => simp only [List.map_cons, List.sum_cons]; omega

/-- RFC 9113 section 8.3.1 and RFC 3986 section 6.2: three octets of
scratch per octet of the field list, plus 128, hold the origin keys
`classify` compares (`RequestRoom`). -/
theorem requestRoom_of (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths) (n : Nat)
    (hn : 3 * o.val.length + 128 ≤ n) :
    RequestRoom (Http2EngineClassify.fieldsOf o l) n := by
  intro sc a _ ha
  have hamem := one_mem _ _ a ha
  have hsum := values_sum_le o l
  have hka := keyRoom_le sc a
  have hal := value_le _ _ a hamem
  refine ⟨by omega, fun h hh => ?_⟩
  have hkh := keyRoom_le sc h
  have := two_values _ ":authority" "host" (by decide +kernel) a h hamem hh
  omega


/-- `classify_request_spec` with its scratch hypothesis discharged by size:
scratch of at least three octets per octet of the field list, plus 128,
as the engine allocates it at `new` for the field budget. -/
theorem classify_request_sized (o : Slice U8) (l : Slice fictionet_engine_http2.FieldLengths)
    (scratch : Slice U8) (c : Http2Spec.Connection) (sending : Bool) (id : Nat) (promise : Bool)
    (hsite : Http2Spec.Interface.sectionSite c sending id promise = .request)
    (hmax : 2 * o.val.length + 2 ≤ Usize.max) (hsmax : scratch.val.length + 2 ≤ Usize.max)
    (hsize : 3 * o.val.length + 128 ≤ scratch.val.length) :
    ∃ r s', fictionet_engine_http2.fields.classify o l .Request scratch = ok (r, s') ∧
      ClassifiedIs r (Http2Spec.Interface.classify c sending id promise
        (Http2EngineClassify.fieldsOf o l)) ∧ s'.val.length = scratch.val.length :=
  classify_request_spec o l scratch c sending id promise hsite hmax hsmax
    (requestRoom_of o l _ hsize)

end Http2EngineRoom

#print axioms Http2EngineRoom.keyRoom_le
#print axioms Http2EngineRoom.requestRoom_of
#print axioms Http2EngineRoom.classify_request_sized
