import Http1Reference.Expect.Part1

namespace Http1Spec.Ref

set_option autoImplicit false

namespace Fields

/-- What the sender parser does after an element. -/
def afterElemS {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat) (a : α)
    (rest : Bytes) : Option (List α) :=
  match rest.dropWhile isWsp with
  | [] => if rest.isEmpty then some [a] else none
  | y :: r =>
    if y == bComma then (senderListGo scan fuel (r.dropWhile isWsp)).map (a :: ·)
    else none

theorem senderListGo_succ {α : Type} (scan : Bytes → Option (α × Bytes)) (fuel : Nat)
    (s : Bytes) :
    senderListGo scan (fuel + 1) s =
      match scan s with
      | none => none
      | some (a, rest) => afterElemS scan fuel a rest := by
  rw [senderListGo]
  cases scan s with
  | none => rfl
  | some p => rfl

theorem afterElemS_sound {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (fuel : Nat)
    (ih : ∀ s as, senderListGo scan fuel s = some as →
      ∃ raws, SenderList1 (fun r => ∃ a, R r a) s raws ∧ Each2 R raws as)
    (a : α) (rest : Bytes) (as : List α) (h : afterElemS scan fuel a rest = some as) :
    ∃ as' raws, as = a :: as' ∧ SenderListTail (fun r => ∃ a, R r a) rest raws ∧
      Each2 R raws as' := by
  cases hd : rest.dropWhile isWsp with
  | nil =>
    cases rest with
    | nil =>
      have has : [a] = as := by simpa [afterElemS] using h
      exact ⟨[], [], has.symm, .nil, .nil⟩
    | cons c rest' => simp [afterElemS, hd] at h
  | cons y r =>
    by_cases hy : y = bComma
    · subst hy
      cases hg : senderListGo scan fuel (r.dropWhile isWsp) with
      | none => simp [afterElemS, hd, hg] at h
      | some as' =>
        have has : a :: as' = as := by simpa [afterElemS, hd, hg] using h
        obtain ⟨raws, ⟨x, rest2, es', hs, hp, hT, rfl⟩, hE⟩ := ih _ _ hg
        obtain ⟨w1, w2, h1, h2, hsplit⟩ := comma_split hd
        refine ⟨as', _, has.symm, ?_, hE⟩
        rw [hsplit, hs, ← List.append_assoc]
        exact .cons ((ows_iff _).mpr h1) ((ows_iff _).mpr h2) hp hT
    · have hy' : (y == bComma) = false := by simpa using hy
      simp [afterElemS, hd, hy'] at h

theorem senderListGo_sound {α : Type} {R : Bytes → α → Prop}
    {scan : Bytes → Option (α × Bytes)} (h : ElemScanW R scan) :
    ∀ (fuel : Nat) (s : Bytes) (as : List α), senderListGo scan fuel s = some as →
      ∃ raws, SenderList1 (fun r => ∃ a, R r a) s raws ∧ Each2 R raws as := by
  intro fuel
  induction fuel with
  | zero => intro s as hgo; simp [senderListGo] at hgo
  | succ fuel ih =>
    intro s as hgo
    rw [senderListGo_succ] at hgo
    cases hsc : scan s with
    | none => simp [hsc] at hgo
    | some pr =>
      obtain ⟨a, rest⟩ := pr
      simp only [hsc] at hgo
      obtain ⟨raw, hs, hR, _⟩ := h.sound _ a rest hsc
      obtain ⟨as', raws, rfl, hT, hE⟩ := afterElemS_sound fuel ih a rest as hgo
      exact ⟨raw :: raws, ⟨raw, rest, raws, hs, ⟨a, hR⟩, hT, rfl⟩, .cons hR hE⟩

theorem afterElemS_complete {α : Type} {R : Bytes → α → Prop}
    {scan : Bytes → Option (α × Bytes)} (h : ElemScanW R scan) (fuel : Nat)
    (ih : ∀ s, s.length < fuel → ∀ raws as, SenderList1 (fun r => ∃ a, R r a) s raws →
      Each2 R raws as → senderListGo scan fuel s = some as)
    (a : α) (w rest' : Bytes) (raws : List Bytes) (as' : List α) (hw : w.all isWsp = true)
    (hT : SenderListTail (fun r => ∃ a, R r a) (w ++ rest') raws) (hE : Each2 R raws as')
    (hl : rest'.length ≤ fuel) : afterElemS scan fuel a rest' = some (a :: as') := by
  generalize hrest : w ++ rest' = rest at hT
  cases hT with
  | nil =>
    have hr : rest' = [] := (List.append_eq_nil_iff.mp hrest).2
    subst hr
    cases hE
    simp [afterElemS]
  | @cons w1 w2 x rest2 es hw1 hw2 hp hT' =>
    obtain ⟨hd1, hd2⟩ :=
      sep_drop w1 w2 (x ++ rest2) ((ows_iff _).mp hw1) ((ows_iff _).mp hw2)
    have hd : rest'.dropWhile isWsp = bComma :: (w2 ++ (x ++ rest2)) := by
      rw [← run_skip isWsp w rest' hw, hrest, ← hd1]
      simp [List.append_assoc]
    obtain ⟨a', hR'⟩ := hp
    cases x with
    | nil => exact absurd hR' (h.nonempty a')
    | cons c x' =>
      have hd3 : ((c :: x') ++ rest2).dropWhile isWsp = (c :: x') ++ rest2 := by
        rw [List.cons_append, List.dropWhile_cons, ite_eq_right (by simp [(h.head c x' a' hR').2])]
      have hlen : ((c :: x') ++ rest2).length < fuel := by
        have h2 := length_run_le isWsp rest'
        rw [hd] at h2
        simp only [List.length_append, List.length_cons] at h2 ⊢
        omega
      have hg := ih _ hlen _ _ ⟨c :: x', rest2, es, rfl, ⟨a', hR'⟩, hT', rfl⟩ hE
      rw [hd3] at hd2
      rw [afterElemS, hd]
      simp only [beq_self_eq_true, ite_true, hd2, hg, Option.map_some]

theorem senderListGo_complete {α : Type} {R : Bytes → α → Prop}
    {scan : Bytes → Option (α × Bytes)} (h : ElemScanW R scan) :
    ∀ (fuel : Nat) (s : Bytes), s.length < fuel → ∀ (raws : List Bytes) (as : List α),
      SenderList1 (fun r => ∃ a, R r a) s raws → Each2 R raws as →
      senderListGo scan fuel s = some as := by
  intro fuel
  induction fuel with
  | zero => intro s hl; exact absurd hl (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro s hl raws as hSL hE
    obtain ⟨x, rest, es', rfl, ⟨a0, hR0⟩, hT, rfl⟩ := hSL
    cases hE with
    | @cons _ a _ as' hR hE' =>
      have hne : x ≠ [] := by
        rintro rfl
        exact h.nonempty a hR
      obtain ⟨w, rest', hw, rfl, hsc⟩ := h.complete x a rest hR hne (stail_head hT)
      have hlr : rest'.length ≤ fuel := by
        have h2 : 0 < x.length := List.length_pos_iff.mpr hne
        simp only [List.length_append] at hl
        omega
      rw [senderListGo_succ, hsc]
      exact afterElemS_complete h fuel ih a w rest' es' as' hw hT hE' hlr

/-! ### The expectation scanner -/

/-- expectation, as its name and optional value with parameters. -/
theorem expectation_iff (raw : Bytes) :
    expectation raw ↔ ∃ t, token t ∧ (raw = t ∨ ∃ val p, (token val ∨ quotedString val) ∧
      parameters p ∧ raw = t ++ bEq :: (val ++ p)) := by
  constructor
  · rintro ⟨t, y, rfl, ht, hy⟩
    rcases hy with hy | ⟨e, r2, rfl, he, val, r3, rfl, hval, p, e2, rfl, hp, he2⟩
    · have hy' : y = [] := hy
      subst hy'
      exact ⟨t, ht, .inl (List.append_nil t)⟩
    · have he' : e = [bEq] := he
      have he2' : e2 = [] := he2
      subst he' he2'
      exact ⟨t, ht, .inr ⟨val, p, hval, hp, by simp⟩⟩
  · rintro ⟨t, ht, h | ⟨val, p, hval, hp, h⟩⟩
    · exact ⟨t, [], by rw [h, List.append_nil], ht, .inl rfl⟩
    · exact ⟨t, bEq :: (val ++ p), h, ht, .inr ⟨[bEq], val ++ p, rfl, rfl, val, p, rfl, hval,
        p, [], (List.append_nil p).symm, hp, rfl⟩⟩

/-- A string that holds "=" is not "100-continue" in any case. -/
theorem not_100_of_eq {a : Bytes} (h : bEq ∈ a) : ciEq a (str "100-continue") = false := by
  cases hc : ciEq a (str "100-continue") with
  | false => rfl
  | true =>
    have h1 : lowerBytes a = lowerBytes (str "100-continue") := by simpa [ciEq] using hc
    have h2 : lowerByte bEq ∈ lowerBytes a := List.mem_map_of_mem h
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- An expectation, with whether it is "100-continue". -/
def Exp (raw : Bytes) (b : Bool) : Prop := expectation raw ∧ b = ciEq raw (str "100-continue")

theorem scanExpectation_ok : ElemScanW Exp scanExpectation where
  sound := by
    intro s b rest h
    have hs : s.takeWhile isTchar ++ s.dropWhile isTchar = s := List.takeWhile_append_dropWhile
    simp only [scanExpectation] at h
    by_cases hn : (s.takeWhile isTchar).isEmpty = true
    · rw [ite_eq_left hn] at h; cases h
    · rw [ite_eq_right hn] at h
      have hne : s.takeWhile isTchar ≠ [] := by simpa using hn
      have htok : token (s.takeWhile isTchar) := (token_iff _).mpr ⟨hne, run_all _ _⟩
      cases hd : s.dropWhile isTchar with
      | nil =>
        rw [hd] at h hs
        cases h
        exact ⟨_, hs.symm, ⟨(expectation_iff _).mpr ⟨_, htok, .inl rfl⟩, rfl⟩, hne⟩
      | cons x r =>
        rw [hd] at h hs
        simp only at h
        by_cases hx : (x == bEq) = true
        · rw [ite_eq_left hx] at h
          have hx' : x = bEq := eq_of_beq hx
          subst hx'
          cases hv : scanTokenOrQuoted r with
          | none => rw [hv] at h; cases h
          | some pr =>
            obtain ⟨val, r2⟩ := pr
            rw [hv] at h
            simp only at h
            cases hp : scanParameters r2 with
            | none => rw [hp] at h; cases h
            | some rest' =>
              rw [hp] at h
              cases h
              obtain ⟨p, rfl, hpar⟩ := scanParamsGo_sound _ _ _ hp
              obtain ⟨raw, rfl, hTQ, _⟩ := (scanTokenOrQuoted_iff r val _).mp hv
              have hval : token raw ∨ quotedString raw := by
                rcases hTQ with ⟨h1, _⟩ | hq
                · exact .inl h1
                · exact .inr ⟨val, hq⟩
              refine ⟨s.takeWhile isTchar ++ bEq :: (raw ++ p), ?_,
                ⟨(expectation_iff _).mpr ⟨_, htok, .inr ⟨raw, p, hval, hpar, rfl⟩⟩, ?_⟩, by simp⟩
              · exact hs.symm.trans (by simp)
              · exact (not_100_of_eq (by simp)).symm
        · rw [ite_eq_right hx] at h
          cases h
          exact ⟨_, hs.symm, ⟨(expectation_iff _).mpr ⟨_, htok, .inl rfl⟩, rfl⟩, hne⟩
  complete := by
    intro raw b rest ⟨he, hb⟩ _ hrest
    rw [hb]
    have hstop := after_elem_not_tchar hrest
    obtain ⟨t, ht, hraw | ⟨val, p, hval, hp, hraw⟩⟩ := (expectation_iff raw).mp he
    · rw [hraw]
      obtain ⟨hne, hall⟩ := (token_iff _).mp ht
      obtain ⟨h1, h2⟩ := run_append isTchar t rest hall hstop
      refine ⟨[], rest, rfl, rfl, ?_⟩
      simp only [scanExpectation]
      rw [h1, h2, ite_eq_right (by simpa using hne)]
      cases rest with
      | nil => rfl
      | cons x r =>
        have hx : (x == bEq) = false := by
          rcases after_elem_head hrest x r rfl with rfl | hw
          · decide
          · cases hb : x == bEq with
            | false => rfl
            | true =>
              rw [eq_of_beq hb] at hw
              exact absurd hw (by decide)
        simp only [hx]
        rfl
    · rw [hraw]
      obtain ⟨hne, hall⟩ := (token_iff _).mp ht
      have hshape : t ++ bEq :: (val ++ p) ++ rest = t ++ bEq :: (val ++ (p ++ rest)) := by simp

      obtain ⟨h1, h2⟩ := run_append isTchar t (bEq :: (val ++ (p ++ rest))) hall (by
        intro x r hx
        cases hx
        decide)
      have hs := stop_of_sep hrest
      have hhead := params_stop_head hp hs
      obtain ⟨v, hv⟩ : ∃ v, scanTokenOrQuoted (val ++ (p ++ rest)) = some (v, p ++ rest) := by
        rcases hval with htok | ⟨v, hq⟩
        · exact ⟨val, (scanTokenOrQuoted_iff _ _ _).mpr
            ⟨val, rfl, .inl ⟨htok, rfl⟩, fun _ => hhead⟩⟩
        · exact ⟨v, (scanTokenOrQuoted_iff _ _ _).mpr ⟨val, rfl, .inr hq, fun _ => hhead⟩⟩
      obtain ⟨w, rest', hw, hr, hgo⟩ :=
        scanParamsGo_complete ((p ++ rest).length + 1) p rest hp hs (Nat.lt_succ_self _)
      refine ⟨w, rest', hw, hr, ?_⟩
      have hb : ciEq (t ++ bEq :: (val ++ p)) (str "100-continue") = false :=
        not_100_of_eq (by simp)
      simp only [scanExpectation]
      rw [hshape, h1, h2, ite_eq_right (by simpa using hne)]
      simp only [beq_self_eq_true, ite_true, hv, scanParameters, hgo, Option.map_some, hb]
  head := by
    intro x r b ⟨he, _⟩
    obtain ⟨t, ht, hraw⟩ := (expectation_iff _).mp he
    obtain ⟨hne, hall⟩ := (token_iff _).mp ht
    cases t with
    | nil => exact absurd rfl hne
    | cons y t =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have hxy : x = y := by
        rcases hraw with h | ⟨_, _, _, _, h⟩
        · exact (List.cons.inj h).1
        · exact (List.cons.inj h).1
      subst hxy
      exact ⟨(tchar_not_sep x hall.1).1, (tchar_not_sep x hall.1).2.1⟩
  nonempty := by
    intro b ⟨he, _⟩
    obtain ⟨t, ht, hraw⟩ := (expectation_iff _).mp he
    obtain ⟨hne, _⟩ := (token_iff _).mp ht
    cases t with
    | nil => exact hne rfl
    | cons y t =>
      rcases hraw with h | ⟨_, _, _, _, h⟩
      · cases h
      · cases h

theorem exp_lang : (fun r => ∃ a, Exp r a) = expectation := by
  funext r
  exact propext ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

theorem each2_exp : ∀ es : List Bytes, (∀ e ∈ es, expectation e) →
    Each2 Exp es (es.map (fun e => ciEq e (str "100-continue")))
  | [], _ => .nil
  | e :: es, h =>
    .cons ⟨h e (List.mem_cons_self ..), rfl⟩
      (each2_exp es (fun e' he' => h e' (List.mem_cons_of_mem _ he')))

theorem each2_exp_true {es : List Bytes} {bs : List Bool} (h : Each2 Exp es bs) :
    true ∈ bs → ∃ e ∈ es, ciEq e (str "100-continue") = true := by
  induction h with
  | nil => intro hb; cases hb
  | @cons e b es bs hab _ ih =>
    intro hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨e, List.mem_cons_self .., hab.2.symm⟩
    · obtain ⟨e', he', hc⟩ := ih hb'
      exact ⟨e', List.mem_cons_of_mem _ he', hc⟩

theorem stail_mem {p : Lang} {t : Bytes} {es : List Bytes} (h : SenderListTail p t es) :
    ∀ e ∈ es, p e := by
  induction h with
  | nil => intro e he; cases he
  | @cons w1 w2 x rest es _ _ hx _ ih =>
    intro e' he
    rcases List.mem_cons.mp he with rfl | h2
    · exact hx
    · exact ih e' h2

end Fields

/-! ## The exported statements -/

theorem mediaTypeB_iff (v : Bytes) : mediaTypeB v = true ↔ mediaType v := by
  constructor
  · intro h
    unfold mediaTypeB at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hne : v.takeWhile isTchar ≠ [] := by simpa using h1
    have hv : v.takeWhile isTchar ++ v.dropWhile isTchar = v := List.takeWhile_append_dropWhile
    cases hd : v.dropWhile isTchar with
    | nil => rw [hd] at h2; cases h2
    | cons x r =>
      rw [hd] at h2 hv
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨⟨hx, hst⟩, hp⟩ := h2
      subst hx
      have hstne : r.takeWhile isTchar ≠ [] := by simpa using hst
      have hr : r.takeWhile isTchar ++ r.dropWhile isTchar = r := List.takeWhile_append_dropWhile
      exact ⟨_, _, hv.symm, (Fields.token_iff _).mpr ⟨hne, Fields.run_all _ _⟩,
        [bSlash], r, rfl, rfl, _, _, hr.symm,
        (Fields.token_iff _).mpr ⟨hstne, Fields.run_all _ _⟩,
        _, [], (List.append_nil _).symm, (Fields.scanParams_whole _).mp hp, rfl⟩
  · rintro ⟨t, r1, rfl, ht, e, r2, rfl, he, st, r3, rfl, hst, p, e2, rfl, hp, he2⟩
    have he' : e = [bSlash] := he
    have he2' : e2 = [] := he2
    subst he' he2'
    obtain ⟨htne, htall⟩ := (Fields.token_iff _).mp ht
    obtain ⟨hstne, hstall⟩ := (Fields.token_iff _).mp hst
    obtain ⟨h1, h2⟩ := Fields.run_append isTchar t ([bSlash] ++ (st ++ (p ++ []))) htall (by
      intro x r hx
      cases hx
      decide)
    obtain ⟨h3, h4⟩ := Fields.run_append isTchar st (p ++ []) hstall
      (Fields.params_stop_head hp Fields.stop_nil)
    have hpar : scanParameters (p ++ []) = some [] :=
      (Fields.scanParams_whole _).mpr (by rw [List.append_nil]; exact hp)
    unfold mediaTypeB
    rw [h1, h2]
    simp only [List.singleton_append, beq_self_eq_true, Bool.true_and, h3, h4, hpar,
      Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq]
    exact ⟨htne, hstne, trivial⟩

theorem senderExpectB_iff (v : Bytes) :
    senderExpectB v = true ↔ ∃ es, SenderList expectation v es := by
  unfold senderExpectB senderList
  cases v with
  | nil =>
    constructor
    · intro _
      exact ⟨[], .inl ⟨rfl, rfl⟩⟩
    · intro _
      rfl
  | cons x t =>
    have hif : (x :: t).isEmpty = false := rfl
    simp only [hif, Bool.false_eq_true, ite_false]
    constructor
    · intro h
      cases hs : senderListGo scanExpectation ((x :: t).length + 1) (x :: t) with
      | none => rw [hs] at h; cases h
      | some bs =>
        obtain ⟨raws, hSL, _⟩ := Fields.senderListGo_sound Fields.scanExpectation_ok _ _ _ hs
        rw [Fields.exp_lang] at hSL
        exact ⟨raws, .inr hSL⟩
    · rintro ⟨es, h⟩
      rcases h with ⟨h0, _⟩ | hSL
      · cases h0
      · have hmem : ∀ e ∈ es, expectation e := by
          obtain ⟨x', rest, es', _, hx', hT, rfl⟩ := hSL
          intro e he
          rcases List.mem_cons.mp he with rfl | h2
          · exact hx'
          · exact Fields.stail_mem hT e h2
        rw [← Fields.exp_lang] at hSL
        rw [Fields.senderListGo_complete Fields.scanExpectation_ok _ _ (Nat.lt_succ_self _)
          es _ hSL (Fields.each2_exp es hmem)]
        rfl

theorem hasExpect100B_iff (fs : List Field) : hasExpect100B fs = true ↔ hasExpect100 fs := by
  unfold hasExpect100B hasExpect100
  cases combinedValue fs (str "Expect") with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨v, es, h, _⟩; cases h
  | some v =>
    dsimp only
    constructor
    · intro h
      cases hr : recipientList scanExpectation v with

      | none => rw [hr] at h; cases h
      | some bs =>
        rw [hr] at h
        obtain ⟨raws, hRL, hE⟩ := Fields.recipientListGo_sound Fields.scanExpectation_ok _ _ _ hr
        rw [Fields.exp_lang] at hRL
        exact ⟨v, raws, rfl, hRL, Fields.each2_exp_true hE (by simpa using h)⟩
    · rintro ⟨v', es, h, hRL, e, he, hc⟩
      cases h
      have hmem := Fields.list_mem hRL
      rw [← Fields.exp_lang] at hRL
      have hr : recipientList scanExpectation v =
          some (es.map (fun e => ciEq e (str "100-continue"))) :=
        Fields.recipientListGo_complete Fields.scanExpectation_ok _ _ (Nat.lt_succ_self _)
          es _ hRL (Fields.each2_exp es hmem)
      rw [hr]
      simp only [List.contains_eq_mem, List.mem_map, decide_eq_true_eq]
      exact ⟨e, he, hc⟩

/-! ## Checks

The two checks with a quoted-string use `decide +kernel`: the elaborator's evaluator
reads a quoted-string again for each use of the scanner's result, and the kernel does
not. -/

/-- RFC 9110 8.3: "Content-Type: text/html; charset=ISO-8859-4". -/
example : mediaTypeB (str "text/html; charset=ISO-8859-4") = true := by decide

/-- RFC 9110 8.3.1: the four equivalent forms of its example. -/
example : mediaTypeB (str "text/html;charset=utf-8") = true := by decide

example : mediaTypeB (str "Text/HTML;Charset=\"utf-8\"") = true := by decide +kernel

example : mediaTypeB (str "text/html; charset=\"utf-8\"") = true := by decide +kernel

example : mediaTypeB (str "text/html;charset=UTF-8") = true := by decide

/-- A ";" may be followed by whitespace and no parameter (RFC 9110 5.6.6). -/
example : mediaTypeB (str "text/html; ") = true := by decide

/-- Whitespace belongs to the parameters only before or after a ";". -/
example : mediaTypeB (str "text/html ") = false := by decide

example : mediaTypeB (str "text/html; charset") = false := by decide

example : mediaTypeB (str "text") = false := by decide

/-- RFC 9110 10.1.1: "Expect: 100-continue"; the value ignores case. -/
example : hasExpect100B [⟨str "Expect", str "100-continue"⟩] = true := by decide

example : hasExpect100B [⟨str "expect", str "100-Continue"⟩] = true := by decide

example : hasExpect100B [⟨str "Expect", str "foo=bar; x=y, 100-continue"⟩] = true := by decide

/-- "x" alone is not a parameter (parameter = name "=" value), so this value is
not an Expect list at all. -/
example : hasExpect100B [⟨str "Expect", str "foo=bar; x, 100-continue"⟩] = false := by decide

/-- `a=b; , ...` splits in two ways (`a=b;` or `a=b; `); the answer is the same. -/
example : hasExpect100B [⟨str "Expect", str "a=b; , 100-continue"⟩] = true := by decide

/-- A value may end in the whitespace after a final ";". -/
example : hasExpect100B [⟨str "Expect", str "100-continue, a=b; "⟩] = true := by decide

example : hasExpect100B [⟨str "Expect", str "a=b"⟩] = false := by decide

/-- An expectation with a value is not the 100-continue expectation. -/
example : hasExpect100B [⟨str "Expect", str "100-continue=1"⟩] = false := by decide

example : senderExpectB (str "100-continue") = true := by decide

example : senderExpectB (str "a=b; , c") = true := by decide

example : senderExpectB (str "a=b; ") = true := by decide

/-- A sender generates no empty element, and no whitespace after a value. -/
example : senderExpectB (str "100-continue,") = false := by decide

example : senderExpectB (str "a=b ") = false := by decide

end Http1Spec.Ref
