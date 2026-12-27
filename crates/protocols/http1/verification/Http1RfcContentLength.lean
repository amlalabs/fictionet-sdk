import Http1RfcCl
import Http1RfcHeadFields

/-! # `field::content_length`, the lines of a field

The outer loop of `content_length` walks the lines of the Content-Length
field through the rows' chain and reads each with the inner loop
(`Http1RfcCl.inner_spec`), the comma between two lines implied. `outer_spec`
says what it computes: the values of the list the lines make together
(`Ojoin`), which `O_join` shows is what the recipient's list parser reads
from the combined value (RFC 9110 5.3, 5.6.1). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref
open Http1Bridge (wadd_val wsub_val)
open Http1Bridge.Field (DigitsMean seg)
open Http1Bridge.Head (plusOne)

set_option autoImplicit false

namespace Http1Rfc.Cl

/-- The values of the lines of a field read one after the other, a comma
between two. -/
def Ojoin : List Bytes → Option (List Nat)
  | [] => some []
  | l :: ls => (O l).bind (fun a => (Ojoin ls).map (a ++ ·))

theorem O_join (v1 : Bytes) (rest : List Bytes) (hn : ∀ l ∈ v1 :: rest, NoEndWs l) :
    O (v1 ++ Http1Rfc.joinVals rest) = Ojoin (v1 :: rest) := by
  induction rest generalizing v1 with
  | nil =>
    simp only [Http1Rfc.joinVals, List.append_nil, Ojoin]
    cases O v1 <;> simp
  | cons w ws ih =>
    rw [Http1Rfc.joinVals, List.cons_append,
      (split _ v1 _ (Nat.le_refl _) (hn v1 (List.mem_cons_self ..))).1,
      ih w (fun l hl => hn l (List.mem_cons_of_mem _ hl))]
    rfl

theorem outer_invalid (sec : Slice U8) (rows : Slice http1.lines.Row) (next lines members : Usize)
    (equal whole : Bool) (kept : http1.field.Digits) (bound : Bool) :
    http1.field.content_length_loop0 sec rows next lines members false equal whole kept bound =
      ok (lines, members, false, equal, whole, kept) := by
  rw [http1.field.content_length_loop0]
  simp

theorem outer_end (sec : Slice U8) (rows : Slice http1.lines.Row) (next lines members : Usize)
    (equal whole : Bool) (kept : http1.field.Digits) (bound : Bool) (h : next.val = 0) :
    http1.field.content_length_loop0 sec rows next lines members true equal whole kept bound =
      ok (lines, members, true, equal, whole, kept) := by
  have : next = 0#usize := UScalar.eq_of_val_eq (by simpa using h)
  subst this
  rw [http1.field.content_length_loop0]
  simp

/-- One line of the field: the inner loop over its value. -/
theorem line_spec (sec : Slice U8) (row : http1.lines.Row)
    (h1 : row.value_start.val ≤ row.value_end.val) (h2 : row.value_end.val ≤ sec.val.length)
    (hne : NoEndWs (seg sec.val row.value_start.val row.value_end.val))
    (hws : startsWs (seg sec.val row.value_start.val row.value_end.val) = false)
    (members : Usize) (equal whole : Bool) (kept : http1.field.Digits) (bound : Bool)
    (vals : List Nat) (hh : Holds sec members equal kept vals)
    (hm : members.val + (row.value_end.val - row.value_start.val) ≤ Usize.max) :
    ∃ line res, http1.class.part sec 0#usize (UScalar.cast .Usize row.value_end) = ok line ∧
      http1.field.content_length_loop0_loop0 sec members true equal whole kept true bound
        (UScalar.cast .Usize row.value_start) (UScalar.cast .Usize row.value_end) line
        (UScalar.cast .Usize row.value_start) = ok res ∧
      match O (seg sec.val row.value_start.val row.value_end.val) with
      | none => res.2.1 = false
      | some ns => res.2.1 = true ∧ Holds sec res.1 res.2.2.1 res.2.2.2.2 (vals ++ ns) ∧
          res.2.2.2.1 = (if vals = [] ∧ ns ≠ [] then
            (seg sec.val row.value_start.val row.value_end.val).all isDigit else whole) := by
  have c1 := Http1Bridge.Head.cast32 row.value_start
  have c2 := Http1Bridge.Head.cast32 row.value_end
  obtain ⟨line, hl, hlv⟩ := Http1Bridge.part_spec sec 0#usize (UScalar.cast .Usize row.value_end)
  have hline : line.val = sec.val.take (UScalar.cast .Usize row.value_end : Usize).val := by
    rw [hlv, Http1Bridge.Field.range_eq _ (by simp) (by rw [c2]; exact h2)]
    simp
  have hseg : specBytes (line.val.drop (UScalar.cast .Usize row.value_start : Usize).val) =
      seg sec.val row.value_start.val row.value_end.val := by
    rw [hline, c1, c2, Http1Bridge.Field.seg_eq _ h1 h2, Http1Bridge.specBytes_drop']
  obtain ⟨res, hres, hm2⟩ := inner_spec sec _ _ line hline (by rw [c2]; exact h2) _ _ members
    equal whole kept true bound vals (Nat.le_refl _) (by rw [c1, c2]; exact h1) (Nat.le_refl _)
    (by rw [hseg]; exact hne) (fun _ _ => by rw [hseg]; exact hws) hh (by rw [c1, c2]; omega)
  refine ⟨line, res, hl, hres, ?_⟩
  rw [hseg] at hm2
  simp only [↓reduceIte] at hm2
  cases ho : O (seg sec.val row.value_start.val row.value_end.val) with
  | none => rw [ho] at hm2; exact hm2
  | some ns =>
    rw [ho] at hm2
    obtain ⟨hv, hh2, hw⟩ := hm2
    refine ⟨hv, hh2, ?_⟩
    rw [hw]
    by_cases hc : vals = [] ∧ ns ≠ []
    · rw [if_t hc, if_t hc]
      cases (seg sec.val row.value_start.val row.value_end.val).all isDigit <;> simp
    · rw [if_f hc, if_f hc]

/-- The outer loop over the chain of rows `ks`. -/
theorem outer_spec (sec : Slice U8) (rows : Slice http1.lines.Row) (val : Nat → Bytes) :
    ∀ (ks : List Nat) (next lines members : Usize) (equal whole : Bool)
      (kept : http1.field.Digits) (bound : Bool) (vals : List Nat),
      next.val = plusOne ks.head? →
      (∀ i k, ks[i]? = some k → ∃ row, rows.val[k]? = some row ∧
        row.next.val = plusOne ks[i + 1]? ∧
        row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ sec.val.length ∧
        seg sec.val row.value_start.val row.value_end.val = val k) →
      (∀ k ∈ ks, NoEndWs (val k) ∧ startsWs (val k) = false) →
      Holds sec members equal kept vals →
      lines.val + ks.length + members.val + (ks.map (fun k => (val k).length)).sum ≤ Usize.max →
      ∃ res, http1.field.content_length_loop0 sec rows next lines members true equal whole kept
          bound = ok res ∧
        match Ojoin (ks.map val) with
        | none => res.2.2.1 = false
        | some ns => res.2.2.1 = true ∧ res.1.val = lines.val + ks.length ∧
            Holds sec res.2.1 res.2.2.2.1 res.2.2.2.2.2 (vals ++ ns) ∧
            ∀ k, ks = [k] → res.2.2.2.2.1 = (if vals = [] ∧ ns ≠ [] then (val k).all isDigit
              else whole) := by
  intro ks
  induction ks with
  | nil =>
    intro next lines members equal whole kept bound vals hnext _ _ hh _
    rw [outer_end sec rows next lines members equal whole kept bound (by simpa [plusOne] using hnext)]
    refine ⟨_, rfl, ?_⟩
    simp only [List.map_nil, Ojoin, List.append_nil, List.length_nil, Nat.add_zero]
    exact ⟨by trivial, by trivial, hh, fun k hk => by cases hk⟩
  | cons k ks ih =>
    intro next lines members equal whole kept bound vals hnext hch hval hh hm
    obtain ⟨row, hr, hrn, h1, h2, hv⟩ := hch 0 k rfl
    have hnv : next.val = k + 1 := by simpa [plusOne] using hnext
    have hne0 : (next != 0#usize) = true := by
      have : next ≠ 0#usize := fun e => by rw [e] at hnv; simp at hnv
      simpa using this
    obtain ⟨hne, hws⟩ := hval k (List.mem_cons_self ..)
    rw [← hv] at hne hws
    have hlen : (row.value_end.val - row.value_start.val) = (val k).length := by
      rw [← hv, Http1Bridge.Field.seg_length _ h1 h2]
    obtain ⟨line, res1, hl, hres1, hm1⟩ := line_spec sec row h1 h2 hne hws members equal
      whole kept bound vals hh (by simp at hm; omega)
    have hi : (core.num.Usize.wrapping_sub next 1#usize).val = k := by
      rw [wsub_val _ _ (by have : (1#usize : Usize).val = 1 := rfl; omega), hnv]
      rfl
    obtain ⟨l1, hl1⟩ : ∃ l1, l1 = core.num.Usize.wrapping_add lines 1#usize := ⟨_, rfl⟩
    have hl1v : l1.val = lines.val + 1 := by
      rw [hl1]; exact wadd_val _ _ (by simp at hm; simp; omega)
    rw [http1.field.content_length_loop0]
    simp only [hne0, Bool.true_and, ↓reduceIte, bind_ok, lift, Http1Bridge.Head.row_eq, hi, hr,
      Option.getD_some, hl, hres1, ← hl1]
    rw [hv] at hm1
    simp only [List.map_cons, Ojoin]
    cases ho : O (val k) with
    | none =>
      rw [ho] at hm1
      obtain ⟨a, b, c, d, e⟩ := res1
      simp only at hm1
      subst hm1
      simp only [Aeneas.Std.uncurry_apply_pair, outer_invalid]
      exact ⟨_, rfl, rfl⟩
    | some ns1 =>
      rw [ho] at hm1
      obtain ⟨hv1, hh1, hw1⟩ := hm1
      obtain ⟨a, b, c, d, e⟩ := res1
      simp only at hv1 hh1 hw1
      subst hv1
      simp only [Aeneas.Std.uncurry_apply_pair, Option.bind_some]
      have hc32 := Http1Bridge.Head.cast32 row.next
      cases ks with
      | nil =>
        rw [outer_end sec rows _ l1 a c d e false (by rw [hc32, hrn]; rfl)]
        refine ⟨_, rfl, ?_⟩
        simp only [List.map_nil, Ojoin, Option.map_some, List.append_nil, List.length_cons,
          List.length_nil]
        refine ⟨by trivial, by rw [hl1v], hh1, fun k' hk' => ?_⟩
        simp only [List.cons.injEq, and_true] at hk'
        subst hk'
        rw [hw1]
      | cons k2 ks2 =>
        have hcount := hh1.count
        obtain ⟨res, hres, hm2⟩ := ih (UScalar.cast .Usize row.next) l1 a c d e false (vals ++ ns1)
          (by rw [hc32, hrn]; rfl)
          (fun i k' hk => by simpa using hch (i + 1) k' (by simpa using hk))
          (fun k' hk' => hval k' (List.mem_cons_of_mem _ hk'))
          hh1 (by
            have hns : ns1.length ≤ (val k).length := O_len _ _ ho
            simp only [List.map_cons, List.sum_cons, List.length_cons] at hm ⊢
            rw [hl1v, hcount, List.length_append]
            have := hh.count
            omega)
        refine ⟨res, hres, ?_⟩
        cases ho2 : Ojoin ((k2 :: ks2).map val) with
        | none => rw [ho2] at hm2; simp only [Option.map_none]; exact hm2
        | some ns2 =>
          rw [ho2] at hm2
          obtain ⟨hv2, hl2, hh2, -⟩ := hm2
          simp only [Option.map_some]
          refine ⟨hv2, by rw [hl2, hl1v]; simp; omega, by simpa using hh2, fun k' hk' => ?_⟩
          simp at hk'

/-! ## The spec's Content-Length, in the list parser's terms -/

theorem opt_eq {α : Type} (a b : Option α) (h : ∀ x, a = some x ↔ b = some x) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact absurd ((h y).mpr rfl) (by simp)
  | some x => exact ((h x).mp rfl).symm

theorem clOf_eq (ch : Choices) (v : Bytes) : contentLengthOf ch v =
    match scanDecElem v with
    | some (n, []) => .value n
    | _ => clRepeated ch (G v) := by
  have he : clElems (scanDecElem v) v = G v :=
    opt_eq _ _ fun ns => (Fields.clElems_iff v ns).trans (Fields.clList_iff v ns).symm
  unfold contentLengthOf
  simp only [he]
  cases scanDecElem v with
  | none => rfl
  | some p =>
    obtain ⟨n, rest⟩ := p
    cases rest <;> rfl

theorem dw_all (p : Http1Spec.Byte → Bool) : ∀ l : Bytes, l.all p = true → l.dropWhile p = []
  | [], _ => rfl
  | x :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.dropWhile_cons_of_pos h.1]
    exact dw_all p r h.2

theorem tw_all (p : Http1Spec.Byte → Bool) : ∀ l : Bytes, l.all p = true → l.takeWhile p = l
  | [], _ => rfl
  | x :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.takeWhile_cons_of_pos h.1, tw_all p r h.2]

theorem scan_digits (v : Bytes) (hne : v ≠ []) (hall : v.all isDigit = true) :
    scanDecElem v = some (decValue v, []) := by
  rw [Fields.scanDecElem_eq, tw_all _ _ hall, dw_all _ _ hall]
  cases v with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

theorem whole_digits (v : Bytes) :
    (v ≠ [] ∧ v.all isDigit = true) ↔ ∃ n, scanDecElem v = some (n, []) := by
  constructor
  · rintro ⟨hne, hall⟩
    exact ⟨_, scan_digits v hne hall⟩
  · rintro ⟨n, h⟩
    exact (Fields.digits_iff v).mp ((Fields.scanDecElem_whole v n [] h).1.mpr rfl)

theorem digit_not_comma' : ∀ x : Http1Spec.Byte, isDigit x = true → x ≠ bComma := by decide

theorem digit_not_ws' : ∀ x : Http1Spec.Byte, isDigit x = true → isWsp x = false := by decide

theorem O_digits (v : Bytes) (hne : v ≠ []) (hall : v.all isDigit = true) :
    O v = some [decValue v] := by
  cases v with
  | nil => exact absurd rfl hne
  | cons x r =>
    have hx : isDigit x = true := by simp only [List.all_cons, Bool.and_eq_true] at hall; exact hall.1
    unfold O
    rw [List.dropWhile_cons_of_neg (by simp [digit_not_ws' x hx]),
      G_elem x r (digit_not_comma' x hx) (digit_not_ws' x hx), scan_digits _ hne hall]
    rfl

theorem field_value_ok (l : Bytes) (f : Field) (h : parseFieldLine l = some f) :
    fieldValueB f.value = true := by
  have hs : (parseFieldLine l).isSome = true := by rw [h]; rfl
  obtain ⟨hname, hall⟩ := (parse_isSome_iff l).mp hs
  have hafter : (afterColon l).all valueOctet = true := by
    unfold afterColon
    exact List.all_eq_true.mpr fun x hx =>
      List.all_eq_true.mp hall x
        (((List.drop_sublist 1 _).trans (List.dropWhile_sublist _)).subset hx)
  rw [parseFieldLine_of_shape hname hafter] at h
  cases h
  exact fieldValueB_trim hafter

theorem trimmed_of_fv (v : Bytes) (h : fieldValueB v = true) : NoEndWs v ∧ startsWs v = false := by
  refine ⟨fun y hy => ?_, fieldValueB_starts h⟩
  have he := fieldValueB_ends h
  rw [List.getLast?_eq_head?_reverse] at hy
  cases hr : v.reverse with
  | nil => rw [hr] at hy; cases hy
  | cons z zs =>
    rw [hr] at hy he
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy
    exact he

end Http1Rfc.Cl

namespace Http1Rfc

open Cl

theorem CONTENT_LENGTH_val : http1.field.CONTENT_LENGTH.val = 2 :=
  Http1Bridge.Field.CONTENT_LENGTH_val

theorem lower_CL : lowerBytes (str "Content-Length") = str "content-length" := by decide +kernel

theorem knownRef_cl (nm : Bytes) :
    (Http1Bridge.Field.knownRef nm).val = 2 ↔ ciEq nm (str "Content-Length") = true := by
  rw [knownRef_val, ciEq, lower_CL, beq_iff_eq]
  generalize lowerBytes nm = l
  split_ifs <;> first | (subst_vars; decide +kernel) | simp_all

theorem clOf_whole (ch : Choices) (v : Bytes) (h1 : v ≠ []) (h2 : v.all isDigit = true) :
    contentLengthOf ch v = .value (decValue v) := by
  rw [clOf_eq, scan_digits v h1 h2]

theorem clOf_not_whole (ch : Choices) (v : Bytes) (h : ¬ (v ≠ [] ∧ v.all isDigit = true)) :
    contentLengthOf ch v = clRepeated ch (G v) := by
  rw [clOf_eq]
  cases hs : scanDecElem v with
  | none => rfl
  | some p =>
    obtain ⟨n, rest⟩ := p
    cases rest with
    | nil => exact absurd ((whole_digits v).mpr ⟨n, hs⟩) h
    | cons _ _ => rfl

theorem sum_len_succ : ∀ l : List Bytes,
    (l.map (fun v => v.length + 1)).sum = l.length + (l.map List.length).sum
  | [] => rfl
  | v :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_len_succ l]
    omega

theorem comma_mem_join (w : Bytes) (ws : List Bytes) : bComma ∈ Http1Rfc.joinVals (w :: ws) := by
  simp [Http1Rfc.joinVals]

/-- RFC 9110 8.6, 5.3; RFC 9112 6.3 item 5: over a field section the strict
recipient accepts, `field::content_length` at the section's first
Content-Length line reads the field as the recipient's `ContentLength` does
for a recipient that rejects a list of equal values (`repeatedCl`): absent
exactly when the field is; a single value, reported as it is when at most
`most` and as exceeding `most` otherwise; a valid list of one repeated value
as rejected; anything else as invalid. The lines, with a comma for each, fit
in a `usize`. -/
theorem content_length_recv (sec : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (ch : Choices) (hch : StrictLines ch) (hrep : ch.repeatedCl = .reject) (afterStart : Bool)
    (fls : List Bytes)
    (hlen : count.val ≤ rows.val.length) (hsmall : count.val < 2 ^ 32)
    (hn : fls.length = count.val)
    (hrows : ∀ k, k < count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ sec.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((sec.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x))
    (hfit : (fls.map List.length).sum + fls.length ≤ Usize.max) (most : U64) :
    ∃ (out : http1.head.Section) (rows' : Slice http1.lines.Row) (cl : Usize),
      http1.head.field_section sec rows count = ok (out, rows') ∧
      http1.head.first_of out http1.field.CONTENT_LENGTH = ok cl ∧
      ∀ (fs : List Field), RecvFieldSection ch afterStart false fls fs →
        ∃ r, http1.field.content_length sec rows' cl most = ok r ∧
          match r with
          | .Absent => ContentLength ch fs .absent
          | .Value n => ContentLength ch fs (.value n.val) ∧ n.val ≤ most.val
          | .Exceeds => ∃ n, ContentLength ch fs (.value n) ∧ most.val < n
          | .Repeated => ContentLength ch fs .rejected
          | .Invalid => ContentLength ch fs .invalid := by
  obtain ⟨out, rows', s, r, hsec, hsi, hra, hfs⟩ :=
    section_spec sec rows count ch hch afterStart fls hlen hsmall hn hrows
  obtain ⟨cl, hcl, hclv⟩ := first_cast out http1.field.CONTENT_LENGTH
  refine ⟨out, rows', cl, hsec, hcl, ?_⟩
  intro fs hrecv
  obtain ⟨hlen', hl, he, -⟩ := hfs fs hrecv
  rw [← hlen'] at hsi hra
  obtain ⟨-, -, -, -, ks, hfirst, hvals, hchain⟩ := section_known sec rows rows' s r out fs hsi hra
    hl 2 (str "Content-Length") (by decide) (by decide) knownRef_cl
  rw [CONTENT_LENGTH_val, hfirst] at hclv
  simp only [contentLengthF_iff]
  unfold contentLengthF
  -- each value is trimmed
  have htrim : ∀ k : Nat, NoEndWs ((fs[k]?.map (fun f : Field => f.value)).getD []) ∧
      startsWs ((fs[k]?.map (fun f : Field => f.value)).getD []) = false := by
    intro k
    by_cases hk : k < fs.length
    · obtain ⟨l, -, hp⟩ := each2_getElem he k fs[k] (List.getElem?_eq_getElem hk)
      rw [List.getElem?_eq_getElem hk]
      exact trimmed_of_fv _ (field_value_ok l _ hp)
    · rw [List.getElem?_eq_none (by omega)]
      exact ⟨fun y hy => (by cases hy), rfl⟩
  cases ks with
  | nil =>
    have h0 : cl = 0#usize := UScalar.eq_of_val_eq (by simpa [plusOne] using hclv)
    have hnone : combinedValue fs (str "Content-Length") = none :=
      (combined_none _ _).mpr (by rw [hvals]; rfl)
    unfold http1.field.content_length
    rw [hnone]
    simp [h0]
  | cons k0 ks' =>
    -- the combined value
    obtain ⟨v, hv⟩ : ∃ v, v = (fs[k0]?.map (fun f : Field => f.value)).getD [] ++
        Http1Rfc.joinVals (ks'.map (fun (k : Nat) => (fs[k]?.map (fun f : Field => f.value)).getD [])) := ⟨_, rfl⟩
    have hcomb : combinedValue fs (str "Content-Length") = some v := by
      unfold combinedValue
      simp only [hvals, List.map_cons, foldl_join, hv]
    rw [hcomb]
    simp only
    have hjoin : Ojoin ((k0 :: ks').map (fun (k : Nat) => (fs[k]?.map (fun f : Field => f.value)).getD [])) = O v := by
      rw [hv, O_join]
      · rfl
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact (htrim k0).1
        · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hl
          exact (htrim k).1
    have hsv : startsWs v = false := by
      rw [hv]
      cases h0 : (fs[k0]?.map (fun f : Field => f.value)).getD [] with
      | cons x t =>
        have := (htrim k0).2
        rw [h0] at this
        exact this
      | nil =>
        cases ks' with
        | nil => rfl
        | cons k1 ks2 => rfl
    have hGO : G v = O v := by
      unfold O
      cases v with
      | nil => rfl
      | cons x t =>
        rw [List.dropWhile_cons_of_neg (by simpa [startsWs] using hsv)]
    have hvlen := combined_length fs fls _ v he hcomb
    have hjl : v.length + 1 = (k0 :: ks').length +
        (((k0 :: ks').map (fun (k : Nat) => (fs[k]?.map (fun f : Field => f.value)).getD [])).map
          List.length).sum := by
      have := congrArg List.length (combined_join fs _ v hcomb)
      rw [List.length_cons, joinVals_length, sum_len_succ, hvals, List.length_map] at this
      exact this
    have hb : (0#usize : Usize).val + (k0 :: ks').length + (0#usize : Usize).val +
        ((k0 :: ks').map (fun (k : Nat) =>
          ((fs[k]?.map (fun f : Field => f.value)).getD []).length)).sum ≤ Usize.max := by
      have h0 : (0#usize : Usize).val = 0 := by simp
      rw [List.map_map] at hjl
      rw [h0]
      have : ((k0 :: ks').map (List.length ∘ fun (k : Nat) =>
          (fs[k]?.map (fun f : Field => f.value)).getD [])) =
          (k0 :: ks').map (fun (k : Nat) =>
            ((fs[k]?.map (fun f : Field => f.value)).getD []).length) := rfl
      rw [this] at hjl
      omega
    have hcl0 : ¬ cl = 0#usize := fun h => by rw [h] at hclv; simp [plusOne] at hclv
    have hh0 : Holds sec 0#usize true ⟨0#usize, 0#usize⟩ [] :=
      ⟨(by simp), (fun n0 h => by cases h), (fun _ => rfl)⟩
    obtain ⟨res, hres, hm⟩ := outer_spec sec rows'
      (fun (k : Nat) => (fs[k]?.map (fun f : Field => f.value)).getD []) (k0 :: ks') cl 0#usize
      0#usize true false ⟨0#usize, 0#usize⟩ true [] hclv hchain (fun k _ => htrim k) hh0 hb
    rw [hjoin] at hm
    unfold http1.field.content_length
    simp only [hcl0, ↓reduceIte, hres, bind_ok]
    obtain ⟨lines, members, valid, equal, whole, kept⟩ := res
    simp only [Aeneas.Std.uncurry_apply_pair]
    have hvk : ks' = [] → v = (fs[k0]?.map (fun f : Field => f.value)).getD [] := by
      intro h; subst h; rw [hv]; simp [Http1Rfc.joinVals]
    have hwhole_of : v ≠ [] → v.all isDigit = true → ks' = [] := by
      intro _ h2
      cases ks' with
      | nil => rfl
      | cons k1 ks2 =>
        exfalso
        have hc : bComma ∈ v := by
          rw [hv]
          exact List.mem_append_right _ (comma_mem_join _ _)
        have := List.all_eq_true.mp h2 bComma hc
        exact absurd this (by decide)
    cases hO : O v with
    | none =>
      rw [hO] at hm
      have hnw : ¬ (v ≠ [] ∧ v.all isDigit = true) := fun ⟨h1, h2⟩ => by
        rw [O_digits v h1 h2] at hO; cases hO
      have hinv : contentLengthOf ch v = .invalid := by
        rw [clOf_not_whole ch v hnw, hGO, hO]; rfl
      split
      · exact ⟨_, rfl, hinv.symm⟩
      · rename_i hc
        exfalso
        apply hc
        simp [show valid = false from hm]
    | some ns =>
      rw [hO] at hm
      obtain ⟨hvalid, hlines, hh, hw⟩ := hm
      dsimp only at hvalid hlines hh hw
      rw [List.nil_append] at hh
      have hmv : members.val = ns.length := hh.count
      have hlv : lines.val = ks'.length + 1 := by
        have h00 : (0#usize : Usize).val = 0 := by simp
        rw [hlines, h00]
        simp
      have hdig : v ≠ [] → v.all isDigit = true →
          ns = [decValue v] ∧ ks' = [] ∧ whole = true := by
        intro h1 h2
        have hks := hwhole_of h1 h2
        have hns : ns = [decValue v] := by
          rw [O_digits v h1 h2] at hO
          exact (Option.some.inj hO).symm
        refine ⟨hns, hks, ?_⟩
        subst hks
        rw [hw k0 rfl, if_t ⟨rfl, by rw [hns]; simp⟩, ← hvk rfl, h2]
      have hfirst_eq : ∀ n0 more, ns = n0 :: more → equal = more.all (· == n0) := by
        intro n0 more hns
        have := (hh.first n0 (by rw [hns]; rfl)).2
        rw [this, hns]
        simp
      split
      · -- invalid, no member, or members of different values
        rename_i hc
        refine ⟨_, rfl, ?_⟩
        show ClResult.invalid = contentLengthOf ch v
        have hnw : ¬ (v ≠ [] ∧ v.all isDigit = true) := fun ⟨h1, h2⟩ => by
          obtain ⟨h3, -, -⟩ := hdig h1 h2
          have he1 := hfirst_eq _ [] h3
          have hm1 : members.val = 1 := by rw [hmv, h3]; rfl
          have hm1' : members ≠ 0#usize := fun e => by rw [e] at hm1; simp at hm1
          simp [hvalid, hm1', he1] at hc
        rw [clOf_not_whole ch v hnw, hGO, hO]
        cases ns with
        | nil => rfl
        | cons n0 more =>
          have he1 := hfirst_eq n0 more rfl
          have hm1' : members ≠ 0#usize := fun e => by
            rw [e] at hmv; simp at hmv
          have hne : more.all (· == n0) = false := by
            have : equal = false := by simpa [hvalid, hm1'] using hc
            rw [← he1, this]
          simp [clRepeated, hne]
      · rename_i hc
        have hvalid' : valid = true := hvalid
        have hm0 : members ≠ 0#usize := fun e => hc (by simp [e])
        have heq : equal = true := by
          cases he : equal
          · exact absurd (by simp [he]) hc
          · rfl
        obtain ⟨n0, more, hns⟩ : ∃ n0 more, ns = n0 :: more := by
          cases ns with
          | nil => exact absurd (UScalar.eq_of_val_eq (by simpa using hmv)) hm0
          | cons n0 more => exact ⟨n0, more, rfl⟩
        have hall : more.all (· == n0) = true := by rw [← hfirst_eq n0 more hns, heq]
        split
        · -- one line, one member, the whole line
          rename_i hwh
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hwh
          obtain ⟨⟨hl1, hm1⟩, hw1⟩ := hwh
          have hl1v : lines.val = 1 := by rw [hl1]; rfl
          have hm1v : members.val = 1 := by rw [hm1]; rfl
          have hks : ks' = [] := List.length_eq_zero_iff.mp (by omega)
          subst hks
          have hmore : more = [] := by
            rw [hns] at hmv
            simp at hmv
            exact List.length_eq_zero_iff.mp (by omega)
          subst hmore
          subst hns
          rw [hw k0 rfl, if_t ⟨rfl, by simp⟩, ← hvk rfl] at hw1
          have hvne : v ≠ [] := by
            intro h0
            rw [h0, show O [] = some [] from rfl] at hO
            cases hO
          have hn0 : n0 = decValue v := by
            rw [O_digits v hvne hw1] at hO
            simpa using hO.symm
          subst hn0
          obtain ⟨hk, -⟩ := hh.first (decValue v) rfl
          obtain ⟨o, hvo, hle, hgt⟩ := value_spec sec kept (decValue v) most hk
          rw [hvo]
          simp only [bind_ok]
          by_cases hlm : decValue v ≤ most.val
          · obtain ⟨x, rfl, hx⟩ := hle hlm
            refine ⟨_, rfl, ?_⟩
            show ClResult.value x.val = contentLengthOf ch v ∧ x.val ≤ most.val
            rw [clOf_whole ch v hvne hw1, hx]
            exact ⟨rfl, hlm⟩
          · rw [hgt (by omega)]
            refine ⟨_, rfl, ?_⟩
            show ∃ n, ClResult.value n = contentLengthOf ch v ∧ most.val < n
            exact ⟨decValue v, (clOf_whole ch v hvne hw1).symm, by omega⟩
        · -- a list of one repeated value
          rename_i hwh
          refine ⟨_, rfl, ?_⟩
          show ClResult.rejected = contentLengthOf ch v
          have hnw : ¬ (v ≠ [] ∧ v.all isDigit = true) := fun ⟨h1, h2⟩ => by
            obtain ⟨h3, h4, h5⟩ := hdig h1 h2
            apply hwh
            subst h4
            have hl1 : lines = 1#usize := UScalar.eq_of_val_eq (by rw [hlv]; rfl)
            have hm1 : members = 1#usize := UScalar.eq_of_val_eq (by rw [hmv, h3]; rfl)
            simp [hl1, hm1, h5]
          rw [clOf_not_whole ch v hnw, hGO, hO, hns]
          simp [clRepeated, hall, hrep]

theorem content_length_zero (sec : Slice U8) (rows : Slice http1.lines.Row) (most : U64) :
    http1.field.content_length sec rows 0#usize most = ok .Absent := by
  unfold http1.field.content_length
  simp

end Http1Rfc