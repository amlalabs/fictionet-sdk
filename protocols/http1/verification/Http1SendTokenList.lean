import Http1BridgeFieldKnown
import Http1BridgeLines

/-! # Bridge: `send.rs`, the one-row section of a token list

`send::token_list` reads a value as the one-row section `single_row` makes:
the row's value is the whole value. `single_row_joined` says that section
holds the spec octets of the bytes as its combined value. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Rfc.SendTokenList

/-- The row `send::single_row` makes over `bytes`: its value is all of it. -/
def oneRow (bytes : Slice U8) : http1.lines.Row :=
  { http1.lines.Row.EMPTY with value_end := UScalar.cast .U32 (Slice.len bytes) }

theorem single_row_joined (bytes : Slice U8) (hlen : bytes.val.length < 2 ^ 32) :
    ∃ r, http1.send.single_row bytes = ok r ∧
      Http1Bridge.Field.Joined bytes (Array.to_slice r) 1 (Http1Bridge.sb bytes) := by
  have hl : (Slice.len bytes).val = bytes.val.length := by simp [Slice.len]
  have hc : (UScalar.cast .U32 (Slice.len bytes) : U32).val = bytes.val.length := by
    rw [Http1Bridge.Field.cast_u32_usize _ (by rw [hl]; omega), hl]
  have hvs : (oneRow bytes).value_start.val = 0 := by simp [oneRow, Http1BridgeLines.row_EMPTY_eq]
  have hve : (oneRow bytes).value_end.val = bytes.val.length := hc
  have hnx : (oneRow bytes).next.val = 0 := by simp [oneRow, Http1BridgeLines.row_EMPTY_eq]
  refine ⟨Array.make 1#usize [oneRow bytes], ?_, ?_⟩
  · unfold http1.send.single_row
    simp only [lift, bind_ok, oneRow]
  · unfold Http1Bridge.Field.Joined
    have hv : (Array.to_slice (Array.make 1#usize [oneRow bytes])).val = [oneRow bytes] := rfl
    rw [hv]
    have hseg : Http1Bridge.Field.seg bytes.val (oneRow bytes).value_start.val
        (oneRow bytes).value_end.val = Http1Bridge.sb bytes := by
      rw [hvs, hve, Http1Bridge.Field.seg_eq bytes.val (Nat.zero_le _) (le_of_eq rfl)]
      simp [Http1Bridge.sb]
    have hr : [oneRow bytes][0]? = some (oneRow bytes) := rfl
    have ht : Http1Bridge.Field.Tail bytes.val [oneRow bytes] (oneRow bytes).next.val [] := by
      rw [hnx]
      exact Http1Bridge.Field.Tail.last
    have h := Http1Bridge.Field.Tail.line (j := 0) (t := []) (r := oneRow bytes) hr
      (by rw [hvs, hve]; omega) (by rw [hve]) ht
    rw [hseg, List.append_nil] at h
    exact h

#print axioms single_row_joined

open Http1Bridge.Field
open Http1ChunkLine (if_t if_f)

/-! ## The members of a token list

`TokenMembers::member` reads a token, or a protocol when `protocol` is set,
with the field cursor as `field::Protocols` does. It records no span here
(`record` is false), so folding an element keeps the state. -/

/-- `TokenMembers` with `protocol` false reads a token as `scanTokenElem`. -/
theorem tm_token_reads (sec : Slice U8) (rows : Slice http1.lines.Row) :
    MemberReadsOn (fun m => m.protocol = false ∧ m.record = false)
      http1.send.TokenMembers.Insts.Fictionet_proto_http1Http1FieldMember sec rows
      scanTokenElem (fun m _ => m) where
  read := by
    rintro m c x r ⟨hp, hr0⟩ h _ _
    obtain ⟨i, hi, hiv, hseg, hr⟩ := token_spec h
    have key : http1.field.Member.member http1.send.TokenMembers.Insts.Fictionet_proto_http1Http1FieldMember
        m sec rows c =
        (if i = c.at then ok (false, m, { c with «at» := i }) else do
          let i1 ← http1.field.Cursor.peek { c with «at» := i } sec
          ok (true, m, { c with «at» := i })) := by
      show http1.send.TokenMembers.Insts.Fictionet_proto_http1Http1FieldMember.member m sec rows c = _
      unfold http1.send.TokenMembers.Insts.Fictionet_proto_http1Http1FieldMember.member
      rw [hi, bind_ok]
      simp only [lift, bind_ok, hp, hr0, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [key]
    by_cases h0 : (x :: r).takeWhile isTchar = []
    · have hic : i = c.at := UScalar.eq_of_val_eq (by rw [hiv, h0]; rfl)
      rw [if_t hic]
      refine ⟨false, m, _, rfl, by unfold scanTokenElem; simp [h0], fun a rest e => ?_⟩
      unfold scanTokenElem at e
      simp [h0] at e
    have hic : ¬ i = c.at := fun e => h0 (by
      have := congrArg UScalar.val e
      rw [hiv] at this
      exact List.eq_nil_of_length_eq_zero (by omega))
    rw [if_f hic]
    simp only [peek_spec hr, bind_ok]
    refine ⟨true, m, _, rfl, ?_, fun a rest e => ?_⟩
    · unfold scanTokenElem
      cases ht : List.takeWhile isTchar (x :: r) with
      | nil => exact absurd ht h0
      | cons y t => simp
    · unfold scanTokenElem at e
      cases ht : List.takeWhile isTchar (x :: r) with
      | nil => rw [ht] at e; cases e
      | cons y t =>
        rw [ht] at e
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, hr⟩
  absorb_inv _ _ h := h
  shrink := elemScan_shrink scanTokenElem_ok

/-- `TokenMembers` with `protocol` set reads `protocol = protocol-name [ "/"
protocol-version ]` as `scanProtocol`. -/
theorem tm_protocol_reads (sec : Slice U8) (rows : Slice http1.lines.Row) :
    MemberReadsOn (fun m => m.protocol = true ∧ m.record = false)
      http1.send.TokenMembers.Insts.Fictionet_proto_http1Http1FieldMember sec rows
      scanProtocol (fun m _ => m) where
  read := by
    rintro m c x r ⟨hp, hr0⟩ h _ _
    obtain ⟨i, hi, hiv, hseg, hr⟩ := token_spec h
    have key : http1.field.Member.member http1.send.TokenMembers.Insts.Fictionet_proto_http1Http1FieldMember
        m sec rows c =
        (if i = c.at then ok (false, m, { c with «at» := i }) else do
          let i1 ← http1.field.Cursor.peek { c with «at» := i } sec
          if (true && decide (i1 = UScalar.cast .U16 47#u8)) = true then do
            let cursor2 ← http1.field.Cursor.bump { c with «at» := i } rows
            let ((version, version_end), cursor3) ← http1.field.Cursor.token cursor2 sec
            if version_end = version then ok (false, m, cursor3) else ok (true, m, cursor3)
          else ok (true, m, { c with «at» := i })) := by
      show http1.send.TokenMembers.Insts.Fictionet_proto_http1Http1FieldMember.member m sec rows c = _
      unfold http1.send.TokenMembers.Insts.Fictionet_proto_http1Http1FieldMember.member
      rw [hi, bind_ok]
      simp only [lift, bind_ok, hp, hr0, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [key]
    by_cases h0 : (x :: r).takeWhile isTchar = []
    · have hic : i = c.at := UScalar.eq_of_val_eq (by rw [hiv, h0]; rfl)
      rw [if_t hic]
      refine ⟨false, m, _, rfl, by unfold scanProtocol; simp [h0], fun a rest e => ?_⟩
      unfold scanProtocol at e
      simp [h0] at e
    have hic : ¬ i = c.at := fun e => h0 (by
      have := congrArg UScalar.val e
      rw [hiv] at this
      exact List.eq_nil_of_length_eq_zero (by omega))
    have hne : ((x :: r).takeWhile isTchar).isEmpty = false := by
      cases hq : (x :: r).takeWhile isTchar with
      | nil => exact absurd hq h0
      | cons _ _ => rfl
    rw [if_f hic]
    simp only [peek_spec hr]
    cases hd : (x :: r).dropWhile isTchar with
    | nil =>
      have hne47 : code ([] : Bytes).head? ≠ UScalar.cast .U16 47#u8 :=
        code_ne_lit none 47#u8 (by simp)
      have hb : (true && decide (code ([] : Bytes).head? = UScalar.cast .U16 47#u8)) = false := by
        simp only [decide_eq_false_iff_not.mpr hne47, Bool.true_and]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, bind_ok]
      refine ⟨true, m, _, rfl, by unfold scanProtocol; simp [hne, hd], fun a rest e => ?_⟩
      unfold scanProtocol at e
      simp only [hne, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨rfl, hd ▸ hr⟩
    | cons y q =>
      rw [hd] at hr
      by_cases hy : y = bSlash
      · have hy' : (y == bSlash) = true := by simp [hy]
        have hdec : decide (code (y :: q).head? = UScalar.cast .U16 47#u8) = true := by
          rw [decide_eq_true_iff]
          exact (code_eq_lit (y :: q).head? 47#u8).mpr (by simp [hy, sb_slash])
        simp only [hdec, Bool.true_and, ↓reduceIte, bind_ok]
        obtain ⟨c2, hc2, h2⟩ := bump_spec hr
        simp only [hc2, bind_ok, List.tail_cons] at h2 ⊢
        obtain ⟨j, hj, hjv, _, hr2⟩ := token_spec h2
        simp only [hj, bind_ok]
        by_cases hv : j = c2.at
        · have hL : (q.takeWhile isTchar).length = 0 := by
            have h1 := congrArg UScalar.val hv
            rw [hjv] at h1
            omega
          have hq : q.takeWhile isTchar = [] := List.eq_nil_of_length_eq_zero hL
          refine ⟨false, m, { c2 with «at» := j }, ite_eq_left hv, ?_, fun a rest e => ?_⟩
          · unfold scanProtocol
            simp [hne, hd, hy', hq]
          · unfold scanProtocol at e
            simp [hne, hd, hy', hq] at e
        · refine ⟨true, m, { c2 with «at» := j }, ite_eq_right hv, ?_, fun a rest e => ?_⟩
          · have hq : q.takeWhile isTchar ≠ [] := by
              intro hq
              apply hv
              apply UScalar.eq_of_val_eq
              simp [hjv, hq]
            unfold scanProtocol
            simp only [hne, hd, hy', Bool.false_eq_true, ↓reduceIte]
            cases hq' : q.takeWhile isTchar with
            | nil => exact absurd hq' hq
            | cons _ _ => simp
          · unfold scanProtocol at e
            simp only [hne, hd, hy', Bool.false_eq_true, ↓reduceIte] at e
            cases hq' : q.takeWhile isTchar with
            | nil => rw [hq'] at e; cases e
            | cons _ _ =>
              rw [hq'] at e
              simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at e
              obtain ⟨rfl, rfl⟩ := e
              exact ⟨rfl, hr2⟩
      · have hdec : decide (code (y :: q).head? = UScalar.cast .U16 47#u8) = false := by
          rw [decide_eq_false_iff_not]
          exact code_ne_lit (y :: q).head? 47#u8 (by simp [hy, sb_slash])
        simp only [hdec, Bool.true_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
        have hy' : (y == bSlash) = false := by simpa using hy
        refine ⟨true, m, _, rfl, by unfold scanProtocol; simp [hne, hd, hy'], fun a rest e => ?_⟩
        unfold scanProtocol at e
        simp only [hne, hd, hy', Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, hr⟩
  absorb_inv _ _ h := h
  shrink := elemScan_shrink scanProtocol_ok

/-- The `TokenMembers` member reads as `scanTokenElem` when `protocol` is false
and as `scanProtocol` when it is set, and folding an element keeps the state. -/
theorem token_members_reads (p : Bool) (sec : Slice U8) (rows : Slice http1.lines.Row) :
    MemberReadsOn (fun m => m.protocol = p ∧ m.record = false)
      http1.send.TokenMembers.Insts.Fictionet_proto_http1Http1FieldMember sec rows
      (if p then scanProtocol else scanTokenElem) (fun m _ => m) := by
  cases p
  · exact tm_token_reads sec rows
  · exact tm_protocol_reads sec rows

/-! ## `send::token_list` -/

/-- `send::token_list` over `bytes` is whether the value is a list of tokens (or
of protocols, when `protocol` is set) as a recipient or a sender reads it. -/
theorem token_list_spec (bytes : Slice U8) (hlen : bytes.val.length < 2 ^ 32)
    (protocol recipient : Bool) :
    http1.send.token_list bytes protocol recipient =
      ok (listOf (!recipient) (if protocol then scanProtocol else scanTokenElem)
        (Http1Bridge.sb bytes)).isSome := by
  obtain ⟨r, hr, hj⟩ := single_row_joined bytes hlen
  have hj1 : Joined bytes (Array.to_slice r) (1#usize).val (Http1Bridge.sb bytes) := hj
  have hhead : ∀ x s a rest, (if protocol then scanProtocol else scanTokenElem) (x :: s) =
      some (a, rest) → x ≠ bComma ∧ isWsp x = false := by
    cases protocol
    · exact elemScan_first scanTokenElem_ok
    · exact elemScan_first scanProtocol_ok
  have hnil : (if protocol then scanProtocol else scanTokenElem) [] = none := by
    cases protocol
    · exact elemScan_empty scanTokenElem_ok
    · exact elemScan_empty scanProtocol_ok
  have hs : decide (¬ recipient = true) = !recipient := by cases recipient <;> rfl
  rw [← hs]
  obtain ⟨m', hl, _⟩ := list_spec_on (fun m => m.protocol = protocol ∧ m.record = false)
    http1.send.TokenMembers.Insts.Fictionet_proto_http1Http1FieldMember bytes (Array.to_slice r)
    (if protocol then scanProtocol else scanTokenElem) (fun m _ => m)
    (token_members_reads protocol bytes (Array.to_slice r)) hhead hnil 1#usize
    (Http1Bridge.sb bytes) hj1
    { protocol := protocol, record := false, ranges := alloc.vec.Vec.new http1.send.Range }
    ⟨rfl, rfl⟩ (decide (¬ recipient = true))
  unfold http1.send.token_list
  simp only [hr, bind_ok, lift, hl]
  rfl

/-- A sender's Connection list: `token_list` with neither flag is the reference's
`senderTokenListB`. -/
theorem token_list_sender (bytes : Slice U8) (hlen : bytes.val.length < 2 ^ 32) :
    http1.send.token_list bytes false false = ok (Http1Spec.Ref.senderTokenListB (Http1Bridge.sb bytes)) := by
  rw [token_list_spec bytes hlen false false]
  simp [listOf, Http1Spec.Ref.senderTokenListB]

/-- A sender's Upgrade list: `token_list` with `protocol` set is the reference's
`senderUpgradeB`. -/
theorem upgrade_list_sender (bytes : Slice U8) (hlen : bytes.val.length < 2 ^ 32) :
    http1.send.token_list bytes true false = ok (Http1Spec.Ref.senderUpgradeB (Http1Bridge.sb bytes)) := by
  rw [token_list_spec bytes hlen true false]
  simp [listOf, Http1Spec.Ref.senderUpgradeB]

#print axioms tm_token_reads
#print axioms tm_protocol_reads
#print axioms token_members_reads
#print axioms token_list_spec
#print axioms token_list_sender
#print axioms upgrade_list_sender

end Http1Rfc.SendTokenList
