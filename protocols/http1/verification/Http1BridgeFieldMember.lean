import Http1BridgeFieldCursor
import Http1Reference.KnownFields

/-! # Bridge: `field.rs`, the members of list fields

Each list field reads its elements with a `field::Member`. `MemberReads` says a
member reads one element at a cursor as a reference scanner reads it from the
octets that follow, and folds the element's value into its state. This file
proves it for the members of Connection (`scanTokenElem`, RFC 9110 7.6.1) and
Upgrade (`scanProtocol`, RFC 9110 7.8). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Field

/-- A member reads one element at a cursor as `scan` reads it from the octets
that follow, and folds the element's value into its state with `absorb`. -/
structure MemberReads {M α : Type} (inst : http1.field.Member M) (sec : Slice U8)
    (rows : Slice http1.lines.Row) (scan : Bytes → Option (α × Bytes)) (absorb : M → α → M) :
    Prop where
  read : ∀ (m : M) (c : http1.field.Cursor) (x : Http1Spec.Byte) (r : Bytes),
    Reads sec rows c (x :: r) → x ≠ bComma → isWsp x = false →
    ∃ b m' c', inst.member m sec rows c = ok (b, m', c') ∧ b = (scan (x :: r)).isSome ∧
      ∀ a rest, scan (x :: r) = some (a, rest) → m' = absorb m a ∧ Reads sec rows c' rest
  shrink : ∀ s a r, scan s = some (a, r) → r.length < s.length

/-- `MemberReads` for the member states that satisfy `inv`, which folding an
element keeps: for a member whose state holds a setting the scanner depends on
(Transfer-Encoding's `sender`). -/
structure MemberReadsOn {M α : Type} (inv : M → Prop) (inst : http1.field.Member M)
    (sec : Slice U8) (rows : Slice http1.lines.Row) (scan : Bytes → Option (α × Bytes))
    (absorb : M → α → M) : Prop where
  read : ∀ (m : M) (c : http1.field.Cursor) (x : Http1Spec.Byte) (r : Bytes), inv m →
    Reads sec rows c (x :: r) → x ≠ bComma → isWsp x = false →
    ∃ b m' c', inst.member m sec rows c = ok (b, m', c') ∧ b = (scan (x :: r)).isSome ∧
      ∀ a rest, scan (x :: r) = some (a, rest) → m' = absorb m a ∧ Reads sec rows c' rest
  absorb_inv : ∀ m a, inv m → inv (absorb m a)
  shrink : ∀ s a r, scan s = some (a, r) → r.length < s.length

theorem MemberReads.on {M α : Type} {inst : http1.field.Member M} {sec : Slice U8}
    {rows : Slice http1.lines.Row} {scan : Bytes → Option (α × Bytes)} {absorb : M → α → M}
    (h : MemberReads inst sec rows scan absorb) :
    MemberReadsOn (fun _ => True) inst sec rows scan absorb where
  read m c x r _ := h.read m c x r
  absorb_inv _ _ _ := trivial
  shrink := h.shrink

/-- What the list parsers need of a scanner, from `ElemScan`. -/
theorem elemScan_shrink {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (h : ElemScan R scan) : ∀ s a r, scan s = some (a, r) → r.length < s.length := by
  intro s a r e
  obtain ⟨raw, hs, _, hne⟩ := h.sound s a r e
  rw [hs, List.length_append]
  cases raw with
  | nil => exact absurd rfl hne
  | cons _ _ => simp

theorem elemScan_first {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (h : ElemScan R scan) :
    ∀ x r a rest, scan (x :: r) = some (a, rest) → x ≠ bComma ∧ isWsp x = false := by
  intro x r a rest e
  obtain ⟨raw, hs, hR, hne⟩ := h.sound _ a rest e
  cases raw with
  | nil => exact absurd rfl hne
  | cons y t =>
    simp only [List.cons_append, List.cons.injEq] at hs
    rw [hs.1]
    exact h.head y t a hR

theorem elemScan_empty {α : Type} {R : Bytes → α → Prop} {scan : Bytes → Option (α × Bytes)}
    (h : ElemScan R scan) : scan [] = none := by
  cases e : scan [] with
  | none => rfl
  | some p =>
    obtain ⟨raw, hs, _, hne⟩ := h.sound [] p.1 p.2 e
    exact absurd (List.append_eq_nil_iff.mp hs.symm).1 hne

/-! ## Connection -/

/-- What the Connection member keeps of an option: whether it is close,
keep-alive or upgrade (options compare without regard to case, RFC 9110
7.6.1). -/
def optionsAbsorb (m : http1.field.Options) (t : Bytes) : http1.field.Options :=
  let m1 := if ciEq t (str "close") then { m with close := true } else m
  let m2 := if ciEq t (str "keep-alive") then { m1 with keep_alive := true } else m1
  if ciEq t (str "upgrade") then { m2 with upgrade := true } else m2

theorem lower_close : lowerBytes (str "close") = str "close" := by decide +kernel
theorem lower_keep_alive : lowerBytes (str "keep-alive") = str "keep-alive" := by decide +kernel

/-- `Options::member`: one connection-option, `scanTokenElem`. -/
theorem options_member_spec (sec : Slice U8) (rows : Slice http1.lines.Row)
    (m : http1.field.Options) (c : http1.field.Cursor) (s : Bytes) (h : Reads sec rows c s) :
    ∃ i, http1.field.Options.Insts.Fictionet_proto_http1Http1FieldMember.member m sec rows c =
      ok (decide (i.val ≠ c.at.val), optionsAbsorb m (s.takeWhile isTchar),
        { c with «at» := i }) ∧
      i.val = c.at.val + (s.takeWhile isTchar).length ∧
      Reads sec rows { c with «at» := i } (s.dropWhile isTchar) := by
  obtain ⟨i, hi, hiv, hseg, hr⟩ := token_spec h
  refine ⟨i, ?_, hiv, hr⟩
  have key : http1.field.Options.Insts.Fictionet_proto_http1Http1FieldMember.member m sec rows c =
      (do
        let option ← http1.class.part sec c.at i
        let b ← http1.class.same option
          (Array.to_slice (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8, 101#u8]))
        let self1 ← if b then ok { m with close := true } else ok m
        let b1 ← http1.class.same option (Array.to_slice (Array.make 10#usize
          [107#u8, 101#u8, 101#u8, 112#u8, 45#u8, 97#u8, 108#u8, 105#u8, 118#u8, 101#u8]))
        let self2 ← if b1 then ok { self1 with keep_alive := true } else ok self1
        let b2 ← http1.class.same option (Array.to_slice (Array.make 7#usize
          [117#u8, 112#u8, 103#u8, 114#u8, 97#u8, 100#u8, 101#u8]))
        let self3 ← if b2 then ok { self2 with upgrade := true } else ok self2
        ok (i != c.at, self3, { c with «at» := i })) := by
    unfold http1.field.Options.Insts.Fictionet_proto_http1Http1FieldMember.member
    rw [hi, bind_ok]
    simp only [lift, bind_ok]
    rfl
  have hcl : sb (Array.to_slice (Array.make 5#usize [99#u8, 108#u8, 111#u8, 115#u8, 101#u8])) =
      str "close" := by decide +kernel
  have hka : sb (Array.to_slice (Array.make 10#usize
      [107#u8, 101#u8, 101#u8, 112#u8, 45#u8, 97#u8, 108#u8, 105#u8, 118#u8, 101#u8])) =
      str "keep-alive" := by decide +kernel
  have hup : sb (Array.to_slice (Array.make 7#usize
      [117#u8, 112#u8, 103#u8, 114#u8, 97#u8, 100#u8, 101#u8])) = str "upgrade" := by decide +kernel
  rw [key]
  obtain ⟨o, ho, hov⟩ := part_spec sec c.at i
  rw [ho, bind_ok]
  have hso : sb o = s.takeWhile isTchar := by rw [sb, hov, ← hseg]
  simp only [same_spec, bind_ok, hcl, hka, hup, ← ciEq_lower _ _ lower_close,
    ← ciEq_lower _ _ lower_keep_alive, ← ciEq_lower _ _ lower_upgrade, hso, bne_usize]
  unfold optionsAbsorb
  cases ciEq (s.takeWhile isTchar) (str "close") <;>
    cases ciEq (s.takeWhile isTchar) (str "keep-alive") <;>
    cases ciEq (s.takeWhile isTchar) (str "upgrade") <;> simp

/-- The Connection member reads as `scanTokenElem`. -/
theorem options_reads (sec : Slice U8) (rows : Slice http1.lines.Row) :
    MemberReads http1.field.Options.Insts.Fictionet_proto_http1Http1FieldMember sec rows
      scanTokenElem optionsAbsorb where
  read := by
    intro m c x r h _ _
    obtain ⟨i, hm, hiv, hr⟩ := options_member_spec sec rows m c (x :: r) h
    refine ⟨_, _, _, hm, ?_, ?_⟩
    · rw [hiv]
      unfold scanTokenElem
      cases ht : List.takeWhile isTchar (x :: r) with
      | nil => simp
      | cons y t => simp
    · intro a rest e
      unfold scanTokenElem at e
      cases ht : List.takeWhile isTchar (x :: r) with
      | nil => rw [ht] at e; cases e
      | cons y t =>
        rw [ht] at e
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, hr⟩
  shrink := elemScan_shrink scanTokenElem_ok

/-! ## Upgrade -/

/-- What the Upgrade member keeps: how many protocols it read. -/
def protocolsAbsorb (m : http1.field.Protocols) (_ : Bytes) : http1.field.Protocols :=
  { count := core.num.Usize.wrapping_add m.count 1#usize }

/-- The Upgrade member reads as `scanProtocol`. -/
theorem protocols_reads (sec : Slice U8) (rows : Slice http1.lines.Row) :
    MemberReads http1.field.Protocols.Insts.Fictionet_proto_http1Http1FieldMember sec rows
      scanProtocol protocolsAbsorb where
  read := by
    intro m c x r h _ _
    obtain ⟨i, hi, hiv, hseg, hr⟩ := token_spec h
    have key : http1.field.Member.member http1.field.Protocols.Insts.Fictionet_proto_http1Http1FieldMember m sec
        rows c = (if i = c.at then ok (false, m, { c with «at» := i }) else do
          let i1 ← http1.field.Cursor.peek { c with «at» := i } sec
          if (i1 != UScalar.cast .U16 47#u8) = true then
            ok (true, protocolsAbsorb m [], { c with «at» := i })
          else do
            let cursor2 ← http1.field.Cursor.bump { c with «at» := i } rows
            let ((version, version_end), cursor3) ← http1.field.Cursor.token cursor2 sec
            ok (version_end != version, protocolsAbsorb m [], cursor3)) := by
      show http1.field.Protocols.Insts.Fictionet_proto_http1Http1FieldMember.member m sec rows c = _
      unfold http1.field.Protocols.Insts.Fictionet_proto_http1Http1FieldMember.member
      rw [hi, bind_ok]
      simp only [lift, bind_ok]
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
    rw [if_f hic, peek_spec hr, bind_ok]
    cases hd : (x :: r).dropWhile isTchar with
    | nil =>
      have hb : (code ([] : Bytes).head? != UScalar.cast .U16 47#u8) = true := by
        rw [bne_iff_ne]
        exact code_ne_lit none 47#u8 (by simp)
      rw [hb]
      simp only [↓reduceIte]
      refine ⟨true, _, _, rfl, by unfold scanProtocol; simp [hne, hd], fun a rest e => ?_⟩
      unfold scanProtocol at e
      simp only [hne, hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨rfl, hd ▸ hr⟩
    | cons y q =>
      rw [hd] at hr
      by_cases hy : y = bSlash
      · have hb : (code (y :: q).head? != UScalar.cast .U16 47#u8) = false := by
          rw [(code_eq_lit (y :: q).head? 47#u8).mpr (by simp [hy, sb_slash])]
          simp
        rw [hb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨c2, hc2, h2⟩ := bump_spec hr
        rw [hc2, bind_ok]
        simp only [List.tail_cons] at h2
        obtain ⟨j, hj, hjv, _, hr2⟩ := token_spec h2
        rw [hj, bind_ok]
        have hy' : (y == bSlash) = true := by simp [hy]
        refine ⟨_, _, _, rfl, ?_, fun a rest e => ?_⟩
        · rw [bne_usize, hjv]
          unfold scanProtocol
          simp only [hne, hd, hy', Bool.false_eq_true, ↓reduceIte]
          cases hv : q.takeWhile isTchar with
          | nil => simp
          | cons _ _ => simp
        · unfold scanProtocol at e
          simp only [hne, hd, hy', Bool.false_eq_true, ↓reduceIte] at e
          cases hv : q.takeWhile isTchar with
          | nil => rw [hv] at e; cases e
          | cons _ _ =>
            rw [hv] at e
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            exact ⟨rfl, hr2⟩
      · have hb : (code (y :: q).head? != UScalar.cast .U16 47#u8) = true := by
          rw [bne_iff_ne]
          exact code_ne_lit (y :: q).head? 47#u8 (by simp [hy, sb_slash])
        rw [hb]
        simp only [↓reduceIte]
        have hy' : (y == bSlash) = false := by simpa using hy
        refine ⟨true, _, _, rfl, by unfold scanProtocol; simp [hne, hd, hy'], fun a rest e => ?_⟩
        unfold scanProtocol at e
        simp only [hne, hd, hy', Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, hr⟩
  shrink := elemScan_shrink scanProtocol_ok

#print axioms options_member_spec
#print axioms options_reads
#print axioms protocols_reads

end Http1Bridge.Field
