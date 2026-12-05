import DnsEngine.Lemmas.Responder.Query
import DnsEngine.Lemmas.Responder.Lift
import DnsEngine.Effect.Responder.Error
import DnsEncFlat
import DnsNameRun
import DnsEngine.Effect.Responder.Names.Copy
import DnsEngine.Effect.Responder.Names.Octet
import DnsEngine.Effect.Responder.Names.NameMax
import DnsEngine.Effect.Responder.Read.Expand

/-! # The question a reply echoes, against `rfc/dns`

Every reply that echoes the question (RFC 1034 6.2.1, `ResponseQuestions`)
stages the question's name first: `read::expand` writes the name at the
first question's offset into the stage with every label in line.

* `copy_spec`: `names::copy` writes `len` octets of `x` from `from` at `to`
  when both fit, and leaves `out` as it was otherwise.
* `expand_flat`: `read::expand` of a name written in full (no pointer,
  `Name.flat`) copies it and returns its length.
* `first_question_name`: the first question of a query that decodes is
  written in full right after the header (the decoder starts with no prior
  names, RFC 1035 4.1.4), and `expand` stages it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift

namespace DnsResponderEcho

open DnsEffect.Responder.Names (copied copied_length copied_getElem)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_add (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val := by
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨c, hc, by simpa using hcv⟩

private theorem usize_sub (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨c, hc, by simpa using hcv.1⟩

/-! ## Copying octets -/

theorem copied_set (x out : List U8) (fr dst i : Nat) (hx : fr + i < x.length)
    (ho : dst + i < out.length) :
    (copied x out fr dst i).set (dst + i) (x[fr + i]'hx) = copied x out fr dst (i + 1) := by
  have hl1 := copied_length x out fr dst i (by omega) (by omega)
  have hl2 := copied_length x out fr dst (i + 1) (by omega) (by omega)
  apply List.ext_getElem
  · rw [List.length_set, hl1, hl2]
  · intro j h1 h2
    rw [List.getElem_set, copied_getElem _ _ _ _ _ (by omega) (by omega) j h2]
    by_cases hj : dst + i = j
    · simp only [hj, ↓reduceIte]
      have hc : dst ≤ j ∧ j < dst + (i + 1) := ⟨by omega, by omega⟩
      simp only [hc, and_self, ↓reduceDIte]
      congr 1; omega
    · simp only [hj, ↓reduceIte]
      rw [copied_getElem _ _ _ _ _ (by omega) (by omega) j (by rw [hl1]; omega)]
      by_cases hc : dst ≤ j ∧ j < dst + i
      · have hc' : dst ≤ j ∧ j < dst + (i + 1) := ⟨hc.1, by omega⟩
        simp only [hc, hc', and_self, ↓reduceDIte]
      · have hc' : ¬ (dst ≤ j ∧ j < dst + (i + 1)) := by omega
        simp only [hc, hc', ↓reduceDIte]

/-- `names::copy` writes `len` octets of `x` from `fr` at `to` when both fit,
and leaves `out` as it was otherwise. -/
theorem copy_spec (x out : Slice U8) (fr len dst : Usize) (_hmax : out.length ≤ Usize.max)
    (_hxm : x.length ≤ Usize.max) :
    ∃ b out', responder.names.copy x fr len out dst = ok (b, out') ∧
      (b = true ↔ fr.val + len.val ≤ x.length ∧ dst.val + len.val ≤ out.length) ∧
      (b = true → out'.val = copied x.val out.val fr.val dst.val len.val) ∧
      (b = false → out' = out) := by
  by_cases hf : fr.val + len.val ≤ x.length ∧ dst.val + len.val ≤ out.length
  · have hl : (copied x.val out.val fr.val dst.val len.val).length ≤ Usize.max := by
      rw [copied_length _ _ _ _ _ (by simpa [Slice.length] using hf.1)
        (by simpa [Slice.length] using hf.2)]
      exact out.property
    refine ⟨true, Slice.from (copied x.val out.val fr.val dst.val len.val) hl, ?_⟩
    refine ⟨(DnsEffect.Responder.Names.copy_effect _ _ _ _ _ _ _).mpr
      (.copied hf.1 hf.2 (Slice.from_val _ _)), by simp [hf], fun _ => Slice.from_val _ _,
      fun h => by cases h⟩
  · refine ⟨false, out, ?_⟩
    refine ⟨(DnsEffect.Responder.Names.copy_effect _ _ _ _ _ _ _).mpr (.refused hf),
      by simp [hf], (fun h => by cases h), fun _ => rfl⟩

theorem copied_copied (x out : List U8) (a b k1 k2 : Nat) (hx : a + k1 + k2 ≤ x.length)
    (ho : b + k1 + k2 ≤ out.length) :
    copied x (copied x out a b k1) (a + k1) (b + k1) k2 = copied x out a b (k1 + k2) := by
  have hl1 := copied_length x out a b k1 (by omega) (by omega)
  have hl2 := copied_length x (copied x out a b k1) (a + k1) (b + k1) k2 (by omega) (by omega)
  have hl3 := copied_length x out a b (k1 + k2) (by omega) (by omega)
  apply List.ext_getElem
  · rw [hl2, hl1, hl3]
  · intro j h1 h2
    rw [copied_getElem _ _ _ _ _ (by omega) (by omega) j h1,
      copied_getElem _ _ _ _ _ (by omega) (by omega) j h2]
    by_cases hc : b + k1 ≤ j ∧ j < b + k1 + k2
    · have hc' : b ≤ j ∧ j < b + (k1 + k2) := ⟨by omega, by omega⟩
      simp only [hc, hc', and_self, ↓reduceDIte]
      congr 1; omega
    · simp only [hc, ↓reduceDIte]
      rw [copied_getElem _ _ _ _ _ (by omega) (by omega) j (by rw [hl1]; omega)]
      by_cases hd : b ≤ j ∧ j < b + k1
      · have hd' : b ≤ j ∧ j < b + (k1 + k2) := ⟨hd.1, by omega⟩
        simp only [hd, hd', and_self, ↓reduceDIte]
      · have hd' : ¬ (b ≤ j ∧ j < b + (k1 + k2)) := by omega
        simp only [hd, hd', ↓reduceDIte]

/-! ## Expanding a name written in full -/

theorem names_octet (x : Slice U8) (a : Usize) :
    ∃ v, responder.names.octet x a = ok v ∧ v.val = Dns.octet (wireOf x.val) a.val := by
  refine ⟨_, DnsEffect.Responder.Names.octet_eq x a, ?_⟩
  by_cases h' : a.val < x.val.length
  · simp [Dns.octet, wireOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h']
  · simp [Dns.octet, wireOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (by omega : x.val.length ≤ a.val)]

/-- `read::expand`'s loop on a name written in full at `here` (no pointer,
`Name.flat`): it copies the name's octets to `dst + len` and returns its
length added to `len`. -/
theorem expand_flat (m : Slice U8) (dst : Usize) (hm : m.length + 65600 ≤ Usize.max) :
    ∀ (n : Dns.Name), (∀ l ∈ n, Dns.Label.Valid l) →
    ∀ (here len hops : Usize) (cur : Slice U8),
      Dns.Wire.At (wireOf m.val) here.val n.flat →
      here.val + n.flat.length ≤ m.length →
      len.val + n.flat.length ≤ 255 →
      dst.val + len.val + n.flat.length ≤ cur.length →
      cur.length + 65600 ≤ Usize.max →
      hops.val + n.length ≤ m.length →
      ∃ r cur', DnsEffect.Responder.Read.Expand m dst here len hops cur (some r, cur') ∧
        r.val = len.val + n.flat.length ∧
        cur'.val = copied m.val cur.val here.val (dst.val + len.val) n.flat.length := by
  intro n
  induction n with
  | nil =>
    intro _ here len hops cur hat hle hlen hroom hcur hhops
    have hflat : Dns.Name.flat [] = [0] := by simp [Dns.Name.flat]
    rw [hflat] at hat hle hlen hroom ⊢
    simp only [List.length_singleton] at hle hlen hroom ⊢
    simp only [List.length_nil, Nat.add_zero] at hhops
    obtain ⟨tag, htag, htagv⟩ := names_octet m here
    have h0 : Dns.octet (wireOf m.val) here.val = 0 := by
      have := Dns.Wire.at_octet hat (i := 0) (by simp)
      simpa using this
    have htag0 : tag = 0#u8 := UScalar.eq_of_val_eq (by rw [htagv, h0]; rfl)
    subst htag0
    obtain ⟨size, -, hsizev⟩ := usize_add (UScalar.cast .Usize (0#u8)) 1#usize (by scalar_tac)
    have hsz : size.val = 1 := by rw [hsizev]; simp
    obtain ⟨total, -, htv⟩ := usize_add len size (by scalar_tac)
    obtain ⟨dest, -, hdv⟩ := usize_add dst len (by scalar_tac)
    obtain ⟨b, cur1, hcp, _hr7⟩ := copy_spec m cur here size dest (by omega) (by omega)
    obtain ⟨hb, hbt, -⟩ := _hr7
    have hbtrue : b = true := hb.mpr ⟨by omega, by omega⟩
    subst hbtrue
    have h00 : (0#u8 : U8).val = 0 := rfl
    have copied : DnsEffect.Responder.Read.Copy m dst here len cur 0#u8 total size true cur1 :=
      .run (by omega) (by omega)
        (by rw [DnsEffect.Responder.Names.NAME_MAX_val]; omega) (by omega) hdv hcp
    refine ⟨total, cur1, .root (by omega) htag copied rfl, ?_⟩
    exact ⟨by rw [htv, hsz], by rw [hbt rfl, hdv, hsz]⟩
  | cons l n ih =>
    intro hv here len hops cur hat hle hlen hroom hcur hhops
    have hlv := hv l (List.mem_cons_self ..)
    have hfl : (Dns.Name.flat (l :: n)).length = 1 + l.length + (Dns.Name.flat n).length := by
      rw [Dns.Wire.flat_cons]; simp; omega
    have hle' : here.val + (1 + l.length + (Dns.Name.flat n).length) ≤ m.length := by
      rw [← hfl]; exact hle
    have hlen' : len.val + (1 + l.length + (Dns.Name.flat n).length) ≤ 255 := by
      rw [← hfl]; exact hlen
    have hroom' : dst.val + len.val + (1 + l.length + (Dns.Name.flat n).length) ≤ cur.length := by
      rw [← hfl]; exact hroom
    clear hle hlen hroom
    simp only [List.length_cons] at hhops
    obtain ⟨h1, hrest⟩ := Dns.Wire.at_append.mp (by rw [← Dns.Wire.flat_cons]; exact hat)
    have hll : l.length < 64 := by unfold Dns.Label.Valid at hlv; omega
    have hb : Dns.octet (wireOf m.val) here.val = l.length := by
      have := Dns.Wire.at_octet h1 (i := 0) (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at this
      rw [this, Dns.Wire.toUInt8_toNat (by omega)]
    obtain ⟨tag, htag, htagv⟩ := names_octet m here
    rw [hb] at htagv
    obtain ⟨size, -, hsizev⟩ := usize_add (UScalar.cast .Usize tag) 1#usize (by scalar_tac)
    have hsz : size.val = l.length + 1 := by rw [hsizev]; simp [htagv]
    obtain ⟨total, -, htv⟩ := usize_add len size (by scalar_tac)
    obtain ⟨dest, -, hdv⟩ := usize_add dst len (by scalar_tac)
    obtain ⟨b, cur1, hcp, _hr6⟩ := copy_spec m cur here size dest (by omega) (by omega)
    obtain ⟨hbb, hbt, -⟩ := _hr6
    have hbtrue : b = true := hbb.mpr ⟨by omega, by omega⟩
    subst hbtrue
    have hcur1 := hbt rfl
    have htag0 : ¬ tag = 0#u8 := by
      intro h
      have h0 : l.length = 0 := by rw [← htagv, h]; rfl
      unfold Dns.Label.Valid at hlv; omega
    obtain ⟨here1, -, hhere1v⟩ := usize_add here size (by scalar_tac)
    obtain ⟨hops1, -, hhops1v⟩ := usize_add hops 1#usize (by scalar_tac)
    have hh1 : hops1.val = hops.val + 1 := by simpa using hhops1v
    have hcur1l : cur1.length = cur.length := by
      have := copied_length m.val cur.val here.val dest.val size.val
        (by simp [Slice.length] at hle' ⊢; omega) (by simp [Slice.length] at hroom' ⊢; omega)
      simp [Slice.length, hcur1, this]
    obtain ⟨r, cur', hrec, _hr5⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) here1 total
      hops1 cur1 (by rw [hhere1v, hsz]; simpa [Nat.add_assoc, Nat.add_comm 1] using hrest)
      (by rw [hhere1v, hsz]; omega) (by rw [htv, hsz]; omega) (by rw [htv, hsz, hcur1l]; omega)
      (by rw [hcur1l]; exact hcur) (by omega)
    obtain ⟨hr, hcur'⟩ := _hr5
    have copied : DnsEffect.Responder.Read.Copy m dst here len cur tag total size true cur1 :=
      .run (by omega) (by omega)
        (by rw [DnsEffect.Responder.Names.NAME_MAX_val]; omega) (by omega) hdv hcp
    refine ⟨r, cur', .label (by omega) htag copied htag0 hhere1v hh1
      hrec, ?_⟩
    refine ⟨by rw [hr, htv, hsz, hfl]; omega, ?_⟩
    rw [hcur', hcur1, hhere1v, htv, hdv, hsz, hfl]
    have := copied_copied m.val cur.val here.val (dst.val + len.val) (l.length + 1) (Dns.Name.flat n).length
      (by simp [Slice.length] at hle'; omega) (by simp [Slice.length] at hroom'; omega)
    rw [show dst.val + (len.val + (l.length + 1)) = dst.val + len.val + (l.length + 1) by omega, this]
    congr 1; omega

/-! ## The first question of a query that decodes -/

/-- The questions `Dns.decodeWith` keeps are those its question decoder reads
right after the header, with no prior names. -/
theorem decodeWith_questions (opq : Bool) (b : Dns.Bytes) (m : Dns.Message)
    (h : Dns.decodeWith opq b = .ok m) :
    ∃ p t, Dns.decodeQuestions b (Dns.be16 b 4) [] 12 = .ok (m.question, p, t) := by
  unfold Dns.decodeWith at h
  by_cases hl : b.length < 12
  · rw [ite_eq_left hl] at h; cases h
  rw [ite_eq_right hl] at h
  obtain ⟨qs, p1, t1, hxb⟩ := DnsResponderOverflow.except_bind_ok3 h
  have hq := hxb.run; have h := hxb.rest
  obtain ⟨an, p2, t2, hxb⟩ := DnsResponderOverflow.except_bind_ok3 h
  have h := hxb.rest
  obtain ⟨an', -, h⟩ := DnsResponderOverflow.except_bind_ok h
  obtain ⟨ns, p3, t3, hxb⟩ := DnsResponderOverflow.except_bind_ok3 h
  have h := hxb.rest
  obtain ⟨ns', -, h⟩ := DnsResponderOverflow.except_bind_ok h
  obtain ⟨ar, p4, t4, hxb⟩ := DnsResponderOverflow.except_bind_ok3 h
  have h := hxb.rest
  by_cases ho : Dns.optCount ar > 1
  · simp [ho] at h; cases h
  simp only [ho, ↓reduceIte] at h
  by_cases hp : p4 ≠ b.length
  · simp [hp] at h
  simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨p1, t1, hq⟩

/-- RFC 1035 4.1.2, 4.1.4: the first question of a message that decodes is
written in full right after the header (no name precedes it, so it holds no
pointer): its name's octets sit at offset 12 as `Name.flat`, within the
message, and the name is valid. -/
theorem first_name_flat (b : Dns.Bytes) (q0 : Dns.Question) (e : Nat) (t : Dns.Table)
    (h : Dns.decodeQuestion b [] 12 = .ok (q0, e, t)) :
    Dns.Wire.At b 12 q0.qname.flat ∧ 12 + q0.qname.flat.length ≤ b.length ∧ q0.qname.Valid := by
  unfold Dns.decodeQuestion at h
  obtain ⟨n, e1, t1, hxb⟩ := DnsResponderOverflow.except_bind_ok3 h
  have hn := hxb.run; have h := hxb.rest
  have hq : q0.qname = n := by
    by_cases h4 : e1 + 4 > b.length
    · simp [h4, throw, throwThe, MonadExceptOf.throw] at h
    · simp only [h4, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
  rw [hq]
  unfold Dns.decodeName at hn
  obtain ⟨⟨ls, tpos, tail, e2⟩, hr, hn⟩ := DnsResponderOverflow.except_bind_ok hn
  have hwl : Dns.Name.wireLength (ls.map Prod.snd ++ tail) ≤ 255 ∧ n = ls.map Prod.snd ++ tail := by
    by_cases hw : Dns.Name.wireLength (ls.map Prod.snd ++ tail) > 255
    · simp [hw, throw, throwThe, MonadExceptOf.throw] at hn
    · simp only [hw, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hn
      exact ⟨by omega, hn.1.symm⟩
  obtain ⟨htl, hpe, hel, hsl⟩ := DnsEncFlat.readLabels_nil b (b.length - 12) b.length 12 (le_refl _)
    (le_refl _) hr
  subst htl
  rw [List.append_nil] at hwl
  obtain ⟨hwl, rfl⟩ := hwl
  have hlen : (Dns.Name.flat (ls.map Prod.snd)).length = e2 - 12 := by
    rw [← hsl]; simp [Dns.slice]; omega
  obtain ⟨hvl, -⟩ := DnsNameRun.readLabels_valid b [] b.length (le_refl _) (by simp)
    (b.length - 12) 12 rfl ls tpos [] e2 hr
  refine ⟨⟨b.drop e2, ?_⟩, by omega, ?_, hwl⟩
  · have hd : b.drop e2 = (b.drop 12).drop (e2 - 12) := by
      rw [List.drop_drop]; congr 1; omega
    rw [← hsl, Dns.slice, hd, List.take_append_drop]
  · intro l hl
    simp only [List.mem_map] at hl
    obtain ⟨x, hx, rfl⟩ := hl
    exact hvl x hx

/-- The first question the reader kept, for a query that decodes with at
least one question: its name starts right after the header, its QTYPE and
QCLASS are the decoded question's, and the name is written there in full. -/
structure FirstAskedAt (query : Slice U8) (Q : responder.read.Query)
    (q0 : Dns.Question) (asked : responder.read.Asked) : Prop where
  first_eq : Q.first = some asked
  start_12 : asked.name.start.val = 12
  kind_eq : asked.kind.val = q0.qtype.val
  class_eq : asked.class.val = q0.qclass.val
  name_at : Dns.Wire.At (wireOf query.val) 12 q0.qname.flat
  name_fits : 12 + q0.qname.flat.length ≤ query.length
  name_valid : q0.qname.Valid

theorem first_asked (query : Slice U8) (m : Dns.Message)
    (hd : Dns.decodeLenient (wireOf query.val) = .ok m) (Q : responder.read.Query)
    (evs : List fictionet_proto_dns.dns_message.Event) (hk : DnsResponderRead.Kept Q evs)
    (hev : ∃ h evsQ evsAn evsNs evsAr,
      evs = .Header h :: (evsQ ++ evsAn ++ evsNs ++ evsAr) ∧
      DnsMessage.QuestionsMatch query evsQ m.question ∧
      (∀ qev rest, evsQ = .Question qev :: rest → qev.name.wire.start.val = 12) ∧
      DnsMessage.RecordsMatch query .Answer evsAn (m.answer.map .rr) ∧
      DnsMessage.RecordsMatch query .Authority evsNs (m.authority.map .rr) ∧
      DnsMessage.RecordsMatch query .Additional evsAr m.additional)
    (q0 : Dns.Question) (qs : List Dns.Question) (hq : m.question = q0 :: qs) :
    ∃ asked, FirstAskedAt query Q q0 asked := by
  obtain ⟨h, evsQ, evsAn, _hr2⟩ := hev; obtain ⟨evsNs, evsAr, hevs, _hr3⟩ := _hr2
  obtain ⟨hqm, hhead, _, _hr4⟩ := _hr3; obtain ⟨-, -⟩ := _hr4
  rw [hq] at hqm
  cases evsQ with
  | nil => simp [DnsMessage.QuestionsMatch] at hqm
  | cons e rest =>
    cases e with
    | Header _ => simp [DnsMessage.QuestionsMatch] at hqm
    | Record _ _ => simp [DnsMessage.QuestionsMatch] at hqm
    | Question qev =>
      simp only [DnsMessage.QuestionsMatch] at hqm
      obtain ⟨hk1, hc1, _, _hr1⟩ := hqm; obtain ⟨-, -, -⟩ := _hr1
      have hs12 := hhead qev rest rfl
      have hfirst : DnsResponderRead.firstAsked evs = some (qev.name.wire, qev.kind, qev.class) := by
        rw [hevs]
        simp [DnsResponderRead.firstAsked, List.findSome?_cons]
      obtain ⟨p, t, hqs⟩ := decodeWith_questions true _ m hd
      rw [hq] at hqs
      have hfirstq : ∃ e t', Dns.decodeQuestion (wireOf query.val) [] 12 = .ok (q0, e, t') := by
        cases hc : Dns.be16 (wireOf query.val) 4 with
        | zero =>
          rw [hc] at hqs
          simp [Dns.decodeQuestions, pure, Except.pure] at hqs
        | succ k =>
          rw [hc] at hqs
          simp only [Dns.decodeQuestions, Bind.bind, Except.bind] at hqs
          cases hd1 : Dns.decodeQuestion (wireOf query.val) [] 12 with
          | error _ => rw [hd1] at hqs; cases hqs
          | ok r =>
            obtain ⟨q', e', t'⟩ := r
            rw [hd1] at hqs
            simp only at hqs
            cases hd2 : Dns.decodeQuestions (wireOf query.val) k t' e' with
            | error _ => rw [hd2] at hqs; cases hqs
            | ok r2 =>
              rw [hd2] at hqs
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.cons.injEq] at hqs
              exact ⟨e', t', by rw [hqs.1.1]⟩
      obtain ⟨e, t', hdq⟩ := hfirstq
      obtain ⟨hat, hle, hv⟩ := first_name_flat _ q0 e t' hdq
      -- the question the query keeps
      have hQf : Q.first.map DnsResponderRead.askedFields = some (qev.name.wire, qev.kind, qev.class) := by
        rw [hk.1, hfirst]
      obtain ⟨asked, hQa, haf⟩ := Option.map_eq_some_iff.mp hQf
      simp only [DnsResponderRead.askedFields, Prod.mk.injEq] at haf
      obtain ⟨han, hak, hac⟩ := haf
      refine ⟨asked, {
        first_eq := hQa, start_12 := by rw [han]; exact hs12, kind_eq := by rw [hak]; exact hk1,
        class_eq := by rw [hac]; exact hc1, name_at := hat, name_fits := ?_, name_valid := hv }⟩
      simpa [wireOf, Slice.length] using hle

end DnsResponderEcho
