import FictionetEngineDns

/-! # `responder::read::take`, the one place proofs read it

`take` keeps what the responder needs of one reader event: it counts the
questions and keeps the first, counts the OPT records of the additional
section and keeps the first; every other event leaves the query as it is. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Responder.Read


/-- The first question after one more question: the question itself when
none was taken before, else the one kept. -/
inductive NextFirst (q : responder.read.Query) (asked : fictionet_proto_dns.dns_message.Question) :
    Option responder.read.Asked → Prop
  | first {a : responder.read.Asked} (none_yet : q.questions = 0#usize)
      (named : a.name = asked.name.wire) (kind : a.kind = asked.kind)
      (cls : a.class = asked.class) : NextFirst q asked (some a)
  | kept (later : q.questions ≠ 0#usize) : NextFirst q asked q.first

/-- The first OPT after one more OPT record: that record's CLASS and TTL when
none was taken before, else the one kept. -/
inductive NextOpt (q : responder.read.Query) (record : fictionet_proto_dns.dns_message.Record) :
    Option responder.read.Opt → Prop
  | first {o : responder.read.Opt} (none_yet : q.opts = 0#usize)
      (payload : o.payload = record.class) (ttl : o.ttl = record.ttl) : NextOpt q record (some o)
  | kept (later : q.opts ≠ 0#usize) : NextOpt q record q.opt

/-- What `take` does with one event. -/
inductive Take (q : responder.read.Query) :
    fictionet_proto_dns.dns_message.Event → responder.read.Query → Prop
  | header {h : fictionet_proto_dns.dns_message.Header} : Take q (.Header h) q
  | question {asked : fictionet_proto_dns.dns_message.Question} {n : Std.Usize}
      {o : Option responder.read.Asked} (count : n.val = q.questions.val + 1)
      (first : NextFirst q asked o) :
      Take q (.Question asked) { q with questions := n, first := o }
  | opt {record : fictionet_proto_dns.dns_message.Record} {n : Std.Usize}
      {o : Option responder.read.Opt} (kind : record.kind = 41#u16)
      (count : n.val = q.opts.val + 1) (first : NextOpt q record o) :
      Take q (.Record .Additional record) { q with opts := n, opt := o }
  | other {sec : fictionet_proto_dns.dns_message.Section}
      {record : fictionet_proto_dns.dns_message.Record}
      (notOpt : sec ≠ .Additional ∨ record.kind ≠ 41#u16) : Take q (.Record sec record) q
private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all
private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]
private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

/-- The effect lemma of `read::take`. -/
theorem take_effect (q : responder.read.Query) (ev : fictionet_proto_dns.dns_message.Event)
    (q' : responder.read.Query) :
    responder.read.take q ev = ok q' ↔ Take q ev q' := by
  constructor
  · intro e
    unfold responder.read.take at e
    cases ev with
    | Header h => rw [ok.injEq] at e; subst e; exact .header
    | Question asked =>
      obtain ⟨o, ho, e⟩ := bind_eq_ok.mp e
      obtain ⟨n, hn, e⟩ := bind_eq_ok.mp e
      rw [ok.injEq] at e
      subst e
      refine .question ((add_iff _ _ _).mp hn) ?_
      by_cases h0 : q.questions = 0#usize
      · simp only [h0, ↓reduceIte, ok.injEq] at ho
        subst ho
        exact .first h0 rfl rfl rfl
      · simp only [h0, ↓reduceIte, ok.injEq] at ho
        subst ho
        exact .kept h0
    | Record sec record =>
      cases sec with
      | Answer =>
        simp only [bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at e
        subst e; exact .other (Or.inl (fun h => nomatch h))
      | Authority =>
        simp only [bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at e
        subst e; exact .other (Or.inl (fun h => nomatch h))
      | Additional =>
        simp only [bind_ok, Bool.true_and] at e
        by_cases hk : record.kind = 41#u16
        · simp only [hk, decide_true, ↓reduceIte] at e
          obtain ⟨o, ho, e⟩ := bind_eq_ok.mp e
          obtain ⟨n, hn, e⟩ := bind_eq_ok.mp e
          rw [ok.injEq] at e
          subst e
          refine .opt hk ((add_iff _ _ _).mp hn) ?_
          by_cases h0 : q.opts = 0#usize
          · simp only [h0, ↓reduceIte, ok.injEq] at ho
            subst ho
            exact .first h0 rfl rfl
          · simp only [h0, ↓reduceIte, ok.injEq] at ho
            subst ho
            exact .kept h0
        · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at e
          subst e; exact .other (Or.inr hk)
  · intro w
    unfold responder.read.take
    cases w with
    | header => rfl
    | @question asked n o count first =>
      have hadd : q.questions + 1#usize = ok n := (add_iff _ _ _).mpr (by rw [count]; rfl)
      cases first with
      | @first a none_yet named kind cls =>
        dsimp only
        simp only [eq_true none_yet, ↓reduceIte, bind_ok, hadd]
        cases a; simp_all
      | kept later =>
        dsimp only
        simp only [eq_false later, ↓reduceIte, bind_ok, hadd]
    | @opt record n o kind count first =>
      have hadd : q.opts + 1#usize = ok n := (add_iff _ _ _).mpr (by rw [count]; rfl)
      simp only [bind_ok, kind, decide_true, Bool.and_self, ↓reduceIte]
      cases first with
      | @first o none_yet payload ttl =>
        simp only [eq_true none_yet, ↓reduceIte, bind_ok, hadd]
        cases o; simp_all
      | kept later =>
        try dsimp only
        simp only [eq_false later, ↓reduceIte, bind_ok, hadd]
    | @other sec record notOpt =>
      cases sec with
      | Answer => simp only [bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      | Authority => simp only [bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      | Additional =>
        have hk : record.kind ≠ 41#u16 := by
          rcases notOpt with h | h
          · exact absurd rfl h
          · exact h
        simp only [bind_ok, Bool.true_and, hk, decide_false, Bool.false_eq_true, ↓reduceIte]

end DnsEffect.Responder.Read

namespace DnsEffect.Responder.Read

/-- `take` answers whenever both of its counters can grow by one. -/
theorem take_total (q : responder.read.Query) (ev : fictionet_proto_dns.dns_message.Event)
    (hq : q.questions.val + 1 ≤ Usize.max) (ho : q.opts.val + 1 ≤ Usize.max) :
    ∃ q', responder.read.take q ev = ok q' := by
  obtain ⟨n, hn, -⟩ := ok_of_spec (UScalar.add_spec (x := q.questions) (y := 1#usize) (by scalar_tac))
  obtain ⟨m, hm, -⟩ := ok_of_spec (UScalar.add_spec (x := q.opts) (y := 1#usize) (by scalar_tac))
  unfold responder.read.take
  cases ev with
  | Header _ => exact ⟨_, rfl⟩
  | Question asked =>
    by_cases h0 : q.questions = 0#usize
    · have hn' := hn
      rw [h0] at hn'
      simp only [h0, ↓reduceIte, bind_ok, hn']
      exact ⟨_, rfl⟩
    · simp only [h0, ↓reduceIte, bind_ok, hn]
      exact ⟨_, rfl⟩
  | Record sec record =>
    cases sec with
    | Answer => simp
    | Authority => simp
    | Additional =>
      by_cases hk : record.kind = 41#u16
      · by_cases h0 : q.opts = 0#usize
        · have hm' := hm
          rw [h0] at hm'
          simp only [bind_ok, hk, h0, decide_true, Bool.and_self, Bool.and_true, ↓reduceIte, hm']
          exact ⟨_, rfl⟩
        · simp only [bind_ok, hk, h0, decide_true, Bool.and_self, Bool.and_true, ↓reduceIte, hm]
          exact ⟨_, rfl⟩
      · simp [hk]

end DnsEffect.Responder.Read
