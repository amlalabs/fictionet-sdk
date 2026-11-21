import DnsWire

/-!
# Every name the decoder accepts is a valid name

RFC 1035 2.3.4 limits labels to 63 octets and names to 255 octets, and
RFC 1035 4.1.4 lets a name end in a pointer to "a prior occurance" of a name
in the message. `DnsWire` proves the question names of a decoded message
valid. Here the same holds for every name the message carries: the owner of
every record in the answer, authority and additional sections, and every
name field of its RDATA, in the RFC 1035 formats (NS, MD, MF, CNAME, SOA,
MB, MG, MR, PTR, MINFO, MX) and in the parsed extension formats
(`RData.fields`), with either receiver profile and whatever the octets
(`decode_names`).

The proof carries `TableValid` (every name the compression table holds is
valid) through every field the decoder reads, since a pointer read later
may name any of them.
-/

namespace Dns.DecodedNames

open Dns.Wire

/-- The domain-name fields of RDATA, in wire order (RFC 1035 3.3; the
extension formats' name fields, `RData.fields`). -/
def rdataNames : RData → List Name
  | .ns n | .md n | .mf n | .cname n | .mb n | .mg n | .mr n | .ptr n => [n]
  | .soa a b _ _ _ _ _ | .minfo a b => [a, b]
  | .mx _ n => [n]
  | .fields _ ns _ => ns
  | _ => []

theorem tableValid_nil : TableValid [] := fun _ h => absurd h List.not_mem_nil

theorem tableValid_append {a b : Table} (ha : TableValid a) (hb : TableValid b) :
    TableValid (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact ha e he
  · exact hb e he

theorem decodeRDataNames_valid {msg : Bytes} (c : Bool) {e : Nat} (he : e ≤ msg.length) :
    ∀ (k p : Nat) {tbl : Table} {ns : List Name} {p' : Nat} {tbl' : Table},
    TableValid tbl → decodeRDataNames msg c e k p tbl = .ok (ns, p', tbl') →
    (∀ n ∈ ns, n.Valid) ∧ TableValid tbl'
  | 0, p, tbl, ns, p', tbl', ht, h => by
    simp only [decodeRDataNames, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨fun _ h => absurd h List.not_mem_nil, ht⟩
  | k + 1, p, tbl, ns, p', tbl', ht, h => by
    simp only [decodeRDataNames, bind, Except.bind] at h
    cases hn : decodeName msg (if c then tbl else []) e p with
    | error err => simp [hn] at h
    | ok x =>
      obtain ⟨n, q, t⟩ := x
      rw [hn] at h
      have hin : TableValid (if c then tbl else []) := by
        cases c
        · exact tableValid_nil
        · exact ht
      obtain ⟨hnv, htv⟩ := decodeName_valid hin he hn
      have hnext : TableValid (if c then t else t ++ tbl) := by
        cases c
        · exact tableValid_append htv ht
        · exact htv
      simp only at h
      cases hr : decodeRDataNames msg c e k q (if c then t else t ++ tbl) with
      | error err => simp [hr] at h
      | ok y =>
        obtain ⟨ns', q', t'⟩ := y
        rw [hr] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        obtain ⟨hv, hvt⟩ := decodeRDataNames_valid c he k q hnext hr
        refine ⟨?_, hvt⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hnv
        · exact hv x hx

theorem decodeExtension_valid {msg : Bytes} {legacy : Bool} {tbl : Table} {fmt : RDataFormat}
    {s e : Nat} (he : e ≤ msg.length) (ht : TableValid tbl) {rd : RData} {tbl' : Table}
    (h : decodeExtension msg legacy tbl fmt s e = .ok (rd, tbl')) :
    (∀ n ∈ rdataNames rd, n.Valid) ∧ TableValid tbl' := by
  unfold decodeExtension at h
  cases hl : extensionLayout msg fmt s e with
  | error err => simp [hl, bind, Except.bind] at h
  | ok x =>
    simp only [hl, bind, Except.bind] at h
    by_cases hle : s + x.1 > e
    · simp [hle] at h
    · simp only [hle, ↓reduceIte] at h
      cases hn : decodeRDataNames msg (legacy && fmt.legacy) e x.2 (s + x.1) tbl with
      | error err => simp [hn] at h
      | ok y =>
        obtain ⟨ns, p, t⟩ := y
        rw [hn] at h
        obtain ⟨hv, hvt⟩ := decodeRDataNames_valid _ he _ _ ht hn
        simp only at h
        cases fmt <;> simp only [pure, Except.pure] at h <;> (repeat' split at h) <;>
          simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
          (obtain ⟨rfl, rfl⟩ := h; exact ⟨hv, hvt⟩)

theorem decodeRData_valid {msg : Bytes} {opq : Bool} {tbl : Table} {fmt : RDataFormat}
    {s e : Nat} (he : e ≤ msg.length) (ht : TableValid tbl) {rd : RData} {tbl' : Table}
    (h : decodeRData msg opq tbl fmt s e = .ok (rd, tbl')) :
    (∀ n ∈ rdataNames rd, n.Valid) ∧ TableValid tbl' := by
  cases fmt
  all_goals first
    | exact decodeExtension_valid he ht h
    | skip
  all_goals simp only [decodeRData, bind, Except.bind, pure, Except.pure] at h
  case ns | md | mf | cname | mb | mg | mr | ptr =>
    cases hn : decodeName msg tbl e s with
    | error err => simp [hn] at h
    | ok v =>
      obtain ⟨n1, p1, t1⟩ := v
      obtain ⟨hv1, ht1⟩ := decodeName_valid ht he hn
      rw [hn] at h
      dsimp only at h
      (repeat' split at h) <;> simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [rdataNames, hv1], ht1⟩
  case mx =>
    by_cases h2 : s + 2 > e
    · simp [h2, throw, throwThe, MonadExceptOf.throw] at h
    simp only [h2, ↓reduceIte] at h
    cases hn : decodeName msg tbl e (s + 2) with
    | error err => simp [hn] at h
    | ok v =>
      obtain ⟨n1, p1, t1⟩ := v
      obtain ⟨hv1, ht1⟩ := decodeName_valid ht he hn
      rw [hn] at h
      dsimp only at h
      (repeat' split at h) <;> simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [rdataNames, hv1], ht1⟩
  case soa | minfo =>
    cases hn : decodeName msg tbl e s with
    | error err => simp [hn] at h
    | ok v =>
      obtain ⟨n1, p1, t1⟩ := v
      obtain ⟨hv1, ht1⟩ := decodeName_valid ht he hn
      rw [hn] at h
      dsimp only at h
      cases hn2 : decodeName msg t1 e p1 with
      | error err => simp [hn2] at h
      | ok w =>
        obtain ⟨n2, p2, t2⟩ := w
        obtain ⟨hv2, ht2⟩ := decodeName_valid ht1 he hn2
        rw [hn2] at h
        dsimp only at h
        (repeat' split at h) <;> simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, ht2⟩
        intro n hn
        simp only [rdataNames, List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl
        · exact hv1
        · exact hv2
  all_goals (repeat' split at h) <;>
    simp only [Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (obtain ⟨rfl, rfl⟩ := h
     exact ⟨by simp [rdataNames], ht⟩)

theorem decodeRecord_valid {msg : Bytes} {opq : Bool} {tbl : Table} {pos : Nat}
    (ht : TableValid tbl) {a : AdditionalRecord} {p : Nat} {tbl' : Table}
    (h : decodeRecord msg opq tbl pos = .ok (a, p, tbl')) :
    (∀ r, a = .rr r → r.name.Valid ∧ ∀ n ∈ rdataNames r.rdata, n.Valid) ∧ TableValid tbl' := by
  unfold decodeRecord at h
  cases hx : decodeName msg tbl msg.length pos with
  | error err => simp [hx, bind, Except.bind] at h
  | ok x =>
    obtain ⟨n, e, t⟩ := x
    obtain ⟨hnv, htv⟩ := decodeName_valid ht (Nat.le_refl _) hx
    simp only [hx, bind, Except.bind] at h
    by_cases h1 : e + 10 > msg.length
    · simp [h1] at h
    · by_cases h2 : e + 10 + be16 msg (e + 8) > msg.length
      · simp [h1, h2] at h
      · simp only [h1, h2, ↓reduceIte] at h
        by_cases h3 : be16 msg e = RRType.opt
        · simp only [h3, ↓reduceIte] at h
          by_cases h0 : octet msg pos ≠ 0
          · simp [h0, throw, throwThe, MonadExceptOf.throw] at h
          simp only [h0, ↓reduceIte] at h
          cases ho : decodeOptions msg (e + 10 + be16 msg (e + 8)) (e + 10) with
          | error err => simp [ho] at h
          | ok o =>
            simp only [ho, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, -, h3⟩ := h
            subst h3
            refine ⟨fun r hr => ?_, htv⟩
            rw [← h1] at hr
            cases hr
        · simp only [h3, ↓reduceIte] at h
          cases hy : decodeRData msg opq t (rdataFormat (be16 msg e) (be16 msg (e + 2))) (e + 10)
              (e + 10 + be16 msg (e + 8)) with
          | error err => simp [hy] at h
          | ok y =>
            obtain ⟨rd, t'⟩ := y
            rw [hy] at h
            obtain ⟨hrv, htv'⟩ := decodeRData_valid (by omega) htv hy
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            refine ⟨fun r hr => ?_, htv'⟩
            cases hr
            exact ⟨hnv, hrv⟩

theorem decodeRecords_valid (msg : Bytes) (opq : Bool) :
    ∀ (k : Nat) {tbl : Table} {pos : Nat} {as : List AdditionalRecord} {p : Nat} {tbl' : Table},
    TableValid tbl → decodeRecords msg opq k tbl pos = .ok (as, p, tbl') →
    (∀ a ∈ as, ∀ r, a = .rr r → r.name.Valid ∧ ∀ n ∈ rdataNames r.rdata, n.Valid) ∧
      TableValid tbl'
  | 0, tbl, pos, as, p, tbl', ht, h => by
    simp only [decodeRecords, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨fun _ h => absurd h List.not_mem_nil, ht⟩
  | k + 1, tbl, pos, as, p, tbl', ht, h => by
    simp only [decodeRecords, bind, Except.bind] at h
    cases hx : decodeRecord msg opq tbl pos with
    | error err => simp [hx] at h
    | ok x =>
      obtain ⟨a, q, t⟩ := x
      rw [hx] at h
      obtain ⟨hav, htv⟩ := decodeRecord_valid ht hx
      simp only at h
      cases hy : decodeRecords msg opq k t q with
      | error err => simp [hy] at h
      | ok y =>
        obtain ⟨as', q', t'⟩ := y
        rw [hy] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        obtain ⟨hv, hvt⟩ := decodeRecords_valid msg opq k htv hy
        refine ⟨?_, hvt⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hav
        · exact hv b hb

theorem plainRRs_mem : ∀ {as : List AdditionalRecord} {rs : List RR}, plainRRs as = .ok rs →
    ∀ r ∈ rs, AdditionalRecord.rr r ∈ as
  | [], rs, h => by
    simp only [plainRRs, pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro r hr
    cases hr
  | .rr x :: rest, rs, h => by
    simp only [plainRRs, bind, Except.bind] at h
    cases hp : plainRRs rest with
    | error err => simp [hp] at h
    | ok ys =>
      simp only [hp, pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (plainRRs_mem hp r hr)
  | .opt _ :: _, rs, h => by
    simp [plainRRs, throw, throwThe, MonadExceptOf.throw] at h

/-- Every name of every message the decoder accepts, with either profile and
whatever the octets, is a valid name (RFC 1035 2.3.4): the question names,
the owner of every record and every domain-name field of its RDATA. -/
theorem decode_names {opq : Bool} {b : Bytes} {m : Message} (h : decodeWith opq b = .ok m) :
    (∀ q ∈ m.question, q.qname.Valid) ∧
    ∀ r ∈ m.records, r.name.Valid ∧ ∀ n ∈ rdataNames r.rdata, n.Valid := by
  refine ⟨decode_question_names h, ?_⟩
  unfold decodeWith at h
  simp only [bind, Except.bind] at h
  by_cases hl : b.length < 12
  · simp [hl] at h
  · simp only [hl, ↓reduceIte] at h
    cases hq : decodeQuestions b (be16 b 4) [] 12 with
    | error err => simp [hq] at h
    | ok q =>
      obtain ⟨qs, p, t⟩ := q
      have hqv := (decodeQuestions_valid _ tableValid_nil hq).2
      simp only [hq] at h
      cases ha : decodeRecords b opq (be16 b 6) t p with
      | error err => simp [ha] at h
      | ok a =>
        obtain ⟨as, p1, t1⟩ := a
        obtain ⟨hav, ht1⟩ := decodeRecords_valid b opq _ hqv ha
        simp only [ha] at h
        cases hpa : plainRRs as with
        | error err => simp [hpa] at h
        | ok an =>
          simp only [hpa] at h
          cases hn : decodeRecords b opq (be16 b 8) t1 p1 with
          | error err => simp [hn] at h
          | ok n =>
            obtain ⟨ns, p2, t2⟩ := n
            obtain ⟨hnv, ht2⟩ := decodeRecords_valid b opq _ ht1 hn
            simp only [hn] at h
            cases hpn : plainRRs ns with
            | error err => simp [hpn] at h
            | ok au =>
              simp only [hpn] at h
              cases hr : decodeRecords b opq (be16 b 10) t2 p2 with
              | error err => simp [hr] at h
              | ok r =>
                obtain ⟨ar, p3, t3⟩ := r
                obtain ⟨hrv, -⟩ := decodeRecords_valid b opq _ ht2 hr
                simp only [hr] at h
                by_cases ho : optCount ar > 1
                · simp [ho, throw, throwThe, MonadExceptOf.throw] at h
                by_cases hp : p3 ≠ b.length
                · simp [ho, hp, throw, throwThe, MonadExceptOf.throw] at h
                simp only [ho, hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
                subst h
                intro x hx
                simp only [Message.records, Message.additionalRRs, List.mem_append,
                  List.mem_filterMap] at hx
                rcases hx with (hx | hx) | ⟨y, hy, hyx⟩
                · exact hav _ (plainRRs_mem hpa x hx) x rfl
                · exact hnv _ (plainRRs_mem hpn x hx) x rfl
                · cases y with
                  | rr z =>
                    simp only [Option.some.injEq] at hyx
                    subst hyx
                    exact hrv _ hy _ rfl
                  | opt _ => cases hyx

end Dns.DecodedNames
