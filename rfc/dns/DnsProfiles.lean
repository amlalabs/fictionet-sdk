import DnsProtoSpec

/-!
# The two receiver profiles read a strictly decodable message the same way

`DnsProtoSpec` has two receiver profiles (`ReceiverDecodes`): `decode`
follows the decompression RFC 3597 4 requires ("Receiving servers MUST
decompress domain names in RRs of well-known type"), and `decodeLenient`
also takes its SHOULD ("SHOULD also decompress RRs of type RP, AFSDB, RT,
SIG, PX, NXT, NAPTR, and SRV"). The only difference is the table a name
field in those eight formats is read against.

`decodeLenient_of_decode`: every octet string `decode` accepts,
`decodeLenient` accepts too, with the same message. A name read against the
empty table followed no pointer, so the table it is read against does not
matter. In particular every octet string a sender may send (`Encodes`)
means the same message to both profiles (`encodes_lenient`).

`lenient_differs`: the converse is false. A SRV record whose target is a
pointer is read by `decodeLenient` and refused by `decode`, which is the
point of the SHOULD.
-/

namespace Dns.Profiles

/-! ## A name read against the empty table -/

/-- Labels read with the empty table never came through a pointer (RFC
1035 4.1.4: a pointer names an entry of the table), so any other table reads
the same labels. -/
theorem readLabels_empty (msg : Bytes) (tbl : Table) (limit : Nat) :
    ∀ (n pos : Nat), limit - pos = n →
    ∀ {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat},
    readLabels msg [] limit pos = .ok (ls, tpos, tail, e) →
    tail = [] ∧ readLabels msg tbl limit pos = .ok (ls, tpos, [], e) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro pos hn ls tpos tail e h
    rw [readLabels] at h
    rw [readLabels]
    by_cases hp : pos < limit
    · simp only [hp, ↓reduceDIte] at h ⊢
      by_cases h0 : octet msg pos = 0
      · simp only [h0, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp
      · simp only [h0, ↓reduceIte] at h ⊢
        by_cases h64 : octet msg pos < 64
        · simp only [h64, ↓reduceIte] at h ⊢
          by_cases hl : pos + 1 + octet msg pos ≤ limit
          · simp only [hl, ↓reduceIte] at h ⊢
            split at h
            · next ls' tpos' tail' e' hr =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              obtain ⟨ht, hr'⟩ := ih (limit - (pos + 1 + octet msg pos)) (by omega) _ rfl hr
              exact ⟨ht, by rw [hr']⟩
            · cases h
          · simp only [hl, ↓reduceIte] at h
            cases h
        · simp only [h64, ↓reduceIte] at h ⊢
          by_cases h192 : 192 ≤ octet msg pos
          · simp only [h192, ↓reduceIte] at h
            split at h
            · simp at h
            · cases h
          · simp only [h192, ↓reduceIte] at h
            split at h <;> cases h
    · simp only [hp, ↓reduceDIte] at h
      cases h

/-- A name `decodeName` reads against the empty table, it reads the same way
against any table, and the table it returns is the new entries followed by
the old table. -/
theorem decodeName_empty {msg : Bytes} (tbl : Table) {limit pos : Nat} {n : Name} {e : Nat}
    {t : Table} (h : decodeName msg [] limit pos = .ok (n, e, t)) :
    decodeName msg tbl limit pos = .ok (n, e, t ++ tbl) := by
  unfold decodeName at h ⊢
  simp only [bind, Except.bind] at h ⊢
  split at h
  · cases h
  · next r hr =>
    obtain ⟨ls, tpos, tail, e'⟩ := r
    obtain ⟨ht, hr'⟩ := readLabels_empty msg tbl limit _ pos rfl hr
    subst ht
    rw [hr']
    simp only at h ⊢
    split at h
    · cases h
    · next hw =>
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [List.append_nil] at hw
      simp [hw, pure, Except.pure]

/-! ## Through the RDATA decoder -/

theorem decodeRDataNames_lenient (msg : Bytes) (e : Nat) :
    ∀ (k p : Nat) (tbl : Table) {r : List Name × Nat × Table},
    decodeRDataNames msg false e k p tbl = .ok r → decodeRDataNames msg true e k p tbl = .ok r
  | 0, p, tbl, r, h => h
  | k + 1, p, tbl, r, h => by
    simp only [decodeRDataNames, bind, Except.bind, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    · cases h
    · next x hx =>
      obtain ⟨n, p', t⟩ := x
      rw [decodeName_empty tbl hx]
      simp only at h ⊢
      split at h
      · cases h
      · next y hy =>
        rw [decodeRDataNames_lenient msg e k p' (t ++ tbl) hy]
        exact h

theorem decodeExtension_lenient {msg : Bytes} {tbl : Table} {fmt : RDataFormat} {s e : Nat}
    {r : RData × Table} (h : decodeExtension msg false tbl fmt s e = .ok r) :
    decodeExtension msg true tbl fmt s e = .ok r := by
  unfold decodeExtension at h ⊢
  cases hl : extensionLayout msg fmt s e with
  | error err => simp [hl, bind, Except.bind] at h
  | ok x =>
    simp only [hl, bind, Except.bind] at h ⊢
    by_cases hle : s + x.1 > e
    · simp [hle] at h
    · simp only [hle, ↓reduceIte, Bool.false_and, Bool.true_and] at h ⊢
      cases hg : fmt.legacy
      · simpa only [Bool.false_eq_true] using h
      · cases hn : decodeRDataNames msg false e x.2 (s + x.1) tbl with
        | error err => simp [hn] at h
        | ok y =>
          rw [hn] at h
          rw [decodeRDataNames_lenient msg e _ _ tbl hn]
          exact h

theorem decodeRData_lenient {msg : Bytes} {tbl : Table} {fmt : RDataFormat} {s e : Nat}
    {r : RData × Table} (h : decodeRData msg false tbl fmt s e = .ok r) :
    decodeRData msg true tbl fmt s e = .ok r := by
  cases fmt
  all_goals first
    | exact h
    | exact decodeExtension_lenient h

theorem decodeRecord_lenient {msg : Bytes} {tbl : Table} {pos : Nat}
    {r : AdditionalRecord × Nat × Table} (h : decodeRecord msg false tbl pos = .ok r) :
    decodeRecord msg true tbl pos = .ok r := by
  unfold decodeRecord at h ⊢
  cases hx : decodeName msg tbl msg.length pos with
  | error err => simp [hx, bind, Except.bind] at h
  | ok x =>
    simp only [hx, bind, Except.bind] at h ⊢
    by_cases h1 : x.2.1 + 10 > msg.length
    · simp [h1] at h
    · by_cases h2 : x.2.1 + 10 + be16 msg (x.2.1 + 8) > msg.length
      · simp [h1, h2] at h
      · simp only [h1, h2, ↓reduceIte] at h ⊢
        by_cases h3 : be16 msg x.2.1 = RRType.opt
        · simpa only [h3, ↓reduceIte] using h
        · simp only [h3, ↓reduceIte] at h ⊢
          cases hy : decodeRData msg false x.2.2 (rdataFormat (be16 msg x.2.1)
              (be16 msg (x.2.1 + 2))) (x.2.1 + 10) (x.2.1 + 10 + be16 msg (x.2.1 + 8)) with
          | error err => simp [hy] at h
          | ok y =>
            rw [hy] at h
            rw [decodeRData_lenient hy]
            exact h

theorem decodeRecords_lenient (msg : Bytes) :
    ∀ (k : Nat) (tbl : Table) (pos : Nat) {r : List AdditionalRecord × Nat × Table},
    decodeRecords msg false k tbl pos = .ok r → decodeRecords msg true k tbl pos = .ok r
  | 0, tbl, pos, r, h => h
  | k + 1, tbl, pos, r, h => by
    simp only [decodeRecords, bind, Except.bind] at h ⊢
    cases hx : decodeRecord msg false tbl pos with
    | error err => simp [hx] at h
    | ok x =>
      rw [hx] at h
      rw [decodeRecord_lenient hx]
      simp only at h ⊢
      cases hy : decodeRecords msg false k x.2.2 x.2.1 with
      | error err => simp [hy] at h
      | ok y =>
        rw [hy] at h
        rw [decodeRecords_lenient msg k x.2.2 x.2.1 hy]
        exact h

/-! ## Whole messages -/

/-- Every octet string the strict profile decodes, the lenient profile
decodes to the same message (RFC 3597 4: the SHOULD widens what is read,
never changes it). -/
theorem decodeLenient_of_decode {b : Bytes} {m : Message} (h : decode b = .ok m) :
    decodeLenient b = .ok m := by
  unfold decode decodeLenient decodeWith at *
  simp only [bind, Except.bind] at h ⊢
  by_cases hl : b.length < 12
  · simp [hl] at h
  · simp only [hl, ↓reduceIte] at h ⊢
    cases hq : decodeQuestions b (be16 b 4) [] 12 with
    | error err => simp [hq] at h
    | ok q =>
      simp only [hq] at h ⊢
      cases ha : decodeRecords b false (be16 b 6) q.2.2 q.2.1 with
      | error err => simp [ha] at h
      | ok a =>
        simp only [ha, decodeRecords_lenient b _ _ _ ha] at h ⊢
        cases hpa : plainRRs a.1 with
        | error err => simp [hpa] at h
        | ok pa =>
          simp only [hpa] at h ⊢
          cases hn : decodeRecords b false (be16 b 8) a.2.2 a.2.1 with
          | error err => simp [hn] at h
          | ok n =>
            simp only [hn, decodeRecords_lenient b _ _ _ hn] at h ⊢
            cases hpn : plainRRs n.1 with
            | error err => simp [hpn] at h
            | ok pn =>
              simp only [hpn] at h ⊢
              cases hr : decodeRecords b false (be16 b 10) n.2.2 n.2.1 with
              | error err => simp [hr] at h
              | ok r =>
                simp only [hr, decodeRecords_lenient b _ _ _ hr] at h ⊢
                exact h

/-- What a sender may send for `m` (`Encodes`) both receiver profiles read
as the same message, equal to `m` up to the case of names behind pointers. -/
theorem encodes_lenient {m : Message} {b : Bytes} (h : Encodes m b) :
    ∃ actual, decode b = .ok actual ∧ decodeLenient b = .ok actual ∧ actual.canon = m.canon := by
  obtain ⟨⟨actual, hd, hc⟩, -, -⟩ := h
  exact ⟨actual, hd, decodeLenient_of_decode hd, hc⟩

/-! ## The profiles differ on compressed legacy RDATA -/

/-- A response for `a. SRV` whose SRV target is a pointer to the question
name at offset 12: header, question `a.` TYPE 33 CLASS 1, and one answer
whose owner and target are both that pointer. -/
def compressedSrv : Bytes :=
  [0, 1, 0x80, 0, 0, 1, 0, 1, 0, 0, 0, 0] ++
  [1, 97, 0, 0, 33, 0, 1] ++
  [0xC0, 12, 0, 33, 0, 1, 0, 0, 0, 60, 0, 8, 0, 1, 0, 1, 0, 53, 0xC0, 12]

/-- The strict profile refuses the pointer in the SRV target (RFC 3597 4
does not require decompressing SRV), and the lenient profile follows it
(RFC 3597 4: "SHOULD also decompress RRs of type ... SRV"). -/
theorem lenient_differs :
    (∃ err, decode compressedSrv = .error err) ∧ (∃ m, decodeLenient compressedSrv = .ok m) := by
  refine ⟨?_, ?_⟩
  · have h : (match decode compressedSrv with | .ok _ => false | .error _ => true) = true := by
      decide +kernel
    revert h
    cases decode compressedSrv with
    | ok _ => simp
    | error err => exact fun _ => ⟨err, rfl⟩
  · have h : (match decodeLenient compressedSrv with | .ok _ => true | .error _ => false) = true := by
      decide +kernel
    revert h
    cases decodeLenient compressedSrv with
    | ok m => exact fun _ => ⟨m, rfl⟩
    | error _ => simp

end Dns.Profiles
