import Dns.Facts.Wire
import Dns.Facts.Spelling
import DnsEncFlatRData

/-! # Fields read with no table of prior occurrences: written in full

The encoder (`Message::emitter`, `WriteMessage`) takes its names and RDATA
as spans of the caller's octets. A name field the RFC spec's own decoder
reads with an empty table of prior occurrences (`Dns.decodeName B [] ..`)
holds no pointer: its octets are the name written out in full
(`Name.flat`), and the name is valid. EDNS options (`Dns.decodeOptions`)
are their octets (`Encode.option`). RDATA the spec decodes fits its format
(`RData.Fits`); a later name in RDATA may still point at an earlier one
(the spec threads its table through RDATA), so that its octets are the
RDATA in full is not a consequence but a separate fact about the input. These lemmas say so, for every
format; they name only the RFC spec (`rfc/dns`). -/

namespace DnsEncFlat

open Dns Dns.Encode Dns.Wire DnsEncFlatRData

/-- In-line labels read with the empty table: the octets from `pos` to the end
of the field are the name written out, and the field ends inside the limit. -/
theorem readLabels_nil (B : Bytes) :
    ∀ (n lim pos : Nat), lim - pos ≤ n → lim ≤ B.length →
    ∀ {ls : List (Nat × Label)} {tpos : Nat} {tail : Name} {e : Nat},
    readLabels B [] lim pos = .ok (ls, tpos, tail, e) →
    tail = [] ∧ pos < e ∧ e ≤ lim ∧ slice B pos (e - pos) = Name.flat (ls.map Prod.snd) := by
  intro n
  induction n with
  | zero =>
    intro lim pos hn hlim ls tpos tail e hr
    rw [readLabels] at hr
    dsimp only at hr
    split at hr
    · omega
    · cases hr
  | succ n ih =>
    intro lim pos hn hlim ls tpos tail e hr
    rw [readLabels] at hr
    dsimp only at hr
    split at hr
    · rename_i hlt
      split at hr
      · rename_i hb0
        cases hr
        have hb0' : (B.getD pos 0).toNat = 0 := hb0
        have hz : B.getD pos 0 = 0 := Eq.symm (UInt8.toNat_inj.mp (Eq.symm hb0'))
        refine ⟨rfl, by omega, by omega, ?_⟩
        rw [show pos + 1 - pos = 1 by omega, slice_one B (by omega), hz]
        simp [Name.flat]
      · rename_i hb
        split at hr
        · rename_i hb64
          split at hr
          · rename_i hle
            split at hr
            · rename_i ls' tp' tl' e' hrec
              cases hr
              obtain ⟨htl, hpe, hel, hs⟩ := ih lim (pos + 1 + octet B pos) (by omega) hlim hrec
              refine ⟨htl, by omega, hel, ?_⟩
              have hlen : (slice B (pos + 1) (octet B pos)).length = octet B pos :=
                slice_length B (by omega)
              rw [slice_append_split B (p := pos) (q := pos + 1 + octet B pos) (r := e)
                (by omega) (by omega), show pos + 1 + octet B pos - pos = 1 + octet B pos by omega,
                slice_add, slice_one B (by omega), hs, List.map_cons, flat_cons, hlen, octet_toUInt8]
              simp
            · cases hr
          · cases hr
        · split at hr
          · split at hr
            · split at hr
              · rename_i tl hl
                simp at hl
              · cases hr
            · cases hr
          · split at hr <;> cases hr
    · cases hr

/-- A name field the spec reads with no table holds the name in line: its
octets from `p` to where the field ends are `Name.flat` of the name, and
the name is valid (RFC 1035 3.1, 2.3.4). -/
theorem decodeName_nil (B : Bytes) (lim p : Nat) {n : Name} {e : Nat} {t : Table}
    (h : decodeName B [] lim p = .ok (n, e, t)) (hlim : lim ≤ B.length) :
    p < e ∧ e ≤ lim ∧ slice B p (e - p) = n.flat ∧ n.Valid := by
  have hv := decodeName_valid tableValid_nil hlim h
  unfold decodeName at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hr
    obtain ⟨ls, tpos, tail, e'⟩ := v
    obtain ⟨htl, hpe, hel, hsl⟩ := readLabels_nil B (lim - p) lim p (Nat.le_refl _) hlim hr
    subst htl
    simp only at h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hpe, hel, by simpa using hsl, hv.1⟩

/-- EDNS options the spec reads fill their octets: each is `Encode.option`
of what is read (RFC 6891 6.1.2). -/
theorem decodeOptions_nil (B : Bytes) {lim p : Nat} {os : List EdnsOption}
    (h : decodeOptions B lim p = .ok os) (hp : p ≤ lim) (hlim : lim ≤ B.length) :
    os.flatMap option = slice B p (lim - p) ∧ ∀ op ∈ os, op.data.length < 2 ^ 16 := by
  have key : ∀ (n q : Nat) (ys : List EdnsOption), lim - q ≤ n → q ≤ lim →
      decodeOptions B lim q = .ok ys →
      ys.flatMap option = slice B q (lim - q) ∧ ∀ op ∈ ys, op.data.length < 2 ^ 16 := by
    intro n
    induction n with
    | zero =>
      intro q ys hn hq hy
      rw [decodeOptions] at hy
      split at hy
      · omega
      · simp only [Except.ok.injEq] at hy
        subst hy
        refine ⟨?_, fun _ hm => absurd hm List.not_mem_nil⟩
        rw [show lim - q = 0 by omega]
        simp [slice]
    | succ n ih =>
      intro q ys hn hq hy
      rw [decodeOptions] at hy
      split at hy
      · rename_i hlt
        split at hy
        · rename_i hfit
          cases hrec : decodeOptions B lim (q + 4 + be16 B (q + 2)) with
          | error err => simp [hrec] at hy
          | ok rest =>
            simp only [hrec, Except.ok.injEq] at hy
            subst hy
            obtain ⟨ih1, ih2⟩ := ih (q + 4 + be16 B (q + 2)) rest (by omega) (by omega) hrec
            have hcode : (bits 16 (be16 B q)).val = be16 B q := Nat.mod_eq_of_lt (be16_lt B q)
            have hopt : Encode.option (EdnsOption.mk (bits 16 (be16 B q))
                (slice B (q + 4) (be16 B (q + 2)))) =
                slice B q 2 ++ slice B (q + 2) 2 ++ slice B (q + 4) (be16 B (q + 2)) := by
              simp only [Encode.option]
              rw [hcode, beBytes_be16 (by omega : q + 2 ≤ B.length),
                slice_length B (by omega : q + 4 + be16 B (q + 2) ≤ B.length),
                beBytes_be16 (by omega : q + 2 + 2 ≤ B.length)]
            have e1 := slice_append_split B (p := q) (q := q + 2) (r := q + 4) (by omega) (by omega)
            have e2 := slice_append_split B (p := q) (q := q + 4) (r := lim) (by omega) (by omega)
            have e3 := slice_append_split B (p := q + 4) (q := q + 4 + be16 B (q + 2)) (r := lim)
              (by omega) (by omega)
            rw [show q + 2 - q = 2 by omega, show q + 4 - (q + 2) = 2 by omega] at e1
            rw [e1] at e2
            rw [show q + 4 + be16 B (q + 2) - (q + 4) = be16 B (q + 2) by omega] at e3
            constructor
            · rw [List.flatMap_cons, ih1, hopt, e2, e3]
              simp only [List.append_assoc]
            · intro op' hm
              rcases List.mem_cons.mp hm with rfl | hm
              · rw [slice_length B (by omega : q + 4 + be16 B (q + 2) ≤ B.length)]
                exact be16_lt B (q + 2)
              · exact ih2 op' hm
        · cases hy
      · simp only [Except.ok.injEq] at hy
        subst hy
        refine ⟨?_, fun _ hm => absurd hm List.not_mem_nil⟩
        rw [show lim - q = 0 by omega]
        simp [slice]
  exact key _ p os (Nat.le_refl _) hp h

/-- `expectEnd` followed by a result: the field ends where the RDATA ends, and
the result is the one returned (RFC 1035 3.2.1). -/
theorem expectEnd_then {p e : Nat} {β : Type} {x r : β}
    (h : (expectEnd p e >>= fun _ => (pure x : Except DecodeError β)) = .ok r) :
    p = e ∧ x = r := by
  unfold expectEnd at h
  by_cases hne : p = e
  · simp only [hne, ↓reduceIte] at h
    have h' : Except.ok x = Except.ok r := h
    exact ⟨hne, Except.ok.inj h'⟩
  · simp only [hne, ↓reduceIte] at h
    cases h

/-- A name field whose RDATA is one name: the name is valid and the RDATA ends
with it (RFC 1035 3.3). -/
theorem oneName_fits {B : Bytes} {e s : Nat} {mk : Name → RData} {fmt : RDataFormat}
    {rd : RData} {t : Table} (he : e ≤ B.length) (hmk : ∀ n : Name, n.Valid → RData.Fits fmt (mk n))
    (h : (do
        let (n, p, tbl) ← decodeName B [] e s
        expectEnd p e
        pure (mk n, tbl) : Except DecodeError (RData × Table)) = .ok (rd, t)) :
    RData.Fits fmt rd := by
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hv
    obtain ⟨n, p, t1⟩ := v
    have hn := (decodeName_valid tableValid_nil he hv).1
    obtain ⟨-, hr⟩ := expectEnd_then h
    cases hr
    exact hmk _ hn

/-- RDATA the spec reads, from an empty table of prior occurrences, fits
the format its TYPE and CLASS select: valid names, character-strings of at
most 255 octets, the extension layouts and tails (RFC 1035 3.3, 3.4; RFC
3596 2.2; RFC 3597; the extension formats). -/
theorem decodeRData_fits (B : Bytes) (opq : Bool) (fmt : RDataFormat) {s e : Nat} {rd : RData}
    {t : Table} (h : decodeRData B opq [] fmt s e = .ok (rd, t)) (hse : s ≤ e)
    (he : e ≤ B.length) :
    RData.Fits fmt rd := by
  have _hse := hse
  unfold decodeRData at h
  cases fmt
  case a =>
    dsimp only at h
    obtain ⟨-, hr⟩ := expectEnd_then h
    cases hr
    trivial
  case aaaa =>
    dsimp only at h
    obtain ⟨-, hr⟩ := expectEnd_then h
    cases hr
    trivial
  case wks =>
    dsimp only at h
    by_cases hc : s + 5 > e
    · simp only [hc, ↓reduceIte] at h
      cases h
    · simp only [hc, ↓reduceIte] at h
      have h' : Except.ok _ = Except.ok (rd, t) := h
      cases h'
      trivial
  case null =>
    dsimp only at h
    have h' : Except.ok _ = Except.ok (rd, t) := h
    cases h'
    trivial
  case unknown =>
    dsimp only at h
    have h' : Except.ok _ = Except.ok (rd, t) := h
    cases h'
    trivial
  case ns =>
    exact oneName_fits (mk := RData.ns) he (fun _ hn => hn) h
  case md =>
    exact oneName_fits (mk := RData.md) he (fun _ hn => hn) h
  case mf =>
    exact oneName_fits (mk := RData.mf) he (fun _ hn => hn) h
  case cname =>
    exact oneName_fits (mk := RData.cname) he (fun _ hn => hn) h
  case mb =>
    exact oneName_fits (mk := RData.mb) he (fun _ hn => hn) h
  case mg =>
    exact oneName_fits (mk := RData.mg) he (fun _ hn => hn) h
  case mr =>
    exact oneName_fits (mk := RData.mr) he (fun _ hn => hn) h
  case ptr =>
    exact oneName_fits (mk := RData.ptr) he (fun _ hn => hn) h
  case soa =>
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    rename_i v1 hv1
    obtain ⟨mn, p1, t1⟩ := v1
    have hm := decodeName_valid tableValid_nil he hv1
    dsimp only at h
    split at h
    · cases h
    rename_i v2 hv2
    obtain ⟨rn, p2, t2⟩ := v2
    have hr := decodeName_valid hm.2 he hv2
    dsimp only at h
    obtain ⟨-, hx⟩ := expectEnd_then h
    cases hx
    exact ⟨hm.1, hr.1⟩
  case minfo =>
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    rename_i v1 hv1
    obtain ⟨r, p1, t1⟩ := v1
    have hr := decodeName_valid tableValid_nil he hv1
    split at h
    · cases h
    rename_i v2 hv2
    obtain ⟨em, p2, t2⟩ := v2
    have hem := decodeName_valid hr.2 he hv2
    dsimp only at h
    obtain ⟨-, hx⟩ := expectEnd_then h
    cases hx
    exact ⟨hr.1, hem.1⟩
  case mx =>
    dsimp only at h
    by_cases hc : s + 2 > e
    · simp only [hc, ↓reduceIte] at h
      cases h
    · simp only [hc, ↓reduceIte] at h
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      rename_i v hv
      obtain ⟨x, p, t1⟩ := v
      have hx := (decodeName_valid tableValid_nil he hv).1
      dsimp only at h
      obtain ⟨-, hq⟩ := expectEnd_then h
      cases hq
      exact hx
  case hinfo =>
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    rename_i v1 hv1
    obtain ⟨cpu, p1⟩ := v1
    have sp1 := decodeCharString_spec he hv1
    dsimp only at h
    split at h
    · cases h
    rename_i v2 hv2
    obtain ⟨os, p2⟩ := v2
    have sp2 := decodeCharString_spec he hv2
    dsimp only at h
    obtain ⟨-, hx⟩ := expectEnd_then h
    cases hx
    exact ⟨sp1.1, sp2.1⟩
  case txt =>
    dsimp only at h
    by_cases hc : s = e
    · simp only [hc, ↓reduceIte] at h
      cases h
    · simp only [hc, ↓reduceIte] at h
      simp only [bind, Except.bind] at h
      split at h
      · cases h
      rename_i strs hs
      have sp := decodeCharStrings_spec B (e - s) e s (Nat.le_refl _) hs
      have hne := sp.2 (by omega)
      have h' : Except.ok _ = Except.ok (rd, t) := h
      cases h'
      exact ⟨hne, sp.1⟩
  all_goals exact decodeExtension_fits B opq _ he h

end DnsEncFlat
