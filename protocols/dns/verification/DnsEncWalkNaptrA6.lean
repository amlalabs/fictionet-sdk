import DnsEncWalkDefs
import DnsRData
import DnsName
import DnsData

/-! # The encoder's pass over RDATA written in full: NaptrA6

For NAPTR (RFC 3403 4.1) and A6 (RFC 2874 3.1.1), whose name field comes after octets the rule reads one by one: RDATA the RFC spec reads (`Dns.decodeRData`, sender profile,
no table) whose octets are that RDATA written in full (`Dns.flatRData`)
takes a `WalkPath` under the rule `DataRule::new` gives for its TYPE and
CLASS. -/

namespace DnsEncWalk
open Dns



theorem cs_ok {msg : Bytes} {e p : Nat} {v : Bytes} {p' : Nat}
    (h : decodeCharString msg e p = .ok (v, p')) :
    p < e ∧ p + 1 + octet msg p ≤ e ∧ p' = p + 1 + octet msg p := by
  unfold decodeCharString at h
  split at h
  · rename_i hc
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨hc.1, hc.2, h.2.symm⟩
  · cases h

theorem naptr_layout {msg : Bytes} {s e pl cnt : Nat}
    (h : extensionLayout msg .naptr s e = .ok (pl, cnt)) :
    ∃ c2 c3 p0, s + 4 < e ∧ c2 = s + 4 + 1 + octet msg (s + 4) ∧
      c2 < e ∧ c3 = c2 + 1 + octet msg c2 ∧ c3 < e ∧ p0 = c3 + 1 + octet msg c3 ∧
      p0 ≤ e ∧ pl = p0 - s ∧ cnt = 1 := by
  simp only [extensionLayout] at h
  by_cases hs : s + 4 > e
  · rw [ite_eq_left hs] at h
    exact absurd h (by intro h'; cases h')
  · rw [ite_eq_right hs] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    rename_i v1 hc1
    obtain ⟨b1, a⟩ := v1
    split at h
    · cases h
    rename_i v2 hc2
    obtain ⟨b2, a2⟩ := v2
    split at h
    · cases h
    rename_i v3 hc3
    obtain ⟨b3, a3⟩ := v3
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hpl, hcnt⟩ := h
    obtain ⟨k1, k1', k1''⟩ := cs_ok hc1
    obtain ⟨k2, k2', k2''⟩ := cs_ok hc2
    obtain ⟨k3, k3', k3''⟩ := cs_ok hc3
    exact ⟨a, a2, a3, by omega, k1'', by omega, k2'', by omega, k3'', by omega, by omega, hcnt.symm⟩

theorem naptr_parse {msg : Bytes} {s e : Nat} {rd : RData} {t : Table}
    (h : decodeRData msg false [] .naptr s e = .ok (rd, t)) :
    ∃ c2 c3 p0 n t', s + 4 < e ∧ c2 = s + 4 + 1 + octet msg (s + 4) ∧
      c2 < e ∧ c3 = c2 + 1 + octet msg c2 ∧ c3 < e ∧ p0 = c3 + 1 + octet msg c3 ∧
      p0 ≤ e ∧ decodeName msg [] e p0 = .ok (n, e, t') := by
  simp only [decodeRData, decodeExtension, bind, Except.bind] at h
  split at h
  · cases h
  rename_i v hL
  obtain ⟨pl, cnt⟩ := v
  obtain ⟨c2, c3, p0, k1, k2, k3, k4, k5, k6, k7, hpl, hcnt⟩ := naptr_layout hL
  subst hcnt
  rw [ite_eq_right (show ¬ s + pl > e by omega)] at h
  simp only [pure, Except.pure] at h
  split at h
  · cases h
  rename_i v2 hN
  have hsp : s + pl = p0 := by omega
  rw [hsp] at hN
  simp only [decodeRDataNames, bind, Except.bind, pure, Except.pure, Bool.false_and] at hN
  split at hN
  · cases hN
  rename_i v3 hD
  obtain ⟨n, p1, t1⟩ := v3
  simp only [ite_self] at hD
  have hv2 := Except.ok.inj hN
  subst hv2
  by_cases hpe : p1 = e
  · rw [hpe] at hD
    exact ⟨c2, c3, p0, n, t1, k1, k2, k3, k4, k5, k6, k7, hD⟩
  · exfalso
    simp [expectEnd, hpe] at h

theorem a6_layout {msg : Bytes} {s e pl cnt : Nat} (hle : s ≤ e)
    (h : extensionLayout msg .a6 s e = .ok (pl, cnt)) :
    s < e ∧ octet msg s ≤ 128 ∧ pl = 1 + (128 - octet msg s + 7) / 8 ∧
      cnt = (if octet msg s = 0 then 0 else 1) := by
  simp only [extensionLayout] at h
  by_cases hs : s = e ∨ octet msg s > 128
  · rw [ite_eq_left hs] at h
    change (Except.error DecodeError.rdataLengthMismatch : Except DecodeError (Nat × Nat)) =
      Except.ok (pl, cnt) at h
    cases h
  · rw [ite_eq_right hs] at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hpl, hcnt⟩ := h
    have hse : s < e := by omega
    omega

theorem a6_parse {msg : Bytes} {s e : Nat} {rd : RData} {t : Table} (hle : s ≤ e)
    (h : decodeRData msg false [] .a6 s e = .ok (rd, t)) :
    ∃ pl, s < e ∧ octet msg s ≤ 128 ∧ pl = 1 + (128 - octet msg s + 7) / 8 ∧ s + pl ≤ e ∧
      (octet msg s = 0 → s + pl = e) ∧
      (octet msg s ≠ 0 → ∃ n t', decodeName msg [] e (s + pl) = .ok (n, e, t')) := by
  simp only [decodeRData, decodeExtension, bind, Except.bind] at h
  split at h
  · cases h
  rename_i v hL
  obtain ⟨pl, cnt⟩ := v
  obtain ⟨hse, hb128, hpl, hcnt⟩ := a6_layout hle hL
  by_cases hz : octet msg s = 0
  · have hc : cnt = 0 := by simp [hcnt, hz]
    subst hc
    by_cases hgt : s + pl > e
    · simp only [hgt, ↓reduceIte] at h
      simp at h
    · simp only [hgt, ↓reduceIte] at h
      simp [decodeRDataNames, expectEnd, pure, Except.pure] at h
      by_cases hpe : s + pl = e
      · exact ⟨pl, hse, hb128, hpl, by omega, fun _ => hpe, fun h' => absurd hz h'⟩
      · exfalso
        simp only [hpe, ↓reduceIte] at h
        simp at h
  · have hc : cnt = 1 := by simp [hcnt, hz]
    subst hc
    by_cases hgt : s + pl > e
    · simp only [hgt, ↓reduceIte] at h
      simp at h
    · simp only [hgt, ↓reduceIte] at h
      simp only [decodeRDataNames, bind, Except.bind, pure, Except.pure, Bool.false_and, ite_self] at h
      split at h
      · cases h
      rename_i v3 hD
      obtain ⟨n, p1, t1⟩ := v3
      split at hD
      · cases hD
      rename_i v4 hDN
      obtain ⟨n4, p4, t4⟩ := v4
      simp only [Except.ok.injEq, Prod.mk.injEq] at hD
      obtain ⟨rfl, rfl, -⟩ := hD
      by_cases hpe : p4 = e
      · rw [hpe] at hDN
        exact ⟨pl, hse, hb128, hpl, by omega, fun h' => absurd h' hz, fun _ => ⟨n4, t4, hDN⟩⟩
      · exfalso
        simp [expectEnd, hpe] at h


theorem fmt_naptr {t c : Nat} (h : rdataFormat t c = .naptr) : t = 35 := by
  unfold rdataFormat at h
  by_cases h0 : t = RRType.a
  · simp only [h0, ↓reduceIte] at h
    by_cases hc : c = RRClass.inet <;> simp [hc] at h
  · simp only [h0, ↓reduceIte] at h
    by_cases h1 : t = RRType.ns
    · simp only [h1, ↓reduceIte] at h
      cases h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : t = RRType.md
      · simp only [h2, ↓reduceIte] at h
        cases h
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : t = RRType.mf
        · simp only [h3, ↓reduceIte] at h
          cases h
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : t = RRType.cname
          · simp only [h4, ↓reduceIte] at h
            cases h
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : t = RRType.soa
            · simp only [h5, ↓reduceIte] at h
              cases h
            · simp only [h5, ↓reduceIte] at h
              by_cases h6 : t = RRType.mb
              · simp only [h6, ↓reduceIte] at h
                cases h
              · simp only [h6, ↓reduceIte] at h
                by_cases h7 : t = RRType.mg
                · simp only [h7, ↓reduceIte] at h
                  cases h
                · simp only [h7, ↓reduceIte] at h
                  by_cases h8 : t = RRType.mr
                  · simp only [h8, ↓reduceIte] at h
                    cases h
                  · simp only [h8, ↓reduceIte] at h
                    by_cases h9 : t = RRType.null
                    · simp only [h9, ↓reduceIte] at h
                      cases h
                    · simp only [h9, ↓reduceIte] at h
                      by_cases h10 : t = RRType.wks
                      · simp only [h10, ↓reduceIte] at h
                        by_cases hc : c = RRClass.inet <;> simp [hc] at h
                      · simp only [h10, ↓reduceIte] at h
                        by_cases h11 : t = RRType.ptr
                        · simp only [h11, ↓reduceIte] at h
                          cases h
                        · simp only [h11, ↓reduceIte] at h
                          by_cases h12 : t = RRType.hinfo
                          · simp only [h12, ↓reduceIte] at h
                            cases h
                          · simp only [h12, ↓reduceIte] at h
                            by_cases h13 : t = RRType.minfo
                            · simp only [h13, ↓reduceIte] at h
                              cases h
                            · simp only [h13, ↓reduceIte] at h
                              by_cases h14 : t = RRType.mx
                              · simp only [h14, ↓reduceIte] at h
                                cases h
                              · simp only [h14, ↓reduceIte] at h
                                by_cases h15 : t = RRType.txt
                                · simp only [h15, ↓reduceIte] at h
                                  cases h
                                · simp only [h15, ↓reduceIte] at h
                                  by_cases h16 : t = 17
                                  · simp only [h16, ↓reduceIte] at h
                                    cases h
                                  · simp only [h16, ↓reduceIte] at h
                                    by_cases h17 : t = 18
                                    · simp only [h17, ↓reduceIte] at h
                                      cases h
                                    · simp only [h17, ↓reduceIte] at h
                                      by_cases h18 : t = 21
                                      · simp only [h18, ↓reduceIte] at h
                                        cases h
                                      · simp only [h18, ↓reduceIte] at h
                                        by_cases h19 : t = 24
                                        · simp only [h19, ↓reduceIte] at h
                                          cases h
                                        · simp only [h19, ↓reduceIte] at h
                                          by_cases h20 : t = 25 ∨ t = 48 ∨ t = 60
                                          · simp only [h20, ↓reduceIte] at h
                                            cases h
                                          · simp only [h20, ↓reduceIte] at h
                                            by_cases h21 : t = 26
                                            · simp only [h21, ↓reduceIte] at h
                                              by_cases hc : c = RRClass.inet <;> simp [hc] at h
                                            · simp only [h21, ↓reduceIte] at h
                                              by_cases h22 : t = RRType.aaaa
                                              · simp only [h22, ↓reduceIte] at h
                                                by_cases hc : c = RRClass.inet <;> simp [hc] at h
                                              · simp only [h22, ↓reduceIte] at h
                                                by_cases h23 : t = 30
                                                · simp only [h23, ↓reduceIte] at h
                                                  cases h
                                                · simp only [h23, ↓reduceIte] at h
                                                  by_cases h24 : t = 33
                                                  · simp only [h24, ↓reduceIte] at h
                                                    by_cases hc : c = RRClass.inet <;> simp [hc] at h
                                                  · simp only [h24, ↓reduceIte] at h
                                                    by_cases h25 : t = 35
                                                    · exact h25
                                                    · simp only [h25, ↓reduceIte] at h
                                                      by_cases h26 : t = 36
                                                      · simp only [h26, ↓reduceIte] at h
                                                        by_cases hc : c = RRClass.inet <;> simp [hc] at h
                                                      · simp only [h26, ↓reduceIte] at h
                                                        by_cases h27 : t = 38
                                                        · simp only [h27, ↓reduceIte] at h
                                                          by_cases hc : c = RRClass.inet <;> simp [hc] at h
                                                        · simp only [h27, ↓reduceIte] at h
                                                          by_cases h28 : t = 39
                                                          · simp only [h28, ↓reduceIte] at h
                                                            cases h
                                                          · simp only [h28, ↓reduceIte] at h
                                                            by_cases h29 : t = 43 ∨ t = 59
                                                            · simp only [h29, ↓reduceIte] at h
                                                              cases h
                                                            · simp only [h29, ↓reduceIte] at h
                                                              by_cases h30 : t = 46
                                                              · simp only [h30, ↓reduceIte] at h
                                                                cases h
                                                              · simp only [h30, ↓reduceIte] at h
                                                                by_cases h31 : t = 47
                                                                · simp only [h31, ↓reduceIte] at h
                                                                  cases h
                                                                · simp only [h31, ↓reduceIte] at h
                                                                  by_cases h32 : t = 64 ∨ t = 65
                                                                  · simp only [h32, ↓reduceIte] at h
                                                                    by_cases hc : c = RRClass.inet <;> simp [hc] at h
                                                                  · simp only [h32, ↓reduceIte] at h
                                                                    by_cases h33 : t = 250
                                                                    · simp only [h33, ↓reduceIte] at h
                                                                      cases h
                                                                    · simp only [h33, ↓reduceIte] at h
                                                                      by_cases h34 : t = 257
                                                                      · simp only [h34, ↓reduceIte] at h
                                                                        cases h
                                                                      · simp only [h34, ↓reduceIte] at h
                                                                        cases h

theorem fmt_a6 {t c : Nat} (h : rdataFormat t c = .a6) : t = 38 ∧ c = 1 := by
  unfold rdataFormat at h
  by_cases h0 : t = RRType.a
  · simp only [h0, ↓reduceIte] at h
    by_cases hc : c = RRClass.inet <;> simp [hc] at h
  · simp only [h0, ↓reduceIte] at h
    by_cases h1 : t = RRType.ns
    · simp only [h1, ↓reduceIte] at h
      cases h
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : t = RRType.md
      · simp only [h2, ↓reduceIte] at h
        cases h
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : t = RRType.mf
        · simp only [h3, ↓reduceIte] at h
          cases h
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : t = RRType.cname
          · simp only [h4, ↓reduceIte] at h
            cases h
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : t = RRType.soa
            · simp only [h5, ↓reduceIte] at h
              cases h
            · simp only [h5, ↓reduceIte] at h
              by_cases h6 : t = RRType.mb
              · simp only [h6, ↓reduceIte] at h
                cases h
              · simp only [h6, ↓reduceIte] at h
                by_cases h7 : t = RRType.mg
                · simp only [h7, ↓reduceIte] at h
                  cases h
                · simp only [h7, ↓reduceIte] at h
                  by_cases h8 : t = RRType.mr
                  · simp only [h8, ↓reduceIte] at h
                    cases h
                  · simp only [h8, ↓reduceIte] at h
                    by_cases h9 : t = RRType.null
                    · simp only [h9, ↓reduceIte] at h
                      cases h
                    · simp only [h9, ↓reduceIte] at h
                      by_cases h10 : t = RRType.wks
                      · simp only [h10, ↓reduceIte] at h
                        by_cases hc : c = RRClass.inet <;> simp [hc] at h
                      · simp only [h10, ↓reduceIte] at h
                        by_cases h11 : t = RRType.ptr
                        · simp only [h11, ↓reduceIte] at h
                          cases h
                        · simp only [h11, ↓reduceIte] at h
                          by_cases h12 : t = RRType.hinfo
                          · simp only [h12, ↓reduceIte] at h
                            cases h
                          · simp only [h12, ↓reduceIte] at h
                            by_cases h13 : t = RRType.minfo
                            · simp only [h13, ↓reduceIte] at h
                              cases h
                            · simp only [h13, ↓reduceIte] at h
                              by_cases h14 : t = RRType.mx
                              · simp only [h14, ↓reduceIte] at h
                                cases h
                              · simp only [h14, ↓reduceIte] at h
                                by_cases h15 : t = RRType.txt
                                · simp only [h15, ↓reduceIte] at h
                                  cases h
                                · simp only [h15, ↓reduceIte] at h
                                  by_cases h16 : t = 17
                                  · simp only [h16, ↓reduceIte] at h
                                    cases h
                                  · simp only [h16, ↓reduceIte] at h
                                    by_cases h17 : t = 18
                                    · simp only [h17, ↓reduceIte] at h
                                      cases h
                                    · simp only [h17, ↓reduceIte] at h
                                      by_cases h18 : t = 21
                                      · simp only [h18, ↓reduceIte] at h
                                        cases h
                                      · simp only [h18, ↓reduceIte] at h
                                        by_cases h19 : t = 24
                                        · simp only [h19, ↓reduceIte] at h
                                          cases h
                                        · simp only [h19, ↓reduceIte] at h
                                          by_cases h20 : t = 25 ∨ t = 48 ∨ t = 60
                                          · simp only [h20, ↓reduceIte] at h
                                            cases h
                                          · simp only [h20, ↓reduceIte] at h
                                            by_cases h21 : t = 26
                                            · simp only [h21, ↓reduceIte] at h
                                              by_cases hc : c = RRClass.inet <;> simp [hc] at h
                                            · simp only [h21, ↓reduceIte] at h
                                              by_cases h22 : t = RRType.aaaa
                                              · simp only [h22, ↓reduceIte] at h
                                                by_cases hc : c = RRClass.inet <;> simp [hc] at h
                                              · simp only [h22, ↓reduceIte] at h
                                                by_cases h23 : t = 30
                                                · simp only [h23, ↓reduceIte] at h
                                                  cases h
                                                · simp only [h23, ↓reduceIte] at h
                                                  by_cases h24 : t = 33
                                                  · simp only [h24, ↓reduceIte] at h
                                                    by_cases hc : c = RRClass.inet <;> simp [hc] at h
                                                  · simp only [h24, ↓reduceIte] at h
                                                    by_cases h25 : t = 35
                                                    · simp only [h25, ↓reduceIte] at h
                                                      cases h
                                                    · simp only [h25, ↓reduceIte] at h
                                                      by_cases h26 : t = 36
                                                      · simp only [h26, ↓reduceIte] at h
                                                        by_cases hc : c = RRClass.inet <;> simp [hc] at h
                                                      · simp only [h26, ↓reduceIte] at h
                                                        by_cases h27 : t = 38
                                                        · simp only [h27, ↓reduceIte] at h
                                                          by_cases hc : c = RRClass.inet
                                                          · exact ⟨h27, hc⟩
                                                          · simp [hc] at h
                                                        · simp only [h27, ↓reduceIte] at h
                                                          by_cases h28 : t = 39
                                                          · simp only [h28, ↓reduceIte] at h
                                                            cases h
                                                          · simp only [h28, ↓reduceIte] at h
                                                            by_cases h29 : t = 43 ∨ t = 59
                                                            · simp only [h29, ↓reduceIte] at h
                                                              cases h
                                                            · simp only [h29, ↓reduceIte] at h
                                                              by_cases h30 : t = 46
                                                              · simp only [h30, ↓reduceIte] at h
                                                                cases h
                                                              · simp only [h30, ↓reduceIte] at h
                                                                by_cases h31 : t = 47
                                                                · simp only [h31, ↓reduceIte] at h
                                                                  cases h
                                                                · simp only [h31, ↓reduceIte] at h
                                                                  by_cases h32 : t = 64 ∨ t = 65
                                                                  · simp only [h32, ↓reduceIte] at h
                                                                    by_cases hc : c = RRClass.inet <;> simp [hc] at h
                                                                  · simp only [h32, ↓reduceIte] at h
                                                                    by_cases h33 : t = 250
                                                                    · simp only [h33, ↓reduceIte] at h
                                                                      cases h
                                                                    · simp only [h33, ↓reduceIte] at h
                                                                      by_cases h34 : t = 257
                                                                      · simp only [h34, ↓reduceIte] at h
                                                                        cases h
                                                                      · simp only [h34, ↓reduceIte] at h
                                                                        cases h

end DnsEncWalk

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncWalk


theorem sat_0_1 : core.num.U8.saturating_add 0#u8 1#u8 = 1#u8 :=
  UScalar.eq_of_val_eq (by rw [core.num.U8.saturating_add_val_eq]; simp [U8.max_eq])
theorem sat_1_1 : core.num.U8.saturating_add 1#u8 1#u8 = 2#u8 :=
  UScalar.eq_of_val_eq (by rw [core.num.U8.saturating_add_val_eq]; simp [U8.max_eq])
theorem sat_2_1 : core.num.U8.saturating_add 2#u8 1#u8 = 3#u8 :=
  UScalar.eq_of_val_eq (by rw [core.num.U8.saturating_add_val_eq]; simp [U8.max_eq])
theorem sat_1_1' : core.num.U8.saturating_sub 1#u8 1#u8 = 0#u8 :=
  UScalar.eq_of_val_eq (by rw [DnsName.u8_sat_sub_val]; simp)

theorem step_fixed (k b : U8) (q : Nat) (hk : k ≠ 0#u8) :
    dns_message.DataRule.plain_byte (.Naptr k 0#u8 0#u8) b (DnsRData.mkUsize q) =
      ok (core.result.Result.Ok (), .Naptr (core.num.U8.saturating_sub k 1#u8) 0#u8 0#u8) := by
  simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hk]

theorem step_zero_len (b : U8) (q : Nat) :
    dns_message.DataRule.plain_byte (.Naptr 0#u8 0#u8 0#u8) b (DnsRData.mkUsize q) =
      ok (core.result.Result.Ok (), .Naptr 0#u8 b 1#u8) := by
  simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, sat_0_1]

theorem step_one_len (b : U8) (q : Nat) :
    dns_message.DataRule.plain_byte (.Naptr 0#u8 0#u8 1#u8) b (DnsRData.mkUsize q) =
      ok (core.result.Result.Ok (), .Naptr 0#u8 b 2#u8) := by
  simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, sat_1_1]

theorem step_two_zero (q : Nat) (hq : q + 1 ≤ Usize.max) :
    ∃ sc, dns_message.DataRule.plain_byte (.Naptr 0#u8 0#u8 2#u8) 0#u8 (DnsRData.mkUsize q) =
      ok (core.result.Result.Ok (), .Names 0#u8 1#u8 (.Fixed 0#u8) sc) := by
  obtain ⟨v, hv, hvv⟩ := DnsData.usize_succ_some (DnsRData.mkUsize q) (by rw [DnsRData.mkUsize_val _ (by omega)]; omega)
  refine ⟨⟨.Ok false, v, 0#u8, 0#u8, none, 0#usize, .Allowed⟩, ?_⟩
  simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hv, dns_message.NameScan.new, core.option.Option.ok_or, Library.result_branch_ok, sat_2_1]

theorem step_two_pos (b : U8) (q : Nat) (hb : b ≠ 0#u8) :
    dns_message.DataRule.plain_byte (.Naptr 0#u8 0#u8 2#u8) b (DnsRData.mkUsize q) =
      ok (core.result.Result.Ok (), .Naptr 0#u8 b 3#u8) := by
  simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hb, sat_2_1]

theorem step_body_mid (l b j : U8) (q : Nat) (hl : l ≠ 0#u8) (hj : j ≠ 3#u8) :
    dns_message.DataRule.plain_byte (.Naptr 0#u8 l j) b (DnsRData.mkUsize q) =
      ok (core.result.Result.Ok (), .Naptr 0#u8 (core.num.U8.saturating_sub l 1#u8) j) := by
  simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hl, hj]

theorem step_body_last_one (b : U8) (q : Nat) (hq : q + 1 ≤ Usize.max) :
    ∃ sc, dns_message.DataRule.plain_byte (.Naptr 0#u8 1#u8 3#u8) b (DnsRData.mkUsize q) =
      ok (core.result.Result.Ok (), .Names 0#u8 1#u8 (.Fixed 0#u8) sc) := by
  obtain ⟨v, hv, hvv⟩ := DnsData.usize_succ_some (DnsRData.mkUsize q) (by rw [DnsRData.mkUsize_val _ (by omega)]; omega)
  refine ⟨⟨.Ok false, v, 0#u8, 0#u8, none, 0#usize, .Allowed⟩, ?_⟩
  simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hv, dns_message.NameScan.new, core.option.Option.ok_or, Library.result_branch_ok, sat_1_1']

theorem step_body_last_mid (l b : U8) (q : Nat) (hl2 : 2 ≤ l.val) :
    dns_message.DataRule.plain_byte (.Naptr 0#u8 l 3#u8) b (DnsRData.mkUsize q) =
      ok (core.result.Result.Ok (), .Naptr 0#u8 (core.num.U8.saturating_sub l 1#u8) 3#u8) := by
  have hl0 : l ≠ 0#u8 := fun h => by subst h; simp at hl2
  have hs : core.num.U8.saturating_sub l 1#u8 ≠ 0#u8 := fun h => by
    have := congrArg UScalar.val h
    rw [DnsName.u8_sat_sub_val] at this
    simp at this; omega
  simp [dns_message.DataRule.plain_byte, dns_message.DataRule.naptr_byte, lift, hl0, hs]

theorem step_names_skip (sk l : U8) (tr : dns_message.TailRule) (sc : dns_message.NameScan) (b : U8)
    (q : Nat) (hsk : sk ≠ 0#u8) :
    dns_message.DataRule.plain_byte (.Names sk l tr sc) b (DnsRData.mkUsize q) =
      ok (core.result.Result.Ok (), .Names (core.num.U8.saturating_sub sk 1#u8) l tr sc) := by
  simp [dns_message.DataRule.plain_byte, lift, hsk]

theorem sat_sub_val_eq (l : U8) (k : Nat) (h : l.val = k + 1) :
    (core.num.U8.saturating_sub l 1#u8).val = k := by
  rw [DnsName.u8_sat_sub_val]; simp [h]

theorem mk_succ (q : Nat) (hq : q + 1 ≤ Usize.max) :
    (DnsRData.mkUsize (q + 1)).val = (DnsRData.mkUsize q).val + 1 := by
  rw [DnsRData.mkUsize_val _ hq, DnsRData.mkUsize_val _ (by omega)]

theorem clean_append_gen {r : dns_message.DataRule} {a : Usize} {xs : List U8}
    {r1 : dns_message.DataRule} (h1 : Clean r a xs r1) :
    ∀ {a' : Usize} {ys : List U8} {r2 : dns_message.DataRule},
      a'.val = a.val + xs.length → Clean r1 a' ys r2 → Clean r a (xs ++ ys) r2 := by
  induction h1 with
  | nil r a =>
    intro a' ys r2 ha' h2
    have : a' = a := UScalar.eq_of_val_eq (by simpa using ha')
    subst this
    simpa using h2
  | cons r a a1 b xs r1 r' hnf hn hp ha h ih =>
    intro a' ys r2 ha' h2
    simp only [List.cons_append, List.length_cons] at ha' ⊢
    exact Clean.cons r a a1 b (xs ++ ys) r1 r2 hnf hn hp ha (ih (by omega) h2)

theorem octs_cons_bang (bytes : Slice U8) (c n : Nat) (hn : c + n + 1 ≤ bytes.val.length) :
    octs bytes c (n + 1) = bytes.val[c]! :: octs bytes (c + 1) n := by
  unfold octs
  have hw := DnsName.window_cons bytes.val c (c + (n + 1)) (by omega) (by omega)
  rw [show c + (n + 1) - c = n + 1 by omega, show c + (n + 1) - (c + 1) = n by omega] at hw
  exact hw

theorem octs_append (bytes : Slice U8) (a n m : Nat) :
    octs bytes a (n + m) = octs bytes a n ++ octs bytes (a + n) m := by
  unfold octs
  rw [List.take_add, List.drop_drop]

theorem octs_split (bytes : Slice U8) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    octs bytes a (c - a) = octs bytes a (b - a) ++ octs bytes b (c - b) := by
  have h := octs_append bytes a (b - a) (c - b)
  rw [show b - a + (c - b) = c - a by omega, show a + (b - a) = b by omega] at h
  exact h

theorem octs_len (bytes : Slice U8) (a n : Nat) (h : a + n ≤ bytes.val.length) :
    (octs bytes a n).length = n := by
  unfold octs
  simp; omega

theorem clean_mid_body (j : U8) (hj : j ≠ 3#u8) : ∀ (body : List U8) (l : U8) (q : Nat),
    l.val = body.length → q + body.length ≤ Usize.max →
    Clean (.Naptr 0#u8 l j) (DnsRData.mkUsize q) body (.Naptr 0#u8 0#u8 j) := by
  intro body
  induction body with
  | nil =>
    intro l q hl _
    have : l = 0#u8 := UScalar.eq_of_val_eq (by simpa using hl)
    subst this
    exact Clean.nil _ _
  | cons b rest ih =>
    intro l q hl hq
    simp only [List.length_cons] at hl hq
    have hl0 : l ≠ 0#u8 := fun h => by subst h; simp at hl
    have hs := sat_sub_val_eq l rest.length hl
    have ha := mk_succ q (by omega)
    exact Clean.cons _ _ (DnsRData.mkUsize (q + 1)) b rest _ _
      (fun e h => by cases h) (by simp [dns_message.DataRule.at_name])
      (step_body_mid l b j q hl0 hj) ha
      (ih _ (q + 1) hs (by omega))

theorem clean_last_body : ∀ (body : List U8) (l : U8) (q : Nat),
    l.val = body.length → 1 ≤ l.val → q + body.length + 1 ≤ Usize.max →
    ∃ sc, Clean (.Naptr 0#u8 l 3#u8) (DnsRData.mkUsize q) body
      (.Names 0#u8 1#u8 (.Fixed 0#u8) sc) := by
  intro body
  induction body with
  | nil =>
    intro l q hl h1 _
    simp at hl; omega
  | cons b rest ih =>
    intro l q hl h1 hq
    simp only [List.length_cons] at hl hq
    have ha := mk_succ q (by omega)
    by_cases hl1 : l.val = 1
    · have hr : rest = [] := by
        apply List.eq_nil_of_length_eq_zero; omega
      subst hr
      have hl' : l = 1#u8 := UScalar.eq_of_val_eq (by simpa using hl1)
      subst hl'
      obtain ⟨sc, hsc⟩ := step_body_last_one b q (by omega)
      exact ⟨sc, Clean.cons _ _ (DnsRData.mkUsize (q + 1)) b [] _ _
        (fun e h => by cases h) (by simp [dns_message.DataRule.at_name]) hsc ha (Clean.nil _ _)⟩
    · have hs := sat_sub_val_eq l rest.length (by omega)
      obtain ⟨sc, hC⟩ := ih _ (q + 1) hs (by omega) (by omega)
      exact ⟨sc, Clean.cons _ _ (DnsRData.mkUsize (q + 1)) b rest _ _
        (fun e h => by cases h) (by simp [dns_message.DataRule.at_name])
        (step_body_last_mid l b q (by omega)) ha hC⟩

theorem cs_first (x0 : U8) (body : List U8) (q : Nat) (hl : body.length = x0.val)
    (hq : q + body.length + 1 ≤ Usize.max) :
    Clean (.Naptr 0#u8 0#u8 0#u8) (DnsRData.mkUsize q) (x0 :: body) (.Naptr 0#u8 0#u8 1#u8) :=
  Clean.cons _ _ (DnsRData.mkUsize (q + 1)) x0 body _ _
    (fun e h => by cases h) (by simp [dns_message.DataRule.at_name])
    (step_zero_len x0 q) (mk_succ q (by omega))
    (clean_mid_body 1#u8 (by decide) body x0 (q + 1) hl.symm (by omega))

theorem cs_second (x0 : U8) (body : List U8) (q : Nat) (hl : body.length = x0.val)
    (hq : q + body.length + 1 ≤ Usize.max) :
    Clean (.Naptr 0#u8 0#u8 1#u8) (DnsRData.mkUsize q) (x0 :: body) (.Naptr 0#u8 0#u8 2#u8) :=
  Clean.cons _ _ (DnsRData.mkUsize (q + 1)) x0 body _ _
    (fun e h => by cases h) (by simp [dns_message.DataRule.at_name])
    (step_one_len x0 q) (mk_succ q (by omega))
    (clean_mid_body 2#u8 (by decide) body x0 (q + 1) hl.symm (by omega))

theorem cs_third (x0 : U8) (body : List U8) (q : Nat) (hl : body.length = x0.val)
    (hq : q + body.length + 2 ≤ Usize.max) :
    ∃ sc, Clean (.Naptr 0#u8 0#u8 2#u8) (DnsRData.mkUsize q) (x0 :: body)
      (.Names 0#u8 1#u8 (.Fixed 0#u8) sc) := by
  by_cases hx : x0 = 0#u8
  · subst hx
    have hb : body = [] := by
      apply List.eq_nil_of_length_eq_zero; simpa using hl
    subst hb
    obtain ⟨sc, hsc⟩ := step_two_zero q (by simp at hq; omega)
    exact ⟨sc, Clean.cons _ _ (DnsRData.mkUsize (q + 1)) 0#u8 [] _ _
      (fun e h => by cases h) (by simp [dns_message.DataRule.at_name]) hsc
      (mk_succ q (by simp at hq; omega)) (Clean.nil _ _)⟩
  · have hx1 : 1 ≤ x0.val := by
      have : x0.val ≠ 0 := fun h => hx (UScalar.eq_of_val_eq (by simpa using h))
      omega
    obtain ⟨sc, hC⟩ := clean_last_body body x0 (q + 1) hl.symm hx1 (by omega)
    exact ⟨sc, Clean.cons _ _ (DnsRData.mkUsize (q + 1)) x0 body _ _
      (fun e h => by cases h) (by simp [dns_message.DataRule.at_name])
      (step_two_pos x0 q hx) (mk_succ q (by omega)) hC⟩

theorem skip_clean : ∀ (xs : List U8) (q : Nat) (sk l : U8) (tr : dns_message.TailRule)
    (sc : dns_message.NameScan), xs.length = sk.val → q + xs.length ≤ Usize.max →
    Clean (.Names sk l tr sc) (DnsRData.mkUsize q) xs (.Names 0#u8 l tr sc) := by
  intro xs
  induction xs with
  | nil =>
    intro q sk l tr sc hl _
    have : sk = 0#u8 := UScalar.eq_of_val_eq (by simpa using hl.symm)
    subst this
    exact Clean.nil _ _
  | cons b rest ih =>
    intro q sk l tr sc hl hq
    simp only [List.length_cons] at hl hq
    have hsk : sk ≠ 0#u8 := fun h => by subst h; simp at hl
    have hs := sat_sub_val_eq sk rest.length (by omega)
    have hat : dns_message.DataRule.at_name (.Names sk l tr sc) = ok false := by
      simp only [dns_message.DataRule.at_name]
      split
      · exact absurd rfl hsk
      · rfl
    exact Clean.cons _ _ (DnsRData.mkUsize (q + 1)) b rest _ _
      (fun e h => by cases h) hat (step_names_skip sk l tr sc b q hsk)
      (mk_succ q (by omega)) (ih (q + 1) _ l tr sc hs.symm (by omega))

theorem step_a6 (x0 : U8) (q : Nat) (hx : x0.val ≤ 128) (hq : q + 1 + 16 ≤ Usize.max) :
    ∃ sf : U8, sf.val = 16 - x0.val / 8 ∧ ∃ sc : dns_message.NameScan,
      dns_message.DataRule.plain_byte .A6 x0 (DnsRData.mkUsize q) =
        ok (core.result.Result.Ok (), .Names sf (if x0 = 0#u8 then 0#u8 else 1#u8) (.Fixed 0#u8) sc) := by
  have hngt : ¬ (x0 > 128#u8) := by
    simp only [GT.gt, UScalar.lt_equiv, show (128#u8 : U8).val = 128 from rfl]; omega
  obtain ⟨q8, hq8, hq8v⟩ := Library.ok_of_spec (U8.div_spec (x := x0) (y := 8#u8) (by decide))
  have hq8v' : q8.val = x0.val / 8 := by simpa using hq8v
  obtain ⟨suf, hsuf, hsufv⟩ := Library.ok_of_spec (U8.sub_spec (x := 16#u8) (y := q8) (by
    rw [hq8v']; simp; omega))
  have hsufv' : suf.val = 16 - x0.val / 8 := by simpa [hq8v'] using hsufv.1
  obtain ⟨off1, hoff1, hoff1v⟩ := Library.ok_of_spec (Usize.add_spec (x := 1#usize)
    (y := UScalar.cast .Usize suf) (by rw [DnsRData.u8_to_usize_val]; scalar_tac))
  have hoff1v' : off1.val = 1 + suf.val := by rw [hoff1v, DnsRData.u8_to_usize_val]; rfl
  have hsle : suf.val ≤ 16 := by rw [hsufv']; omega
  obtain ⟨nm, hnm, hnmv⟩ := DnsName.usize_add_some (DnsRData.mkUsize q) off1 (by
    rw [hoff1v', DnsRData.mkUsize_val _ (by omega)]; omega)
  refine ⟨suf, hsufv', ⟨.Ok false, nm, 0#u8, 0#u8, none, 0#usize, .Refused⟩, ?_⟩
  simp only [dns_message.DataRule.plain_byte, dns_message.DataRule.a6_byte, hngt, ↓reduceIte,
    hq8, bind_ok, hsuf, lift, hoff1, hnm, dns_message.NameScan.new]
  by_cases h0 : x0 = 0#u8 <;> simp [h0]

theorem a6_prefix (x0 : U8) (xs : List U8) (q : Nat) (hx : x0.val ≤ 128)
    (hlen : xs.length = 16 - x0.val / 8) (hq : q + 18 ≤ Usize.max) :
    ∃ sc : dns_message.NameScan, Clean (.A6) (DnsRData.mkUsize q) (x0 :: xs)
      (.Names 0#u8 (if x0 = 0#u8 then 0#u8 else 1#u8) (.Fixed 0#u8) sc) := by
  obtain ⟨sf, hsf, sc1, hp⟩ := step_a6 x0 q hx (by omega)
  have hs : xs.length = sf.val := by rw [hsf, hlen]
  have hC := skip_clean xs (q + 1) sf (if x0 = 0#u8 then 0#u8 else 1#u8) (.Fixed 0#u8) sc1 hs (by omega)
  exact ⟨sc1, Clean.cons _ _ (DnsRData.mkUsize (q + 1)) x0 xs _ _
    (fun e h => by cases h) (by simp [dns_message.DataRule.at_name]) hp (mk_succ q (by omega)) hC⟩


theorem octet_spec (bytes : Slice U8) (i : Nat) (h : i < bytes.val.length) :
    Dns.octet (spec bytes) i = (bytes.val[i]!).val :=
  DnsName.octet_wire bytes.val i h

theorem clean_fixed : ∀ (xs : List U8) (q : Nat) (k : U8), xs.length = k.val →
    q + xs.length ≤ Usize.max →
    Clean (.Naptr k 0#u8 0#u8) (DnsRData.mkUsize q) xs (.Naptr 0#u8 0#u8 0#u8) := by
  intro xs
  induction xs with
  | nil =>
    intro q k hl _
    have : k = 0#u8 := UScalar.eq_of_val_eq (by simpa using hl.symm)
    subst this
    exact Clean.nil _ _
  | cons b rest ih =>
    intro q k hl hq
    simp only [List.length_cons] at hl hq
    have hk : k ≠ 0#u8 := fun h => by subst h; simp at hl
    have hs := sat_sub_val_eq k rest.length (by omega)
    have hat : dns_message.DataRule.at_name (.Naptr k 0#u8 0#u8) = ok false := by
      simp [dns_message.DataRule.at_name]
    exact Clean.cons _ _ (DnsRData.mkUsize (q + 1)) b rest _ _
      (fun e h => by cases h) hat (step_fixed k b q hk) (mk_succ q (by omega))
      (ih (q + 1) _ hs.symm (by omega))

def rAfter (sc : dns_message.NameScan) (e : Nat) : dns_message.DataRule :=
  .Names 0#u8 0#u8 (.Fixed 0#u8) ⟨.Ok false, DnsRData.mkUsize e, 0#u8, 0#u8, none, 0#usize, sc.compressed⟩

theorem name_taken_one_fixed (sc : dns_message.NameScan) (e : Nat) :
    dns_message.DataRule.name_taken (.Names 0#u8 1#u8 (.Fixed 0#u8) sc) ⟨BitVec.ofNat _ e⟩ =
      ok (rAfter sc e) := by
  simp [dns_message.DataRule.name_taken, dns_message.NameScan.new, lift, sat_1_1', DnsRData.mkUsize, rAfter]

theorem finish_zero (sc : dns_message.NameScan) :
    dns_message.DataRule.finish (.Names 0#u8 0#u8 (.Fixed 0#u8) sc) = ok (core.result.Result.Ok ()) := by
  simp [dns_message.DataRule.finish, dns_message.TailRule.finish, dns_message.whole]

theorem at_name_one (sc : dns_message.NameScan) :
    dns_message.DataRule.at_name (.Names 0#u8 1#u8 (.Fixed 0#u8) sc) = ok true := by
  unfold dns_message.DataRule.at_name; rfl

theorem at_name_zero (sc : dns_message.NameScan) :
    dns_message.DataRule.at_name (.Names 0#u8 0#u8 (.Fixed 0#u8) sc) = ok false := by
  unfold dns_message.DataRule.at_name; rfl

theorem octs_sub_self (bytes : Slice U8) (e : Nat) : octs bytes e (e - e) = [] := by
  simp [octs]

theorem walkPath_naptra6 (kind cls : U16) (bytes : Slice U8) (s e : Nat) {rd : Dns.RData}
    {t : Dns.Table}
    (hfmt : Dns.rdataFormat kind.val cls.val = .naptr ∨ Dns.rdataFormat kind.val cls.val = .a6)
    (hd : Dns.decodeRData (spec bytes) false [] (Dns.rdataFormat kind.val cls.val) s e = .ok (rd, t))
    (hflat : Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd)
    (hse : s ≤ e) (he : e ≤ bytes.length) (hmax : bytes.length + 65600 ≤ Usize.max)
    (hk : kind.val ≠ 41) :
    ∃ r0, dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0) ∧ WalkPath bytes s e r0 := by
  have hL : bytes.length = bytes.val.length := rfl
  rw [hL] at he hmax
  have _hflat := hflat
  rcases hfmt with hfmt | hfmt
  · -- NAPTR
    have ht : kind.val = 35 := fmt_naptr hfmt
    have hk35 : kind = 35#u16 := UScalar.eq_of_val_eq (by rw [ht]; rfl)
    rw [hfmt] at hd
    obtain ⟨c2, c3, p0, n, t', k1, k2, k3, k4, k5, k6, k7, k8⟩ := naptr_parse hd
    rw [octet_spec bytes (s + 4) (by omega)] at k2
    rw [octet_spec bytes c2 (by omega)] at k4
    rw [octet_spec bytes c3 (by omega)] at k6
    subst hk35
    refine ⟨.Naptr 4#u8 0#u8 0#u8, DnsRData.dataRule_new_naptr _ _ _, ?_⟩
    have hl4 : (octs bytes s 4).length = 4 := octs_len bytes s 4 (by omega)
    have hB1 : (octs bytes (s + 4 + 1) (bytes.val[s + 4]!).val).length = (bytes.val[s + 4]!).val :=
      octs_len _ _ _ (by omega)
    have hB2 : (octs bytes (c2 + 1) (bytes.val[c2]!).val).length = (bytes.val[c2]!).val :=
      octs_len _ _ _ (by omega)
    have hB3 : (octs bytes (c3 + 1) (bytes.val[c3]!).val).length = (bytes.val[c3]!).val :=
      octs_len _ _ _ (by omega)
    have hC1 := clean_fixed (octs bytes s 4) s 4#u8 (by rw [hl4]; rfl) (by rw [hl4]; omega)
    have hC2 := cs_first (bytes.val[s + 4]!) (octs bytes (s + 4 + 1) (bytes.val[s + 4]!).val)
      (s + 4) hB1 (by omega)
    have hC3 := cs_second (bytes.val[c2]!) (octs bytes (c2 + 1) (bytes.val[c2]!).val) c2
      hB2 (by omega)
    obtain ⟨sc, hC4⟩ := cs_third (bytes.val[c3]!) (octs bytes (c3 + 1) (bytes.val[c3]!).val) c3
      hB3 (by omega)
    have hA1 := clean_append_gen hC1 (by
      rw [DnsRData.mkUsize_val _ (by omega), DnsRData.mkUsize_val _ (by omega), hl4]) hC2
    have hA2 := clean_append_gen hA1 (by
      simp only [List.length_append, List.length_cons, hl4, hB1]
      rw [DnsRData.mkUsize_val _ (by omega), DnsRData.mkUsize_val _ (by omega)]; omega) hC3
    have hA3 := clean_append_gen hA2 (by
      simp only [List.length_append, List.length_cons, hl4, hB1, hB2]
      rw [DnsRData.mkUsize_val _ (by omega), DnsRData.mkUsize_val _ (by omega)]; omega) hC4
    simp only [List.append_assoc] at hA3
    have hO : octs bytes s (p0 - s) = octs bytes s 4 ++ ((bytes.val[s + 4]! ::
        octs bytes (s + 4 + 1) (bytes.val[s + 4]!).val) ++ ((bytes.val[c2]! ::
        octs bytes (c2 + 1) (bytes.val[c2]!).val) ++ (bytes.val[c3]! ::
        octs bytes (c3 + 1) (bytes.val[c3]!).val))) := by
      rw [octs_split bytes s (s + 4) p0 (by omega) (by omega), show s + 4 - s = 4 by omega,
        octs_split bytes (s + 4) c2 p0 (by omega) (by omega),
        show c2 - (s + 4) = (bytes.val[s + 4]!).val + 1 by omega,
        octs_cons_bang bytes (s + 4) (bytes.val[s + 4]!).val (by omega),
        octs_split bytes c2 c3 p0 (by omega) (by omega),
        show c3 - c2 = (bytes.val[c2]!).val + 1 by omega,
        octs_cons_bang bytes c2 (bytes.val[c2]!).val (by omega),
        show p0 - c3 = (bytes.val[c3]!).val + 1 by omega,
        octs_cons_bang bytes c3 (bytes.val[c3]!).val (by omega)]
    have hCl : Clean (.Naptr 4#u8 0#u8 0#u8) (DnsRData.mkUsize s) (octs bytes s (p0 - s))
        (.Names 0#u8 1#u8 (.Fixed 0#u8) sc) := by
      rw [hO]; exact hA3
    have hrA := name_taken_one_fixed sc e
    refine ⟨p0, e, 1, .Names 0#u8 1#u8 (.Fixed 0#u8) sc, rAfter sc e, rAfter sc e, by norm_num, by omega, by omega,
      hCl, Or.inr (at_name_one sc), ?_, fun _ => at_name_zero _, ?_, finish_zero _⟩
    · exact NamesPath.cons 0 _ (rAfter sc e) (rAfter sc e) p0 e e n t' (at_name_one sc) k8 (by omega) hrA
        (NamesPath.nil e _)
    · rw [octs_sub_self]; exact Clean.nil _ _
  · -- A6
    have ht := fmt_a6 hfmt
    obtain ⟨hk38, hc1⟩ := ht
    have hkk : kind = 38#u16 := UScalar.eq_of_val_eq (by rw [hk38]; rfl)
    have hcc : cls = 1#u16 := UScalar.eq_of_val_eq (by rw [hc1]; rfl)
    rw [hfmt] at hd
    obtain ⟨pl, k1, k2, k3, k4, k5, k6⟩ := a6_parse hse hd
    have hxs : Dns.octet (spec bytes) s = (bytes.val[s]!).val := octet_spec bytes s (by omega)
    rw [hxs] at k2 k3 k5 k6
    subst hkk
    subst hcc
    refine ⟨.A6, DnsRData.dataRule_new_a6 _ _, ?_⟩
    by_cases hz : (bytes.val[s]!).val = 0
    · have hpe : s + pl = e := k5 hz
      have hx0 : bytes.val[s]! = 0#u8 := UScalar.eq_of_val_eq (by simpa using hz)
      have hlen : (octs bytes (s + 1) (pl - 1)).length = 16 - (bytes.val[s]!).val / 8 := by
        rw [octs_len bytes (s + 1) (pl - 1) (by omega)]; omega
      obtain ⟨sc, hC⟩ := a6_prefix (bytes.val[s]!) (octs bytes (s + 1) (pl - 1)) s
        (by omega) hlen (by omega)
      have hlf : (if bytes.val[s]! = 0#u8 then 0#u8 else 1#u8) = 0#u8 := by simp [hx0]
      rw [hlf] at hC
      have hO : octs bytes s (e - s) = bytes.val[s]! :: octs bytes (s + 1) (pl - 1) := by
        rw [show e - s = (pl - 1) + 1 by omega, octs_cons_bang bytes s (pl - 1) (by omega)]
      refine ⟨e, e, 0, .Names 0#u8 0#u8 (.Fixed 0#u8) sc, .Names 0#u8 0#u8 (.Fixed 0#u8) sc,
        .Names 0#u8 0#u8 (.Fixed 0#u8) sc, by norm_num, by omega, le_refl _, ?_, Or.inl rfl,
        NamesPath.nil e _, fun _ => at_name_zero _, ?_, finish_zero _⟩
      · rw [hO]; exact hC
      · rw [octs_sub_self]; exact Clean.nil _ _
    · have hx0 : bytes.val[s]! ≠ 0#u8 := fun h => hz (by rw [h]; rfl)
      obtain ⟨n, t', hdn⟩ := k6 hz
      have hlen : (octs bytes (s + 1) (pl - 1)).length = 16 - (bytes.val[s]!).val / 8 := by
        rw [octs_len bytes (s + 1) (pl - 1) (by omega)]; omega
      obtain ⟨sc, hC⟩ := a6_prefix (bytes.val[s]!) (octs bytes (s + 1) (pl - 1)) s
        (by omega) hlen (by omega)
      have hlf : (if bytes.val[s]! = 0#u8 then 0#u8 else 1#u8) = 1#u8 := by
        by_cases h : bytes.val[s]! = 0#u8
        · exact absurd h hx0
        · simp only [h, ↓reduceIte]
      rw [hlf] at hC
      have hO : octs bytes s (s + pl - s) = bytes.val[s]! :: octs bytes (s + 1) (pl - 1) := by
        rw [show s + pl - s = (pl - 1) + 1 by omega, octs_cons_bang bytes s (pl - 1) (by omega)]
      have hrA := name_taken_one_fixed sc e
      refine ⟨s + pl, e, 1, .Names 0#u8 1#u8 (.Fixed 0#u8) sc, rAfter sc e, rAfter sc e, by norm_num, by omega, by omega,
        ?_, Or.inr (at_name_one sc), ?_, fun _ => at_name_zero _, ?_, finish_zero _⟩
      · rw [hO]; exact hC
      · exact NamesPath.cons 0 _ (rAfter sc e) (rAfter sc e) (s + pl) e e n t' (at_name_one sc) hdn
          (by omega) hrA (NamesPath.nil e _)
      · rw [octs_sub_self]; exact Clean.nil _ _

end DnsEncWalk
