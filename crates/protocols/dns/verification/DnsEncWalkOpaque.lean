import DnsEncWalkDefs
import DnsRData

set_option linter.unusedSimpArgs false

/-! # The encoder's pass over RDATA written in full: Opaque

For the formats read as fixed octets or as opaque octets: A and AAAA (class IN), WKS (class IN), NULL, and every TYPE and CLASS the spec reads as unknown (RFC 1035 3.3.10, 3.4.1, 3.4.2; RFC 3596 2.2; RFC 3597): RDATA the RFC spec reads (`Dns.decodeRData`, sender profile,
no table) whose octets are that RDATA written in full (`Dns.flatRData`)
takes a `WalkPath` under the rule `DataRule::new` gives for its TYPE and
CLASS. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncWalk

theorem opq_uval (n : Nat) (h : n ≤ Usize.max) : (⟨BitVec.ofNat _ n⟩ : Usize).val = n :=
  DnsRData.mkUsize_val n h

theorem opq_octs_length_le (bytes : Slice U8) (a n : Nat) : (octs bytes a n).length ≤ n := by
  unfold octs
  rw [List.length_take]
  exact Nat.min_le_left _ _

/-- `plain_byte` on `Opaque` accepts every octet and stays `Opaque`. -/
theorem opq_clean : ∀ (xs : List U8) (a : Usize), a.val + xs.length ≤ Usize.max →
    Clean dns_message.DataRule.Opaque a xs dns_message.DataRule.Opaque := by
  intro xs
  induction xs with
  | nil => intro a _; exact Clean.nil _ _
  | cons b xs ih =>
    intro a h
    simp only [List.length_cons] at h
    have ha : (DnsRData.mkUsize (a.val + 1)).val = a.val + 1 :=
      DnsRData.mkUsize_val _ (by omega)
    exact Clean.cons dns_message.DataRule.Opaque a (DnsRData.mkUsize (a.val + 1)) b xs
      dns_message.DataRule.Opaque dns_message.DataRule.Opaque (fun _ hr => by cases hr)
      (by rw [DnsChars.dataRule_at_name_eq]) (by rw [DnsChars.dataRule_plain_byte_eq]) ha
      (ih _ (by rw [ha]; omega))

/-- A walk over RDATA under `Opaque` with no name field. -/
theorem opq_walk (bytes : Slice U8) (s e : Nat) (hse : s ≤ e) (he : e ≤ bytes.length)
    (hmax : bytes.length + 65600 ≤ Usize.max) :
    WalkPath bytes s e dns_message.DataRule.Opaque := by
  unfold WalkPath
  refine ⟨e, e, 0, dns_message.DataRule.Opaque, dns_message.DataRule.Opaque,
    dns_message.DataRule.Opaque, by omega, hse, le_refl e, ?_, Or.inl rfl,
    NamesPath.nil e dns_message.DataRule.Opaque, fun _ => by rw [DnsChars.dataRule_at_name_eq], ?_,
    by rw [DnsChars.dataRule_finish_eq]⟩
  · have hl := opq_octs_length_le bytes s (e - s)
    exact opq_clean _ _ (by rw [opq_uval s (by omega)]; omega)
  · have h0 : octs bytes e (e - e) = [] := by simp [octs]
    rw [h0]
    exact Clean.nil _ _

/-- The format of an RDATA of kind 1 and class IN is `.a`. -/
theorem opq_fmt_a {k c : Nat} (h : Dns.rdataFormat k c = .a) : k = 1 ∧ c = 1 := by
  unfold Dns.rdataFormat at h
  simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at h
  by_cases h1 : k = 1
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : c = 1
    · exact ⟨h1, h2⟩
    · simp only [h2, ↓reduceIte] at h; cases h
  · simp only [h1, ↓reduceIte] at h
    by_cases hA : k = 2
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 3
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 4
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 5
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 6
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 7
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 8
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 9
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 10
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 11
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 12
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 13
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 14
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 15
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 16
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 17
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 18
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 21
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 24
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 25
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 48
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 60
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 26
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 28
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 30
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 33
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 35
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 36
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 38
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 39
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 43
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 59
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 46
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 47
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 64
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 65
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 250
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 257
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    all_goals cases h

theorem opq_fmt_aaaa {k c : Nat} (h : Dns.rdataFormat k c = .aaaa) : k = 28 ∧ c = 1 := by
  unfold Dns.rdataFormat at h
  simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at h
  by_cases h1 : k = 28
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : c = 1
    · exact ⟨h1, h2⟩
    · simp only [h2, ↓reduceIte] at h; cases h
  · simp only [h1, ↓reduceIte] at h
    by_cases hA : k = 2
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 3
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 4
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 5
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 6
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 7
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 8
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 9
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 10
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 11
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 12
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 13
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 14
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 15
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 16
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 17
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 18
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 21
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 24
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 25
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 48
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 60
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 26
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 30
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 33
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 35
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 36
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 38
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 39
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 43
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 59
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 46
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 47
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 64
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 65
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 250
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 257
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 1
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    all_goals cases h

theorem opq_fmt_wks {k c : Nat} (h : Dns.rdataFormat k c = .wks) : k = 11 ∧ c = 1 := by
  unfold Dns.rdataFormat at h
  simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at h
  by_cases h1 : k = 11
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : c = 1
    · exact ⟨h1, h2⟩
    · simp only [h2, ↓reduceIte] at h; cases h
  · simp only [h1, ↓reduceIte] at h
    by_cases hA : k = 2
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 3
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 4
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 5
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 6
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 7
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 8
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 9
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 10
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 12
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 13
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 14
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 15
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 16
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 17
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 18
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 21
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 24
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 25
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 48
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 60
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 26
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 28
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 30
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 33
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 35
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 36
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 38
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 39
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 43
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 59
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 46
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 47
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 64
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 65
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 250
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 257
    · simp only [hA, ↓reduceIte] at h; cases h
    simp only [hA, ↓reduceIte] at h
    by_cases hA : k = 1
    · simp only [hA, ↓reduceIte] at h
      by_cases hc : c = 1 <;> simp only [hc, ↓reduceIte] at h <;> cases h
    simp only [hA, ↓reduceIte] at h
    all_goals cases h

/-- `DataRule::new` for kind 1 class IN: exactly four octets. -/
theorem opq_new_a (len off : Usize) (h : len = 4#usize) :
    dns_message.DataRule.new 1#u16 1#u16 len off = ok (.Ok .Opaque) := by
  rw [DnsRData.dataRule_new_a]; simp [h]

theorem opq_new_aaaa (len off : Usize) (h : len = 16#usize) :
    dns_message.DataRule.new 28#u16 1#u16 len off = ok (.Ok .Opaque) := by
  rw [DnsRData.dataRule_new_aaaa]; simp [h]

theorem opq_new_wks (len off : Usize) (h : ¬ len < 5#usize) :
    dns_message.DataRule.new 11#u16 1#u16 len off = ok (.Ok .Opaque) := by
  rw [DnsRData.dataRule_new_wks]; simp [h]

/-- The layout of a NULL or unknown TYPE and CLASS is none. -/
theorem opq_layout (kind cls : U16)
    (h : Dns.rdataFormat kind.val cls.val = .null ∨ Dns.rdataFormat kind.val cls.val = .unknown) :
    dns_message.rdata_layout kind cls = ok none := by
  apply DnsRData.rdata_layout_none
  all_goals first
    | (intro hk; subst hk; rcases h with h | h <;>
        simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
          Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
          Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo,
          Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at h)
    | (rintro ⟨hk, hc⟩; subst hk; subst hc; rcases h with h | h <;>
        simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
          Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
          Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo,
          Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at h)

/-- `DataRule::new` for a NULL or unknown TYPE and CLASS (not 41): `Opaque`. -/
theorem opq_new_fmt (kind cls : U16) (len off : Usize) (hk41 : kind ≠ 41#u16)
    (h : Dns.rdataFormat kind.val cls.val = .null ∨ Dns.rdataFormat kind.val cls.val = .unknown) :
    dns_message.DataRule.new kind cls len off = ok (.Ok .Opaque) := by
  have hk13 : kind ≠ 13#u16 := by
    intro hk; subst hk
    rcases h with h | h <;>
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
        Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
        Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo,
        Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at h
  have hk16 : kind ≠ 16#u16 := by
    intro hk; subst hk
    rcases h with h | h <;>
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
        Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
        Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo,
        Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at h
  have hc1 : ¬ (cls = 1#u16 ∧ ((kind = 1#u16 ∧ len ≠ 4#usize) ∨
      (kind = 28#u16 ∧ len ≠ 16#usize) ∨ (kind = 11#u16 ∧ len < 5#usize))) := by
    rintro ⟨hc, ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩⟩
    all_goals
      subst hc; subst hk
      rcases h with h | h <;>
        simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
          Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
          Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo,
          Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at h
  have hA6 : ¬ (cls = 1#u16 ∧ kind = 38#u16) := by
    rintro ⟨hc, hk⟩; subst hc; subst hk
    rcases h with h | h <;>
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
        Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
        Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo,
        Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at h
  have hN : ¬ kind = 35#u16 := by
    intro hk; subst hk
    rcases h with h | h <;>
      simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
        Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
        Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo,
        Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa, Dns.RRClass.inet] at h
  rw [DnsRData.dataRule_new_nonchars kind cls len off hk41 hk13 hk16]
  simp only [hc1, hA6, hN, opq_layout kind cls h, ↓reduceIte, bind_ok]

theorem walkPath_opaque (kind cls : U16) (bytes : Slice U8) (s e : Nat) {rd : Dns.RData}
    {t : Dns.Table}
    (hfmt : Dns.rdataFormat kind.val cls.val = .a ∨ Dns.rdataFormat kind.val cls.val = .aaaa ∨
      Dns.rdataFormat kind.val cls.val = .wks ∨ Dns.rdataFormat kind.val cls.val = .null ∨
      Dns.rdataFormat kind.val cls.val = .unknown)
    (hd : Dns.decodeRData (spec bytes) false [] (Dns.rdataFormat kind.val cls.val) s e = .ok (rd, t))
    (hflat : Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd)
    (hse : s ≤ e) (he : e ≤ bytes.length) (hmax : bytes.length + 65600 ≤ Usize.max)
    (hk : kind.val ≠ 41) :
    ∃ r0, dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0) ∧ WalkPath bytes s e r0 := by
  have _unusedFlat := hflat
  have hk41 : kind ≠ 41#u16 := fun h41 => hk (by subst h41; rfl)
  rcases hfmt with h | h | h | h | h
  · obtain ⟨hk1, hc1⟩ := opq_fmt_a h
    have hkA : kind = 1#u16 := UScalar.eq_of_val_eq (hk1.trans rfl)
    have hcA : cls = 1#u16 := UScalar.eq_of_val_eq (hc1.trans rfl)
    subst hkA
    subst hcA
    rw [h] at hd
    have h4 : s + 4 = e := by
      by_contra hne
      simp [Dns.decodeRData, Dns.expectEnd, hne, throw, throwThe, MonadExceptOf.throw,
        Bind.bind, Except.bind] at hd
    have hb : e - s ≤ Usize.max := by omega
    exact ⟨.Opaque, opq_new_a _ _ (UScalar.eq_of_val_eq (by
      rw [opq_uval _ hb]; show e - s = 4; omega)), opq_walk bytes s e hse he hmax⟩
  · obtain ⟨hk1, hc1⟩ := opq_fmt_aaaa h
    have hkA : kind = 28#u16 := UScalar.eq_of_val_eq (hk1.trans rfl)
    have hcA : cls = 1#u16 := UScalar.eq_of_val_eq (hc1.trans rfl)
    subst hkA
    subst hcA
    rw [h] at hd
    have h16 : s + 16 = e := by
      by_contra hne
      simp [Dns.decodeRData, Dns.expectEnd, hne, throw, throwThe, MonadExceptOf.throw,
        Bind.bind, Except.bind] at hd
    have hb : e - s ≤ Usize.max := by omega
    exact ⟨.Opaque, opq_new_aaaa _ _ (UScalar.eq_of_val_eq (by
      rw [opq_uval _ hb]; show e - s = 16; omega)), opq_walk bytes s e hse he hmax⟩
  · obtain ⟨hk1, hc1⟩ := opq_fmt_wks h
    have hkA : kind = 11#u16 := UScalar.eq_of_val_eq (hk1.trans rfl)
    have hcA : cls = 1#u16 := UScalar.eq_of_val_eq (hc1.trans rfl)
    subst hkA
    subst hcA
    rw [h] at hd
    have h5 : ¬ (s + 5 > e) := fun hgt => by
      simp [Dns.decodeRData, hgt, throw, throwThe, MonadExceptOf.throw,
        Bind.bind, Except.bind] at hd
    have hb : e - s ≤ Usize.max := by omega
    exact ⟨.Opaque, opq_new_wks _ _ (by
      rw [UScalar.lt_equiv, opq_uval _ hb]; show ¬ (e - s < 5); omega),
      opq_walk bytes s e hse he hmax⟩
  · clear hd
    exact ⟨.Opaque, opq_new_fmt kind cls _ _ hk41 (Or.inl h), opq_walk bytes s e hse he hmax⟩
  · clear hd
    exact ⟨.Opaque, opq_new_fmt kind cls _ _ hk41 (Or.inr h), opq_walk bytes s e hse he hmax⟩

end DnsEncWalk
