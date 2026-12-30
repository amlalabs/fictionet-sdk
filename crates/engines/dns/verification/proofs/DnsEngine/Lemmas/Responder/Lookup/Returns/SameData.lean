import DnsEngine.Effect.Lib.Climb
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Lemmas.Responder.Lookup.Returns.Names

/-! # The comparison of two RDATAs returns

Two RDATAs of the same format are compared without reading past either of them. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNames (same_name_returns)
open DnsResponderRun DnsResponderStore DnsResponderLookupExact DnsEffect.Responder.Store
open DnsEffect.Responder.Resolve (add_fits)

namespace DnsResponderLookupReturns

/-- The octets `p`, `len` of them, are in `x` at `a`. -/
structure OctetsHere (x : Slice U8) (a len : Usize) (p : Dns.Bytes) : Prop where
  at_ : Dns.Wire.At (wireOf x.val) a.val p
  length : len.val = p.length
  counted : a.val + len.val ≤ Usize.max

theorem same_octets_returns (x y : Slice U8) {a alen b blen : Usize} (counted : a.val + alen.val ≤ Usize.max)
    (counted' : b.val + blen.val ≤ Usize.max) : ∃ same, responder.store.same_octets x a alen y b blen = ok same := by
  by_cases differ : (alen != blen) = true
  · exact ⟨_, (same_octets_effect ..).mpr (.lengths differ)⟩
  obtain rfl : alen = blen := by simpa only [bne_iff_ne, ne_eq, not_not] using differ
  obtain ⟨same, walk⟩ := DnsEffect.Lib.climb (n := alen.val) (motive := fun i => ∃ same, SameOctets x a alen y b i same)
    (by scalar_tac) (fun _ past => ⟨_, .done past⟩) (fun i next lt succ ⟨same, rest⟩ => by
      obtain ⟨_, posA, -⟩ := add_fits a i (by omega)
      obtain ⟨_, posB, -⟩ := add_fits b i (by omega)
      obtain ⟨p, atA, -⟩ := octet_spec x _
      obtain ⟨q, atB, -⟩ := octet_spec y _
      by_cases eq : (p != q) = true
      · exact ⟨_, .found lt ⟨rfl, .mk posA atA posB atB eq⟩⟩
      · exact ⟨same, .next lt (.mk posA atA posB atB eq) succ rest⟩) 0#usize
  exact ⟨same, (same_octets_effect ..).mpr (.walk differ walk)⟩

/-- The comparison of RDATAs that start with two names. -/
theorem same_two_names_returns (kind : U16) {x y : Slice U8} {a alen b blen : Usize} {n1 n2 m1 m2 : Dns.Name} {t u : Dns.Bytes}
    (valid : n1.Valid ∧ n2.Valid ∧ m1.Valid ∧ m2.Valid) (here : OctetsHere x a alen (n1.flat ++ (n2.flat ++ t)))
    (there : OctetsHere y b blen (m1.flat ++ (m2.flat ++ u))) :
    ∃ same, responder.store.same_two_names kind x a alen y b blen = ok same := by
  obtain ⟨atX, lengthX, countedX⟩ := here
  obtain ⟨atY, lengthY, countedY⟩ := there
  obtain ⟨at1, at2⟩ := Dns.Wire.at_append.mp atX
  obtain ⟨at2, -⟩ := Dns.Wire.at_append.mp at2
  obtain ⟨bt1, bt2⟩ := Dns.Wire.at_append.mp atY
  obtain ⟨bt2, -⟩ := Dns.Wire.at_append.mp bt2
  simp only [List.length_append] at lengthX lengthY
  obtain ⟨first, isFirst⟩ := same_name_returns x y a b
  cases first with
  | false => exact ⟨_, (same_two_names_effect ..).mpr (.first isFirst)⟩
  | true =>
  obtain ⟨a2, endA, isA2⟩ := name_end_at x a n1 valid.1 at1 (by omega)
  obtain ⟨b2, endB, isB2⟩ := name_end_at y b m1 valid.2.2.1 bt1 (by omega)
  rw [← isA2] at at2
  rw [← isB2] at bt2
  obtain ⟨second, isSecond⟩ := same_name_returns x y a2 b2
  cases second with
  | false => exact ⟨_, (same_two_names_effect ..).mpr (.second isFirst (.mk endA endB isSecond))⟩
  | true =>
  by_cases minfo : kind = 14#u16
  · exact ⟨_, (same_two_names_effect ..).mpr (.minfo isFirst (.mk endA endB isSecond) minfo)⟩
  obtain ⟨a3, endA3, isA3⟩ := name_end_at x a2 n2 valid.2.1 at2 (by omega)
  obtain ⟨b3, endB3, isB3⟩ := name_end_at y b2 m2 valid.2.2.2 bt2 (by omega)
  obtain ⟨da, isDa⟩ := DnsNameWire.usize_at (a3.val - a.val) (by scalar_tac)
  obtain ⟨db, isDb⟩ := DnsNameWire.usize_at (b3.val - b.val) (by scalar_tac)
  obtain ⟨ra, isRa⟩ := DnsNameWire.usize_at (alen.val - da.val) (by scalar_tac)
  obtain ⟨rb, isRb⟩ := DnsNameWire.usize_at (blen.val - db.val) (by scalar_tac)
  obtain ⟨same, run⟩ := same_octets_returns x y (a := a3) (alen := ra) (b := b3) (blen := rb) (by omega) (by omega)
  have sub := fun {a b r} le is => (DnsEffect.Lib.usize_sub_iff a b r).mpr ⟨le, is⟩
  exact ⟨same, (same_two_names_effect ..).mpr (.soa isFirst (.mk endA endB isSecond) minfo
    (.mk endA3 endB3 (sub (by omega) isDa) (sub (by omega) isRa) (sub (by omega) isDb) (sub (by omega) isRb)) run)⟩

theorem same_mx_returns (x y : Slice U8) {a alen b blen : Usize} (counted : a.val + alen.val ≤ Usize.max)
    (counted' : b.val + blen.val ≤ Usize.max) : ∃ same, responder.store.same_mx x a alen y b blen = ok same := by
  by_cases short : ((alen < 3#usize) || (blen < 3#usize)) = true
  · obtain ⟨same, run⟩ := same_octets_returns x y counted counted'
    exact ⟨same, (same_mx_effect ..).mpr (.short short run)⟩
  obtain ⟨p1, firstA, -⟩ := octet_spec x a
  obtain ⟨q1, firstB, -⟩ := octet_spec y b
  obtain ⟨a1, posA, -⟩ := add_fits a 1#usize (by scalar_tac)
  obtain ⟨b1, posB, -⟩ := add_fits b 1#usize (by scalar_tac)
  obtain ⟨p2, secondA, -⟩ := octet_spec x a1
  obtain ⟨q2, secondB, -⟩ := octet_spec y b1
  by_cases differ : ((p1 != q1) || (p2 != q2)) = true
  · exact ⟨_, (same_mx_effect ..).mpr (.prefDiffer short (.mk firstA firstB posA secondA posB secondB) differ)⟩
  obtain ⟨a2, nameA, -⟩ := add_fits a 2#usize (by scalar_tac)
  obtain ⟨b2, nameB, -⟩ := add_fits b 2#usize (by scalar_tac)
  obtain ⟨same, run⟩ := same_name_returns x y a2 b2
  exact ⟨same, (same_mx_effect ..).mpr (.names short (.mk firstA firstB posA secondA posB secondB) differ nameA nameB run)⟩

/-- `same_data` returns for two RDATAs that have the format of their TYPE. -/
theorem same_data_returns (kind : U16) (c : Nat) {x y : Slice U8} {a alen b blen : Usize} {rx ry : Dns.RData}
    (fits : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val c) rx) (fits' : Dns.Wire.RData.Fits (Dns.rdataFormat kind.val c) ry)
    (here : OctetsHere x a alen (Dns.flatRData rx)) (there : OctetsHere y b blen (Dns.flatRData ry)) :
    ∃ same, responder.store.same_data kind x a alen y b blen = ok same := by
  by_cases length : alen = blen
  swap
  · exact ⟨_, (same_data_effect ..).mpr (.lengths length)⟩
  suffices ∃ same, SameData.Compare kind x a alen y b blen same from
    this.imp fun _ compared => (same_data_effect ..).mpr (.compare length compared)
  have oneName := one_name_eq kind
  cases isName : oneNameB kind with
  | true =>
    rw [isName] at oneName
    exact (same_name_returns x y a b).imp fun _ => .oneName oneName
  | false =>
  rw [isName] at oneName
  by_cases soa : ((kind = responder.store.SOA) || (kind = 14#u16)) = true
  · suffices ∃ same, responder.store.same_two_names kind x a alen y b blen = ok same from this.imp fun _ => .twoNames oneName soa
    simp only [Bool.or_eq_true, decide_eq_true_eq] at soa
    rcases soa with isSoa | isMinfo
    · rw [isSoa, DnsResponderStore.SOA_val] at fits fits'
      obtain ⟨rfl, v1, v2⟩ := soa_form fits
      obtain ⟨rfl, w1, w2⟩ := soa_form fits'
      simp only [Dns.flatRData, List.append_assoc] at here there
      exact same_two_names_returns kind ⟨v1, v2, w1, w2⟩ here there
    · rw [isMinfo] at fits fits'
      obtain ⟨rfl, v1, v2⟩ := minfo_form fits
      obtain ⟨rfl, w1, w2⟩ := minfo_form fits'
      exact same_two_names_returns kind (t := []) (u := []) ⟨v1, v2, w1, w2⟩ (by simpa [Dns.flatRData] using here)
        (by simpa [Dns.flatRData] using there)
  by_cases mx : kind = responder.store.MX
  · exact (same_mx_returns x y here.counted there.counted).imp fun _ => .mx oneName soa mx
  · exact (same_octets_returns x y here.counted there.counted).imp fun _ => .octets oneName soa mx

end DnsResponderLookupReturns
