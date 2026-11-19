import IpRustPortUnreachable
import IpRustPayload6
import IpLeast6

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt)

variable {B : Type} (bytes : B → List U8)

/-- The held delivery passes exactly the IPv6 header, length and address checks. -/
theorem unreachable_ok6_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (e : engine.Delivery B) (din : DeliveryIn bytes e) :
    ∃ v, receive.Ip.unreachable_ok6 inst s e = ok v ∧
      (v = true ↔ isV6 e.source = true ∧ 40 ≤ (held bytes e.invoking).length ∧
        byteAt (held bytes e.invoking) 0 / 16 = 6 ∧
        IpSpec.payloadLength6 (held bytes e.invoking) = (held bytes e.invoking).length - 40 ∧
        IpSpec.Addressed6 (conf s.config Q S F H) (held bytes e.invoking)) := by
  unfold receive.Ip.unreachable_ok6
  rw [is_v6_spec, bind_ok]
  cases hv : isV6 e.source with
  | false => exact ⟨false, by simp, by simp⟩
  | true =>
    obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws e.invoking din.2.2
    have slen : sl.val.length = (held bytes e.invoking).length := by
      rw [← hslv, octets_length]
    simp only [↓reduceIte, hsl, bind_ok]
    by_cases short : Slice.len sl < 40#usize
    · have len : sl.val.length < 40 := short
      exact ⟨false, by simp [short], by simp; omega⟩
    · have long : 40 ≤ sl.val.length := by
        have : ¬ sl.val.length < 40 := short
        omega
      obtain ⟨first, hfirst, fv⟩ := ok_of_spec
        (Slice.index_usize_spec sl 0#usize (by change 0 < sl.val.length; omega))
      change first = sl.val[0] at fv
      obtain ⟨version, hver, vv⟩ := ok_of_spec
        (U8.ShiftRight_IScalar_spec (x := first) (y := 4#i32) (by decide) (by decide))
      have b0 : byteAt (held bytes e.invoking) 0 = first.val := by
        rw [← hslv, ← val_of_octets sl.val 0 (by omega), ← fv]
      have ver : version.val = first.val / 16 := by
        rw [vv.1, Nat.shiftRight_eq_div_pow]
        rfl
      simp only [short, ↓reduceIte, hfirst, hver, bind_ok]
      by_cases wrong : version != 6#u8
      · have no : first.val / 16 ≠ 6 := by
          have : version.val ≠ 6 := by simpa [u_eq] using wrong
          omega
        exact ⟨false, by simp [wrong], by simp [b0, no]⟩
      · have six : first.val / 16 = 6 := by
          have : version.val = 6 := by simpa [u_eq] using wrong
          omega
        obtain ⟨n, hn, nv⟩ := payload_length6_spec sl
        rw [hslv] at nv
        obtain ⟨length, hlength, lv⟩ := ok_of_spec
          (Usize.sub_spec (x := Slice.len sl) (y := 40#usize) (by exact long))
        have lv' : length.val = (held bytes e.invoking).length - 40 := by
          simpa [← slen] using lv.1
        simp only [wrong, hn, bind_ok, hlength]
        by_cases same : n = length
        · have total : IpSpec.payloadLength6 (held bytes e.invoking) =
              (held bytes e.invoking).length - 40 := by rw [← nv, same, lv']
          obtain ⟨src, hsrc, sv⟩ := be128_spec sl 8#usize (by simp) (by simp; omega)
          obtain ⟨dst, hdst, dv⟩ := be128_spec sl 24#usize (by simp) (by simp; omega)
          have es : IpSpec.source6 (held bytes e.invoking) = a16 src := by
            rw [sv, hslv]; rfl
          have ed : IpSpec.destination6 (held bytes e.invoking) = a16 dst := by
            rw [dv, hslv]; rfl
          obtain ⟨a, ha, av⟩ := addressed6_spec inst s _ src dst es ed
          refine ⟨a, by simp [same, hsrc, hdst, ha], ?_⟩
          have len : 40 ≤ (held bytes e.invoking).length := by omega
          simpa [len, b0, six, total] using av
        · have no : IpSpec.payloadLength6 (held bytes e.invoking) ≠
              (held bytes e.invoking).length - 40 := by
            intro h
            apply same
            apply UScalar.eq_of_val_eq
            omega
          exact ⟨false, by simp [same], by simp [no]⟩

/-- A packet admitted by the base IPv6 checks can lose its Jumbo field when
the transition takes its declared packet prefix. The held length check then
refuses that prefix even though the transition can use the original packet. -/
theorem jumbo_prefix_port6_counterexample :
    ∃ p q : List UInt8,
      IpSpec.WellFormed6 p ∧ IpSpec.Addressed6 IpSpec.RfcExamples.config p ∧
      q = p.take (40 + IpSpec.payloadLength6 p) ∧ q.length = 41 ∧
      IpSpec.payloadLength6 q = 0 ∧ IpSpec.payloadLength6 q ≠ q.length - 40 ∧
      ∃ m t : IpSpec.Machine,
        m.Fits IpSpec.RfcExamples.config ∧
        (∃ d, m.delivered = [d] ∧ d.ipv6 = true ∧ d.invoking = q) ∧
        IpSpec.PortVia6 IpSpec.RfcExamples.config m 0 p t ∧
        t.Fits IpSpec.RfcExamples.config := by
  let p : List UInt8 := [96, 0, 0, 0, 0, 0, 0, 64] ++ IpSpec.RfcExamples.local6 ++
    IpSpec.RfcExamples.local6 ++ [17, 0, 194, 4, 0, 0, 0, 1]
  let q := p.take 41
  let d : IpSpec.Delivery :=
    { ipv6 := true, source := IpSpec.RfcExamples.local6,
      destination := IpSpec.RfcExamples.local6, protocol := 17, header := [],
      specDest := none, payload := [], invoking := q, reportable := false }
  let m := { IpSpec.RfcExamples.start with delivered := [d] }
  have length : IpSpec.payloadLength6 p = 1 := by
    simp [IpSpec.payloadLength6, FictionetSpec.Ip.v6PacketPayloadLength,
      FictionetSpec.Ip.v6PayloadLength, FictionetSpec.Ip.v6JumboField,
      FictionetSpec.Ip.v6NextHeader, FictionetSpec.Ip.findJumboPayload.eq_def,
      FictionetSpec.Ip.be16, FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat,
      FictionetSpec.Ip.slice, FictionetSpec.Ip.byteAt, List.range_succ,
      p, IpSpec.RfcExamples.local6]
  have wf : IpSpec.WellFormed6 p := by
    unfold IpSpec.WellFormed6
    rw [length]
    decide
  have addressed : IpSpec.Addressed6 IpSpec.RfcExamples.config p := by
    unfold IpSpec.Addressed6
    decide
  have qlen : IpSpec.payloadLength6 q = 0 := by
    simp [IpSpec.payloadLength6, FictionetSpec.Ip.v6PacketPayloadLength,
      FictionetSpec.Ip.v6PayloadLength, FictionetSpec.Ip.v6JumboField,
      FictionetSpec.Ip.v6NextHeader, FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat,
      FictionetSpec.Ip.byteAt, List.range_succ, q, p, IpSpec.RfcExamples.local6]
  refine ⟨p, q, wf, addressed, by rw [length], by decide, qlen,
    by rw [qlen]; decide, m, IpSpec.RfcExamples.start, by decide,
    ⟨d, rfl, rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨d, ⟨wf, addressed⟩, ⟨rfl, rfl, by rw [length]⟩, ?_⟩
    change IpSpec.IcmpDrain IpSpec.RfcExamples.config IpSpec.RfcExamples.start
      IpSpec.RfcExamples.start
    exact .done _ rfl rfl
  · decide

end IpRust

#print axioms IpRust.unreachable_ok6_spec
#print axioms IpRust.jumbo_prefix_port6_counterexample
