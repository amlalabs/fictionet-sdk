import IpRustPortUnreachable
import IpRustPayload6
import IpLeast6
import IpGood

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

/-- Queuing an IPv6 error preserves the delivery and handle fields. -/
theorem error_action6_keeps {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (r : engine.Report B)
    (v6 : r.ipv6 = true) (hin : HeldIn bytes r.invoking)
    (long : 40 ≤ (held bytes r.invoking).length) (quote : engine.Quote)
    (room : s.icmp.len.val < Q.val)
    (budget : s.storage.val + (33 + min (held bytes r.invoking).length 1232) < 2 ^ 64)
    (s' : engine.Ip B Q S F H) (run : engine.Ip.error_action inst s r quote = ok s') :
    s'.delivered = s.delivered ∧ s'.delivered_chain = s.delivered_chain ∧
      s'.serials = s.serials ∧ s'.next_serial = s.next_serial := by
  by_cases off : r.kind = 1#u8 ∧ s.config.unreachable6 = false
  · unfold engine.Ip.error_action at run
    simp [v6, off] at run
    subst run
    exact ⟨rfl, rfl, rfl, rfl⟩
  by_cases low : s.error_credit < 1000#u64
  · unfold engine.Ip.error_action at run
    simp [v6, off, low] at run
    subst run
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨o, ho, hc⟩ := error_source6_spec bytes laws s r v6 hin long
  cases o with
  | none =>
    unfold engine.Ip.error_action at run
    simp [v6, off, low, ho] at run
    subst run
    exact ⟨rfl, rfl, rfl, rfl⟩
  | some a =>
    obtain ⟨x, rfl, -⟩ := hc
    obtain ⟨xs, ring, -, -⟩ := rel.icmp
    have lenv : s.icmp.len.val = xs.length := ring.1
    have enabled : ¬ (r.kind.val = 1 ∧ s.config.unreachable6 = false) := by
      rintro ⟨k, u⟩
      exact off ⟨UScalar.eq_of_val_eq (by rw [k]; rfl), u⟩
    have credit : 1000 ≤ s.error_credit.val := by
      have : ¬ s.error_credit.val < 1000 := low
      omega
    obtain ⟨o', f, v, c, run', -⟩ :=
      error_action6_run bytes laws s r v6 hin long quote x ho enabled credit xs ring
        (by omega) budget
    rw [run'] at run
    obtain rfl : _ = s' := by simpa using run
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Both IPv6 quote choices return the same charge or the same refusal. -/
theorem error_goes6_quote {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (r : engine.Report B) (v6 : r.ipv6 = true)
    (hin : HeldIn bytes r.invoking) (long : 40 ≤ (held bytes r.invoking).length)
    (credit : U64) (q q' : engine.Quote) :
    engine.Ip.error_goes inst s r credit q = engine.Ip.error_goes inst s r credit q' := by
  obtain ⟨a, ha, na, va⟩ := error_goes6_spec bytes laws s r v6 hin long credit q
  obtain ⟨b, hb, nb, vb⟩ := error_goes6_spec bytes laws s r v6 hin long credit q'
  rw [ha, hb]
  cases a with
  | none => rw [nb.mpr (na.mp rfl)]
  | some a =>
    cases b with
    | none => have := na.mpr (nb.mp rfl); simp at this
    | some b =>
      have eq : a = b := UScalar.eq_of_val_eq ((va a rfl).trans (vb b rfl).symm)
      rw [eq]

/-- Queuing an IPv6 error fits when its storage and ICMP row fit. -/
theorem sent6_fits {cfg : IpSpec.Config} {m : IpSpec.Machine} {r : IpSpec.Report}
    {source : List UInt8} (fits : m.Fits cfg)
    (st : (sent6 m r source).storage ≤ cfg.stateBudget)
    (row : m.icmpTransmitted.length + 1 ≤ cfg.outgoingRows) :
    (sent6 m r source).Fits cfg := by
  unfold IpSpec.Machine.Fits at fits ⊢
  simp only [sent6, List.length_append, List.length_singleton] at fits st ⊢
  omega

/-- `portUnreachable6`, for every handle and group bit. As
`port_unreachable4_refines`. `kept` carries the spec-side fact that every held
IPv6 delivery is its whole packet (the Payload Length, or the Jumbo Payload
Length, is the rest of it): `IpSpec.Kept.delivered6`, kept from `start` by
`IpSpec.Kept.admitted`. -/
theorem port_unreachable6_refines {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (handle : engine.Handle) (group : Bool) :
    ∃ r s', engine.Ip.step inst s (.PortUnreachable6 handle group) = ok (r, s') ∧
      s'.config = s.config ∧ HandlesStep s s' ∧
      if r = true then
        ∃ k row e t, (rowsOf s.delivered s.delivered_chain)[k]? = some row ∧
          Names s handle row ∧ s.delivered.items.val[row]? = some (some e) ∧
          m.delivered[k]? = some (delivery bytes e) ∧
          IpSpec.PortVia6 (conf s.config Q S F H) m k (delivery bytes e).invoking t ∧
          IpSpec.Admitted (conf s.config Q S F H) m
            (.portUnreachable6 (delivery bytes e).invoking group) t ∧
          Rel bytes s' t ∧ ∀ row', ¬ Names s' handle row'
      else s' = s ∧
        ((∀ row, ¬ Names s handle row) ∨
          ∃ k row e, (rowsOf s.delivered s.delivered_chain)[k]? = some row ∧
            Names s handle row ∧ s.delivered.items.val[row]? = some (some e) ∧
            m.delivered[k]? = some (delivery bytes e) ∧
            ¬ ∃ p t, IpSpec.PortVia6 (conf s.config Q S F H) m k p t ∧
              t.Fits (conf s.config Q S F H)) := by
  rw [show engine.Ip.step inst s (.PortUnreachable6 handle group) =
    receive.Ip.port_unreachable6 inst s handle group from rfl]
  obtain ⟨row, hrow, out⟩ := delivered_at_spec bytes inst s m rel handle
  by_cases big : row ≥ Q
  · have nq : ¬ row.val < Q.val := fun h => by have := (UScalar.le_equiv _ _).mp big; omega
    rw [ite_no nq] at out
    refine ⟨false, s, ?_, rfl, HandlesStep.refl s, ?_⟩
    · unfold receive.Ip.port_unreachable6 receive.Ip.row_unreachable_ok6
      simp [hrow, links_get_end _ _ big]
    · simp only [Bool.false_eq_true, ↓reduceIte, true_and]; exact .inl out
  have rq : row.val < Q.val := by
    have : ¬ Q.val ≤ row.val := fun h => big ((UScalar.le_equiv _ _).mpr h)
    omega
  rw [ite_yes rq] at out
  have names := out
  obtain ⟨r1, s1, hrel, cfg1, hs1, rcases⟩ := release_refines bytes s m rel handle (inst := inst)
  cases r1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at rcases
    exact absurd names (rcases.2 _)
  | true =>
  simp only [↓reduceIte] at rcases
  obtain ⟨k, row', e, hk, names', item, mk, -, rel1, gone⟩ := rcases
  have rr : row' = row.val := names'.2.1.trans names.2.1.symm
  subst rr
  have forget : engine.Ip.forget inst s row = ok s1 := by
    unfold engine.Ip.release at hrel
    rw [hrow, bind_ok] at hrel
    simp only [big, ↓reduceIte] at hrel
    obtain ⟨x, hx, hok⟩ := ok_of_bind_ok _ _ _ hrel
    obtain rfl : x = s1 := by simpa using hok
    exact hx
  obtain ⟨okL, xs, holds, hm, hin⟩ := rel.delivered
  have hkm : k < m.delivered.length := (List.getElem?_eq_some_iff.mp mk).1
  have hk' : k < xs.length := by rw [hm, List.length_map] at hkm; exact hkm
  obtain ⟨row2, hr2, item2⟩ := holds.items k hk'
  rw [hk] at hr2
  cases hr2
  rw [item] at item2
  have exk : e = xs[k] := by simpa using item2
  have din : DeliveryIn bytes e := hin e (by rw [exk]; exact List.getElem_mem hk')
  have get : types.Links.get s.delivered row = ok (some e) := links_get_some _ row rq e item
  let cfg := conf s.config Q S F H
  let q := held bytes e.invoking
  have dinv : (delivery bytes e).invoking = q := rfl
  have wholeQ : isV6 e.source = true → 40 + IpSpec.payloadLength6 q = q.length :=
    kept.delivered6 (delivery bytes e) (List.mem_of_getElem? mk)
  have viaOf : ∀ p t, IpSpec.PortVia6 cfg m k p t →
      isV6 e.source = true ∧ IpSpec.WellFormed6 q ∧ IpSpec.Addressed6 cfg q ∧
        IpSpec.IcmpDrain cfg ((m.forgetDelivery k).report e.reportable ⟨true, 1, 4, 0, q⟩) t := by
    rintro p t ⟨d, valid, ⟨hd, v6, inv⟩, drain⟩
    rw [mk] at hd
    cases hd
    obtain ⟨w, a⟩ := (IpSpec.port_valid6 cfg q (wholeQ v6)).mp ⟨p, valid, inv⟩
    exact ⟨v6, w, a, drain⟩
  obtain ⟨v, hv, hvv⟩ := unreachable_ok6_spec bytes laws s e din
  change (v = true ↔ isV6 e.source = true ∧ 40 ≤ q.length ∧ byteAt q 0 / 16 = 6 ∧
    IpSpec.payloadLength6 q = q.length - 40 ∧ IpSpec.Addressed6 cfg q) at hvv
  have okRun : receive.Ip.row_unreachable_ok6 inst s row = ok v := by
    unfold receive.Ip.row_unreachable_ok6; rw [get, bind_ok]; exact hv
  cases hvb : v with
  | false =>
    rw [hvb] at okRun
    refine ⟨false, s, ?_, rfl, HandlesStep.refl s, ?_⟩
    · unfold receive.Ip.port_unreachable6; rw [hrow, bind_ok, okRun]; simp
    · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      refine .inr ⟨k, row.val, e, hk, names, item, mk, ?_⟩
      rintro ⟨p, t, via, -⟩
      obtain ⟨a, b, c, -⟩ := viaOf p t via
      have length := wholeQ a
      have := hvv.mpr ⟨a, b.1, b.2.1, by omega, c⟩
      rw [hvb] at this
      cases this
  | true =>
  rw [hvb] at okRun
  obtain ⟨v6e, len40, ver, total, addressed⟩ := hvv.mp hvb
  have wf : IpSpec.WellFormed6 q := ⟨len40, ver, by omega⟩
  have dq : q.take (40 + IpSpec.payloadLength6 q) = q := by
    rw [wholeQ v6e]; exact List.take_of_length_le (le_refl _)
  have valid : IpSpec.WellFormed6 q ∧ IpSpec.Addressed6 cfg q := ⟨wf, addressed⟩
  have viaStep : ∀ t, IpSpec.IcmpDrain cfg
      ((m.forgetDelivery k).report e.reportable ⟨true, 1, 4, 0, q⟩) t →
      IpSpec.PortVia6 cfg m k q t := fun t drain =>
    ⟨delivery bytes e, valid, ⟨mk, v6e, by rw [dinv, dq]⟩, drain⟩
  suffices key : (∃ s', receive.Ip.port_unreachable6 inst s handle group = ok (true, s') ∧
        s'.config = s.config ∧ HandlesStep s s' ∧ (∀ row', ¬ Names s' handle row') ∧
        ∃ t, IpSpec.IcmpDrain cfg
          ((m.forgetDelivery k).report e.reportable ⟨true, 1, 4, 0, q⟩) t ∧
          t.Fits cfg ∧ Rel bytes s' t) ∨
      (receive.Ip.port_unreachable6 inst s handle group = ok (false, s) ∧
        ¬ ∃ t, IpSpec.IcmpDrain cfg
          ((m.forgetDelivery k).report e.reportable ⟨true, 1, 4, 0, q⟩) t ∧ t.Fits cfg) by
    rcases key with ⟨s', run, c, hs, g, t, drain, fits, rel'⟩ | ⟨run, none⟩
    · refine ⟨true, s', run, c, hs, ?_⟩
      simp only [↓reduceIte]
      have via := viaStep t drain
      exact ⟨k, row.val, e, t, hk, names, item, mk, via,
        .accept (IpSpec.transition_port6.mpr ⟨k, via⟩) fits, rel', g⟩
    · refine ⟨false, s, run, rfl, HandlesStep.refl s, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      refine .inr ⟨k, row.val, e, hk, names, item, mk, ?_⟩
      rintro ⟨p, t, via, fits⟩
      exact none ⟨t, (viaOf p t via).2.2.2, fits⟩
  obtain ⟨h, hh, hhv, hhin⟩ := held_clone bytes laws e.invoking
  have hinR : HeldIn bytes h := hhin din.2.2
  let r : engine.Report B :=
    { ipv6 := true, kind := 1#u8, code := 4#u8, pointer := 0#u32, invoking := h }
  have rv : reportView bytes r = ⟨true, 1, 4, 0, q⟩ := by simp [reportView, r, hhv, q]
  have longR : 40 ≤ (held bytes r.invoking).length := by simp only [r, hhv]; exact len40
  have head : receive.Ip.port_unreachable6 inst s handle group =
      receive.Ip.port_unreachable inst s row true := by
    unfold receive.Ip.port_unreachable6; rw [hrow, bind_ok, okRun]; simp
  have ctx : receive.Ip.context_at inst s row = ok (some (e.reportable, h)) := by
    unfold receive.Ip.context_at receive.context_of; rw [get, bind_ok]; simp [hh]
  have fits1 : (m.forgetDelivery k).Fits cfg := by have := rel1.fits; rwa [cfg1] at this
  cases hrep : e.reportable with
  | false =>
    refine .inl ⟨s1, ?_, cfg1, hs1, gone, m.forgetDelivery k, ?_, fits1, rel1⟩
    · rw [head]; unfold receive.Ip.port_unreachable; rw [ctx, bind_ok]; simp [hrep, forget]
    · simp only [IpSpec.Machine.report, Bool.false_eq_true, ↓reduceIte]
      exact .done _ rel1.controls rel1.errors
  | true =>
  have mid : (m.forgetDelivery k).report true ⟨true, 1, 4, 0, q⟩ =
      { m.forgetDelivery k with errors := [reportView bytes r] } := by
    rw [rv]; simp [IpSpec.Machine.report, rel1.errors]
  have rv6 : (reportView bytes r).ipv6 = true := by rw [rv]
  have source_length : ∀ a, IpSpec.ErrorSource cfg (reportView bytes r) a → a.length = 16 := by
    intro a valid
    unfold IpSpec.ErrorSource at valid
    simp only [rv6, ↓reduceIte] at valid
    exact valid.1
  have icmpK : (m.forgetDelivery k).icmpTransmitted = m.icmpTransmitted := rfl
  obtain ⟨xsI, ring, hmI, -⟩ := rel.icmp
  have lenv : s.icmp.len.val = xsI.length := ring.1
  have room1 : xsI.length < Q.val → s1.icmp.len.val < Q.val := by
    intro lt
    obtain ⟨x1, ring1, hm1, -⟩ := rel1.icmp
    have l1 : x1.length = xsI.length := by
      have := congrArg List.length hm1
      rw [icmpK, hmI] at this
      simpa using this.symm
    have := ring1.1
    omega
  have credit1 : s1.error_credit = s.error_credit := by
    apply UScalar.eq_of_val_eq
    rw [← rel1.errorCredit, ← rel.errorCredit]
    rfl
  obtain ⟨effL, goesL, actL, hgoesL, iffL, storL, -, sendL, fitL⟩ :=
    error_action6_spec bytes laws s1 (m.forgetDelivery k) rel1 r rfl hinR longR .Longest
  rw [cfg1] at actL sendL fitL
  rw [credit1, error_goes_config inst s s1 cfg1] at hgoesL
  have hgoesS : engine.Ip.error_goes inst s r s.error_credit .Shortest = ok goesL := by
    rw [error_goes6_quote bytes laws s r rfl hinR longR s.error_credit .Shortest .Longest]
    exact hgoesL
  simp only [r] at hgoesL hgoesS
  have pre : ∀ X, receive.Ip.port_unreachable inst s row true = X →
      receive.Ip.port_unreachable6 inst s handle group = X := fun X h0 => by rw [head]; exact h0
  cases goesL with
  | none =>
    have e0 : effL = {} := iffL.mp rfl
    subst e0
    refine .inl ⟨s1, pre _ (by
      unfold receive.Ip.port_unreachable; rw [ctx, bind_ok]; simp [hrep, hgoesL, forget]),
      cfg1, hs1, gone, m.forgetDelivery k, ?_, fits1, rel1⟩
    rw [mid]
    have d := drain_one rel1.controls rel1.errors actL
    rwa [empty_apply] at d
  | some L =>
    have ne : effL ≠ {} := fun h0 => by have := iffL.mpr h0; simp at this
    obtain ⟨a, validA, applyL⟩ := sendL ne
    have storL' := storL L rfl
    rw [applyL] at storL'
    have loud : cfg.unreachable6 = true ∧ 1000 ≤ (m.forgetDelivery k).errorCredit := by
      cases actL with
      | send source quote valid enabled credit quoted bounded =>
        exact ⟨enabled ⟨rv6, by rw [rv]⟩, credit rv6⟩
      | limited => exact (ne rfl).elim
      | disabled => exact (ne rfl).elim
      | noSource => exact (ne rfl).elim
    have drains : ∀ t, IpSpec.IcmpDrain cfg
        ((m.forgetDelivery k).report true ⟨true, 1, 4, 0, q⟩) t →
        ∃ src, IpSpec.ErrorSource cfg (reportView bytes r) src ∧
          t = sent6 (m.forgetDelivery k) (reportView bytes r) src := by
      intro t d
      rw [mid] at d
      rcases IpSpec.drain_report6 _ _ t _ rv6 rel1.controls rel1.errors d with
        ⟨_, disabled | low | absent⟩ | ⟨src, valid, -, -, ht⟩
      · rw [loud.1] at disabled
        simp at disabled
      · omega
      · exact absurd validA (absent a)
      · exact ⟨src, valid, ht⟩
    have rows : ∀ t, IpSpec.IcmpDrain cfg
        ((m.forgetDelivery k).report true ⟨true, 1, 4, 0, q⟩) t →
        t.Fits cfg → xsI.length < Q.val := by
      intro t d f
      obtain ⟨src, -, rfl⟩ := drains t d
      have := f.2.2.2.1
      simp only [sent6, List.length_append, List.length_singleton, icmpK, hmI,
        List.length_map, cfg, conf] at this
      omega
    by_cases full : Q.val ≤ s.icmp.len.val
    · refine .inr ⟨pre _ (by
        unfold receive.Ip.port_unreachable; rw [ctx, bind_ok]
        simp [hrep, hgoesL, fictionet_core.deque.Deque.impl.len, full]),
        fun ⟨t, d, f⟩ => ?_⟩
      have := rows t d f
      omega
    have roomv : xsI.length < Q.val := by omega
    have row1 : (m.forgetDelivery k).icmpTransmitted.length + 1 ≤ cfg.outgoingRows := by
      simp only [icmpK, hmI, List.length_map, cfg, conf]; omega
    have mkv : m.delivered[k] = delivery bytes e := by
      have g := mk
      rw [List.getElem?_eq_getElem hkm] at g
      exact Option.some.inj g
    have split := storage_forget m k hkm
    rw [mkv] at split
    have st := rel.storage
    have st1 := rel1.storage
    have bound := s.storage.hBounds
    obtain ⟨c, hc, hcv⟩ := delivery_charge bytes inst.coreconvertAsRefSelfSliceU8Inst e din
      (by simp at bound; omega)
    obtain ⟨freed, hfr, hfrv⟩ := add_ok 1#u64 c (by simp at bound ⊢; omega)
    have charge : engine.Ip.delivered_charge inst s row = ok freed := by
      -- The row keeps the charge its delivery was made with.
      obtain ⟨-, ⟨-, -, -, -, -, -, -, hch, -⟩, -, -, -⟩ := rel.received
      obtain ⟨cg, hcg, hcgv⟩ := IpRust.index_ok s.charges row rq
      have cgv : cg.val = freed.val := by
        have := hch row.val names'.1 e item
        simp only [List.getD_eq_getElem?_getD, hcgv, Option.getD_some] at this
        rw [this, hfrv, hcv]
        simp
      have same : cg = freed := UScalar.eq_of_val_eq cgv
      subst same
      unfold engine.Ip.delivered_charge
      simp [get, hcg]
    have le : freed.val ≤ s.storage.val := by rw [hfrv, hcv]; simp; omega
    have fa := fits_after_spec inst s L freed le rel.room
    have fa' : (s.storage.val - freed.val + L.val ≤ s.config.state_budget.val) ↔
        (m.forgetDelivery k).storage + L.val ≤ cfg.stateBudget := by
      simp only [cfg, conf]; rw [hfrv, hcv]; simp; omega
    by_cases fitsL : (m.forgetDelivery k).storage + L.val ≤ cfg.stateBudget
    · have fit : (effL.apply (m.forgetDelivery k)).Fits cfg := by
        rw [applyL]; refine sent6_fits fits1 ?_ row1; rw [storL']; exact fitsL
      obtain ⟨s2, run2, c2, -, rel2⟩ := fitL fit
      have src6 : (IpSpec.source6 (reportView bytes r).invoking).length = 16 := by
        rw [rv]; simp [IpSpec.source6, FictionetSpec.Ip.slice]; omega
      have a6len : a.length = 16 := by
        exact source_length a validA
      have budget1 : s1.storage.val + (33 + min (held bytes r.invoking).length 1232)
          < 2 ^ 64 := by
        have st := fit.1
        rw [applyL, sent6_storage, a6len, src6] at st
        have b := s.config.state_budget.hBounds
        have := rel1.storage
        simp only [reportView, List.length_take, cfg, conf] at st
        simp at b
        omega
      obtain ⟨kd, kc, ks, kn⟩ :=
        error_action6_keeps bytes laws s1 (m.forgetDelivery k) rel1 r rfl hinR longR .Longest
          (room1 roomv) budget1 s2 run2
      refine .inl ⟨s2, pre _ ?_, c2, HandlesStep.then_same hs1 kd kc ks kn,
        fun row' n => gone row' ((names_same kd kc ks handle row').mp n),
        effL.apply (m.forgetDelivery k), ?_, fit, rel2⟩
      · unfold receive.Ip.port_unreachable; rw [ctx, bind_ok]
        simp only [r] at run2
        simp [hrep, hgoesL, fictionet_core.deque.Deque.impl.len, full, charge, fa,
          fa'.mpr fitsL, forget, run2]
      · rw [mid]; exact drain_one rel1.controls rel1.errors actL
    · refine .inr ⟨pre _ ?_, fun ⟨t, d, f⟩ => ?_⟩
      · unfold receive.Ip.port_unreachable; rw [ctx, bind_ok]
        simp [hrep, hgoesL, fictionet_core.deque.Deque.impl.len, full, charge, fa,
          fa'.not.mpr fitsL, hgoesS]
      · obtain ⟨src, valid, rfl⟩ := drains t d
        have la := source_length a validA
        have ls := source_length src valid
        have same : (sent6 (m.forgetDelivery k) (reportView bytes r) src).storage =
            (sent6 (m.forgetDelivery k) (reportView bytes r) a).storage := by
          rw [sent6_storage, sent6_storage, ls, la]
        have st := f.1
        rw [same, storL'] at st
        exact fitsL st

end IpRust

#print axioms IpRust.unreachable_ok6_spec
#print axioms IpRust.jumbo_prefix_port6_counterexample
#print axioms IpRust.error_action6_keeps
#print axioms IpRust.error_goes6_quote
#print axioms IpRust.sent6_fits
#print axioms IpRust.port_unreachable6_refines
