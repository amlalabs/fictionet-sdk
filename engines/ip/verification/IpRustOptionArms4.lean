import IpRustReceive4
import IpErrorCauses

/-! # The two IPv4 option errors of `packet4`

A well-formed IPv4 datagram addressed to this host whose options have a
fault (RFC 1122 3.2.2.5, `Receive4.badOption`) or an unfinished source
route (RFC 1122 3.3.5, `Receive4.sourceRouteFailed`) is not passed on; when
`mayReport4` allows, the engine reports it (Parameter Problem at the fault,
or Destination Unreachable code 5) through `report`.

* `fault_loop_small`, `options_fault4_small`: the pointer `options_fault4`
  returns is below 64 (it lies in the header), so the report carries it as
  is.
* `optionsFault4_ihl20`: a header with no options has no fault.
* `receive4_badOption_only`, `receive4_routeFailed_only`: for such a
  datagram, the spec's `Receive4` has the one successor.
* `refuse4_spec`: `refuse4` reports when `mayReport4` allows, through
  `report_spec`, or drops silently.
* `refused_step`: from `refuse4`'s result and the one `Receive4` successor
  to a `LowerStep` (accepted, or `Admitted.congested` after inverting every
  `Transition` of the datagram).
* `packet4_front`: what `packet4` reads before the options.
* `packet4_badOption`, `packet4_routeFailed`: both arms as `LowerStep`s:
  the engine takes the datagram, and its state is related to an admitted
  successor: a fitting drain of the report, or the machine as it was when
  no drain fits (`Admitted.congested`), or when no report is allowed. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt)

/-! ## The pointer of an option fault -/

theorem tsNat_le (o len ptr flags : Nat) : tsNat o len ptr flags ≤ o + 3 := by
  unfold tsNat
  split_ifs <;> omega

theorem routeNat_le (o len ptr : Nat) : routeNat o len ptr ≤ o + 2 := by
  unfold routeNat
  split_ifs <;> omega

theorem ruleNat_le (o t len ptr flags : Nat) : ruleNat o t len ptr flags ≤ o + 3 := by
  have := tsNat_le o len ptr flags
  have := routeNat_le o len ptr
  unfold ruleNat
  split_ifs <;> omega

/-- `options_fault4_loop` from a position in the header, with a first rule
broken below 64, returns a pointer below 64: each fault and rule pointer is
at most three octets past an option start inside a header of at most 60. -/
theorem fault_loop_small (h : Slice U8) (ihl : Usize) (hL : ihl.val ≤ 60) :
    ∀ n (o first : Usize), ihl.val - o.val = n → o.val ≤ ihl.val → 20 ≤ o.val → first.val < 64 →
      options.options_fault4_loop h ihl o first ⦃ r => ∀ x, r = some x → x.val < 64 ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro o first hn ho h20 hf
  unfold options.options_fault4_loop
  by_cases lt : o.val < ihl.val
  · have go : o < ihl := (UScalar.lt_equiv _ _).mpr lt
    simp only [go, ↓reduceIte]
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (framing_fault_step h ihl o (by omega))
    simp only [hv, bind_ok]
    by_cases vz : v.val = 0
    · have nv : (v != 0#usize) = false := by simp [u_eq, vz]
      simp only [nv, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (option_rule_step h o (by omega))
      obtain ⟨f1, hf1, hf1v⟩ := ok_of_spec (earlier_step first i)
      obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (option_end_step h ihl o (by omega))
      have fz : faultNat (octets h.val) ihl.val o.val = 0 := by rw [← hvv, vz]
      have a1le : a1.val ≤ ihl.val ∧ o.val < a1.val := by
        rw [ha1v]; unfold endNat; unfold faultNat at fz
        split_ifs at fz ⊢ <;> omega
      have ismall : i.val < 64 := by
        have := ruleNat_le o.val (byteAt (octets h.val) o.val) (byteAt (octets h.val) (o.val + 1))
          (byteAt (octets h.val) (o.val + 2)) (byteAt (octets h.val) (o.val + 3))
        omega
      have f1small : f1.val < 64 := by
        have : f1.val = first.val ∨ f1.val = i.val := by rw [hf1v]; split <;> simp
        omega
      obtain ⟨r, hr, hrv⟩ := ok_of_spec
        (ih (ihl.val - a1.val) (by omega) a1 f1 rfl a1le.1 (by omega) f1small)
      simp only [hi, hf1, ha1, hr, bind_ok, WP.spec_ok]
      exact hrv
    · have nv : (v != 0#usize) = true := by simp [vz]
      simp only [nv, ↓reduceIte, WP.spec_ok]
      intro x hx
      cases hx
      rw [hvv]; unfold faultNat; split_ifs <;> omega
  · have go : ¬ o < ihl := fun h' => lt ((UScalar.lt_equiv _ _).mp h')
    simp only [go, ↓reduceIte]
    split
    · simp
    · simp only [WP.spec_ok]
      intro x hx
      cases hx
      exact hf

theorem options_fault4_small (h : Slice U8) (ihl : Usize) (hL : ihl.val ≤ 60) (h20 : 20 ≤ ihl.val)
    (r : Option Usize) (hr : options.options_fault4 h ihl = ok r) :
    ∀ x, r = some x → x.val < 64 := by
  unfold options.options_fault4 at hr
  obtain ⟨r', hr', hv⟩ := ok_of_spec
    (fault_loop_small h ihl hL (ihl.val - 20) 20#usize 0#usize (by simp) (by simp; omega) (by simp)
      (by simp))
  rw [hr] at hr'
  simp only [ok.injEq] at hr'
  rw [hr']
  exact hv

/-- A header with no options (IHL 5) has no option fault. -/
theorem optionsFault4_ihl20 (p : List UInt8) (h : FictionetSpec.Ip.v4Ihl p * 4 = 20) :
    IpSpec.optionsFault4 p = none := by
  unfold IpSpec.optionsFault4 IpSpec.optionFault IpSpec.header4
  rw [h]
  simp [FictionetSpec.Ip.frameIpv4Options, FictionetSpec.Ip.interpretAll]

/-! ## The spec's one successor -/

/-- RFC 1122 3.2.2.5: a well-formed datagram for this host with an option
fault has only the `badOption` successor. -/
theorem receive4_badOption_only {cfg : IpSpec.Config} {m mid : IpSpec.Machine} {p : List UInt8}
    {b : IpSpec.LinkCast} {k : Nat} (ok : IpSpec.WellFormed4 p) (addressed : IpSpec.Addressed4 cfg p b)
    (fault : IpSpec.optionsFault4 p = some k) (h : IpSpec.Receive4 cfg m p b mid) :
    mid = (m.report (IpSpec.mayReport4 cfg (IpSpec.datagram4 p) b)
      (IpSpec.problem4 (IpSpec.datagram4 p) k)).drop .option p := by
  cases h
  all_goals simp_all [IpSpec.Clean4]

/-- RFC 1122 3.3.5: a well-formed datagram for this host with sound
options and an unfinished source route has only the `sourceRouteFailed`
successor. -/
theorem receive4_routeFailed_only {cfg : IpSpec.Config} {m mid : IpSpec.Machine} {p : List UInt8}
    {b : IpSpec.LinkCast} (ok : IpSpec.WellFormed4 p) (addressed : IpSpec.Addressed4 cfg p b)
    (sound : IpSpec.optionsFault4 p = none) (open_ : IpSpec.routeOpen4 p = true)
    (h : IpSpec.Receive4 cfg m p b mid) :
    mid = (m.report (IpSpec.mayReport4 cfg (IpSpec.datagram4 p) b)
      (IpSpec.routeFailed4 (IpSpec.datagram4 p))).drop .sourceRoute p := by
  cases h
  all_goals simp_all [IpSpec.Clean4]


/-! ## Refusing the datagram -/

section Arms

variable {B : Type} (bytes : B → List U8)

theorem ihl_datagram4 (p : List UInt8) (ok : IpSpec.WellFormed4 p) :
    FictionetSpec.Ip.v4Ihl (IpSpec.datagram4 p) = FictionetSpec.Ip.v4Ihl p := by
  have : 0 < FictionetSpec.Ip.v4TotalLength p := by unfold IpSpec.WellFormed4 at ok; omega
  simp [FictionetSpec.Ip.v4Ihl, IpSpec.datagram4, byteAt, this]

/-- `refuse4` on a well-formed datagram, with the header length and Total
Length `well_formed4` returned: when `mayReport4` allows, the report of
`kind`, `code` and `pointer` about the datagram (`datagram4`) goes through
`report`; otherwise nothing changes. Either the engine's state is related to
a fitting drain of the machine with the report raised, or it is unchanged,
that machine has a drain and none fits. -/
theorem refuse4_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (packet : B)
    (link : types.LinkCast) (ok_ : IpSpec.WellFormed4 (octets (bytes packet)))
    (ihl total : Usize) (hihl : ihl.val = FictionetSpec.Ip.v4Ihl (octets (bytes packet)) * 4)
    (htotal : total.val = FictionetSpec.Ip.v4TotalLength (octets (bytes packet)))
    (kind code : U8) (pointer : Usize)
    (small : pointer.val < 2 ^ 32) :
    ∃ s', receive.Ip.refuse4 inst s packet total ihl link kind code pointer = ok (true, s') ∧
      s'.config = s.config ∧ HandlesStep s s' ∧
      ((∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
          (m.report (IpSpec.mayReport4 (conf s.config Q S F H)
            (IpSpec.datagram4 (octets (bytes packet))) (linkCast link))
            ⟨false, kind.val, code.val, pointer.val, IpSpec.datagram4 (octets (bytes packet))⟩) after ∧
          after.Fits (conf s.config Q S F H) ∧ Rel bytes s' after) ∨
       (s' = s ∧
        (∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
          (m.report (IpSpec.mayReport4 (conf s.config Q S F H)
            (IpSpec.datagram4 (octets (bytes packet))) (linkCast link))
            ⟨false, kind.val, code.val, pointer.val, IpSpec.datagram4 (octets (bytes packet))⟩) after) ∧
        ¬ ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
          (m.report (IpSpec.mayReport4 (conf s.config Q S F H)
            (IpSpec.datagram4 (octets (bytes packet))) (linkCast link))
            ⟨false, kind.val, code.val, pointer.val, IpSpec.datagram4 (octets (bytes packet))⟩) after ∧
          after.Fits (conf s.config Q S F H))) := by
  obtain ⟨sl, hsl, hv⟩ := laws.read packet
  have wf := ok_
  obtain ⟨len20, -, ihl20, totalIhl, fits, -⟩ := wf
  have plen : (octets (bytes packet)).length = (bytes packet).length := octets_length _
  obtain ⟨s1, hs1, hs1v, -⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := total } sl
      (by simp [Slice.length, hv]; omega))
  have d1 : octets s1.val = IpSpec.datagram4 (octets (bytes packet)) := by
    rw [hs1v, hv]
    simp [octets, List.slice, IpSpec.datagram4, htotal, List.map_take]
  have long1 : 20 ≤ s1.val.length := by
    rw [← octets_length, d1, IpSpec.datagram4, List.length_take]; omega
  have ihl1 : ihl.val = FictionetSpec.Ip.v4Ihl (octets s1.val) * 4 := by
    rw [d1, ihl_datagram4 _ ok_]; exact hihl
  have mr := may_report4_spec (B := B) inst s s1 ihl link long1 ihl1
  rw [d1] at mr
  unfold receive.Ip.refuse4
  simp only [hsl, bind_ok, core.slice.index.Slice.index, hs1, mr]
  cases allowed : IpSpec.mayReport4 (conf s.config Q S F H)
      (IpSpec.datagram4 (octets (bytes packet))) (linkCast link) with
  | false =>
    refine ⟨s, by simp, rfl, HandlesStep.refl s, .inl ⟨m, ?_, rel.fits, rel⟩⟩
    exact .done m rel.controls rel.errors
  | true =>
    have cast : (UScalar.cast .U32 pointer).val = pointer.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using small)
    let r : engine.Report B :=
      { ipv6 := false, kind := kind, code := code, pointer := UScalar.cast .U32 pointer,
        invoking := { buf := packet, span := { start := 0#usize, «end» := total } } }
    have hin : HeldIn bytes r.invoking := ⟨by simp [r], by simp only [r]; omega⟩
    have heldv : held bytes r.invoking = IpSpec.datagram4 (octets (bytes packet)) := by
      simp [r, held, octets, IpSpec.datagram4, htotal, List.map_take]
    have long : 16 ≤ (held bytes r.invoking).length := by
      rw [heldv, IpSpec.datagram4, List.length_take]; omega
    have view : reportView bytes r =
        ⟨false, kind.val, code.val, pointer.val, IpSpec.datagram4 (octets (bytes packet))⟩ := by
      simp only [reportView, r, cast, heldv]
    have mid : m.report true
        ⟨false, kind.val, code.val, pointer.val, IpSpec.datagram4 (octets (bytes packet))⟩ =
        { m with errors := [reportView bytes r] } := by
      rw [view]; simp [IpSpec.Machine.report, rel.errors]
    obtain ⟨b, s', run, cfg', hs, cases⟩ :=
      report_spec bytes laws s m rel r rfl hin long
    rw [mid]
    simp only [lift, bind_ok, ↓reduceIte]
    simp only [r] at run
    rw [run]
    refine ⟨s', by simp, cfg', hs, ?_⟩
    cases b
    · obtain ⟨same, enabled, none⟩ := cases
      exact .inr ⟨same, enabled, none⟩
    · exact .inl cases


/-- The step of a datagram whose `Receive4` successor is `mid`, given what
`refuse4` gives: a fitting drain of `mid` with the engine related to it, or
the engine unchanged with `mid` drained by no fitting result
(`Admitted.congested`). The datagram's options are not clean, so it
finishes no reassembly (`Transition.finishFull4` needs `Clean4`). -/
theorem refused_step {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {m mid : IpSpec.Machine}
    {p : List UInt8} {b : IpSpec.LinkCast} (rel : Rel bytes s m)
    (receive : IpSpec.Receive4 (conf s.config Q S F H) m p b mid)
    (unique : ∀ mid', IpSpec.Receive4 (conf s.config Q S F H) m p b mid' → mid' = mid)
    (dirty : ¬ IpSpec.Clean4 p)
    (cfg' : s'.config = s.config) (hs : HandlesStep s s')
    (out : (∃ after, IpSpec.IcmpDrain (conf s.config Q S F H) mid after ∧
        after.Fits (conf s.config Q S F H) ∧ Rel bytes s' after) ∨
      (s' = s ∧ (∃ after, IpSpec.IcmpDrain (conf s.config Q S F H) mid after) ∧
        ¬ ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H) mid after ∧
          after.Fits (conf s.config Q S F H))) :
    LowerStep bytes s m (.packet4 p b) s' := by
  refine ⟨cfg', hs, ?_⟩
  rcases out with ⟨after, drain, fits, rel'⟩ | ⟨rfl, ⟨after, drain⟩, none⟩
  · exact ⟨after, .accept (.packet4 m mid after p b receive drain) fits, rel'⟩
  · refine ⟨m, .congested trivial ⟨after, .packet4 m mid after p b receive drain⟩ ?_, rel⟩
    rintro ⟨after', tr, fits'⟩
    cases tr with
    | packet4 mid' _ _ _ receive' drain' =>
      rw [unique mid' receive'] at drain'
      exact none ⟨after', drain', fits'⟩
    | finishFull4 => exact dirty ‹IpSpec.Clean4 p›

/-- The checks `packet4` makes before its options, on a well-formed
datagram addressed to this host: the header length and Total Length it
reads, its Flags word, and that it goes on to the options. -/
theorem packet4_front {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (packet : B) (link : types.LinkCast)
    (ok_ : IpSpec.WellFormed4 (octets (bytes packet)))
    (addressed : IpSpec.Addressed4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link)) :
    ∃ sl ihl total src dst flags,
      inst.coreconvertAsRefSelfSliceU8Inst.as_ref packet = ok sl ∧ sl.val = bytes packet ∧
      receive.well_formed4 sl = ok (some (ihl, total)) ∧
      ihl.val = FictionetSpec.Ip.v4Ihl (octets (bytes packet)) * 4 ∧
      total.val = FictionetSpec.Ip.v4TotalLength (octets (bytes packet)) ∧
      wire.be32 sl 12#usize = ok src ∧ wire.be32 sl 16#usize = ok dst ∧
      receive.Ip.addressed4 inst s src dst link = ok true ∧ wire.be16 sl 6#usize = ok flags := by
  obtain ⟨sl, hsl, hv⟩ := laws.read packet
  obtain ⟨o, ho, hov⟩ := ok_of_spec (well_formed4_step sl)
  rw [hv] at hov
  cases o with
  | none => exact absurd ok_ hov
  | some l =>
    obtain ⟨ihl, total⟩ := l
    obtain ⟨-, hihl, htotal⟩ := hov
    have long : 20 ≤ sl.val.length := by
      have := ok_.1; rw [← hv, octets_length] at this; exact this
    obtain ⟨src, dst, hsrc, hdst, es, ed⟩ := addresses4 sl long
    rw [hv] at es ed
    obtain ⟨a, ha, hav⟩ := addressed4_spec inst s _ src dst link es ed
    have at_ : a = true := hav.mpr addressed
    obtain ⟨flags, hf, -⟩ := ok_of_spec (be16_val sl 6#usize (by simp))
    exact ⟨sl, ihl, total, src, dst, flags, hsl, hv, ho, hihl, htotal, hsrc, hdst, at_ ▸ ha, hf⟩

/-- RFC 1122 3.2.2.5 (`Receive4.badOption`): a well-formed datagram for this
host whose options have a fault at `k` is not passed on. The engine takes
it and reports a Parameter Problem pointing at `k` when `mayReport4`
allows and the report fits; it reports nothing, and is unchanged, when no
report is allowed or none fits. -/
theorem packet4_badOption {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (packet : B)
    (link : types.LinkCast) (ok_ : IpSpec.WellFormed4 (octets (bytes packet)))
    (addressed : IpSpec.Addressed4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link))
    (k : Nat) (fault : IpSpec.optionsFault4 (octets (bytes packet)) = some k) :
    ∃ s', receive.Ip.packet4 inst s packet link = ok (true, s') ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s' := by
  obtain ⟨sl, ihl, total, src, dst, flags, hsl, hv, hw, hihl, htotal, hsrc, hdst, ha, hf⟩ :=
    packet4_front bytes laws s packet link ok_ addressed
  have ihl60 : ihl.val ≤ 60 := by
    rw [hihl]; have : FictionetSpec.Ip.v4Ihl (octets (bytes packet)) < 16 := by
      unfold FictionetSpec.Ip.v4Ihl; omega
    omega
  have hihl' : ihl.val = FictionetSpec.Ip.v4Ihl (octets sl.val) * 4 := by rw [hv]; exact hihl
  have h20 : 20 ≤ ihl.val := by have := ok_.2.2.1; omega
  have hlen : ihl.val ≤ sl.val.length := by
    have := ok_.2.2.2.1; have := ok_.2.2.2.2.1; rw [hv, ← octets_length]; omega
  have not20 : (ihl != 20#usize) = true := by
    have : ihl.val ≠ 20 := fun e => by
      rw [optionsFault4_ihl20 _ (by omega)] at fault; cases fault
    simpa [u_eq] using this
  obtain ⟨r, hr, hrv⟩ := options_fault4_spec sl ihl hihl' h20 hlen
  rw [hv, fault] at hrv
  cases r with
  | none => cases hrv
  | some ptr =>
    have pv : ptr.val = k := by simpa using hrv
    have small := options_fault4_small sl ihl ihl60 h20 _ hr ptr rfl
    obtain ⟨s', run, cfg', hs, out⟩ := refuse4_spec bytes laws s m rel packet link ok_ ihl total
      hihl htotal 12#u8 0#u8 ptr (by omega)
    refine ⟨s', ?_, ?_⟩
    · unfold receive.Ip.packet4
      have ne20 : ihl.val ≠ 20 := by simpa [u_eq] using not20
      simp [hsl, hw, hsrc, hdst, ha, hf, ne20, hr, run]
    · have receive := IpSpec.Receive4.badOption m _ _ k ok_ addressed fault
      refine refused_step bytes rel receive
        (fun mid' h => receive4_badOption_only ok_ addressed fault h)
        (fun c => by rw [c.1] at fault; cases fault) cfg' hs ?_
      simpa [IpSpec.Machine.drop, IpSpec.problem4, pv] using out

/-- RFC 1122 3.3.5 (`Receive4.sourceRouteFailed`): a well-formed datagram
for this host with sound options and an unfinished source route is not
passed on. The engine takes it and reports Destination Unreachable, Source
Route Failed (code 5), when `mayReport4` allows and the report fits; it
reports nothing, and is unchanged, when no report is allowed or none
fits. -/
theorem packet4_routeFailed {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (packet : B)
    (link : types.LinkCast) (ok_ : IpSpec.WellFormed4 (octets (bytes packet)))
    (addressed : IpSpec.Addressed4 (conf s.config Q S F H) (octets (bytes packet)) (linkCast link))
    (sound : IpSpec.optionsFault4 (octets (bytes packet)) = none)
    (open_ : IpSpec.routeOpen4 (octets (bytes packet)) = true) :
    ∃ s', receive.Ip.packet4 inst s packet link = ok (true, s') ∧
      LowerStep bytes s m (.packet4 (octets (bytes packet)) (linkCast link)) s' := by
  obtain ⟨sl, ihl, total, src, dst, flags, hsl, hv, hw, hihl, htotal, hsrc, hdst, ha, hf⟩ :=
    packet4_front bytes laws s packet link ok_ addressed
  have hihl' : ihl.val = FictionetSpec.Ip.v4Ihl (octets sl.val) * 4 := by rw [hv]; exact hihl
  have h20 : 20 ≤ ihl.val := by have := ok_.2.2.1; omega
  have hlen : ihl.val ≤ sl.val.length := by
    have := ok_.2.2.2.1; have := ok_.2.2.2.2.1; rw [hv, ← octets_length]; omega
  -- A header with no options has no source route.
  have not20 : (ihl != 20#usize) = true := by
    have : ihl.val ≠ 20 := fun e => by
      have none : IpSpec.routeOpen4 (octets (bytes packet)) = false := by
        unfold IpSpec.routeOpen4 IpSpec.header4
        rw [show FictionetSpec.Ip.v4Ihl (octets (bytes packet)) * 4 = 20 by omega]
        simp [FictionetSpec.Ip.frameIpv4Options, FictionetSpec.Ip.interpretAll]
      rw [none] at open_; cases open_
    simpa [u_eq] using this
  obtain ⟨r, hr, hrv⟩ := options_fault4_spec sl ihl hihl' h20 hlen
  rw [hv, sound] at hrv
  have rnone : r = none := by cases r <;> simp_all
  have ro := route_open4_spec sl ihl hihl' h20 hlen (by rw [hv]; exact sound)
  rw [hv, open_] at ro
  obtain ⟨s', run, cfg', hs, out⟩ := refuse4_spec bytes laws s m rel packet link ok_ ihl total
    hihl htotal 3#u8 5#u8 0#usize (by simp)
  refine ⟨s', ?_, ?_⟩
  · unfold receive.Ip.packet4
    have ne20 : ihl.val ≠ 20 := by simpa [u_eq] using not20
    simp [hsl, hw, hsrc, hdst, ha, hf, ne20, hr, rnone, ro, run]
  · have receive := IpSpec.Receive4.sourceRouteFailed m _ _ ok_ addressed sound open_
    refine refused_step bytes rel receive
      (fun mid' h => receive4_routeFailed_only ok_ addressed sound open_ h)
      (fun c => by rw [c.2] at open_; cases open_) cfg' hs ?_
    simpa [IpSpec.Machine.drop, IpSpec.routeFailed4] using out
end Arms
end IpRust

#print axioms IpRust.options_fault4_small
#print axioms IpRust.optionsFault4_ihl20
#print axioms IpRust.receive4_badOption_only
#print axioms IpRust.receive4_routeFailed_only
#print axioms IpRust.refuse4_spec
#print axioms IpRust.refused_step
#print axioms IpRust.packet4_badOption
#print axioms IpRust.packet4_routeFailed
