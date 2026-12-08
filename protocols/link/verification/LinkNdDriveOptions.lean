import LinkNdDriveFound
import LinkNdDriveHeader

/-! # The options and the end of a received ND message, as a caller drives it

From the state after the fixed part (`Between`, at any position between
options), the rest of a message, fed as `LinkNdDrive.received` feeds it,
gives one event for each option the message delivers and then `End`, or a
refusal. `options_phase` proves it does what `LinkNdModel.optModel` and
the checksum say: the events are the options `optModel` delivers, in
order, each meaning what `Link.Nd.interpret` reads, and `End` comes
exactly when the checksum is valid (`Link.Nd.checksumValid`); a refusal
comes exactly when `optModel` refuses or the checksum is not valid. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning LinkNdRun

namespace LinkNdDriveOptions

/-- `optModel` on a message's octets from an option's first two. -/
theorem optModel_cons2 (rx : Link.Nd.Receiver) (k : Link.Nd.Kind) (src : Link.Nd.Ip6)
    (t u : U8) (rest : List U8) :
    LinkNdModel.optModel rx k src ((t :: u :: rest).map Link.ofWire) =
      if LinkNdModel.slla k src t.val then none
      else if u.val = 0 then none
      else if 8 * u.val - 2 > rest.length then none
      else if (k.usesWithNonce true).contains t.val && Link.Nd.unusableOnEthernet (Link.Nd.interpret
          ⟨t.val, u.val, (rest.map Link.ofWire).take (8 * u.val - 2)⟩) then none
      else match LinkNdModel.optModel rx k src ((rest.map Link.ofWire).drop (8 * u.val - 2)) with
        | none => none
        | some tail => some
            (if (k.usesWithNonce true).contains t.val && !Link.Nd.mustIgnoreConfigured rx (Link.Nd.interpret
                ⟨t.val, u.val, (rest.map Link.ofWire).take (8 * u.val - 2)⟩)
              then Link.Nd.interpret ⟨t.val, u.val, (rest.map Link.ofWire).take (8 * u.val - 2)⟩ :: tail
              else tail) := by
  rw [LinkNdModel.optModel.eq_def]
  simp only [List.map_cons, LinkNdDriveFound.ofWire_toNat, List.length_map]
  rfl

theorem optModel_nil (rx : Link.Nd.Receiver) (k : Link.Nd.Kind) (src : Link.Nd.Ip6) :
    LinkNdModel.optModel rx k src [] = some [] := by
  rw [LinkNdModel.optModel.eq_def]

theorem optModel_one (rx : Link.Nd.Receiver) (k : Link.Nd.Kind) (src : Link.Nd.Ip6) (x : UInt8) :
    LinkNdModel.optModel rx k src [x] = none := by
  rw [LinkNdModel.optModel.eq_def]

section

variable {R : Type} (inst : ndp.ReceiverView R)

/-- What the state between two options holds, at position `pos`. -/
structure Between (env : ndp.Envelope) (rcv : R) (icmp : List U8) (H : ndp.Header) (pos : Nat)
    (s : ndp.Message R) : Prop where
  envelope : s.envelope = env
  receiver : s.receiver = some rcv
  sending : s.sending = false
  done : s.done = false
  out : s.out = none
  header_done : s.header_done = true
  have0 : s.option_have = 0#usize
  header : s.header = H
  total : s.total.val = pos
  sum : Holds s.sum (LinkNdChecksum.pseudoStart env ++ icmp.take pos)

/-- What the rest of a message, from a state between options, gives: the
events the options make and `End`, or a refusal, against `optModel` on
the octets left and the checksum. -/
def Outcome (rx : Link.Nd.Receiver) (ip : Link.Nd.IpFields) (icmp : List U8) (H : ndp.Header)
    (evs : List ndp.Event) (rem : List U8) : Except ndp.Error (List ndp.Event) → Prop
  | .ok evs' => ∃ os : List ndp.NdOption, evs' = evs ++ os.map .Option ++ [.End] ∧
      LinkNdModel.optModel rx (LinkNdOptions.headerKind H) ip.src (rem.map Link.ofWire) =
        some (os.map (LinkNdOptionRead.meaning icmp)) ∧
      Link.Nd.checksumValid ip (icmp.map Link.ofWire) = true ∧
      ∀ o ∈ os, LinkNdOptionRead.UnknownSpansOk icmp o
  | .error _ =>
      LinkNdModel.optModel rx (LinkNdOptions.headerKind H) ip.src (rem.map Link.ofWire) = none ∨
        Link.Nd.checksumValid ip (icmp.map Link.ofWire) = false

/-- A refusal at an octet of the rest: the model refuses, by `hm`. -/
theorem refused_at (rx : Link.Nd.Receiver) (ip : Link.Nd.IpFields) (icmp : List U8)
    (H : ndp.Header) (evs evs1 : List ndp.Event) (s v t : ndp.Message R) (pre : List U8) (b : U8)
    (post : List U8) (e : ndp.Error)
    (hpre : pre.foldl (LinkNdDrive.step inst) (ok (.ok (evs, s))) = ok (.ok (evs1, v)))
    (hb : mbyte inst v b = ok t) (hout : t.out = some (.Err e))
    (hm : LinkNdModel.optModel rx (LinkNdOptions.headerKind H) ip.src
      ((pre ++ b :: post).map Link.ofWire) = none) :
    ∃ r, (do let a ← (pre ++ b :: post).foldl (LinkNdDrive.step inst) (ok (.ok (evs, s)))
             LinkNdDrive.close inst a) = ok r ∧ Outcome rx ip icmp H evs (pre ++ b :: post) r := by
  refine ⟨.error e, ?_, Or.inl hm⟩
  rw [LinkNdDrive.fold_append, hpre, List.foldl_cons,
    LinkNdDrive.step_refuse inst evs1 v t b e hb hout, LinkNdDrive.fold_error, bind_ok]
  rfl

/-- A whole message's end, between options: the checksum decides. -/
theorem end_phase (rx : Link.Nd.Receiver) (ip : Link.Nd.IpFields) (env : ndp.Envelope) (rcv : R)
    (icmp : List U8) (H : ndp.Header) (s : ndp.Message R) (evs : List ndp.Event)
    (hsource : beBytes 16 env.source.val = ip.src.toList.map Link.toWire)
    (hdestination : beBytes 16 (LinkNdChecksum.destination env).val =
      ip.pseudoDestination.toList.map Link.toWire)
    (hb : Between env rcv icmp H icmp.length s) :
    ∃ r, (do let a ← ([] : List U8).foldl (LinkNdDrive.step inst) (ok (.ok (evs, s)))
             LinkNdDrive.close inst a) = ok r ∧ Outcome rx ip icmp H evs [] r := by
  have hstate : Holds s.sum (LinkNdChecksum.pseudoStart env ++ icmp) := by
    simpa using hb.sum
  obtain ⟨value, hv, hiff⟩ := LinkNdChecksum.checksum_valid_refines env ip s.sum s.total icmp
    hsource hdestination hstate hb.total
  simp only [List.foldl_nil, bind_ok]
  rw [LinkNdDrive.close_sum inst evs s hb.done hb.header_done hb.have0 hb.sending hb.out value hv]
  by_cases hz : value = 0#u16
  · refine ⟨_, rfl, ?_⟩
    simp only [hz, ↓reduceIte, Outcome]
    exact ⟨[], by simp, by simp [optModel_nil], hiff.mp hz, fun _ h => by cases h⟩
  · refine ⟨_, rfl, ?_⟩
    simp only [hz, ↓reduceIte, Outcome]
    right
    cases hc : Link.Nd.checksumValid ip (icmp.map Link.ofWire)
    · rfl
    · exact absurd (hiff.mpr hc) hz

/-- After an option the message takes, the rest decides: the outcome of
the rest, with the option's events in front, is the outcome of the whole,
when the model reads the option as delivering `os0` (`hmodel`, `hnone`). -/
theorem after_option (rx : Link.Nd.Receiver) (ip : Link.Nd.IpFields) (icmp : List U8)
    (H : ndp.Header) (evs : List ndp.Event) (os0 : List ndp.NdOption) (pre rem' : List U8)
    (s w : ndp.Message R)
    (hfold : pre.foldl (LinkNdDrive.step inst) (ok (.ok (evs, s))) =
      ok (.ok (evs ++ os0.map .Option, w)))
    (r' : Except ndp.Error (List ndp.Event))
    (hr' : (do let a ← rem'.foldl (LinkNdDrive.step inst) (ok (.ok (evs ++ os0.map .Option, w)))
               LinkNdDrive.close inst a) = ok r')
    (hout : Outcome rx ip icmp H (evs ++ os0.map .Option) rem' r')
    (hmodel : ∀ tail, LinkNdModel.optModel rx (LinkNdOptions.headerKind H) ip.src
        (rem'.map Link.ofWire) = some tail →
      LinkNdModel.optModel rx (LinkNdOptions.headerKind H) ip.src ((pre ++ rem').map Link.ofWire) =
        some (os0.map (LinkNdOptionRead.meaning icmp) ++ tail))
    (hnone : LinkNdModel.optModel rx (LinkNdOptions.headerKind H) ip.src
        (rem'.map Link.ofWire) = none →
      LinkNdModel.optModel rx (LinkNdOptions.headerKind H) ip.src ((pre ++ rem').map Link.ofWire) =
        none)
    (hsp0 : ∀ o ∈ os0, LinkNdOptionRead.UnknownSpansOk icmp o) :
    ∃ r, (do let a ← (pre ++ rem').foldl (LinkNdDrive.step inst) (ok (.ok (evs, s)))
             LinkNdDrive.close inst a) = ok r ∧ Outcome rx ip icmp H evs (pre ++ rem') r := by
  refine ⟨r', by rw [LinkNdDrive.fold_append, hfold]; exact hr', ?_⟩
  cases r' with
  | ok evs' =>
    obtain ⟨os, he, hm, hc, hsp⟩ := hout
    exact ⟨os0 ++ os, by rw [he]; simp, by rw [hmodel _ hm]; simp, hc, fun o ho =>
      (List.mem_append.mp ho).elim (hsp0 o) (hsp o)⟩
  | error e =>
    rcases hout with hm | hc
    · exact Or.inl (hnone hm)
    · exact Or.inr hc

theorem drop_rest (icmp rest : List U8) (pos : Nat) (t u : U8) (n : Nat)
    (hdrop : icmp.drop pos = t :: u :: rest) :
    icmp.drop (pos + (2 + n)) = rest.drop n := by
  rw [← List.drop_drop, hdrop]
  simp

theorem take_rest (icmp rest : List U8) (pos : Nat) (t u : U8) (n : Nat)
    (hdrop : icmp.drop pos = t :: u :: rest) :
    icmp.take (pos + (2 + n)) = icmp.take pos ++ t :: u :: rest.take n := by
  rw [List.take_add, hdrop]
  simp

/-- One option and the rest of the message after it, from the state
between options at `pos`, given the outcome of every shorter rest. -/
theorem option_step (rx : Link.Nd.Receiver) (rcv : R)
    (hans : LinkNdOptionRead.Answers inst rcv rx) (env : ndp.Envelope) (ip : Link.Nd.IpFields)
    (hsrc : ip.src = LinkWire.ip6 env.source.val) (icmp : List U8) (hlen : icmp.length ≤ MAX)
    (H : ndp.Header) (t u : U8) (rest : List U8) (pos : Nat) (s : ndp.Message R)
    (evs : List ndp.Event) (hdrop : icmp.drop pos = t :: u :: rest)
    (hrl : pos + (rest.length + 2) = icmp.length) (hb : Between env rcv icmp H pos s)
    (ih : ∀ (rem' : List U8) (pos' : Nat) (s' : ndp.Message R) (evs' : List ndp.Event),
      rem'.length < rest.length + 2 → icmp.drop pos' = rem' → pos' ≤ icmp.length →
      Between env rcv icmp H pos' s' →
      ∃ r, (do let a ← rem'.foldl (LinkNdDrive.step inst) (ok (.ok (evs', s')))
               LinkNdDrive.close inst a) = ok r ∧ Outcome rx ip icmp H evs' rem' r) :
    ∃ r, (do let a ← (t :: u :: rest).foldl (LinkNdDrive.step inst) (ok (.ok (evs, s)))
             LinkNdDrive.close inst a) = ok r ∧ Outcome rx ip icmp H evs (t :: u :: rest) r := by
  have hroom : s.total.val < MAX := by rw [hb.total]; omega
  have hsl := LinkNdDriveFound.slla_iff H env.source t
  rw [LinkNdDriveFound.ofWire_toNat, ← hsrc] at hsl
  have hst := LinkNdOptionRead.option_started_spec s.envelope.source s.header t
  rw [hb.envelope, hb.header] at hst
  have hm2 := optModel_cons2 rx (LinkNdOptions.headerKind H) ip.src t u rest
  by_cases hc : t.val = 1 ∧ env.source = 0#u128 ∧ LinkNdOptionRead.solicits H = true
  · -- a Source Link-Layer option the message may not carry
    have hst' : ndp.option_started s.envelope.source s.header t = ok (.Err .SourceLinkLayer) := by
      rw [hb.envelope, hb.header, hst]; simp [hc]
    obtain ⟨t1, hb1, hout1⟩ := LinkNdDriveBytes.byte_kind_err inst s t .SourceLinkLayer hb.done
      hb.out hb.header_done hb.have0 hroom hst'
    have := refused_at inst rx ip icmp H evs evs s s t1 [] t (u :: rest) .SourceLinkLayer rfl hb1
      hout1 (by simp only [List.nil_append]; rw [hm2]; simp [hsl.mpr hc])
    simpa using this
  have hslf : LinkNdModel.slla (LinkNdOptions.headerKind H) ip.src t.val = false := by
    cases h : LinkNdModel.slla (LinkNdOptions.headerKind H) ip.src t.val
    · rfl
    · exact absurd (hsl.mp h) hc
  have hst' : ndp.option_started s.envelope.source s.header t =
      ok (.Ok (LinkNdOptionRead.startedOf t)) := by
    rw [hb.envelope, hb.header, hst]; simp [hc]
  obtain ⟨t1, ht1, hk⟩ := LinkNdRun.byte_kind inst s t _ hb.done hb.out hb.header_done hb.have0
    hroom hst'
  set a1 := LinkNdRun.afterKind s t t1 (LinkNdOptionRead.startedOf t) with ha1
  have hstep1 := LinkNdDrive.step_quiet inst evs s a1 t hk (by simp [ha1, afterKind, counted, hb.done])
    (by simp [ha1, afterKind, counted, hb.out])
  obtain ⟨rz, hrz⟩ := LinkNdRun.option_sized_total false s.header (LinkNdOptionRead.startedOf t)
    s.total t u
  have hrz1 : ndp.option_sized a1.sending a1.header a1.option a1.option_start t u = ok rz := by
    simpa [ha1, afterKind, counted, hb.sending] using hrz
  have ht1' : a1.total.val = pos + 1 := by simp [ha1, afterKind, counted]; rw [ht1, hb.total]
  have hmax : MAX ≤ Usize.max := LinkNdOptionRead.usize_large
  rcases rz with ⟨sized, size⟩ | e
  swap
  · -- the length octet is refused
    obtain ⟨t2, hb2, hout2⟩ := LinkNdDriveBytes.byte_length_err inst a1 u t e
      (by simp [ha1, afterKind, counted, hb.done]) (by simp [ha1, afterKind, counted, hb.out])
      (by simp [ha1, afterKind, counted, hb.header_done]) rfl rfl (by rw [ht1']; omega) hrz1
    have := refused_at inst rx ip icmp H evs evs s a1 t2 [t] u rest e
      (by simp only [List.foldl_cons, List.foldl_nil, hstep1]) hb2 hout2 ?_
    · simpa using this
    simp only [List.singleton_append]
    rw [hm2]
    simp only [hslf, Bool.false_eq_true, ↓reduceIte]
    by_cases hu0 : u.val = 0
    · simp [hu0]
    by_cases htr : 8 * u.val - 2 > rest.length
    · simp [hu0, htr]
    obtain ⟨r, hr', h0, h1, h2, h3⟩ := LinkNdOptionRead.option_sized_spec s.header
      (LinkNdOptionRead.startedOf t) s.total t u (by rw [hb.total]; omega)
    rw [hrz] at hr'
    simp only [ok.injEq] at hr'
    subst hr'
    have hlf : ¬ LinkNdFacts.LengthForm t.val u.val := by
      intro hlf
      obtain ⟨_, _, he, -⟩ := h2 hu0 hlf
      cases he
    have huse : ((LinkNdOptions.headerKind s.header).usesWithNonce true).contains t.val = true := by
      cases hc' : ((LinkNdOptions.headerKind s.header).usesWithNonce true).contains t.val
      · obtain ⟨_, _, he, -⟩ := h3 hu0 hlf hc'
        cases he
      · rfl
    rw [hb.header] at huse
    have hun := LinkNdFacts.incompatible_length_unusable
      ⟨t.val, u.val, (rest.map Link.ofWire).take (8 * u.val - 2)⟩ (by simp; omega)
      (by simp; omega) hlf
    have huse' : t.val ∈ (LinkNdOptions.headerKind H).usesWithNonce true := by simpa using huse
    simp [hu0, htr, huse', hun]
  -- the length octet is taken: an option of `8 * Length` octets
  obtain ⟨hsize, hu0⟩ := LinkNdOptionRead.option_sized_size s.header _ s.total t u sized size hrz
  obtain ⟨f0, hbody⟩ := LinkNdRun.body_spec sized
  obtain ⟨t2, ht2, hu⟩ := LinkNdRun.byte_length inst a1 u t sized size f0
    (by simp [ha1, afterKind, counted, hb.done]) (by simp [ha1, afterKind, counted, hb.out])
    (by simp [ha1, afterKind, counted, hb.header_done]) rfl rfl (by rw [ht1']; omega) hrz1
    (by omega) hbody
  set a2 := LinkNdRun.afterLength a1 u t2 sized size f0 with ha2
  have hstep2 := LinkNdDrive.step_quiet inst evs a1 a2 u hu
    (by simp [ha2, afterLength, ha1, afterKind, counted, hb.done])
    (by simp [ha2, afterLength, ha1, afterKind, counted, hb.out])
  have hfold2 : (t :: u :: rest).foldl (LinkNdDrive.step inst) (ok (.ok (evs, s))) =
      rest.foldl (LinkNdDrive.step inst) (ok (.ok (evs, a2))) := by
    simp only [List.foldl_cons, hstep1, hstep2]
  have ht2' : a2.total.val = pos + 2 := by
    simp only [ha2, afterLength, counted]; rw [ht2, ht1']
  by_cases htr : 8 * u.val - 2 > rest.length
  · -- the input cuts the option short
    obtain ⟨a, hfa, ha⟩ := LinkNdDriveBytes.fold_trunc inst rest evs a2
      (by simp [ha2, afterLength, ha1, afterKind, counted, hb.done])
      (by simp [ha2, afterLength, ha1, afterKind, counted, hb.out])
      (by simp [ha2, afterLength, ha1, afterKind, counted, hb.header_done])
      (by simp [ha2, afterLength]) (by simp [ha2, afterLength]; omega) (by rw [ht2']; omega)
      (by simpa [ha2, afterLength] using LinkNdDriveBytes.fields_body_ok sized f0 hbody)
    have hm : LinkNdModel.optModel rx (LinkNdOptions.headerKind H) ip.src
        ((t :: u :: rest).map Link.ofWire) = none := by
      rw [hm2]; simp [hslf, hu0, htr]
    rw [hfold2, hfa, bind_ok]
    cases a with
    | error e => exact ⟨.error e, rfl, Or.inl hm⟩
    | ok p =>
      obtain ⟨evs1, w⟩ := p
      exact ⟨.error .Cut, LinkNdDrive.close_cut inst evs1 w ha.1 (Or.inr ha.2), Or.inl hm⟩
  -- the whole option is there
  have hnt : 8 * u.val - 2 ≤ rest.length := by omega
  have hfit : s.total.val + 8 * u.val ≤ Usize.max := by rw [hb.total]; omega
  obtain ⟨r0, hr0, h0, h1, h2, h3⟩ := LinkNdOptionRead.option_sized_spec s.header
    (LinkNdOptionRead.startedOf t) s.total t u hfit
  rw [hrz] at hr0
  simp only [ok.injEq] at hr0
  subst hr0
  have hL6 : 6 ≤ 8 * u.val - 2 := by omega
  generalize hLdef : 8 * u.val - 2 = L at *
  generalize hbody_def : rest.take L = body
  have hbl : body.length = L := by rw [← hbody_def]; simp; omega
  have hne : body ≠ [] := by intro h; rw [h] at hbl; simp at hbl; omega
  obtain ⟨init, last, hil⟩ : ∃ init last, body = init ++ [last] :=
    ⟨body.dropLast, body.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hinitlen : init.length + 1 = L := by rw [← hbl, hil]; simp
  have hsplit : t :: u :: rest = (t :: u :: init ++ [last]) ++ rest.drop L := by
    conv_lhs => rw [← List.take_append_drop L rest, hbody_def, hil]
    simp
  have hdrop' : icmp.drop (pos + 8 * u.val) = rest.drop L := by
    rw [show pos + 8 * u.val = pos + (2 + L) by omega]; exact drop_rest icmp rest pos t u L hdrop
  have htake' : icmp.take (pos + 8 * u.val) = icmp.take pos ++ t :: u :: body := by
    rw [show pos + 8 * u.val = pos + (2 + L) by omega, take_rest icmp rest pos t u L hdrop,
      hbody_def]
  have hbodymap : body.map Link.ofWire = (rest.map Link.ofWire).take L := by
    rw [← hbody_def, List.map_take]
  -- what the rest of the message gives once the option's octets are taken
  have key : ∀ (found : ndp.NdOption) (fl : Usize)
      (res : core.result.Result (ndp.NdOption × Bool) ndp.Error),
      ndp.option_fixed.fixed_len sized = ok fl → fl.val ≤ L →
      (∀ fields : Slice U8, fields.val = body.take fl.val →
        ndp.option_fixed.whole sized fields false = ok (some (.Ok found))) →
      ndp.delivered inst (some rcv) H found = ok res →
      (match res with
        | .Err _ => (((LinkNdOptions.headerKind H).usesWithNonce true).contains t.val &&
            Link.Nd.unusableOnEthernet (Link.Nd.interpret ⟨t.val, u.val, body.map Link.ofWire⟩)) = true
        | .Ok (o2, d) => (((LinkNdOptions.headerKind H).usesWithNonce true).contains t.val &&
            Link.Nd.unusableOnEthernet (Link.Nd.interpret ⟨t.val, u.val, body.map Link.ofWire⟩)) = false ∧
          d = (((LinkNdOptions.headerKind H).usesWithNonce true).contains t.val &&
            !Link.Nd.mustIgnoreConfigured rx (Link.Nd.interpret ⟨t.val, u.val, body.map Link.ofWire⟩)) ∧
          (d = true → LinkNdOptionRead.meaning icmp o2 =
            Link.Nd.interpret ⟨t.val, u.val, body.map Link.ofWire⟩) ∧
          (d = true → LinkNdOptionRead.UnknownSpansOk icmp o2)) →
      ∃ r, (do let a ← (t :: u :: rest).foldl (LinkNdDrive.step inst) (ok (.ok (evs, s)))
               LinkNdDrive.close inst a) = ok r ∧ Outcome rx ip icmp H evs (t :: u :: rest) r := by
    intro found fl res hfl hfle hwhole hdel hres
    have hfl30 : fl.val ≤ 30 := by
      obtain ⟨fl', hfl', h30, -⟩ := LinkNdRun.fixed_len_spec sized
      rw [hfl] at hfl'; simp only [ok.injEq] at hfl'; subst hfl'; exact h30
    let fields : Slice U8 := Slice.from (body.take fl.val) (by
      have := LinkNdOptionRead.usize_large; simp; omega)
    have hfv : fields.val = body.take fl.val := Slice.from_val _ _
    obtain ⟨v, r, f2, hfeed, hvd, hvo, hvh, hv2, hvlast, hvtot, hvrcv, hvhdr, hvsnd, hvenv, hvsum,
        hF, hr⟩ :=
      LinkNdDriveBytes.feed_upto_last inst s t u last init (LinkNdOptionRead.startedOf t) sized
        found size fl fields hb.done hb.out hb.header_done hb.have0 (by rw [hb.total]; omega) hst'
        (by rw [hb.sending]; exact hrz) (by omega) (by omega) hfl (by omega)
        (by rw [hfv, hil]) (by rw [hb.sending]; exact hwhole fields hfv)
    have hfold_pre := LinkNdDrive.fold_feed inst (t :: u :: init) evs s v hfeed hvd hvo
    have hd' : ndp.delivered inst v.receiver v.header (r.getD v.option) = ok res := by
      rw [hvrcv, hb.receiver, hvhdr, hb.header, hr]; exact hdel
    have hvroom : v.total.val < MAX := by rw [hvtot, hb.total]; omega
    have hmodel_eq := hm2
    rw [hsplit] at hmodel_eq
    rw [hsplit]
    rw [← hbodymap] at hmodel_eq
    cases res with
    | Err e =>
      obtain ⟨t4, hb4, hout4⟩ := LinkNdDriveBytes.byte_body_last_err inst v last r f2 e hvd hvo hvh
        hv2 hvlast hvroom hF hd'
      have := refused_at inst rx ip icmp H evs evs s v t4 (t :: u :: init) last (rest.drop L) e
        hfold_pre hb4 hout4 (by
          rw [show (t :: u :: init) ++ last :: rest.drop L =
            (t :: u :: init ++ [last]) ++ rest.drop L by simp, hmodel_eq]
          simp only [hslf, Bool.false_eq_true, ↓reduceIte, hu0, show ¬ (L > rest.length) by omega]
          simp only at hres
          rw [hres]
          rfl)
      simpa using this
    | Ok p =>
      obtain ⟨o2, d⟩ := p
      obtain ⟨h4, hdd, hmean, hsp2⟩ := hres
      obtain ⟨t4, ht4, hb4⟩ := LinkNdRun.byte_body_last inst v last r f2 o2 d hvd hvo hvh hv2
        hvlast hvroom hF hd'
      set w := ({ (LinkNdRun.counted v last t4) with
        option := o2, option_have := 0#usize, option_fields := .Ignore,
        out := if d then some (.Ok (.More (.Option o2))) else v.out } : ndp.Message R) with hw
      have hbw : Between env rcv icmp H (pos + 8 * u.val) { w with out := none } := by
        refine ⟨?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, ?_, ?_⟩
        · simp [hw, counted, hvenv, hb.envelope]
        · simp [hw, counted, hvrcv, hb.receiver]
        · simp [hw, counted, hvsnd, hb.sending]
        · simp [hw, counted, hvd]
        · simp [hw, counted, hvh]
        · simp [hw, counted, hvhdr, hb.header]
        · simp only [hw, counted]; rw [ht4, hvtot, hb.total]; omega
        · simp only [hw, counted]
          rw [htake', hvsum]
          have := holds_foldl (t :: u :: init ++ [last]) s.sum _ hb.sum
          rw [List.foldl_append] at this
          simpa [hil] using this
      have hfold_all : (t :: u :: init ++ [last]).foldl (LinkNdDrive.step inst) (ok (.ok (evs, s))) =
          ok (.ok (evs ++ (if d then [o2] else []).map .Option, { w with out := none })) := by
        rw [LinkNdDrive.fold_append, hfold_pre, List.foldl_cons, List.foldl_nil]
        cases d
        · have := LinkNdDrive.step_quiet inst evs v w last hb4 (by simp [hw, counted, hvd])
            (by simp [hw, counted, hvo])
          rw [this]
          have hwo : { w with out := none } = w := by simp [hw, hvo]
          rw [hwo]
          simp
        · have := LinkNdDrive.step_more inst evs v w last (.Option o2) hb4 (by simp [hw])
          rw [this]
          simp
      obtain ⟨r', hr', hout'⟩ := ih (rest.drop L) (pos + 8 * u.val) { w with out := none }
        (evs ++ (if d then [o2] else []).map .Option) (by simp; omega) hdrop' (by omega) hbw
      refine after_option inst rx ip icmp H evs (if d then [o2] else []) _ (rest.drop L) s _
        hfold_all r' hr' hout' ?_ ?_ ?_
      · intro tail htail
        rw [hmodel_eq]
        simp only [hslf, Bool.false_eq_true, ↓reduceIte, hu0, show ¬ (L > rest.length) by omega,
          h4]
        rw [← List.map_drop, htail]
        cases d
        · rw [← hdd]; simp
        · rw [← hdd]; simp [hmean rfl]
      · intro hnone
        rw [hmodel_eq]
        simp only [hslf, Bool.false_eq_true, ↓reduceIte, hu0, show ¬ (L > rest.length) by omega,
          h4]
        rw [← List.map_drop, hnone]
      · intro o ho
        cases d
        · simp at ho
        · simp only [↓reduceIte, List.mem_singleton] at ho
          subst ho
          exact hsp2 rfl
  by_cases hlf : LinkNdFacts.LengthForm t.val u.val
  · -- a Length the type's format allows
    obtain ⟨sized', size', he, -, hsp⟩ := h2 hu0 hlf
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨fl, found, hfl, hfle, hwhole, hfound⟩ := LinkNdDriveFound.found_lf icmp s.total t u
      rest (by rw [hb.total]; exact hdrop) sized size hsize hu0 (by omega) hlf hsp
    rw [hLdef] at hfle
    rw [hLdef, hbody_def] at hwhole
    rw [hLdef, hbody_def] at hfound
    obtain ⟨res, hres, hiff, hok⟩ := LinkNdOptionRead.option_delivered inst rcv rx hans H t u body
      icmp found (by rw [hbl]; omega) hlf hfound
    apply key found fl res hfl hfle hwhole hres
    cases res with
    | Err e =>
      obtain ⟨ha, hb'⟩ := hiff.mp ⟨e, rfl⟩
      rw [ha, hb']
      rfl
    | Ok p =>
      obtain ⟨o2, d⟩ := p
      obtain ⟨hd1, hd2, hd3⟩ := hok o2 d rfl
      refine ⟨?_, hd1, hd2, fun _ => hd3⟩
      cases hx : (((LinkNdOptions.headerKind H).usesWithNonce true).contains t.val &&
          Link.Nd.unusableOnEthernet (Link.Nd.interpret ⟨t.val, u.val, body.map Link.ofWire⟩))
      · rfl
      · simp only [Bool.and_eq_true] at hx
        obtain ⟨e, he⟩ := hiff.mpr hx
        cases he
  · -- a Length the type's format does not allow, of a type the message does not use
    have huse : ((LinkNdOptions.headerKind s.header).usesWithNonce true).contains t.val = false := by
      cases hc' : ((LinkNdOptions.headerKind s.header).usesWithNonce true).contains t.val
      · rfl
      · exact absurd (h1 hu0 hlf hc') (by simp)
    obtain ⟨sized', size', he, -, hsp⟩ := h3 hu0 hlf huse
    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨sp, rfl, hfl0, hwh⟩ := LinkNdDriveFound.found_unknown s.total t sized size hsp
    rw [hb.header] at huse
    apply key (.Unknown t sp) 0#usize (.Ok (.Unknown t sp, false)) hfl0 (by simp)
      (fun fields _ => hwh fields)
      (LinkNdDriveFound.delivered_unknown inst rcv rx hans H icmp t sp huse)
    have hn : t.val ∉ (LinkNdOptions.headerKind H).usesWithNonce true := by simpa using huse
    simp [hn]

/-- The rest of a message from any state between options, by induction
on the octets left. -/
theorem options_phase (rx : Link.Nd.Receiver) (rcv : R)
    (hans : LinkNdOptionRead.Answers inst rcv rx) (env : ndp.Envelope) (ip : Link.Nd.IpFields)
    (hsrc : ip.src = LinkWire.ip6 env.source.val)
    (hsource : beBytes 16 env.source.val = ip.src.toList.map Link.toWire)
    (hdestination : beBytes 16 (LinkNdChecksum.destination env).val =
      ip.pseudoDestination.toList.map Link.toWire)
    (icmp : List U8) (hlen : icmp.length ≤ MAX) (H : ndp.Header) :
    ∀ (n : Nat) (rem : List U8) (pos : Nat) (s : ndp.Message R) (evs : List ndp.Event),
      rem.length = n → icmp.drop pos = rem → pos ≤ icmp.length → Between env rcv icmp H pos s →
      ∃ r, (do let a ← rem.foldl (LinkNdDrive.step inst) (ok (.ok (evs, s)))
               LinkNdDrive.close inst a) = ok r ∧ Outcome rx ip icmp H evs rem r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro rem pos s evs hn hdrop hpos hb
  have hrl : pos + rem.length = icmp.length := by rw [← hdrop, List.length_drop]; omega
  match rem, hn, hdrop, hrl with
  | [], _, _, hrl =>
    have hp : pos = icmp.length := by simpa using hrl
    subst hp
    exact end_phase inst rx ip env rcv icmp H s evs hsource hdestination hb
  | [t], _, hdrop, hrl =>
    have hroom : s.total.val < MAX := by rw [hb.total]; simp at hrl; omega
    have hst := LinkNdOptionRead.option_started_spec s.envelope.source s.header t
    have hm : LinkNdModel.optModel rx (LinkNdOptions.headerKind H) ip.src ([t].map Link.ofWire) =
        none := by simp [optModel_one]
    by_cases hc : t.val = 1 ∧ s.envelope.source = 0#u128 ∧ LinkNdOptionRead.solicits s.header = true
    · obtain ⟨t1, hb1, hout1⟩ := LinkNdDriveBytes.byte_kind_err inst s t .SourceLinkLayer hb.done
        hb.out hb.header_done hb.have0 hroom (by rw [hst]; simp [hc])
      refine ⟨.error .SourceLinkLayer, ?_, Or.inl hm⟩
      simp only [List.foldl_cons, List.foldl_nil,
        LinkNdDrive.step_refuse inst evs s t1 t _ hb1 hout1, bind_ok]
      rfl
    · obtain ⟨t1, -, hk⟩ := LinkNdRun.byte_kind inst s t (LinkNdOptionRead.startedOf t) hb.done
        hb.out hb.header_done hb.have0 hroom (by rw [hst]; simp [hc])
      have hstep := LinkNdDrive.step_quiet inst evs s _ t hk
        (by simp [afterKind, counted, hb.done]) (by simp [afterKind, counted, hb.out])
      refine ⟨.error .Cut, ?_, Or.inl hm⟩
      simp only [List.foldl_cons, List.foldl_nil, hstep, bind_ok]
      exact LinkNdDrive.close_cut inst evs _ (by simp [afterKind, counted, hb.done])
        (Or.inr (by simp [afterKind]))
  | t :: u :: rest, hn, hdrop, hrl =>
    exact option_step inst rx rcv hans env ip hsrc icmp hlen H t u rest pos s evs hdrop
      (by simpa using hrl) hb
      (fun rem' pos' s' evs' hlt hd hp hb' =>
        ih rem'.length (by rw [← hn]; simp; omega) rem' pos' s' evs' rfl hd hp hb')

end

end LinkNdDriveOptions

