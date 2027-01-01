import DnsEncRData
import DnsEncEmitLoop
import DnsEncEmitEntries
import DnsEncEmitHeader
import DnsEncAccept
import DnsEncFlat

/-! # What `WriteMessage` writes for fields that stand for a message

Given room, the writer `Message::emitter` returns writes, in one call,
exactly the spec's uncompressed encoding of the message the fields stand
for (`Dns.Encode.message`): the header, each question and record with its
names written in full, and each RDATA as it lies in the caller's octets,
written in full. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncAccept

open DnsEncWalk DnsEncEmit

/-! ## Small facts -/

theorem spec_length (bytes : Slice U8) : (spec bytes).length = bytes.length := by
  simp [spec]

theorem slice_length (B : Dns.Bytes) (i n : Nat) (h : i + n ≤ B.length) :
    (Dns.slice B i n).length = n := by
  simp only [Dns.slice, List.length_take, List.length_drop]
  omega

theorem usize_mk_self (x : Usize) : (⟨BitVec.ofNat _ x.val⟩ : Usize) = x :=
  UScalar.eq_of_val_eq (off_val _ (by scalar_tac))

theorem off16_val (n : Nat) (h : n < 2 ^ 16) : (⟨BitVec.ofNat _ n⟩ : U16).val = n := by
  have hb : UScalarTy.U16.numBits = 16 := rfl
  show (BitVec.ofNat UScalarTy.U16.numBits n).toNat = n
  rw [BitVec.toNat_ofNat, hb]
  exact Nat.mod_eq_of_lt (by norm_num; omega)

theorem ttl_split (t : Nat) (_h : t < 2 ^ 32) :
    t = t / 2 ^ 24 * 2 ^ 24 + (t / 2 ^ 16 % 2 ^ 8) * 2 ^ 16 +
      (if t / 2 ^ 15 % 2 == 1 then 1 else 0) * 2 ^ 15 + t % 2 ^ 15 := by
  by_cases hb : t / 2 ^ 15 % 2 = 1
  · have e : (t / 2 ^ 15 % 2 == 1) = true := beq_iff_eq.mpr hb
    simp only [e, ↓reduceIte]
    omega
  · have e : (t / 2 ^ 15 % 2 == 1) = false := by
      rw [Bool.eq_false_iff]
      intro h'
      exact hb (beq_iff_eq.mp h')
    simp only [e, Bool.false_eq_true, ↓reduceIte]
    omega

theorem map_rr_flat (L : List Dns.RR) :
    (L.map Dns.AdditionalRecord.rr).flatMap Dns.Encode.additional = L.flatMap Dns.Encode.rr := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [Dns.Encode.additional, ih]

/-! ## What the checks give for each record -/

theorem fold_some {α St : Type} (f : St → α → Option St) :
    ∀ (xs : List α) (s s' : St), xs.foldlM f s = some s' → ∀ x ∈ xs, ∃ st, f st x ≠ none := by
  intro xs
  induction xs with
  | nil => intro s s' _ x hx; simp at hx
  | cons a xs ih =>
    intro s s' h x hx
    rw [List.foldlM_cons] at h
    cases hfa : f s a with
    | none => simp [hfa] at h
    | some s1 =>
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ⟨s, by simp [hfa]⟩
      · have h' : xs.foldlM f s1 = some s' := by rw [hfa] at h; exact h
        exact ih s1 s' h' x hx'

theorem rec_size (bytes : Slice U8) (sec : Nat) (st : St) (r : dns_message.Record)
    (h : recCheck bytes sec st r ≠ none) : r.data.end.val - r.data.start.val < 2 ^ 16 := by
  by_contra hc
  apply h
  have hc' : r.data.end.val - r.data.start.val ≥ 2 ^ 16 := by omega
  simp only [recCheck, hc', ↓reduceIte, ite_self]

theorem rec_kind (bytes : Slice U8) (sec : Nat) (st : St) (r : dns_message.Record)
    (hs : sec ≠ 3) (h : recCheck bytes sec st r ≠ none) : r.kind.val ≠ 41 := by
  intro hk
  apply h
  simp [recCheck, hk, hs]

theorem accepts_recs (msg : dns_message.Message) (bytes : Slice U8) (h : accepts msg bytes = true) :
    (∀ r ∈ msg.answers.val, r.data.end.val - r.data.start.val < 2 ^ 16 ∧ r.kind.val ≠ 41) ∧
    (∀ r ∈ msg.authorities.val, r.data.end.val - r.data.start.val < 2 ^ 16 ∧ r.kind.val ≠ 41) ∧
    (∀ r ∈ msg.additionals.val, r.data.end.val - r.data.start.val < 2 ^ 16) := by
  unfold accepts at h
  simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨-, -, -, -, -, -, hm⟩ := h
  split at hm
  · rename_i st heq
    cases hA : msg.answers.val.foldlM (recCheck bytes 1)
        { opt := false, optTtl := 0, metaSeen := false } with
    | none => simp [hA] at heq
    | some sa =>
      cases hB : msg.authorities.val.foldlM (recCheck bytes 2) sa with
      | none => simp [hA, hB] at heq
      | some sb =>
        cases hC : msg.additionals.val.foldlM (recCheck bytes 3) sb with
        | none => simp [hA, hB, hC] at heq
        | some sc =>
          refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
          · obtain ⟨st1, hst⟩ := fold_some _ _ _ _ hA r hr
            exact ⟨rec_size bytes 1 st1 r hst, rec_kind bytes 1 st1 r (by decide) hst⟩
          · obtain ⟨st1, hst⟩ := fold_some _ _ _ _ hB r hr
            exact ⟨rec_size bytes 2 st1 r hst, rec_kind bytes 2 st1 r (by decide) hst⟩
          · obtain ⟨st1, hst⟩ := fold_some _ _ _ _ hC r hr
            exact rec_size bytes 3 st1 r hst
  · simp at hm

theorem amean_of_rmean (bytes : Slice U8) {xs : List dns_message.Record} {L : List Dns.RR}
    (h : List.Forall₂ (RMean bytes) xs L) :
    (∀ r ∈ xs, r.kind.val ≠ 41) → List.Forall₂ (AMean bytes) xs (L.map Dns.AdditionalRecord.rr) := by
  induction h with
  | nil => intro _; exact List.Forall₂.nil
  | @cons r x xs' L' hr hF ih =>
    intro hk
    refine List.Forall₂.cons ?_ (ih (fun r' hr' => hk r' (List.mem_cons_of_mem _ hr')))
    show r.kind.val ≠ 41 ∧ RMean bytes r x
    exact ⟨hk r (List.mem_cons_self), hr⟩

/-! ## The question and record steps -/

theorem q_step (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (p : dns_message.Pieces)
    (q : dns_message.Question) (x : Dns.Question)
    (hsec : p.section = 0#usize) (hpart : p.part = .Start) (hq : qs.val[p.index.val]? = some q)
    (hQ : QMean bytes q x) (hmax : bytes.length + 65600 ≤ Usize.max) :
    ∃ p', Adv qs an ns ar bytes ch p [.Bytes q.name.wire, .Question q.kind q.class] p' ∧
      p'.section = 0#usize ∧ p'.index.val = p.index.val + 1 ∧ p'.part = .Start ∧
      p'.header = p.header ∧
      ([.Bytes q.name.wire, .Question q.kind q.class] : List dns_message.Piece).flatMap
        (pieceOcts bytes) = Dns.Encode.question x ∧
      Whole bytes [.Bytes q.name.wire, .Question q.kind q.class] := by
  obtain ⟨hl, ⟨t, hd⟩, hkind, hclass⟩ := hQ
  obtain ⟨p', hA, h1, h2, h3, h4⟩ := adv_question qs an ns ar bytes ch p q hsec hpart hq hd hl hmax
  have hlen : q.name.wire.end.val ≤ (spec bytes).length := by rw [spec_length]; exact hl
  obtain ⟨hpe, hel, hsl, -⟩ := DnsEncFlat.decodeName_nil (spec bytes) _ _ hd hlen
  refine ⟨p', hA, h1, h2, h3, h4, ?_, ?_⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, pieceOcts]
    rw [hsl, ← hkind, ← hclass]
    simp [Dns.Encode.question, List.append_assoc]
  · exact ⟨by simp [PieceOk, le_of_lt hpe, hl], by simp [announced]⟩

/-! ## The runs over each section -/

/-- A name written in full fills its span. -/
theorem flat_length {bytes : Slice U8} {sp : fictionet_codec.parse.Span} {n : Dns.Name} {t : Dns.Table}
    (hd : Dns.decodeName (spec bytes) [] sp.end.val sp.start.val = .ok (n, sp.end.val, t)) (hl : sp.end.val ≤ bytes.length) :
    sp.start.val < sp.end.val ∧ n.wireLength = sp.end.val - sp.start.val := by
  obtain ⟨hpe, _, hsl, -⟩ := DnsEncFlat.decodeName_nil (spec bytes) _ _ hd (by rw [spec_length]; exact hl)
  refine ⟨hpe, ?_⟩
  rw [← Dns.Wire.length_flat, ← hsl, slice_length _ _ _ (by rw [spec_length]; omega)]

/-- A record that stands for an entry has its name and data inside the octets, written in full; the passes over the data accept it, with
its length as size and the chains as they were. -/
theorem amean_flat {bytes : Slice U8} {r : dns_message.Record} {a : Dns.AdditionalRecord} (hA : AMean bytes r a)
    (hmax : bytes.length + 65600 ≤ Usize.max) :
    r.name.wire.end.val ≤ bytes.length ∧
      (∃ n t, Dns.decodeName (spec bytes) [] r.name.wire.end.val r.name.wire.start.val = .ok (n, r.name.wire.end.val, t)) ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      ∀ ch, ∃ w, dns_message.rdata_check r bytes ch = ok (.Ok w, ch) ∧ dns_message.rdata_walk r bytes ch = ok (.Ok w) ∧
        WalkOut bytes r.data.start.val r.data.end.val w := by
  cases a with
  | rr x =>
    obtain ⟨hk41, hl, ⟨tn, hd⟩, -, -, -, hse, he, ⟨tr, hdr⟩, hflat⟩ := hA
    obtain ⟨r0, hnew, hpath⟩ := walkPath_all r.kind r.class bytes r.data.start.val
      r.data.end.val hdr hflat hse he hmax hk41
    rw [usize_mk_self] at hnew
    exact ⟨hl, ⟨_, tn, hd⟩, hse, he, fun ch => rdata_check_path r bytes ch r0 hnew hpath hse he hmax⟩
  | opt o =>
    obtain ⟨hk41, hl, ⟨tn, hd⟩, -, -, -, -, -, hse, he, hopts⟩ := hA
    have hk41' : r.kind = 41#u16 := UScalar.eq_of_val_eq (by rw [hk41]; rfl)
    obtain ⟨r0, hnew, hpath⟩ := walkPath_opt r.class bytes r.data.start.val r.data.end.val
      hopts hse he hmax
    rw [usize_mk_self, ← hk41'] at hnew
    exact ⟨hl, ⟨_, tn, hd⟩, hse, he, fun ch => rdata_check_path r bytes ch r0 hnew hpath hse he hmax⟩

/-- What the spec writes for the entry: the record's name, its fixed fields and its data. -/
theorem amean_encode {bytes : Slice U8} {r : dns_message.Record} {a : Dns.AdditionalRecord} (hA : AMean bytes r a) :
    Dns.Encode.additional a = Dns.slice (spec bytes) r.name.wire.start.val (r.name.wire.end.val - r.name.wire.start.val) ++
      (Dns.beBytes 2 r.kind.val ++ Dns.beBytes 2 r.class.val ++ Dns.beBytes 4 r.ttl.val ++
        Dns.beBytes 2 (r.data.end.val - r.data.start.val)) ++
      Dns.slice (spec bytes) r.data.start.val (r.data.end.val - r.data.start.val) := by
  cases a with
  | rr x =>
    obtain ⟨-, hl, ⟨tn, hd⟩, htype, hcls, httl, hse, he, -, hflat⟩ := hA
    obtain ⟨-, -, hsl, -⟩ := DnsEncFlat.decodeName_nil (spec bytes) _ _ hd (by rw [spec_length]; exact hl)
    have hlen : (Dns.flatRData x.rdata).length = r.data.end.val - r.data.start.val := by
      rw [← hflat, slice_length _ _ _ (by rw [spec_length]; omega)]
    simp only [Dns.Encode.additional, Dns.Encode.rr]
    rw [hsl, hflat, htype, hcls, httl, hlen]
    simp only [List.append_assoc]
  | opt o =>
    obtain ⟨hk41, hl, ⟨tn, hd⟩, hudp, hext, hver, hdo, hz, hse, he, hopts⟩ := hA
    obtain ⟨-, -, hsl, -⟩ := DnsEncFlat.decodeName_nil (spec bytes) _ _ hd (by rw [spec_length]; exact hl)
    obtain ⟨hdata, -⟩ := DnsEncFlat.decodeOptions_nil (spec bytes) hopts hse (by rw [spec_length]; exact he)
    have hdlen : (o.options.flatMap Dns.Encode.option).length = r.data.end.val - r.data.start.val := by
      rw [hdata, slice_length _ _ _ (by rw [spec_length]; omega)]
    have hTTL : Dns.beBytes 4 r.ttl.val = Dns.beBytes 4 (o.extendedRcode.val * 2 ^ 24 +
        o.version.val * 2 ^ 16 + Dns.Encode.bit o.dnssecOk * 2 ^ 15 + o.z.val) := by
      congr 1
      rw [hext, hver, hz, hdo]
      exact ttl_split _ (by scalar_tac)
    simp only [Dns.Encode.additional, Dns.Encode.opt, show Dns.RRType.opt = 41 from rfl]
    rw [hsl, show Dns.Name.flat [] = [0] from rfl, hudp, hTTL, hdlen, hdata, hk41]
    simp only [List.append_assoc]

theorem a_step (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (p : dns_message.Pieces)
    (r : dns_message.Record) (a : Dns.AdditionalRecord) (sec : Nat) (hsec : 1 ≤ sec ∧ sec ≤ 3)
    (hps : p.section.val = sec) (hpart : p.part = .Start)
    (hr : (if p.section.val = 1 then an else if p.section.val = 2 then ns else ar).val[p.index.val]?
      = some r)
    (hA : AMean bytes r a) (h16 : r.data.end.val - r.data.start.val < 2 ^ 16)
    (hmax : bytes.length + 65600 ≤ Usize.max) :
    ∃ ps p', Adv qs an ns ar bytes ch p ps p' ∧
      ps.flatMap (pieceOcts bytes) = Dns.Encode.additional a ∧
      Whole bytes ps ∧ p'.section.val = sec ∧ p'.index.val = p.index.val + 1 ∧
      p'.part = .Start ∧ p'.header = p.header := by
  obtain ⟨hl, ⟨n, tn, hd⟩, hse, he, hwalk⟩ := amean_flat hA hmax
  obtain ⟨w, -, hwalk, hsz, hnm, hcnt, ⟨q, hseq⟩, hnone⟩ := hwalk ch
  have hw16 : w.size.val < 2 ^ 16 := by rw [hsz]; exact h16
  obtain ⟨hpe, -, -, -⟩ := DnsEncFlat.decodeName_nil (spec bytes) _ _ hd (by rw [spec_length]; exact hl)
  obtain ⟨ps, p', hadv, hok, hflat, hs, hi, hp, hh⟩ :=
    adv_record qs an ns ar bytes ch p r w (by omega) hpart hr hd hl hwalk hsz hw16 hse he hnm hcnt
      hseq hnone hmax
  refine ⟨_, p', hadv, ?_, .record ⟨le_of_lt hpe, hl⟩ hok ?_, by rw [hs]; exact hps, hi, hp, hh⟩
  · simp only [List.flatMap_cons, pieceOcts, hflat, off16_val _ hw16, amean_encode hA, List.append_assoc]
    rw [hsz]
  · rw [hflat, slice_length _ _ _ (by rw [spec_length]; omega), off16_val _ hw16, hsz]

theorem a_run (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (sec : Nat) (hsec : 1 ≤ sec ∧ sec ≤ 3)
    (rl : Slice dns_message.Record)
    (hsel : (if sec = 1 then an else if sec = 2 then ns else ar) = rl)
    (hmax : bytes.length + 65600 ≤ Usize.max)
    (hsz : ∀ r ∈ rl.val, r.data.end.val - r.data.start.val < 2 ^ 16) :
    ∀ (xs : List dns_message.Record) (L : List Dns.AdditionalRecord),
      List.Forall₂ (AMean bytes) xs L →
    ∀ (p : dns_message.Pieces), p.section.val = sec → p.part = .Start →
      rl.val.drop p.index.val = xs →
    ∃ ps p', Adv qs an ns ar bytes ch p ps p' ∧
      ps.flatMap (pieceOcts bytes) = L.flatMap Dns.Encode.additional ∧
      Whole bytes ps ∧ p'.section.val = sec ∧
      p'.index.val = p.index.val + xs.length ∧ p'.part = .Start ∧ p'.header = p.header := by
  intro xs L hF
  induction hF with
  | nil =>
    intro p hs hpart _
    exact ⟨[], p, Adv.refl p, rfl, .nil bytes, hs, by simp, hpart, rfl⟩
  | @cons r a xs' L' hra hF' ih =>
    intro p hs hpart hdrop
    have hr : rl.val[p.index.val]? = some r := by
      have h0 := congrArg (fun l => l[0]?) hdrop
      simpa [List.getElem?_drop] using h0
    have hr2 : (if p.section.val = 1 then an else if p.section.val = 2 then ns else ar).val[
        p.index.val]? = some r := by
      simp only [hs, hsel]
      exact hr
    obtain ⟨ps1, p1, hA1, ho1, hok1, hs1, hi1, hp1, hh1⟩ :=
      a_step qs an ns ar bytes ch p r a sec hsec hs hpart hr2 hra
        (hsz r (List.mem_of_getElem? hr)) hmax
    have e : rl.val.drop (p.index.val + 1) = (rl.val.drop p.index.val).drop 1 := by
      rw [List.drop_drop]
    have hdrop1 : rl.val.drop p1.index.val = xs' := by
      rw [hi1, e, hdrop]
      rfl
    obtain ⟨ps2, p2, hB, ho2, hok2, hs2, hi2, hp2, hh2⟩ := ih p1 hs1 hp1 hdrop1
    refine ⟨ps1 ++ ps2, p2, adv_append hA1 hB, ?_, hok1.append hok2, hs2, ?_, hp2, hh2.trans hh1⟩
    · rw [List.flatMap_append, ho1, ho2, List.flatMap_cons]
    · rw [hi2, hi1, List.length_cons]
      omega

theorem q_run (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record)
    (bytes : Slice U8) (ch : dns_message.Chains) (hmax : bytes.length + 65600 ≤ Usize.max) :
    ∀ (xs : List dns_message.Question) (L : List Dns.Question),
      List.Forall₂ (QMean bytes) xs L →
    ∀ (p : dns_message.Pieces), p.section = 0#usize → p.part = .Start →
      qs.val.drop p.index.val = xs →
    ∃ ps p', Adv qs an ns ar bytes ch p ps p' ∧
      ps.flatMap (pieceOcts bytes) = L.flatMap Dns.Encode.question ∧
      Whole bytes ps ∧ p'.section = 0#usize ∧
      p'.index.val = p.index.val + xs.length ∧ p'.part = .Start ∧ p'.header = p.header := by
  intro xs L hF
  induction hF with
  | nil =>
    intro p hs hpart _
    exact ⟨[], p, Adv.refl p, rfl, .nil bytes, hs, by simp, hpart, rfl⟩
  | @cons x y xs' L' hxy hF' ih =>
    intro p hs hpart hdrop
    have hq : qs.val[p.index.val]? = some x := by
      have h0 := congrArg (fun l => l[0]?) hdrop
      simpa [List.getElem?_drop] using h0
    obtain ⟨p1, hA, hs1, hi1, hp1, hh1, hO, hok⟩ :=
      q_step qs an ns ar bytes ch p x y hs hpart hq hxy hmax
    have e : qs.val.drop (p.index.val + 1) = (qs.val.drop p.index.val).drop 1 := by
      rw [List.drop_drop]
    have hdrop1 : qs.val.drop p1.index.val = xs' := by
      rw [hi1, e, hdrop]
      rfl
    obtain ⟨ps2, p2, hB, hO2, hok2, hs2, hi2, hp2, hh2⟩ := ih p1 hs1 hp1 hdrop1
    refine ⟨_, p2, adv_append hA hB, ?_, hok.append hok2, hs2, ?_, hp2, hh2.trans hh1⟩
    · rw [List.flatMap_append, hO, hO2, List.flatMap_cons]
    · rw [hi2, hi1, List.length_cons]
      omega

/-- The pieces of a message after its header, which together are what RFC 1035 writes. -/
theorem message_pieces (msg : dns_message.Message) (bytes : Slice U8) (m : Dns.Message)
    (hmax : bytes.length + 65600 ≤ Usize.max) (hm : Mean msg bytes m)
    (hacc : accepts msg bytes = true)
    (c0 c1 c2 c3 : U16) (h : dns_message.Header) (p : dns_message.Pieces)
    (hc : c0.val = msg.questions.length ∧ c1.val = msg.answers.length ∧
      c2.val = msg.authorities.length ∧ c3.val = msg.additionals.length)
    (hh : dns_message.Header.new msg.id msg.flags c0 c1 c2 c3 = ok h)
    (hp : dns_message.Pieces.new h = ok p) (ch : dns_message.Chains) :
    ∃ ps p2, Adv msg.questions msg.answers msg.authorities msg.additionals bytes ch
        { p with header := none } ps p2 ∧ 4 ≤ p2.section.val ∧ Whole bytes ps ∧
      (.Header h :: ps).flatMap (pieceOcts bytes) = Dns.Encode.message m := by
  obtain ⟨hAn, hAu, hAd⟩ := accepts_recs msg bytes hacc
  obtain ⟨hmh, hmq, hma, hmau, hmad⟩ := hm
  have hpf := pieces_new_fields h p hp
  have hqlen : msg.questions.length = m.question.length := hmq.length_eq
  have hanlen : msg.answers.length = m.answer.length := hma.length_eq
  have haulen : msg.authorities.length = m.authority.length := hmau.length_eq
  have hadlen : msg.additionals.length = m.additional.length := hmad.length_eq
  have hS0x : ({ p with header := none } : dns_message.Pieces).index.val = 0 := by
    simp [hpf.2.1]
  have hS0s : ({ p with header := none } : dns_message.Pieces).section = 0#usize := hpf.1
  have hS0p : ({ p with header := none } : dns_message.Pieces).part = .Start := hpf.2.2.1
  have hS0i : msg.questions.val.drop
      ({ p with header := none } : dns_message.Pieces).index.val = msg.questions.val := by
    rw [hS0x]
    rfl
  -- questions
  obtain ⟨psQ, pQ, hAQ, hOQ, hokQ, hsQ, hiQ, hpQ, -⟩ :=
    q_run msg.questions msg.answers msg.authorities msg.additionals bytes ch hmax
      msg.questions.val m.question hmq _ hS0s hS0p hS0i
  have hsQ' : pQ.section.val = 0 := by rw [hsQ]; rfl
  obtain ⟨pE1, hE1, hE1s, hE1i, hE1p, -⟩ :=
    adv_end msg.questions msg.answers msg.authorities msg.additionals bytes ch pQ
      (by omega) hpQ (by simp [hsQ', hiQ, hS0x, hqlen])
  have hsE1 : pE1.section.val = 1 := by rw [hE1s, hsQ']
  -- answers
  have hRa := amean_of_rmean bytes hma (fun r hr => (hAn r hr).2)
  obtain ⟨psA, pA, hAA, hOA, hokA, hsA, hiA, hpA, -⟩ :=
    a_run msg.questions msg.answers msg.authorities msg.additionals bytes ch 1 ⟨le_refl 1, by norm_num⟩
      msg.answers (by simp) hmax (fun r hr => (hAn r hr).1)
      msg.answers.val (m.answer.map Dns.AdditionalRecord.rr) hRa pE1 hsE1 hE1p
      (by rw [hE1i]; rfl)
  obtain ⟨pE2, hE2, hE2s, hE2i, hE2p, -⟩ :=
    adv_end msg.questions msg.answers msg.authorities msg.additionals bytes ch pA
      (by omega) hpA (by simp [hsA, hiA, hE1i, hanlen])
  -- authorities
  have hRu := amean_of_rmean bytes hmau (fun r hr => (hAu r hr).2)
  obtain ⟨psU, pU, hAU, hOU, hokU, hsU, hiU, hpU, -⟩ :=
    a_run msg.questions msg.answers msg.authorities msg.additionals bytes ch 2 ⟨by norm_num, by norm_num⟩
      msg.authorities (by simp) hmax (fun r hr => (hAu r hr).1)
      msg.authorities.val (m.authority.map Dns.AdditionalRecord.rr) hRu pE2 (by omega) hE2p
      (by rw [hE2i]; rfl)
  obtain ⟨pE3, hE3, hE3s, hE3i, hE3p, -⟩ :=
    adv_end msg.questions msg.answers msg.authorities msg.additionals bytes ch pU
      (by omega) hpU (by simp [hsU, hiU, hE2i, haulen])
  -- additionals
  obtain ⟨psD, pD, hAD, hOD, hokD, hsD, hiD, hpD, -⟩ :=
    a_run msg.questions msg.answers msg.authorities msg.additionals bytes ch 3 ⟨by norm_num, by norm_num⟩
      msg.additionals (by simp) hmax (fun r hr => hAd r hr)
      msg.additionals.val m.additional hmad pE3 (by omega) hE3p
      (by rw [hE3i]; rfl)
  obtain ⟨pE4, hE4, hE4s, -, -, -⟩ :=
    adv_end msg.questions msg.answers msg.authorities msg.additionals bytes ch pD
      (by omega) hpD (by simp [hsD, hiD, hE3i, hadlen])
  have hAdv := adv_append hAQ (adv_append hE1 (adv_append hAA (adv_append hE2
    (adv_append hAU (adv_append hE3 (adv_append hAD hE4))))))
  have hFl : (psQ ++ ([] ++ (psA ++ ([] ++ (psU ++ ([] ++ (psD ++ []))))))).flatMap
      (pieceOcts bytes) = m.question.flatMap Dns.Encode.question ++
        (m.answer.flatMap Dns.Encode.rr ++ (m.authority.flatMap Dns.Encode.rr ++
          m.additional.flatMap Dns.Encode.additional)) := by
    simp only [List.flatMap_append, List.nil_append, List.append_nil, hOQ,
      hOA, hOU, hOD, map_rr_flat]
  have hHdr : pieceOcts bytes (.Header h) = Dns.Encode.header m.header m.question.length
      m.answer.length m.authority.length m.additional.length := by
    rw [header_octs bytes msg.id msg.flags c0 c1 c2 c3 h hh, ← hmh, hc.1, hc.2.1, hc.2.2.1,
      hc.2.2.2, hqlen, hanlen, haulen, hadlen]
  refine ⟨_, pE4, hAdv, by omega, hokQ.append (.append (.nil _) (hokA.append (.append (.nil _)
    (hokU.append (.append (.nil _) (hokD.append (.nil _))))))), ?_⟩
  rw [List.flatMap_cons, hHdr, hFl]
  simp only [Dns.Encode.message, List.append_assoc]

theorem write_message (msg : dns_message.Message) (bytes : Slice U8) (m : Dns.Message)
    (hmax : bytes.length + 65600 ≤ Usize.max) (hm : Mean msg bytes m)
    (hacc : accepts msg bytes = true)
    (c0 c1 c2 c3 : U16) (h : dns_message.Header) (p : dns_message.Pieces)
    (hc : c0.val = msg.questions.length ∧ c1.val = msg.answers.length ∧
      c2.val = msg.authorities.length ∧ c3.val = msg.additionals.length)
    (hh : dns_message.Header.new msg.id msg.flags c0 c1 c2 c3 = ok h)
    (hp : dns_message.Pieces.new h = ok p) (ch : dns_message.Chains)
    (out : Slice U8) (hroom : (Dns.Encode.message m).length ≤ out.length)
    (hmo : out.length + 65600 ≤ Usize.max) :
    ∃ (n : Usize) (w' : dns_message.WriteMessage) (out' : Slice U8),
      dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit
        { questions := msg.questions, answers := msg.answers, authorities := msg.authorities,
          additionals := msg.additionals, bytes, chains := ch, pieces := p, current := none,
          «at» := 0#usize } out = ok ((n, true), w', out') ∧
      n.val = (Dns.Encode.message m).length ∧
      (spec out').take n.val = Dns.Encode.message m ∧ out'.length = out.length := by
  have hpf := pieces_new_fields h p hp
  obtain ⟨ps, p2, hAdv, hend, hok, hEnc⟩ :=
    message_pieces msg bytes m hmax hm hacc c0 c1 c2 c3 h p hc hh hp ch
  obtain ⟨n, w', out', he, hn, hs, hlen⟩ := emit_pieces
    { questions := msg.questions, answers := msg.answers, authorities := msg.authorities,
      additionals := msg.additionals, bytes := bytes, chains := ch, pieces := p, current := none,
      «at» := 0#usize } out h ps p2 rfl hpf.2.2.2 hAdv hend hok.ok
    (by dsimp only; rw [hEnc]; exact hroom) hmo
  exact ⟨n, w', out', he, hn.trans (congrArg List.length hEnc), hs.trans hEnc, hlen⟩

end DnsEncAccept
