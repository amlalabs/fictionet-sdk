import LinkNdDriveBytes
import LinkNdOptionRead

/-! # What the receiver reads from one whole option

For an option whose type and length octets the checks take, and whose
octets are all there: the option the fixed fields of its body give
(`found_lf` for a Length the type's format allows, `found_unknown` for
an option kept as unknown), what `delivered` does with an unknown one
(`delivered_unknown`), and when `option_started` refuses the type octet
against the model's Source Link-Layer check (`slla_iff`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning LinkNdRun

namespace LinkNdDriveFound

theorem ofWire_toNat (t : U8) : (Link.ofWire t).toNat = t.val := by
  have := LinkNdFixed.ofWire_byte [t] 0
  simp only [Link.byteAt, List.map_cons, List.map_nil, List.getD_cons_zero] at this
  exact this.symm

/-- `option_started` refuses a type octet exactly when the model's Source
Link-Layer check (`LinkNdModel.slla`) does. -/
theorem slla_iff (H : ndp.Header) (src : U128) (t : U8) :
    LinkNdModel.slla (LinkNdOptions.headerKind H) (LinkWire.ip6 src.val) (Link.ofWire t).toNat =
      true ↔ (t.val = 1 ∧ src = 0#u128 ∧ LinkNdOptionRead.solicits H = true) := by
  have hb : src.val < 2 ^ 128 := by scalar_tac
  rw [ofWire_toNat]
  simp only [LinkNdModel.slla, LinkNdAddressFacts.unspecified _ hb, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Link.Nd.optSourceLinkAddr]
  have hz : src.val = 0 ↔ src = 0#u128 :=
    ⟨fun h => UScalar.eq_of_val_eq (by simpa using h), fun h => by rw [h]; rfl⟩
  rw [hz]
  cases H <;> simp [LinkNdOptions.headerKind, LinkNdOptionRead.solicits]


/-! ## The option each type octet starts, and what its body gives -/

section
variable (D : List U8) (t : U8) (body : List U8) (found : ndp.NdOption)

theorem started_1 (h : t.val = 1) :
    LinkNdOptionRead.startedOf t = .SourceLinkLayer (Std.Array.repeat 6#usize 0#u8) := by
  simp [LinkNdOptionRead.startedOf, h]
theorem started_2 (h : t.val = 2) :
    LinkNdOptionRead.startedOf t = .TargetLinkLayer (Std.Array.repeat 6#usize 0#u8) := by
  simp [LinkNdOptionRead.startedOf, h]
theorem started_3 (h : t.val = 3) :
    LinkNdOptionRead.startedOf t = .PrefixInformation ⟨0#u8, false, false, 0#u32, 0#u32, 0#u128⟩ := by
  simp [LinkNdOptionRead.startedOf, h]
theorem started_4 (h : t.val = 4) :
    LinkNdOptionRead.startedOf t = .RedirectedHeader parse.Span.EMPTY := by
  simp [LinkNdOptionRead.startedOf, h]
theorem started_5 (h : t.val = 5) : LinkNdOptionRead.startedOf t = .Mtu 0#u32 := by
  simp [LinkNdOptionRead.startedOf, h]
theorem started_other (h1 : t.val ≠ 1) (h2 : t.val ≠ 2) (h3 : t.val ≠ 3) (h4 : t.val ≠ 4)
    (h5 : t.val ≠ 5) : LinkNdOptionRead.startedOf t = .Unknown t parse.Span.EMPTY := by
  simp [LinkNdOptionRead.startedOf, h1, h2, h3, h4, h5]

theorem foundOf_1 (h : t.val = 1) (mac : Std.Array U8 6#usize) (hm : mac.val = body) :
    LinkNdOptionRead.FoundOf D t body (.SourceLinkLayer mac) := by
  simp [LinkNdOptionRead.FoundOf, h, hm]
theorem foundOf_2 (h : t.val = 2) (mac : Std.Array U8 6#usize) (hm : mac.val = body) :
    LinkNdOptionRead.FoundOf D t body (.TargetLinkLayer mac) := by
  simp [LinkNdOptionRead.FoundOf, h, hm]
theorem foundOf_3 (h : t.val = 3) :
    LinkNdOptionRead.FoundOf D t body (.PrefixInformation
      (LinkNdOptionRead.prefixOf (ndp.option_fixed.PrefixBody.ofBytes (LinkNdFixed.pad 30#usize body)))) := by
  simp [LinkNdOptionRead.FoundOf, h]
theorem foundOf_4 (h : t.val = 4) (sp : parse.Span)
    (hs : LinkNdOptionRead.spanBytes D sp = (body.drop 6).map Link.ofWire) :
    LinkNdOptionRead.FoundOf D t body (.RedirectedHeader sp) := by
  simp [LinkNdOptionRead.FoundOf, h, hs]
theorem foundOf_5 (h : t.val = 5) :
    LinkNdOptionRead.FoundOf D t body (.Mtu
      (LinkPz.num32 (ndp.option_fixed.MtuBody.ofBytes (LinkNdFixed.pad 6#usize body)).mtu)) := by
  simp [LinkNdOptionRead.FoundOf, h]
theorem foundOf_other (h1 : t.val ≠ 1) (h2 : t.val ≠ 2) (h3 : t.val ≠ 3) (h4 : t.val ≠ 4)
    (h5 : t.val ≠ 5) (sp : parse.Span) (hs : LinkNdOptionRead.spanBytes D sp = body.map Link.ofWire)
    (hb : 0 < sp.start.val ∧ sp.start.val ≤ sp.end.val ∧ sp.end.val ≤ D.length) :
    LinkNdOptionRead.FoundOf D t body (.Unknown t sp) := by
  simp [LinkNdOptionRead.FoundOf, h1, h2, h3, h4, h5, hs, hb]

end

/-- The octets of the span `sp` of `D`, when it covers `body` at `start`. -/
theorem spanBytes_eq (D : List U8) (pos : Nat) (t u : U8) (rest : List U8)
    (hD : D.drop pos = t :: u :: rest) (sp : parse.Span) (a n : Nat)
    (hs : sp.start.val = pos + 2 + a) (he : sp.end.val = pos + 2 + n) (han : a ≤ n) :
    LinkNdOptionRead.spanBytes D sp = ((rest.take n).drop a).map Link.ofWire := by
  unfold LinkNdOptionRead.spanBytes
  rw [hs, he, show pos + 2 + n - (pos + 2 + a) = n - a by omega]
  congr 1
  rw [show pos + 2 + a = pos + (2 + a) by omega, ← List.drop_drop, hD]
  simp [List.drop_take]

/-- A whole option whose Length its type's format allows: the fixed fields
of its body give an option, which reads as `FoundOf` says. -/
theorem found_lf (D : List U8) (pos : Usize) (t u : U8) (rest : List U8)
    (hD : D.drop pos.val = t :: u :: rest) (sized : ndp.NdOption) (size : Usize)
    (hsize : size.val = 8 * u.val) (hu : u.val ≠ 0) (hle : 8 * u.val - 2 ≤ rest.length)
    (hlf : LinkNdFacts.LengthForm t.val u.val)
    (hsp : LinkNdOptionRead.Spanned pos size.val (LinkNdOptionRead.startedOf t) sized) :
    ∃ (fl : Usize) (found : ndp.NdOption), ndp.option_fixed.fixed_len sized = ok fl ∧
      fl.val ≤ 8 * u.val - 2 ∧
      (∀ fields : Slice U8, fields.val = (rest.take (8 * u.val - 2)).take fl.val →
        ndp.option_fixed.whole sized fields false = ok (some (.Ok found))) ∧
      LinkNdOptionRead.FoundOf D t (rest.take (8 * u.val - 2)) found := by
  generalize hbody : rest.take (8 * u.val - 2) = body
  have hbl : body.length = 8 * u.val - 2 := by rw [← hbody]; simp; omega
  have h8 : 6 ≤ body.length := by omega
  obtain ⟨hlink, hpre⟩ := hlf
  simp only [Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr, Link.Nd.optMtu,
    Link.Nd.optPrefixInfo] at hlink hpre
  have take_all : ∀ n, body.length ≤ n → body.take n = body := fun n h => List.take_of_length_le h
  by_cases k1 : t.val = 1
  · rw [started_1 t k1] at hsp
    simp only [LinkNdOptionRead.Spanned] at hsp
    subst hsp
    have hl6 : body.length = 6 := by have := hlink (Or.inl k1); omega
    refine ⟨6#usize, .SourceLinkLayer
      (ndp.option_fixed.LinkBody.ofBytes (LinkNdFixed.pad 6#usize body)).address, rfl,
      by simp; omega, fun fields hf => ?_,
      foundOf_1 D t body k1 _ (LinkNdOptionRead.link_address body hl6)⟩
    have hfb : fields.val = body := by rw [hf]; exact take_all _ (by simp; omega)
    rw [LinkNdOptionRead.whole_source _ fields (by rw [hfb]; omega), hfb]
  by_cases k2 : t.val = 2
  · rw [started_2 t k2] at hsp
    simp only [LinkNdOptionRead.Spanned] at hsp
    subst hsp
    have hl6 : body.length = 6 := by have := hlink (Or.inr (Or.inl k2)); omega
    refine ⟨6#usize, .TargetLinkLayer
      (ndp.option_fixed.LinkBody.ofBytes (LinkNdFixed.pad 6#usize body)).address, rfl,
      by simp; omega, fun fields hf => ?_,
      foundOf_2 D t body k2 _ (LinkNdOptionRead.link_address body hl6)⟩
    have hfb : fields.val = body := by rw [hf]; exact take_all _ (by simp; omega)
    rw [LinkNdOptionRead.whole_target _ fields (by rw [hfb]; omega), hfb]
  by_cases k3 : t.val = 3
  · rw [started_3 t k3] at hsp
    simp only [LinkNdOptionRead.Spanned] at hsp
    subst hsp
    have hl30 : body.length = 30 := by have := hpre k3; omega
    refine ⟨30#usize, _, by simp [ndp.option_fixed.fixed_len, LinkNdRun.fixed_max],
      by simp; omega, fun fields hf => ?_, foundOf_3 D t body k3⟩
    have hfb : fields.val = body := by rw [hf]; exact take_all _ (by simp; omega)
    rw [LinkNdOptionRead.whole_prefix _ fields (by rw [hfb]; omega), hfb]
  by_cases k4 : t.val = 4
  · rw [started_4 t k4] at hsp
    obtain ⟨sp, hsp1, hsp2⟩ : ∃ sp, sized = .RedirectedHeader sp ∧
        (sp.start.val = pos.val + 8 ∧ sp.end.val = pos.val + size.val) := by
      cases sized <;> simp_all [LinkNdOptionRead.Spanned]
    subst hsp1
    refine ⟨6#usize, .RedirectedHeader sp, rfl, by simp; omega, fun fields hf => ?_,
      foundOf_4 D t body k4 sp ?_⟩
    · exact LinkNdOptionRead.whole_redirect sp fields (by rw [hf]; simp; omega)
    · rw [spanBytes_eq D pos.val t u rest hD sp 6 (8 * u.val - 2) (by omega) (by omega)
        (by omega), hbody]
  by_cases k5 : t.val = 5
  · rw [started_5 t k5] at hsp
    simp only [LinkNdOptionRead.Spanned] at hsp
    subst hsp
    have hl6 : body.length = 6 := by have := hlink (Or.inr (Or.inr k5)); omega
    refine ⟨6#usize, _, rfl, by simp; omega, fun fields hf => ?_, foundOf_5 D t body k5⟩
    have hfb : fields.val = body := by rw [hf]; exact take_all _ (by simp; omega)
    rw [LinkNdOptionRead.whole_mtu _ fields (by rw [hfb]; omega), hfb]
  · rw [started_other t k1 k2 k3 k4 k5] at hsp
    obtain ⟨sp, hsp1, hsp2⟩ : ∃ sp, sized = .Unknown t sp ∧
        (sp.start.val = pos.val + 2 ∧ sp.end.val = pos.val + size.val) := by
      cases sized <;> simp_all [LinkNdOptionRead.Spanned]
    subst hsp1
    refine ⟨0#usize, .Unknown t sp, rfl, by simp, fun fields _ => LinkNdRun.whole_unknown t sp _ _,
      foundOf_other D t body k1 k2 k3 k4 k5 sp ?_ ?_⟩
    · have := spanBytes_eq D pos.val t u rest hD sp 0 (8 * u.val - 2) (by omega) (by omega) (by omega)
      simpa [hbody] using this
    · have hdl := congrArg List.length hD
      simp only [List.length_drop, List.length_cons] at hdl
      omega

/-- A whole option kept as unknown: its fixed fields give it as it is. -/
theorem found_unknown (pos : Usize) (t : U8) (sized : ndp.NdOption) (size : Usize)
    (hsp : LinkNdOptionRead.Spanned pos size.val (.Unknown t parse.Span.EMPTY) sized) :
    ∃ sp, sized = .Unknown t sp ∧ ndp.option_fixed.fixed_len sized = ok 0#usize ∧
      ∀ fields : Slice U8, ndp.option_fixed.whole sized fields false = ok (some (.Ok sized)) := by
  obtain ⟨sp, rfl⟩ : ∃ sp, sized = .Unknown t sp := by
    cases sized <;> simp_all [LinkNdOptionRead.Spanned]
  exact ⟨sp, rfl, rfl, fun fields => LinkNdRun.whole_unknown t sp _ _⟩

/-- An unknown option a message does not use is kept and not delivered. -/
theorem delivered_unknown {R : Type} (inst : ndp.ReceiverView R) (rcv : R)
    (rx : Link.Nd.Receiver) (hans : LinkNdOptionRead.Answers inst rcv rx) (h : ndp.Header)
    (D : List U8) (t : U8) (sp : parse.Span)
    (huse : ((LinkNdOptions.headerKind h).usesWithNonce true).contains t.val = false) :
    ndp.delivered inst (some rcv) h (.Unknown t sp) = ok (.Ok (.Unknown t sp, false)) := by
  rw [LinkNdOptionRead.delivered_kept inst rcv rx hans h D (.Unknown t sp) (.Unknown t sp)
    (by simp [ndp.received_option])]
  have hn : t.val ∉ (LinkNdOptions.headerKind h).usesWithNonce true := by simpa using huse
  simp [LinkNdOptions.optionNumber, hn]

end LinkNdDriveFound
