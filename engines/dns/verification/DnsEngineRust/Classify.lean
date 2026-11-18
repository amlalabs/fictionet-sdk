import DnsEngineRust.Reply

/-! # `classify` up to the answer section (step 4)

`classify_header_spec`: for a received message that fits (`MessageFits`)
and any lookup row, `reply::classify_header` decides exactly what the
spec's `classify` decides from the header (RFC 2181 section 9, RFC 6891
sections 6.1.3 and 6.2.2): a truncated reply fails the lookup or moves it
to TCP, BADVERS or a refused or missing extension is an EDNS failure, and
another error RCODE is a server fault. `Answer` is returned exactly when
none of these holds (`AnswerGuards`), where `classify` goes on to the
answer section (`chase`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

variable {S A : Usize}

/-- The spec's action for each header decision; `Answer` leaves it to the
answer section. -/
def headerView : reply.HeaderAction → Option DnsEngine.ReplyAction
  | .Truncated => some (.finish (.failed .truncated))
  | .Tcp => some .tcp
  | .EdnsFailure => some .ednsFailure
  | .ServerFault => some .serverFault
  | .Answer => none

/-- The extension refused or missing where the lookup needs it (the second
half of `classify`'s EDNS test, RFC 6891 section 6.2.2). -/
def ednsRefused (p : DnsEngine.Pending) (m : Dns.Message) : Bool :=
  p.edns && m.opt?.isNone && (decide (m.rcode = 1) || decide (m.rcode = 4) ||
    p.request.edns == .required)

/-- The header leaves `classify` to the answer section: not truncated, no
EDNS failure, and NOERROR or NXDOMAIN. -/
def AnswerGuards (p : DnsEngine.Pending) (m : Dns.Message) : Prop :=
  m.header.tc = false ∧ m.rcode ≠ 16 ∧ ednsRefused p m = false ∧ (m.rcode = 0 ∨ m.rcode = 3)

/-- Whether a Rust lookup requires the extension. -/
def requiredMode : EdnsMode → Bool
  | .Required => true
  | _ => false

theorem ednsView_beq (e : EdnsMode) : (ednsView e == .required) = requiredMode e := by
  cases e <;> rfl

theorem u16_eq_iff {x : U16} {n : Nat} (k : U16) (hk : k.val = n) :
    x = k ↔ x.val = n := by
  constructor
  · intro e; rw [e, hk]
  · intro e; exact UScalar.eq_of_val_eq (by rw [e, hk])

theorem classify_header_spec {B : Type} {R : Usize} {inst : message.Octets B}
    {m : message.Message B R} {dm : Dns.Message} {size : Nat} (hf : MessageFits inst m dm size)
    (p : Pending S A) (cfg : DnsEngine.Config) (now : Nat) :
    ∃ a, reply.classify_header inst p m = ok a ∧
      (∀ act, headerView a = some act → DnsEngine.classify cfg now (pendView p) dm = act) ∧
      (headerView a = none ↔ AnswerGuards (pendView p) dm) := by
  have hf' := hf
  obtain ⟨bytes, hb, -, -, hd, -⟩ := hf'
  have htc : message.Message.truncated inst m = ok dm.header.tc := by
    rw [truncated_spec inst m hb, decodeWith_header hd]
  obtain ⟨x, hx, hxv⟩ := full_rcode_spec hf
  have hopt := has_opt_spec hf
  have hpe : (pendView p).edns = p.edns := rfl
  have hpt : (pendView p).tcp = p.tcp := rfl
  have hpu : (pendView p).udpSize.val = p.udp_size.val := rfl
  have hpr : (pendView p).request.edns = ednsView p.request.edns := rfl
  have h16 : (x = 16#u16) ↔ dm.rcode = 16 := by rw [← hxv]; exact u16_eq_iff _ rfl
  have h1 : (x = 1#u16) ↔ dm.rcode = 1 := by rw [← hxv]; exact u16_eq_iff _ rfl
  have h4 : (x = 4#u16) ↔ dm.rcode = 4 := by rw [← hxv]; exact u16_eq_iff _ rfl
  have h0 : (x = 0#u16) ↔ dm.rcode = 0 := by rw [← hxv]; exact u16_eq_iff _ rfl
  have h3 : (x = 3#u16) ↔ dm.rcode = 3 := by rw [← hxv]; exact u16_eq_iff _ rfl
  have hsize : (p.udp_size = 65535#u16) ↔ p.udp_size.val = 65535 := u16_eq_iff _ rfl
  unfold reply.classify_header
  simp only [htc, bind_ok]
  cases htcv : dm.header.tc with
  | true =>
    -- Truncated: the lookup fails or moves to TCP.
    unfold reply.truncation
    by_cases hlarge : p.tcp = true ∨ (p.edns = true ∧ p.udp_size.val = 65535)
    · refine ⟨.Truncated, ?_, ?_, ?_⟩
      · rcases hlarge with ht | ⟨he, hu⟩
        · simp [ht]
        · have : p.udp_size = 65535#u16 := hsize.mpr hu
          simp [he, this]
      · intro act hact
        simp only [headerView, Option.some.injEq] at hact
        subst hact
        unfold DnsEngine.classify
        rcases hlarge with ht | ⟨he, hu⟩
        · simp [htcv, hpt, ht]
        · simp [htcv, hpe, hpu, he, hu]
      · simp [headerView, AnswerGuards, htcv]
    · have hnt : p.tcp = false := by
        cases h : p.tcp
        · rfl
        · exact absurd (Or.inl h) hlarge
      have hns : ¬ (p.edns = true ∧ p.udp_size = 65535#u16) := fun ⟨he, hu⟩ =>
        hlarge (Or.inr ⟨he, hsize.mp hu⟩)
      have hnu : ¬ (p.edns = true ∧ p.udp_size.val = 65535) := fun ⟨he, hu⟩ =>
        hns ⟨he, hsize.mpr hu⟩
      refine ⟨.Tcp, ?_, ?_, ?_⟩
      · simp only [hnt, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hc; exact absurd (by simpa using hc) hns
        · rfl
      · intro act hact
        simp only [headerView, Option.some.injEq] at hact
        subst hact
        unfold DnsEngine.classify
        simp only [htcv, hpt, hnt, hpe, hpu, ↓reduceIte, Bool.false_or]
        split
        · rename_i hc; exact absurd (by simpa using hc) hnu
        · rfl
      · simp [headerView, AnswerGuards, htcv]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hx, bind_ok]
    by_cases hb16 : dm.rcode = 16
    · refine ⟨.EdnsFailure, by simp [h16.mpr hb16], ?_, ?_⟩
      · intro act hact
        simp only [headerView, Option.some.injEq] at hact
        subst hact
        unfold DnsEngine.classify
        simp [htcv, hb16]
      · simp [headerView, AnswerGuards, hb16]
    · have hx16 : ¬ x = 16#u16 := fun e => hb16 (h16.mp e)
      simp only [hx16, ↓reduceIte]
      -- The extension: refused or missing where it is needed.
      have href : reply.edns_refused inst p m x = ok (ednsRefused (pendView p) dm) := by
        unfold reply.edns_refused ednsRefused
        rw [hpe, hpr, ednsView_beq]
        cases he : p.edns
        · simp
        · simp only [↓reduceIte, hopt, bind_ok]
          cases ho : dm.opt? with
          | some _ => simp
          | none =>
            simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_ok,
              Option.isNone_none, Bool.true_and]
            rw [show decide (x = 1#u16) = decide (dm.rcode = 1) from decide_eq_decide.mpr h1,
              show decide (x = 4#u16) = decide (dm.rcode = 4) from decide_eq_decide.mpr h4]
            cases p.request.edns <;> simp [requiredMode]
      simp only [href, bind_ok]
      cases hr : ednsRefused (pendView p) dm with
      | true =>
        refine ⟨.EdnsFailure, by simp, ?_, ?_⟩
        · intro act hact
          simp only [headerView, Option.some.injEq] at hact
          subst hact
          unfold ednsRefused at hr
          unfold DnsEngine.classify
          simp [htcv, hr]
        · simp [headerView, AnswerGuards, hr]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hfault : dm.rcode ≠ 0 ∧ dm.rcode ≠ 3
        · have hxf : (x != 0#u16 && x != 3#u16) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
            exact ⟨fun e => hfault.1 (h0.mp e), fun e => hfault.2 (h3.mp e)⟩
          refine ⟨.ServerFault, by simp [hxf], ?_, ?_⟩
          · intro act hact
            simp only [headerView, Option.some.injEq] at hact
            subst hact
            unfold ednsRefused at hr
            unfold DnsEngine.classify
            simp [htcv, hb16, hr, hfault.1, hfault.2]
          · simp only [headerView, reduceCtorEq, false_iff, AnswerGuards]
            intro hg
            rcases hg.2.2.2 with e | e
            · exact hfault.1 e
            · exact hfault.2 e
        · have h03 : dm.rcode = 0 ∨ dm.rcode = 3 := by
            by_cases e0 : dm.rcode = 0
            · exact Or.inl e0
            · exact Or.inr (by by_contra e3; exact hfault ⟨e0, e3⟩)
          have hxf : (x != 0#u16 && x != 3#u16) = false := by
            simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
            rcases h03 with e | e
            · exact Or.inl (h0.mpr e)
            · exact Or.inr (h3.mpr e)
          refine ⟨.Answer, by simp [hxf], fun act hact => by simp [headerView] at hact, ?_⟩
          simp only [headerView, true_iff, AnswerGuards]
          exact ⟨htcv, hb16, hr, h03⟩

end DnsEngineRust

#print axioms DnsEngineRust.classify_header_spec
