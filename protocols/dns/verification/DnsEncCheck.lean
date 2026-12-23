import DnsEncCheckLoop
import DnsEncEmitHeader
import DnsEncEmitNext

/-! # `Message::emitter` on fields that stand for a message

When every name of the borrowed fields is written in full and every RDATA
is read by the spec and written in full (OPT's as options), the emitter
returns: a writer over the same fields, with a fresh `Pieces` over the
header of the ID, the flags and the four counts, when `accepts` holds, and
an error otherwise. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncAccept

open DnsEncWalk DnsEncSender DnsEncCheck

/-- Flag bit 6 (Z, RFC 1035 4.1.1 and RFC 6891) is clear. -/
theorem u16_z_eq_zero (flags : U16) :
    (flags &&& 64#u16) = 0#u16 ↔ flags.val / 64 % 2 = 0 := by
  rw [UScalar.eq_equiv, UScalar.val_and]
  show flags.val &&& 2 ^ 6 = 0 ↔ _
  exact and_pow_two_eq_zero_iff _ _

theorem header_new_ok (a b c d e f : U16) : ∃ h, dns_message.Header.new a b c d e f = ok h :=
  DnsEncEmit.header_new_ok a b c d e f

theorem pieces_new_ok (h : dns_message.Header) : ∃ p, dns_message.Pieces.new h = ok p :=
  DnsEncEmit.pieces_new_ok h

/-- A bind of a pair the emitter's checks return (`let (x, y) ← ok (a, b)`). -/
theorem bind_pair_ok {α β γ : Type} (x : α) (y : β) (K : α → β → Result γ) :
    (do let (a, b) ← ok (x, y); K a b) = K x y := by
  rw [bind_ok]
  rfl

/-- A bind of a triple (`let (x, y, z) ← ok (a, b, c)`). -/
theorem bind_triple_ok {α β δ γ : Type} (x : α) (y : β) (z : δ)
    (K : α → β → δ → Result γ) :
    (do let (a, b, c) ← ok (x, y, z); K a b c) = K x y z := by
  rw [bind_ok]
  rfl

/-- `check_rcode`'s verdict is `rcodeOk` on a state that mirrors `seen`. -/
theorem rcode_ok_iff (flags : U16) (seen : dns_message.Seen) (st : St) (hm : Mirror seen st)
    (r : core.result.Result Unit dns_message.Error)
    (hr : r = .Ok () ↔
      (let rc := (if seen.opt then seen.opt_ttl.val / 2 ^ 24 * 16 else 0) + flags.val % 16
       if flags.val / 2 ^ 15 % 2 = 0 then rc = 0
       else rc ≤ 6 ∨ rc = 9 ∨ (rc = 16 ∧ seen.opt = true))) :
    r = .Ok () ↔ rcodeOk flags.val st = true := by
  obtain ⟨h1, h2, -⟩ := hm
  rw [hr, h1, h2]
  simp only [rcodeOk]
  split_ifs <;> simp_all [or_assoc]

/-- The emitter's answer for a message that fails one of the checks. -/
theorem exit_err (e : dns_message.Error) (s : dns_message.Scratch) (msg : dns_message.Message)
    (bytes : Slice U8) (hf : accepts msg bytes = false) :
    ∃ (res : core.result.Result dns_message.WriteMessage dns_message.Error)
      (sc' : dns_message.Scratch), ok (core.result.Result.Err e, s) = ok (res, sc') ∧
      (accepts msg bytes = true → ∃ (c0 c1 c2 c3 : U16) (h : dns_message.Header)
          (p : dns_message.Pieces),
        c0.val = msg.questions.length ∧ c1.val = msg.answers.length ∧
        c2.val = msg.authorities.length ∧ c3.val = msg.additionals.length ∧
        dns_message.Header.new msg.id msg.flags c0 c1 c2 c3 = ok h ∧
        dns_message.Pieces.new h = ok p ∧
        res = .Ok { questions := msg.questions, answers := msg.answers,
                    authorities := msg.authorities, additionals := msg.additionals, bytes,
                    chains := sc'.chains, pieces := p, current := none, «at» := 0#usize }) ∧
      (accepts msg bytes = false → ∃ err, res = .Err err) := by
  refine ⟨_, _, rfl, fun h => by simp [hf] at h, fun _ => ⟨e, rfl⟩⟩

theorem emitter_accepts (msg : dns_message.Message) (bytes : Slice U8) (sc : dns_message.Scratch)
    (hmax : bytes.length + 65600 ≤ Usize.max)
    (hq : ∀ q ∈ msg.questions.val, q.name.wire.end.val ≤ bytes.length ∧
      ∃ n t, Dns.decodeName (spec bytes) [] q.name.wire.end.val q.name.wire.start.val =
        .ok (n, q.name.wire.end.val, t))
    (hr : ∀ (sec : Nat) (rs : Slice dns_message.Record),
      (sec = 1 ∧ rs = msg.answers ∨ sec = 2 ∧ rs = msg.authorities ∨
        sec = 3 ∧ rs = msg.additionals) → ∀ r ∈ rs.val,
      r.name.wire.end.val ≤ bytes.length ∧
      (∃ n t, Dns.decodeName (spec bytes) [] r.name.wire.end.val r.name.wire.start.val =
        .ok (n, r.name.wire.end.val, t) ∧ (r.kind.val = 41 → sec = 3 → n = [])) ∧
      r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
      (r.kind.val = 41 → sec = 3 → ∃ os,
        Dns.decodeOptions (spec bytes) r.data.end.val r.data.start.val = .ok os) ∧
      (r.kind.val ≠ 41 → ∃ rd t, Dns.decodeRData (spec bytes) false []
        (Dns.rdataFormat r.kind.val r.class.val) r.data.start.val r.data.end.val = .ok (rd, t) ∧
        Dns.slice (spec bytes) r.data.start.val (r.data.end.val - r.data.start.val) =
          Dns.flatRData rd)) :
    ∃ res sc', dns_message.Message.emitter msg bytes sc = ok (res, sc') ∧
      (accepts msg bytes = true → ∃ (c0 c1 c2 c3 : U16) (h : dns_message.Header)
          (p : dns_message.Pieces),
        c0.val = msg.questions.length ∧ c1.val = msg.answers.length ∧
        c2.val = msg.authorities.length ∧ c3.val = msg.additionals.length ∧
        dns_message.Header.new msg.id msg.flags c0 c1 c2 c3 = ok h ∧
        dns_message.Pieces.new h = ok p ∧
        res = .Ok { questions := msg.questions, answers := msg.answers,
                    authorities := msg.authorities, additionals := msg.additionals, bytes,
                    chains := sc'.chains, pieces := p, current := none, «at» := 0#usize }) ∧
      (accepts msg bytes = false → ∃ err, res = .Err err) := by
  have hall1 : ∀ r ∈ msg.answers.val, RecHyp bytes 1 r :=
    fun r h => hr 1 msg.answers (Or.inl ⟨rfl, rfl⟩) r h
  have hall2 : ∀ r ∈ msg.authorities.val, RecHyp bytes 2 r :=
    fun r h => hr 2 msg.authorities (Or.inr (Or.inl ⟨rfl, rfl⟩)) r h
  have hall3 : ∀ r ∈ msg.additionals.val, RecHyp bytes 3 r :=
    fun r h => hr 3 msg.additionals (Or.inr (Or.inr ⟨rfl, rfl⟩)) r h
  have hseen : dns_message.Seen.new = ok ⟨false, 0#u32, false⟩ := rfl
  obtain ⟨ch0, hch0⟩ : ∃ c, dns_message.Chains.build sc.chains bytes 0#usize = ok c :=
    ⟨_, DnsEncName.build_zero sc.chains bytes⟩
  have hm0 : Mirror ⟨false, 0#u32, false⟩ ⟨false, 0, false⟩ := ⟨rfl, rfl, rfl⟩
  unfold dns_message.Message.emitter
  simp only [lift, bind_ok]
  by_cases hZ : msg.flags.val / 64 % 2 = 0
  swap
  · have hZb : (msg.flags &&& 64#u16 != 0#u16) = true := by
      simpa [bne_iff_ne, u16_z_eq_zero] using hZ
    simp only [hZb, ↓reduceIte]
    exact exit_err _ _ msg bytes (by simp [accepts, hZ])
  have hZb : (msg.flags &&& 64#u16 != 0#u16) = false := by
    simp [u16_z_eq_zero, hZ]
  simp only [hZb, Bool.false_eq_true, ↓reduceIte]
  -- the four counts
  obtain ⟨r0, hr0, hq0, hq0'⟩ := DnsEncSender.section_count_spec (Slice.len msg.questions)
  rw [hr0]
  simp only [bind_ok]
  by_cases hl0 : msg.questions.val.length < 65536
  swap
  · obtain rfl := hq0' (by rw [Slice.len_val]; exact Nat.le_of_not_lt hl0)
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    exact exit_err _ _ msg bytes (by simp [accepts, hZ, hl0])
  obtain ⟨c0, rfl, hc0⟩ := hq0 (by rw [Slice.len_val]; exact hl0)
  simp only [Library.result_branch_ok, bind_ok]
  obtain ⟨r1, hr1, hq1, hq1'⟩ := DnsEncSender.section_count_spec (Slice.len msg.answers)
  rw [hr1]
  simp only [bind_ok]
  by_cases hl1 : msg.answers.val.length < 65536
  swap
  · obtain rfl := hq1' (by rw [Slice.len_val]; exact Nat.le_of_not_lt hl1)
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    exact exit_err _ _ msg bytes (by simp [accepts, hZ, hl1])
  obtain ⟨c1, rfl, hc1⟩ := hq1 (by rw [Slice.len_val]; exact hl1)
  simp only [Library.result_branch_ok, bind_ok]
  obtain ⟨r2, hr2, hq2, hq2'⟩ := DnsEncSender.section_count_spec (Slice.len msg.authorities)
  rw [hr2]
  simp only [bind_ok]
  by_cases hl2 : msg.authorities.val.length < 65536
  swap
  · obtain rfl := hq2' (by rw [Slice.len_val]; exact Nat.le_of_not_lt hl2)
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    exact exit_err _ _ msg bytes (by simp [accepts, hZ, hl2])
  obtain ⟨c2, rfl, hc2⟩ := hq2 (by rw [Slice.len_val]; exact hl2)
  simp only [Library.result_branch_ok, bind_ok]
  obtain ⟨r3, hr3, hq3, hq3'⟩ := DnsEncSender.section_count_spec (Slice.len msg.additionals)
  rw [hr3]
  simp only [bind_ok]
  by_cases hl3 : msg.additionals.val.length < 65536
  swap
  · obtain rfl := hq3' (by rw [Slice.len_val]; exact Nat.le_of_not_lt hl3)
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    exact exit_err _ _ msg bytes (by simp [accepts, hZ, hl3])
  obtain ⟨c3, rfl, hc3⟩ := hq3 (by rw [Slice.len_val]; exact hl3)
  simp only [Library.result_branch_ok, bind_ok]
  -- the header and OPCODE
  obtain ⟨h, hh⟩ := header_new_ok msg.id msg.flags c0 c1 c2 c3
  rw [hh]
  simp only [bind_ok]
  obtain ⟨r4, hr4, hop⟩ := DnsEncSender.check_opcode_spec msg.flags (Slice.len msg.questions)
  rw [hr4]
  simp only [bind_ok]
  rcases r4 with _ | e4
  swap
  · have hbad : ¬ (msg.flags.val / 2048 % 16 = 0 → msg.questions.val.length ≤ 1) := by
      intro hc
      have := hop.2 (by simpa using hc)
      cases this
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    have hb := not_imp.1 hbad
    exact exit_err _ _ msg bytes (by simp [accepts, hZ, hl0, hl1, hl2, hl3, hb.1, hb.2])
  have hC : msg.flags.val / 2048 % 16 = 0 → msg.questions.val.length ≤ 1 := by
    intro hc
    have := hop.1 rfl (by simpa using hc)
    simpa [Slice.len_val] using this
  have hop2 : ¬ (msg.flags.val / 2048 % 16 = 0) ∨ msg.questions.val.length ≤ 1 := by
    by_cases hx : msg.flags.val / 2048 % 16 = 0
    · exact Or.inr (hC hx)
    · exact Or.inl hx
  simp only [Library.result_branch_ok, bind_ok]
  -- the Chains table, the Seen state, the questions
  rw [hch0]
  simp only [bind_ok]
  rw [hseen]
  simp only [bind_ok]
  rw [check_questions_spec msg.questions bytes ch0 hq, bind_pair_ok]
  simp only [bind_ok, Library.result_branch_ok]
  -- the answers
  obtain ⟨v1, s1, hcr1, hf1, hn1⟩ := check_records_spec .Answer 1 (Or.inl ⟨rfl, rfl⟩)
    msg.answers ⟨false, 0#u32, false⟩ ⟨false, 0, false⟩ hm0 bytes ch0 hmax hall1
  rw [hcr1, bind_triple_ok]
  cases hA : msg.answers.val.foldlM (recCheck bytes 1) ⟨false, 0, false⟩ with
  | none =>
    obtain ⟨e, rfl⟩ := hn1 hA
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    exact exit_err _ _ msg bytes (by simp [accepts, hZ, hl0, hl1, hl2, hl3, hA])
  | some stA =>
    obtain ⟨rfl, hmA⟩ := hf1 stA hA
    simp only [Library.result_branch_ok, bind_ok]
    -- the authorities
    obtain ⟨v2, s2, hcr2, hf2, hn2⟩ := check_records_spec .Authority 2
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) msg.authorities s1 stA hmA bytes ch0 hmax hall2
    rw [hcr2, bind_triple_ok]
    cases hB : msg.authorities.val.foldlM (recCheck bytes 2) stA with
    | none =>
      obtain ⟨e, rfl⟩ := hn2 hB
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
      exact exit_err _ _ msg bytes (by simp [accepts, hZ, hl0, hl1, hl2, hl3, hA, hB])
    | some stB =>
      obtain ⟨rfl, hmB⟩ := hf2 stB hB
      simp only [Library.result_branch_ok, bind_ok]
      -- the additionals
      obtain ⟨v3, s3, hcr3, hf3, hn3⟩ := check_records_spec .Additional 3
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) msg.additionals s2 stB hmB bytes ch0 hmax hall3
      rw [hcr3, bind_triple_ok]
      cases hC' : msg.additionals.val.foldlM (recCheck bytes 3) stB with
      | none =>
        obtain ⟨e, rfl⟩ := hn3 hC'
        simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
        exact exit_err _ _ msg bytes (by simp [accepts, hZ, hl0, hl1, hl2, hl3, hA, hB, hC'])
      | some stC =>
        obtain ⟨rfl, hmC⟩ := hf3 stC hC'
        simp only [Library.result_branch_ok, bind_ok]
        -- RCODE
        obtain ⟨r9, hr9, hrc9⟩ := check_rcode_spec msg.flags s3
        rw [hr9]
        simp only [bind_ok]
        have hR := rcode_ok_iff msg.flags s3 stC hmC _ hrc9
        rcases r9 with _ | e9
        swap
        · have hRf : rcodeOk msg.flags.val stC = false := by
            cases hb : rcodeOk msg.flags.val stC
            · rfl
            · exact absurd (hR.2 hb) (by intro h; cases h)
          simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
          exact exit_err _ _ msg bytes (by simp [accepts, hZ, hl0, hl1, hl2, hl3, hA, hB, hC', hRf])
        -- success
        have hRt : rcodeOk msg.flags.val stC = true := (hR.1 rfl)
        obtain ⟨p, hp⟩ := pieces_new_ok h
        simp only [Library.result_branch_ok, bind_ok]
        rw [hp]
        simp only [bind_ok]
        have hacc : accepts msg bytes = true := by
          simp [accepts, hZ, hl0, hl1, hl2, hl3, hA, hB, hC', hRt, hop2]
        refine ⟨_, _, rfl, fun _ => ⟨c0, c1, c2, c3, h, p, ?_, ?_, ?_, ?_, hh, hp, rfl⟩,
          fun hn => by simp [hacc] at hn⟩
        · rw [hc0, Slice.len_val]
        · rw [hc1, Slice.len_val]
        · rw [hc2, Slice.len_val]
        · rw [hc3, Slice.len_val]

private theorem err_path (e : dns_message.Error) (X : dns_message.Scratch) (wm : dns_message.WriteMessage)
    (sc' : dns_message.Scratch)
    (h : (do
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        dns_message.WriteMessage (core.convert.FromSame dns_message.Error) (core.result.Result.Err e)
      ok (r1, X)) = ok (core.result.Result.Ok wm, sc')) : False := by
  obtain ⟨r1, hr1, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  obtain ⟨e', rfl⟩ := DnsEncEmit.residual_err _ _ hr1
  simp at h

local macro "chk1 " h:ident : tactic => `(tactic| (
  obtain ⟨r, -, $h:ident⟩ := DnsEncEmit.bind_inv _ _ _ $h:ident
  obtain ⟨cf, hcf, $h:ident⟩ := DnsEncEmit.bind_inv _ _ _ $h:ident
  cases r
  case Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    exact (err_path _ _ _ _ $h:ident).elim
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf))

local macro "chk2 " h:ident : tactic => `(tactic| (
  obtain ⟨⟨r, _⟩, -, $h:ident⟩ := DnsEncEmit.bind_inv _ _ _ $h:ident
  obtain ⟨cf, hcf, $h:ident⟩ := DnsEncEmit.bind_inv _ _ _ $h:ident
  cases r
  case Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    exact (err_path _ _ _ _ $h:ident).elim
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf))

local macro "chk3 " h:ident : tactic => `(tactic| (
  obtain ⟨⟨r, _, _⟩, -, $h:ident⟩ := DnsEncEmit.bind_inv _ _ _ $h:ident
  obtain ⟨cf, hcf, $h:ident⟩ := DnsEncEmit.bind_inv _ _ _ $h:ident
  cases r
  case Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    exact (err_path _ _ _ _ $h:ident).elim
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf))

/-- What `Message::emitter` accepting a message returns: a writer over the
same fields, at the start of a fresh `Pieces` over the header. -/
theorem emitter_inv (msg : dns_message.Message) (bytes : Slice U8) (sc : dns_message.Scratch)
    (wm : dns_message.WriteMessage) (sc' : dns_message.Scratch)
    (h : dns_message.Message.emitter msg bytes sc = ok (.Ok wm, sc')) :
    ∃ hd P0, dns_message.Pieces.new hd = ok P0 ∧
      wm = { questions := msg.questions, answers := msg.answers, authorities := msg.authorities,
             additionals := msg.additionals, bytes, chains := sc'.chains, pieces := P0,
             current := none, «at» := 0#usize } := by
  unfold dns_message.Message.emitter at h
  obtain ⟨i, -, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  split at h
  · simp at h
  chk1 h
  chk1 h
  chk1 h
  chk1 h
  obtain ⟨hd, -, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  chk1 h
  obtain ⟨_, -, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  obtain ⟨_, -, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  chk2 h
  chk3 h
  chk3 h
  chk3 h
  chk1 h
  obtain ⟨P0, hP0, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hd, P0, hP0, rfl⟩

end DnsEncAccept
