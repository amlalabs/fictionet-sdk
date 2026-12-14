import DnsRData.TailFolds

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsRData

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

open DnsData (full rbyte runLoop)

/-! ## `DataRule::Names`: skip → names → tail -/

/-- Bounds on a decoded name: it consumes at least 1 octet, ends by `limit`,
and every table entry it adds sits in `[pos, e)`. -/
theorem readLabels_bounds (M : Dns.Bytes) (tbl : Dns.Table) (limit : Nat) :
    ∀ (n pos : Nat), limit - pos = n → ∀ ls tpos tail e,
      Dns.readLabels M tbl limit pos = .ok (ls, tpos, tail, e) →
      pos < e ∧ e ≤ limit ∧ pos ≤ tpos ∧ tpos < e ∧ ∀ x ∈ ls, pos ≤ x.1 ∧ x.1 < e := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos hn ls tpos tail e h
    by_cases hq : pos < limit
    · generalize hb : Dns.octet M pos = b
      by_cases h0 : b = 0
      · rw [DnsName.rl_root M tbl limit pos hq (by rw [hb, h0])] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨by omega, by omega, by omega, by omega, by simp⟩
      · by_cases h64 : b < 64
        · rw [DnsName.rl_label M tbl limit pos b hq hb h0 h64] at h
          by_cases hfit : pos + 1 + b ≤ limit
          · rw [ite_eq_left hfit] at h
            revert h; cases hr : Dns.readLabels M tbl limit (pos + 1 + b) with
            | error _ => intro h; cases h
            | ok r =>
              obtain ⟨ls', tpos', tail', e'⟩ := r; intro h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              obtain ⟨h1, h2, h3, h4, h5⟩ := ih (limit - (pos + 1 + b)) (by omega) _ rfl _ _ _ _ hr
              refine ⟨by omega, h2, by omega, h4, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨le_refl _, by omega⟩
              · have := h5 x hx; omega
          · rw [ite_eq_right hfit] at h; cases h
        · by_cases h192 : 192 ≤ b
          · rw [DnsName.rl_ptr M tbl limit pos b hq hb h192] at h
            by_cases hfit : pos + 2 ≤ limit
            · rw [ite_eq_left hfit] at h
              revert h; cases List.lookup ((b - 192) * 256 + Dns.octet M (pos + 1)) tbl with
              | none => intro h; cases h
              | some t =>
                intro h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                exact ⟨by omega, by omega, by omega, by omega, by simp⟩
            · rw [ite_eq_right hfit] at h; cases h
          · obtain ⟨err, herr⟩ := DnsName.rl_ext M tbl limit pos b hq hb (by omega) (by omega)
            rw [herr] at h; cases h
    · rw [Dns.readLabels] at h; simp [hq] at h

theorem suffixEntries_mem_pos : ∀ (ls : List (Nat × Dns.Label)) (tail : Dns.Name) p,
    p ∈ Dns.suffixEntries ls tail → ∃ x ∈ ls, x.1 = p.1 := by
  intro ls; induction ls with
  | nil => intro tail p hp; simp [Dns.suffixEntries] at hp
  | cons x rest ih =>
    intro tail p hp; obtain ⟨q, l⟩ := x
    simp only [Dns.suffixEntries, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨(q, l), by simp, rfl⟩
    · obtain ⟨y, hy, hy1⟩ := ih tail p hp; exact ⟨y, List.mem_cons_of_mem _ hy, hy1⟩

theorem decodeName_bounds (M : Dns.Bytes) (tbl : Dns.Table) (limit pos : Nat)
    (h12 : 12 ≤ pos) (hprior : Prior tbl pos) (n : Dns.Name) (e : Nat) (tbl' : Dns.Table)
    (h : Dns.decodeName M tbl limit pos = .ok (n, e, tbl')) :
    pos < e ∧ e ≤ limit ∧ Prior tbl' e := by
  rw [DnsName.decodeName_eq] at h
  revert h; cases hr : Dns.readLabels M tbl limit pos with
  | error _ => intro h; cases h
  | ok r =>
    obtain ⟨ls, tpos, tail, e'⟩ := r
    obtain ⟨h1, h2, h3, h4, h5⟩ := readLabels_bounds M tbl limit _ pos rfl ls tpos tail e' hr
    intro h
    dsimp only at h
    by_cases hlong : Dns.Name.wireLength (ls.map Prod.snd ++ tail) > 255
    · rw [ite_eq_left hlong] at h; cases h
    · rw [ite_eq_right hlong] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨h1, h2, fun p hp => ?_⟩
      simp only [List.mem_append, List.mem_cons] at hp
      rcases hp with hp | rfl | hp
      · obtain ⟨x, hx, hx1⟩ := suffixEntries_mem_pos ls tail p hp
        have := h5 x hx; omega
      · exact ⟨by omega, h4⟩
      · have := hprior p hp; omega

theorem nameScan_take_compressed (s : dns_message.NameScan) (b : U8)
    (r : core.result.Result dns_message.Octet dns_message.Error) (s' : dns_message.NameScan)
    (h : dns_message.NameScan.take s b = ok (r, s')) :
    s'.compressed = s.compressed := by
  unfold dns_message.NameScan.take at h
  cases hl : (s.left != 0#u8) with
  | true =>
    simp only [hl, ↓reduceIte, lift, bind_ok, ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
  | false =>
    simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    cases hptr : s.pointer with
    | none =>
      simp only [hptr, core.option.Option.take, lift, bind_ok] at h
      split at h
      · obtain ⟨r1, -, hr1⟩ := DnsNameRun.bind_ok_inv h
        obtain ⟨cf, -, hcf⟩ := DnsNameRun.bind_ok_inv hr1
        cases cf with
        | Continue val =>
          simp only at hcf
          by_cases hb0 : b = 0#u8
          · simp only [hb0, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hcf; rw [← hcf.2]
          · simp only [hb0, ↓reduceIte] at hcf
            by_cases h255 : val = 255#u8 <;>
              (simp only [h255, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hcf; rw [← hcf.2])
        | Break res =>
          simp only at hcf
          obtain ⟨r2, -, hr2⟩ := DnsNameRun.bind_ok_inv hcf
          simp only [ok.injEq, Prod.mk.injEq] at hr2; rw [← hr2.2]
      · cases hc : s.compressed with
        | Allowed =>
          have h' : ok (core.result.Result.Ok dns_message.Octet.Tag,
              { s with pointer := some b, compressed := .Allowed }) = ok (r, s') := by simpa [hc] using h
          simp only [ok.injEq, Prod.mk.injEq] at h'; rw [← h'.2]
        | Refused =>
          have h' : ok (core.result.Result.Err dns_message.Error.Pointer,
              { s with pointer := none, compressed := .Refused }) = ok (r, s') := by simpa [hc] using h
          simp only [ok.injEq, Prod.mk.injEq] at h'; rw [← h'.2]
      · have h' : ok (core.result.Result.Err dns_message.Error.Name, { s with pointer := none }) = ok (r, s') := h
        simp only [ok.injEq, Prod.mk.injEq] at h'; rw [← h'.2]
    | some high =>
      simp only [hptr, core.option.Option.take, lift, bind_ok] at h
      obtain ⟨i1, -, hi1⟩ := DnsNameRun.bind_ok_inv h
      split at hi1
      · simp only [ok.injEq, Prod.mk.injEq] at hi1; rw [← hi1.2]
      · split at hi1 <;> (simp only [ok.injEq, Prod.mk.injEq] at hi1; rw [← hi1.2])

theorem nameScan_record_compressed (s : dns_message.NameScan) (o : Usize)
    (B : Std.Array (U16 × U8) 128#usize) (r : core.result.Result Unit dns_message.Error)
    (s' : dns_message.NameScan) (B' : Std.Array (U16 × U8) 128#usize)
    (h : dns_message.NameScan.record s o B = ok (r, s', B')) :
    s'.compressed = s.compressed := by
  unfold dns_message.NameScan.record at h
  obtain ⟨⟨s0, back0⟩, -, h0⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨⟨opt, back⟩, -, h1⟩ := DnsNameRun.bind_ok_inv h0
  cases opt with
  | none =>
    have h1' : ok (core.result.Result.Err dns_message.Error.Name, s, back0 (back none)) = ok (r, s', B') := h1
    simp only [ok.injEq, Prod.mk.injEq] at h1'; rw [← h1'.2.1]
  | some _ =>
    simp only [lift, bind_ok] at h1
    obtain ⟨r0, -, hr0⟩ := DnsNameRun.bind_ok_inv h1
    obtain ⟨cf, -, hcf⟩ := DnsNameRun.bind_ok_inv hr0
    cases cf with
    | Continue val =>
      simp only [ok.injEq, Prod.mk.injEq] at hcf; rw [← hcf.2.1]
    | Break res =>
      simp only at hcf
      obtain ⟨r1, -, hr1⟩ := DnsNameRun.bind_ok_inv hcf
      simp only [ok.injEq, Prod.mk.injEq] at hr1; rw [← hr1.2.1]

theorem nameScan_octet_compressed (s : dns_message.NameScan) (b : U8)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (r : core.result.Result Bool dns_message.Error) (s' : dns_message.NameScan)
    (L' : Std.Array U8 16384#usize)
    (h : dns_message.NameScan.octet s b L B = ok (r, s', L')) :
    s'.compressed = s.compressed := by
  unfold dns_message.NameScan.octet at h
  obtain ⟨⟨r0, s1⟩, ht, h1⟩ := DnsNameRun.bind_ok_inv h
  have hc1 := nameScan_take_compressed s b r0 s1 ht
  obtain ⟨cf, -, hcf⟩ := DnsNameRun.bind_ok_inv h1
  cases cf with
  | Break res =>
    simp only at hcf
    obtain ⟨r1, -, hr1⟩ := DnsNameRun.bind_ok_inv hcf
    simp only [ok.injEq, Prod.mk.injEq] at hr1; rw [← hr1.2.1, hc1]
  | Continue val =>
    cases val with
    | Payload =>
      have hcf' : ok (core.result.Result.Ok false, s1, L) = ok (r, s', L') := hcf
      simp only [ok.injEq, Prod.mk.injEq] at hcf'; rw [← hcf'.2.1, hc1]
    | Tag =>
      have hcf' : ok (core.result.Result.Ok false, s1, L) = ok (r, s', L') := hcf
      simp only [ok.injEq, Prod.mk.injEq] at hcf'; rw [← hcf'.2.1, hc1]
    | Root =>
      obtain ⟨⟨r1, L1⟩, -, hr1⟩ := DnsNameRun.bind_ok_inv hcf
      have hr1' : ok (r1, s1, L1) = ok (r, s', L') := hr1
      simp only [ok.injEq, Prod.mk.injEq] at hr1'; rw [← hr1'.2.1, hc1]
    | Pointer target =>
      obtain ⟨sl, -, hsl⟩ := DnsNameRun.bind_ok_inv hcf
      obtain ⟨opt, -, h2⟩ := DnsNameRun.bind_ok_inv hsl
      obtain ⟨r1, -, h3⟩ := DnsNameRun.bind_ok_inv h2
      obtain ⟨cf1, -, h4⟩ := DnsNameRun.bind_ok_inv h3
      cases cf1 with
      | Break res =>
        simp only at h4
        obtain ⟨r2, -, hr2⟩ := DnsNameRun.bind_ok_inv h4
        simp only [ok.injEq, Prod.mk.injEq] at hr2; rw [← hr2.2.1, hc1]
      | Continue v1 =>
        by_cases hv : v1 = 0#u8
        · have h4' : ok (core.result.Result.Err dns_message.Error.Pointer, s1, L) = ok (r, s', L') := by
            simpa [hv] using h4
          simp only [ok.injEq, Prod.mk.injEq] at h4'; rw [← h4'.2.1, hc1]
        · have h4'' : (do let (r2, L1) ← s1.finish_name v1 L B; ok (r2, s1, L1)) = ok (r, s', L') := by
            simpa [hv] using h4
          obtain ⟨⟨r2, L1⟩, -, hr2⟩ := DnsNameRun.bind_ok_inv h4''
          have hr2' : ok (r2, s1, L1) = ok (r, s', L') := hr2
          simp only [ok.injEq, Prod.mk.injEq] at hr2'; rw [← hr2'.2.1, hc1]

theorem nameScan_byte_compressed (s : dns_message.NameScan) (b : U8) (o : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (s' : dns_message.NameScan) (L' : Std.Array U8 16384#usize) (B' : Std.Array (U16 × U8) 128#usize)
    (h : dns_message.NameScan.byte s b o L B = ok (s', L', B')) :
    s'.compressed = s.compressed := by
  unfold dns_message.NameScan.byte at h
  obtain ⟨⟨r0, flag⟩, -, h1⟩ := DnsNameRun.bind_ok_inv h
  cases flag with
  | false =>
    change ok ({ s with result := r0 }, L, B) = ok (s', L', B') at h1
    simp only [ok.injEq, Prod.mk.injEq] at h1; rw [← h1.1]
  | true =>
    change (do
      let (r1, self1, lengths1, labels1) ← dns_message.NameScan.advance_byte { s with result := r0 } b o L B
      ok ({ self1 with result := r1 }, lengths1, labels1)) = ok (s', L', B') at h1
    obtain ⟨⟨r1, s1, L1, B1⟩, ha, h2⟩ := DnsNameRun.bind_ok_inv h1
    have h2' : ok ({ s1 with result := r1 }, L1, B1) = ok (s', L', B') := h2
    simp only [ok.injEq, Prod.mk.injEq] at h2'; rw [← h2'.1]
    unfold dns_message.NameScan.advance_byte at ha
    obtain ⟨atTag, -, ha1⟩ := DnsNameRun.bind_ok_inv ha
    cases atTag with
    | false =>
      change (do
        let (r2, self1, lengths1) ← dns_message.NameScan.octet { s with result := r0 } b L B
        ok (r2, self1, lengths1, B)) = ok (r1, s1, L1, B1) at ha1
      obtain ⟨⟨r2, s2, L2⟩, ho, h3⟩ := DnsNameRun.bind_ok_inv ha1
      have h3' : ok (r2, s2, L2, B) = ok (r1, s1, L1, B1) := h3
      simp only [ok.injEq, Prod.mk.injEq] at h3'
      have hc := nameScan_octet_compressed _ _ _ _ _ _ _ ho
      rw [← h3'.2.1]; exact hc
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at ha1
      split at ha1
      · obtain ⟨⟨rr, sr, Br⟩, hrec, ha2⟩ := DnsNameRun.bind_ok_inv ha1
        have hcr := nameScan_record_compressed _ _ _ _ _ _ hrec
        obtain ⟨cf, -, hcf⟩ := DnsNameRun.bind_ok_inv ha2
        cases cf with
        | Break res =>
          simp only at hcf
          obtain ⟨r2, -, h3⟩ := DnsNameRun.bind_ok_inv hcf
          have h3' : ok (r2, sr, L, Br) = ok (r1, s1, L1, B1) := h3
          simp only [ok.injEq, Prod.mk.injEq] at h3'; rw [← h3'.2.1, hcr]
        | Continue _ =>
          obtain ⟨⟨r2, s2, L2⟩, ho, h3⟩ := DnsNameRun.bind_ok_inv hcf
          have h3' : ok (r2, s2, L2, Br) = ok (r1, s1, L1, B1) := h3
          simp only [ok.injEq, Prod.mk.injEq] at h3'
          have hc := nameScan_octet_compressed _ _ _ _ _ _ _ ho
          rw [← h3'.2.1, hc, hcr]
      · obtain ⟨⟨r2, s2, L2⟩, ho, h3⟩ := DnsNameRun.bind_ok_inv ha1
        have h3' : ok (r2, s2, L2, B) = ok (r1, s1, L1, B1) := h3
        simp only [ok.injEq, Prod.mk.injEq] at h3'
        have hc := nameScan_octet_compressed _ _ _ _ _ _ _ ho
        rw [← h3'.2.1]; exact hc

theorem nameScan_fold_props : ∀ (l : List U8) (st0 st : DnsName.St),
    st0.2.2.2.val + l.length ≤ Usize.max →
    List.foldlM DnsName.step st0 l = ok st →
    st.1.compressed = st0.1.compressed ∧
    st0.2.2.2.val ≤ st.2.2.2.val ∧
    (st0.1.result = .Ok false → l ≠ [] → st0.2.2.2.val < st.2.2.2.val) := by
  intro l; induction l with
  | nil =>
    intro st0 st _ h; simp only [List.foldlM_nil, pure, ok.injEq] at h; subst h
    exact ⟨rfl, le_refl _, fun _ hne => absurd rfl hne⟩
  | cons a l ih =>
    intro st0 st hmx h
    rw [List.foldlM_cons] at h
    obtain ⟨st1, hstep, hrest⟩ := DnsNameRun.bind_ok_inv h
    unfold DnsName.step at hstep
    cases hr : st0.1.result with
    | Err _ =>
      simp only [hr, ok.injEq] at hstep; subst hstep
      obtain ⟨hc, hle, -⟩ := ih st0 st (by simp at hmx; omega) hrest
      exact ⟨hc, hle, fun h => by cases h⟩
    | Ok b =>
      cases b with
      | true =>
        simp only [hr, ok.injEq] at hstep; subst hstep
        obtain ⟨hc, hle, -⟩ := ih st0 st (by simp at hmx; omega) hrest
        exact ⟨hc, hle, fun h => by cases h⟩
      | false =>
        simp only [hr] at hstep
        obtain ⟨⟨s1, L1, B1⟩, hb, h2⟩ := DnsNameRun.bind_ok_inv hstep
        obtain ⟨o1, ho1, h3⟩ := DnsNameRun.bind_ok_inv h2
        simp only [ok.injEq] at h3; subst h3
        have hc1 := nameScan_byte_compressed _ _ _ _ _ _ _ _ hb
        obtain ⟨o1', ho1', ho1'v⟩ := Library.ok_of_spec
          (Usize.add_spec (x := st0.2.2.2) (y := 1#usize) (by simp at hmx ⊢; omega))
        rw [ho1, ok.injEq] at ho1'
        have ho1v : o1.val = st0.2.2.2.val + 1 := by rw [ho1']; simpa using ho1'v
        obtain ⟨hc, hle, -⟩ := ih (s1, L1, B1, o1) st (by simp at hmx ⊢; omega) hrest
        exact ⟨by rw [hc, hc1], by simp only at hle; omega, fun _ _ => by simp only at hle; omega⟩

/-- One `NameScan::run` step inside `ReadMessage::run_stage` when `data = Names 0 left tail scan` (`left > 0`). -/
theorem run_loop_name_step (m : RM) (msg : List U8) (bytes : Slice U8) (taken : Usize)
    (rest : List U8) (left : U8) (tr : dns_message.TailRule) (c : dns_message.Compressed)
    (tbl : Dns.Table) (rend : Nat)
    (hs : m.stage = .Data) (ho : m.out = none)
    (hd : m.data = .Names 0#u8 left tr ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, c⟩)
    (hlpos : 0 < left.val)
    (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val) (h12 : 12 ≤ m.offset.val)
    (hE : m.record.data.end.val = rend) (hposlt : m.offset.val < rend) (hlim : rend ≤ msg.length)
    (hmax : rend + 1 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    match Dns.decodeName wire(msg) (DnsName.tblRead c tbl) rend m.offset.val with
    | .ok (_, e, tbl') =>
      (e < rend →
        ∃ (t1 o1 : Usize) (L' : Std.Array U8 16384#usize) (B' : Std.Array (U16 × U8) 128#usize),
          t1.val = taken.val + (e - m.offset.val) ∧ o1.val = e ∧
          TableRep L' (tbl' ++ DnsName.extra c tbl) ∧ Prior (tbl' ++ DnsName.extra c tbl) e ∧
          runLoop m bytes taken true = runLoop { m with
            lengths := L', offset := o1, labels := B',
            data := .Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
              ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, c⟩ } bytes t1 true) ∧
      (e = rend →
        ∀ fr, dns_message.DataRule.finish (.Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
            ⟨.Ok false, m.record.data.end, 0#u8, 0#u8, none, 0#usize, c⟩) = ok fr →
        ∃ (t1 : Usize) (m' : RM) (L' : Std.Array U8 16384#usize),
          t1.val = taken.val + (rend - m.offset.val) ∧
          TableRep L' (tbl' ++ DnsName.extra c tbl) ∧
          runLoop m bytes taken true = ok (t1, m') ∧
          (fr = .Ok () → Completed { m with offset := m.record.data.end, lengths := L' } m'
            (.Record (secOf m.section.val) m.record)) ∧
          (∀ err, fr = .Err err → m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed))
    | .error _ =>
      ∃ (t1 : Usize) (m' : RM), runLoop m bytes taken true = ok (t1, m') ∧
        ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
          m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed := by
  have hlnz : left ≠ 0#u8 := fun h => by rw [h] at hlpos; simp at hlpos
  have htl : taken.val + (rend - m.offset.val) ≤ bytes.val.length := by
    have := congrArg List.length hdrop
    simp only [List.length_drop, List.length_append, List.length_take] at this
    omega
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  let z := bytes.drop taken
  have hz : z.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest := by
    simp [z, Slice.getElem!_val_drop, hdrop]
  have hen : (core.num.Usize.saturating_sub m.record.data.end m.offset).val = rend - m.offset.val := by
    rw [DnsData.usize_sat_sub_val, hE]
  generalize hen' : core.num.Usize.saturating_sub m.record.data.end m.offset = en at hen
  have hmin : (core.cmp.impls.OrdUsize.min (Slice.len z) en).val = rend - m.offset.val := by
    have hlenz : (Slice.len z).val = z.val.length := rfl
    simp only [core.cmp.impls.OrdUsize.min]
    have hzl : rend - m.offset.val ≤ z.val.length := by rw [hz]; simp; omega
    split <;> rename_i h <;> simp only [UScalar.le_equiv, UScalar.lt_equiv] at h <;> omega
  obtain ⟨part, hpart, hpartv⟩ := DnsData.get_to z (core.cmp.impls.OrdUsize.min (Slice.len z) en) (by
    rw [hmin, hz]; simp; omega)
  have hpartv' : part.val = (msg.drop m.offset.val).take (rend - m.offset.val) := by
    rw [hpartv, hmin, hz, List.take_append_of_le_length (by simp; omega)]
    simp [List.take_take]
  have hpartlen : part.val.length = rend - m.offset.val := by rw [hpartv']; simp; omega
  obtain ⟨st, hfold, hout⟩ := DnsName.name_field_gen msg m.offset rend c tbl m.lengths m.labels
    hrep hprior hlim (by omega)
  obtain ⟨t, hrun, hst_off, ht_le, hopen⟩ := DnsNameRun.run_fold _ part m.offset m.lengths m.labels
    (by rw [hpartlen]; omega) st (by rw [hpartv']; exact hfold)
  have hat_true : dns_message.DataRule.at_name m.data = ok true := by
    rw [hd]; simp only [dns_message.DataRule.at_name]
    change (if left != 0#u8 then ok true else ok false) = ok true
    simp [hlnz]
  have hsat_off : (core.num.Usize.saturating_add m.offset t).val = m.offset.val + t.val := by
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    exact Nat.min_eq_right (by rw [hpartlen] at ht_le; omega)
  have hsat_tk : (core.num.Usize.saturating_add taken t).val = taken.val + t.val := by
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    exact Nat.min_eq_right (by rw [hpartlen] at ht_le; omega)
  have hst_props := nameScan_fold_props _ _ _ (by simp; omega) hfold
  have hst_comp : st.1.compressed = c := hst_props.1
  revert hout
  cases hdname : Dns.decodeName wire(msg) (DnsName.tblRead c tbl) rend m.offset.val with
  | ok r =>
    obtain ⟨nm, e, tbl'⟩ := r
    rintro ⟨hres, he, hL'⟩
    have htval : t.val = e - m.offset.val := by omega
    have hbounds : m.offset.val < e ∧ e ≤ rend ∧ Prior (tbl' ++ DnsName.extra c tbl) e := by
      have hp0 : Prior (DnsName.tblRead c tbl) m.offset.val := by
        cases c with | Allowed => exact hprior | Refused => intro x hx; simp [DnsName.tblRead] at hx
      obtain ⟨hb1, hb2, hb3⟩ := decodeName_bounds wire(msg) _ rend m.offset.val h12 hp0 nm e tbl' hdname
      refine ⟨hb1, hb2, fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact hb3 p hp
      · cases c with
        | Allowed => simp [DnsName.extra] at hp
        | Refused => have := hprior p hp; omega
    have ht_nz : t ≠ 0#usize := fun h => by
      have := congrArg UScalar.val h; rw [htval] at this; simp at this; omega
    have ht_val_nz : t.val ≠ 0 := by omega
    have ht_bne : (t != 0#usize) = true := by simp [ht_nz]
    have hdr_run : dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels =
        ok (t, .Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
          ⟨.Ok false, core.num.Usize.saturating_add m.offset t, 0#u8, 0#u8, none, 0#usize, c⟩,
          st.2.1, st.2.2.1) := by
      rw [hd]; simp [dns_message.DataRule.run_name, hrun, hres, dns_message.DataRule.name_taken,
        dns_message.NameScan.new, lift, hst_comp]
    have hloop_base : ∀ m1, dns_message.ReadMessage.run_data m z = ok (t, m1) →
        runLoop m bytes taken true = runLoop m1 bytes (core.num.Usize.saturating_add taken t) true := by
      intro m1 hrd
      conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
      have hf := DnsData.full_data m ho hs
      simp only [full] at hf
      simp [hf, DnsData.get_from bytes taken (by omega), dns_message.ReadMessage.run_stage, hs,
        hrd, ht_nz, ht_val_nz, ht_bne, lift, runLoop, z]
    constructor
    · intro hlt
      have hne : core.num.Usize.saturating_add m.offset t ≠ m.record.data.end := fun h => by
        have := congrArg UScalar.val h; rw [hsat_off, htval, hE] at this; omega
      have hrd : dns_message.ReadMessage.run_data m z = ok (t, { m with
          lengths := st.2.1, offset := core.num.Usize.saturating_add m.offset t, labels := st.2.2.1,
          data := .Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
            ⟨.Ok false, core.num.Usize.saturating_add m.offset t, 0#u8, 0#u8, none, 0#usize, c⟩ }) := by
        simp [dns_message.ReadMessage.run_data, hen', hat_true, lift, hpart, hdr_run, hne,
          dns_message.ReadMessage.settle]
      refine ⟨core.num.Usize.saturating_add taken t, core.num.Usize.saturating_add m.offset t,
        st.2.1, st.2.2.1, by rw [hsat_tk, htval], by rw [hsat_off, htval]; omega, hL', hbounds.2.2,
        hloop_base _ hrd⟩
    · intro heq fr hfr
      have hsame : core.num.Usize.saturating_add m.offset t = m.record.data.end :=
        UScalar.eq_of_val_eq (by rw [hsat_off, htval, heq, hE]; omega)
      let mMid : RM := { m with
        lengths := st.2.1, offset := m.record.data.end, labels := st.2.2.1,
        data := .Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
          ⟨.Ok false, m.record.data.end, 0#u8, 0#u8, none, 0#usize, c⟩ }
      obtain ⟨res, m1, hrec, hok1, herr1⟩ := record_done_spec mMid hs1 hs3 hcnt fr hfr
      have hrd_settle : dns_message.ReadMessage.run_data m z = (do
          let m2 ← dns_message.ReadMessage.settle m1 res
          ok (t, m2)) := by
        simp [dns_message.ReadMessage.run_data, hen', hat_true, lift, hpart, hdr_run, hsame, hrec, mMid]
      rcases fr with u | err
      · obtain ⟨hres1, hcomp1⟩ := hok1 rfl; subst hres1
        have hrd : dns_message.ReadMessage.run_data m z = ok (t, m1) := by
          rw [hrd_settle]; simp [dns_message.ReadMessage.settle]
        obtain ⟨_, hout1⟩ := hcomp1.out_eq
        refine ⟨core.num.Usize.saturating_add taken t, m1, st.2.1, by rw [hsat_tk, htval, heq], hL',
          by rw [hloop_base m1 hrd, DnsData.loop_out m1 bytes _ _ hout1],
          fun _ => hcomp1, fun _ h => by cases h⟩
      · obtain ⟨hres1, hm1⟩ := herr1 err rfl; subst hres1; subst hm1
        have hrd : dns_message.ReadMessage.run_data m z =
            ok (t, { mMid with stage := .Done, out := some (.Err err) }) := by
          rw [hrd_settle]; simp [dns_message.ReadMessage.settle]
        refine ⟨core.num.Usize.saturating_add taken t, { mMid with stage := .Done, out := some (.Err err) },
          st.2.1, by rw [hsat_tk, htval, heq], hL',
          by rw [hloop_base _ hrd, DnsData.loop_out _ bytes _ _ rfl],
          (fun h => by cases h), fun e' h => by cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | error _ =>
    intro hne
    rcases hst_r : st.1.result with (_ | _) | err
    · -- `Ok false`: ran out of bytes at `rend` -> `record_done` -> `finish` fails because `left ≠ 0`!
      have ht_all : t.val = rend - m.offset.val := by rw [hopen hst_r, hpartlen]
      have ht_nz : t ≠ 0#usize := fun h => by
        have := congrArg UScalar.val h; rw [ht_all] at this; simp at this; omega
      have ht_val_nz : t.val ≠ 0 := by omega
      have ht_bne : (t != 0#usize) = true := by simp [ht_nz]
      have hsame : core.num.Usize.saturating_add m.offset t = m.record.data.end :=
        UScalar.eq_of_val_eq (by rw [hsat_off, ht_all, hE]; omega)
      have hdr_run : dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels =
          ok (t, .Names 0#u8 left tr st.1, st.2.1, st.2.2.1) := by
        rw [hd]; simp [dns_message.DataRule.run_name, hrun, hst_r]
      let mMid : RM := { m with
        lengths := st.2.1, offset := m.record.data.end, labels := st.2.2.1,
        data := .Names 0#u8 left tr st.1 }
      have hfin : dns_message.DataRule.finish mMid.data = ok (.Err .Rdata) := by
        simp [mMid, dns_message.DataRule.finish, hlnz]
      obtain ⟨res, m1, hrec, -, herr1⟩ := record_done_spec mMid hs1 hs3 hcnt (.Err .Rdata) hfin
      obtain ⟨hres1, hm1⟩ := herr1 .Rdata rfl; subst hres1; subst hm1
      let mErr : RM := { mMid with stage := .Done, out := some (.Err .Rdata) }
      have hrd : dns_message.ReadMessage.run_data m z = ok (t, mErr) := by
        simp [dns_message.ReadMessage.run_data, hen', hat_true, lift, hpart, hdr_run, hsame, hrec,
          dns_message.ReadMessage.settle, mMid, mErr]
      have hstep : runLoop m bytes taken true =
          runLoop mErr bytes (core.num.Usize.saturating_add taken t) true := by
        conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        have hf := DnsData.full_data m ho hs
        simp only [full] at hf
        simp [hf, DnsData.get_from bytes taken (by omega), dns_message.ReadMessage.run_stage, hs,
          hrd, ht_nz, ht_val_nz, ht_bne, lift, runLoop, z]
      exact ⟨core.num.Usize.saturating_add taken t, mErr,
        by rw [hstep, DnsData.loop_out mErr bytes _ _ rfl], .Rdata, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact absurd hst_r hne
    · -- `Err err`: `run_name` produces `DataRule.Failed err` -> settles to `Err err`!
      have hlt_off : m.offset.val < st.2.2.2.val :=
        hst_props.2.2 rfl (by intro hnil; have := congrArg List.length hnil; simp at this; omega)
      have ht_val_nz : t.val ≠ 0 := by omega
      have ht_nz : t ≠ 0#usize := fun h => ht_val_nz (by rw [h]; rfl)
      have ht_bne : (t != 0#usize) = true := by simp [ht_nz]
      have hdr_run : dns_message.DataRule.run_name m.data part m.offset m.lengths m.labels =
          ok (t, .Failed err, st.2.1, st.2.2.1) := by
        rw [hd]; simp [dns_message.DataRule.run_name, hrun, hst_r]
      let mErr : RM := { m with
        lengths := st.2.1, offset := core.num.Usize.saturating_add m.offset t,
        labels := st.2.2.1, data := .Failed err, stage := .Done, out := some (.Err err) }
      have hrd : dns_message.ReadMessage.run_data m z = ok (t, mErr) := by
        simp [dns_message.ReadMessage.run_data, hen', hat_true, lift, hpart, hdr_run,
          dns_message.ReadMessage.settle, mErr]
      have hstep : runLoop m bytes taken true =
          runLoop mErr bytes (core.num.Usize.saturating_add taken t) true := by
        conv_lhs => rw [runLoop, dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run_loop]
        have hf := DnsData.full_data m ho hs
        simp only [full] at hf
        simp [hf, DnsData.get_from bytes taken (by omega), dns_message.ReadMessage.run_stage, hs,
          hrd, ht_nz, ht_val_nz, ht_bne, lift, runLoop, z]
      exact ⟨core.num.Usize.saturating_add taken t, mErr,
        by rw [hstep, DnsData.loop_out mErr bytes _ _ rfl], err, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `DataRule::Names` with `skip = 0` and any `left` names followed by `tr`:
connects `ReadMessage::run` directly to `Dns.decodeRDataNames` followed by `TailRule`! -/
theorem loop_names_zero_skip (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (tr : dns_message.TailRule) (c : dns_message.Compressed)
    (tailSpec : Nat → Prop)
    (htail_empty : ∀ fr, dns_message.TailRule.finish tr = ok fr → (fr = .Ok () ↔ tailSpec rend))
    (htail_nonempty : ∀ (m : RM) (taken : Usize) (sc : dns_message.NameScan),
      m.stage = .Data → m.out = none → m.data = .Names 0#u8 0#u8 tr sc →
      m.record.data.end.val = rend → m.offset.val < rend →
      bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        DataOutcome m m' ((msg.drop m.offset.val).take (rend - m.offset.val)) t taken
          (tailSpec m.offset.val) m.lengths)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max) :
    ∀ (k : Nat) (left : U8), left.val = k →
    ∀ (m : RM) (taken : Usize) (tbl : Dns.Table),
      m.stage = .Data → m.out = none →
      m.data = .Names 0#u8 left tr ⟨.Ok false, m.offset, 0#u8, 0#u8, none, 0#usize, c⟩ →
      TableRep m.lengths tbl → Prior tbl m.offset.val → 12 ≤ m.offset.val →
      m.record.data.end.val = rend → m.offset.val < rend →
      bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        match Dns.decodeRDataNames wire(msg) (compBool c)
            rend k m.offset.val tbl with
        | .ok (_, p, tbl') =>
          (tailSpec p → t.val = taken.val + (rend - m.offset.val) ∧
            ∃ L', TableRep L' tbl' ∧
              Completed { m with offset := m.record.data.end, lengths := L' } m'
                (.Record (secOf m.section.val) m.record)) ∧
          (¬ tailSpec p → ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed)
        | .error _ =>
          ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed := by
  have htr_c : ∀ t0, DnsName.tblRead c t0 = (if compBool c then t0 else []) := fun t0 => by
    cases c <;> rfl
  have hex_c : ∀ e0 t0, e0 ++ DnsName.extra c t0 = (if compBool c then e0 else e0 ++ t0) := fun e0 t0 => by
    cases c <;> simp [DnsName.extra, compBool]
  intro k
  induction k with
  | zero =>
    intro left hl m taken tbl hs ho hd hrep hprior h12 hE hlt hdrop hs1 hs3 hcnt
    have hl0 : left = 0#u8 := UScalar.eq_of_val_eq (by simpa using hl)
    subst hl0
    obtain ⟨t, m', hrun, hok, herr⟩ := htail_nonempty m taken _ hs ho hd hE hlt hdrop hs1 hs3 hcnt
    refine ⟨t, m', hrun, ?_⟩
    simp only [Dns.decodeRDataNames, pure, Except.pure]
    refine ⟨fun hts => ?_, herr⟩
    obtain ⟨ht, hcomp⟩ := hok hts
    exact ⟨by simp at ht; omega, m.lengths, hrep, hcomp⟩
  | succ k ih =>
    intro left hl m taken tbl hs ho hd hrep hprior h12 hE hlt hdrop hs1 hs3 hcnt
    have hstep := run_loop_name_step m msg bytes taken rest left tr c tbl rend hs ho hd (by omega)
      hrep hprior h12 hE hlt hlim hmax hdrop hs1 hs3 hcnt
    revert hstep
    cases hdn : Dns.decodeName wire(msg) (DnsName.tblRead c tbl) rend m.offset.val with
    | error err =>
      intro hstep
      obtain ⟨t, m', hrun, herr⟩ := hstep
      refine ⟨t, m', hrun, ?_⟩
      simp only [Dns.decodeRDataNames, ← htr_c, hdn, Bind.bind, Except.bind]
      exact herr
    | ok r =>
      obtain ⟨nm, e, entries⟩ := r
      rintro ⟨hmore, hend⟩
      have hbounds : m.offset.val < e ∧ e ≤ rend := by
        have hp0 : Prior (DnsName.tblRead c tbl) m.offset.val := by
          cases c
          · exact hprior
          · intro x hx; simp [DnsName.tblRead] at hx
        have h := decodeName_bounds wire(msg) _ rend m.offset.val h12 hp0 nm e entries hdn
        exact ⟨h.1, h.2.1⟩
      by_cases her : e < rend
      · obtain ⟨t1, o1, L1, B1, ht1, ho1, hrep1, hprior1, hstep1⟩ := hmore her
        have hsub : (core.num.U8.saturating_sub left 1#u8).val = k := by
          rw [DnsName.u8_sat_sub_val, hl]; simp
        have hdrop1 : bytes.val.drop t1.val = (msg.drop o1.val).take (rend - o1.val) ++ rest := by
          rw [ht1, ← List.drop_drop, hdrop, List.drop_append_of_le_length (by simp; omega),
            List.drop_take, List.drop_drop, show m.offset.val + (e - m.offset.val) = e by omega,
            show rend - m.offset.val - (e - m.offset.val) = rend - e by omega, ho1]
        obtain ⟨tf, mf, hloop, hout⟩ := ih (core.num.U8.saturating_sub left 1#u8) hsub
          { m with
            lengths := L1, offset := o1, labels := B1,
            data := .Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
              ⟨.Ok false, o1, 0#u8, 0#u8, none, 0#usize, c⟩ } t1 (entries ++ DnsName.extra c tbl)
          hs ho rfl hrep1 (by simp only; rw [ho1]; exact hprior1) (by simp only; omega) hE (by simp only; omega) hdrop1 hs1 hs3 hcnt
        refine ⟨tf, mf, by rw [hstep1, hloop], ?_⟩
        simp only [Dns.decodeRDataNames, ← htr_c, ← hex_c, hdn, Bind.bind, Except.bind]
        simp only [ho1] at hout
        revert hout
        cases Dns.decodeRDataNames wire(msg) (compBool c) rend k e (entries ++ DnsName.extra c tbl) with
        | error _ => exact id
        | ok r2 =>
          obtain ⟨ns, p, tbl2⟩ := r2
          rintro ⟨hok2, herr2⟩
          refine ⟨fun hts => ?_, herr2⟩
          obtain ⟨htf, L2, hrep2, hcomp2⟩ := hok2 hts
          exact ⟨by omega, L2, hrep2, hcomp2⟩
      · have heq : e = rend := by omega
        have hsub : (core.num.U8.saturating_sub left 1#u8).val = k := by
          rw [DnsName.u8_sat_sub_val, hl]; simp
        cases k with
        | zero =>
          have hsub0 : core.num.U8.saturating_sub left 1#u8 = 0#u8 :=
            UScalar.eq_of_val_eq (by simpa using hsub)
          obtain ⟨fr, hfr⟩ := tail_finish_ok tr
          have hfin : dns_message.DataRule.finish (.Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
              ⟨.Ok false, m.record.data.end, 0#u8, 0#u8, none, 0#usize, c⟩) = ok fr := by
            simp [dns_message.DataRule.finish, hsub0, hfr]
          obtain ⟨t1, m', L1, ht1, hrep1, hrun1, hok1, herr1⟩ := hend heq fr hfin
          refine ⟨t1, m', hrun1, ?_⟩
          simp only [Dns.decodeRDataNames, ← htr_c, ← hex_c, hdn, Bind.bind, Except.bind, pure, Except.pure, heq]
          rcases fr with u | err
          · have hts : tailSpec rend := (htail_empty (.Ok ()) hfr).mp rfl
            exact ⟨fun _ => ⟨ht1, L1, hrep1, hok1 rfl⟩, fun h => absurd hts h⟩
          · have hnts : ¬ tailSpec rend := fun h => by
              have := (htail_empty (.Err err) hfr).mpr h; cases this
            exact ⟨fun h => absurd h hnts, fun _ => ⟨err, herr1 err rfl⟩⟩
        | succ k' =>
          have hsubnz : core.num.U8.saturating_sub left 1#u8 ≠ 0#u8 := fun h => by
            rw [h] at hsub; simp at hsub
          have hfin : dns_message.DataRule.finish (.Names 0#u8 (core.num.U8.saturating_sub left 1#u8) tr
              ⟨.Ok false, m.record.data.end, 0#u8, 0#u8, none, 0#usize, c⟩) = ok (.Err .Rdata) := by
            simp [dns_message.DataRule.finish, hsubnz]
          obtain ⟨t1, m', L1, ht1, -, hrun1, -, herr1⟩ := hend heq (.Err .Rdata) hfin
          refine ⟨t1, m', hrun1, ?_⟩
          have hfail : ∀ t0, Dns.decodeName wire(msg) t0 rend rend = .error .nameOutOfBounds := fun t0 => by
            rw [DnsName.decodeName_eq, Dns.readLabels]; simp
          simp only [Dns.decodeRDataNames, ← htr_c, hdn, Bind.bind, Except.bind, heq, hfail]
          exact ⟨.Rdata, herr1 .Rdata rfl⟩

/-- `DataRule::Names` with arbitrary `skip` followed by `left` names and `tr`. -/
theorem loop_names_gen (msg : List U8) (bytes : Slice U8) (rest : List U8) (rend : Nat)
    (skip left : U8) (tr : dns_message.TailRule) (c : dns_message.Compressed)
    (tailSpec : Nat → Prop)
    (htail_empty : ∀ fr, dns_message.TailRule.finish tr = ok fr → (fr = .Ok () ↔ tailSpec rend))
    (htail_nonempty : ∀ (m : RM) (taken : Usize) (sc : dns_message.NameScan),
      m.stage = .Data → m.out = none → m.data = .Names 0#u8 0#u8 tr sc →
      m.record.data.end.val = rend → m.offset.val < rend →
      bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest →
      1 ≤ m.section.val → m.section.val ≤ 3 → m.counts.val[m.section.val]! ≠ 0#u16 →
      ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
        DataOutcome m m' ((msg.drop m.offset.val).take (rend - m.offset.val)) t taken
          (tailSpec m.offset.val) m.lengths)
    (m : RM) (taken : Usize) (tbl : Dns.Table) (s0 : Usize)
    (hs0 : s0.val = m.offset.val + skip.val)
    (hs : m.stage = .Data) (ho : m.out = none)
    (hd : m.data = .Names skip left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩)
    (hrep : TableRep m.lengths tbl) (hprior : Prior tbl m.offset.val) (h12 : 12 ≤ m.offset.val)
    (hE : m.record.data.end.val = rend) (hlt : m.offset.val < rend)
    (hlim : rend ≤ msg.length) (hmax : rend + 1 ≤ Usize.max)
    (hdrop : bytes.val.drop taken.val = (msg.drop m.offset.val).take (rend - m.offset.val) ++ rest)
    (hs1 : 1 ≤ m.section.val) (hs3 : m.section.val ≤ 3)
    (hcnt : m.counts.val[m.section.val]! ≠ 0#u16) :
    ∃ t m', runLoop m bytes taken true = ok (t, m') ∧
      if m.offset.val + skip.val ≤ rend then
        match Dns.decodeRDataNames wire(msg) (compBool c)
            rend left.val (m.offset.val + skip.val) tbl with
        | .ok (_, p, tbl') =>
          (tailSpec p → t.val = taken.val + (rend - m.offset.val) ∧
            ∃ L', TableRep L' tbl' ∧
              Completed { m with offset := m.record.data.end, lengths := L' } m'
                (.Record (secOf m.section.val) m.record)) ∧
          (¬ tailSpec p → ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed)
        | .error _ =>
          ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
            m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed
      else
        ∃ err, m'.out = some (.Err err) ∧ m'.stage = .Done ∧
          m'.opt_seen = m.opt_seen ∧ m'.section = m.section ∧ m'.have = m.have ∧ m'.fixed = m.fixed := by
  by_cases hsk0 : skip = 0#u8
  · subst hsk0
    have hs0e : s0 = m.offset := UScalar.eq_of_val_eq (by simpa using hs0)
    subst hs0e
    obtain ⟨t, m', hrun, hout⟩ := loop_names_zero_skip msg bytes rest rend tr c tailSpec
      htail_empty htail_nonempty hlim hmax left.val left rfl m taken tbl hs ho hd hrep hprior
      h12 hE hlt hdrop hs1 hs3 hcnt
    refine ⟨t, m', hrun, ?_⟩
    simp only [show (0#u8 : U8).val = 0 from rfl, Nat.add_zero, show m.offset.val ≤ rend by omega, ↓reduceIte]
    exact hout
  · have hskpos : 0 < skip.val := by
      rcases Nat.eq_zero_or_pos skip.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hsk0
      · exact h
    let y := (msg.drop m.offset.val).take (rend - m.offset.val)
    have hylen : y.length = rend - m.offset.val := by simp [y]; omega
    let rl : Usize := UScalar.cast .Usize skip
    have hrlv : rl.val = skip.val := u8_to_usize_val skip
    have hrl : dns_message.DataRule.run_length m.data = ok rl := by
      rw [hd]
      have hne0 : rl ≠ 0#usize := fun h => by
        have := congrArg UScalar.val h; rw [hrlv] at this; simp at this; omega
      simp [dns_message.DataRule.run_length, hsk0, lift, rl, hne0]
    let cnt := min skip.val y.length
    have hcnt0 : 0 < cnt := by simp only [cnt]; omega
    have hsk255 : skip.val < 256 := by scalar_tac
    let sk1 : U8 := mkU8 (skip.val - (cnt - 1))
    have hsk1v : sk1.val = skip.val - (cnt - 1) := mkU8_val _ (by omega)
    have hsk1nz : sk1 ≠ 0#u8 := fun h => by
      have := congrArg UScalar.val h; rw [hsk1v] at this; simp at this; omega
    let sk2 : U8 := core.num.U8.saturating_sub sk1 1#u8
    have hsk2v : sk2.val = skip.val - cnt := by rw [DnsName.u8_sat_sub_val, hsk1v]; simp; omega
    have hsk_fn : ∀ sk : Usize, sk.val = min rl.val y.length - 1 →
        dns_message.DataRule.skip m.data sk =
          ok (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) := by
      intro sk hsk
      have heq : core.num.U8.saturating_sub skip (UScalar.cast .U8 sk) = sk1 := by
        apply UScalar.eq_of_val_eq
        rw [DnsName.u8_sat_sub_val, u8_cast_val sk (by rw [hsk, hrlv]; omega), hsk, hrlv, hsk1v]
      rw [hd]; simp [dns_message.DataRule.skip, hsk0, lift, heq]
    have hpb : ∀ (x : U8) (o : Usize),
        dns_message.DataRule.plain_byte (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) x o =
          ok (.Ok (), .Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) := by
      intro x o; simp [dns_message.DataRule.plain_byte, hsk1nz, lift, sk2]
    have hna_gen : ∀ (sk l : U8) (t : dns_message.TailRule) (sc : dns_message.NameScan),
        sk ≠ 0#u8 → dns_message.DataRule.at_name (.Names sk l t sc) = ok false := by
      intro sk l t sc hne; simp only [dns_message.DataRule.at_name]; split
      · exact absurd rfl hne
      · rfl
    have hna : dns_message.DataRule.at_name m.data = ok false := by rw [hd]; exact hna_gen _ _ _ _ hsk0
    have hna1 : dns_message.DataRule.at_name (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) = ok false :=
      hna_gen _ _ _ _ hsk1nz
    obtain ⟨i30, hi30⟩ : ∃ i30 : Usize, i30.val = m.offset.val + (cnt - 1) :=
      ⟨mkUsize (m.offset.val + (cnt - 1)), mkUsize_val _ (by omega)⟩
    by_cases hlt_sk : m.offset.val + skip.val < rend
    · have hcnt_eq : cnt = skip.val := Nat.min_eq_left (by omega)
      have hsk2z : sk2 = 0#u8 := UScalar.eq_of_val_eq (by rw [hsk2v, hcnt_eq]; simp)
      obtain ⟨v, hvv, hm1⟩ := (rbyte_plain { m with offset := i30, data := .Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩ }
        (y[cnt - 1]'(by omega)) (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) hs ho
        (by simp only; rw [hi30]; omega)
        (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) hna1 _ (hpb _ _))).2.1
        (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hE]; omega)
      simp only at hvv
      have hvs0 : v = s0 := UScalar.eq_of_val_eq (by rw [hvv, hi30, hcnt_eq, hs0]; omega)
      obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
        (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) _ hs ho hdrop
        (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) hna hrl (by omega) hsk_fn
        (fun i3 hi3 => by
          have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
          rw [this]; simpa [hrlv] using hm1)
      have hcnt_rl : min rl.val y.length = skip.val := by rw [hrlv]; exact hcnt_eq
      have hdrop1 : bytes.val.drop t1.val = (msg.drop v.val).take (rend - v.val) ++ rest := by
        rw [ht1, hcnt_rl, ← List.drop_drop, hdrop, List.drop_append_of_le_length (by rw [hylen]; omega),
          List.drop_take, List.drop_drop, show v.val = m.offset.val + skip.val by omega,
          show rend - m.offset.val - skip.val = rend - (m.offset.val + skip.val) by omega]
      obtain ⟨tf, mf, hloop, hout⟩ := loop_names_zero_skip msg bytes rest rend tr c tailSpec
        htail_empty htail_nonempty hlim hmax left.val left rfl
        { m with offset := v, data := .Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩ }
        t1 tbl hs ho (by rw [hsk2z, hvs0]) hrep (fun e he => by simp only; have := hprior e he; omega)
        (by simp only; omega) hE (by simp only; omega) hdrop1 hs1 hs3 hcnt
      refine ⟨tf, mf, by rw [hstep, hloop], ?_⟩
      simp only [show m.offset.val + skip.val ≤ rend by omega, ↓reduceIte]
      simp only [show v.val = m.offset.val + skip.val by omega] at hout
      revert hout
      cases Dns.decodeRDataNames wire(msg) (compBool c) rend left.val (m.offset.val + skip.val) tbl with
      | error _ => exact id
      | ok r2 =>
        obtain ⟨ns, p, tbl2⟩ := r2
        rintro ⟨hok2, herr2⟩
        refine ⟨fun hts => ?_, herr2⟩
        obtain ⟨htf, L2, hrep2, hcomp2⟩ := hok2 hts
        exact ⟨by rw [htf, ht1, hcnt_rl]; omega, L2, hrep2, hcomp2⟩
    · by_cases heq_sk : m.offset.val + skip.val = rend
      · have hcnt_eq : cnt = y.length := Nat.min_eq_right (by omega)
        have hsk2z : sk2 = 0#u8 := UScalar.eq_of_val_eq (by rw [hsk2v, hcnt_eq, hylen]; simp; omega)
        cases hlf : left.val with
        | zero =>
          have hlf0 : left = 0#u8 := UScalar.eq_of_val_eq (by simpa using hlf)
          obtain ⟨fr, hfr⟩ := tail_finish_ok tr
          have hfin : dns_message.DataRule.finish (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) = ok fr := by
            simp [dns_message.DataRule.finish, hsk2z, hlf0, hfr]
          obtain ⟨m1, hm1, hok1, herr1⟩ := (rbyte_plain { m with offset := i30, data := .Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩ }
            (y[cnt - 1]'(by omega)) (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) hs ho
            (by simp only; rw [hi30]; omega)
            (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) hna1 _ (hpb _ _))).2.2
            (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hylen, hE]; omega) hs1 hs3 hcnt fr hfin
          obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
            (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) m1 hs ho hdrop
            (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) hna hrl (by omega) hsk_fn
            (fun i3 hi3 => by
              have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
              rw [this]; simpa [hrlv] using hm1)
          rcases fr with u | err
          · have hcomp := hok1 rfl
            obtain ⟨_, hout1⟩ := hcomp.out_eq
            have hts : tailSpec rend := (htail_empty (.Ok ()) hfr).mp rfl
            refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1], ?_⟩
            simp only [heq_sk, le_refl, ↓reduceIte, Dns.decodeRDataNames, pure, Except.pure]
            exact ⟨fun _ => ⟨by rw [ht1, hrlv, show min skip.val y.length = y.length from hcnt_eq, hylen], m.lengths, hrep, hcomp⟩, fun h => absurd hts h⟩
          · obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 err rfl
            have hnts : ¬ tailSpec rend := fun h => by
              have := (htail_empty (.Err err) hfr).mpr h; cases this
            refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1], ?_⟩
            simp only [heq_sk, le_refl, ↓reduceIte, Dns.decodeRDataNames, pure, Except.pure]
            exact ⟨fun h => absurd h hnts, fun _ => ⟨err, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩⟩
        | succ k' =>
          have hlfnz : left ≠ 0#u8 := fun h => by rw [h] at hlf; simp at hlf
          have hfin : dns_message.DataRule.finish (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) = ok (.Err .Rdata) := by
            simp [dns_message.DataRule.finish, hsk2z, hlfnz]
          obtain ⟨m1, hm1, -, herr1⟩ := (rbyte_plain { m with offset := i30, data := .Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩ }
            (y[cnt - 1]'(by omega)) (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) hs ho
            (by simp only; rw [hi30]; omega)
            (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) hna1 _ (hpb _ _))).2.2
            (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hylen, hE]; omega) hs1 hs3 hcnt (.Err .Rdata) hfin
          obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata rfl
          obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
            (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) m1 hs ho hdrop
            (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) hna hrl (by omega) hsk_fn
            (fun i3 hi3 => by
              have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
              rw [this]; simpa [hrlv] using hm1)
          have hfail : Dns.decodeName wire(msg) (if compBool c then tbl else []) rend rend =
              .error .nameOutOfBounds := by rw [DnsName.decodeName_eq, Dns.readLabels]; simp
          refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1], ?_⟩
          simp only [heq_sk, le_refl, ↓reduceIte, Dns.decodeRDataNames, hfail, Bind.bind, Except.bind]
          exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩
      · -- `m.offset.val + skip.val > rend`: runs out of bytes before skip finishes!
        have hcnt_eq : cnt = y.length := Nat.min_eq_right (by omega)
        have hsk2nz : sk2 ≠ 0#u8 := fun h => by
          have := congrArg UScalar.val h; rw [hsk2v, hcnt_eq, hylen] at this; simp at this; omega
        have hfin : dns_message.DataRule.finish (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) = ok (.Err .Rdata) := by
          simp [dns_message.DataRule.finish, hsk2nz]
        obtain ⟨m1, hm1, -, herr1⟩ := (rbyte_plain { m with offset := i30, data := .Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩ }
          (y[cnt - 1]'(by omega)) (.Names sk2 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) hs ho
          (by simp only; rw [hi30]; omega)
          (data_byte_of_plain _ _ _ _ _ _ (fun _ h => by cases h) hna1 _ (hpb _ _))).2.2
          (fun _ h => by cases h) (by simp only; rw [hi30, hcnt_eq, hylen, hE]; omega) hs1 hs3 hcnt (.Err .Rdata) hfin
        obtain ⟨hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩ := herr1 .Rdata rfl
        obtain ⟨t1, ht1, hstep⟩ := run_loop_plain_step m bytes taken y rest rl
          (.Names sk1 left tr ⟨.Ok false, s0, 0#u8, 0#u8, none, 0#usize, c⟩) m1 hs ho hdrop
          (by omega) (by rw [hE, hylen]; omega) (by rw [hylen]; omega) hna hrl (by omega) hsk_fn
          (fun i3 hi3 => by
            have : i3 = i30 := UScalar.eq_of_val_eq (by rw [hi3, hi30, hrlv])
            rw [this]; simpa [hrlv] using hm1)
        refine ⟨t1, m1, by rw [hstep, DnsData.loop_out m1 bytes t1 _ hout1], ?_⟩
        simp only [show ¬ m.offset.val + skip.val ≤ rend by omega, ↓reduceIte]
        exact ⟨.Rdata, hout1, hst1', hopt1, hsec1, hhv1, hfx1⟩


end DnsRData
