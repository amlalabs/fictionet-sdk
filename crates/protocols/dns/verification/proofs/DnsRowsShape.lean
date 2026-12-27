import FictionetProtoDns
import Library
import Dns.Facts.ProtoSpec
import DnsFraming
import DnsMessage

/-! # Shape lemmas for the per-rule DNS codec rows

The rows of `ProtoDnsAcceptance.lean` that are not covered by the whole-message
theorems themselves fall into three shapes. One lemma per shape here; each
row theorem (`DnsRowsReader`, `DnsRowsFraming`) is that lemma applied to the
rule.

* **Acceptance of the reader** (`accepts_iff`): `ReadMessage`, run over a
  message to its end, ends with no error, having read every octet and given
  at least one event, exactly when `Dns.decodeLenient` decodes the message.
  Rules that say what a receiver may pass on (RFC 6891 5 and 6.2.6) or must
  refuse (RFC 6891 6.1.1 and 7) are this set of messages, or its complement.
* **OPT obligations of a decodable message** (`lenient_optScan`): a message
  `Dns.decodeLenient` decodes has at most one OPT record and no OPT problem
  in `Dns.optScan true`, so it obliges no FORMERR (`Dns.MustReplyFormErr`).
* **Frames on a stream** (`frames_loop`, `tcpFrame_whole`): reading
  frames with `StreamMessage::parse` until it gives `None` takes up exactly
  `(Dns.deframe s).1` and leaves `(Dns.deframe s).2`; one frame written by
  `StreamMessage::write_to_prefix` is one whole frame for `Dns.deframe`. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsRowsShape

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-! ## The reader accepts exactly what `decodeLenient` decodes -/

/-- `ReadMessage`, run over `msg` octet by octet as `read_message_rfc` runs
it, ends with no error, at the end of `msg`, having given an event. -/
def Accepts (msg : Slice U8) : Prop :=
  ∃ p0 posF pF evs, dns_message.Message.parser = ok p0 ∧
    List.foldlM (DnsMessage.parseStep msg) (0#usize, p0, [], none, false)
      (List.range (msg.val.length + 2)) = ok (posF, pF, evs, none, true) ∧
    posF.val = msg.val.length ∧ evs ≠ []

/-- **Shape 1.** The reader accepts exactly the messages `Dns.decodeLenient`
decodes (RFC 1035 4.1, RFC 3597, RFC 6891 6.1). -/
theorem accepts_iff (msg : Slice U8) (hmax : msg.val.length + 65600 ≤ Usize.max) :
    Accepts msg ↔ ∃ m, Dns.decodeLenient wire(msg.val) = .ok m := by
  obtain ⟨p0, posF, pF, evs, errOpt, hp0, hfold, -, hdec, -, -⟩ :=
    DnsMessage.parse_message_full msg hmax
  constructor
  · rintro ⟨p0', posF', pF', evs', hp0', hfold', hpos', hevs'⟩
    rw [hp0, ok.injEq] at hp0'
    subst hp0'
    rw [hfold, ok.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hfold'
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hfold'
    cases hd : Dns.decodeLenient wire(msg.val) with
    | ok m => exact ⟨m, rfl⟩
    | error e =>
      rw [hd] at hdec
      rcases hdec with h | h | h
      · simp at h
      · exact absurd hpos' h
      · exact absurd h hevs'
  · rintro ⟨m, hm⟩
    rw [hm] at hdec
    obtain ⟨he, hp, h, evsQ, evsAn, evsNs, evsAr, hevs, -⟩ := hdec
    subst he
    refine ⟨p0, posF, pF, evs, hp0, hfold, hp, ?_⟩
    rw [hevs]
    exact List.cons_ne_nil _ _

/-! ## OPT obligations of a message `decodeLenient` decodes -/

/-- Where all `k` records of a section decode, the section has an OPT
problem exactly when it is not the additional section and holds an OPT
record (RFC 6891 6.1.1). -/
theorem scanSection_problem_of_ok (M : Dns.Bytes) (opq inAdd : Bool) :
    ∀ (k : Nat) (tbl : Dns.Table) (pos : Nat) (rs : List Dns.AdditionalRecord) (e : Nat)
      (tbl' : Dns.Table),
      Dns.decodeRecords M opq k tbl pos = .ok (rs, e, tbl') →
      (Dns.scanSection M opq inAdd k tbl pos).2.1 = (!inAdd && decide (0 < Dns.optCount rs)) := by
  intro k; induction k with
  | zero =>
    intro tbl pos rs e tbl' h
    simp only [Dns.decodeRecords, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [Dns.scanSection, Dns.optCount]
  | succ k ih =>
    intro tbl pos rs e tbl' h
    simp only [Dns.decodeRecords, Bind.bind, Except.bind] at h
    cases h1 : Dns.decodeRecord M opq tbl pos with
    | error _ => rw [h1] at h; cases h
    | ok r1 =>
      obtain ⟨rec, p1, t1⟩ := r1
      rw [h1] at h; simp only at h
      cases h2 : Dns.decodeRecords M opq k t1 p1 with
      | error _ => rw [h2] at h; cases h
      | ok r2 =>
        obtain ⟨rs2, e2, t2⟩ := r2
        rw [h2] at h; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hb := ih t1 p1 rs2 e2 t2 h2
        unfold Dns.scanSection
        rw [h1]
        cases rec <;> cases inAdd <;> simp [Dns.optCount, hb]

/-- **Shape 2.** A message `Dns.decodeLenient` decodes has at most one OPT
record and no OPT problem (RFC 6891 6.1.1 and 7). -/
theorem lenient_optScan (b : Dns.Bytes) (m : Dns.Message) (h : Dns.decodeLenient b = .ok m) :
    (Dns.optScan true b).count ≤ 1 ∧ (Dns.optScan true b).problem = false := by
  unfold Dns.decodeLenient Dns.decodeWith at h
  by_cases h12 : b.length < 12
  · simp [h12, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  simp only [h12, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hq : Dns.decodeQuestions b (Dns.be16 b 4) [] 12 with
  | error _ => rw [hq] at h; cases h
  | ok v1 =>
    obtain ⟨qs, p1, t1⟩ := v1
    rw [hq] at h; simp only at h
    cases han : Dns.decodeRecords b true (Dns.be16 b 6) t1 p1 with
    | error _ => rw [han] at h; cases h
    | ok v2 =>
      obtain ⟨an, p2, t2⟩ := v2
      rw [han] at h; simp only at h
      cases hpan : Dns.plainRRs an with
      | error _ => rw [hpan] at h; cases h
      | ok an' =>
        rw [hpan] at h; simp only at h
        cases hns : Dns.decodeRecords b true (Dns.be16 b 8) t2 p2 with
        | error _ => rw [hns] at h; cases h
        | ok v3 =>
          obtain ⟨ns, p3, t3⟩ := v3
          rw [hns] at h; simp only at h
          cases hpns : Dns.plainRRs ns with
          | error _ => rw [hpns] at h; cases h
          | ok ns' =>
            rw [hpns] at h; simp only at h
            cases har : Dns.decodeRecords b true (Dns.be16 b 10) t3 p3 with
            | error _ => rw [har] at h; cases h
            | ok v4 =>
              obtain ⟨ar, p4, t4⟩ := v4
              rw [har] at h; simp only at h
              have hc : ¬ Dns.optCount ar > 1 := by
                intro hc
                simp [hc, throw, throwThe, MonadExceptOf.throw] at h
              have h0an : Dns.optCount an = 0 := (DnsMessage.plainRRs_ok_iff an).mp ⟨an', hpan⟩
              have h0ns : Dns.optCount ns = 0 := (DnsMessage.plainRRs_ok_iff ns).mp ⟨ns', hpns⟩
              obtain ⟨hc1, hr1⟩ := DnsMessage.scanSection_of_ok b true false _ _ _ _ _ _ han
              obtain ⟨hc2, hr2⟩ := DnsMessage.scanSection_of_ok b true false _ _ _ _ _ _ hns
              obtain ⟨hc3, -⟩ := DnsMessage.scanSection_of_ok b true true _ _ _ _ _ _ har
              have hb1 := scanSection_problem_of_ok b true false _ _ _ _ _ _ han
              have hb2 := scanSection_problem_of_ok b true false _ _ _ _ _ _ hns
              have hb3 := scanSection_problem_of_ok b true true _ _ _ _ _ _ har
              unfold Dns.optScan
              simp only [h12, ↓reduceIte, hq]
              rcases hs1 : Dns.scanSection b true false (Dns.be16 b 6) t1 p1 with ⟨n1, x1, o1⟩
              rw [hs1] at hc1 hr1 hb1
              simp only at hc1 hr1 hb1
              subst hr1
              dsimp only
              rcases hs2 : Dns.scanSection b true false (Dns.be16 b 8) t2 p2 with ⟨n2, x2, o2⟩
              rw [hs2] at hc2 hr2 hb2
              simp only at hc2 hr2 hb2
              subst hr2
              dsimp only
              rcases hs3 : Dns.scanSection b true true (Dns.be16 b 10) t3 p3 with ⟨n3, x3, o3⟩
              rw [hs3] at hc3 hb3
              simp only at hc3 hb3
              dsimp only
              rw [hc1, hc2, hc3, h0an, h0ns, hb1, hb2, hb3, h0an, h0ns]
              refine ⟨by omega, by simp⟩

/-- A message `Dns.decodeLenient` decodes obliges no FORMERR
(RFC 6891 6.1.1 and 7). -/
theorem lenient_not_mustReply (b : Dns.Bytes) (m : Dns.Message)
    (h : Dns.decodeLenient b = .ok m) : ¬ Dns.MustReplyFormErr true b := by
  obtain ⟨hc, hp⟩ := lenient_optScan b m h
  rintro ⟨-, -, h2 | h2⟩
  · omega
  · rw [hp] at h2; cases h2

/-! ## Frames on a stream -/

/-- The empty stream holds no frame. -/
theorem deframe_nil : Dns.deframe [] = ([], []) := by
  rw [Dns.deframe]; simp

/-- **Shape 3a.** One frame written whole is one whole frame for
`Dns.deframe`, with nothing left over (RFC 7766 8). -/
theorem tcpFrame_whole (b : Dns.Bytes) (h : b.length < 2 ^ 16) :
    Dns.TcpWritesRecommended [Dns.tcpFrame b] := by
  intro w hw
  simp only [List.mem_singleton] at hw
  subst hw
  refine ⟨?_, ?_⟩
  · intro hnil
    have := congrArg List.length hnil
    simp [Dns.tcpFrame, Dns.beBytes] at this
  · have := Dns.deframe_tcpFrame h []
    rw [List.append_nil, deframe_nil] at this
    rw [this]

/-- One read of the frame loop: stop at `None`, else keep the frame and go
on with the rest. -/
def frameStep (st : List (Slice U8) × Slice U8 × Bool) (_ : Nat) :
    Result (List (Slice U8) × Slice U8 × Bool) :=
  if st.2.2 then ok st
  else do
    let r ← dns_framing.StreamMessage.parse st.2.1
    match r with
    | none => ok (st.1, st.2.1, true)
    | some (m, rest) => ok (st.1 ++ [m.message], rest, false)

theorem frames_stopped : ∀ (l : List Nat) (st : List (Slice U8) × Slice U8 × Bool),
    st.2.2 = true → List.foldlM frameStep st l = ok st := by
  intro l; induction l with
  | nil => intro st _; rfl
  | cons _ ls ih =>
    intro st hst
    rw [List.foldlM_cons]
    simp only [frameStep, hst, ↓reduceIte, bind_tc_ok]
    exact ih st hst

/-- **Shape 3b.** Reading frames with `StreamMessage::parse` until it gives
`None`, with at least one more read than the stream has octets, takes up
exactly the frames `Dns.deframe` finds and leaves its rest (RFC 1035 4.2.2,
RFC 7766 6.2.1.1). -/
theorem frames_loop : ∀ (n : Nat) (acc : List (Slice U8)) (cur : Slice U8) (l : List Nat),
    cur.val.length + 1 ≤ n → l.length = n →
    ∃ hs rest, List.foldlM frameStep (acc, cur, false) l = ok (acc ++ hs, rest, true) ∧
      hs.map (fun m => wire(m.val)) = (Dns.deframe wire(cur.val)).1 ∧
      wire(rest.val) = (Dns.deframe wire(cur.val)).2 := by
  intro n; induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro acc cur l hlen hl
    match l, hl with
    | x :: xs, hl =>
      obtain ⟨r, hr, hv, hd⟩ := DnsFraming.parse_deframe cur
      cases r with
      | none =>
        refine ⟨[], cur, ?_, ?_, ?_⟩
        · rw [List.foldlM_cons]
          simp only [frameStep, Bool.false_eq_true, ↓reduceIte, hr, bind_ok, bind_tc_ok,
            List.append_nil]
          exact frames_stopped xs (acc, cur, true) rfl
        · rw [hd]; rfl
        · rw [hd]
      | some p =>
        obtain ⟨m, rest⟩ := p
        have hrf : Dns.readFrame wire(cur.val) = some (wire(m.message.val), wire(rest.val)) := by
          rw [← hv]; rfl
        have hshort : rest.val.length + 2 ≤ cur.val.length := by
          unfold Dns.readFrame at hrf
          split at hrf
          · rename_i hc
            simp only [Option.some.injEq, Prod.mk.injEq] at hrf
            have := congrArg List.length hrf.2
            simp only [List.length_map, List.length_drop] at this
            simp only [List.length_map] at hc
            omega
          · cases hrf
        have hxs : xs.length = n := by simp at hl; omega
        obtain ⟨hs, rest', hf, hh, hrest⟩ :=
          ih (acc ++ [m.message]) rest xs (by omega) hxs
        refine ⟨m.message :: hs, rest', ?_, ?_, ?_⟩
        · rw [List.foldlM_cons]
          simp only [frameStep, Bool.false_eq_true, ↓reduceIte, hr, bind_ok, bind_tc_ok]
          rw [hf, List.append_assoc]
          rfl
        · rw [hd]; simp [hh]
        · rw [hd]; exact hrest

end DnsRowsShape
