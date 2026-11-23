import Http1DecoderHeadFeed

/-! # One step of the server's decoder in a request head

`Decoder::step` while the decoder is in a head (`State::Head`), on the octets
of a segment, after the head's first octets `q` came in earlier segments
(`HeadAt`): with `P` the octets of the head so far, while `ref` of the lines
settles nothing in `P` the step takes the whole segment, reports nothing and
stays in the head with `P`; otherwise it reports an outcome, and it is
`RequestHead` exactly when `P` begins with a complete head the strict server
accepts (`ServerAccepts`), taking the segment's octets up to the end of the
head (`step_head`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref Http1Spec.Ref.ServerOkFacts Http1Spec.Ref.HeadFacts
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines
open Http1Bridge (sb)

set_option autoImplicit false

namespace Http1Rfc

/-- A decoder in a head, its first octets `q` read in earlier segments: kept
in the buffer, with the scanner having looked at them, no prefix of them
settling the head; or none yet, with a new scanner. -/
structure HeadAt {HEAD LINES : Usize} {B : LB} {bd : http1.lines.Bounds} (S : ScanSpec LINES B bd)
    (d : http1.decoder.Decoder HEAD LINES) (q : Bytes) : Prop where
  state : d.state = .Head
  bounds : d.head_bounds = bd
  more : (ref B q).out = .more
  store : (d.buffered = false ∧ q = [] ∧ S.Inv [] d.scanner d.rows) ∨
    (d.buffered = true ∧ d.filled.val = q.length ∧
      Http1ChunkLine.specBytes (d.buffer.val.take q.length) = q ∧ S.Inv q d.scanner d.rows ∧
      q.length ≤ HEAD.val)

theorem HeadAt.nodec {HEAD LINES : Usize} {B : LB} {bd : http1.lines.Bounds} {S : ScanSpec LINES B bd}
    {d : http1.decoder.Decoder HEAD LINES} {q : Bytes} (h : HeadAt S d q) : NoDec B q q.length :=
  ref_more_noDec B q h.more

/-- In a head, a step is one move of `head`. -/
theorem step_in_head {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {o : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES} (hs : d.state = .Head)
    (h : http1.decoder.Decoder.step d seg = ok (o, d')) :
    http1.decoder.Decoder.head d seg ⟨0#usize, none, none⟩ = ok (false, d', o) := by
  unfold http1.decoder.Decoder.step at h
  rw [http1.decoder.Decoder.step_loop.eq_1] at h
  simp only [↓reduceIte] at h
  rw [bind_ok_iff] at h
  obtain ⟨⟨g, d1, o1⟩, ha, h1⟩ := h
  simp only [uncurry_eq] at h1
  simp only [http1.decoder.Decoder.advance, hs] at ha
  obtain ⟨rfl, -⟩ := Http1DecoderBody.head_ok _ _ _ rfl rfl ha
  rw [http1.decoder.Decoder.step_loop.eq_1] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact ha

theorem request_done_consumed {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES)
    (rest : Slice U8) (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.request_done d rest found out = ok (d1, o1)) :
    o1.consumed = out.consumed := by
  unfold http1.decoder.Decoder.request_done at h
  repeat' (first
    | (rw [bind_ok_iff] at h; obtain ⟨_, _, h⟩ := h)
    | (split at h)
    | (simp only [uncurry_eq, http1.decoder.Decoder.enter, http1.decoder.Decoder.stop,
        http1.decoder.Decoder.chunk_line, http1.chunk_line.ChunkLine.new,
        http1.numeral.Numeral.new, Std.bind_ok] at h))
  all_goals
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]

theorem outOf_done {f : http1.lines.Found} {n : Nat} (h : outOf f = .done n) :
    ∃ nn : Usize, f = .End nn ∧ nn.val = n := by
  cases f <;> simp [outOf] at h
  exact ⟨_, rfl, h⟩

theorem slice_eq {x y : Slice U8} (h : x.val = y.val) : x = y := Slice.ext x y h

/-- The octets after the head that a server accepts are the octets after where
it ends. -/
theorem accepts_rest {lim : Limits} {ch : Choices} {P start : Bytes} {fls : List Bytes}
    {ah : Bytes} {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (h : ServerAccepts lim ch P start fls ah rl fs kind) : ah = P.drop (P.length - ah.length) := by
  obtain ⟨head, hP, -⟩ := headOf_complete_length ch true P start fls ah h.1
  subst hP
  simp

theorem take_drop_append (l : Bytes) {n k : Nat} (h : n ≤ k) :
    (l.take k).drop n ++ l.drop k = l.drop n := by
  rw [List.drop_take]
  have e : l.drop k = (l.drop n).drop (k - n) := by rw [List.drop_drop]; congr 1; omega
  rw [e, List.take_append_drop]

/-- A head is accepted in octets `W = P.take k` that hold all of it exactly
when it is accepted in `P`. -/
theorem accepts_take_iff {lim : Limits} {ch : Choices} (hS : StrictServer ch) (P : Bytes) (k n : Nat)
    (hn : n ≤ k) (hnl : n ≤ (P.take k).length) (start : Bytes) (fls : List Bytes) (rl : RequestLine)
    (fs : List Field) (kind : BodyKind) :
    ServerAccepts lim ch (P.take k) start fls ((P.take k).drop n) rl fs kind ↔
      ServerAccepts lim ch P start fls (P.drop n) rl fs kind := by
  constructor
  · intro h
    have := serverAccepts_append hS (P.drop k) h
    rw [List.take_append_drop, take_drop_append P hn] at this
    exact this
  · intro h
    obtain ⟨head, hP, hhead⟩ := headOf_complete_length ch true P start fls (P.drop n) h.1
    have hlen : head.length = n := by
      have := congrArg List.length hP
      simp only [List.length_append, List.length_drop] at this
      simp only [List.length_take] at hnl
      omega
    have e1 : P.take k = head ++ (P.drop n).take (k - n) := by
      conv => lhs; rw [hP]
      rw [List.take_append, List.take_of_length_le (by omega), hlen]
    have hW : P.take k = head ++ (P.take k).drop n := by
      rw [List.drop_take]
      exact e1
    have hc : headOf ch true (P.take k) = .complete start fls ((P.take k).drop n) := by
      have := headOf_complete_append ch true head ((P.take k).drop n) start fls [] hhead
      rw [← hW] at this
      simpa using this
    refine serverAccepts_of_append hS (P.drop k) hc ?_
    rw [List.take_append_drop, take_drop_append P hn]
    exact h

/-- `request_done` on what the scanner found in the octets `W`, the first
octets of `P`, with `ref` of the lines the same on both: the step has an
outcome, and it is `RequestHead` exactly when `P` begins with a head the strict
server accepts. -/
theorem request_done_step {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hS : StrictServer ch) (hinv : ch.invalidTeUntilClose = false)
    (hka : ch.honorKeepAlive = true) (d : http1.decoder.Decoder HEAD LINES) (rest bytes : Slice U8) (out : http1.decoder.Step)
    (found : http1.lines.Found) (P : Bytes) (k : Nat)
    (hbytes : (if d.buffered then http1.class.part (Array.to_slice d.buffer) 0#usize d.filled
      else ok rest) = ok bytes)
    (hW : sb bytes = P.take k) (href : ref (srvLB lim) (P.take k) = ref (srvLB lim) P)
    (hfound : found ≠ .More) (hout : outOf found = (ref (srvLB lim) P).out)
    (hscan : HeadScanned (srvLB lim) (sb bytes) d.scanner (Array.to_slice d.rows))
    (hfit32 : lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296)
    (hT : d.config.limits.max_target.val = lim.maxTarget)
    (hM : d.config.limits.max_method.val = lim.maxMethod)
    (hmc : d.config.max_content.val = ch.maxContent)
    (hev : out.event = none) (hstop : out.stop = none)
    {d' : http1.decoder.Decoder HEAD LINES} {o : http1.decoder.Step}
    (h : http1.decoder.Decoder.request_done d rest found out = ok (d', o)) :
    (o.event = none → o.stop ≠ none) ∧
    (o.event = some .RequestHead ↔
      ∃ start fls ah rl fs kind, ServerAccepts lim ch P start fls ah rl fs kind) ∧
    (o.event = some .RequestHead →
      (∀ start fls ah rl fs kind, ServerAccepts lim ch P start fls ah rl fs kind →
        RequestHeadReads ch bytes d'.request (Array.to_slice d'.rows) rl fs kind ∧
          d'.fields.val = fs.length) ∧
      d'.buffer = d.buffer ∧ d'.filled = d.filled ∧ d'.buffered = d.buffered ∧
      d'.origin = d.origin) := by
  refine ⟨(Http1DecoderBody.request_done_ok d rest found out hev hstop h).2.2, ?_⟩
  by_cases hE : ∃ nn, found = .End nn
  · obtain ⟨nn, rfl⟩ := hE
    have hout' : (ref (srvLB lim) (sb bytes)).out = if false then .doneOver nn.val else .done nn.val := by
      rw [hW, href, ← hout]; rfl
    obtain ⟨d1, o1, hdone, hiff, hkeep⟩ := request_done_accepts lim ch hS hinv hka d rest bytes out
      nn.val false nn hbytes hout' hscan hfit32 hT hM hmc
    simp only [Bool.false_eq_true, ↓reduceIte] at hdone
    rw [h] at hdone
    simp only [Result.ok.injEq, Prod.mk.injEq] at hdone
    obtain ⟨rfl, rfl⟩ := hdone
    -- the head ends within the octets read
    have hdn : (ref (srvLB lim) (P.take k)).out = .done nn.val := by rw [href, ← hout]; rfl
    obtain ⟨hnl, -⟩ := srv_done lim ch hS (P.take k) nn.val (Or.inl hdn)
    have hnk : nn.val ≤ k := by simp at hnl; omega
    -- a head accepted in `P` ends where the scanner found its end
    have hrest : ∀ start fls ah rl fs kind, ServerAccepts lim ch P start fls ah rl fs kind →
        ServerAccepts lim ch P start fls (P.drop nn.val) rl fs kind := by
      intro start fls ah rl fs kind ha
      have hd := accepts_done hS ha
      rw [← hout] at hd
      simp only [outOf, Out.done.injEq] at hd
      have har := accepts_rest ha
      rw [← hd] at har
      rw [har] at ha
      exact ha
    refine ⟨?_, fun he => ?_⟩
    · rw [hiff, hW]
      constructor
      · rintro ⟨start, fls, rl, fs, kind, ha⟩
        exact ⟨start, fls, _, rl, fs, kind,
          (accepts_take_iff hS P k nn.val hnk hnl start fls rl fs kind).mp ha⟩
      · rintro ⟨start, fls, ah, rl, fs, kind, ha⟩
        exact ⟨start, fls, rl, fs, kind,
          (accepts_take_iff hS P k nn.val hnk hnl start fls rl fs kind).mpr
            (hrest _ _ _ _ _ _ ha)⟩
    · obtain ⟨hr, hrest'⟩ := hkeep he
      refine ⟨fun start fls ah rl fs kind ha => hr start fls rl fs kind ?_, hrest'⟩
      rw [hW]
      exact (accepts_take_iff hS P k nn.val hnk hnl start fls rl fs kind).mpr
        (hrest _ _ _ _ _ _ ha)
  · have hnot := request_done_not_head d rest found out (fun n e => hE ⟨n, e⟩) hev h
    refine ⟨⟨fun e => absurd e hnot, ?_⟩, fun e => absurd e hnot⟩
    rintro ⟨start, fls, ah, rl, fs, kind, ha⟩
    have hd := accepts_done hS ha
    rw [← hout] at hd
    obtain ⟨nn, e, -⟩ := outOf_done hd
    exact (hE ⟨nn, e⟩).elim

/-- One step of the server's decoder in a request head, on a segment that is
not empty, after the head's first octets `q` came in earlier segments. With
`P` the head's octets so far: while `ref` of the lines settles nothing in `P`,
the step takes the whole segment, reports nothing and stays in the head with
`P`; otherwise it has an outcome, which is `RequestHead` exactly when `P`
begins with a head the strict server accepts, and then it took the segment up
to where the head ends. -/
theorem step_head {HEAD LINES : Usize} (lim : Limits) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    {bd : http1.lines.Bounds}
    (S : ScanSpec LINES (srvLB lim) bd)
    (hHEAD : ∀ w n, n ≤ w.length → NoDec (srvLB lim) w n → n < HEAD.val)
    (hfit32 : lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296)
    (d : http1.decoder.Decoder HEAD LINES) (q : Bytes) (hd : HeadAt S d q)
    (hsrv : d.server = true)
    (hT : d.config.limits.max_target.val = lim.maxTarget)
    (hM : d.config.limits.max_method.val = lim.maxMethod)
    (hmc : d.config.max_content.val = ch.maxContent)
    (seg : Slice U8) (hseg : seg.val ≠ []) (hmaxlen : seg.val.length < Usize.max)
    (hHu : HEAD.val < Usize.max)
    {o : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.step d seg = ok (o, d')) :
    ((ref (srvLB lim) (q ++ sb seg)).out = .more →
      o.event = none ∧ o.stop = none ∧ o.consumed.val = seg.val.length ∧
      HeadAt S d' (q ++ sb seg) ∧ d'.server = d.server ∧ d'.config = d.config) ∧
    ((ref (srvLB lim) (q ++ sb seg)).out ≠ .more →
      (o.event = none → o.stop ≠ none) ∧
      (o.event = some .RequestHead ↔
        ∃ start fls ah rl fs kind, ServerAccepts lim ch (q ++ sb seg) start fls ah rl fs kind) ∧
      (o.event = some .RequestHead →
        o.consumed.val + q.length = settledAt (srvLB lim) (q ++ sb seg) ∧
        ∀ start fls ah rl fs kind, ServerAccepts lim ch (q ++ sb seg) start fls ah rl fs kind →
          ∃ bytes, http1.decoder.Decoder.octets d' seg = ok bytes ∧
            RequestHeadReads ch bytes d'.request (Array.to_slice d'.rows) rl fs kind ∧
            d'.fields.val = fs.length)) := by
  have hh := step_in_head d seg hd.state h
  unfold http1.decoder.Decoder.head at hh
  obtain ⟨rest, hrest, hrv⟩ := Http1Bridge.tail_spec seg 0#usize
  have hrs : rest = seg := slice_eq (by rw [hrv]; rfl)
  subst hrs
  have hne : core.slice.Slice.is_empty rest = ok false := by
    simp [core.slice.Slice.is_empty]
    exact hseg
  rw [hrest, Std.bind_ok, hne, Std.bind_ok, hd.bounds] at hh
  simp only [Bool.false_eq_true, ↓reduceIte] at hh
  have hout0 : ∀ taken : Usize,
      ({ consumed := 0#usize, event := none, stop := none } : http1.decoder.Step).consumed = 0#usize := 
    fun _ => rfl
  rcases hd.store with ⟨hbuf, rfl, hsi⟩ | ⟨hbuf, hfill, hq, hsi, hqH⟩
  · -- nothing kept: the scanner reads the segment where it is
    obtain ⟨found, taken, d1, hscan, ⟨sc, rows, buffer, filled, buffered, rfl⟩, hmore, hset⟩ :=
      scan_in_place S d rest hbuf hsi hHEAD hmaxlen
    rw [bind_ok_iff] at hh
    obtain ⟨⟨⟨found', taken'⟩, d1'⟩, hscan', hh⟩ := hh
    rw [hscan] at hscan'
    simp only [Result.ok.injEq, Prod.mk.injEq] at hscan'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hscan'
    simp only [uncurry_eq, hbuf, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, lift,
      Http1DecoderBody.usize_wadd_zero] at hh
    rw [List.nil_append]
    by_cases hm : (ref (srvLB lim) (sb rest)).out = .more
    · obtain ⟨rfl, htk, hb1, hf1, hbuf1, hinv1⟩ := hmore hm
      simp only [↓reduceIte, Std.bind_ok, Result.ok.injEq, Prod.mk.injEq, true_and] at hh
      obtain ⟨rfl, rfl⟩ := hh
      refine ⟨fun _ => ⟨rfl, rfl, htk, ⟨hd.state, hd.bounds, hm, Or.inr
        ⟨hb1, by rw [hf1, sb_length], ?_, hinv1, ?_⟩⟩, rfl, rfl⟩, fun h => absurd hm h⟩
      · simp only at hbuf1 ⊢
        rw [sb_length, hbuf1]
      · have := hHEAD (sb rest) (sb rest).length (Nat.le_refl _) (ref_more_noDec _ _ hm)
        omega
    · obtain ⟨hout, hhs, hb1, htk, -⟩ := hset hm
      have hne : found ≠ .More := fun e => by subst e; exact hm (by rw [← hout]; rfl)
      split at hh
      · exact absurd rfl hne
      all_goals
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hsrv] at hh
        rw [bind_ok_iff] at hh
        obtain ⟨⟨d3, o3⟩, hdone, hh⟩ := hh
        simp only [uncurry_eq, Result.ok.injEq, Prod.mk.injEq, true_and] at hh
        obtain ⟨rfl, rfl⟩ := hh
        have hstep := request_done_step lim ch hS hinv hka _ rest rest _ _ (sb rest)
          (sb rest).length (by simp only at hb1 ⊢; rw [hb1]; rfl)
          (by rw [List.take_of_length_le (Nat.le_refl _)])
          (by rw [List.take_of_length_le (Nat.le_refl _)]) hne hout (by exact hhs) hfit32 (by exact hT)
          (by exact hM) (by exact hmc) rfl rfl hdone
        refine ⟨fun h => absurd h hm, fun _ => ⟨hstep.1, hstep.2.1, fun he => ⟨?_, ?_⟩⟩⟩
        · rw [request_done_consumed _ _ _ _ hdone]
          simp only [List.length_nil, Nat.add_zero]
          first
          | (rw [htk _ (Or.inl rfl)]
             exact ((srv_done lim ch hS _ _ (Or.inl hout.symm)).2.1).symm)
          | exact absurd he (request_done_not_head _ _ _ _ (fun n e => by cases e) rfl hdone)
        · obtain ⟨hr, -, -, hbu, hor⟩ := hstep.2.2 he
          intro start fls ah rl fs kind ha
          refine ⟨rest, ?_, hr start fls ah rl fs kind ha⟩
          simp only [http1.decoder.Decoder.octets, hbu, hor]
          simp only at hb1
          rw [hb1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hrest
  · -- the head's first octets are kept: the scanner goes on in the buffer
    obtain ⟨found, taken, d1, hscan, ⟨sc, rows, buffer, filled, rfl⟩, hmore, hset⟩ :=
      scan_buffered S d rest q hbuf hfill hq hsi hd.nodec hHEAD hqH hHu
    rw [bind_ok_iff] at hh
    obtain ⟨⟨⟨found', taken'⟩, d1'⟩, hscan', hh⟩ := hh
    rw [hscan] at hscan'
    simp only [Result.ok.injEq, Prod.mk.injEq] at hscan'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hscan'
    simp only [uncurry_eq, hbuf, ↓reduceIte, Std.bind_ok, lift,
      Http1DecoderBody.usize_wadd_zero] at hh
    by_cases hm : (ref (srvLB lim) (q ++ sb rest)).out = .more
    · obtain ⟨rfl, htk, hf1, hbuf1, hinv1⟩ := hmore hm
      simp only [↓reduceIte, Std.bind_ok, Result.ok.injEq, Prod.mk.injEq, true_and] at hh
      obtain ⟨rfl, rfl⟩ := hh
      have hq' : (q ++ sb rest).length = q.length + rest.val.length := by
        rw [List.length_append, sb_length]
      refine ⟨fun _ => ⟨rfl, rfl, ?_, ⟨hd.state, hd.bounds, hm, Or.inr
        ⟨rfl, by rw [hq']; exact hf1, by rw [hq']; exact hbuf1, hinv1, ?_⟩⟩, rfl, rfl⟩,
        fun h => absurd hm h⟩
      · exact htk
      · have := hHEAD _ _ (Nat.le_refl _) (ref_more_noDec _ _ hm)
        omega
    · obtain ⟨hout, -, hend, -, -⟩ := hset hm
      have hne : found ≠ .More := fun e => by subst e; exact hm (by rw [← hout]; rfl)
      split at hh
      · exact absurd rfl hne
      all_goals
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hsrv] at hh
        rw [bind_ok_iff] at hh
        obtain ⟨⟨d3, o3⟩, hdone, hh⟩ := hh
        simp only [uncurry_eq, Result.ok.injEq, Prod.mk.injEq, true_and] at hh
        obtain ⟨rfl, rfl⟩ := hh
        refine ⟨fun h => absurd h hm, fun _hm => ?_⟩
      -- `Found::End`: the head's octets are in the buffer up to where it ends
      case h_2 nn =>
        obtain ⟨htk, hf1, hb1, hhs⟩ := hend ⟨nn, Or.inl rfl⟩
        have hdn : (ref (srvLB lim) (q ++ sb rest)).out = .done nn.val := by rw [← hout]; rfl
        obtain ⟨k, v, hfk⟩ := first_of_done _ _ _ (Or.inl hdn)
        have hks : settledAt (srvLB lim) (q ++ sb rest) = k := settledAt_some hfk
        have hkH : k ≤ buffer.val.length := by
          obtain ⟨h1, h2, -, h4⟩ := (first_some_iff _ _ k v).mp hfk
          have := hHEAD _ (k - 1) (by omega) (fun i hi1 hi2 => h4 i hi1 (by omega))
          have hbl : buffer.val.length = HEAD.val := buffer.property
          omega
        obtain ⟨bytes, hbytes, hbv⟩ := Http1Bridge.part_spec (Array.to_slice buffer) 0#usize filled
        have hbv' : bytes.val = buffer.val.take filled.val := by
          rw [hbv]
          have hbs : (Array.to_slice buffer).val = buffer.val := by simp [Array.to_slice]
          have hc : filled.val ≤ buffer.val.length := by rw [hf1, hks]; exact hkH
          simp only [Http1Bridge.range, hbs, show (0#usize : Usize).val = 0 from rfl, Nat.zero_le,
            hc, and_self, ↓reduceIte, List.drop_zero]
        have hW : sb bytes = (q ++ sb rest).take k := by
          simp only [Http1Bridge.sb, hbv']
          rw [← hks]
          exact hb1
        have href := (ref_take_ge _ _ k k v hfk (Nat.le_refl _)).1
        have hstep := request_done_step lim ch hS hinv hka _ rest bytes _ (.End nn) (q ++ sb rest)
          k (by simpa using hbytes) hW href hne hout (by rw [hW, ← hks]; exact hhs) hfit32
          (by exact hT) (by exact hM) (by exact hmc) rfl rfl hdone
        refine ⟨hstep.1, hstep.2.1, fun he => ⟨?_, ?_⟩⟩
        · rw [request_done_consumed _ _ _ _ hdone]
          exact htk
        · obtain ⟨hr, hb, hfi, hbu, -⟩ := hstep.2.2 he
          intro start fls ah rl fs kind ha
          refine ⟨bytes, ?_, hr start fls ah rl fs kind ha⟩
          simp only [http1.decoder.Decoder.octets, hbu, hb, hfi, ↓reduceIte, lift, Std.bind_ok]
          exact hbytes
      all_goals
        refine ⟨(Http1DecoderBody.request_done_ok _ _ _ _ rfl rfl hdone).2.2, ?_, ?_⟩
        · have hnot := request_done_not_head _ _ _ _ (fun n e => by cases e) rfl hdone
          refine ⟨fun e => absurd e hnot, ?_⟩
          rintro ⟨start, fls, ah, rl, fs, kind, ha⟩
          have hd' := accepts_done hS ha
          rw [← hout] at hd'
          simp [outOf] at hd'
        · intro e
          exact absurd e (request_done_not_head _ _ _ _ (fun n e => by cases e) rfl hdone)

end Http1Rfc
