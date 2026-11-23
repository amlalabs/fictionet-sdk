import Http1DecoderHeadStep
import Http1DecoderRun

/-! # A request head fed in segments cut anywhere

Every run of the server's decoder (`Feed.Feeds`, called as `rules.rs` calls
it) from a decoder in a request head, over segments cut anywhere: its first
outcome is `RequestHead` exactly when the octets fed begin with a complete
head the strict server accepts, and it has then taken the head's octets in
all; with no outcome, the head is not complete (`run_head`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref Http1Spec.Ref.ServerOkFacts Http1Spec.Ref.HeadFacts
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines
open Http1Bridge (sb)

set_option autoImplicit false

namespace Http1Rfc

/-- An answer with nothing to report. -/
def Quiet (o : http1.decoder.Step) : Prop := o.event = none ∧ o.stop = none

/-- Answer `i` of a run is its first with something to report. -/
def FirstAnswer {S : Type} (outs : List (List U8 × http1.decoder.Step × S)) (i : Nat)
    (o : http1.decoder.Step) : Prop :=
  (∃ x s, outs[i]? = some (x, o, s)) ∧
    ∀ j y o' s', j < i → outs[j]? = some (y, o', s') → Quiet o'

theorem sb_val (x : Slice U8) : sb x = Http1ChunkLine.specBytes x.val := rfl

theorem not_complete_of_more {lim : Limits} {ch : Choices} (hS : StrictServer ch) {w : Bytes}
    (h : (ref (srvLB lim) w).out = .more) : ∀ st fls ah, headOf ch true w ≠ .complete st fls ah := by
  intro st fls ah hc
  rcases srv_complete lim ch hS w st fls ah (headSplitAny_of_complete hS hc) with
    e | e | ⟨e, -⟩ | ⟨f, e⟩ <;> rw [h] at e <;> cases e

theorem not_accepts_of_more {lim : Limits} {ch : Choices} (hS : StrictServer ch) {w : Bytes}
    (h : (ref (srvLB lim) w).out = .more) :
    ¬ ∃ start fls ah rl fs kind, ServerAccepts lim ch w start fls ah rl fs kind := by
  rintro ⟨start, fls, ah, rl, fs, kind, ha⟩
  exact not_complete_of_more hS h start fls ah ha.1

theorem first_append (B : LB) (P X : Bytes) {k : Nat} {v : Out} (h : first B P = some (k, v)) :
    first B (P ++ X) = some (k, v) := by
  apply first_take B (P ++ X) P.length k v
  rw [List.take_left]
  exact h

/-- Octets the reference of the lines settles begin with a head the strict
server accepts exactly when they do with more octets after them. -/
theorem accepts_settled_iff {lim : Limits} {ch : Choices} (hS : StrictServer ch) (P X : Bytes)
    (hP : (ref (srvLB lim) P).out ≠ .more) :
    (∃ start fls ah rl fs kind, ServerAccepts lim ch P start fls ah rl fs kind) ↔
      (∃ start fls ah rl fs kind, ServerAccepts lim ch (P ++ X) start fls ah rl fs kind) := by
  constructor
  · rintro ⟨start, fls, ah, rl, fs, kind, ha⟩
    exact ⟨start, fls, _, rl, fs, kind, serverAccepts_append hS X ha⟩
  · rintro ⟨start, fls, ah, rl, fs, kind, ha⟩
    have hlarge : headerTooLargeB lim ch (P ++ X) = false :=
      (ha.2.1 trustedContext (trusted_not_misdirected rl fs)).large
    cases hf : first (srvLB lim) P with
    | none =>
      -- nothing settled in `P`, but a field line already over its limit
      have hv := hP
      rw [ref_none hf] at hv
      rcases endVerdict_cases (srvLB lim) P with e | e
      · have hT := (srv_tooLarge lim ch hS P (by rw [ref_none hf]; exact e)).1
        have hb := (headerTooLargeB_iff lim ch hS.lf hS.cr hS.ws hS.fold hS.nul hS.ctl _).mpr hT
        have := headerTooLargeB_append lim ch _ (P.drop (settledAt (srvLB lim) P) ++ X) hb
        rw [← List.append_assoc, List.take_append_drop] at this
        rw [this] at hlarge
        cases hlarge
      · exact absurd e hv
    | some kv =>
      obtain ⟨k, v⟩ := kv
      have hf' := first_append (srvLB lim) P X hf
      have href : ref (srvLB lim) (P ++ X) = ref (srvLB lim) P := by
        rw [ref_some hf, ref_some hf', List.take_append_of_le_length
          ((first_some_iff _ _ k v).mp hf).2.1]
      have hd := accepts_done hS ha
      rw [href] at hd
      obtain ⟨hnP, -, -, st, -, hsa, -⟩ := srv_done lim ch hS P _ (Or.inl hd)
      have hc := (headOf_complete_iff ch hS.lf true _ _ _ _).mpr hsa
      have hc' := headOf_complete_append ch true P X _ _ _ hc
      rw [ha.1] at hc'
      simp only [HeadScan.complete.injEq] at hc'
      obtain ⟨rfl, rfl, hah⟩ := hc'
      rw [hah] at ha
      exact ⟨_, _, _, rl, fs, kind, serverAccepts_of_append hS X hc ha⟩

theorem accepts_settledAt {lim : Limits} {ch : Choices} (hS : StrictServer ch) {P start : Bytes}
    {fls : List Bytes} {ah : Bytes} {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (h : ServerAccepts lim ch P start fls ah rl fs kind) :
    settledAt (srvLB lim) P = P.length - ah.length :=
  (srv_done lim ch hS P _ (Or.inl (accepts_done hS h))).2.1

/-- What a step on a segment that settles the head answers, in the words of
the whole stream `P ++ X`. -/
theorem settled_answer {lim : Limits} {ch : Choices} (hS : StrictServer ch) (P X : Bytes)
    (hnm : (ref (srvLB lim) P).out ≠ .more) (q : Bytes) (o : http1.decoder.Step)
    (hiff : o.event = some .RequestHead ↔
      ∃ start fls ah rl fs kind, ServerAccepts lim ch P start fls ah rl fs kind)
    (hcons : o.event = some .RequestHead →
      o.consumed.val + q.length = settledAt (srvLB lim) P) :
    (o.event = some .RequestHead →
      ∃ start fls ah rl fs kind, ServerAccepts lim ch P start fls ah rl fs kind ∧
        ServerAccepts lim ch (P ++ X) start fls (ah ++ X) rl fs kind ∧
        o.consumed.val + q.length = (P ++ X).length - (ah ++ X).length) ∧
    ((∃ start fls ah rl fs kind, ServerAccepts lim ch (P ++ X) start fls ah rl fs kind) →
      o.event = some .RequestHead) := by
  refine ⟨fun hev => ?_, fun hacc => hiff.mpr ((accepts_settled_iff hS P X hnm).mpr hacc)⟩
  obtain ⟨start, fls, ah, rl, fs, kind, ha⟩ := hiff.mp hev
  refine ⟨start, fls, ah, rl, fs, kind, ha, serverAccepts_append hS X ha, ?_⟩
  rw [hcons hev, accepts_settledAt hS ha]
  simp only [List.length_append]
  omega

/-- Every run of the server's decoder from a request head whose first octets
`q` came earlier, holding `h0` of the current segment, over the segments
`segs` still to come; `w` is all of the head's octets. Its first answer, if
it reports `RequestHead`, comes once `w` begins with a head the strict server
accepts, and all the octets taken by then, with `q`, are that head; when `w`
begins with such a head, a first answer reports `RequestHead`; with no answer
reporting anything, the head is not complete. -/
theorem run_head {HEAD LINES : Usize} (lim : Limits) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    {bd : http1.lines.Bounds}
    (S : ScanSpec LINES (srvLB lim) bd)
    (hHEAD : ∀ w n, n ≤ w.length → NoDec (srvLB lim) w n → n < HEAD.val)
    (hfit32 : lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296)
    (hHu : HEAD.val < Usize.max)
    {d : http1.decoder.Decoder HEAD LINES} {owed : Bool} {h0 : List U8} {segs : List (List U8)}
    {outs : List (List U8 × http1.decoder.Step × http1.decoder.Decoder HEAD LINES)}
    {d' : http1.decoder.Decoder HEAD LINES}
    (hrun : Http1DecoderRun.Runs d owed h0 segs outs d') :
    ∀ q, owed = false → HeadAt S d q → d.server = true →
      h0.length < Usize.max → (∀ x ∈ segs, x.length < Usize.max) →
      d.config.limits.max_target.val = lim.maxTarget →
      d.config.limits.max_method.val = lim.maxMethod →
      d.config.max_content.val = ch.maxContent →
      let w := q ++ Http1ChunkLine.specBytes h0 ++ Http1ChunkLine.specBytes segs.flatten
      (∀ i x o s, outs[i]? = some (x, o, s) →
        (∀ j y o' s', j < i → outs[j]? = some (y, o', s') → Quiet o') →
        o.event = some .RequestHead →
        ∃ start fls ah rl fs kind, ServerAccepts lim ch w start fls ah rl fs kind ∧
          ((outs.take (i + 1)).map (fun e => Http1DecoderRun.took e.2.1)).sum + q.length =
            w.length - ah.length ∧
          ∀ xs : Slice U8, xs.val = x → ∃ bytes, http1.decoder.Decoder.octets s xs = ok bytes ∧
            RequestHeadReads ch bytes s.request (Array.to_slice s.rows) rl fs kind ∧
            s.fields.val = fs.length) ∧
      ((∃ start fls ah rl fs kind, ServerAccepts lim ch w start fls ah rl fs kind) →
        ∃ i o, FirstAnswer outs i o ∧ o.event = some .RequestHead) ∧
      ((∀ (j : Nat) y o s, outs[j]? = some (y, o, s) → Quiet o) →
        ∀ st fls ah, headOf ch true w ≠ .complete st fls ah) := by
  induction hrun with
  | idle s =>
    intro q _ hd _ _ _ _ _ _
    simp only [Http1ChunkLine.specBytes, List.map_nil, List.flatten_nil, List.append_nil]
    refine ⟨fun i x o s' hx => ?_, fun hacc => absurd hacc (not_accepts_of_more hS hd.more),
      fun _ => not_complete_of_more hS hd.more⟩
    simp at hx
  | arrive _ ih =>
    intro q hown hd hsrv hl0 hls hT hM hmc
    have := ih q hown hd hsrv (hls _ (List.mem_cons_self ..))
      (fun x hx => hls x (List.mem_cons_of_mem _ hx)) hT hM hmc
    simpa [Http1ChunkLine.specBytes, List.flatten_cons, List.append_assoc] using this
  | @stop s s1 owed held segs x o hn hx hc hst =>
    intro q hown hd hsrv hl0 hls hT hM hmc
    have hheld : held ≠ [] := by
      rcases hn with h | h
      · exact h
      · rw [hown] at h; cases h
    obtain ⟨hmo, hset⟩ := step_head lim ch hS hinv hka S hHEAD hfit32 s q hd hsrv hT hM hmc x
      (by rw [hx]; exact hheld) (by rw [hx]; exact hl0) hHu hc
    have hsb : sb x = Http1ChunkLine.specBytes held := by rw [sb_val, hx]
    have hnm : (ref (srvLB lim) (q ++ sb x)).out ≠ .more := fun hm => by
      have := (hmo hm).2.1; simp [Http1DecoderRun.stopped, this] at hst
    obtain ⟨-, hiff, hcons⟩ := hset hnm
    obtain ⟨hA, hB⟩ := settled_answer hS _ (Http1ChunkLine.specBytes segs.flatten) hnm q o hiff
      (fun he => (hcons he).1)
    simp only
    rw [← hsb]
    refine ⟨fun i y o' s' hy hpre hev => ?_, fun hacc => ⟨0, o, ⟨⟨_, _, rfl⟩, fun j _ _ _ hj =>
      absurd hj (Nat.not_lt_zero _)⟩, hB hacc⟩, fun hq => ?_⟩
    · have hi : i = 0 := by
        rcases i with _ | i
        · rfl
        · simp at hy
      subst hi
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      obtain ⟨start, fls, ah, rl, fs, kind, haP, ha, hlen⟩ := hA hev
      refine ⟨start, fls, _, rl, fs, kind, ha, by simpa [Http1DecoderRun.took] using hlen,
        fun xs hxs => ?_⟩
      have e : xs = x := slice_eq (by rw [hxs, hx])
      subst e
      exact (hcons hev).2 start fls ah rl fs kind haP
    · have := (hq 0 _ _ _ rfl).2
      simp [Http1DecoderRun.stopped, this] at hst
  | @step s s1 s' owed held segs x o outs hn hx hc hst _ ih =>
    intro q hown hd hsrv hl0 hls hT hM hmc
    have hheld : held ≠ [] := by
      rcases hn with h | h
      · exact h
      · rw [hown] at h; cases h
    obtain ⟨hmo, hset⟩ := step_head lim ch hS hinv hka S hHEAD hfit32 s q hd hsrv hT hM hmc x
      (by rw [hx]; exact hheld) (by rw [hx]; exact hl0) hHu hc
    have hsb : sb x = Http1ChunkLine.specBytes held := by rw [sb_val, hx]
    simp only
    rw [← hsb]
    by_cases hq : Quiet o
    · -- the head goes on in the next segment
      have hm : (ref (srvLB lim) (q ++ sb x)).out = .more := by
        apply Classical.byContradiction
        intro hnm
        exact (hset hnm).1 hq.1 hq.2
      obtain ⟨-, -, htk, hd', hsrv', hcfg⟩ := hmo hm
      have hdrop : held.drop (Http1DecoderRun.took o) = [] := by
        rw [List.drop_eq_nil_iff, Http1DecoderRun.took, htk, hx]
      have hag : Http1DecoderRun.again o = false := by simp [Http1DecoderRun.again, hq.1]
      have := ih (q ++ sb x) hag hd' (by rw [hsrv']; exact hsrv) (by rw [hdrop]; simp; omega) hls
        (by rw [hcfg]; exact hT)
        (by rw [hcfg]; exact hM) (by rw [hcfg]; exact hmc)
      rw [hdrop] at this
      simp only [Http1ChunkLine.specBytes, List.map_nil, List.append_nil] at this
      obtain ⟨iA, iB, iC⟩ := this
      have hlx : (sb x).length = Http1DecoderRun.took o := by rw [sb_length, Http1DecoderRun.took, htk]
      refine ⟨fun i y o' s'' hy hpre hev => ?_, fun hacc => ?_, fun hall => ?_⟩
      · rcases i with _ | j
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
          obtain ⟨-, rfl, -⟩ := hy
          rw [hq.1] at hev; cases hev
        · obtain ⟨start, fls, ah, rl, fs, kind, ha, hlen, hrd⟩ := iA j y o' s''
            (by simpa using hy) (fun j' y' o'' s3 hj hj' =>
              hpre (j' + 1) y' o'' s3 (by omega) (by simpa using hj')) hev
          refine ⟨start, fls, ah, rl, fs, kind, ha, ?_, hrd⟩
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.length_append] at hlen ⊢
          simp only [Http1Bridge.sb, Http1ChunkLine.specBytes, List.length_map, Http1DecoderRun.took] at hlen hlx ⊢
          omega
      · obtain ⟨j, o', ⟨⟨y, s'', hy⟩, hpre⟩, hev⟩ := iB hacc
        refine ⟨j + 1, o', ⟨⟨y, s'', by simpa using hy⟩, fun j' y' o'' s3 hj hj' => ?_⟩, hev⟩
        rcases j' with _ | j'
        · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj'
          obtain ⟨-, rfl, -⟩ := hj'
          exact hq
        · exact hpre j' y' o'' s3 (by omega) (by simpa using hj')
      · exact iC (fun j y o' s3 hj => hall (j + 1) y o' s3 (by simpa using hj))
    · -- this step settles the head
      have hnm : (ref (srvLB lim) (q ++ sb x)).out ≠ .more := fun hm =>
        hq ⟨(hmo hm).1, (hmo hm).2.1⟩
      obtain ⟨-, hiff, hcons⟩ := hset hnm
      obtain ⟨hA, hB⟩ := settled_answer hS _ (Http1ChunkLine.specBytes segs.flatten) hnm q o hiff
        (fun he => (hcons he).1)
      refine ⟨fun i y o' s'' hy hpre hev => ?_, fun hacc => ⟨0, o, ⟨⟨_, _, rfl⟩, fun j _ _ _ hj =>
        absurd hj (Nat.not_lt_zero _)⟩, hB hacc⟩, fun hall => absurd (hall 0 _ _ _ rfl) hq⟩
      rcases i with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hy
        obtain ⟨rfl, rfl, rfl⟩ := hy
        obtain ⟨start, fls, ah, rl, fs, kind, haP, ha, hlen⟩ := hA hev
        refine ⟨start, fls, _, rl, fs, kind, ha, by simpa [Http1DecoderRun.took] using hlen,
          fun xs hxs => ?_⟩
        have e : xs = x := slice_eq (by rw [hxs, hx])
        subst e
        exact (hcons hev).2 start fls ah rl fs kind haP
      · exact absurd (hpre 0 _ _ _ (by omega) rfl) hq

theorem ref_nil_more (lim : Limits) : (ref (srvLB lim) []).out = .more := by
  have hf : first (srvLB lim) [] = none := (first_none_iff _ _).mpr (fun k h1 h2 => by simp at h2; omega)
  rw [ref_none hf]
  simp [endVerdict, split_nil, started, skipped, srvLB]

/-- A request decoder after `request()`: in a head, with nothing read yet. -/
theorem request_headAt {HEAD LINES : Usize} {lim : Limits} {bd : http1.lines.Bounds}
    (S : ScanSpec LINES (srvLB lim) bd) (d0 d : http1.decoder.Decoder HEAD LINES)
    (hbd : d0.head_bounds = bd) (hreq : http1.decoder.Decoder.impl.request d0 = ok d) :
    HeadAt S d [] ∧ d.server = d0.server ∧ d.config = d0.config := by
  unfold http1.decoder.Decoder.impl.request http1.decoder.Decoder.begin at hreq
  rw [bind_ok_iff] at hreq
  obtain ⟨st, hst, hreq⟩ := hreq
  simp only [Result.ok.injEq] at hreq
  subst hreq
  exact ⟨⟨rfl, hbd, ref_nil_more lim, Or.inl ⟨rfl, rfl, S.fresh st _ hst⟩⟩, rfl, rfl⟩

/-- Every run of a request decoder after `request()` over the octets of a
stream cut into segments anywhere (`Feed.Run`, called as `rules.rs` calls it):

* its first answer that reports anything reports `RequestHead` only when the
  stream begins with a complete request head that the strict server accepts
  (`ServerAccepts`: `headOf ch true w = .complete start fls ah`, `decodeHead`,
  every check of `ServerOkFacts.Passed` but misdirection, `framingF`, and none
  of the optional errors it raises, each as its `RequestErrorAt` clause), and
  the octets it took by then are the head's, `w.length - ah.length` in all;
* when the stream begins with such a head, its first answer reports
  `RequestHead`;
* when no answer reports anything, the stream holds no complete head.

The decoder's buffer holds every head within the limits (`fits`: `HEAD` at
least `max_method + max_target + max_header + 19`, and positions are `u32`).
What it needs of the lines scanner is `ScanSpec`. -/
theorem run_request_head {HEAD LINES : Usize} (lim : Limits) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    {bd : http1.lines.Bounds}
    (S : ScanSpec LINES (srvLB lim) bd)
    (hfits : lim.maxMethod + lim.maxTarget + lim.maxHeader + 19 ≤ HEAD.val)
    (hu32 : HEAD.val ≤ 4294967295) (hHu : HEAD.val < Usize.max)
    (d0 d : http1.decoder.Decoder HEAD LINES) (hreq : http1.decoder.Decoder.impl.request d0 = ok d)
    (hsrv : d0.server = true) (hbd : d0.head_bounds = bd)
    (hT : d0.config.limits.max_target.val = lim.maxTarget)
    (hM : d0.config.limits.max_method.val = lim.maxMethod)
    (hmc : d0.config.max_content.val = ch.maxContent)
    {segs : List (List U8)} (hsegs : ∀ x ∈ segs, x.length < Usize.max)
    {outs : List (List U8 × http1.decoder.Step × http1.decoder.Decoder HEAD LINES)}
    {d' : http1.decoder.Decoder HEAD LINES}
    (hrun : Http1DecoderRun.Runs d false [] segs outs d') :
    let w := Http1ChunkLine.specBytes segs.flatten
    (∀ i x o s, outs[i]? = some (x, o, s) →
      (∀ j y o' s', j < i → outs[j]? = some (y, o', s') → Quiet o') →
      o.event = some .RequestHead →
      ∃ start fls ah rl fs kind, ServerAccepts lim ch w start fls ah rl fs kind ∧
        ((outs.take (i + 1)).map (fun e => Http1DecoderRun.took e.2.1)).sum = w.length - ah.length ∧
        ∀ xs : Slice U8, xs.val = x → ∃ bytes, http1.decoder.Decoder.octets s xs = ok bytes ∧
          RequestHeadReads ch bytes s.request (Array.to_slice s.rows) rl fs kind ∧
          s.fields.val = fs.length) ∧
    ((∃ start fls ah rl fs kind, ServerAccepts lim ch w start fls ah rl fs kind) →
      ∃ i o, FirstAnswer outs i o ∧ o.event = some .RequestHead) ∧
    ((∀ (j : Nat) y o s, outs[j]? = some (y, o, s) → Quiet o) →
      ∀ st fls ah, headOf ch true w ≠ .complete st fls ah) := by
  obtain ⟨hd, hs, hc⟩ := request_headAt S d0 d hbd hreq
  have hHEAD : ∀ w n, n ≤ w.length → NoDec (srvLB lim) w n → n < HEAD.val := by
    intro w n hn hd
    have := unsettled_le lim w n hn hd
    omega
  have := run_head lim ch hS hinv hka S hHEAD (by omega) hHu hrun [] rfl hd (by rw [hs]; exact hsrv)
    (by simp; omega) hsegs
    (by rw [hc]; exact hT) (by rw [hc]; exact hM) (by rw [hc]; exact hmc)
  simpa [Http1ChunkLine.specBytes] using this

end Http1Rfc

#print axioms Http1Rfc.run_head
#print axioms Http1Rfc.run_request_head
