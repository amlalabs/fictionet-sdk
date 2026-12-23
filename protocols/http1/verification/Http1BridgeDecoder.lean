import Http1BridgeDecoder.Moves

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specByte)
open CodecMeaning CodecInputProofs
open Http1Bridge (wadd_val wsub_val at_lt at_ge cast16_eq_iff cast16_ne_256)

namespace Http1BridgeDecoder

/-! ## The arms of `advance` that read content or end a body -/

/-- In a body of a known length: the content the segment holds, then
`Finish` once none is left. -/
theorem advance_length {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (left : U64) (hs : self.state = .Length left)
    (hc : out.consumed.val ≤ segment.length) :
    ∃ left' out', http1.decoder.Decoder.advance self segment out =
        ok (false, { self with state := if left'.val = 0 then .Finish else .Length left' },
          out') ∧
      left'.val = left.val - takes segment.length out.consumed.val left.val ∧
      (takes segment.length out.consumed.val left.val = 0 → out' = out) ∧
      (takes segment.length out.consumed.val left.val ≠ 0 →
        out'.consumed.val = out.consumed.val + takes segment.length out.consumed.val left.val ∧
        out' = { out with
          consumed := out'.consumed,
          event := some (.Content { start := out.consumed, «end» := out'.consumed }) }) := by
  obtain ⟨left', out', hcall, h1, h2, h3⟩ := content_spec self segment out left hc
  refine ⟨left', out', ?_, h1, h2, h3⟩
  rw [Http1DecoderBody.advance_eq]
  rw [hs]
  dsimp only
  rw [hcall]
  simp only [bind_ok]
  by_cases hz : left' = 0#u64
  · have hv : left'.val = 0 := by rw [hz]; simp
    rw [ite_eq_left hv]
    simp [hz]
  · have hv : left'.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; simp))
    rw [ite_eq_right hv]
    simp [hz]

/-- In chunk data: the content the segment holds, then the CRLF after the
chunk once none is left. -/
theorem advance_chunk_data {HEAD LINES : Usize} (self : Decoder HEAD LINES)
    (segment : Slice U8) (out : Step) (left : U64) (hs : self.state = .ChunkData left)
    (hc : out.consumed.val ≤ segment.length) :
    ∃ left' out', http1.decoder.Decoder.advance self segment out =
        ok (false, { self with
          state := if left'.val = 0 then .ChunkEnd false else .ChunkData left' }, out') ∧
      left'.val = left.val - takes segment.length out.consumed.val left.val ∧
      (takes segment.length out.consumed.val left.val = 0 → out' = out) ∧
      (takes segment.length out.consumed.val left.val ≠ 0 →
        out'.consumed.val = out.consumed.val + takes segment.length out.consumed.val left.val ∧
        out' = { out with
          consumed := out'.consumed,
          event := some (.Content { start := out.consumed, «end» := out'.consumed }) }) := by
  obtain ⟨left', out', hcall, h1, h2, h3⟩ := content_spec self segment out left hc
  refine ⟨left', out', ?_, h1, h2, h3⟩
  rw [Http1DecoderBody.advance_eq]
  rw [hs]
  dsimp only
  rw [hcall]
  simp only [bind_ok]
  by_cases hz : left' = 0#u64
  · have hv : left'.val = 0 := by rw [hz]; simp
    rw [ite_eq_left hv]
    simp [hz]
  · have hv : left'.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; simp))
    rw [ite_eq_right hv]
    simp [hz]

/-- In a body that runs to the close: everything the segment holds past
what is taken, as one event (`untilClose`: `contentEvents ah`). -/
theorem advance_until_close {HEAD LINES : Usize} (self : Decoder HEAD LINES)
    (segment : Slice U8) (out : Step) (hs : self.state = .UntilClose)
    (hc : out.consumed.val ≤ segment.length) :
    ∃ out', http1.decoder.Decoder.advance self segment out = ok (false, self, out') ∧
      (segment.length = out.consumed.val → out' = out) ∧
      (out.consumed.val < segment.length →
        out'.consumed.val = segment.length ∧
        out' = { out with
          consumed := out'.consumed,
          event := some (.Content { start := out.consumed, «end» := out'.consumed }) }) := by
  obtain ⟨left', out', hcall, _, h2, h3⟩ := content_spec self segment out core.num.U64.MAX hc
  have hmax : segment.length ≤ Usize.max := segment.property
  have hU : (core.num.U64.MAX : U64).val = U64.max := by
    simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  have hu : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with e | e
    · rw [e]; simp [U32.max_eq, U64.max_eq]
    · rw [e]
  have htk : takes segment.length out.consumed.val (core.num.U64.MAX : U64).val =
      segment.length - out.consumed.val := by
    unfold takes; rw [hU]; omega
  refine ⟨out', ?_, fun h => h2 (by rw [htk]; omega), fun h => ?_⟩
  · rw [Http1DecoderBody.advance_eq]
    rw [hs]
    dsimp only
    rw [hcall]
    simp only [bind_ok]
    rfl
  · obtain ⟨h4, h5⟩ := h3 (by rw [htk]; omega)
    exact ⟨by rw [h4, htk]; omega, h5⟩

/-- At the end of a body: `EndBody`, and the message stops with what follows
it. -/
theorem advance_finish {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (hs : self.state = .Finish) :
    http1.decoder.Decoder.advance self segment out =
      ok (false, { self with fields := 0#usize, state := .Stopped self.after },
        { out with event := some .EndBody, stop := some self.after }) := by
  rw [Http1DecoderBody.advance_eq]
  rw [hs]
  simp [finish_spec]

/-- Once the message is over: nothing more is read, and the step says what
follows it. -/
theorem advance_stopped {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (after : http1.head.After) (hs : self.state = .Stopped after) :
    http1.decoder.Decoder.advance self segment out =
      ok (false, self, { out with stop := some after }) := by
  rw [Http1DecoderBody.advance_eq]
  rw [hs]

/-- In the CRLF after chunk data: `chunk_end`. -/
theorem advance_chunk_end {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (after_cr : Bool) (hs : self.state = .ChunkEnd after_cr) :
    http1.decoder.Decoder.advance self segment out =
      http1.decoder.Decoder.chunk_end self segment out after_cr := by
  rw [Http1DecoderBody.advance_eq]
  rw [hs]

/-! ## The chunk-size line

`chunk_size` gives the octets of the segment to the chunk-size line reader
of `chunk_line.rs` (a run, then one octet), and once the reader is full it
reads what the reader gives. The reader is `Http1ChunkLine`'s, whose
abstract states (`Http1ChunkLineFacts.afeed`) read the spec's first chunk
size line (`Http1ChunkLineFacts.afeed_outcome`). -/

abbrev CL := http1.chunk_line.ChunkLine

/-- The middle of `chunk_size`, as the translation has it: one more octet
for a reader that is not full. -/
def sizeMid (rest : Slice U8) (cl : CL) (taken : Usize) (b1 : Bool) : Result (CL × Usize) :=
  if b1
  then ok (cl, taken)
  else
    do
    let byte ← http1.class.at rest taken
    if byte < 256#u16
    then
      let i ← lift (UScalar.cast .U8 byte)
      let cl2 ←
        http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte
          cl i
      let taken2 ← lift (core.num.Usize.wrapping_add taken 1#usize)
      ok (cl2, taken2)
    else ok (cl, taken)

/-- A chunk-size line with an exact size, as the translation reads it: zero
starts the trailer section, any other size the chunk's data. -/
def sizeExact {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) (i : Usize)
    (cl2 : CL) (size : U64) : Result (Bool × Decoder HEAD LINES × Step) :=
  match size with
  | 0#uscalar =>
    do
    let s ← http1.lines.Scanner.new false
    ok (true,
      {
        self
          with
          state := http1.decoder.State.Trailers,
          scanner := s,
          buffered := false,
          filled := 0#usize,
          fields := 0#usize,
          check := http1.decoder.TrailerCheck.NEW,
          line := cl2
      }, { out with consumed := i })
  | _ =>
    do
    let i1 ← lift (core.num.U64.wrapping_sub self.budget size)
    ok (true,
      {
        self
          with
          state := (http1.decoder.State.ChunkData size),
          budget := i1,
          line := cl2
      }, { out with consumed := i })

/-- A chunk larger than the content still taken, as the translation reads
it: a server refuses it, a client gives up. -/
def sizeTooLarge {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) (i : Usize)
    (cl2 : CL) : Result (Bool × Decoder HEAD LINES × Step) :=
  if self.server
  then
    do
    let (self1, out1) ←
      http1.decoder.Decoder.stop { self with line := cl2 }
        { out with consumed := i } (http1.decoder.Event.BrokenBody
        http1.head.RequestError.ContentTooLarge)
        http1.head.After.Close
    ok (false, self1, out1)
  else
    do
    let (self1, out1) ←
      http1.decoder.Decoder.give_up { self with line := cl2 }
        { out with consumed := i }
    ok (false, self1, out1)

/-- The end of `chunk_size`, as the translation has it, with its two
repeated parts named: what the reader gives once it is full. -/
def sizeTail {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) (cl1 : CL)
    (taken1 : Usize) : Result (Bool × Decoder HEAD LINES × Step) := do
  let i ← lift (core.num.Usize.wrapping_add out.consumed taken1)
  let b2 ←
    http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.full cl1
  if b2
  then
    let (o, cl2) ←
      http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.next
        cl1
    match o with
    | none =>
      let (self1, out1) ←
        http1.decoder.Decoder.stop { self with line := cl2 }
          { out with consumed := i } (http1.decoder.Event.BrokenBody
          http1.head.RequestError.BadChunked) http1.head.After.Close
      ok (false, self1, out1)
    | some r =>
      match r with
      | core.result.Result.Ok f =>
        match f with
        | fictionet_codec.parse.Fed.More _ => sizeTooLarge self out i cl2
        | fictionet_codec.parse.Fed.Last cs =>
          match cs with
          | http1.chunk_line.ChunkSize.Exact size => sizeExact self out i cl2 size
          | http1.chunk_line.ChunkSize.TooLarge => sizeTooLarge self out i cl2
      | core.result.Result.Err _ =>
        let (self1, out1) ←
          http1.decoder.Decoder.stop { self with line := cl2 }
            { out with consumed := i } (http1.decoder.Event.BrokenBody
            http1.head.RequestError.BadChunked) http1.head.After.Close
        ok (false, self1, out1)
  else ok (true, { self with line := cl1 }, { out with consumed := i })

theorem sizeExact_zero {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step)
    (i : Usize) (cl2 : CL) (S : http1.lines.Scanner) (hS : http1.lines.Scanner.new false = ok S) :
    sizeExact self out i cl2 0#u64 = ok (true, { self with
      state := .Trailers, scanner := S, buffered := false, filled := 0#usize,
      fields := 0#usize, check := http1.decoder.TrailerCheck.NEW, line := cl2 },
      { out with consumed := i }) := by
  unfold sizeExact
  simp only [hS, bind_ok]
  rfl

theorem sizeExact_ne {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step)
    (i : Usize) (cl2 : CL) (size : U64) (h : size ≠ 0#u64) :
    sizeExact self out i cl2 size = ok (true, { self with
      state := .ChunkData size, budget := core.num.U64.wrapping_sub self.budget size,
      line := cl2 }, { out with consumed := i }) := by
  unfold sizeExact
  split
  · contradiction
  · simp only [lift, bind_ok]

theorem sizeTooLarge_server {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step)
    (i : Usize) (cl2 : CL) (h : self.server = true) :
    sizeTooLarge self out i cl2 = ok (false, { self with line := cl2, state := .Stopped .Close },
      { out with consumed := i, event := some (.BrokenBody .ContentTooLarge),
                 stop := some .Close }) := by
  unfold sizeTooLarge
  rw [ite_eq_left h]
  simp only [stop_spec, bind_ok]
  rfl

theorem sizeTooLarge_client {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step)
    (i : Usize) (cl2 : CL) (h : ¬ self.server = true) :
    sizeTooLarge self out i cl2 = ok (false, { self with line := cl2, state := .Stopped .Close },
      { out with consumed := i, stop := some .Close }) := by
  unfold sizeTooLarge
  rw [ite_eq_right h]
  simp only [give_up_spec, bind_ok]
  rfl

/-- `chunk_size` is its three parts. -/
theorem chunk_size_eq {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) :
    http1.decoder.Decoder.chunk_size self segment out = (do
      let rest ← http1.class.tail segment out.consumed
      let b ← core.slice.Slice.is_empty rest
      if b
      then ok (false, self, out)
      else
        let (taken, cl) ←
          http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.run
            self.line rest
        let b1 ←
          http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.full cl
        let (cl1, taken1) ← sizeMid rest cl taken b1
        sizeTail self out cl1 taken1) := by
  rw [Http1DecoderBody.chunk_size_eq]
  have bc : ∀ {α β : Type} (x : Result α) {f g : α → Result β},
      (∀ a, f a = g a) → Std.bind x f = Std.bind x g := fun x _ _ h => by
    congr 1; funext a; exact h a
  apply bc; intro rest
  apply bc; intro b
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply bc; rintro ⟨taken, cl⟩
    simp only [uncurry_apply_pair]
    apply bc; intro b1
    unfold sizeMid
    apply bc; rintro ⟨cl1, taken1⟩
    simp only [uncurry_apply_pair]
    unfold sizeTail
    apply bc; intro i
    apply bc; intro b2
    cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      apply bc; rintro ⟨o, cl2⟩
      simp only [uncurry_apply_pair]
      cases o with
      | none => rfl
      | some r =>
        cases r with
        | Err _ => rfl
        | Ok f =>
          cases f with
          | More _ => rfl
          | Last cs =>
            cases cs with
            | TooLarge => rfl
            | Exact size =>
              unfold sizeExact
              by_cases h0 : size = 0#u64
              · subst h0; rfl
              · simp only [h0, ↓reduceIte]
                split
                · exact absurd rfl h0
                · rfl
  · simp only [↓reduceIte]

/-- `sizeMid`: a reader that is not full takes the next octet, when there is
one. What it takes is fed to the reader. -/
theorem sizeMid_spec (rest : Slice U8) (cl : CL) (taken : Usize) {ch : Http1Spec.Choices}
    {most : U64} {a : Http1ChunkLine.F.St} (hrel : Http1ChunkLine.Rel ch most cl a)
    (ht : taken.val ≤ rest.length) :
    ∃ cl1 taken1, sizeMid rest cl taken cl.given = ok (cl1, taken1) ∧
      taken.val ≤ taken1.val ∧ taken1.val ≤ rest.length ∧
      Http1ChunkLine.chunkLineParser.feed cl
          ((rest.val.drop taken.val).take (taken1.val - taken.val)) = (cl1, []) ∧
      (cl.given = false → taken.val < rest.length → taken1.val = taken.val + 1) := by
  have hmax : rest.length ≤ Usize.max := rest.property
  unfold sizeMid
  cases hg : cl.given with
  | true =>
    refine ⟨cl, taken, by simp, le_refl _, ht, ?_, fun h => by cases h⟩
    simp [Parser.feed, CodecInputProofs.feed]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hin : taken.val < rest.length
    · rw [at_lt rest taken hin]
      simp only [bind_ok]
      rw [ite_eq_left (Http1Bridge.cast16_lt _)]
      simp only [lift, bind_ok, Http1Bridge.cast8_cast16]
      obtain ⟨cl2, hb, -⟩ := Http1ChunkLine.byte_spec hrel (rest.val[taken.val]'hin)
      rw [hb]
      simp only [bind_ok]
      have hv : (core.num.Usize.wrapping_add taken 1#usize).val = taken.val + 1 := by
        rw [wadd_val _ _ (by simp; omega)]
        simp
      refine ⟨cl2, _, rfl, by omega, by omega, ?_, fun _ _ => hv⟩
      rw [hv, Nat.add_sub_cancel_left]
      have hd : (rest.val.drop taken.val).take 1 = [rest.val[taken.val]'hin] := by
        rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hin]
        rfl
      rw [hd]
      have hfull : Http1ChunkLine.chunkLineParser.full cl = false := by
        rw [Http1ChunkLine.parser_full]; exact hg
      have hbyte : Http1ChunkLine.chunkLineParser.byte cl (rest.val[taken.val]'hin) = cl2 :=
        byteMeaning_of_eq _ _ _ _ hb
      simp [Parser.feed, CodecInputProofs.feed, hfull, hbyte]
    · rw [at_ge rest taken (by simp only [Slice.length] at hin ⊢; omega)]
      simp only [bind_ok]
      rw [ite_eq_right (by scalar_tac)]
      refine ⟨cl, taken, rfl, le_refl _, ht, ?_, fun _ h => absurd h hin⟩
      simp [Parser.feed, CodecInputProofs.feed]

/-- What `sizeTail` does, by the reader's abstract state: a reader still
running needs more octets and the step goes on; a size of zero starts the
trailer section; a size within the content still taken starts the chunk's
data and takes the size from the budget; a larger one is refused (a server
answers `ContentTooLarge`, RFC 9110 15.5.14; a client gives up and closes,
RFC 9112 9.5); a line that cannot be a chunk-size line is `badChunked`. -/
def SizeStep {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) (cl : CL)
    (i : Usize) : Http1ChunkLine.F.St → Bool × Decoder HEAD LINES × Step → Prop
  | .running _ _ _, r => r = (true, { self with line := cl }, { out with consumed := i })
  | .done v, r =>
    (v = 0 → ∃ s, http1.lines.Scanner.new false = ok s ∧
      r = (true, { self with
        state := .Trailers, scanner := s, buffered := false, filled := 0#usize,
        fields := 0#usize, check := http1.decoder.TrailerCheck.NEW,
        line := { cl with out := none } }, { out with consumed := i })) ∧
    (0 < v → v ≤ self.budget.val → ∃ size : U64, size.val = v ∧
      r = (true, { self with
        state := .ChunkData size, budget := core.num.U64.wrapping_sub self.budget size,
        line := { cl with out := none } }, { out with consumed := i })) ∧
    (self.budget.val < v →
      (self.server = true → r = (false, { self with
        line := { cl with out := none }, state := .Stopped .Close },
        { out with
          consumed := i, event := some (.BrokenBody .ContentTooLarge),
          stop := some .Close })) ∧
      (self.server = false → r = (false, { self with
        line := { cl with out := none }, state := .Stopped .Close },
        { out with consumed := i, stop := some .Close })))
  | .failed, r => r = (false, { self with
      line := { cl with out := none }, state := .Stopped .Close },
      { out with consumed := i, event := some (.BrokenBody .BadChunked), stop := some .Close })

theorem sizeTail_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) (out : Step) (cl : CL)
    (taken : Usize) (ch : Http1Spec.Choices) (a : Http1ChunkLine.F.St)
    (hrel : Http1ChunkLine.Rel ch self.budget cl a) :
    ∃ r, sizeTail self out cl taken = ok r ∧
      SizeStep self out cl (core.num.Usize.wrapping_add out.consumed taken) a r := by
  unfold sizeTail
  simp only [lift, bind_ok, Http1ChunkLine.full_eq]
  match a, hrel with
  | .running g cr v, hrel =>
    rw [hrel.2.2.1]
    exact ⟨_, rfl, rfl⟩
  | .failed, hrel =>
    obtain ⟨hg, ho⟩ := hrel
    rw [hg]
    simp only [↓reduceIte, Http1ChunkLine.next_eq, bind_ok, ho]
    refine ⟨(false, { self with line := { cl with out := none }, state := .Stopped .Close },
      { out with
        consumed := core.num.Usize.wrapping_add out.consumed taken,
        event := some (.BrokenBody .BadChunked), stop := some .Close }), ?_, rfl⟩
    simp only [stop_spec, bind_ok]
    rfl
  | .done v, hrel =>
    obtain ⟨hg, ho⟩ := hrel
    rw [hg]
    simp only [↓reduceIte, Http1ChunkLine.next_eq, bind_ok, ho]
    by_cases hle : v ≤ self.budget.val
    · have hs : Http1ChunkLine.sizeOf self.budget v = .Exact ⟨BitVec.ofNat 64 v⟩ := by
        simp [Http1ChunkLine.sizeOf, hle]
      have hval : (⟨BitVec.ofNat 64 v⟩ : U64).val = v := by
        show (BitVec.ofNat 64 v).toNat = v
        rw [BitVec.toNat_ofNat]
        have := self.budget.hmax
        exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits] at this ⊢; omega)
      rw [hs]
      generalize hsz : (⟨BitVec.ofNat 64 v⟩ : U64) = size at hval ⊢
      obtain ⟨S, hS⟩ : ∃ S, http1.lines.Scanner.new false = ok S :=
        ⟨_, Http1BridgeLines.scanner_new_eq false⟩
      by_cases h0 : v = 0
      · have hz : size = 0#u64 := UScalar.eq_of_val_eq (by rw [hval, h0]; rfl)
        subst hz
        refine ⟨_, sizeExact_zero self out _ _ S hS, ?_⟩
        simp only [SizeStep]
        exact ⟨fun _ => ⟨S, hS, rfl⟩, fun h => absurd h (by omega),
          fun h => absurd h (by omega)⟩
      · have hne : size ≠ 0#u64 := by
          intro e
          apply h0
          have h1 := congrArg UScalar.val e
          have h2 : (0#u64 : U64).val = 0 := by simp
          omega
        refine ⟨_, sizeExact_ne self out _ _ size hne, ?_⟩
        simp only [SizeStep]
        exact ⟨fun h => absurd h h0, fun _ _ => ⟨size, hval, rfl⟩,
          fun h => absurd h (by omega)⟩
    · have hs : Http1ChunkLine.sizeOf self.budget v = .TooLarge := by
        simp [Http1ChunkLine.sizeOf, hle]
      rw [hs]
      by_cases hsv : self.server = true
      · refine ⟨_, sizeTooLarge_server self out _ _ hsv, ?_⟩
        unfold SizeStep
        refine ⟨fun h => absurd h (by omega), fun _ h => absurd h hle,
          fun _ => ⟨fun _ => rfl, fun h => ?_⟩⟩
        rw [hsv] at h
        cases h
      · refine ⟨_, sizeTooLarge_client self out _ _ hsv, ?_⟩
        unfold SizeStep
        exact ⟨fun h => absurd h (by omega), fun _ h => absurd h hle,
          fun _ => ⟨fun h => absurd h hsv, fun _ => rfl⟩⟩

/-- `chunk_size`: with octets left in the segment, the reader takes `k ≥ 1`
of them, and its abstract state is `afeed` of the spec octets taken; what
the step gives is `SizeStep` for that state. With none left, the step needs
the next segment. -/
theorem chunk_size_spec {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (ch : Http1Spec.Choices) (g : Http1ChunkLine.F.Spot) (cr : Bool) (v : Nat)
    (hrel : Http1ChunkLine.Rel ch self.budget self.line (.running g cr v)) :
    (segment.length = out.consumed.val →
      http1.decoder.Decoder.chunk_size self segment out = ok (false, self, out)) ∧
    (out.consumed.val < segment.length → ∃ k a cl i r,
      http1.decoder.Decoder.chunk_size self segment out = ok r ∧
      0 < k ∧ k ≤ segment.length - out.consumed.val ∧ i.val = out.consumed.val + k ∧
      Http1ChunkLineFacts.afeed ch (.running g cr v)
          (Http1ChunkLine.specBytes ((segment.val.drop out.consumed.val).take k)) = (a, []) ∧
      Http1ChunkLine.Rel ch self.budget cl a ∧ SizeStep self out cl i a r) := by
  obtain ⟨rest, htail, hrv⟩ := Http1Bridge.tail_spec segment out.consumed
  have hlen : rest.length = segment.length - out.consumed.val := by
    simp only [Slice.length, hrv, List.length_drop]
  have hmax : segment.length ≤ Usize.max := segment.property
  rw [chunk_size_eq, htail]
  simp only [bind_ok, core.slice.Slice.is_empty]
  refine ⟨fun he => ?_, fun hin => ?_⟩
  · have h0 : rest.length = 0 := by omega
    simp only [h0, decide_true, ↓reduceIte]
  · have h0 : ¬ rest.length = 0 := by omega
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hf : Http1ChunkLine.chunkLineParser.full self.line = false := by
      rw [Http1ChunkLine.parser_full]; exact hrel.2.2.1
    obtain ⟨n, t1, hrun, hnl, hfeed⟩ := Http1ChunkLine.run_eq_feed hrel hf rest
    rw [hrun]
    simp only [bind_ok, Http1ChunkLine.full_eq]
    have hR1 := (Http1ChunkLine.feed_rel (rest.val.take n.val) self.line _ hrel).1
    rw [hfeed] at hR1
    obtain ⟨cl1, taken1, hmid, hle1, hle2, hfeed2, hstep⟩ := sizeMid_spec rest t1 n hR1 hnl
    -- the reader took the run's octets, then `sizeMid`'s
    have htake : rest.val.take taken1.val =
        rest.val.take n.val ++ (rest.val.drop n.val).take (taken1.val - n.val) := by
      have e := List.take_add (l := rest.val) (i := n.val) (j := taken1.val - n.val)
      rwa [Nat.add_sub_of_le hle1] at e
    have hfeed3 : Http1ChunkLine.chunkLineParser.feed self.line (rest.val.take taken1.val) =
        (cl1, []) := by
      rw [htake]
      unfold Parser.feed
      rw [CodecInputProofs.feed_cut]
      have hf1 : CodecInputProofs.feed Http1ChunkLine.chunkLineParser.full
          Http1ChunkLine.chunkLineParser.byte self.line (rest.val.take n.val) = (t1, []) := hfeed
      rw [hf1]
      simp only [↓reduceIte]
      exact hfeed2
    obtain ⟨hR, hS⟩ := Http1ChunkLine.feed_rel (rest.val.take taken1.val) self.line _ hrel
    rw [hfeed3] at hR hS
    have hS' : (Http1ChunkLineFacts.afeed ch (.running g cr v)
        (Http1ChunkLine.specBytes (rest.val.take taken1.val))).2 = [] := by
      rw [← hS]; rfl
    -- at least one octet is taken
    have hk : 0 < taken1.val := by
      by_contra hz
      have hz' : taken1.val = 0 := by omega
      have hn0 : n.val = 0 := by omega
      cases hg1 : t1.given
      · have := hstep hg1 (by omega)
        omega
      · have ht1 : self.line = t1 := by
          rw [hn0] at hfeed
          simp only [List.take_zero, Parser.feed, CodecInputProofs.feed, Prod.mk.injEq,
            and_true] at hfeed
          exact hfeed
        rw [← ht1, hrel.2.2.1] at hg1
        cases hg1
    obtain ⟨r, hst, hss⟩ := sizeTail_spec self out cl1 taken1 ch _ hR
    have heq : (do
        let (cl1, taken1) ← sizeMid rest t1 n t1.given
        sizeTail self out cl1 taken1) = ok r := by
      rw [hmid]
      simp only [bind_ok]
      exact hst
    refine ⟨taken1.val, _, cl1, _, r, heq, hk, by omega, ?_, ?_, hR, hss⟩
    · rw [wadd_val _ _ (by omega)]
    · rw [← hrv]
      exact Prod.ext rfl hS'

/-- In a chunk-size line: `chunk_size`. -/
theorem advance_chunk_size {HEAD LINES : Usize} (self : Decoder HEAD LINES) (segment : Slice U8)
    (out : Step) (hs : self.state = .ChunkSize) :
    http1.decoder.Decoder.advance self segment out =
      http1.decoder.Decoder.chunk_size self segment out := by
  rw [Http1DecoderBody.advance_eq]
  rw [hs]

#print axioms max_start_spec
#print axioms fits_spec
#print axioms chunk_line_rel
#print axioms begin_spec
#print axioms enter_spec
#print axioms content_spec
#print axioms chunk_end_past
#print axioms chunk_end_cr
#print axioms chunk_end_lf
#print axioms consumed_succ
#print axioms advance_length
#print axioms advance_chunk_data
#print axioms advance_until_close
#print axioms advance_finish
#print axioms advance_stopped
#print axioms advance_chunk_end

#print axioms sizeExact_zero
#print axioms sizeExact_ne
#print axioms sizeTooLarge_server
#print axioms sizeTooLarge_client
#print axioms sizeMid_spec
#print axioms sizeTail_spec
#print axioms chunk_size_spec
#print axioms advance_chunk_size

end Http1BridgeDecoder
