module

public import FictionetProtoHttp1
public import Http1DecoderBody.HeadSpecs
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_stop
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_give_up
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_finish
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_begin
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_impl_request
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_impl_response
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_chunk_line
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_enter
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_content
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_chunk_end
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_chunk_size
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_advance
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_step_loop
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_end
import all FictionetProtoHttp1.Groups.http1_decoder_bounds
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_new
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_impl_server
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_client
import all FictionetProtoHttp1.Groups.http1_decoder_folded_loop
import all FictionetProtoHttp1.Groups.http1_decoder_TrailerCheck_NEW

/-! # Sole-owner specs for `decoder.rs` core state transitions and constructors -/

@[expose] public section

namespace Http1DecoderBody

open Aeneas Aeneas.Std Result
open fictionet_proto_http1

private theorem bind_congr' {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : Std.bind x f = Std.bind x g := by
  congr 1
  funext a
  exact h a

theorem stop_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (out : http1.decoder.Step) (event : http1.decoder.Event) (after : http1.head.After) :
    http1.decoder.Decoder.stop self out event after =
      ok ({ self with state := .Stopped after },
        { out with event := some event, stop := some after }) := by rfl

theorem give_up_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (out : http1.decoder.Step) :
    http1.decoder.Decoder.give_up self out =
      ok ({ self with state := .Stopped .Close }, { out with stop := some .Close }) := by rfl

theorem finish_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (out : http1.decoder.Step) :
    http1.decoder.Decoder.finish self out =
      http1.decoder.Decoder.stop { self with fields := 0#usize } out .EndBody self.after := by rfl

theorem begin_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES) :
    http1.decoder.Decoder.begin self = (do
      let s ← http1.lines.Scanner.new true
      ok { self with
        state := .Head, scanner := s, buffered := false, filled := 0#usize,
        origin := 0#usize, fields := 0#usize }) := by rfl

theorem request_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES) :
    http1.decoder.Decoder.impl.request self = http1.decoder.Decoder.begin self := by rfl

theorem response_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (asked : http1.head.Asked) :
    http1.decoder.Decoder.impl.response self asked =
      http1.decoder.Decoder.begin { self with asked } := by rfl

theorem chunk_line_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES) :
    http1.decoder.Decoder.chunk_line self = (do
      let cl ← http1.chunk_line.ChunkLine.new self.budget false
      ok { self with state := .ChunkSize, line := cl }) := by rfl

theorem enter_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (kind : http1.head.BodyKind) (out : http1.decoder.Step) :
    http1.decoder.Decoder.enter self kind out =
      match kind with
      | .None | .Tunnel | .Switched =>
        ok ({ self with state := .Stopped self.after }, { out with stop := some self.after })
      | .Chunked => do
        let self1 ← http1.decoder.Decoder.chunk_line self
        ok (self1, out)
      | .UntilClose => ok ({ self with state := .UntilClose }, out)
      | .Length length =>
        if length = 0#u64 then
          ok ({ self with state := .Stopped self.after }, { out with stop := some self.after })
        else ok ({ self with state := .Length length }, out) := by
  unfold http1.decoder.Decoder.enter
  cases kind with
  | Length length =>
    by_cases h : length = 0#u64
    · subst h; rfl
    · simp only [h, ↓reduceIte]
      split
      · exact absurd rfl h
      · rfl
  | _ => rfl

theorem content_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (segment : Slice U8) (out : http1.decoder.Step) (left : U64) :
    http1.decoder.Decoder.content self segment out left = (do
      let i := Slice.len segment
      let «have» ← lift (core.num.Usize.wrapping_sub i out.consumed)
      let i1 ← lift (UScalar.cast .U64 «have»)
      let count ← if i1 < left then ok «have» else ok (UScalar.cast .Usize left)
      if count = 0#usize then ok (left, self, out)
      else
        let «end» ← lift (core.num.Usize.wrapping_add out.consumed count)
        let i2 ← lift (UScalar.cast .U64 count)
        let left1 ← lift (core.num.U64.wrapping_sub left i2)
        ok (left1, self, { out with
          consumed := «end»,
          event := some (.Content { start := out.consumed, «end» }) })) := by rfl

theorem chunk_end_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (segment : Slice U8) (out : http1.decoder.Step) (after_cr : Bool) :
    http1.decoder.Decoder.chunk_end self segment out after_cr = (do
      let byte ← http1.class.at segment out.consumed
      if byte = 256#u16 then ok (false, self, out)
      else
        let want ← if after_cr then ok 10#u8 else ok 13#u8
        let i ← lift (UScalar.cast .U16 want)
        if byte != i then
          let (self1, out1) ←
            http1.decoder.Decoder.stop self out (.BrokenBody .BadChunked) .Close
          ok (false, self1, out1)
        else
          let i1 ← lift (core.num.Usize.wrapping_add out.consumed 1#usize)
          if after_cr then
            let self1 ← http1.decoder.Decoder.chunk_line self
            ok (true, self1, { out with consumed := i1 })
          else
            ok (true, { self with state := .ChunkEnd true }, { out with consumed := i1 })) := by rfl

theorem chunk_size_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (segment : Slice U8) (out : http1.decoder.Step) :
    http1.decoder.Decoder.chunk_size self segment out = (do
      let rest ← http1.class.tail segment out.consumed
      let b ← core.slice.Slice.is_empty rest
      if b then ok (false, self, out)
      else
        let (taken, cl) ←
          http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.run self.line rest
        let b1 ← http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.full cl
        let (cl1, taken1) ←
          if b1 then ok (cl, taken)
          else do
            let byte ← http1.class.at rest taken
            if byte < 256#u16 then
              let i ← lift (UScalar.cast .U8 byte)
              let cl2 ← http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.byte cl i
              let taken2 ← lift (core.num.Usize.wrapping_add taken 1#usize)
              ok (cl2, taken2)
            else ok (cl, taken)
        let i ← lift (core.num.Usize.wrapping_add out.consumed taken1)
        let b2 ← http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseBytewise.full cl1
        if b2 then
          let (o, cl2) ←
            http1.chunk_line.ChunkLine.Insts.Fictionet_codecParseParseChunkSizeChunkLineError.next cl1
          match o with
          | none =>
            let (self1, out1) ←
              http1.decoder.Decoder.stop { self with line := cl2 } { out with consumed := i }
                (.BrokenBody .BadChunked) .Close
            ok (false, self1, out1)
          | some r =>
            match r with
            | .Ok f =>
              match f with
              | .More _ =>
                if self.server then
                  let (self1, out1) ←
                    http1.decoder.Decoder.stop { self with line := cl2 } { out with consumed := i }
                      (.BrokenBody .ContentTooLarge) .Close
                  ok (false, self1, out1)
                else
                  let (self1, out1) ←
                    http1.decoder.Decoder.give_up { self with line := cl2 } { out with consumed := i }
                  ok (false, self1, out1)
              | .Last cs =>
                match cs with
                | .Exact size =>
                  if size = 0#u64 then
                    let s ← http1.lines.Scanner.new false
                    ok (true,
                      { self with
                        state := .Trailers, scanner := s, buffered := false,
                        filled := 0#usize, fields := 0#usize, check := http1.decoder.TrailerCheck.NEW,
                        line := cl2 },
                      { out with consumed := i })
                  else
                    let i1 ← lift (core.num.U64.wrapping_sub self.budget size)
                    ok (true,
                      { self with state := .ChunkData size, budget := i1, line := cl2 },
                      { out with consumed := i })
                | .TooLarge =>
                  if self.server then
                    let (self1, out1) ←
                      http1.decoder.Decoder.stop { self with line := cl2 } { out with consumed := i }
                        (.BrokenBody .ContentTooLarge) .Close
                    ok (false, self1, out1)
                  else
                    let (self1, out1) ←
                      http1.decoder.Decoder.give_up { self with line := cl2 } { out with consumed := i }
                    ok (false, self1, out1)
            | .Err _ =>
              let (self1, out1) ←
                http1.decoder.Decoder.stop { self with line := cl2 } { out with consumed := i }
                  (.BrokenBody .BadChunked) .Close
              ok (false, self1, out1)
        else ok (true, { self with line := cl1 }, { out with consumed := i })) := by
  unfold http1.decoder.Decoder.chunk_size
  apply bind_congr'; intro rest
  apply bind_congr'; intro b
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_congr'; rintro ⟨taken, cl⟩
    simp only [uncurry_apply_pair]
    apply bind_congr'; intro b1
    apply bind_congr'; rintro ⟨cl1, taken1⟩
    simp only [uncurry_apply_pair]
    apply bind_congr'; intro i
    apply bind_congr'; intro b2
    cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      apply bind_congr'; rintro ⟨o, cl2⟩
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
              by_cases h0 : size = 0#u64
              · subst h0; rfl
              · simp only [h0, ↓reduceIte]
                split
                · exact absurd rfl h0
                · rfl
  · simp only [↓reduceIte]

theorem advance_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (segment : Slice U8) (out : http1.decoder.Step) :
    http1.decoder.Decoder.advance self segment out =
      match self.state with
      | .Head => http1.decoder.Decoder.head self segment out
      | .Length left => do
        let (rest, self1, out1) ← http1.decoder.Decoder.content self segment out left
        if rest = 0#u64 then ok (false, { self1 with state := .Finish }, out1)
        else ok (false, { self1 with state := .Length rest }, out1)
      | .ChunkSize => http1.decoder.Decoder.chunk_size self segment out
      | .ChunkData left => do
        let (rest, self1, out1) ← http1.decoder.Decoder.content self segment out left
        if rest = 0#u64 then ok (false, { self1 with state := .ChunkEnd false }, out1)
        else ok (false, { self1 with state := .ChunkData rest }, out1)
      | .ChunkEnd after_cr => http1.decoder.Decoder.chunk_end self segment out after_cr
      | .Trailers => http1.decoder.Decoder.trailers self segment out
      | .UntilClose => do
        let (_, self1, out1) ← http1.decoder.Decoder.content self segment out core.num.U64.MAX
        ok (false, self1, out1)
      | .Finish => do
        let (self1, out1) ← http1.decoder.Decoder.finish self out
        ok (false, self1, out1)
      | .Stopped after => ok (false, self, { out with stop := some after }) := by
  unfold http1.decoder.Decoder.advance
  cases self.state <;> rfl

theorem step_loop_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (segment : Slice U8) (out : http1.decoder.Step) (going : Bool) :
    http1.decoder.Decoder.step_loop self segment out going =
      if going then do
        let (going1, self1, out1) ← http1.decoder.Decoder.advance self segment out
        http1.decoder.Decoder.step_loop self1 segment out1 going1
      else ok (out, self) := by
  rw [http1.decoder.Decoder.step_loop.eq_1]

theorem step_loop_fixpoint_induct {HEAD LINES : Usize} (seg : Slice U8)
    (motive : (http1.decoder.Decoder HEAD LINES → http1.decoder.Step → Bool →
      Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) → Prop)
    (adm : Lean.Order.admissible motive)
    (step : ∀ f, motive f → motive (fun self out going =>
      if going = true then do
        let (going1, self1, out1) ← http1.decoder.Decoder.advance self seg out
        f self1 out1 going1
      else ok (out, self))) :
    motive (fun d out going => http1.decoder.Decoder.step_loop d seg out going) :=
  http1.decoder.Decoder.step_loop.fixpoint_induct seg (motive := motive) adm step

theorem step_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (segment : Slice U8) :
    http1.decoder.Decoder.step self segment =
      http1.decoder.Decoder.step_loop self segment
        { consumed := 0#usize, event := none, stop := none } true := by rfl

theorem end_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES) :
    http1.decoder.Decoder.end self = (do
      let (self1, out) ←
        match self.state with
        | .Head =>
          if (self.server && self.buffered) && (self.filled != 0#usize) then do
            let s ← lift (Array.to_slice (Std.Array.empty U8))
            http1.decoder.Decoder.request_done self s .More
              { consumed := 0#usize, event := none, stop := none }
          else ok (self, ({ consumed := 0#usize, event := none, stop := none } : http1.decoder.Step))
        | .Finish =>
          http1.decoder.Decoder.finish self { consumed := 0#usize, event := none, stop := none }
        | .Stopped after =>
          ok (self, ({ consumed := 0#usize, event := none, stop := some after } : http1.decoder.Step))
        | _ =>
          ok (self, ({ consumed := 0#usize, event := none, stop := none } : http1.decoder.Step))
      let b := core.option.Option.is_none out.stop
      if b then
        ok ({ out with stop := some .Close }, { self1 with state := .Stopped .Close })
      else ok (out, self1)) := by
  unfold http1.decoder.Decoder.end
  cases self.state <;> rfl

theorem bounds_eq (limits : http1.head.Limits) (server head : Bool) :
    http1.decoder.bounds limits server head =
      if head then
        if server then
          ok ({
            empties := 1#usize, words := true, max_method := limits.max_method,
            max_target := limits.max_target, whole := false, max_section := limits.max_header,
            counts_end := true, max_line := limits.max_field_line, lf_first := false } : http1.lines.Bounds)
        else do
          let i ← http1.decoder.max_response limits
          ok ({
            empties := 0#usize, words := false, max_method := 0#usize, max_target := 0#usize,
            whole := true, max_section := i, counts_end := true,
            max_line := core.num.Usize.MAX, lf_first := true } : http1.lines.Bounds)
      else
        ok ({
          empties := 0#usize, words := false, max_method := 0#usize, max_target := 0#usize,
          whole := false, max_section := limits.max_trailer, counts_end := false,
          max_line := limits.max_field_line, lf_first := ¬ server } : http1.lines.Bounds) := by rfl

theorem new_eq (HEAD LINES : Usize) (config : http1.head.Config) (server : Bool) :
    http1.decoder.Decoder.new HEAD LINES config server = (do
      let b ← http1.decoder.fits config.limits HEAD LINES server
      if b then
        let s ← http1.lines.Scanner.new true
        let b1 ← http1.decoder.bounds config.limits server true
        let b2 ← http1.decoder.bounds config.limits server false
        let cl ← http1.chunk_line.ChunkLine.new 0#u64 false
        let a := Array.repeat LINES http1.lines.Row.EMPTY
        let a1 := Array.repeat HEAD 0#u8
        ok (some {
          config, server, asked := .Other, state := .Stopped .Next, scanner := s,
          buffered := false, filled := 0#usize, origin := 0#usize, fields := 0#usize,
          budget := 0#u64, after := .Close, head_bounds := b1, trailer_bounds := b2,
          check := http1.decoder.TrailerCheck.NEW, line := cl,
          request := http1.head.RequestHead.EMPTY, response := http1.head.ResponseHead.EMPTY,
          rows := a, buffer := a1 })
      else ok none) := by rfl

theorem server_eq (HEAD LINES : Usize) (config : http1.head.Config) :
    http1.decoder.Decoder.impl.server HEAD LINES config =
      http1.decoder.Decoder.new HEAD LINES config true := by rfl

theorem client_eq (HEAD LINES : Usize) (config : http1.head.Config) :
    http1.decoder.Decoder.client HEAD LINES config =
      http1.decoder.Decoder.new HEAD LINES config false := by rfl

theorem folded_loop_eq (bytes : Slice U8) (rows : Slice http1.lines.Row) (count : Usize)
    (found : Bool) (i : Usize) :
    http1.decoder.folded_loop bytes rows count found i =
      if i < count then do
        let r ← http1.lines.row rows i
        let i1 ← lift (UScalar.cast .Usize r.start)
        let first ← http1.class.at bytes i1
        let i2 ← lift (UScalar.cast .U16 32#u8)
        let i3 ← lift (UScalar.cast .U16 9#u8)
        let i4 ← lift (core.num.Usize.wrapping_add i 1#usize)
        http1.decoder.folded_loop bytes rows count ((found || (first = i2)) || (first = i3)) i4
      else ok found := by
  rw [http1.decoder.folded_loop]

theorem trailer_check_NEW_eq :
    http1.decoder.TrailerCheck.NEW =
      { rows := 0#usize, line := core.num.Usize.MAX, name_at := 0#usize, named := false } := by
  unfold http1.decoder.TrailerCheck.NEW; rfl

end Http1DecoderBody
