module

public import FictionetProtoHttp1
public import Http1DecoderBody.HeadSpecs
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_scan
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_trailers

/-! # Sole-owner specs for `decoder.rs` scan and trailers helpers -/

@[expose] public section

namespace Http1DecoderBody

open Aeneas Aeneas.Std Result
open fictionet_proto_http1

private theorem bind_congr''' {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : Std.bind x f = Std.bind x g := by
  congr 1
  funext a
  exact h a

theorem scan_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (rest : Slice U8) (bounds : http1.lines.Bounds) :
    http1.decoder.Decoder.scan self rest bounds = (
      if self.buffered then do
        let room ← lift (core.num.Usize.wrapping_sub HEAD self.filled)
        let i := Slice.len rest
        let count ← if i < room then ok (Slice.len rest) else ok room
        let «end» ← lift (core.num.Usize.wrapping_add self.filled count)
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut self.buffer)
        let s1 ← http1.class.part rest 0#usize count
        let s2 ← http1.class.keep s self.filled s1
        let a := to_slice_mut_back s2
        let s3 ← lift (Array.to_slice a)
        let s4 ← http1.class.part s3 0#usize «end»
        let (found, s5, a1) ← http1.lines.Scanner.scan self.scanner s4 self.rows bounds
        let i1 ← http1.lines.Scanner.taken s5
        let taken ← lift (core.num.Usize.wrapping_sub i1 self.filled)
        match found with
        | .More =>
          ok ((.More, count), { self with scanner := s5, filled := «end», rows := a1, buffer := a })
        | .End _ =>
          ok ((found, taken), { self with scanner := s5, filled := i1, rows := a1, buffer := a })
        | .EndOver _ =>
          ok ((found, taken), { self with scanner := s5, filled := i1, rows := a1, buffer := a })
        | .BareLf =>
          if taken < count then
            ok ((found, taken), { self with scanner := s5, filled := «end», rows := a1, buffer := a })
          else
            ok ((found, count), { self with scanner := s5, filled := «end», rows := a1, buffer := a })
        | .Start _ =>
          if taken < count then
            ok ((found, taken), { self with scanner := s5, filled := «end», rows := a1, buffer := a })
          else
            ok ((found, count), { self with scanner := s5, filled := «end», rows := a1, buffer := a })
        | .TooLarge =>
          if taken < count then
            ok ((found, taken), { self with scanner := s5, filled := «end», rows := a1, buffer := a })
          else
            ok ((found, count), { self with scanner := s5, filled := «end», rows := a1, buffer := a })
        | .BareLfOver =>
          if taken < count then
            ok ((found, taken), { self with scanner := s5, filled := «end», rows := a1, buffer := a })
          else
            ok ((found, count), { self with scanner := s5, filled := «end», rows := a1, buffer := a })
      else do
        let (found, s, a) ← http1.lines.Scanner.scan self.scanner rest self.rows bounds
        let b ← match found with | .More => ok true | _ => ok false
        if b then
          let room ← lift (core.num.Usize.wrapping_sub HEAD 0#usize)
          let i := Slice.len rest
          let count ← if i < room then ok (Slice.len rest) else ok room
          let «end» ← lift (core.num.Usize.wrapping_add 0#usize count)
          let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut self.buffer)
          let s2 ← http1.class.part rest 0#usize count
          let s3 ← http1.class.keep s1 0#usize s2
          let a1 := to_slice_mut_back s3
          let s4 ← lift (Array.to_slice a1)
          let s5 ← http1.class.part s4 0#usize «end»
          let (found1, s6, a2) ← http1.lines.Scanner.scan s s5 a bounds
          let i1 ← http1.lines.Scanner.taken s6
          let taken ← lift (core.num.Usize.wrapping_sub i1 0#usize)
          match found1 with
          | .More =>
            ok ((.More, count),
              { self with scanner := s6, buffered := true, filled := «end», rows := a2, buffer := a1 })
          | .End _ =>
            ok ((found1, taken),
              { self with scanner := s6, buffered := true, filled := i1, rows := a2, buffer := a1 })
          | .EndOver _ =>
            ok ((found1, taken),
              { self with scanner := s6, buffered := true, filled := i1, rows := a2, buffer := a1 })
          | .BareLf =>
            if taken < count then
              ok ((found1, taken),
                { self with scanner := s6, buffered := true, filled := «end», rows := a2, buffer := a1 })
            else
              ok ((found1, count),
                { self with scanner := s6, buffered := true, filled := «end», rows := a2, buffer := a1 })
          | .Start _ =>
            if taken < count then
              ok ((found1, taken),
                { self with scanner := s6, buffered := true, filled := «end», rows := a2, buffer := a1 })
            else
              ok ((found1, count),
                { self with scanner := s6, buffered := true, filled := «end», rows := a2, buffer := a1 })
          | .TooLarge =>
            if taken < count then
              ok ((found1, taken),
                { self with scanner := s6, buffered := true, filled := «end», rows := a2, buffer := a1 })
            else
              ok ((found1, count),
                { self with scanner := s6, buffered := true, filled := «end», rows := a2, buffer := a1 })
          | .BareLfOver =>
            if taken < count then
              ok ((found1, taken),
                { self with scanner := s6, buffered := true, filled := «end», rows := a2, buffer := a1 })
            else
              ok ((found1, count),
                { self with scanner := s6, buffered := true, filled := «end», rows := a2, buffer := a1 })
        else
          let i ← http1.lines.Scanner.taken s
          ok ((found, i), { self with scanner := s, rows := a })) := by
  unfold http1.decoder.Decoder.scan
  cases self.buffered
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_congr'''; rintro ⟨found, s, a⟩
    simp only [uncurry_apply_pair]
    cases found with
    | More =>
      simp only [Std.bind_ok, ↓reduceIte]
      apply bind_congr'''; intro room
      apply bind_congr'''; intro count
      apply bind_congr'''; intro «end»
      apply bind_congr'''; rintro ⟨s1, back⟩
      simp only [uncurry_apply_pair]
      apply bind_congr'''; intro s2
      apply bind_congr'''; intro s3
      apply bind_congr'''; intro s4
      apply bind_congr'''; intro s5
      apply bind_congr'''; rintro ⟨found1, s6, a2⟩
      simp only [uncurry_apply_pair]
      apply bind_congr'''; intro i1
      apply bind_congr'''; intro taken
      cases found1 <;> rfl
    | _ => simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    apply bind_congr'''; intro room
    apply bind_congr'''; intro count
    apply bind_congr'''; intro «end»
    apply bind_congr'''; rintro ⟨s, back⟩
    simp only [uncurry_apply_pair]
    apply bind_congr'''; intro s1
    apply bind_congr'''; intro s2
    apply bind_congr'''; intro s3
    apply bind_congr'''; intro s4
    apply bind_congr'''; rintro ⟨found, s5, a1⟩
    simp only [uncurry_apply_pair]
    apply bind_congr'''; intro i1
    apply bind_congr'''; intro taken
    cases found <;> rfl

theorem trailers_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (segment : Slice U8) (out : http1.decoder.Step) :
    http1.decoder.Decoder.trailers self segment out = (do
      let rest ← http1.class.tail segment out.consumed
      let b ← core.slice.Slice.is_empty rest
      if b then ok (false, self, out)
      else
        let ((found, taken), self1) ← http1.decoder.Decoder.scan self rest self.trailer_bounds
        let self2 ← if self.buffered then ok self1 else ok { self1 with origin := out.consumed }
        let i ← lift (core.num.Usize.wrapping_add out.consumed taken)
        let bytes ←
          if self2.buffered then do
            let s ← lift (Array.to_slice self2.buffer)
            http1.class.part s 0#usize self2.filled
          else ok rest
        let b1 ←
          match found with
          | .EndOver _ => ok true
          | .TooLarge => ok true
          | .BareLfOver => ok true
          | _ => ok false
        let b2 ←
          match found with
          | .BareLf => ok true
          | _ => ok false
        let i1 ← http1.lines.Scanner.over_at self2.scanner bytes self.trailer_bounds
        let b3 ←
          match found with
          | .More => ok true
          | .End _ => ok true
          | _ => ok false
        let (tc, flaw) ←
          if (b1 || (b2 && (i1 != core.num.Usize.MAX))) || b3 then do
            let s ← lift (Array.to_slice self2.rows)
            let (flaw1, tc1) ← http1.decoder.trailer_flaw self2.check self2.scanner s bytes
            ok (tc1, flaw1)
          else ok (self2.check, true)
        let flaw1 ←
          if flaw && (b1 || (b2 && (i1 != core.num.Usize.MAX))) then do
            let s ← lift (Array.to_slice self2.rows)
            let ruled ← http1.decoder.ruled_out_at self2.scanner s bytes
            if self2.server then ok (ruled < i1) else ok (ruled <= i1)
          else ok flaw
        if flaw1 then
          let (self3, out1) ←
            http1.decoder.Decoder.stop { self2 with check := tc } { out with consumed := i }
              (.BrokenBody .BadChunked) .Close
          ok (false, self3, out1)
        else
          match found with
          | .More => ok (false, { self2 with check := tc }, { out with consumed := i })
          | .End length =>
            let (b4, i2, a, a1, count) ←
              if self2.server then
                ok (self2.buffered, self2.filled, self2.rows, self2.buffer, self2.scanner.count)
              else do
                let rest1 ←
                  if self2.buffered then do
                    let s ← lift (Array.to_slice self2.buffer)
                    http1.class.part s 0#usize self2.filled
                  else ok rest
                let s ← lift (Array.to_slice self2.rows)
                let b5 ← http1.decoder.folded rest1 s self2.scanner.count
                if b5 then
                  let (b6, i3, a2) ←
                    if self2.buffered then ok (self2.buffered, self2.filled, self2.buffer)
                    else do
                      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut self2.buffer)
                      let s2 ← http1.class.part rest 0#usize length
                      let s3 ← http1.class.keep s1 0#usize s2
                      let a3 := to_slice_mut_back s3
                      ok (true, length, a3)
                  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a2)
                  let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut self2.rows)
                  let (count1, s3, s4) ← http1.head.unfold s1 s2 self2.scanner.count
                  let a3 := to_slice_mut_back1 s4
                  let a4 := to_slice_mut_back s3
                  ok (b6, i3, a3, a4, count1)
                else
                  ok (self2.buffered, self2.filled, self2.rows, self2.buffer, self2.scanner.count)
            let (a2, «section») ←
              if b4 then do
                let s ← lift (Array.to_slice a1)
                let s1 ← http1.class.part s 0#usize i2
                let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a)
                let (section1, s3) ← http1.head.field_section s1 s2 count
                let a3 := to_slice_mut_back s3
                ok (a3, section1)
              else do
                let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
                let (section1, s1) ← http1.head.field_section rest s count
                let a3 := to_slice_mut_back s1
                ok (a3, section1)
            if «section».continuation then
              let (self3, out1) ←
                http1.decoder.Decoder.stop
                  { self2 with
                    buffered := b4, filled := i2, fields := count, check := tc,
                    rows := a2, buffer := a1 }
                  { out with consumed := i } (.BrokenBody .ObsFold) .Close
              ok (false, self3, out1)
            else
              let (self3, out1) ←
                http1.decoder.Decoder.stop
                  { self2 with
                    buffered := b4, filled := i2, fields := count, check := tc,
                    rows := a2, buffer := a1 }
                  { out with consumed := i } .EndBody self2.after
              ok (false, self3, out1)
          | _ =>
            if self2.server then
              let (self3, out1) ←
                http1.decoder.Decoder.stop { self2 with check := tc } { out with consumed := i }
                  (.BrokenBody .TrailerTooLarge) .Close
              ok (false, self3, out1)
            else
              let (self3, out1) ←
                http1.decoder.Decoder.give_up { self2 with check := tc } { out with consumed := i }
              ok (false, self3, out1)) := by
  unfold http1.decoder.Decoder.trailers
  apply bind_congr'''; intro rest
  apply bind_congr'''; intro b
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_congr'''; rintro ⟨⟨found, taken⟩, self1⟩
    simp only [uncurry_apply_pair]
    apply bind_congr'''; intro self2
    apply bind_congr'''; intro i
    apply bind_congr'''; intro bytes
    cases found <;> simp only [Std.bind_ok]
  · simp only [↓reduceIte]

end Http1DecoderBody
