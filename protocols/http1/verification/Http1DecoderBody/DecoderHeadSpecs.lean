module

public import FictionetProtoHttp1
public import Http1DecoderBody.HeadSpecs
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_octets
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_head
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_request_done
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_response_done

/-! # Sole-owner specs for `decoder.rs` head and octets helpers -/

@[expose] public section

namespace Http1DecoderBody

open Aeneas Aeneas.Std Result
open fictionet_proto_http1

private theorem bind_congr'' {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : Std.bind x f = Std.bind x g := by
  congr 1
  funext a
  exact h a

theorem octets_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (segment : Slice U8) :
    http1.decoder.Decoder.octets self segment =
      if self.buffered then do
        let s ← lift (Array.to_slice self.buffer)
        http1.class.part s 0#usize self.filled
      else http1.class.tail segment self.origin := by rfl

theorem head_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (segment : Slice U8) (out : http1.decoder.Step) :
    http1.decoder.Decoder.head self segment out = (do
      let rest ← http1.class.tail segment out.consumed
      let b ← core.slice.Slice.is_empty rest
      if b then ok (false, self, out)
      else
        let ((found, taken), self1) ← http1.decoder.Decoder.scan self rest self.head_bounds
        let self2 ← if self.buffered then ok self1 else ok { self1 with origin := out.consumed }
        let i ← lift (core.num.Usize.wrapping_add out.consumed taken)
        let b1 ←
          match found with
          | .More => ok true
          | _ => ok false
        if b1 then ok (false, self2, { out with consumed := i })
        else if self2.server then
          let (self3, out1) ←
            http1.decoder.Decoder.request_done self2 rest found { out with consumed := i }
          ok (false, self3, out1)
        else
          let (self3, out1) ←
            http1.decoder.Decoder.response_done self2 rest found { out with consumed := i }
          ok (false, self3, out1)) := by
  unfold http1.decoder.Decoder.head
  apply bind_congr''; intro rest
  apply bind_congr''; intro b
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply bind_congr''; rintro ⟨⟨found, taken⟩, self1⟩
    simp only [uncurry_apply_pair]
    apply bind_congr''; intro self2
    apply bind_congr''; intro i
    cases found <;> rfl
  · simp only [↓reduceIte]

theorem request_done_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (rest : Slice U8) (found : http1.lines.Found) (out : http1.decoder.Step) :
    http1.decoder.Decoder.request_done self rest found out = (do
      let extent ←
        match found with
        | .More => ok http1.head.Extent.Cut
        | .End _ => ok http1.head.Extent.Whole
        | .EndOver _ => ok http1.head.Extent.WholeOver
        | .BareLf => ok http1.head.Extent.Unsplittable
        | .Start _ => ok http1.head.Extent.Cut
        | .TooLarge => ok http1.head.Extent.Over
        | .BareLfOver => ok http1.head.Extent.UnsplittableOver
      let (rh, a, verdict) ←
        match found with
        | .Start flaw => do
          let re ←
            match flaw with
            | .Method => ok http1.head.RequestError.MethodTooLong
            | .Target => ok http1.head.RequestError.TargetTooLong
            | .Bad => ok http1.head.RequestError.BadRequestLine
          ok (http1.head.RequestHead.EMPTY, self.rows, http1.head.Verdict.Rejected re)
        | _ => do
          let bytes ←
            if self.buffered then do
              let s ← lift (Array.to_slice self.buffer)
              http1.class.part s 0#usize self.filled
            else ok rest
          let (s, to_slice_mut_back) ← lift (Array.to_slice_mut self.rows)
          let (verdict1, s1, rh1) ←
            http1.head.request_head bytes self.scanner s self.config extent self.request
          let a1 := to_slice_mut_back s1
          ok (rh1, a1, verdict1)
      match verdict with
      | .Head =>
        http1.decoder.Decoder.enter
          { self with
            fields := self.scanner.count, budget := self.config.max_content,
            after := .Next, request := rh, rows := a }
          rh.kind { out with event := some .RequestHead }
      | .Rejected error =>
        http1.decoder.Decoder.stop
          { self with
            fields := self.scanner.count, request := rh, rows := a } out
          (.RejectedHead error) .Close
      | .Unfinished =>
        ok ({ self with
          state := .Stopped .Close, fields := self.scanner.count,
          request := rh, rows := a }, { out with stop := some .Close })) := by
  unfold http1.decoder.Decoder.request_done
  cases found with
  | Start flaw =>
    cases flaw <;> simp only [Std.bind_ok] <;> rfl
  | _ =>
    simp only [Std.bind_ok]
    apply bind_congr''; rintro ⟨rh, a, verdict⟩
    simp only [uncurry_apply_pair]
    cases verdict <;> rfl

theorem response_done_eq {HEAD LINES : Usize} (self : http1.decoder.Decoder HEAD LINES)
    (rest : Slice U8) (found : http1.lines.Found) (out : http1.decoder.Step) :
    http1.decoder.Decoder.response_done self rest found out =
      match found with
      | .End length => do
        let rest1 ←
          if self.buffered then do
            let s ← lift (Array.to_slice self.buffer)
            http1.class.part s 0#usize self.filled
          else ok rest
        let s ← lift (Array.to_slice self.rows)
        let b ← http1.decoder.folded rest1 s self.scanner.count
        let (b1, i, a, a1, count) ←
          if b then do
            let (b2, i1, a2) ←
              if self.buffered then ok (self.buffered, self.filled, self.buffer)
              else do
                let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut self.buffer)
                let s2 ← http1.class.part rest 0#usize length
                let s3 ← http1.class.keep s1 0#usize s2
                let a3 := to_slice_mut_back s3
                ok (true, length, a3)
            let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a2)
            let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut self.rows)
            let (count1, s3, s4) ← http1.head.unfold s1 s2 self.scanner.count
            let a3 := to_slice_mut_back1 s4
            let a4 := to_slice_mut_back s3
            ok (b2, i1, a3, a4, count1)
          else ok (self.buffered, self.filled, self.rows, self.buffer, self.scanner.count)
        let bytes ←
          if b1 then do
            let s1 ← lift (Array.to_slice a1)
            http1.class.part s1 0#usize i
          else ok rest
        let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a)
        let (read, s2, rh) ←
          http1.head.response_head bytes self.scanner s1 count self.asked self.response
        match read with
        | .Ok _ =>
          let a2 := to_slice_mut_back s2
          http1.decoder.Decoder.enter
            { self with
              buffered := b1, filled := i, fields := count, budget := core.num.U64.MAX,
              after := rh.after, response := rh, rows := a2, buffer := a1 }
            rh.kind { out with event := some .ResponseHead }
        | .Err error =>
          let a2 := to_slice_mut_back s2
          http1.decoder.Decoder.stop
            { self with
              buffered := b1, filled := i, fields := count, response := rh,
              rows := a2, buffer := a1 }
            out (.RejectedResponse error) .Close
      | _ =>
        http1.decoder.Decoder.stop self out (.RejectedResponse none) .Close := by
  unfold http1.decoder.Decoder.response_done
  cases found with
  | End length =>
    apply bind_congr''; intro rest1
    apply bind_congr''; intro s
    apply bind_congr''; intro b
    apply bind_congr''; rintro ⟨b1, i, a, a1, count⟩
    simp only [uncurry_apply_pair]
    apply bind_congr''; intro bytes
    apply bind_congr''; rintro ⟨s1, back⟩
    simp only [uncurry_apply_pair]
    apply bind_congr''; rintro ⟨read, s2, rh⟩
    simp only [uncurry_apply_pair]
    cases read <;> rfl
  | _ => rfl

end Http1DecoderBody
