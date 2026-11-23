import Http1DecoderRequestWitness

/-! # The server's decoder delivers exactly the requests `RecvRequest` receives

The statement of `Http1DecoderRequest.server_request_of`, spelled out in the
words of the translation and the RFC spec alone (`Delivered`, `Feed.Feeds` of
`Decoder::step`), for the acceptance row. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1DecoderRequest

theorem server_request_rfc_of {HEAD LINES : Usize} (config : http1.head.Config)
    (d0 d : http1.decoder.Decoder HEAD LINES)
    (hd0 : http1.decoder.Decoder.impl.server HEAD LINES config = ok (some d0))
    (hreq : http1.decoder.Decoder.impl.request d0 = ok d) (hHu : HEAD.val < Usize.max)
    (lim : Limits) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    (hT : config.limits.max_target.val = lim.maxTarget)
    (hM : config.limits.max_method.val = lim.maxMethod)
    (hH : config.limits.max_header.val = lim.maxHeader)
    (hF : config.limits.max_field_line.val = lim.maxFieldLine)
    (hmc : config.max_content.val = ch.maxContent)
    (hTP : ∀ d1 : http1.decoder.Decoder HEAD LINES, d1.state = .ChunkSize → d1.server = true →
      d1.config = d0.config → d1.after = .Next → d1.budget = d0.config.max_content →
      d1.trailer_bounds = d0.trailer_bounds →
      ∃ TP : Http1DecoderChunked.TrailerPart (serverBody lim ch) d1,
        ∀ P C x o d2, TP.Done P C x o d2 → ChunkDone (serverBody lim ch) P C x o d2)
    (hstep : ∀ {bd : http1.lines.Bounds}
      (S : Http1Rfc.ScanSpec LINES (Http1Rfc.Lines.srvLB lim) bd)
      (d1 : http1.decoder.Decoder HEAD LINES) q, Http1Rfc.HeadAt S d1 q → d1.server = true →
      d1.config = d0.config → ∀ x : Slice U8, x.val ≠ [] →
      ∃ o d2, http1.decoder.Decoder.step d1 x = ok (o, d2))
    (segs : List (List U8)) (hsegs : ∀ x ∈ segs, x.length < Usize.max)
    (tctx : TargetContext) (conn : ConnEnd) :
    (∃ outs d', Feed.Feeds http1.decoder.Decoder.step (fun o => o.consumed.val)
      (fun o => o.event.isSome) (fun o => o.stop.isSome) d false [] segs outs d') ∧
    ∀ outs d', Feed.Feeds http1.decoder.Decoder.step (fun o => o.consumed.val)
      (fun o => o.event.isSome) (fun o => o.stop.isSome) d false [] segs outs d' →
    ∀ (req : Request) (rest : Bytes),
      (∃ (i : Nat) (x : List U8) (o : http1.decoder.Step) (s : http1.decoder.Decoder HEAD LINES),
        outs[i]? = some (x, o, s) ∧ o.event = some .RequestHead ∧
        (∀ j y o' s', j < i → outs[j]? = some (y, o', s') → o'.event = none ∧ o'.stop = none) ∧
        (∀ xs : Slice U8, xs.val = x → ∃ bytes, http1.decoder.Decoder.octets s xs = ok bytes ∧
          req.method = ((bytes.val.take s.request.method.end.val).drop
            s.request.method.start.val).map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ∧
          parseTarget req.method (((bytes.val.take s.request.target.end.val).drop
            s.request.target.start.val).map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))) =
              some req.target ∧
          req.version = ⟨s.request.version.major.val, s.request.version.minor.val⟩ ∧
          req.hostInfo = s.request.host_info.map (fun sp => ((bytes.val.take sp.end.val).drop
            sp.start.val).map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))) ∧
          req.headers.length = s.fields.val ∧
          ∀ k (hk : k < req.headers.length), ∃ row, s.rows.val[k]? = some row ∧
            (if row.start.val ≤ row.name_end.val ∧ row.name_end.val ≤ bytes.val.length then
              (bytes.val.take row.name_end.val).drop row.start.val else []).map
                (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = req.headers[k].name ∧
            (if row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ bytes.val.length then
              (bytes.val.take row.value_end.val).drop row.value_start.val else []).map
                (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = req.headers[k].value) ∧
        (∃ kind, framingF ch ⟨true, [], 0, req.headers⟩ = .ok kind ∧ req.codings = codingsOf kind) ∧
        ∃ pre z oz sz, outs = pre ++ [(z, oz, sz)] ∧ oz.stop.isSome = true ∧
          ((oz.event = some .EndBody ∧ sz.fields.val = req.trailers.length ∧
              ∀ xs : Slice U8, xs.val = z → ∀ k (hk : k < req.trailers.length),
                ∃ bytes, http1.decoder.Decoder.octets sz xs = ok bytes ∧ ∃ row,
                  sz.rows.val[k]? = some row ∧
                  (if row.start.val ≤ row.name_end.val ∧ row.name_end.val ≤ bytes.val.length then
                    (bytes.val.take row.name_end.val).drop row.start.val else []).map
                      (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = req.trailers[k].name ∧
                  (if row.value_start.val ≤ row.value_end.val ∧
                      row.value_end.val ≤ bytes.val.length then
                    (bytes.val.take row.value_end.val).drop row.value_start.val else []).map
                      (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = req.trailers[k].value) ∨
            (oz.event = some .RequestHead ∧ req.trailers = [])) ∧
          (outs.map fun a => match a.2.1.event with
            | some (.Content sp) => (a.1.drop sp.start.val).take (sp.end.val - sp.start.val)
            | _ => []).flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) =
              req.content ∧
          (outs.map fun a => a.1.take a.2.1.consumed.val).flatten.map
            (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ++ rest =
              segs.flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))) ↔
      RecvRequest lim ch (segs.flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))) conn
          req rest (closeRequired ch req.version req.headers) ∧
        ∀ e ∈ serverOptional, ¬ RequestErrorAt lim ch isChunked tctx
          (segs.flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))) conn e :=
  server_request_of config d0 d hd0 hreq hHu lim ch hS hinv hka hT hM hH hF hmc hTP hstep segs
    hsegs tctx conn

end Http1DecoderRequest
