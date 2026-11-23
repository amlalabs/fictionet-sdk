import Http1DecoderResponseWitness
import Http1TrailerPart

/-! # The client's decoder delivers exactly the responses `RecvResponse` receives

The statement of `Http1DecoderResponse.client_response_of`, spelled out in
the words of the translation and the RFC spec alone (`Delivered`, `Within`,
`Feed.Feeds` of `Decoder::step`), for the acceptance row, with the decoder's
own account of the chunked trailer section (`Http1TrailerPart.trailerPart`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1DecoderResponse

theorem client_response_rfc_of {HEAD LINES : Usize} (config : http1.head.Config)
    (d0 d : http1.decoder.Decoder HEAD LINES)
    (hd0 : http1.decoder.Decoder.client HEAD LINES config = ok (some d0))
    (m : Slice U8) (asked : http1.head.Asked) (hask : http1.head.asked m = ok asked)
    (hresp : http1.decoder.Decoder.impl.response d0 asked = ok d) (hHU : HEAD.val + 4 ≤ Usize.max)
    (lim : Limits) (ch : Choices) (hC : StrictClient ch) (hka : ch.honorKeepAlive = true)
    (h0 : ch.emptyLinesBeforeResponse = 0)
    (hT : config.limits.max_target.val = lim.maxTarget)
    (hM : config.limits.max_method.val = lim.maxMethod)
    (hH : config.limits.max_header.val = lim.maxHeader)
    (hTr : config.limits.max_trailer.val = lim.maxTrailer)
    (hFL : config.limits.max_field_line.val = lim.maxFieldLine)
    (segs : List (List U8)) (hsegs : ∀ x ∈ segs, x.length < Usize.max) (conn : ConnEnd) :
    (∃ outs d', Feed.Feeds http1.decoder.Decoder.step (fun o => o.consumed.val)
      (fun o => o.event.isSome) (fun o => o.stop.isSome) d false [] segs outs d') ∧
    ∀ outs d', Feed.Feeds http1.decoder.Decoder.step (fun o => o.consumed.val)
      (fun o => o.event.isSome) (fun o => o.stop.isSome) d false [] segs outs d' →
    let w := segs.flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))
    let method := m.val.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))
    -- the response the decoder delivers
    let Delivered := fun (resp : Response) (after : After) =>
      ∃ (i : Nat) (x : List U8) (o : http1.decoder.Step) (s : http1.decoder.Decoder HEAD LINES),
        outs[i]? = some (x, o, s) ∧ o.event = some .ResponseHead ∧
        (∀ j y o' s', j < i → outs[j]? = some (y, o', s') → o'.event = none ∧ o'.stop = none) ∧
        (∀ xs : Slice U8, xs.val = x → ∃ bytes, http1.decoder.Decoder.octets s xs = ok bytes ∧
          resp.version = ⟨s.response.version.major.val, s.response.version.minor.val⟩ ∧
          resp.status = s.response.status.val ∧
          resp.reason = ((bytes.val.take s.response.reason.end.val).drop
            s.response.reason.start.val).map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ∧
          resp.headers.length = s.fields.val ∧
          ∀ k (hk : k < resp.headers.length), ∃ row, s.rows.val[k]? = some row ∧
            (if row.start.val ≤ row.name_end.val ∧ row.name_end.val ≤ bytes.val.length then
              (bytes.val.take row.name_end.val).drop row.start.val else []).map
                (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = resp.headers[k].name ∧
            (if row.value_start.val ≤ row.value_end.val ∧ row.value_end.val ≤ bytes.val.length then
              (bytes.val.take row.value_end.val).drop row.value_start.val else []).map
                (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = resp.headers[k].value) ∧
        (∃ kind, framingF ch ⟨false, method, resp.status, resp.headers⟩ = .ok kind ∧
          resp.codings = respCodingsOf kind) ∧
        (outs.map fun a => match a.2.1.event with
          | some (.Content sp) => (a.1.drop sp.start.val).take (sp.end.val - sp.start.val)
          | _ => []).flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) =
            resp.content ∧
        ((∃ pre z oz sz a rest, outs = pre ++ [(z, oz, sz)] ∧ oz.stop = some a ∧
            ((oz.event = some .EndBody ∧ sz.fields.val = resp.trailers.length ∧
                ∀ xs : Slice U8, xs.val = z → ∀ k (hk : k < resp.trailers.length),
                  ∃ bytes, http1.decoder.Decoder.octets sz xs = ok bytes ∧ ∃ row,
                    sz.rows.val[k]? = some row ∧
                    (if row.start.val ≤ row.name_end.val ∧ row.name_end.val ≤ bytes.val.length then
                      (bytes.val.take row.name_end.val).drop row.start.val else []).map
                        (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) =
                          resp.trailers[k].name ∧
                    (if row.value_start.val ≤ row.value_end.val ∧
                        row.value_end.val ≤ bytes.val.length then
                      (bytes.val.take row.value_end.val).drop row.value_start.val else []).map
                        (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) =
                          resp.trailers[k].value) ∨
              (oz.event = some .ResponseHead ∧ resp.trailers = [])) ∧
            (outs.map fun a => a.1.take a.2.1.consumed.val).flatten.map
              (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) ++ rest = w ∧
            after = (match a with
              | .Next => .next rest
              | .Tunnel => .tunnel rest
              | .Switched => .switched rest
              | .Close => .close)) ∨
          (conn = .closed ∧ s.response.kind = .UntilClose ∧ (∀ a ∈ outs, a.2.1.stop = none) ∧
            resp.trailers = [] ∧ after = .close ∧
            (outs.map fun a => a.1.take a.2.1.consumed.val).flatten.map
              (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = w ∧
            ∃ d2, http1.decoder.Decoder.end d' =
              ok ({ consumed := 0#usize, event := none, stop := some .Close }, d2)))
    -- the client's limits
    let Within := fun (resp : Response) =>
      (∀ start fls ah, HeadSplit ch false w start fls ah →
        w.length - ah.length ≤ lim.maxMethod + lim.maxTarget + lim.maxHeader + 12) ∧
      (∀ kind, Framing ch ⟨false, method, resp.status, resp.headers⟩ (.ok kind) →
        toClose kind = false → resp.content.length ≤ 2 ^ 64 - 1) ∧
      (∀ o, Framing ch ⟨false, method, resp.status, resp.headers⟩ (.ok (.chunked o)) →
        ∀ start fls ah, HeadSplit ch false w start fls ah → ¬ ∃ part,
          ChunkedTrailerPart ch ah part ∧
            (part.length > lim.maxTrailer ∨ FieldLineTooLong ch lim.maxFieldLine part))
    (∀ resp after, Delivered resp after → RecvResponse ch method w conn resp after ∧ Within resp) ∧
    (∀ resp after, RecvResponse ch method w conn resp after → Within resp →
      ∃ resp' after', Delivered resp' after' ∧ ClientFacts.FoldAgree resp.headers resp'.headers ∧
        resp'.version = resp.version ∧ resp'.status = resp.status ∧ resp'.reason = resp.reason ∧
        resp'.content = resp.content) := by
  obtain ⟨hsrv, hcfg, -, hbt, hfits⟩ := client_made config d0 hd0
  refine client_response_of config d0 d hd0 m asked hask hresp (by omega) lim ch hC hka h0 hT hM hH
    (fun d1 hcs hs1 hc1 _ hb1 => ?_) segs hsegs conn
  have hc : Http1TrailerPart.Ctx (clientBody lim) d1 :=
    { bounds := by rw [hc1, hs1, hb1, hcfg]; exact hbt
      fits := by rw [hc1, hs1, hcfg]; exact hfits
      head := hHU
      trailer := by rw [hc1, hcfg, hTr]; rfl
      line := by rw [hc1, hcfg, hFL]; rfl }
  exact ⟨Http1TrailerPart.trailerPart hc, fun P C x o d2 h =>
    Http1TrailerPart.trailer_done_client hc hs1 P C x o d2 h⟩

end Http1DecoderResponse

#print axioms Http1DecoderResponse.client_response_rfc_of
