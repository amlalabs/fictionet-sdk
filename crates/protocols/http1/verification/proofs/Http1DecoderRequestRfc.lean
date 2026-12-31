import Http1DecoderRequestWitness
import Http1TrailerPart

/-! # The server's decoder delivers exactly the requests `RecvRequest` receives

`server_request_rfc`: the server's decoder made by `Decoder::server config`,
after `request()`, fed the octets of a connection cut into segments anyhow: a
run exists, and every run delivers a whole request (the head as the decoder
holds it, the content it reports, the trailer fields it holds, the octets it
took) exactly when `RecvRequest` receives that request there and none of the
optional errors the server raises applies. It is
`Http1DecoderRequest.server_request_of` with the decoder's own account of the
chunked trailer section (`Http1TrailerPart.trailerPart`), spelled out in the
words of the translation and the RFC spec alone, for the acceptance row. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1DecoderRequest

theorem server_request_rfc {HEAD LINES : Usize} (config : http1.head.Config)
    (d0 d : http1.decoder.Decoder HEAD LINES)
    (hd0 : http1.decoder.Decoder.impl.server HEAD LINES config = ok (some d0))
    (hreq : http1.decoder.Decoder.impl.request d0 = ok d) (hHu : HEAD.val + 4 ≤ Usize.max)
    (lim : Limits) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    (hT : config.limits.max_target.val = lim.maxTarget)
    (hM : config.limits.max_method.val = lim.maxMethod)
    (hH : config.limits.max_header.val = lim.maxHeader)
    (hF : config.limits.max_field_line.val = lim.maxFieldLine)
    (hTr : config.limits.max_trailer.val = lim.maxTrailer)
    (hmc : config.max_content.val = ch.maxContent)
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
          ∀ k (hk : k < req.headers.length), ∃ row, s.rows.list.val[k]? = some row ∧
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
                  sz.rows.list.val[k]? = some row ∧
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
          (segs.flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))) conn e := by
  obtain ⟨hsrv, hcfg, -, htb, hfits⟩ := server_made config d0 hd0
  exact server_request_of config d0 d hd0 hreq (by omega) lim ch hS hinv hka hT hM hH hF hmc
    (fun d1 hcs hs1 hc1 _ _ htb1 => ⟨Http1TrailerPart.trailerPart (b := serverBody lim ch) (d0 := d1)
      ⟨by rw [hc1, hs1, htb1, hcfg]; exact htb, by rw [hc1, hs1, hcfg]; exact hfits, hHu,
        by rw [hc1, hcfg, hTr]; rfl, by rw [hc1, hcfg, hF]; rfl⟩,
      fun P C x o d2 h => Http1TrailerPart.trailer_done _ hs1 P C x o d2 h⟩)
    segs hsegs tctx conn

end Http1DecoderRequest

#print axioms Http1DecoderRequest.server_request_rfc
