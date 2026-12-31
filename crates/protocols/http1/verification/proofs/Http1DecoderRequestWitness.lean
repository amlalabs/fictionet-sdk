import Http1DecoderRequest

/-! # Witnesses for the request decoder's acceptance row

A small server configuration, the decoder `Decoder::server` makes of it and
`request()` starts, the strict server's choices with limits that agree with
the configuration, and a GET it reads to its end (`get_read`). A broken
`Decoder::step` that stops at once delivers nothing on that GET
(`stop_run`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1DecoderRequest.Witness

/-- Limits of 64 octets, and a method of at most 8. -/
def config : http1.head.Config :=
  ⟨⟨64#usize, 64#usize, 8#usize, 64#usize, 64#usize, 82#usize⟩, 1048576#u64⟩

/-- The same limits as the spec states them. -/
def lim : Limits := ⟨64, 64, 8, 64, 64, 0, 82⟩

theorem server_ok : ∃ d0, http1.decoder.Decoder.impl.server 256#usize 32#usize config = ok (some d0) := by
  rw [Http1DecoderBody.server_eq, Http1DecoderBody.new_eq]
  rw [Http1BridgeDecoder.fits_spec]
  have : Http1BridgeDecoder.Fits config.limits true 256 32 := by
    simp [Http1BridgeDecoder.Fits, Http1BridgeDecoder.headLimit, Http1BridgeDecoder.respNeed, config]
    scalar_tac
  simp [this, Http1BridgeLines.scanner_new_eq, Http1DecoderBody.chunk_line_new_eq,
    Http1DecoderBody.bounds_eq, http1.lines.Rows.new]

theorem request_ok (d0 : http1.decoder.Decoder 256#usize 32#usize) :
    ∃ d, http1.decoder.Decoder.impl.request d0 = ok d := by
  rw [Http1DecoderBody.request_eq, Http1DecoderBody.begin_eq]
  simp [Http1BridgeLines.scanner_new_eq]

/-- `GET / HTTP/1.1`, `Host: a`, and the empty line. -/
def get : List U8 :=
  [71#u8, 69#u8, 84#u8, 32#u8, 47#u8, 32#u8, 72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8,
    49#u8, 13#u8, 10#u8, 72#u8, 111#u8, 115#u8, 116#u8, 58#u8, 32#u8, 97#u8, 13#u8, 10#u8,
    13#u8, 10#u8]

theorem get_spec : get.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) =
    str "GET / HTTP/1.1\r\nHost: a\r\n\r\n" := by
  decide

theorem get_read :
    readRequest lim serverChoices (str "GET / HTTP/1.1\r\nHost: a\r\n\r\n") =
      some (⟨str "GET", .origin (str "/") none, http11, [⟨str "Host", str "a"⟩], [],
        [], [], some (str "a")⟩, .done [] [] []) := by
  decide +kernel

/-- The GET as the spec reads it. -/
def getReq : Request :=
  ⟨str "GET", .origin (str "/") none, http11, [⟨str "Host", str "a"⟩], [], [], [], some (str "a")⟩

/-- The strict server receives the GET whole, and none of its optional errors
applies. -/
theorem recv_get (tctx : TargetContext) (conn : ConnEnd) :
    RecvRequest lim serverChoices ([get].flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)))
        conn getReq [] (closeRequired serverChoices getReq.version getReq.headers) ∧
      ∀ e ∈ serverOptional, ¬ RequestErrorAt lim serverChoices isChunked tctx
        ([get].flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte))) conn e := by
  have hw : [get].flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) =
      str "GET / HTTP/1.1\r\nHost: a\r\n\r\n" := by
    simpa using get_spec
  rw [hw]
  exact (DecodeFacts.readRequest_done_iff Http1Spec.Properties.serverChoices_strict tctx conn _ getReq []).mp
    ⟨getReq, get_read, rfl⟩

theorem get_fits : get.length ≤ Usize.max := by
  simp [get]; scalar_tac

/-- A broken `Decoder::step` that stops at once, with no event: its run on the
GET has one answer, which stops. -/
theorem stop_run {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES) :
    Feed.Feeds (fun d _ => ok (⟨0#usize, none, some .Close⟩, d))
      (fun o : http1.decoder.Step => o.consumed.val) (fun o => o.event.isSome)
      (fun o => o.stop.isSome) d false [] [get] [(get, ⟨0#usize, none, some .Close⟩, d)] d :=
  Feed.Feeds.arrive (Feed.Feeds.stop (Or.inl (by simp [get])) (Slice.from_val get get_fits) rfl rfl)

end Http1DecoderRequest.Witness
