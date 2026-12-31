import Http1DecoderResponse
import Http1DecoderRequestWitness

/-! # Witnesses for the response decoder's acceptance row

The server witness's configuration (`Http1DecoderRequest.Witness.config`),
the decoder `Decoder::client` makes of it with room for its response heads,
`response(asked)` after a GET, the strict client's choices with limits that
agree with the configuration, and a 204 response the spec receives within
the client's limits (`recv_204`, `within_204`). A broken `Decoder::step`
that stops at once delivers nothing on it (`stop_run`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1DecoderResponse.Witness

open Http1DecoderRequest.Witness (config lim)

theorem client_ok : ∃ d0, http1.decoder.Decoder.client 256#usize 64#usize config = ok (some d0) := by
  rw [Http1DecoderBody.client_eq, Http1DecoderBody.new_eq]
  rw [Http1BridgeDecoder.fits_spec]
  have : Http1BridgeDecoder.Fits config.limits false 256 64 := by
    simp [Http1BridgeDecoder.Fits, Http1BridgeDecoder.headLimit, Http1BridgeDecoder.respLimit,
      Http1BridgeDecoder.respNeed, config]
    scalar_tac
  obtain ⟨r, hr, -⟩ := Http1BridgeDecoder.max_response_spec config.limits
  simp [this, hr, Http1BridgeLines.scanner_new_eq, Http1DecoderBody.chunk_line_new_eq,
    Http1DecoderBody.bounds_eq, http1.lines.Rows.new]

/-- The request method `GET`. -/
def getM : Slice U8 := Slice.from [71#u8, 69#u8, 84#u8] (by scalar_tac)

theorem getM_spec : getM.val.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) = str "GET" := by
  simp [getM, Slice.from_val]
  decide

theorem asked_ok : http1.head.asked getM = ok .Other := by
  rw [Http1Bridge.Head.asked_spec]
  have h : Http1Bridge.sb getM = str "GET" := getM_spec
  simp only [h, show str "GET" ≠ str "HEAD" by decide, show str "GET" ≠ str "CONNECT" by decide,
    ↓reduceIte]

theorem response_ok (d0 : http1.decoder.Decoder 256#usize 64#usize) :
    ∃ d, http1.decoder.Decoder.impl.response d0 .Other = ok d := by
  rw [Http1DecoderBody.response_eq, Http1DecoderBody.begin_eq]
  simp [Http1BridgeLines.scanner_new_eq]

/-- `HTTP/1.1 204 No Content` and the empty line. -/
def r204 : List U8 :=
  [72#u8, 84#u8, 84#u8, 80#u8, 47#u8, 49#u8, 46#u8, 49#u8, 32#u8, 50#u8, 48#u8, 52#u8, 32#u8,
    78#u8, 111#u8, 32#u8, 67#u8, 111#u8, 110#u8, 116#u8, 101#u8, 110#u8, 116#u8, 13#u8, 10#u8,
    13#u8, 10#u8]

theorem r204_spec : [r204].flatten.map (fun b : U8 => (UInt8.ofNat b.val : Http1Spec.Byte)) =
    str "HTTP/1.1 204 No Content\r\n\r\n" := by
  decide

/-- The 204 as the spec reads it. -/
def resp204 : Response := ⟨http11, 204, str "No Content", [], [], some [], []⟩

theorem head_204 : headOf clientChoices false (str "HTTP/1.1 204 No Content\r\n\r\n") =
    .complete (str "HTTP/1.1 204 No Content") [] [] := by
  decide +kernel

theorem framing_204 :
    framingF clientChoices ⟨false, str "GET", 204, []⟩ = .ok .none := by
  decide +kernel

theorem read_204 (b : BodyLimits) :
    readResponse clientChoices b (str "GET") (str "HTTP/1.1 204 No Content\r\n\r\n") =
      some (⟨http11, 204, str "No Content", [], [], some [], []⟩, .none, .done [] [] []) := by
  unfold readResponse
  rw [head_204]
  have hs : parseStatusLine (str "HTTP/1.1 204 No Content") =
      some ⟨http11, 204, str "No Content"⟩ := by decide +kernel
  have hf : parseFieldsFold ([] : List Bytes) = some [] := by decide
  simp only [hs, hf, framing_204]
  rfl

/-- The strict client receives the 204 whole, a GET having asked for it, with
the next response after it. -/
theorem recv_204 (conn : ConnEnd) :
    RecvResponse clientChoices (str "GET") (str "HTTP/1.1 204 No Content\r\n\r\n") conn resp204
      (.next []) := by
  have := DecodeFacts.readResponse_recv clientChoices_strict conn (read_204 (clientBody lim))
  have ha : responseAfter clientChoices ⟨http11, 204, str "No Content", [], [], some [], []⟩ .none
      (some []) = .next [] := by decide +kernel
  rw [ha] at this
  exact this

/-- The 204 is within the client's limits. -/
theorem within_204 :
    Within lim clientChoices (str "GET") (str "HTTP/1.1 204 No Content\r\n\r\n") resp204 := by
  refine ⟨fun start fls ah hsp => ?_, fun kind _ _ => by simp [resp204], fun o hf => ?_⟩
  · have := (headOf_complete_iff clientChoices clientChoices_strict.lf false _ _ _ _).mpr
      hsp.1
    rw [head_204] at this
    simp only [HeadScan.complete.injEq] at this
    obtain ⟨-, -, rfl⟩ := this
    decide
  · have := (framingF_iff _ _ _).mp hf
    simp only [resp204] at this
    rw [framing_204] at this
    cases this

theorem r204_fits : r204.length ≤ Usize.max := by
  simp [r204]; scalar_tac

/-- A broken `Decoder::step` that stops at once, with no event: its run on the
204 has one answer, which stops. -/
theorem stop_run {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES) :
    Feed.Feeds (fun d _ => ok (⟨0#usize, none, some .Close⟩, d))
      (fun o : http1.decoder.Step => o.consumed.val) (fun o => o.event.isSome)
      (fun o => o.stop.isSome) d false [] [r204] [(r204, ⟨0#usize, none, some .Close⟩, d)] d :=
  Feed.Feeds.arrive (Feed.Feeds.stop (Or.inl (by simp [r204])) (Slice.from_val r204 r204_fits) rfl rfl)

end Http1DecoderResponse.Witness
