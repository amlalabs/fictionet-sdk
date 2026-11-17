import Http1Reference.Config

/-!
# The reference codec on real octets

Checks that `refDec` and `refEnc` do what the obligations describe, on the
spec's own examples and on one input of each kind the spec gives a rule for.
Each `#guard` runs the functions.
-/

namespace Http1Spec.Ref.Examples

open Interface

set_option autoImplicit false

def req (s : String) (conn : ConnEnd := .open) : Report :=
  refDec.read serverConfig .request (str s) conn

def resp (method s : String) (conn : ConnEnd := .open) : Report :=
  refDec.read clientConfig (.response (str method) []) (str s) conn

def host (v : String) : Field := ⟨str "Host", str v⟩

def get (path : String) (fs : List Field) (hostInfo : Option Bytes) : Request :=
  ⟨str "GET", .origin (str path) none, http11, fs, [], [], [], hostInfo⟩

/-! ## Requests -/

-- The spec's `exInput`.
#guard (refDec.read serverConfig .request exInput .open).events ==
  [.requestHead { exRequest with content := [], trailers := [] } .none]
#guard (refDec.read serverConfig .request exInput .open).stop == some (.next [])

-- RFC 9110 3.9: the example request.
#guard (req "GET /hello.txt HTTP/1.1\r\nUser-Agent: curl/7.64.1\r\nHost: www.example.com\r\nAccept-Language: en, mi\r\n\r\n").events ==
  [.requestHead (get "/hello.txt"
    [⟨str "User-Agent", str "curl/7.64.1"⟩, host "www.example.com",
     ⟨str "Accept-Language", str "en, mi"⟩] (some (str "www.example.com"))) .none]

-- One ignored empty line before the request-line (RFC 9112 2.2).
#guard (req "\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n").stop == some (.next [])
-- Two are one too many: the start-line is empty.
#guard (req "\r\n\r\nGET / HTTP/1.1\r\nHost: a\r\n\r\n").events == [.rejectedHead .badRequestLine []]

-- A pipelined pair: the first request, and the second as what follows.
#guard (req "GET /a HTTP/1.1\r\nHost: a\r\n\r\nGET /b HTTP/1.1\r\nHost: a\r\n\r\n").stop ==
  some (.next (str "GET /b HTTP/1.1\r\nHost: a\r\n\r\n"))

-- Content-Length: content as it arrives, then the end of the body.
#guard (req "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhel").events.drop 1 ==
  [.content (str "hel")]
#guard (req "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhel").stop == none
#guard (req "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhelloX").events.drop 1 ==
  [.content (str "hello"), .endBody []]
#guard (req "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhelloX").stop ==
  some (.next (str "X"))
-- The stream ends inside the body (RFC 9112 8).
#guard (req "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhel" .closed).stop ==
  some .close

/-- A chunked request with a chunk extension and a trailer field (RFC 9112 7.1). -/
def chunkedReq : String :=
  "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n" ++
    "5;x=y\r\nhello\r\n6\r\n world\r\n0\r\nX-T: v\r\n\r\nNEXT"
#guard (req chunkedReq).events.drop 1 ==
  [.content (str "hello world"), .endBody [⟨str "X-T", str "v"⟩]]
#guard (req chunkedReq).stop == some (.next (str "NEXT"))

-- A head cut at every position: nothing is reported before it is whole, and
-- the whole head gives the same report however the stream then ends.
#guard (List.range exInput.length).all fun n =>
  let r := refDec.read serverConfig .request (exInput.take n) .open
  r.events == [] && r.stop == none
#guard (List.range exInput.length).all fun n =>
  (refDec.read serverConfig .request (exInput.take n) .closed).stop == some .close

/-! ### Rejected requests -/

#guard (req "GET / HTTP/1.1\r\n\r\n").events == [.rejectedHead .host (str "GET")]
#guard (req "GET / HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n").events == [.rejectedHead .host (str "GET")]
#guard (req "GET / HTTP/1.1\r\nHost : a\r\n\r\n").events == [.rejectedHead .wsBeforeColon (str "GET")]
#guard (req "GET / HTTP/1.1\r\nHost: a\r\nX: 1\r\n 2\r\n\r\n").events ==
  [.rejectedHead .obsFold (str "GET")]
#guard (req "GET / HTTP/1.1\r\n Host: a\r\n\r\n").events == [.rejectedHead .malformed (str "GET")]
#guard (req "GET  / HTTP/1.1\r\nHost: a\r\n\r\n").events == [.rejectedHead .badRequestLine []]
#guard (req "GET /%zz HTTP/1.1\r\nHost: a\r\n\r\n").events ==
  [.rejectedHead .badRequestLine (str "GET")]
#guard (req "GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 1x\r\n\r\n").events ==
  [.rejectedHead (.framing .invalidContentLength) (str "GET")]
#guard (req "GET / HTTP/1.1\r\nHost: a\r\nContent-Length: 4, 4\r\n\r\n").events ==
  [.rejectedHead (.framing .repeatedClRejected) (str "GET")]
#guard (req "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n").events ==
  [.rejectedHead (.framing .bothClTe) (str "POST")]
#guard (req "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip\r\n\r\n").events ==
  [.rejectedHead (.framing .teNotChunkedFinal) (str "POST")]
#guard (req "CONNECT a:99999 HTTP/1.1\r\nHost: a\r\n\r\n").events ==
  [.rejectedHead .connectPort (str "CONNECT")]
#guard (req "GET http:/// HTTP/1.1\r\nHost: a\r\n\r\n").events ==
  [.rejectedHead .httpEmptyHost (str "GET")]
#guard (req "GET / HTTP/2.0\r\nHost: a\r\n\r\n").events ==
  [.rejectedHead .versionNotSupported (str "GET")]
#guard (req "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n").events ==
  [.rejectedHead .unknownCoding (str "POST")]
#guard (req "POST / HTTP/1.1\r\nHost: a\r\nContent-Length: 9999999\r\n\r\n").events ==
  [.rejectedHead .contentTooLarge (str "POST")]
-- A malformed chunk, reported at the octet that rules out every completion.
#guard (req "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhelloXX").events.drop 1 ==
  [.content (str "hello"), .brokenBody .badChunked]
#guard (req "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5g").events.drop 1 ==
  [.brokenBody .badChunked]
-- An obs-fold in the trailer section (RFC 9112 5.2).
#guard (req "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nX: 1\r\n 2\r\n\r\n").events.drop 1 ==
  [.brokenBody .obsFold]
-- A decoder that stopped reads no further: octets after the stop change nothing.
#guard (req "GET / HTTP/1.1\r\nHost : a\r\n\r\nGET / HTTP/1.1\r\n\r\n").events ==
  [.rejectedHead .wsBeforeColon (str "GET")]

-- An LF with no CR before it can never become a head: refused at once (RFC 9112 2.2).
#guard (req "GET / HTTP/1.1\r\nHost: a\n").events == [.rejectedHead .malformed (str "GET")]
#guard (req "GET /\n").events == [.rejectedHead .malformed []]
-- An unfinished request-line is bounded (RFC 9112 3): a first word that is no token and
-- a second word past the target limit can never become a request-line.
#guard (refDec.read serverConfig .request
    (str "G(T " ++ List.replicate 8001 (chr 'a')) .open).events == [.rejectedHead .badRequestLine []]
#guard (refDec.read serverConfig .request
    (str "G(T " ++ List.replicate 8000 (chr 'a')) .open).stop == none
-- With a token before it, the same target is too long: 414.
#guard (refDec.read serverConfig .request
    (str "GET " ++ List.replicate 8001 (chr 'a')) .open).events == [.rejectedHead .targetTooLong []]
-- More than a version after the second SP.
#guard (req "GET / HTTP/1.1X").events == [.rejectedHead .badRequestLine []]
-- A CR alone at the end may still become CRLF: wait.
#guard (req "GET / HTTP/1.1\r\nHost: a\r").stop == none

/-! ## Responses -/

def okHead (fs : List Field) (kind : BodyKind) : Event :=
  .responseHead ⟨http11, 200, str "OK", fs, [], respCodingsOf kind, []⟩ kind

-- A fixed-length response (RFC 9112 6.3 item 6).
#guard (resp "GET" "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhiNEXT").events ==
  [okHead [⟨str "Content-Length", str "2"⟩] (.length 2), .content (str "hi"), .endBody []]
#guard (resp "GET" "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhiNEXT").stop ==
  some (.next (str "NEXT"))
-- The same answer to HEAD has no body (item 1).
#guard (resp "HEAD" "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nNEXT").stop ==
  some (.next (str "NEXT"))
-- A response read to the close (item 8).
#guard (resp "GET" "HTTP/1.1 200 OK\r\n\r\nabc").events ==
  [okHead [] (.untilClose []), .content (str "abc")]
#guard (resp "GET" "HTTP/1.1 200 OK\r\n\r\nabc").stop == none
#guard (resp "GET" "HTTP/1.1 200 OK\r\n\r\nabc" .closed).stop == some .close
-- A chunked response.
#guard (resp "GET" "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n").events.drop 1 ==
  [.content (str "abc"), .endBody []]
-- An obs-fold in a response is replaced by one SP (RFC 9112 5.2).
#guard (resp "GET" "HTTP/1.1 200 OK\r\nX: a\r\n  b\r\nContent-Length: 0\r\n\r\n").events ==
  [okHead [⟨str "X", str "a b"⟩, ⟨str "Content-Length", str "0"⟩] (.length 0)]
-- "close" ends the connection after the response (RFC 9112 9.6).
#guard (resp "GET" "HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 0\r\n\r\n").stop ==
  some .close
-- A 2xx to CONNECT starts a tunnel; 101 switches protocol.
#guard (resp "CONNECT" "HTTP/1.1 200 OK\r\n\r\nraw").stop == some (.tunnel (str "raw"))
#guard (resp "GET" "HTTP/1.1 101 Switching Protocols\r\nUpgrade: x\r\nConnection: upgrade\r\n\r\nraw").stop ==
  some (.switched (str "raw"))
-- Rejected responses.
#guard (resp "GET" "HTTP/1.1 200 OK\r\nContent-Length: x\r\n\r\n").events ==
  [.rejectedResponse (some .invalidContentLength)]
#guard (resp "GET" "HTTP/1.1 20 OK\r\n\r\n").events == [.rejectedResponse none]
#guard (resp "GET" "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nzz").events.drop 1 ==
  [.brokenBody .badChunked]

-- A client gives up (RFC 9112 9.5) on what it will not hold or count: an LF with no CR
-- before it, a Content-Length or a chunk size of 2^64 or more.
#guard (resp "GET" "HTTP/1.1 200 OK\n").events == [.rejectedResponse none]
#guard (resp "GET" "HTTP/1.1 200 OK\r\nContent-Length: 18446744073709551616\r\n\r\n").events ==
  [.rejectedResponse none]
#guard (resp "GET" "HTTP/1.1 200 OK\r\nContent-Length: 18446744073709551615\r\n\r\n").stop == none
#guard (resp "GET" "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n10000000000000000\r\n").events.drop 1 ==
  [.content (str "abc")]
#guard (resp "GET" "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n10000000000000000\r\n").stop ==
  some .close

/-! ## The encoder, read back by the decoder -/

def clientCtx : ClientSendCtx :=
  { peerIs11 := true, toProxy := false
    targetUri := ⟨str "http", some ⟨none, str "a", none⟩, str "/x", none⟩
    serverWide := false, otherDefaultPort := fun _ => none, listBased := fun _ => false
    trailerAllowed := fun _ => true, persistent := true, connectionSpecific := fun _ => false
    endToEnd := fun _ => false, waitsFor100 := false }

def postHead : Request :=
  ⟨str "POST", .origin (str "/x") none, http11,
    [host "a", ⟨str "Transfer-Encoding", str "chunked"⟩], [], [], [], some (str "a")⟩

/-- A chunked request in two pieces with a trailer field: what is written reads
back as the same head, the same content and the same trailers. -/
def wroteRequest : Option Bytes :=
  refEnc.message (.chunked []) (refEnc.request clientCtx postHead (.chunked []))
    [str "hello", str " world"] [⟨str "X-T", str "v"⟩]

#guard wroteRequest.isSome
#guard (wroteRequest.map fun b => (refDec.read serverConfig .request b .open).events) ==
  some [.requestHead postHead (.chunked []), .content (str "hello world"),
    .endBody [⟨str "X-T", str "v"⟩]]

-- A request that breaks a sender rule is refused: content under a
-- Content-Length that does not match.
#guard (refEnc.message (.length 2)
  (refEnc.request clientCtx { postHead with headers := [host "a", ⟨str "Content-Length", str "2"⟩] }
    (.length 2)) [str "abc"] []) == none

def serverCtx : ServerSendCtx :=
  { method := str "GET", requestVersion := http11, requestFields := [], getLength := none
    listBased := fun _ => false, trailerAllowed := fun _ => true, persistent := true
    connectionSpecific := fun _ => false, endToEnd := fun _ => false
    layerBelow := fun _ _ => false, prefers := fun _ _ => false, upgradeAcceptable := []
    hasClock := false, clockNow := none, beforeContentRead := false }

def okResponse : Response :=
  ⟨http11, 200, str "OK", [⟨str "Content-Length", str "2"⟩], [], some [], []⟩

def wroteResponse : Option Bytes :=
  refEnc.message (.length 2) (refEnc.response serverCtx okResponse (.length 2) false) [str "hi"] []

#guard wroteResponse == some (str "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi")
#guard (wroteResponse.map fun b =>
    (refDec.read clientConfig (.response (str "GET") []) b .open).events) ==
  some [.responseHead okResponse (.length 2), .content (str "hi"), .endBody []]

end Http1Spec.Ref.Examples
