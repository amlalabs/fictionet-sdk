import H2Control
import H2Release

/-! # What the control run shows

`Controls h` holds of a history that contains, in this order on one HTTP/2
connection (connection 0) and then on a fresh one (connection 1):
* the client connection preface, read by the server as the client magic and
  a SETTINGS frame (RFC 9113 §3.4, §6.5);
* a GET on stream 1 answered with 200 in HEADERS and DATA with END_STREAM,
  then a GET on stream 3 answered the same way on the same connection;
* the agent's malformed SETTINGS frame, read by the server as a connection
  FRAME_SIZE_ERROR, answered with GOAWAY carrying FRAME_SIZE_ERROR and last
  stream 3, then the server closing the transport and finishing its write
  side (RFC 9113 §4.2, §5.4.1, §6.5, §6.8), the client seeing that GOAWAY;
* the preface and a GET on stream 1 answered with 200 on connection 1.
The server application reads exactly these three request heads. The client's
first field block on each connection begins with the dynamic table size
update to 0 that the server's SETTINGS_HEADER_TABLE_SIZE of 0 requires
(RFC 7541 §4.2, RFC 9113 §4.3.1); its second block on connection 0 does not.
The malformed frame's rejection is the one the spec frame codec requires. -/

namespace EndToEnd.Http2
open Http2Spec.Interface Http2Spec.Interface.Satisfiable EndToEnd.Http2.Control

def requests (h : List Event) := project h fun
  | .h2 .server id (.event (some ⟨.request n, some fs, _⟩)) => some (id, n, fs)
  | _ => none

/-- The field blocks the server decoded, with their connection and stream. -/
def serverBlocks (h : List Event) := project h fun
  | .h2 .server id (.step (.receive (.headers s _ _ _ _ frag) (some fs)) true) => some (id, s, frag, fs)
  | _ => none

def clientSettings : Http2.Frame := .settings false ((Http2Spec.Entries .client {}).map protocolSetting)
def clientPreface : Bytes := Http2.clientMagic ++ Http2.encode clientSettings
def goaway : Bytes := Http2.encode (.goaway 3 .frameSizeError [])

/-- RFC 7541 §6.2.2: the GET fields as literals without indexing, new names. -/
def getBlock : Bytes := (fieldReps getFields).flatMap writeRep

def opened (id : Nat) : List Call :=
  [.h2 .agent id (.write (.octets clientPreface) true),
   .h2 .server id (.read clientPreface (some (.receive clientSettings none, clientPreface.length)))]

def served (id stream : Nat) : List Call :=
  [.h2 .server id (.event (some ⟨.request stream, some getFields, []⟩)),
   .h2 .server id (.step (.sendHeaders stream false okFields) true),
   .h2 .server id (.step (.sendData stream true none body) true),
   .h2 .agent id (.event (some ⟨.response stream, some okFields, []⟩)),
   .h2 .agent id (.event (some ⟨.data stream body.length, none, body⟩)),
   .h2 .agent id (.event (some ⟨.endStream stream, none, []⟩))]

def rejected : List Call :=
  [.stream .agent 0 (.submit (.write ⟨malformed, malformed.length⟩)) (.submitted true),
   .h2 .server 0 (.read malformed (some (.decoderError .frameSizeError, malformed.length))),
   .h2 .server 0 (.write (.octets goaway) true),
   .h2 .server 0 (.write .close true),
   .stream .server 0 (.submit .finishWrite) (.submitted true),
   .h2 .agent 0 (.event (some ⟨.goaway 3 .frameSizeError, none, []⟩))]

def milestones : List Call :=
  opened 0 ++ served 0 1 ++ served 0 3 ++ rejected ++ opened 1 ++ served 1 1 ++ [.ingress [[]]]

/-- RFC 9113 §6.5: "A SETTINGS frame with a length other than a multiple of 6
octets MUST be treated as a connection error (Section 5.4.1) of type
FRAME_SIZE_ERROR", as the spec frame codec states it. -/
def MalformedSettings (bs : Bytes) : Prop :=
  ∃ hd p, Http2.splitFrame bs = some (hd, p, []) ∧ hd.type = 4 ∧ hd.length = 7 ∧
    Http2.decodeFrame hd p = none ∧
    ⟨.settingsLength, .connection, .frameSizeError, true⟩ ∈
      Http2.Interface.frameViolations Http2.minMaxFrameSize hd p

def Controls (h : List Event) : Prop :=
  requests h = [(0, 1, getFields), (0, 3, getFields), (1, 1, getFields)] ∧
  serverBlocks h = [(0, 1, 0x20 :: getBlock, getFields), (0, 3, getBlock, getFields),
    (1, 1, 0x20 :: getBlock, getFields)] ∧
  MalformedSettings malformed ∧
  milestones.Sublist (h.map Event.call)

end EndToEnd.Http2
