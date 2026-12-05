import Queue
import DnsEngine.Effect.Config
import DnsEngine.Effect.Names
import DnsEngine.Effect.Reply
import DnsEngine.Effect.Reply.Lookup
import DnsEngine.Step.TakeReply
import DnsEngine.Effect.Retry.Route
import DnsEngine.Effect.Idle
import DnsEngine.Effect.Responder.Names
import DnsEngine.Effect.Responder.Udp
import DnsEngine.Effect.QueryWire
import DnsEngine.Effect.Responder.Overflow

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineAcceptance

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## Concrete fixtures for witnesses and refutations -/

def sl {T : Type} (l : List T) (h : l.length ≤ Usize.max := by decide) : Slice T :=
  ⟨_, Aeneas.Data.ListN.ListN.fromList l, h⟩

@[simp] theorem sl_val {T : Type} (l : List T) (h : l.length ≤ Usize.max) :
    (sl l h).val = l := by
  simp only [sl, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse]

def addr192Bytes : Array U8 16#usize :=
  Array.make 16#usize
    [192#u8, 0#u8, 2#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8,
     0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by decide)

def addr198Bytes : Array U8 16#usize :=
  Array.make 16#usize
    [198#u8, 51#u8, 100#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8,
     0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by decide)

def addr203Bytes : Array U8 16#usize :=
  Array.make 16#usize
    [203#u8, 0#u8, 113#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8,
     0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by decide)

def ep53 : Endpoint := { Endpoint.ZERO with addr := addr192Bytes, wide := false, port := 53#u16 }
def ep1 : Endpoint := { Endpoint.ZERO with addr := addr192Bytes, wide := false, port := 1#u16 }
def epSrv : Endpoint := { Endpoint.ZERO with addr := addr198Bytes, wide := false, port := 53#u16 }
def epSrv2 : Endpoint := { Endpoint.ZERO with addr := addr203Bytes, wide := false, port := 53#u16 }
def addr192 : Address := { Address.ZERO with addr := addr192Bytes, wide := false }

def addrBcastBytes : Array U8 16#usize :=
  Array.make 16#usize
    [192#u8, 0#u8, 2#u8, 255#u8, 0#u8, 0#u8, 0#u8, 0#u8,
     0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by decide)

/-- A query to the broadcast address of 192.0.2.0/24, port 53. -/
def epBcast : Endpoint :=
  { Endpoint.ZERO with addr := addrBcastBytes, wide := false, port := 53#u16 }

/-- A server holding only 192.0.2.1. -/
def ownSl : Slice Address := sl [addr192] (by simp; scalar_tac)

def sampleCfg : Config 1#usize 1#usize where
  work_limit := 1#u32
  max_retained := 1#u64
  max_lookups := 1#u32
  udp_receive := 1232#u16
  udp_minimum := 2000#u32
  no_history := 5000#u32
  retry_limit := 2#u32
  tcp_wait := 5000#u64
  server_idle := 1000#u64
  sources := Array.make 1#usize [ep53] (by decide)
  source_count := 1#usize
  excluded := Array.make 1#usize [2048#u16] (by decide)
  excluded_count := 1#usize
  unicast := Array.make 1#usize [addr192] (by decide)
  unicast_count := 1#usize

def emptyRtts : slots.Slots Rtt 1024#usize :=
  ⟨Array.repeat 1024#usize Rtt.ZERO, Array.repeat 1024#usize 0#u16, 0#usize⟩

def emptyQueue (T : Type) (N : Usize) : fictionet_core.queue.Queue T N :=
  ⟨Array.repeat N none, 0#usize, 0#usize⟩

def rootWire : Array U8 255#usize :=
  Array.repeat 255#usize 0#u8

def rootNm : names.Name := { names.Name.ROOT with len := 1#u8, wire := rootWire }

def badExtNm : names.Name :=
  { names.Name.ROOT with
    len := 2#u8
    wire := Array.make 255#usize (64#u8 :: List.replicate 254 0#u8)
      (by rw [List.length_cons, List.length_replicate]; rfl) }

def exLowerList : List U8 := [2#u8, 101#u8, 120#u8, 0#u8]
def exUpperList : List U8 := [2#u8, 69#u8, 88#u8, 0#u8]
def wwwExList : List U8 := [3#u8, 119#u8, 119#u8, 119#u8, 2#u8, 101#u8, 120#u8, 0#u8]

def exLowerSl : Slice U8 := sl exLowerList (by simp [exLowerList]; scalar_tac)
def exUpperSl : Slice U8 := sl exUpperList (by simp [exUpperList]; scalar_tac)
def wwwExSl : Slice U8 := sl wwwExList (by simp [wwwExList]; scalar_tac)

def exLowerN : Dns.Name := [[101, 120]]
def exUpperN : Dns.Name := [[69, 88]]
def wwwExN : Dns.Name := [[119, 119, 119], [101, 120]]

def sliceOctets : message.Octets (Slice U8) where
  octets := fun s => ok s

/-- 12-byte response header with ID = 1, QR = 1, TC = 1 (`0x82`), QDCOUNT = 0. -/
def tcBytes : List U8 :=
  [0#u8, 1#u8, 0x82#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]

def tcBytesSl : Slice U8 := sl tcBytes (by simp [tcBytes]; scalar_tac)

def tcMsg : message.Message (Slice U8) 1#usize where
  octets := tcBytesSl
  question_at := 12#u16
  question_end := 12#u16
  records := Array.repeat 1#usize message.Record.ZERO
  answers := 0#u16
  authorities := 0#u16
  additionals := 0#u16

def tcDnsMsg : Dns.Message where
  header := Dns.decodeHeader (tcBytes.map (fun b : U8 => UInt8.ofBitVec b.bv))
  question := []
  answer := []
  authority := []
  additional := []

/-- 12-byte response header with ID = 1, QR = 1 (`0x80`), TC = 0, QDCOUNT = 0. -/
def emptyQdBytes : List U8 :=
  [0#u8, 1#u8, 0x80#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]

def emptyQdSl : Slice U8 := sl emptyQdBytes (by simp [emptyQdBytes]; scalar_tac)

def emptyQdMsg : message.Message (Slice U8) 1#usize where
  octets := emptyQdSl
  question_at := 12#u16
  question_end := 12#u16
  records := Array.repeat 1#usize message.Record.ZERO
  answers := 0#u16
  authorities := 0#u16
  additionals := 0#u16

def sampleDnsQ1 : Dns.Question := 
  { qname := [], qtype := ⟨1, by decide⟩, qclass := ⟨1, by decide⟩ }

def sampleDnsQ : Dns.Message where
  header := {
    id := ⟨1, by decide⟩,
    qr := false,
    opcode := ⟨0, by decide⟩,
    aa := false,
    tc := false,
    rd := false,
    ra := false,
    z := ⟨0, by decide⟩,
    rcode := ⟨0, by decide⟩ }
  question := [sampleDnsQ1]
  answer := []
  authority := []
  additional := []

def emptyQdDnsR : Dns.Message where
  header := {
    id := ⟨1, by decide⟩,
    qr := true,
    opcode := ⟨0, by decide⟩,
    aa := false,
    tc := false,
    rd := false,
    ra := false,
    z := ⟨0, by decide⟩,
    rcode := ⟨0, by decide⟩ }
  question := []
  answer := []
  authority := []
  additional := []

def badVersDnsR : Dns.Message where
  header := {
    id := ⟨1, by decide⟩,
    qr := true,
    opcode := ⟨0, by decide⟩,
    aa := false,
    tc := false,
    rd := false,
    ra := false,
    z := ⟨0, by decide⟩,
    rcode := ⟨0, by decide⟩ }
  question := []
  answer := []
  authority := []
  additional := [.opt {
    udpPayloadSize := 512,
    extendedRcode := ⟨1, by decide⟩,
    version := ⟨0, by decide⟩,
    dnssecOk := false,
    z := ⟨0, by decide⟩,
    options := [] }]

def sampleLookup : Lookup 1#usize where
  handle := 1#u64
  question := ⟨rootNm, 1#u16, 1#u16⟩
  servers := Array.make 1#usize [epSrv] (by decide)
  server_count := 1#usize
  sources := Array.make 1#usize [Address.ZERO] (by simp)
  deadline := 10000#u64
  tcp_first := false
  edns := .Required

def samplePending1 : Pending 1#usize 1#usize where
  request := sampleLookup
  current := rootNm
  attempts := Array.repeat 1#usize Attempt.ZERO
  attempt_count := 0#usize
  removed := 0#u64
  round := Array.repeat 1#usize 0#u8
  round_count := 0#usize
  sent := Array.repeat 1#usize Sent.ZERO
  sent_count := 0#usize
  udp_sends := Array.repeat 1#usize 0#u32
  server_next := Array.repeat 1#usize 0#u64
  tcp_sends := Array.repeat 1#usize 0#u32
  next := 0#u64
  remaining := 1#u32
  tcp := false
  edns := true
  udp_size := 1232#u16
  middle_size_tried := false
  preferred := none

def sampleLookup2 : Lookup 2#usize where
  handle := 1#u64
  question := { sampleLookup.question with «name» := rootNm, qtype := 1#u16, qclass := 1#u16 }
  servers := Array.make 2#usize [epSrv, epSrv2] (by decide)
  server_count := 2#usize
  sources := Array.make 2#usize [Address.ZERO, Address.ZERO] (by simp)
  deadline := 10000#u64
  tcp_first := false
  edns := .Optional

def samplePending2Tried0 : Pending 2#usize 1#usize where
  request := sampleLookup2
  current := rootNm
  attempts := Array.repeat 1#usize Attempt.ZERO
  attempt_count := 0#usize
  removed := 0#u64
  round := Array.make 2#usize [0#u8, 0#u8] (by decide)
  round_count := 1#usize
  sent := Array.repeat 1#usize Sent.ZERO
  sent_count := 0#usize
  udp_sends := Array.repeat 2#usize 0#u32
  server_next := Array.repeat 2#usize 0#u64
  tcp_sends := Array.repeat 2#usize 0#u32
  next := 0#u64
  remaining := 2#u32
  tcp := false
  edns := true
  udp_size := 1232#u16
  middle_size_tried := false
  preferred := none

def sampleUdpRoute : Route := .Udp ep53 epSrv

def samplePending2Att : Pending 1#usize 2#usize where
  request := sampleLookup
  current := rootNm
  attempts := Array.make 2#usize
    [{ Attempt.ZERO with route := sampleUdpRoute, id := 1#u16, opt := none, sent := 10#u64 },
      { Attempt.ZERO with route := sampleUdpRoute, id := 2#u16, opt := none, sent := 20#u64 }]
    (by simp)
  attempt_count := 2#usize
  removed := 0#u64
  round := Array.repeat 1#usize 0#u8
  round_count := 0#usize
  sent := Array.repeat 2#usize Sent.ZERO
  sent_count := 0#usize
  udp_sends := Array.repeat 1#usize 0#u32
  server_next := Array.repeat 1#usize 0#u64
  tcp_sends := Array.repeat 1#usize 0#u32
  next := 0#u64
  remaining := 1#u32
  tcp := false
  edns := true
  udp_size := 1232#u16
  middle_size_tried := false
  preferred := none

def mkDns (cfg : Config 1#usize 1#usize)
    (lookups : slots.Slots (Pending 1#usize 1#usize) 1#usize)
    (conns : Array Connection 1#usize) (connCount : Usize)
    (output : fictionet_core.queue.Queue Queued 1#usize)
    (now : U64) (credits : U64) : Dns 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize where
  now := now
  connection_count := connCount
  opening_count := 0#usize
  client_credits := credits
  draw := none
  server_idle := none
  output := output
  config := cfg
  lookups := lookups
  rtts := emptyRtts
  connections := conns
  opening := Array.repeat 1#usize Open.ZERO

def sampleEngWithLookup : Dns 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize :=
  mkDns sampleCfg
    ⟨Array.make 1#usize [samplePending1] (by decide), Array.make 1#usize [0#u16] (by decide), 1#usize⟩
    (Array.repeat 1#usize Connection.ZERO) 0#usize
    (emptyQueue Queued 1#usize) 0#u64 5#u64

def samplePending0Rem : Pending 1#usize 1#usize := { samplePending1 with remaining := 0#u32 }

def sampleEngExhausted : Dns 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize :=
  mkDns sampleCfg
    { sampleEngWithLookup.lookups with
      rows := Array.make 1#usize [samplePending0Rem] (by decide),
      order := Array.make 1#usize [0#u16] (by decide), count := 1#usize }
    (Array.repeat 1#usize Connection.ZERO) 0#usize
    (emptyQueue Queued 1#usize) 0#u64 5#u64

def sampleConn : Connection :=
  { Connection.ZERO with
    key := 7#u64, «local» := ep53, remote := epSrv, client := false, activity := 0#u64 }

def sampleEngIdleConn : Dns 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize :=
  mkDns sampleCfg
    { sampleEngWithLookup.lookups with
      rows := Array.make 1#usize [samplePending1] (by decide),
      order := Array.make 1#usize [0#u16] (by decide), count := 0#usize }
    (Array.make 1#usize [sampleConn] (by decide)) 1#usize
    (emptyQueue Queued 1#usize) 5000#u64 0#u64

/-- A query queued to go out on connection 7. -/
def sampleQueuedOn7 : Queued :=
  .Query 1#u64 (.Tcp 7#u64) 1#u16
    { sampleLookup.question with «name» := rootNm, qtype := 1#u16, qclass := 1#u16 } none

def sampleEngBusyConn : Dns 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize :=
  mkDns sampleCfg
    { sampleEngWithLookup.lookups with
      rows := Array.make 1#usize [samplePending1] (by decide),
      order := Array.make 1#usize [0#u16] (by decide), count := 0#usize }
    (Array.make 1#usize [sampleConn] (by decide)) 1#usize
    { emptyQueue Queued 1#usize with
      slots := Array.make 1#usize [some sampleQueuedOn7] (by decide), head := 0#usize,
      len := 1#usize }
    5000#u64 0#u64

def exLowerNm : names.Name :=
  { names.Name.ROOT with
    len := 4#u8
    wire := Array.make 255#usize (exLowerList ++ List.replicate 251 0#u8)
      (by rw [List.length_append, List.length_replicate]; decide) }

def samplePendingEx : Pending 1#usize 1#usize :=
  { samplePending1 with
    current := exLowerNm
    request := { sampleLookup with
      question :=
        { sampleLookup.question with «name» := exLowerNm, qtype := 1#u16, qclass := 1#u16 } } }

/-- 20-byte response: ID=1, QR=1, QDCOUNT=1, QNAME="EX." (uppercase), QTYPE=A(1), QCLASS=IN(1). -/
def oneQdUpperBytes : List U8 :=
  [0#u8, 1#u8, 0x80#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
   2#u8, 69#u8, 88#u8, 0#u8, 0#u8, 1#u8, 0#u8, 1#u8]

def oneQdUpperSl : Slice U8 := sl oneQdUpperBytes (by simp [oneQdUpperBytes]; scalar_tac)

def oneQdUpperMsg : message.Message (Slice U8) 1#usize :=
  { emptyQdMsg with octets := oneQdUpperSl, question_at := 12#u16, question_end := 20#u16 }

/-- 20-byte response: ID=1, QR=1, QDCOUNT=1, QNAME="EX.", QTYPE=TXT(16), QCLASS=IN(1). -/
def oneQdTxtBytes : List U8 :=
  [0#u8, 1#u8, 0x80#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
   2#u8, 69#u8, 88#u8, 0#u8, 0#u8, 16#u8, 0#u8, 1#u8]

def oneQdTxtSl : Slice U8 := sl oneQdTxtBytes (by simp [oneQdTxtBytes]; scalar_tac)

def oneQdTxtMsg : message.Message (Slice U8) 1#usize :=
  { emptyQdMsg with octets := oneQdTxtSl, question_at := 12#u16, question_end := 20#u16 }

def exLowerQ : Dns.Question := 
  { qname := exLowerN, qtype := ⟨1, by decide⟩, qclass := ⟨1, by decide⟩ }
def exUpperQ : Dns.Question := 
  { qname := exUpperN, qtype := ⟨1, by decide⟩, qclass := ⟨1, by decide⟩ }
def exUpperTxtQ : Dns.Question := 
  { qname := exUpperN, qtype := ⟨16, by decide⟩, qclass := ⟨1, by decide⟩ }

def exLowerDnsQ : Dns.Message := { sampleDnsQ with question := [exLowerQ] }
def exUpperDnsR : Dns.Message := { emptyQdDnsR with question := [exUpperQ] }
def exUpperTxtDnsR : Dns.Message := { emptyQdDnsR with question := [exUpperTxtQ] }

/-- The 20 octets of `oneQdUpperBytes` with QR clear: a query for "EX." with ID 1. -/
def oneQdQueryBytes : List U8 :=
  [0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
   2#u8, 69#u8, 88#u8, 0#u8, 0#u8, 1#u8, 0#u8, 1#u8]

def oneQdQuerySl : Slice U8 := sl oneQdQueryBytes (by simp [oneQdQueryBytes]; scalar_tac)

def oneQdQueryMsg : message.Message (Slice U8) 1#usize :=
  { emptyQdMsg with octets := oneQdQuerySl, question_at := 12#u16, question_end := 20#u16 }

def exUpperQueryDns : Dns.Message := { exLowerDnsQ with question := [exUpperQ] }

def samplePending0RemWait : Pending 1#usize 1#usize :=
  { samplePending1 with remaining := 0#u32, next := 5000#u64 }

def sampleEngWaitInFlight : Dns 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize :=
  mkDns sampleCfg
    { sampleEngWithLookup.lookups with
      rows := Array.make 1#usize [samplePending0RemWait] (by decide),
      order := Array.make 1#usize [0#u16] (by decide), count := 1#usize }
    (Array.repeat 1#usize Connection.ZERO) 0#usize
    (emptyQueue Queued 1#usize) 1000#u64 5#u64


end DnsEngineAcceptance
