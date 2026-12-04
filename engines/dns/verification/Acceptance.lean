import RfcAcceptance
import Queue
import DnsEngine.Effect.Config
import DnsEngine.Effect.Names
import DnsEngine.Effect.Reply
import DnsEngine.Effect.Reply.Lookup
import DnsEngine.Step.TakeReply
import DnsEngine.Effect.Retry
import DnsEngine.Effect.Idle
import DnsEngine.Effect.Responder.Names
import DnsEngine.Effect.Responder.Udp
import DnsEngine.Effect.QueryWire
import DnsEngine.Effect.Responder.Overflow

/-! # DNS engine: the RFC acceptance test

Every top theorem of `engines/dns/verification` checked by `#rfc_acceptance`
against `rfc/dns` (`Dns.Spec.ProtoSpec` and `Dns.Spec.Resolver`), each with a concrete
satisfiability witness and a real behavioral mutant of the translated engine
function that fails the RFC rule. -/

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

def ep53 : Endpoint := ⟨addr192Bytes, false, 53#u16⟩
def ep1 : Endpoint := ⟨addr192Bytes, false, 1#u16⟩
def epSrv : Endpoint := ⟨addr198Bytes, false, 53#u16⟩
def epSrv2 : Endpoint := ⟨addr203Bytes, false, 53#u16⟩
def addr192 : Address := ⟨addr192Bytes, false⟩

def addrBcastBytes : Array U8 16#usize :=
  Array.make 16#usize
    [192#u8, 0#u8, 2#u8, 255#u8, 0#u8, 0#u8, 0#u8, 0#u8,
     0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] (by decide)

/-- A query to the broadcast address of 192.0.2.0/24, port 53. -/
def epBcast : Endpoint := ⟨addrBcastBytes, false, 53#u16⟩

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

def rootNm : names.Name := ⟨1#u8, rootWire⟩

def badExtNm : names.Name :=
  ⟨2#u8, Array.make 255#usize (64#u8 :: List.replicate 254 0#u8)
    (by rw [List.length_cons, List.length_replicate]; rfl)⟩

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

def sampleDnsQ1 : Dns.Question := ⟨[], ⟨1, by decide⟩, ⟨1, by decide⟩⟩

def sampleDnsQ : Dns.Message where
  header := ⟨⟨1, by decide⟩, false, ⟨0, by decide⟩, false, false, false, false, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  question := [sampleDnsQ1]
  answer := []
  authority := []
  additional := []

def emptyQdDnsR : Dns.Message where
  header := ⟨⟨1, by decide⟩, true, ⟨0, by decide⟩, false, false, false, false, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  question := []
  answer := []
  authority := []
  additional := []

def badVersDnsR : Dns.Message where
  header := ⟨⟨1, by decide⟩, true, ⟨0, by decide⟩, false, false, false, false, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
  question := []
  answer := []
  authority := []
  additional := [.opt ⟨512, ⟨1, by decide⟩, ⟨0, by decide⟩, false, ⟨0, by decide⟩, []⟩]

def sampleLookup : Lookup 1#usize where
  handle := 1#u64
  question := ⟨rootNm, 1#u16, 1#u16⟩
  servers := Array.make 1#usize [epSrv] (by decide)
  server_count := 1#usize
  sources := Array.make 1#usize [Address.ZERO] (by decide)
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
  question := ⟨rootNm, 1#u16, 1#u16⟩
  servers := Array.make 2#usize [epSrv, epSrv2] (by decide)
  server_count := 2#usize
  sources := Array.make 2#usize [Address.ZERO, Address.ZERO] (by decide)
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
    [⟨sampleUdpRoute, 1#u16, none, 10#u64⟩, ⟨sampleUdpRoute, 2#u16, none, 20#u64⟩] (by decide)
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
    ⟨Array.make 1#usize [samplePending0Rem] (by decide),
      Array.make 1#usize [0#u16] (by decide), 1#usize⟩
    (Array.repeat 1#usize Connection.ZERO) 0#usize
    (emptyQueue Queued 1#usize) 0#u64 5#u64

def sampleConn : Connection := ⟨7#u64, ep53, epSrv, false, 0#u64⟩

def sampleEngIdleConn : Dns 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize :=
  mkDns sampleCfg
    ⟨Array.make 1#usize [samplePending1] (by decide), Array.make 1#usize [0#u16] (by decide), 0#usize⟩
    (Array.make 1#usize [sampleConn] (by decide)) 1#usize
    (emptyQueue Queued 1#usize) 5000#u64 0#u64

/-- A query queued to go out on connection 7. -/
def sampleQueuedOn7 : Queued := .Query 1#u64 (.Tcp 7#u64) 1#u16 ⟨rootNm, 1#u16, 1#u16⟩ none

def sampleEngBusyConn : Dns 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize :=
  mkDns sampleCfg
    ⟨Array.make 1#usize [samplePending1] (by decide), Array.make 1#usize [0#u16] (by decide), 0#usize⟩
    (Array.make 1#usize [sampleConn] (by decide)) 1#usize
    ⟨Array.make 1#usize [some sampleQueuedOn7] (by decide), 0#usize, 1#usize⟩ 5000#u64 0#u64

def exLowerNm : names.Name :=
  ⟨4#u8, Array.make 255#usize (exLowerList ++ List.replicate 251 0#u8)
    (by rw [List.length_append, List.length_replicate]; decide)⟩

def samplePendingEx : Pending 1#usize 1#usize :=
  { samplePending1 with
    current := exLowerNm
    request := { sampleLookup with question := ⟨exLowerNm, 1#u16, 1#u16⟩ } }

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

def exLowerQ : Dns.Question := ⟨exLowerN, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
def exUpperQ : Dns.Question := ⟨exUpperN, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
def exUpperTxtQ : Dns.Question := ⟨exUpperN, ⟨16, by decide⟩, ⟨1, by decide⟩⟩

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
    ⟨Array.make 1#usize [samplePending0RemWait] (by decide),
      Array.make 1#usize [0#u16] (by decide), 1#usize⟩
    (Array.repeat 1#usize Connection.ZERO) 0#usize
    (emptyQueue Queued 1#usize) 1000#u64 5#u64

/-! ## Helper lemmas for witnesses and refutations -/



/-- A scratch table with no chains. -/
def emptyScratch : fictionet_proto_dns.dns_message.Scratch :=
  ⟨⟨Array.repeat 16384#usize 0#u16, 0#usize⟩⟩

def rootNameBytes : Array U8 255#usize := Array.repeat 255#usize 0#u8

/-- The question for the root, A, IN. -/
def rootQuestion : Question := ⟨⟨1#u8, rootNameBytes⟩, 1#u16, 1#u16⟩

/-- 600 zero octets. -/
def zeros600 : Slice U8 := sl (List.replicate 600 0#u8) (by rw [List.length_replicate]; scalar_tac)

theorem zeros600_val : zeros600.val = List.replicate 600 0#u8 := sl_val _ _

theorem zeros600_len : zeros600.length = 600 := by
  show zeros600.val.length = 600
  rw [zeros600_val, List.length_replicate]

theorem zeros600_max : zeros600.length + 65600 ≤ Usize.max := by
  rw [zeros600_len]; scalar_tac

/-- 600 octets are more than a UDP request without a learned payload size may carry. -/
theorem zeros600_not_fits :
    ¬ Dns.UdpRequestFits none
      ((zeros600.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)).take (600#usize).val) := by
  have hl : ((List.replicate 600 0#u8).map (fun b : Std.U8 => UInt8.ofBitVec b.bv)).take
      (600#usize).val = ((List.replicate 600 0#u8).map (fun b : Std.U8 => UInt8.ofBitVec b.bv)).take
      600 := rfl
  rw [zeros600_val, hl]
  unfold Dns.UdpRequestFits
  rintro (h | ⟨n, hn, -⟩)
  · rw [List.length_take, List.length_map, List.length_replicate] at h
    omega
  · cases hn


/-- A standard query (OPCODE 0, RD) with two questions for the root, A, IN. -/
def multiQdBytes : List U8 :=
  [0x12#u8, 0x34#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
   0#u8, 0#u8, 1#u8, 0#u8, 1#u8,
   0#u8, 0#u8, 1#u8, 0#u8, 1#u8]

def multiQdSl : Slice U8 := sl multiQdBytes (by simp [multiQdBytes]; scalar_tac)

def rootA : Dns.Question := ⟨[], ⟨1, by decide⟩, ⟨1, by decide⟩⟩

def multiQdMsg : Dns.Message where
  header := Dns.decodeHeader (multiQdBytes.map (fun b : U8 => UInt8.ofBitVec b.bv))
  question := [rootA, rootA]
  answer := []
  authority := []
  additional := []

/-- `d` is `.ok t`, as a test the kernel can run. -/
def okIs {ε α : Type} [DecidableEq α] (d : Except ε α) (t : α) : Bool :=
  match d with
  | .ok m => decide (m = t)
  | .error _ => false

theorem of_okIs {ε α : Type} [DecidableEq α] {d : Except ε α} {t : α} (h : okIs d t = true) :
    d = .ok t := by
  unfold okIs at h
  split at h <;> simp_all

theorem multiQd_decode :
    Dns.decode (multiQdSl.val.map (fun b : U8 => UInt8.ofBitVec b.bv)) = .ok multiQdMsg := by
  rw [show multiQdSl.val = multiQdBytes from sl_val _ _]
  exact of_okIs (by decide +kernel)


private theorem ok_of_wp {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split <;> [rfl; contradiction]

private theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split <;> [contradiction; rfl]

private theorem bind_eq {α β : Type} (x : α) (f : α → Result β) :
    (do let y ← ok x; f y) = f x :=
  bind_tc_ok x f

private theorem bind_step {α β : Type} {m : Result α} {x : α} {f : α → Result β} {r : Result β}
    (hm : m = ok x) (hf : f x = r) : (do let y ← m; f y) = r := by
  rw [hm]
  exact (bind_tc_ok x f).trans hf

private theorem ite_step_t {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (hc : c) (ha : a = r) : (if c then a else b) = r := by
  split <;> [exact ha; contradiction]

private theorem ite_step_f {α : Type} {c : Prop} [Decidable c] {a b r : α}
    (hc : ¬ c) (hb : b = r) : (if c then a else b) = r := by
  split <;> [contradiction; exact hb]

private theorem usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_wp (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

private theorem usize_sub_eq (a b c : Usize) (h : b.val ≤ a.val) (hc : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_wp (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

private theorem u64_add_eq (a b c : U64) (h : a.val + b.val = c.val) :
    a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_wp (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

private theorem u64_sub_eq (a b c : U64) (h : b.val ≤ a.val) (hc : a.val - b.val = c.val) :
    a - b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_wp (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

private theorem u64_mul_eq (a b c : U64) (h : a.val * b.val = c.val) :
    a * b = ok c := by
  obtain ⟨z, hz, hzv⟩ := ok_of_wp (UScalar.mul_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

private theorem u64_shr0_eq (k : Usize) (hk : k.val < 64) : (0#u64 : U64) >>> k = ok 0#u64 := by
  obtain ⟨z, hz, hzv, -⟩ := ok_of_wp (UScalar.ShiftRight_spec (x := 0#u64) (y := k) (by scalar_tac))
  have : z = 0#u64 := UScalar.eq_of_val_eq (by simpa using hzv)
  rwa [this] at hz

private theorem array_make1_idx0 {T : Type} (x : T) (h : [x].length = (1#usize).val) :
    (Array.make 1#usize [x] h).index_usize 0#usize = ok x := by
  simp [Array.index_usize, Slice.index_usize, Array.make_val]

private theorem array_make2_idx0 {T : Type} (x y : T) (h : [x, y].length = (2#usize).val) :
    (Array.make 2#usize [x, y] h).index_usize 0#usize = ok x := by
  simp [Array.index_usize, Slice.index_usize, Array.make_val]

private theorem ep_same_self (e : Endpoint) : Endpoint.same e e = ok true := by
  obtain ⟨r, hr, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc e e
  have hrt : r = true := hiff.mpr rfl
  subst hrt
  unfold Endpoint.same; simp [hr]

private theorem udp_route_same_self (l r : Endpoint) :
    Route.same (.Udp l r) (.Udp l r) = ok true := by
  unfold Route.same
  simp [ep_same_self l, ep_same_self r]

private theorem exLowerN_valid : Dns.Name.Valid exLowerN :=
  ⟨by simp [exLowerN, Dns.Label.Valid], by decide⟩

private theorem exUpperN_valid : Dns.Name.Valid exUpperN :=
  ⟨by simp [exUpperN, Dns.Label.Valid], by decide⟩

private theorem wwwExN_valid : Dns.Name.Valid wwwExN :=
  ⟨by simp [wwwExN, Dns.Label.Valid], by decide⟩

private theorem queue_new_ok (T : Type) (N : Usize) :
    ∃ q, fictionet_core.queue.Queue.new T N = ok q := by
  have hfn := core.array.from_fn.spec_stateless N
    (fictionet_core.queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption T N)
    () (post := fun _ r => r.2 = ())
    (fun i _ => by simp [fictionet_core.queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption,
      fictionet_core.queue.Queue.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut])
    (fun _ _ h => h)
  obtain ⟨a, ha, -⟩ := ok_of_wp hfn
  exact ⟨{ slots := a, head := 0#usize, len := 0#usize }, by
    unfold fictionet_core.queue.Queue.new; simp [ha]⟩

private theorem slots_new_ok {T : Type} (N : Usize) (inst : core.marker.Copy T) (empty : T) :
    ∃ s, slots.Slots.new N inst empty = ok s := by
  have hfn := core.array.from_fn.spec_stateless N
    (slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16 N inst)
    () (post := fun _ r => r.2 = ())
    (fun i _ => by simp [slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16,
      slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16.call_mut, lift, bind_ok])
    (fun _ _ h => h)
  obtain ⟨a, ha, -⟩ := ok_of_wp hfn
  exact ⟨{ rows := Array.repeat N empty, order := a, count := 0#usize }, by
    unfold slots.Slots.new; simp [ha]⟩

private theorem queue_push_empty_ok {T : Type} (item : T) :
    ∃ q, fictionet_core.queue.Queue.push (emptyQueue T 1#usize) item =
      ok (core.result.Result.Ok (), q) := by
  have h1 : (1#usize).val = 1 := by scalar_tac
  have hholds : QueueProofs.Holds (emptyQueue T 1#usize) ([] : List T) := by
    refine ⟨rfl, by simp, ⟨fun _ => by simp [emptyQueue], ?_⟩, fun k hk => by simp at hk⟩
    intro k _ hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [emptyQueue, QueueProofs.pos, Array.repeat_val]
  obtain ⟨r, q', hpush, hcase⟩ := QueueProofs.push_spec (emptyQueue T 1#usize) [] hholds item
  rcases hcase with ⟨_, rfl, _⟩ | ⟨hle, _, _⟩
  · exact ⟨q', hpush⟩
  · exfalso; simp at hle

private theorem sampleCfg_tables_valid : Config.tables_valid sampleCfg = ok true := by
  have h01 : 0#usize + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have honp : table.any table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint
      sampleCfg.sources 1#usize 0#u16 = ok false := by
    unfold table.any table.any_loop
    simp [sampleCfg, Array.index_usize, Slice.index_usize, ep53,
      table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint,
      table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint.test, h01]
    unfold table.any_loop; simp
  have haddr : Address.is_of addr192 ep53 = ok true := by
    obtain ⟨r, hr, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc
      { addr := addr192.addr, wide := addr192.wide, port := 0#u16 } ep53
    have hrt : r = true := hiff.mpr rfl
    subst hrt
    unfold Address.is_of; exact hr
  have hfor : table.any (table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint 1#usize)
      sampleCfg.sources 1#usize { unicast := sampleCfg.unicast, count := 1#usize } = ok false := by
    unfold table.any table.any_loop
    simp only [show (0#usize < 1#usize) by decide, ↓reduceIte,
      show Array.index_usize sampleCfg.sources 0#usize = ok ep53 by
        simp [sampleCfg, Array.index_usize, Slice.index_usize], bind_ok,
      table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint,
      table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint.test]
    have hin : table.any table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress
        sampleCfg.unicast 1#usize ep53 = ok true := by
      unfold table.any table.any_loop
      simp [sampleCfg, Array.index_usize, Slice.index_usize,
        table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress,
        table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress.test, haddr]
    simp only [hin, bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, h01]
    unfold table.any_loop; simp
  unfold Config.tables_valid
  simp only [show sampleCfg.source_count = 1#usize from rfl,
    show sampleCfg.unicast_count = 1#usize from rfl,
    honp, hfor, bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem sampleCfg_new_exists :
    ∃ eng : Dns 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize 1#usize,
      Dns.new 1#usize 1#usize 1#usize 1#usize 1#usize sampleCfg = ok (some eng) := by
  obtain ⟨q, hq⟩ := queue_new_ok Queued 1#usize
  obtain ⟨p, hp⟩ : ∃ p, lookup.empty 1#usize 1#usize = ok p := ⟨_, by unfold lookup.empty; rfl⟩
  obtain ⟨s, hs⟩ := slots_new_ok 1#usize (Pending.Insts.CoreMarkerCopy 1#usize 1#usize) p
  obtain ⟨s1, hs1⟩ := slots_new_ok 1024#usize Rtt.Insts.CoreMarkerCopy Rtt.ZERO
  have hmul : (1#u64 : U64) * 1#u64 = ok 1#u64 := u64_mul_eq 1#u64 1#u64 1#u64 rfl
  have hadd : (1#u64 : U64) + 1#u64 = ok 2#u64 := u64_add_eq 1#u64 1#u64 2#u64 rfl
  have h1c64 : (UScalar.cast .U64 1#u32 : U64) = 1#u64 := UScalar.eq_of_val_eq (by scalar_tac)
  have h1u64 : (UScalar.cast .U64 1#usize : U64) = 1#u64 := UScalar.eq_of_val_eq (by scalar_tac)
  refine ⟨{
    now := 0#u64, connection_count := 0#usize, opening_count := 0#usize,
    client_credits := 0#u64, draw := none, server_idle := none,
    output := q, config := sampleCfg,
    lookups := s, rtts := s1,
    connections := Array.repeat 1#usize Connection.ZERO,
    opening := Array.repeat 1#usize Open.ZERO }, ?_⟩
  unfold Dns.new
  rw [sampleCfg_tables_valid]
  simp only [show sampleCfg.work_limit = 1#u32 from rfl,
    show sampleCfg.max_retained = 1#u64 from rfl,
    show sampleCfg.max_lookups = 1#u32 from rfl,
    show sampleCfg.udp_receive = 1232#u16 from rfl,
    show sampleCfg.udp_minimum = 2000#u32 from rfl,
    show sampleCfg.no_history = 5000#u32 from rfl,
    show sampleCfg.retry_limit = 2#u32 from rfl,
    show sampleCfg.tcp_wait = 5000#u64 from rfl,
    show sampleCfg.source_count = 1#usize from rfl,
    show sampleCfg.excluded_count = 1#usize from rfl,
    show sampleCfg.unicast_count = 1#usize from rfl,
    CLOCK_LIMIT, HIGH_PORTS, lift, bind_ok, bind_tc_ok,
    h1c64, h1u64, hmul, hadd, hq, hp, hs, hs1,
    show ¬ (1#u32 = 0#u32) by decide, show ¬ (2#u32 = 0#u32) by decide, show ¬ (1#u64 = 0#u64) by decide,
    show ¬ (1232#u16 < 512#u16) by decide, show ¬ (1#u64 > 1#u64) by decide,
    show ¬ (1#usize > 64#usize) by decide,
    show ¬ (2000#u32 < 2000#u32) by decide, show ¬ (2000#u32 > 5000#u32) by decide,
    show ¬ (5000#u32 < 5000#u32) by decide, show ¬ (5000#u32 > 10000#u32) by decide,
    show ¬ (5000#u64 = 0#u64) by decide, show ¬ (5000#u64 >= 4611686018427387904#u64) by decide,
    show ¬ (1#usize > 1#usize) by decide,
    show ¬ (1#u64 >= 64512#u64) by decide,
    show ¬ (2#u64 >= 64512#u64) by decide,
    decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private theorem rootNm_valid : names.Name.valid rootNm = ok true := by
  obtain ⟨r, hr, hiff⟩ := DnsEngineNames.name_valid_rfc rootNm
  have htake : (rootNm.wire.val.take rootNm.len.val).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
      Dns.Name.flat [] := by
    have hrw : rootNm.wire.val = 0#u8 :: List.replicate 254 0#u8 := by
      unfold rootNm rootWire
      rw [Array.repeat_val, show (255#usize).val = 254 + 1 from rfl, List.replicate_succ]
    rw [hrw, show rootNm.len.val = 1 from rfl, List.take_succ_cons, List.take_zero]
    rfl
  have hrt : r = true := hiff.mpr ⟨[], ⟨by simp, by decide⟩, htake⟩
  rwa [hrt] at hr

private theorem sampleLookup_valid : lookup.valid sampleLookup = ok true := by
  have h01 : 0#usize + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have hsv : lookup.servers_valid_loop sampleLookup.servers 1#usize 0#usize = ok true := by
    unfold lookup.servers_valid_loop
    simp [sampleLookup, Array.index_usize, Slice.index_usize, Endpoint.valid, epSrv,
      table.any, table.any_loop, h01]
    unfold lookup.servers_valid_loop
    simp
  unfold lookup.valid lookup.server_count lookup.servers_valid
  simp only [sampleLookup, rootNm_valid, bind_ok, ↓reduceIte,
    show ((1#u16 = 251#u16) || (1#u16 = 252#u16)) = false by decide,
    show ¬ (1#usize < 1#usize) by decide, show ¬ (1#usize = 0#usize) by decide,
    Bool.false_eq_true]
  exact hsv

private theorem noOptMsg_hasOpt : message.Message.has_opt sliceOctets emptyQdMsg = ok false := by
  have h00 : (0#usize : Usize) + 0#usize = ok 0#usize := usize_add_eq 0#usize 0#usize 0#usize rfl
  have hc0 : (UScalar.cast .Usize 0#u16 : Usize) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  unfold message.Message.has_opt message.Message.opt_ttl message.Message.opt_ttl_loop
  simp only [emptyQdMsg, lift, hc0, h00, bind_ok, show ¬ (0#usize < 0#usize) by decide, ↓reduceIte]
  rfl

private theorem emptyQdMsg_qc : message.Message.question_count sliceOctets emptyQdMsg = ok 0#u16 := by
  have h41 : 4#usize + 1#usize = ok 5#usize := usize_add_eq 4#usize 1#usize 5#usize rfl
  obtain ⟨hi, hshl, hhiv0, -⟩ := ok_of_wp (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U16 (0#u8)) (y := 8#i32) (size := UScalar.size .U16)
    (by decide) (by decide) rfl)
  have hhi0 : hi = 0#u16 := UScalar.eq_of_val_eq (by simpa [UScalar.size] using hhiv0)
  rw [hhi0] at hshl
  have hlen : Slice.len emptyQdSl = 12#usize := UScalar.eq_of_val_eq (by simp [emptyQdSl, emptyQdBytes, Slice.length])
  have hi4 : message.octet emptyQdSl 4#usize = ok 0#u8 := by
    unfold message.octet
    rw [hlen]
    simp only [show (4#usize < 12#usize) by decide, ↓reduceIte, Slice.index_usize,
      emptyQdSl, sl_val, emptyQdBytes, show (4#usize).val = 4 from rfl]
    rfl
  have hi5 : message.octet emptyQdSl 5#usize = ok 0#u8 := by
    unfold message.octet
    rw [hlen]
    simp only [show (5#usize < 12#usize) by decide, ↓reduceIte, Slice.index_usize,
      emptyQdSl, sl_val, emptyQdBytes, show (5#usize).val = 5 from rfl]
    rfl
  unfold message.Message.question_count message.be16
  simp only [sliceOctets, emptyQdMsg, bind_ok, hi4, lift, hshl, h41, hi5]
  rfl

private theorem samplePending1_eligible : lookup.eligible samplePending1 0#usize 1#u32 = ok true := by
  have hrem : lookup.removed samplePending1 0#usize = ok false := by
    unfold lookup.removed
    simp only [samplePending1, show ¬ (0#usize >= 64#usize) by decide, ↓reduceIte,
      u64_shr0_eq 0#usize (by decide), bind_ok, lift]
    rfl
  have hsends : lookup.sends samplePending1 0#usize false = ok 0#u32 := by
    unfold lookup.sends
    simp [samplePending1, Array.index_usize, Slice.index_usize, Array.repeat_val]
  unfold lookup.eligible
  simp only [hrem, bind_ok, Bool.false_eq_true, ↓reduceIte,
    show samplePending1.tcp = false from rfl, hsends]
  rfl

private theorem samplePending1_in_round : lookup.in_round samplePending1 0#usize = ok false := by
  unfold lookup.in_round lookup.round_place lookup.round_place_loop
  simp [samplePending1]

private theorem samplePending1_all_in : lookup.all_in_round samplePending1 1#u32 = ok false := by
  unfold lookup.all_in_round lookup.server_count
  apply bind_step (x := 1#usize)
  · exact ite_step_f (by decide) rfl
  · unfold lookup.all_in_round_loop
    apply ite_step_t (by decide)
    apply bind_step samplePending1_eligible
    apply ite_step_t rfl
    apply bind_step samplePending1_in_round
    exact ite_step_f (by decide) rfl

private theorem samplePending1_eligible2 : lookup.eligible samplePending1 0#usize 2#u32 = ok true := by
  have hrem : lookup.removed samplePending1 0#usize = ok false := by
    unfold lookup.removed
    simp only [samplePending1, show ¬ (0#usize >= 64#usize) by decide, ↓reduceIte,
      u64_shr0_eq 0#usize (by decide), bind_ok, lift]
    rfl
  have hsends : lookup.sends samplePending1 0#usize false = ok 0#u32 := by
    unfold lookup.sends
    simp [samplePending1, Array.index_usize, Slice.index_usize, Array.repeat_val]
  unfold lookup.eligible
  simp only [hrem, bind_ok, Bool.false_eq_true, ↓reduceIte,
    show samplePending1.tcp = false from rfl, hsends]
  rfl

private theorem samplePending1_is_next2 : lookup.is_next samplePending1 0#usize 2#u32 false = ok true := by
  unfold lookup.is_next
  simp only [samplePending1_eligible2, bind_ok, ↓reduceIte,
    show samplePending1.preferred = none from rfl, Bool.false_eq_true, samplePending1_in_round]
  rfl

private theorem samplePending1_is_next : lookup.is_next samplePending1 0#usize 1#u32 false = ok true := by
  unfold lookup.is_next
  simp only [samplePending1_eligible, bind_ok, ↓reduceIte,
    show samplePending1.preferred = none from rfl, Bool.false_eq_true, samplePending1_in_round]
  rfl

private theorem samplePending1_first_next : lookup.first_next samplePending1 1#u32 false = ok 0#usize := by
  unfold lookup.first_next lookup.server_count
  apply bind_step (x := 1#usize)
  · exact ite_step_f (by decide) rfl
  · unfold lookup.first_next_loop
    apply ite_step_t (by decide)
    apply bind_step samplePending1_is_next
    exact ite_step_t rfl rfl

private theorem samplePending2_eligible (k : Usize) (hk : k.val < 2) :
    lookup.eligible samplePending2Tried0 k 1#u32 = ok true := by
  have hk2 : k = 0#usize ∨ k = 1#usize := by
    rcases (by omega : k.val = 0 ∨ k.val = 1) with h | h
    · exact Or.inl (UScalar.eq_of_val_eq h)
    · exact Or.inr (UScalar.eq_of_val_eq h)
  rcases hk2 with rfl | rfl
  · have hrem : lookup.removed samplePending2Tried0 0#usize = ok false := by
      unfold lookup.removed
      simp only [samplePending2Tried0, show ¬ (0#usize >= 64#usize) by decide, ↓reduceIte,
        u64_shr0_eq 0#usize (by decide), bind_ok, lift]
      rfl
    have hsends : lookup.sends samplePending2Tried0 0#usize false = ok 0#u32 := by
      unfold lookup.sends
      simp [samplePending2Tried0, Array.index_usize, Slice.index_usize, Array.repeat_val]
    unfold lookup.eligible
    simp only [hrem, bind_ok, Bool.false_eq_true, ↓reduceIte,
      show samplePending2Tried0.tcp = false from rfl, hsends]
    rfl
  · have hrem : lookup.removed samplePending2Tried0 1#usize = ok false := by
      unfold lookup.removed
      simp only [samplePending2Tried0, show ¬ (1#usize >= 64#usize) by decide, ↓reduceIte,
        u64_shr0_eq 1#usize (by decide), bind_ok, lift]
      rfl
    have hsends : lookup.sends samplePending2Tried0 1#usize false = ok 0#u32 := by
      unfold lookup.sends
      simp [samplePending2Tried0, Array.index_usize, Slice.index_usize, Array.repeat_val]
    unfold lookup.eligible
    simp only [hrem, bind_ok, Bool.false_eq_true, ↓reduceIte,
      show samplePending2Tried0.tcp = false from rfl, hsends]
    rfl

private theorem samplePending2_in_round0 : lookup.in_round samplePending2Tried0 0#usize = ok true := by
  have hc0 : (UScalar.cast .Usize 0#u8 : Usize) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  unfold lookup.in_round lookup.round_place lookup.round_place_loop
  simp only [show samplePending2Tried0.round_count = 1#usize from rfl,
    show (0#usize < 1#usize) by decide, show (0#usize < 2#usize) by decide, ↓reduceIte,
    show samplePending2Tried0.round.index_usize 0#usize = ok 0#u8 from
      array_make2_idx0 0#u8 0#u8 (by decide),
    lift, hc0, bind_ok]
  rfl

private theorem samplePending2_in_round1 : lookup.in_round samplePending2Tried0 1#usize = ok false := by
  have h01 : 0#usize + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have hc0 : (UScalar.cast .Usize 0#u8 : Usize) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  unfold lookup.in_round lookup.round_place
  apply bind_step (x := 1#usize)
  · unfold lookup.round_place_loop
    apply ite_step_t (by decide)
    apply ite_step_t (by decide)
    apply bind_step (array_make2_idx0 0#u8 0#u8 (by decide))
    apply bind_step (x := 0#usize) (by simp only [lift, hc0])
    apply ite_step_f (by decide)
    apply bind_step h01
    unfold lookup.round_place_loop
    exact ite_step_f (by decide) rfl
  · rfl

private theorem samplePending2_all_in : lookup.all_in_round samplePending2Tried0 1#u32 = ok false := by
  have h01 : 0#usize + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  unfold lookup.all_in_round lookup.server_count
  apply bind_step (x := 2#usize)
  · exact ite_step_f (by decide) rfl
  · unfold lookup.all_in_round_loop
    apply ite_step_t (by decide)
    apply bind_step (samplePending2_eligible 0#usize (by decide))
    apply ite_step_t rfl
    apply bind_step samplePending2_in_round0
    apply ite_step_t rfl
    apply bind_step h01
    unfold lookup.all_in_round_loop
    apply ite_step_t (by decide)
    apply bind_step (samplePending2_eligible 1#usize (by decide))
    apply ite_step_t rfl
    apply bind_step samplePending2_in_round1
    exact ite_step_f (by decide) rfl

private theorem sampleEng_udp_route :
    tick.Dns.udp_route sampleEngWithLookup 0#usize false 42#u16 5300#u16 =
      ok (some (0#usize, .Udp { ep53 with port := 5300#u16 } epSrv)) := by
  have h01 : 0#usize + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have hc0 : (UScalar.cast .Usize 0#u16 : Usize) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  obtain ⟨bu, hbu, hbu_iff, -⟩ := DnsEngineConfig.usable_port_rfc sampleCfg 5300#u16 (by decide)
  have hbut : bu = true := hbu_iff.mpr ⟨Or.inr (by decide), by decide⟩
  subst hbut
  have hord0 : sampleEngWithLookup.lookups.order.index_usize 0#usize = ok 0#u16 :=
    array_make1_idx0 0#u16 (by decide)
  have hrow0 : sampleEngWithLookup.lookups.rows.index_usize 0#usize = ok samplePending1 :=
    array_make1_idx0 samplePending1 (by decide)
  have hpt : slots.Slots.any (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
      (table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending 1#usize 1#usize)
      sampleEngWithLookup.lookups { port := 5300#u16 } = ok false := by
    unfold slots.Slots.any slots.Slots.find
    apply bind_step (x := 1#usize)
    · unfold slots.Slots.find_from_loop
      apply ite_step_t (by decide)
      apply ite_step_t (by decide)
      apply bind_step hord0
      apply bind_step (x := 0#usize) (by simp only [lift, hc0])
      apply ite_step_t (by decide)
      apply bind_step hrow0
      apply bind_step (x := false)
      · unfold table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending
          table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending.test
          table.any table.any_loop
        simp [samplePending1]
      · apply ite_step_f (by decide)
        apply bind_step h01
        unfold slots.Slots.find_from_loop
        exact ite_step_f (by decide) rfl
    · rfl
  have hfr : tick.Dns.fresh sampleEngWithLookup (.Udp { ep53 with port := 5300#u16 } epSrv) 42#u16 = ok true := by
    unfold tick.Dns.fresh
    apply bind_step (x := false)
    · unfold slots.Slots.any slots.Slots.find
      apply bind_step (x := 1#usize)
      · unfold slots.Slots.find_from_loop
        apply ite_step_t (by decide)
        apply ite_step_t (by decide)
        apply bind_step hord0
        apply bind_step (x := 0#usize) (by simp only [lift, hc0])
        apply ite_step_t (by decide)
        apply bind_step hrow0
        apply bind_step (x := false)
        · unfold table.Transmission.Insts.Fictionet_engine_dnsTableTestPending
            table.Transmission.Insts.Fictionet_engine_dnsTableTestPending.test
            table.any table.any_loop
          simp [samplePending1]
        · apply ite_step_f (by decide)
          apply bind_step h01
          unfold slots.Slots.find_from_loop
          exact ite_step_f (by decide) rfl
      · rfl
    · rfl
  have hsrc : tick.Dns.udp_source sampleEngWithLookup 0#usize 0#usize 42#u16 5300#u16 =
      ok (some (.Udp { ep53 with port := 5300#u16 } epSrv)) := by
    unfold tick.Dns.udp_source
    apply ite_step_f (by decide)
    apply bind_step hrow0
    apply bind_step (array_make1_idx0 epSrv (by decide))
    apply bind_step (array_make1_idx0 Address.ZERO (by decide))
    unfold tick.Dns.udp_source_loop
    apply ite_step_t (by decide)
    apply ite_step_t (by decide)
    apply bind_step (array_make1_idx0 ep53 (by decide))
    apply bind_step (x := true) (by
      unfold tick.fits Address.unspecified
      first
        | decide +kernel
        | simp [Address.ZERO, ep53, epSrv, Array.index_usize, Slice.index_usize, lift])
    apply ite_step_t rfl
    apply bind_step hfr
    exact ite_step_t rfl rfl
  unfold tick.Dns.udp_route
  apply bind_step hbu
  apply ite_step_t rfl
  apply bind_step hpt
  apply ite_step_f (by decide)
  apply bind_step hrow0
  apply bind_step (x := 1#usize)
  · unfold lookup.server_count; simp [samplePending1, sampleLookup]
  · unfold tick.Dns.udp_route_loop
    apply ite_step_t (by decide)
    apply bind_step hrow0
    apply bind_step samplePending1_is_next2
    apply bind_step (x := true)
    · unfold lookup.ready
      apply ite_step_f (by decide)
      apply bind_step (x := 0#u64)
      · simp [samplePending1, Array.index_usize, Slice.index_usize, Array.repeat_val]
      · rfl
    apply ite_step_t rfl
    apply bind_step hsrc
    rfl

private theorem sampleEng_finish_ok (why : Failure) :
    ∃ s', tick.Dns.finish sampleEngExhausted 0#usize why = ok s' := by
  have hc0 : (UScalar.cast .Usize 0#u16 : Usize) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  have hc064 : (UScalar.cast .U64 0#u32 : U64) = 0#u64 := UScalar.eq_of_val_eq (by scalar_tac)
  have hmul : (2#u64 : U64) * 0#u64 = ok 0#u64 := u64_mul_eq 2#u64 0#u64 0#u64 rfl
  have hadd : (0#u64 : U64) + 1#u64 = ok 1#u64 := u64_add_eq 0#u64 1#u64 1#u64 rfl
  have hsub : (5#u64 : U64) - 1#u64 = ok 4#u64 := u64_sub_eq 5#u64 1#u64 4#u64 (by decide) rfl
  have hsub1 : (1#usize : Usize) - 1#usize = ok 0#usize := usize_sub_eq 1#usize 1#usize 0#usize (by decide) rfl
  have hadd01 : (0#usize : Usize) + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have hslot0 : slots.Slots.slot (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
      sampleEngExhausted.lookups 0#usize = ok 0#usize := by
    unfold slots.Slots.slot
    simp only [show (0#usize < sampleEngExhausted.lookups.count) by decide,
      show (0#usize < 1#usize) by decide, ↓reduceIte,
      show sampleEngExhausted.lookups.order.index_usize 0#usize = ok 0#u16 from
        array_make1_idx0 0#u16 (by decide),
      lift, hc0, bind_ok]
  have hrow0 : sampleEngExhausted.lookups.rows.index_usize 0#usize = ok samplePending0Rem :=
    array_make1_idx0 samplePending0Rem (by decide)
  have hdrop : table.drop_where table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued
      (emptyQueue Queued 1#usize) 1#u64 = ok (emptyQueue Queued 1#usize) := by
    unfold table.drop_where fictionet_core.queue.Queue.impl.len
    simp only [emptyQueue, bind_ok]
    unfold table.drop_where_loop
    exact ite_step_f (by decide) rfl
  have hrem : ∃ s, slots.Slots.remove_at (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
      sampleEngExhausted.lookups 0#usize = ok s := by
    unfold slots.Slots.remove_at
    rw [show sampleEngExhausted.lookups.count = 1#usize from rfl,
      ite_f (by decide : ¬ (0#usize >= 1#usize)),
      ite_f (by decide : ¬ (1#usize > 1#usize)),
      show sampleEngExhausted.lookups.order.index_usize 0#usize = ok 0#u16 from
        array_make1_idx0 0#u16 (by decide),
      bind_eq, hadd01, bind_eq]
    have hsu : slots.shift_up sampleEngExhausted.lookups.order 1#usize 1#usize =
        ok sampleEngExhausted.lookups.order := by
      unfold slots.shift_up slots.shift_up_loop
      rw [ite_f (by decide : ¬ (1#usize < 1#usize))]
    rw [hsu, bind_eq, hsub1, bind_eq]
    have hupd : ∃ a1, sampleEngExhausted.lookups.order.update 0#usize 0#u16 = ok a1 := by
      unfold Array.update
      exact ⟨_, by simp [sampleEngExhausted, mkDns, Array.make_val]; rfl⟩
    obtain ⟨a1, ha1⟩ := hupd
    exact ⟨_, by rw [ha1, bind_eq]⟩
  obtain ⟨s, hs⟩ := hrem
  obtain ⟨q, hq⟩ := queue_push_empty_ok (T := Queued) (Queued.Failed 1#u64 why)
  refine ⟨{ sampleEngExhausted with client_credits := 4#u64, lookups := s, output := q }, ?_⟩
  unfold tick.Dns.finish Dns.enqueue
  simp only [hslot0, bind_ok, show (0#usize < 1#usize) by decide, ↓reduceIte, hrow0,
    show samplePending0Rem.remaining = 0#u32 from rfl,
    lift, hc064, hmul, hadd, hs, hdrop,
    show sampleEngExhausted.client_credits = 5#u64 from rfl, hsub,
    show samplePending0Rem.request.handle = 1#u64 from rfl,
    show sampleEngExhausted.output = emptyQueue (Queued) 1#usize from rfl, hq]
  rfl

private theorem sampleEng_close_idle_ok :
    ∃ s', tick.Dns.close_if_idle sampleEngIdleConn 0#usize = ok (true, s') := by
  have h01 : 0#usize + 1#usize = ok 1#usize := usize_add_eq 0#usize 1#usize 1#usize rfl
  have hsub : (5000#u64 : U64) - 1000#u64 = ok 4000#u64 :=
    u64_sub_eq 5000#u64 1000#u64 4000#u64 (by scalar_tac) (by scalar_tac)
  have hout : wake.Dns.outstanding sampleEngIdleConn 7#u64 = ok (false, sampleEngIdleConn) := by
    have hl : slots.Slots.any (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
        (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending 1#usize 1#usize)
        sampleEngIdleConn.lookups 7#u64 = ok false := by
      unfold slots.Slots.any slots.Slots.find slots.Slots.find_from_loop
      simp only [show sampleEngIdleConn.lookups.count = 0#usize from rfl,
        show ¬ (0#usize < 0#usize) by decide, ↓reduceIte, bind_ok]
      rfl
    have hq2 : table.queue_any (table.Uses.Insts.Fictionet_engine_dnsTableTestQueued)
        sampleEngIdleConn.output 7#u64 = ok (false, sampleEngIdleConn.output) := by
      unfold table.queue_any table.queue_any_loop fictionet_core.queue.Queue.impl.len
      simp only [show sampleEngIdleConn.output.len = 0#usize from rfl,
        show ¬ (0#usize > 0#usize) by decide, ↓reduceIte, bind_ok]
    unfold wake.Dns.outstanding
    apply bind_step hl
    apply ite_step_f (by decide)
    apply bind_step hq2
    rfl
  have hrem : ∃ i a, table.remove Connection.Insts.CoreMarkerCopy
      table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection
      sampleEngIdleConn.connections sampleEngIdleConn.connection_count 7#u64 = ok (i, a) := by
    refine ⟨0#usize, sampleEngIdleConn.connections, ?_⟩
    unfold table.remove table.remove_loop
    apply ite_step_t (by decide)
    apply ite_step_t (by decide)
    apply bind_step (array_make1_idx0 sampleConn (by decide))
    apply bind_step (x := true)
    · unfold table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection
        table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection.test
      simp only [sampleConn]; rfl
    · apply ite_step_t rfl
      apply bind_step h01
      unfold table.remove_loop
      exact ite_step_f (by decide) rfl
  obtain ⟨i1, a1, hrem_eq⟩ := hrem
  obtain ⟨q, hq⟩ := queue_push_empty_ok (T := Queued) (Queued.Close 7#u64)
  refine ⟨{ sampleEngIdleConn with connection_count := i1, connections := a1, output := q }, ?_⟩
  unfold tick.Dns.close_if_idle
  apply ite_step_f (by decide)
  apply bind_step (array_make1_idx0 sampleConn (by decide))
  apply bind_step (x := 1000#u64)
  · unfold wake.Dns.idle_ms; rfl
  · apply ite_step_f (by change ¬ (1000#u64 > 5000#u64); scalar_tac)
    apply bind_step hsub
    apply ite_step_f (by change ¬ (0#u64 > 4000#u64); scalar_tac)
    apply bind_step hout
    apply ite_step_f (by decide)
    apply bind_step (x := true)
    · unfold Dns.room fictionet_core.queue.Queue.impl.len
      simp only [show sampleEngIdleConn.output.len = 0#usize from rfl, bind_ok]
      rw [usize_sub_eq 1#usize 0#usize 1#usize (by decide) rfl, bind_ok]
      rfl
    apply ite_step_t rfl
    apply bind_step hrem_eq
    apply bind_step (x := { sampleEngIdleConn with connection_count := i1, connections := a1, output := q })
    · unfold Dns.enqueue
      apply bind_step hq
      rfl
    · rfl

private theorem emptyQueue_holds (T : Type) :
    QueueProofs.Holds (emptyQueue T 1#usize) [] := by
  refine ⟨rfl, by simp, ⟨fun _ => by simp [emptyQueue], fun k _ hk => ?_⟩, fun k hk => by simp at hk⟩
  have hk0 : k = 0 := by
    have h1 : (1#usize).val = 1 := rfl
    simp [emptyQueue, h1] at hk; omega
  subst hk0
  simp [emptyQueue, QueueProofs.pos, Array.repeat_val]

private theorem exLowerNm_take :
    (exLowerNm.wire.val.take exLowerNm.len.val).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
      Dns.Name.flat exLowerN := by
  have hrw : exLowerNm.wire.val = exLowerList ++ List.replicate 251 0#u8 := by
    simp only [exLowerNm, Array.make_val]
  rw [hrw, show exLowerNm.len.val = 4 from rfl,
    List.take_append_of_le_length (by simp [exLowerList])]
  decide

private theorem sampleEngWithLookup_clear0 :
    tick.Dns.clear_queries sampleEngWithLookup 0#usize = ok sampleEngWithLookup := by
  unfold tick.Dns.clear_queries
  have hrow0 : sampleEngWithLookup.lookups.rows.index_usize 0#usize = ok samplePending1 :=
    array_make1_idx0 samplePending1 (by decide)
  simp only [hrow0, bind_ok,
    show (samplePending1.attempt_count != 0#usize) = false by decide,
    Bool.false_eq_true, ↓reduceIte]

/-- A responder with every arena a slice: no zones, a stage of 512 octets and
two section rows, offering 512 octets over UDP. -/
def sliceServer : responder.Server Unit (Slice responder.ZoneRow) (Slice responder.RecordRow)
    (Slice responder.BlockedRow) (Slice U8) (Slice U8) (Slice fictionet_proto_dns.dns_message.Record) :=
  { zones_len := 0#usize, records_len := 0#usize, blocked_len := 0#usize, octets_len := 0#usize,
    config := ⟨512#u16⟩
    arenas := { zones := sl [], records := sl [], blocked := sl [], octets := sl []
                stage := sl (List.replicate 512 0#u8) (by rw [List.length_replicate]; scalar_tac)
                sections := sl [responder.write.EMPTY, responder.write.EMPTY] (by simp; scalar_tac) }
    scratch := emptyScratch }

theorem sliceServer_stage_len : sliceServer.arenas.stage.val.length = 512 := by
  show (sl (List.replicate 512 0#u8) _).val.length = 512
  rw [sl_val, List.length_replicate]

theorem sliceServer_sections_len : sliceServer.arenas.sections.val.length = 2 := by
  show (sl [responder.write.EMPTY, responder.write.EMPTY] _).val.length = 2
  rw [sl_val]; rfl

theorem sliceServer_stage : ∃ s, DnsResponderArena.sliceRef.as_ref sliceServer.arenas.stage = ok s ∧
    1 ≤ s.length ∧ s.length + 65600 ≤ Usize.max := by
  refine ⟨sliceServer.arenas.stage, rfl, ?_, ?_⟩
  · show 1 ≤ sliceServer.arenas.stage.val.length
    rw [sliceServer_stage_len]; omega
  · show sliceServer.arenas.stage.val.length + 65600 ≤ Usize.max
    rw [sliceServer_stage_len]; scalar_tac

theorem sliceServer_sections : ∃ s, DnsResponderArena.sliceRef.as_ref sliceServer.arenas.sections =
    ok s ∧ 1 ≤ s.length := by
  refine ⟨sliceServer.arenas.sections, rfl, ?_⟩
  show 1 ≤ sliceServer.arenas.sections.val.length
  rw [sliceServer_sections_len]; omega

theorem multiQdSl_max : multiQdSl.val.length + 65600 ≤ Usize.max := by
  rw [show multiQdSl.val = multiQdBytes from sl_val _ _]; simp [multiQdBytes]; scalar_tac

theorem multiQdMsg_qr : multiQdMsg.header.qr = false := by decide +kernel

theorem multiQdMsg_overflow : Dns.StandardQuestionOverflow multiQdMsg := by
  unfold Dns.StandardQuestionOverflow
  decide +kernel

/-! ## Section 1: Configuration, endpoints, ports and retry timing (`DnsEngineConfig`) -/

#rfc_acceptance DnsEngineConfig.endpoint_valid_rfc
  (witness := ⟨ep53, trivial⟩)
  (mutant Endpoint.valid := fun e => ok (e.port > 1#u16))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h ep1
    rw [ok.injEq] at hr; subst hr
    have hval : Dns.Endpoint.Valid (Dns.Endpoint.mk
        ((ep1.addr.val.take (if ep1.wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
        (Fin.mk ep1.port.bv.toNat ep1.port.bv.isLt)) := by
      refine ⟨Or.inl (by decide), by decide⟩
    exact absurd (hiff.mpr hval) (by decide))
  (pin := 9442868528058359965)

#rfc_acceptance DnsEngineConfig.endpoint_same_addr_rfc
  (witness := ⟨ep53, ep53, trivial⟩)
  (mutant Endpoint.same_addr := fun a b => ok (a.wide == b.wide))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff, -⟩ := h ep53 epSrv
    rw [ok.injEq] at hr; subst hr
    have heq := hiff.mp (by decide)
    exact absurd heq (by decide))
  (pin := 7992759036904741389)

#rfc_acceptance DnsEngineConfig.usable_port_rfc
  (witness := ⟨1#usize, 1#usize, sampleCfg, 53#u16, by decide, trivial⟩)
  (mutant Config.usable_port := fun _ port => ok ((port == 53#u16) || (port >= 1024#u16)))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff, -⟩ := h sampleCfg 2048#u16 (by decide)
    rw [ok.injEq] at hr; subst hr
    obtain ⟨-, hnotmem⟩ := hiff.mp (by decide)
    exact hnotmem (by decide))
  (pin := 13006606290344511731)

#rfc_acceptance DnsEngineConfig.udp_delay_rfc
  (witness := ⟨1#usize, 1#usize, sampleCfg, 1000#u64, by unfold CLOCK_LIMIT; decide, trivial⟩)
  (mutant Config.udp_delay := fun cfg _ => ok (UScalar.cast .U64 cfg.udp_minimum))
  (refutes := by
    intro h
    obtain ⟨d, hd, hto⟩ := h sampleCfg 4000#u64 (by unfold CLOCK_LIMIT; decide)
    rw [ok.injEq] at hd; subst hd
    unfold Dns.Resolver.TimeoutOk at hto
    have hcast : (UScalar.cast .U64 sampleCfg.udp_minimum).val = 2000 := by
      change (UScalar.cast .U64 2000#u32).val = 2000; scalar_tac
    rw [hcast] at hto
    exact absurd hto (by decide))
  (pin := 2227509715554156086)

#rfc_acceptance DnsEngineConfig.new_config_rfc
  (witness :=
    let ⟨eng, heng⟩ := sampleCfg_new_exists
    ⟨1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, sampleCfg, eng, heng, trivial⟩)
  (mutant Dns.new := fun L S A C Q {P} {X} cfg =>
    if cfg.udp_receive = 256#u16 then
      ok (some {
        now := 0#u64, connection_count := 0#usize, opening_count := 0#usize,
        client_credits := 0#u64, draw := none, server_idle := none,
        output := emptyQueue Queued Q, config := cfg,
        lookups := ⟨Array.repeat L {
          request := ⟨0#u64, ⟨rootNm, 0#u16, 0#u16⟩, Array.repeat S Endpoint.ZERO, 0#usize,
            Array.repeat S Address.ZERO, 0#u64, false, .Off⟩,
          current := rootNm, attempts := Array.repeat A Attempt.ZERO, attempt_count := 0#usize,
          removed := 0#u64, round := Array.repeat S 0#u8, round_count := 0#usize,
          sent := Array.repeat A Sent.ZERO, sent_count := 0#usize,
          udp_sends := Array.repeat S 0#u32, tcp_sends := Array.repeat S 0#u32,
          server_next := Array.repeat S 0#u64,
          next := 0#u64, remaining := 0#u32, tcp := false, edns := false,
          udp_size := 512#u16, middle_size_tried := false, preferred := none },
          Array.repeat L 0#u16, 0#usize⟩,
        rtts := emptyRtts, connections := Array.repeat C Connection.ZERO,
        opening := Array.repeat C Open.ZERO })
    else ok none)
  (refutes := by
    intro h
    let badCfg : Config 1#usize 1#usize := { sampleCfg with udp_receive := 256#u16 }
    obtain ⟨-, -, hudp, -⟩ := h (L := 1#usize) (S := 1#usize) (A := 1#usize)
      (C := 1#usize) (Q := 1#usize) badCfg _ rfl
    exact absurd hudp (by decide))
  (pin := 6627794159403384451)

/-! ## Section 2: Domain names and zone hierarchy (`DnsEngineNames`) -/

#rfc_acceptance DnsEngineNames.name_valid_rfc
  (witness := ⟨rootNm, trivial⟩)
  (mutant names.Name.valid := fun nm => ok (nm.len > 0#u8))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h badExtNm
    rw [ok.injEq] at hr; subst hr
    obtain ⟨n, hvalid, hflat⟩ := hiff.mp (by decide)
    have hhead : (List.map (fun b : U8 => UInt8.ofBitVec b.bv)
        (List.take badExtNm.len.val badExtNm.wire.val)).head? = some (64 : UInt8) := by
      simp only [badExtNm, Array.make_val, show (2#u8).val = 2 from rfl,
        List.take_succ_cons, List.map_cons, List.head?_cons]
      rfl
    have h0 := congrArg List.head? hflat
    rw [hhead] at h0
    cases n with
    | nil =>
      simp only [Dns.Name.flat, List.map_nil, List.flatten_nil, List.nil_append,
        List.head?_cons, Option.some.injEq] at h0
      exact absurd h0 (by decide)
    | cons l ls =>
      have hl := hvalid.1 l (List.mem_cons_self ..)
      simp only [Dns.Name.flat, List.map_cons, List.flatten_cons, List.cons_append,
        List.head?_cons, Option.some.injEq] at h0
      have hlt256 : l.length < 256 := by have := hl.2; omega
      have hmod : (64 : UInt8).toNat = l.length.toUInt8.toNat := congrArg UInt8.toNat h0
      have h64 : (64 : UInt8).toNat = 64 := rfl
      have hlmod : l.length.toUInt8.toNat = l.length := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
      rw [h64, hlmod] at hmod
      have := hl.2; omega)
  (pin := 4809683860514411736)

#rfc_acceptance DnsEngineNames.zones_same_name_rfc
  (witness := ⟨exLowerSl, exUpperSl, 0#usize, 0#usize, exLowerN, exUpperN, [], [],
    exLowerN_valid, exUpperN_valid, by decide, by decide, trivial⟩)
  (mutant zones.same_name := fun x _ y _ => ok (x.val == y.val))
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h exLowerSl exUpperSl 0#usize 0#usize exLowerN exUpperN [] []
      exLowerN_valid exUpperN_valid (by decide) (by decide)
    rw [ok.injEq] at hr; subst hr
    have heq : Dns.Name.Equiv exLowerN exUpperN := by unfold Dns.Name.Equiv; decide
    exact absurd (hiff.mpr heq) (by decide))
  (pin := 1346693963086344966)

#rfc_acceptance DnsEngineNames.zones_below_rfc
  (witness := ⟨wwwExSl, exLowerSl, 0#usize, 0#usize, wwwExN, exLowerN, [], [],
    wwwExN_valid, exLowerN_valid, by decide, by decide, trivial⟩)
  (mutant zones.below := fun x a y b => zones.same_name x a y b)
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h wwwExSl exLowerSl 0#usize 0#usize wwwExN exLowerN [] []
      wwwExN_valid exLowerN_valid (by decide) (by decide)
    dsimp only at hr
    have hneq : zones.same_name wwwExSl 0#usize exLowerSl 0#usize = ok false := by
      obtain ⟨r', hr', hiff'⟩ := DnsEngineNames.zones_same_name_rfc wwwExSl exLowerSl 0#usize 0#usize
        wwwExN exLowerN [] [] wwwExN_valid exLowerN_valid (by decide) (by decide)
      cases r' with
      | false => exact hr'
      | true => exact absurd (hiff'.mp rfl) (by unfold Dns.Name.Equiv; decide)
    rw [hneq, ok.injEq] at hr; subst hr
    have hab : Dns.Name.AtOrBelow wwwExN exLowerN := by unfold Dns.Name.AtOrBelow; decide
    exact absurd (hiff.mpr hab) (by decide))
  (pin := 6741837299211252943)

/-! ## Section 3: Reply matching, truncation and EDNS0 fallback (`DnsEngineReply`) -/

#rfc_acceptance DnsEngineReply.offered_payload_rfc
  (witness := ⟨some 1232#u16, trivial⟩)
  (mutant reply.offered := fun opt => match opt with
    | some s => ok (UScalar.cast .Usize s)
    | none => ok 512#usize)
  (refutes := by
    intro h
    obtain ⟨n, hn, hspec⟩ := h (some 256#u16)
    rw [ok.injEq] at hn; subst hn
    let o0 : Dns.Opt := ⟨⟨256, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, false, ⟨0, by decide⟩, []⟩
    have heq := hspec o0 rfl
    have hcast : (UScalar.cast .Usize 256#u16).val = 256 := by scalar_tac
    rw [hcast] at heq
    exact absurd heq (by decide))
  (pin := 3543100066737010918)

#rfc_acceptance DnsEngineReply.answers_udp_rfc
  (witness := ⟨ep53, epSrv, ep53, epSrv, 1#u16, 1#u16, none, 0#u64, 100#usize, trivial⟩)
  (mutant reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test := fun self row => do
    if row.id != self.id then ok false else row.route.same self.route)
  (refutes := by
    intro h
    obtain ⟨b, hb, hiff⟩ := h ep53 epSrv ep53 epSrv 1#u16 1#u16 none 0#u64 600#usize
    have hsame : Route.same (.Udp ep53 epSrv) (.Udp ep53 epSrv) = ok true := udp_route_same_self ep53 epSrv
    simp [hsame] at hb; subst hb
    obtain ⟨-, -, -, hle⟩ := hiff.mp rfl
    exact absurd hle (by decide))
  (pin := 1919995595546142673)

#rfc_acceptance DnsEngineReply.classify_header_tc_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, sliceOctets, samplePending1, .Udp ep53 epSrv,
    tcMsg, tcBytesSl, tcDnsMsg, 512, rfl, by decide, rfl, by decide, by decide,
    (fun _ h => by cases h), trivial⟩)
  (mutant reply.classify_header := fun _ _ route _ => ok (match route with
    | .Tcp _ => .Truncated
    | .Udp _ _ => .Answer))
  (refutes := by
    intro h
    obtain ⟨act, hact, htc⟩ := h sliceOctets samplePending1 (.Udp ep53 epSrv) tcMsg tcBytesSl
      tcDnsMsg 512 rfl (by decide) rfl (by decide) (by decide) (fun _ hf => by cases hf)
    rw [ok.injEq] at hact; subst hact
    exact absurd (htc.2.2 (by decide)).1 (by decide))
  (pin := 4457433133352487816)

#rfc_acceptance DnsEngineReply.edns_fallback_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, sliceOctets, samplePending1, emptyQdMsg,
    0#u16, rfl, noOptMsg_hasOpt, trivial⟩)
  (mutant reply.edns_refused := fun _ _ _ rcode => ok ((rcode == 1#u16) || (rcode == 4#u16)))
  (refutes := by
    intro h
    obtain ⟨refused, href, hfb⟩ := h sliceOctets samplePending1 emptyQdMsg 0#u16 rfl noOptMsg_hasOpt
    rw [ok.injEq] at href; subst href
    exact absurd (hfb rfl) (by decide))
  (pin := 3403120655243924043)

#rfc_acceptance DnsEngineReply.question_fits_empty_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, sliceOctets, emptyQdMsg, .Udp ep53 epSrv,
    samplePending1, emptyQdSl, sampleDnsQ, emptyQdDnsR, rfl, by decide, by decide, rfl, rfl, rfl, rfl, trivial⟩)
  (mutant reply.question_fits := fun octInst msg _ _ => do
    let c ← message.Message.question_count octInst msg
    ok (c == 0#u16))
  (refutes := by
    intro h
    obtain ⟨fits, hfits, hf, -⟩ := h sliceOctets emptyQdMsg (.Udp ep53 epSrv) samplePending1
      emptyQdSl sampleDnsQ emptyQdDnsR rfl (by decide) (by decide) rfl rfl rfl rfl
    simp [emptyQdMsg_qc] at hfits; subst hfits
    cases hf)
  (pin := 13245996781770557420)

#rfc_acceptance DnsEngineReply.question_fits_one_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, sliceOctets, oneQdUpperMsg, .Udp ep53 epSrv,
    samplePendingEx, oneQdUpperSl, exLowerQ, exUpperQ, rfl, by decide, by decide, by decide, by decide,
    exLowerN_valid, exUpperN_valid, by decide, exLowerNm_take, by decide, by decide, by decide, rfl, rfl, trivial⟩)
  (mutant reply.question_fits := fun _ _ _ _ => ok false)
  (refutes := by
    intro h
    obtain ⟨fits, hfits, hqm, -⟩ := h sliceOctets oneQdUpperMsg (.Udp ep53 epSrv) samplePendingEx
      oneQdUpperSl exLowerQ exUpperQ rfl (by decide) (by decide) (by decide) (by decide)
      exLowerN_valid exUpperN_valid (by decide) exLowerNm_take (by decide) (by decide) (by decide) rfl rfl
    rw [ok.injEq] at hfits; subst hfits
    have hm : Dns.QuestionMatches exLowerQ exUpperQ := ⟨by unfold Dns.Name.Equiv; decide, rfl, rfl⟩
    exact absurd (hqm.mpr hm) (by decide))
  (pin := 13023459540879993259)

/-! ## Section 3a: Which lookup a reply answers (`DnsEngineReplyLookup`) -/

-- The mutant takes every message as the first lookup's reply, the query with
-- QR clear included.
#rfc_acceptance DnsEngineReplyLookup.reply_lookup_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sliceOctets, sampleEngWithLookup, .Udp ep53 epSrv, emptyQdMsg, emptyQdSl, emptyQdDnsR,
    rfl, by decide, by decide, trivial⟩)
  (mutant reply.Dns.reply_lookup := fun _ _ _ _ => ok 0#usize)
  (refutes := by
    intro h
    obtain ⟨hq0, -, -⟩ := h sliceOctets sampleEngWithLookup (.Udp ep53 epSrv) oneQdQueryMsg
      oneQdQuerySl exUpperQueryDns rfl (by decide) (by decide)
    have h1 := hq0 (by decide)
    rw [ok.injEq] at h1
    exact absurd h1 (by decide))
  (pin := 13324339887637720971)

#rfc_acceptance DnsEngineReplyLookup.reply_lookup_udp_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sliceOctets, sampleEngWithLookup, ep53, epSrv, oneQdUpperMsg, oneQdUpperSl, exUpperDnsR,
    exUpperQ, rfl, by decide, by decide, by decide, by decide, by decide, exUpperN_valid,
    by decide, by decide, by decide, rfl, trivial⟩)
  (mutant reply.Dns.reply_lookup := fun _ _ _ _ => ok 0#usize)
  (refutes := by
    intro h
    obtain ⟨hq0, -⟩ := h sliceOctets sampleEngWithLookup ep53 epSrv oneQdQueryMsg oneQdQuerySl
      exUpperQueryDns exUpperQ rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      exUpperN_valid (by decide) (by decide) (by decide) rfl
    have h1 := hq0 (by decide)
    rw [ok.injEq] at h1
    exact absurd h1 (by decide))
  (pin := 10373722987293475067)

/-! ## Section 3b: The reply step (`DnsEngineTakeReply`) -/

private theorem sampleEngWithLookup_slot0 :
    slots.Slots.slot (Pending.Insts.CoreMarkerCopy 1#usize 1#usize)
      sampleEngWithLookup.lookups 0#usize = ok 0#usize := by
  have hc0 : (UScalar.cast .Usize 0#u16 : Usize) = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  unfold slots.Slots.slot
  simp only [show (0#usize < 1#usize) by decide, ↓reduceIte,
    show sampleEngWithLookup.lookups.order.index_usize 0#usize = ok 0#u16 from
      array_make1_idx0 0#u16 (by decide),
    lift, hc0, bind_ok]

private theorem emptyRtts_values :
    ∀ x ∈ sampleEngWithLookup.rtts.rows.val, x.value.val < 2 ^ 63 := by
  intro x hx
  have hrows : sampleEngWithLookup.rtts.rows = Array.repeat 1024#usize Rtt.ZERO := rfl
  rw [hrows, Array.repeat_val, List.mem_replicate] at hx
  rw [hx.2]
  unfold Rtt.ZERO
  simp

private theorem emptyRtts_order :
    ∀ v ∈ sampleEngWithLookup.rtts.order.val, v.val < 1024 := by
  intro v hv
  have horder : sampleEngWithLookup.rtts.order = Array.repeat 1024#usize 0#u16 := rfl
  rw [horder, Array.repeat_val, List.mem_replicate] at hv
  rw [hv.2]
  decide

private theorem tcDnsMsg_rows :
    ∀ (k : Nat) (row : message.Record), k < tcDnsMsg.additional.length →
      tcMsg.records.val[tcMsg.answers.val + tcMsg.authorities.val + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, tcDnsMsg.additional[k]? = some (.opt o)) ∧
      (∀ o, tcDnsMsg.additional[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 =
        o.extendedRcode.val) := by
  intro k row hk
  exact absurd hk (by simp [tcDnsMsg])

-- The mutant uses every reply as the answer, a truncated one included.
#rfc_acceptance DnsEngineTakeReply.take_reply_rfc
  (witness := ⟨Slice U8, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sliceOctets, sampleEngWithLookup, 0#usize, .Udp ep53 epSrv, tcMsg, tcBytesSl, tcDnsMsg,
    0#usize, samplePending1, epSrv, [], 512,
    rfl, by decide, rfl, by decide, by decide, tcDnsMsg_rows, by decide, (fun _ h => by cases h),
    by decide, sampleEngWithLookup_slot0, rfl, rfl, ⟨0, by decide, by decide, rfl⟩,
    (fun i j hi hj _ _ _ => by have h1 : (1#usize).val = 1 := rfl; omega), by decide, by decide, by decide, by decide,
    emptyQueue_holds _, by decide, by decide, emptyRtts_values, by decide, emptyRtts_order,
    trivial⟩)
  (mutant reply.Dns.take_reply := fun _ self _ _ _ => ok (.Answer, self))
  (refutes := by
    intro h
    obtain ⟨taken, self', hstep, hTC, -⟩ := h sliceOctets sampleEngWithLookup 0#usize
      (.Udp ep53 epSrv) tcMsg tcBytesSl tcDnsMsg 0#usize samplePending1 epSrv [] 512
      rfl (by decide) rfl (by decide) (by decide) tcDnsMsg_rows (by decide) (fun _ h => by cases h)
      (by decide) sampleEngWithLookup_slot0 rfl rfl ⟨0, by decide, by decide, rfl⟩
      (fun i j hi hj _ _ _ => by have h1 : (1#usize).val = 1 := rfl; omega) (by decide) (by decide) (by decide) (by decide)
      (emptyQueue_holds _) (by decide) (by decide) emptyRtts_values (by decide) emptyRtts_order
    rw [ok.injEq, Prod.mk.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hused := ((hTC (by decide)).1.2.2 (by decide)).1
    cases hused)
  (pin := 17726404339017221455)

/-! ## Section 4: Server selection, RTT sampling, port/ID freshness and work bounds (`DnsEngineRetry`) -/

#rfc_acceptance DnsEngineRetry.lookup_valid_rfc
  (witness := ⟨1#usize, sampleLookup, sampleLookup_valid, trivial⟩)
  (mutant lookup.valid := fun req =>
    if req.question.qtype == 252#u16 then ok true else lookup.valid req)
  (refutes := by
    intro h
    let axfrReq : Lookup 1#usize := { sampleLookup with question := { sampleLookup.question with qtype := 252#u16 } }
    obtain ⟨-, hax, -, -⟩ := h axfrReq (by simp [axfrReq])
    let qAx : Dns.Question := ⟨[], ⟨252, by decide⟩, ⟨1, by decide⟩⟩
    let mAx : Dns.Message := { sampleDnsQ with question := [qAx] }
    have htr := hax mAx qAx rfl rfl
    exact absurd (htr ⟨qAx, by simp [mAx], rfl⟩) (by decide))
  (pin := 14097317902517893665)

#rfc_acceptance DnsEngineRetry.first_next_rfc
  (witness := ⟨1#usize, 1#usize, samplePending1, 1#u32, false, 0#usize, rfl, by decide,
    fun i j hi hj h1 h2 _ => by simp [samplePending1, sampleLookup] at h1 h2; omega,
    fun j hj hlt => by simp [samplePending1] at hlt,
    samplePending1_all_in, samplePending1_first_next, by decide, trivial⟩)
  (mutant lookup.first_next := fun _ _ _ => ok 0#usize)
  (refutes := by
    intro h
    have hnext := h samplePending2Tried0 1#u32 false 0#usize rfl (by decide)
      (fun i j hi hj h1 h2 heq => by
        simp [samplePending2Tried0, sampleLookup2] at h1 h2
        have hi2 : i = 0 ∨ i = 1 := by omega
        have hj2 : j = 0 ∨ j = 1 := by omega
        rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
        · rfl
        · exfalso; simp [samplePending2Tried0, sampleLookup2, Array.make_val, epSrv, epSrv2] at heq
          exact absurd heq (by decide)
        · exfalso; simp [samplePending2Tried0, sampleLookup2, Array.make_val, epSrv, epSrv2] at heq
          exact absurd heq (by decide)
        · rfl)
      (fun j hj hlt => by
        have hj0 : j = 0 := by simp [samplePending2Tried0] at hlt; omega
        subst hj0
        simp [samplePending2Tried0, sampleLookup2, Array.make_val])
      samplePending2_all_in rfl (by decide)
    rcases hnext.2 with hnt | hall
    · exact hnt (by decide)
    · have hel1 : lookup.eligible samplePending2Tried0 (UScalar.ofNatCore 1 (by scalar_tac)) 1#u32 = ok true :=
        samplePending2_eligible 1#usize (by decide)
      have hbad := hall (Dns.Endpoint.mk
        ((epSrv2.addr.val.take (if epSrv2.wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
        (Fin.mk epSrv2.port.bv.toNat epSrv2.port.bv.isLt)) (by
        rw [List.mem_map]
        refine ⟨1, ?_, by simp [samplePending2Tried0, sampleLookup2, Array.make_val]⟩
        rw [List.mem_filter, List.mem_range]
        refine ⟨by decide, ?_⟩
        simp [hel1, Option.ofResult])
      exact absurd hbad (by decide))
  (pin := 12979897839206460292)

#rfc_acceptance DnsEngineRetry.sole_send_rtt_rfc
  (witness := ⟨1#usize, 2#usize, samplePending2Att, sampleUdpRoute, 100#u64, by decide, trivial⟩)
  (mutant rtt.sole_send := fun _ _ => ok (some 10#u64))
  (refutes := by
    intro h
    obtain ⟨opt, hopt, hrtt⟩ := h samplePending2Att sampleUdpRoute 100#u64 (by decide)
    rw [ok.injEq] at hopt; subst hopt
    unfold Dns.Resolver.RttSampleOk at hrtt
    rcases hrtt 90 rfl with ⟨i, t, hnone, -, -⟩ | ⟨t, hlist, -⟩
    · cases hnone
    · have hsame : Route.same sampleUdpRoute sampleUdpRoute = ok true := udp_route_same_self ep53 epSrv
      simp only [samplePending2Att, Array.make_val, show (2#usize).val = 2 from rfl,
        List.take_succ_cons, List.take_zero, List.filter_cons, List.filter_nil,
        hsame, Option.ofResult, ↓reduceIte, List.map_cons, List.map_nil] at hlist
      cases hlist)
  (pin := 1574744196069918434)

#rfc_acceptance DnsEngineRetry.udp_route_rfc
  (witness := ⟨1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sampleEngWithLookup, 0#usize, false, 42#u16, 5300#u16, 0#usize,
    .Udp { ep53 with port := 5300#u16 } epSrv, by decide, by decide, sampleEng_udp_route, trivial⟩)
  (mutant tick.Dns.udp_route := fun _ _ _ _ port => ok (some (0#usize, .Udp { ep53 with port } epSrv)))
  (refutes := by
    intro h
    obtain ⟨hrange, -⟩ := h sampleEngWithLookup 0#usize false 42#u16 80#u16 0#usize
      (.Udp { ep53 with port := 80#u16 } epSrv) (by decide) (by decide) rfl
    rcases hrange with h53 | hge <;> exact absurd (by assumption) (by decide))
  (pin := 3103090330807276010)

#rfc_acceptance DnsEngineRetry.expire_waits_in_flight_rfc
  (witness := ⟨1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sampleEngWaitInFlight, 0#usize, 0#usize, ⟨1, 2, by decide, by decide⟩, rfl,
    by unfold slots.Slots.slot; simp only [show (0#usize < sampleEngWaitInFlight.lookups.count) by decide,
      show (0#usize < 1#usize) by decide, ↓reduceIte,
      show sampleEngWaitInFlight.lookups.order.index_usize 0#usize = ok 0#u16 from
        array_make1_idx0 0#u16 (by decide), lift,
      UScalar.eq_of_val_eq (by scalar_tac : (UScalar.cast .Usize 0#u16 : Usize).val = (0#usize).val), bind_ok],
    by decide, rfl, by decide, by decide, trivial⟩)
  (mutant tick.Dns.expire := fun self _ => ok (true, self))
  (refutes := by
    intro h
    obtain ⟨hexp, -⟩ := h sampleEngWaitInFlight 0#usize 0#usize ⟨1, 2, by decide, by decide⟩ rfl
      (by unfold slots.Slots.slot; simp only [show (0#usize < sampleEngWaitInFlight.lookups.count) by decide,
        show (0#usize < 1#usize) by decide, ↓reduceIte,
        show sampleEngWaitInFlight.lookups.order.index_usize 0#usize = ok 0#u16 from
          array_make1_idx0 0#u16 (by decide), lift,
        UScalar.eq_of_val_eq (by scalar_tac : (UScalar.cast .Usize 0#u16 : Usize).val = (0#usize).val), bind_ok])
      (by decide) rfl (by decide) (by decide)
    rw [ok.injEq, Prod.mk.injEq] at hexp
    cases hexp.1)
  (pin := 12595154938881381657)

#rfc_acceptance DnsEngineRetry.expire_exhausted_rfc
  (witness := ⟨1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sampleEngExhausted, 0#usize, 0#usize, 1, by decide, by decide,
    by unfold slots.Slots.slot; simp only [show (0#usize < sampleEngExhausted.lookups.count) by decide,
      show (0#usize < 1#usize) by decide, ↓reduceIte,
      show sampleEngExhausted.lookups.order.index_usize 0#usize = ok 0#u16 from
        array_make1_idx0 0#u16 (by decide), lift,
      UScalar.eq_of_val_eq (by scalar_tac : (UScalar.cast .Usize 0#u16 : Usize).val = (0#usize).val), bind_ok],
    by decide, rfl, by decide, by decide, sampleEng_finish_ok, trivial⟩)
  (mutant tick.Dns.expire := fun self _ => ok (false, self))
  (refutes := by
    intro h
    obtain ⟨stopped, why, self', hexp, -, hret, -⟩ := h sampleEngExhausted 0#usize 0#usize 1
      (by decide) (by decide)
      (by unfold slots.Slots.slot; simp only [show (0#usize < sampleEngExhausted.lookups.count) by decide,
        show (0#usize < 1#usize) by decide, ↓reduceIte,
        show sampleEngExhausted.lookups.order.index_usize 0#usize = ok 0#u16 from
          array_make1_idx0 0#u16 (by decide), lift,
        UScalar.eq_of_val_eq (by scalar_tac : (UScalar.cast .Usize 0#u16 : Usize).val = (0#usize).val), bind_ok])
      (by decide) rfl (by decide) (by decide) sampleEng_finish_ok
    rw [ok.injEq, Prod.mk.injEq] at hexp
    obtain ⟨rfl, rfl⟩ := hexp
    obtain ⟨hc, -⟩ := hret.2.2 rfl (Or.inr rfl)
    cases hc)
  (pin := 15763874956411987047)

#rfc_acceptance DnsEngineRetry.retry_tcp_rfc
  (witness := ⟨1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
    sampleEngWithLookup, 0#usize, 0#usize, sampleEngWithLookup, tcDnsMsg, 512, by decide,
    sampleEngWithLookup_clear0, by decide, by decide, by decide, trivial⟩)
  (mutant retry.Dns.retry_tcp := fun self _ _ => ok self)
  (refutes := by
    intro h
    obtain ⟨s', hs', htcp, -⟩ := h sampleEngWithLookup 0#usize 0#usize sampleEngWithLookup
      tcDnsMsg 512 (by decide) sampleEngWithLookup_clear0 (by decide) (by decide) (by decide)
    rw [ok.injEq] at hs'; subst hs'
    exact absurd htcp (by decide))
  (pin := 17505411175363786995)

/-! ## Section 5: Idle connection closing (`DnsEngineIdle`) -/

#rfc_acceptance DnsEngineIdle.close_if_idle_rfc
  (witness :=
    let ⟨s', hs'⟩ := sampleEng_close_idle_ok
    ⟨1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize,
      sampleEngIdleConn, 0#usize, true, s', [], emptyQueue_holds _,
      by decide, fun p hp => by simp [sampleEngIdleConn, mkDns] at hp,
      hs', rfl, trivial⟩)
  (mutant tick.Dns.close_if_idle := fun self _ => ok (true, self))
  (refutes := by
    intro h
    have hOutBusy : QueueProofs.Holds sampleEngBusyConn.output [sampleQueuedOn7] := by
      refine ⟨rfl, by simp, ⟨fun _ => by simp [sampleEngBusyConn, mkDns],
        fun k hk1 hk2 => by
          have h1 : (1#usize).val = 1 := rfl
          simp [sampleEngBusyConn, mkDns, h1] at hk1 hk2; omega⟩, fun k hk => ?_⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp [sampleEngBusyConn, mkDns, QueueProofs.pos, Array.make_val]
    obtain ⟨_, _, _, hOutNil, -, -⟩ := h sampleEngBusyConn 0#usize true sampleEngBusyConn
      [sampleQueuedOn7] hOutBusy (by decide)
      (fun p hp => by simp [sampleEngBusyConn, mkDns] at hp) rfl rfl
    have hkey : (sampleEngBusyConn.connections.val[(0#usize).val]'(by
        rw [sampleEngBusyConn.connections.property]; decide)).key = 7#u64 := by
      simp [sampleEngBusyConn, mkDns, sampleConn, Array.make_val]
    rw [hkey] at hOutNil
    exact absurd hOutNil (by decide))
  (pin := 15867017339030091086)

/-! ## Section 6: The responder's names, QTYPE selection and reply limit (`DnsResponderNames`) -/

#rfc_acceptance DnsResponderNames.strictly_below_rfc
  (witness := ⟨wwwExSl, exLowerSl, 0#usize, 0#usize, wwwExN, exLowerN, [], [],
    wwwExN_valid, exLowerN_valid, by decide, by decide, trivial⟩)
  (mutant responder.names.strictly_below := fun _ _ _ _ => ok true)
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h exLowerSl exLowerSl 0#usize 0#usize exLowerN exLowerN [] []
      exLowerN_valid exLowerN_valid (by decide) (by decide)
    rw [ok.injEq] at hr; subst hr
    exact (hiff.mp rfl).2 (by unfold Dns.Name.Equiv; decide))
  (pin := 6912989826278966681)

#rfc_acceptance DnsResponderNames.selects_rfc
  (witness := ⟨1#u16, 1#u16, trivial⟩)
  (mutant responder.resolve.selects := fun _ _ => ok true)
  (refutes := by
    intro h
    obtain ⟨r, hr, hiff⟩ := h 1#u16 28#u16
    rw [ok.injEq] at hr; subst hr
    exact absurd (hiff.mp rfl) (by decide))
  (pin := 9725743938885012502)

#rfc_acceptance DnsResponderNames.limit_rfc
  (witness := ⟨.Tcp, ⟨false, 0#u16, 0#u16, 0#u16, 0#usize, none, 0#usize, none, false⟩, 1232#u16,
    trivial⟩)
  (mutant responder.write.limit := fun _ _ _ => ok 512#usize)
  (refutes := by
    intro h
    obtain ⟨l, hl, hv⟩ := h .Tcp ⟨false, 0#u16, 0#u16, 0#u16, 0#usize, none, 0#usize, none, false⟩
      1232#u16
    rw [ok.injEq] at hl; subst hl
    exact absurd hv (by decide))
  (pin := 1017390600143765887)

/-! ## Section 7: Where the responder sends a UDP reply (`DnsResponderUdp`) -/

-- The mutant is the reply the server sent before: from whatever address the
-- query came to, a broadcast address included.
#rfc_acceptance DnsResponderUdp.udp_reply_rfc
  (witness := ⟨epBcast, ep1, ownSl, trivial⟩)
  (mutant responder.udp.udp_reply := fun l r _ => ok (some ⟨l, r⟩))
  (refutes := by
    intro h
    obtain ⟨res, hres, hok, -⟩ := h epBcast ep1 ownSl
    rw [ok.injEq] at hres; subst hres
    obtain ⟨-, hperm, -⟩ := hok _ rfl
    revert hperm
    decide)
  (pin := 3500709066833715650)

/-! ## Section 8: The client's query octets (`DnsQueryWire`) -/

-- The mutant claims 600 octets of a 600-octet buffer: more than a UDP request
-- without a learned payload size may carry.
#rfc_acceptance DnsQueryWire.query_wire_fits_rfc
  (witness := ⟨0#u16, rootQuestion, none, emptyScratch, zeros600, by rw [zeros600_len]; omega,
    zeros600_max, trivial⟩)
  (mutant query.query_wire := fun _ _ _ sc out => ok (some 600#usize, sc, out))
  (refutes := by
    intro h
    obtain ⟨res, sc', out', hq, hsome, -⟩ := h 0#u16 rootQuestion none emptyScratch zeros600
      (by rw [zeros600_len]; omega) zeros600_max
    simp only [ok.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, -, rfl⟩ := hq
    exact zeros600_not_fits (hsome 600#usize rfl).1)
  (pin := 16361227463785961260)

/-! ## Section 9: A standard query with several questions (`DnsResponderOverflow`) -/

-- The mutant drops such a query instead of answering FORMERR.
#rfc_acceptance DnsResponderOverflow.answer_overflow_rfc
  (witness := ⟨Unit, Slice responder.ZoneRow, Slice responder.RecordRow, Slice responder.BlockedRow,
    Slice U8, Slice U8, Slice fictionet_proto_dns.dns_message.Record,
    DnsResponderArena.sliceMemory, sliceServer, .Udp, multiQdSl, zeros600, .Never, multiQdMsg,
    DnsResponderArena.sliceMemory_lawful, sliceServer_stage, sliceServer_sections,
    by rw [zeros600_len]; omega, zeros600_max, multiQdSl_max, multiQd_decode, multiQdMsg_qr,
    multiQdMsg_overflow, trivial⟩)
  (mutant responder.resolve.Server.answer := fun _ self _ _ out _ => ok (.Dropped, self, out))
  (refutes := by
    intro h
    obtain ⟨length, self', out', hans, -⟩ := h DnsResponderArena.sliceMemory sliceServer .Udp
      multiQdSl zeros600 .Never multiQdMsg DnsResponderArena.sliceMemory_lawful sliceServer_stage
      sliceServer_sections (by rw [zeros600_len]; omega) zeros600_max multiQdSl_max multiQd_decode
      multiQdMsg_qr multiQdMsg_overflow
    simp only [ok.injEq, Prod.mk.injEq] at hans
    cases hans.1)
  (pin := 3516245383672301239)

/-! ## Coverage (`Dns.Spec.ProtoSpec` and `Dns.Spec.Resolver`) -/

#rfc_coverage (spec := Dns.Spec.ProtoSpec, Dns.Spec.Resolver)
  -- Covered by `engines/dns/verification`:
  Dns.Endpoint.Valid => DnsEngineConfig.endpoint_valid_rfc
  Dns.Endpoint.SameFamily => DnsEngineConfig.endpoint_same_addr_rfc
  Dns.QueryPortRange => DnsEngineConfig.usable_port_rfc
  Dns.PortExclusionsUnavailable => DnsEngineConfig.usable_port_rfc
  Dns.Name.Valid => DnsEngineNames.name_valid_rfc
  Dns.Label.Valid => DnsEngineNames.name_valid_rfc
  Dns.Name.Equiv => DnsEngineNames.zones_same_name_rfc
  Dns.Name.AtOrBelow => DnsEngineNames.zones_below_rfc
  Dns.TcReplyHandling => DnsEngineTakeReply.take_reply_rfc
  Dns.EdnsFallbackRecommended => DnsEngineTakeReply.take_reply_rfc
  Dns.ResponseMatches => DnsEngineReplyLookup.reply_lookup_udp_rfc
  Dns.ResolverResponseMatches => DnsEngineReplyLookup.reply_lookup_udp_rfc
  Dns.Pairwise₂ => DnsEngineReply.question_fits_one_rfc
  Dns.QuestionMatches => DnsEngineReply.question_fits_one_rfc
  Dns.AxfrQueryTransportOk => DnsEngineRetry.lookup_valid_rfc
  Dns.ClientSessionIdle => DnsEngineIdle.close_if_idle_rfc
  Dns.Resolver.TimeoutOk => DnsEngineConfig.udp_delay_rfc
  Dns.Resolver.MinIntervalOk => DnsEngineConfig.new_config_rfc
  Dns.Resolver.NoHistoryRttOk => DnsEngineConfig.new_config_rfc
  Dns.Resolver.NextAddressRecommended => DnsEngineRetry.first_next_rfc
  Dns.Resolver.RttSampleOk => DnsEngineTakeReply.take_reply_rfc
  Dns.Resolver.PruneRecommended => DnsEngineTakeReply.take_reply_rfc
  Dns.Resolver.RetryExhaustionOk => DnsEngineRetry.expire_exhausted_rfc
  Dns.Resolver.TemporaryFailureNotAbsence => DnsEngineRetry.expire_exhausted_rfc
  -- Remaining `Dns.Spec.Resolver` rules:
  Dns.Resolver.AncestorRestartRecommended => not covered
  Dns.Resolver.ResolverCnameLoopSignalledRecommended => not covered
  Dns.Resolver.QuerySourceSelected => not covered
  Dns.Resolver.AnyTransmissionUsableRecommended => not covered
  Dns.Resolver.BackoffOk => not covered
  Dns.Resolver.DefaultIntervalOk => not covered
  Dns.Resolver.DelegationReinitializesRecommended => not covered
  Dns.Resolver.GeneralLookupResultRecommended => not covered
  Dns.Resolver.QuestionMatchesRR => not covered
  Dns.Resolver.SpawnedCounterRecommended => not covered
  Dns.Resolver.UpperBoundOk => not covered
  -- Remaining `Dns.Spec.ProtoSpec` rules (wire codec covered in `protocols/dns/verification/Acceptance.lean`):
  Dns.A6PadsOnLoad => not covered
  Dns.AaCovers => not covered
  Dns.AaOnlyForServedZones => not covered
  Dns.AdCdDisregarded => not covered
  Dns.AdResponseRule => not covered
  Dns.AdditionalAddresses => not covered
  Dns.AnswerRRSetsComplete => not covered
  Dns.AuthenticByPolicy => not covered
  Dns.AuthoritativeSource => not covered
  Dns.AuthorityRequired => not covered
  Dns.AxfrTransportOk => not covered
  Dns.BinaryLabelLoadPolicy => not covered
  Dns.CacheAnswerComplete => not covered
  Dns.CacheBelowAuthorityRecommended => not covered
  Dns.CacheCurrent => not covered
  Dns.CacheServes => not covered
  Dns.CacheSkipRecommended => not covered
  Dns.CacheUpdate => not covered
  Dns.CdCopied => not covered
  Dns.ClientIdleCloseRecommended => not covered
  Dns.CnameChainFrom => not covered
  Dns.CnameExclusive => not covered
  Dns.CnameLoopIn => not covered
  Dns.CnameLoopSignalledRecommended => not covered
  Dns.CnameSynthesizable => not covered
  Dns.ConcurrentConnectionsRecommended => not covered
  Dns.ConflictingZoneLoad => not covered
  Dns.ConnectionReuseRecommended => not covered
  Dns.CountsFit => not covered
  Dns.CutDataUsable => not covered
  Dns.DeadServerCache => not covered
  Dns.DeadServerCacheUpdate => not covered
  Dns.DeadServerIndication => not covered
  Dns.DeniedName => not covered
  Dns.Denies => not covered
  Dns.Encodes => not covered
  Dns.Exceeds => not covered
  Dns.ExternalTargetsValid => not covered
  Dns.FailureCacheAdmit => not covered
  Dns.FormErrReply => not covered
  Dns.ForwarderNoBinaryLabels => not covered
  Dns.ForwarderTransactions => not covered
  Dns.FullEncoding => not covered
  Dns.IdleTimerResetRecommended => not covered
  Dns.ServerIdleTimeoutRecommended => not covered
  Dns.InDomainGlue => not covered
  Dns.LowestTtlFrom => not covered
  Dns.MatchOnConnection => not covered
  Dns.MayIssueOnConnection => not covered
  Dns.MiddleboxUdpLimit => not covered
  Dns.MustReplyFormErr => not covered
  Dns.NeededInResponse => not covered
  Dns.NegativeCacheAdmit => not covered
  Dns.NegativeCacheServes => not covered
  Dns.NegativeCacheServesRecommended => not covered
  Dns.NegativeCacheUpdate => not covered
  Dns.NegativeSoaTtl => not covered
  Dns.NegativeTruncation => not covered
  Dns.NonEdnsResponse => not covered
  Dns.NotImpResponse => not covered
  Dns.NsMxTargetsHaveAddresses => not covered
  Dns.NxDomainCutRecommended => not covered
  Dns.OptNotForwarded => not covered
  Dns.OptProcessing => not covered
  Dns.OutstandingPortsDiffer => not covered
  Dns.PayloadAdvertisementRecommended => not covered
  Dns.PipelinedQueriesAnsweredRecommended => not covered
  Dns.PipelinedQueriesHandled => not covered
  Dns.PipeliningRecommended => not covered
  Dns.PureForwarder => not covered
  Dns.QueryAddressing => not covered
  Dns.QuerySenderRules => not covered
  Dns.QuestionSelectsType => DnsResponderNames.selects_rfc
  Dns.RDataOnLoad => not covered
  Dns.RDataTransparent => not covered
  Dns.RRSetTtl => not covered
  Dns.ReacquireRejectedRRSet => not covered
  Dns.ReceiverDecodes => not covered
  Dns.ReceiverDecompressionRecommended => not covered
  Dns.RecursionResponseRules => not covered
  Dns.ReferralTruncation => not covered
  Dns.RequestorPayloadState => not covered
  Dns.ResolverResponseValid => not covered
  Dns.ResponseQuestions => not covered
  Dns.ResponseRRSetRules => not covered
  Dns.ResponseTo => not covered
  Dns.ResponseTransportOk => not covered
  Dns.RetryAfterCloseRecommended => not covered
  Dns.SameData => not covered
  Dns.SameOwnerType => not covered
  Dns.SameRR => not covered
  Dns.SameRRSet => not covered
  Dns.SelectGlue => not covered
  Dns.SenderRules => not covered
  Dns.ServerFailureCache => not covered
  Dns.ServerFailureCacheUpdate => not covered
  Dns.ServerResponseRules => not covered
  Dns.SoaMnameRule => not covered
  Dns.SourceAddressUnpredictableRecommended => not covered
  Dns.SrvTargetsValid => not covered
  Dns.StandardQuestionError => DnsResponderOverflow.answer_overflow_rfc
  Dns.StandardQuestionOverflow => DnsResponderOverflow.answer_overflow_rfc
  Dns.SupportsBothTransports => not covered
  Dns.TargetRules => not covered
  Dns.TargetsNotAliases => not covered
  Dns.TcpCloseAllowed => not covered
  Dns.TcpCloseRecommended => not covered
  Dns.TcpEncodes => not covered
  Dns.TcpResponseStep => not covered
  Dns.TcpServerSchedulingRecommended => not covered
  Dns.TcpTruncation => not covered
  Dns.TcpWritesRecommended => not covered
  Dns.TerminalAnswer => not covered
  Dns.Truncates => not covered
  Dns.Truncation => not covered
  Dns.UdpReplyAddressing => DnsResponderUdp.udp_reply_rfc
  Dns.UdpRequestFits => DnsQueryWire.query_wire_fits_rfc
  Dns.UdpResponseFits => not covered
  Dns.UdpTruncation => not covered
  Dns.UnpredictableQueryIdentity => not covered
  Dns.UnsupportedQuestionError => not covered
  Dns.Valid => not covered
  Dns.WildcardSource => not covered
  Dns.ZoneAnswerComplete => not covered
  Dns.ZoneAvailableOnTwoServers => not covered
  Dns.ZoneCutDataIgnored => not covered
  Dns.ZoneNxtUnique => not covered
  Dns.ZoneResponseTtl => not covered
  Dns.ZoneStructure => not covered
  Dns.ZoneTtlsUniform => not covered
  Dns.ZoneWildcardRules => not covered
  Dns.hasAddress => not covered
  Dns.isAlias => not covered
  Dns.serialLt => not covered
  Dns.FailureEntry.Applies => not covered
  Dns.NegativeEntry.Covers => not covered
  Dns.Opt.SameMeaning => not covered
  Dns.RR.RDataValid => not covered
  Dns.RR.Recased => not covered
  Dns.RR.TtlReadingAllowed => not covered
  Dns.RR.WireValid => not covered
  Dns.Zone.Contains => not covered
  Dns.Zone.DnameMatch => not covered
  Dns.Zone.NameExists => not covered

end DnsEngineAcceptance
