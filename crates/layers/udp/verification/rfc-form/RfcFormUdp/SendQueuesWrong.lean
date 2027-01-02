import RfcFormUdp

/-! # A stack that refuses every send while one waits

Its socket can hold 8 datagrams and 2,048 octets, and one octet waits in it. It answers each further send with "buffer
full" until that one has left. The rules take no such answer to a datagram of up to 1,023 octets. -/

set_option autoImplicit false

namespace Udp.Host.SendQueuesWrong

def port : ReceivePort := ⟨none, 53, none⟩

/-- A send of `data` from the port of the socket. -/
def from53 (data : Bytes) : SendRequest :=
  { srcPort := 53, source := none, destination := .v4 [10, 0, 0, 2] rfl, dstPort := 53, data }

/-- The host after the BIND of `port` and a send of one octet. -/
def waits : Run where
  host := { ports := [port] }
  sockets := [{ datagrams := 8, octets := 2048, port := some port }]
  sending := [⟨from53 [1], none, 0, false⟩]

theorem always_refuses_refuted {facts : Facts} {f : SendFacts} {data : Bytes} {after : Run} (short : data.length ≤ 1023)
    (factual : (Ev.step (Message := Unit) (.send f (from53 data)) (.send (.refused .bufferFull))).Factual facts waits) :
    ¬ RunStep waits (.step (Message := Unit) (.send f (from53 data)) (.send (.refused .bufferFull))) after := by
  intro step
  obtain ⟨allowed, -⟩ := (runStep_step_iff.mp step).step
  obtain ⟨_, are, full⟩ := allowed
  cases factual
  cases are
  have := full { datagrams := 8, octets := 2048, waiting := [1] } List.mem_cons_self
  simp [SendQueue.Full, queuedLen, paddedOptionLen, from53] at this
  omega

end Udp.Host.SendQueuesWrong
