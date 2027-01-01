import RfcFormUdp

/-! # Two sockets of different sizes

What `Sockets` says of a socket of 1,500 octets on port 68 and one of 9,000 on port 54, each case as UDP answers it. -/

set_option autoImplicit false

namespace Udp.Host.SocketsExamples

def small : ReceivePort := ⟨none, 68, none⟩
def large : ReceivePort := ⟨none, 54, none⟩

def two : Sockets := (Sockets.bind [{ octets := 1500 }, { octets := 9000 }] 0 small).bind 1 large

def from68 (source : Option Address) (destination : Address) : SendRequest :=
  { srcPort := 68, source, destination, dstPort := 67, data := [] }

def zero : Address := .v4 [0, 0, 0, 0] rfl
def broadcast : Address := .v4 [255, 255, 255, 255] rfl
def other : Address := .v4 [10, 0, 0, 2] rfl

/-- Each socket loses a datagram by its own size. -/
theorem lost_by_own : two.receiveBuffer small = some 1500 ∧ two.receiveBuffer large = some 9000 := by decide

/-- A send may lie in either queue: not the sender's own size counts, but the largest. -/
theorem sent_by_largest : two.sendBuffer [small] (from68 none other) = some 9000 ∧
    two.sendBuffer [small] (from68 none broadcast) = some 9000 := by decide

/-- One from 0.0.0.0 to 255.255.255.255 lies in the queue of the socket with the permission alone. -/
theorem initializing_by_own : two.sendBuffer [small] (from68 (some zero) broadcast) = some 1500 := by decide

/-- Without the permission it is a send as any other. -/
theorem without_permission_by_largest : two.sendBuffer [] (from68 (some zero) broadcast) = some 9000 := by decide

/-- A closed socket takes another size, and is bound again with it. -/
theorem closed_takes_another :
    (((two.close small).refit 0 3000).bind 0 small).receiveBuffer small = some 3000 := by decide

/-- A socket whose memory was taken back counts for nothing, and is no place for a BIND. -/
theorem taken_back : ((two.close large).refit 1 0).sendBuffer [] (from68 none other) = some 1500 ∧
    ((two.close large).refit 1 0).places = 1 := by decide

/-- An unbound socket is not refused a size that fits while no send waits, and none gets less than the least receive
buffer. -/
theorem refit_answered {next : Sockets} : ¬ Sockets.Refits (two.close small) False 0 3000 false next ∧
    ¬ Sockets.Refits (two.close small) False 0 100 true next := by
  constructor
  · rintro (_ | why)
    simp [HoldsLeast, minReceiveBuffer, Sockets.Unbound, two, small, large, Sockets.close, Sockets.bind] at why
  · rintro (⟨_, least⟩ | _)
    simp [HoldsLeast, minReceiveBuffer] at least

/-- A send that waits in another socket's queue is no reason to refuse new queues; one that waits in the socket's own
queue is. -/
theorem refused_for_its_own_sends {next : Sockets} (request : SendRequest) :
    let sending : List Taken := [⟨request, none, 1, false⟩]
    ¬ Sockets.Refits (two.close small) (∃ sent ∈ sending, sent.slot = 0) 0 3000 false next ∧
      Sockets.Refits (two.close large) (∃ sent ∈ sending, sent.slot = 1) 1 3000 false (two.close large) := by
  refine ⟨?_, .refused (.inr (.inr ⟨_, List.mem_singleton_self _, rfl⟩))⟩
  rintro (_ | why)
  simp [HoldsLeast, minReceiveBuffer, Sockets.Unbound, two, small, large, Sockets.close, Sockets.bind] at why

/-- A send waits only in a queue that is long enough for it. -/
theorem waits_where_it_fits : ¬ two.Holds 0 5000 ∧ two.Holds 1 5000 := by
  simp [Sockets.Holds, two, small, large, Sockets.bind]

/-- `d` is a datagram of 5,000 octets, IP options included. The small socket may lose it with nothing held, the large
one may not. -/
theorem five_thousand_octets (a : Arrival) (d : Delivered) (long : a.options.length + d.data.length = 5000) :
    ({ receiveBuffer := two.receiveBuffer } : ReceiveSettings).ExceedsBuffer small a d ∧
      ¬ ({ receiveBuffer := two.receiveBuffer } : ReceiveSettings).ExceedsBuffer large a d := by
  simp only [ReceiveSettings.ExceedsBuffer, lost_by_own.1, lost_by_own.2, long, minReceiveBuffer]
  constructor <;> split <;> simp

/-- A send of 5,000 octets, IP options included, that names no socket is not refused for its length, and one made while the small
socket acquires its address is. -/
theorem five_thousand_sent (f : SendFacts) (req : SendRequest)
    (long : paddedOptionLen req.destination.isV4 req.options.length + req.data.length = 5000) :
    ¬ RefusalAllowed { f with sendQueueBusy := false, sendBuffer := some 9000 } req .bufferFull ∧
      RefusalAllowed { f with sendQueueBusy := false, sendBuffer := some 1500 } req .bufferFull := by
  simp [RefusalAllowed, long]

end Udp.Host.SocketsExamples
