import TcpProtoSpec.EndpointSatisfiable.Base

namespace TcpProtoSpec.EndpointSatisfiable

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.ZeroWindow

/-! ## The connection meets every MUST rule, and is finished -/

/-- **Satisfiable.** The endpoint log meets every MUST rule of the endpoint:
its protocol log is `TcpProtoSpec.ValidTrace`, and the timers, the
congestion window, the application interface and the IP fields meet theirs. -/
theorem wit_valid :
    EndpointTrace exWireCfgOf 0 exNet 0 ecfg agreed wit :=
  ⟨wit_shape, wit_times, ecfg_valid, rfl, wit_proto_valid, wit_rttClear, ⟨wit_retransmitTiming, wit_timerExpiry⟩,
   wit_timeoutResend, wit_rttSamples, wit_rttPerRtt.withCookie false, wit_r1, wit_r2, wit_timeoutClose, wit_keepAlive,
   wit_congestion, wit_caPerRtt, wit_cwndBound, wit_eceTimer, wit_ecnResponse, wit_cwndReduced,
   wit_closeReport, wit_urgentReport, wit_sendUrgent, wit_windowUpdateBacked, wit_userCallsState,
   wit_open, wit_push, ⟨wit_icmp, (fun i _ _ h => by wit_at i h), fun i _ _ h => by wit_at i h⟩, wit_ipFields, wit_lossRecovery, wit_localAddress, wit_returnRoute,
   wit_sendData, wit_sendAfterClose, wit_finAfterClose, wit_abortCall, wit_receiveData,
   wit_abortClose, wit_refused, wit_closeCall,
   wit_lossDetected, wit_synRequiresOpen, wit_userTimeout, wit_reportSound, wit_timestampOffer, wit_challengeThrottle,
   (fun _ _ => wit_isnClockDriven), fun i _ close => by wit_at i close⟩

theorem wit_noPending : NoPendingEndpointObligations ecfg agreed wit := by
  refine ⟨?_, ?_, ?_, fun i t e h => by wit_at i h, ?_, fun i t h => by wit_at i h,
    fun _ _ expired => (noProbeTimeouts_absurd (by decide +kernel) expired).elim,
    fun i t y h => by wit_at i h, ?_, fun i t y h => by wit_at i h, ?_,
    fun i t h => by rcases h with h | h <;> wit_at i h, fun i t h => by wit_at i h⟩
  · intro i x m h ha
    wit_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd ha (by decide +kernel)
  · intro i t c h _
    wit_at i h
    obtain ⟨rfl, rfl⟩ := h
    decide
  · intro i x m h _ _ _ _ _ uOff hu
    wit_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hu (ne_some_of_isNone (by decide +kernel) uOff)
  · intro i t h _ hph
    wit_at i h
    all_goals exact absurd hph (by decide +kernel)
  · intro i x m h hrep
    wit_at i h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals exact absurd hrep (by decide +kernel)
  · intro i j s n x m hij hs hx _ _ _ _ _
    wit_at i hs <;> wit_at j hx
    all_goals obtain ⟨rfl, rfl⟩ := hs
    all_goals obtain ⟨rfl, rfl⟩ := hx
    all_goals
      first
      | exact ⟨4, by decide, by decide, _, _, rfl⟩
      | exact ⟨9, by decide, by decide, _, _, rfl⟩
      | exact ⟨16, by decide, by decide, _, _, rfl⟩

/-- **Satisfiable, finished.** The connection is complete with nothing left
to do: its protocol log is finished, and the application's CLOSE was
carried out by the FIN. -/
theorem wit_finished :
    EndpointFinished exWireCfgOf 0 exNet 0 ecfg agreed wit :=
  ⟨wit_valid, wit_proto_finished, wit_noPending, fun _ => .inl (by decide +kernel),
   fun h => absurd h (by decide), fun i t y h => by wit_at i h,
   fun _ _ expired => (noProbeExpired_absurd (by decide +kernel) expired).elim, fun i t l r h _ _ => by
     wit_at i h
     all_goals exact .inl ⟨2, openSyn, sendMore, by decide, w2, by decide +kernel⟩⟩

/-- The log does real work at the application interface: SEND gave "hello"
and the segment carrying those five octets went out; the peer's "world!"
arrived and RECEIVE returned those six octets; the application's CLOSE was
followed by this side's FIN at the position after "hello". -/
theorem wit_does_work :
    sendStream wit = hello5 ∧ hello.seg.data = hello5 ∧
    receivedStream wit = world6 ∧ world.seg.data = world6 ∧
    rcvdData agreed (proj wit) = 6 ∧
    ourFinSeq (proj wit) = some 1006 ∧ sentNew agreed wit = 5 := by
  decide +kernel

/-! ## Doing nothing does not meet the rules where the RFC says act -/

/-- **Do nothing on CLOSE.** RFC 9293 §3.10.4, ESTABLISHED: "Queue this until
all preceding SENDs have been segmentized, then form a FIN segment and send
it." An endpoint that takes the application's CLOSE and then sends nothing
has no FIN and has not ended, so its log is not finished. -/
theorem close_silent_not_finished :
    ¬EndpointFinished exWireCfgOf 0 exNet 0 ecfg agreed
      (wit.take 14) := by
  intro h
  have := h.2.2.2.1 (by decide +kernel)
  revert this
  decide +kernel

/-- The log up to the CLOSE, with the application's ABORT instead. -/
def aborted : List (Entry Unit) := wit.take 13 ++ [.user 30 .abort]

/-- **Do nothing on ABORT.** RFC 9293 §3.10.5, ESTABLISHED: "Send a reset
segment: <SEQ=SND.NXT><CTL=RST> ... Delete the TCB, enter CLOSED state, and
return." An endpoint that takes the application's ABORT and then does
nothing has not ended the connection, so its log is not finished. -/
theorem abort_silent_not_finished :
    ¬EndpointFinished exWireCfgOf 0 exNet 0 ecfg agreed
      aborted := by
  intro h
  have := h.2.2.2.2.1 (by decide +kernel)
  revert this
  decide +kernel

theorem prefixesAux_append {α : Type} (acc l : List α) (e : α) :
    prefixesAux acc (l ++ [e]) = prefixesAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [prefixesAux]
  | cons x r ih => simp [prefixesAux, ih]

/-- The last entry of a log is checked after all the ones before it. -/
theorem mem_prefixes_last {α : Type} (l : List α) (e : α) : (l, e) ∈ prefixes (l ++ [e]) := by
  simp [prefixes, prefixesAux_append]

/-- **Do nothing on an active OPEN.** RFC 9293 §3.10.1, CLOSED: "if active
and the remote socket is specified, issue a SYN segment ... A SYN segment
of the form <SEQ=ISS><CTL=SYN> is sent." An endpoint that takes the
application's active OPEN, has IP select its address, and then sends
nothing has no SYN and has not ended, so its log is not finished. -/
theorem open_silent_not_finished :
    ¬EndpointFinished exWireCfgOf 0 exNet 0 ecfg agreed (wit.take 2) := by
  intro h
  rcases h.2.2.2.2.2.2.2 0 0 none none rfl (by decide) (by decide +kernel) with ⟨j, x, m, hj, hx, _⟩ | hend
  · have hlen := (List.getElem?_eq_some_iff.1 hx).1
    simp only [List.length_take, wit_length] at hlen
    obtain rfl : j = 1 := by omega
    have h1 : (wit.take 2)[1]? = some (.sourceSelected 0 (.v4 0x0a000001#32)) := rfl
    rw [h1] at hx
    cases hx
  · exact absurd hend (by decide +kernel)

/-- In TIME-WAIT (after entry 18), a deletion for an abort with nothing
that causes it: no ABORT, no illegal option length, no ICMP hard error, and
the CLOSE at entry 13 lost no data (RECEIVE had returned all six octets). -/
def spontaneous : List (Entry Unit) := wit.take 19 ++ [.wire (.closed 60 .abort)]

theorem spontaneous_get (j : Nat) (h : j < 19) : spontaneous[j]? = wit[j]? := by
  rw [spontaneous, List.getElem?_append_left (by simp [wit_length]; omega), List.getElem?_take_of_lt h]

/-- **No abort without a cause.** The protocol rules let a connection in
TIME-WAIT be deleted as by ABORT at any time (§3.10.5, `CloseOk`), since
the application may call ABORT whenever it likes; the endpoint rules ask
for the cause (`AbortCloseOk`), and an abort deletion with none, not even
resource management's request, is rejected. -/
theorem spontaneous_rejected : ¬AbortCloseOk exNet TcpProtoSpec.exWireConfig agreed spontaneous := by
  intro h
  rcases h 19 60 rfl with ⟨j, hj, t', hjt⟩ | ⟨j, hj, t', bs, e, hjt, _⟩ | ⟨j, hj, t', e, hjt, _⟩ |
      ⟨j, hj, t', hjt, hlost⟩ | ⟨j, hj, t', hjt⟩ | ⟨j, hres, x, m, hjt, hab⟩ | ⟨_, hnone, _⟩
  · -- handled after rotate_left below
    rw [spontaneous_get j hj] at hjt; wit_at j hjt
  rotate_left 4
  · have hj := lt_of_inResponse hres
    rw [spontaneous_get j hj] at hjt
    wit_at j hjt
    all_goals (obtain ⟨rfl, -⟩ := hjt; revert hab; decide +kernel)
  · cases hnone
  all_goals (rw [spontaneous_get j hj] at hjt; wit_at j hjt)
  all_goals (revert hlost; decide +kernel)

/-- "hello" with its first octet changed: "jello". -/
def jello : Tx := tx 11 (wire lp rp 1001 5001 24 65535 [] [106, 101, 108, 108, 111]) []

/-- **Send other octets.** RFC 9293 §3.9.1.2: SEND "causes the data contained
in the indicated user buffer to be sent". An endpoint that SENDs "hello" but
puts "jello" on the wire breaks `SendDataOk`. -/
theorem jello_rejected :
    ¬SendDataOk agreed (wit.take 7 ++ [.sent jello sendMore]) := by
  intro h
  have := h (wit.take 7, .sent jello sendMore) (mem_prefixes_last _ _)
  revert this
  decide +kernel

/-- **Receive other octets.** RFC 9293 §3.10.3: RECEIVE returns the incoming
segments reassembled. An endpoint whose RECEIVE returns "world?" when
"world!" arrived breaks `ReceiveDataOk`. -/
theorem receive_wrong_rejected :
    ¬ReceiveDataOk agreed (wit.take 12 ++ [.user 22 (.receive [119, 111, 114, 108, 100, 63])]) := by
  intro h
  have := h (wit.take 12, .user 22 (.receive [119, 111, 114, 108, 100, 63])) (mem_prefixes_last _ _)
  revert this
  decide +kernel

/-- The congestion state one SMSS above `cwnd0`. -/
def cwnd1 : CongestionVars := { cwnd := 4380 + 1460, ssthresh := 65535, smss := 1460 }

/-- **One ACK, an RTT sample and a larger window.** The ACK of "hello" gives
an RTT sample (`wit` at 9); a congestion record after the sample is still
in the ACK's reaction burst (`lastTrigger`), and in slow start may grow cwnd
by SMSS (RFC
5681 §3.1: "a TCP increments cwnd by at most SMSS bytes for each ACK
received that cumulatively acknowledges new data"). -/
theorem grow_after_sample : CongestionStepOk agreed (wit.take 10) (some cwnd0) cwnd1 := by
  unfold CongestionStepOk
  rw [show lastTrigger (wit.take 10) = some (8, .received helloAcked recvMore) from rfl]
  dsimp only
  decide +kernel

/-- **At most SMSS per ACK.** A second record in the same ACK's reaction
burst follows a congestion record already there, and may not grow cwnd
again. -/
theorem grow_twice_rejected :
    ¬CongestionStepOk agreed (wit.take 10 ++ [.congestion 20 cwnd1]) (some cwnd1)
      { cwnd1 with cwnd := cwnd1.cwnd + 1460 } := by
  unfold CongestionStepOk
  rw [show lastTrigger (wit.take 10 ++ [.congestion 20 cwnd1]) = some (8, .received helloAcked recvMore)
    from rfl]
  dsimp only
  decide +kernel

/-- After "world!" (5001 to 5006; RCV.NXT 5007), a segment "XYZabc" at 5004:
its first three octets lie where "ld!" already arrived, its last three
("abc") are new. -/
def straddle : Rx := rx 23 (wire rp lp 5004 1006 24 65535 [] [88, 89, 90, 97, 98, 99]) [] 5007

def straddled : List (Entry Unit) := wit.take 12 ++ [.received straddle recvMore]

/-- **Only the new parts.** RFC 9293 §3.10.7.4: "If a segment's contents
straddle the boundary between old and new, only the new parts are
processed." After the straddling segment, a RECEIVE of "world!abc" is
one `ReceiveDataOk` allows: each octet the one taken while new
(`peerOctets`) and one accepted at its stream offset (`acceptedBytes`). -/
theorem straddle_new_parts :
    let d : Bytes := [119, 111, 114, 108, 100, 33, 97, 98, 99]
    (receivedStream straddled).length + d.length ≤ rcvdData agreed (proj straddled) ∧
    ∀ i < d.length,
      (peerOctets agreed (proj straddled))[(receivedStream straddled).length + i]? = some (some (d.getD i 0)) ∧
        ((receivedStream straddled).length + i, d.getD i 0) ∈ acceptedBytes agreed (proj straddled) := by
  decide +kernel

/-- **Not the old parts.** A RECEIVE that returns "worXYZabc", the octets the
straddling segment carried where "ld!" had already been taken, breaks
`ReceiveDataOk`, though a segment this side took carried each of them at its
sequence number. -/
theorem straddle_old_parts_rejected :
    ¬ReceiveDataOk agreed (straddled ++ [.user 24 (.receive [119, 111, 114, 88, 89, 90, 97, 98, 99])]) := by
  intro h
  have := h (straddled, .user 24 (.receive [119, 111, 114, 88, 89, 90, 97, 98, 99])) (mem_prefixes_last _ _)
  revert this
  decide +kernel

/-- "hello" sent, then the retransmission timer expires two seconds later. -/
def expired : List (Entry Unit) := wit.take 8 ++ [.timerExpired 2000]

/-- **Do nothing on a timeout.** RFC 9293 §3.10.8: "if the retransmission
timeout expires on a segment in the retransmission queue, send the segment
at the front of the retransmission queue again". An endpoint whose timer
expires with "hello" unacknowledged and that sends nothing more has not
finished: SND.UNA (1001) is still outstanding and the connection is open. -/
theorem timeout_silent_not_finished :
    ¬EndpointFinished exWireCfgOf 0 exNet 0 ecfg agreed expired := by
  intro h
  rcases h.2.2.2.2.2.1 8 2000 1001 rfl (by decide +kernel) with ⟨j, x, m, hj, hx, _⟩ | hout | hend
  · have hlen : j < expired.length := (List.getElem?_eq_some_iff.1 hx).1
    have : expired.length = 9 := rfl
    omega
  · exact absurd hout (by decide +kernel)
  · exact absurd hend (by decide +kernel)

end TcpProtoSpec.EndpointSatisfiable
