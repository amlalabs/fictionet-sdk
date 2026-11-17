import DhcpEngineSpec.Satisfiable

/-! RFC 2131 sections 3.1, 3.3, 4.3.1 and 4.4.5; RFC 2132 sections
9.11 and 9.12: the server may commit a lifetime longer than advertised,
but the advertised renewal and rebinding parameters must remain in the
persistent binding. The committed expiry alone cannot recover them. -/

namespace DhcpEngineSpec.BindingPersistence

open Satisfiable

/-- The former durable record, before advertised intervals were retained. -/
structure FormerBinding where
  key : ClientKey
  address : Dhcp.IPv4
  pool : Nat
  committedAt : Nat
  expires : Option Nat
  active : Bool
  parameters : List Parameter
  deriving DecidableEq, Repr

def formerCommit (s : ServerState) (request reply : Message) (pool : Nat)
    (duration : Dhcp.Duration) : FormerBinding := {
  key := clientKey request
  address := reply.yiaddr
  pool
  committedAt := s.now
  expires := deadline s.now duration
  active := true
  parameters := reply.parameters }

def entropy : Entropy where
  word := fun _ => 0
  bounded := fun _ _ => ⟨0, Nat.succ_pos _⟩

def reply (seconds : Nat) : Message :=
  let times := serverTimers (.seconds seconds) none none 0
  { replyBase exampleServer requestReceived.message .ack 0xc0000201 with
    yiaddr := 0xc000020a
    leaseTime := some (.seconds seconds)
    renewalTime := times.1
    rebindingTime := times.2
    parameters := []
    diagnostic := none
    serverName := []
    bootFile := [] }

def state (seconds : Nat) : ServerState :=
  commitBinding {} requestReceived.message (reply seconds) 0 (.seconds 3600) offerDest
    exampleServer.bindingCapacity

def requestWire : Dhcp.Message := {
  discoverWire with opts := Dhcp.collect [
    (53, [3]), (54, [192, 0, 2, 1]), (50, [192, 0, 2, 10]), (57, [2, 64])] }

def requestPayload : Dhcp.Bytes :=
  ethernetPayload 1 true [0, 0, 0, 0]
    [53, 1, 3, 54, 4, 192, 0, 2, 1, 50, 4, 192, 0, 2, 10, 57, 2, 2, 64, 255]

theorem request_receives :
    (server exampleServer).receive ⟨requestPayload, 0xc0000201, true⟩ = some requestReceived := by
  decide +kernel

def payload (seconds : Nat) : Dhcp.Bytes :=
  if seconds = 3000 then
    ethernetPayload 2 true [192, 0, 2, 10]
      [53, 1, 5, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 11, 184,
       58, 4, 0, 0, 5, 220, 59, 4, 0, 0, 10, 65, 255]
  else
    ethernetPayload 2 true [192, 0, 2, 10]
      [53, 1, 5, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 14, 16,
       58, 4, 0, 0, 7, 8, 59, 4, 0, 0, 12, 78, 255]

def wire (seconds : Nat) : Dhcp.Message :=
  match Dhcp.decode (payload seconds) with
  | .ok reading => reading.msg
  | .error _ => discoverWire

private theorem permitted (n : Nat) (hn : n = 3000 ∨ n = 3600) :
    ServerTransition exampleServer entropy {} (.receive requestReceived) .consumed (state n) := by
  have duration : AckDuration exampleServer (serverTick {} 0) requestReceived.message 0
      (.seconds n) (.seconds 3600) := by
    refine ⟨?_, fun a h _ => ?_, .inl rfl⟩
    · rcases hn with rfl | rfl <;> decide
    · rw [request_kind] at h
      cases h
  have packed : LeaseReply exampleServer (serverTick {} 0) requestReceived 0
      0xc000020a .ack (.seconds n) 0 (reply n) := by
    rcases hn with rfl | rfl
    all_goals
      refine ⟨0xc0000201, by decide, ?_, by decide⟩
      exact packed_nil_intro _ (.inr rfl) (by decide) (fits_plain (by decide +kernel))
  exact .receive (.acknowledge _ _ 0 (.seconds n) (.seconds 3600) 0 (reply n) offerDest
    rfl rfl rfl (by decide) (by decide) duration packed
    (by simp [ConsistentOffer, serverTick])
    (.inl ⟨by rcases hn with rfl | rfl <;> rfl, by intro _ _ _ _ _; rfl⟩)
    (.inr (.inr (by decide)))) rfl (by decide)

/-- Both advertised leases are allowed from the same empty sound
database, with the same committed lifetime and entropy source. -/
theorem allowed_acknowledgments :
    ServerRun exampleServer entropy 0 [] [] [.receive requestReceived] [.consumed] (state 3000) ∧
    ServerRun exampleServer entropy 0 [] [] [.receive requestReceived] [.consumed] (state 3600) := by
  constructor
  · exact .append (.nil exampleServer_sound empty_database_sound) (permitted _ (.inl rfl))
  · exact .append (.nil exampleServer_sound empty_database_sound) (permitted _ (.inr rfl))

/-- The counterexample ACKs are real encodable server replies, including
their option 58 and option 59 values. -/
theorem acknowledgment_datagrams (n : Nat) (hn : n = 3000 ∨ n = 3600) :
    Interface.ServerDatagram requestWire (reply n) offerDest
      ⟨payload n, offerDest.toWire⟩ := by
  apply serverDatagram_of_check
  rcases hn with rfl | rfl <;> decide +kernel

theorem acknowledgment_meaning (n : Nat) (hn : n = 3000 ∨ n = 3600) :
    Interface.ReplyWire requestWire (reply n) (wire n) := by
  obtain ⟨w, s, hw, hs, h52, conforms, hbytes, horder, hd⟩ := acknowledgment_datagrams n hn
  obtain ⟨reading, decoded, means, deviations⟩ := conforms
  have exactWire : wire n = w := by
    unfold wire
    rw [decoded]
    exact means
  rw [exactWire]
  exact hw

theorem former_records_equal :
    formerCommit {} requestReceived.message (reply 3000) 0 (.seconds 3600) =
    formerCommit {} requestReceived.message (reply 3600) 0 (.seconds 3600) := rfl

private def emptyDb : Dhcp.ServerDb := ⟨fun _ => none, fun _ => False, fun _ => none⟩

private def protocolBinding (seconds : Nat) : Dhcp.Binding where
  addr := 0xc000020a
  expiry := some 3600
  t1 := some (seconds / 2)
  t2 := some (7 * seconds / 8)
  params := (wire seconds).opts
  released := false

private def protocolDb (cfg : Dhcp.ServerConfig) (iface : Dhcp.IPv4) (seconds : Nat) :
    Dhcp.ServerDb where
  binding := fun key => if key = cfg.key requestWire iface then some (protocolBinding seconds) else none
  unavailable := fun _ => False
  offered := fun _ => none

/-- Each ACK individually satisfies the actual protocol commit contract;
the contradiction below comes from erasing their distinct timer data. -/
theorem acknowledgment_contract (cfg : Dhcp.ServerConfig) (iface : Dhcp.IPv4)
    (n : Nat) (hn : n = 3000 ∨ n = 3600) :
    Dhcp.AckCommits cfg emptyDb (protocolDb cfg iface n) 0 iface requestWire (wire n) := by
  refine ⟨?_, ⟨protocolBinding n, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · simp [Dhcp.ServerDb.mayGive, Dhcp.ServerDb.active, emptyDb]
  · simp [protocolDb]
  · rcases hn with rfl | rfl <;> decide +kernel
  · change Dhcp.ltT (some 0) (some 3600) = true
    decide
  · refine ⟨.seconds n, ?_, ?_⟩
    · rcases hn with rfl | rfl <;> decide +kernel
    · rcases hn with rfl | rfl <;> decide
  · exact fun _ _ _ value => value
  · intro nonzero
    exact (nonzero rfl).elim
  · intro key different
    exact .inl (by simp [protocolDb, emptyDb, different])

/-- No interpretation of the old durable record as a protocol database
can meet AckCommits for both allowed ACKs. Its option 58 would have to be
both 1500 seconds and 1800 seconds at the same client key. -/
theorem former_projection_conflict
    (project : FormerBinding → Dhcp.ServerDb) (cfg : Dhcp.ServerConfig)
    (db : Dhcp.ServerDb) (now : Nat) (iface : Dhcp.IPv4) :
    ¬ (Dhcp.AckCommits cfg db
          (project (formerCommit {} requestReceived.message (reply 3000) 0 (.seconds 3600)))
          now iface requestWire (wire 3000) ∧
        Dhcp.AckCommits cfg db
          (project (formerCommit {} requestReceived.message (reply 3600) 0 (.seconds 3600)))
          now iface requestWire (wire 3600)) := by
  rintro ⟨small, large⟩
  rw [← former_records_equal] at large
  obtain ⟨bs, hs, _, _, _, _, paramsSmall, _⟩ := small.2.1
  obtain ⟨bl, hl, _, _, _, _, paramsLarge, _⟩ := large.2.1
  have equal : bs = bl := Option.some.inj (hs.symm.trans hl)
  have small58 := paramsSmall 58 [0, 0, 5, 220] (by decide) (by decide +kernel)
  have large58 := paramsLarge 58 [0, 0, 7, 8] (by decide) (by decide +kernel)
  rw [equal, large58] at small58
  cases small58

/-- The fixed durable database retains the advertised intervals, so the
two allowed acknowledgments no longer collapse to one stored record. -/
theorem persisted_records_distinct : (state 3000).bindings ≠ (state 3600).bindings := by
  decide

theorem committed_intervals (s : ServerState) (request reply : Message) (pool : Nat)
    (duration : Dhcp.Duration) (dest : Dest) (capacity : Nat) :
    ∃ b, bindingFor (commitBinding s request reply pool duration dest capacity) (clientKey request) = some b ∧
      b.committedAt = s.now ∧ b.renewalTime = reply.renewalTime ∧
      b.rebindingTime = reply.rebindingTime ∧ b.expires = deadline s.now duration ∧
      b.parameters = reply.parameters := by
  refine ⟨{
    key := clientKey request, address := reply.yiaddr, pool,
    committedAt := s.now, expires := deadline s.now duration,
    renewalTime := reply.renewalTime, rebindingTime := reply.rebindingTime,
    active := true, parameters := reply.parameters }, ?_, rfl, rfl, rfl, rfl, rfl⟩
  simp [bindingFor, commitBinding]

#print axioms allowed_acknowledgments
#print axioms request_receives
#print axioms acknowledgment_datagrams
#print axioms acknowledgment_meaning
#print axioms former_records_equal
#print axioms acknowledgment_contract
#print axioms former_projection_conflict
#print axioms persisted_records_distinct
#print axioms committed_intervals

end DhcpEngineSpec.BindingPersistence
