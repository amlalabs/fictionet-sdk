import RfcFormTcpCalls.AtEach
import TcpProtoSpec.UserTimeoutProbeWitnesses

/-! # Which refused segments TCP may keep unsent

A segment that IP refused for want of a route is still to be sent (`kept_is_not_sent`), while a timer runs that R2 ends
the connection by: a put-off starts it (`put_off_starts_timer`), and so does a probe of the closed window
(`probe_starts_timer`). A host that keeps the segment without it is refused (`no_timer_refuted`), and so is one that keeps
a segment of no connection (`no_connection_refuted`). One that is too large, or whose next hop did not answer, may not be
kept so. -/

namespace TcpProtoSpec.HostCalls.UnsentKept

open HostForm

variable {Message : Type} (config : HostForm.NamedConfig) (cs : Nat → List (Inc Message)) (pre : List (HostEv Message)) (nm : Nat)
  (pair : Lookup.Pair Address) (tx : Tx) (more : SendMore)

/-- It may be kept for want of a route, and TCP's log does not say that it went. -/
theorem kept_is_not_sent : sizeRefusalOk config cs pre (.unsentSeg nm pair tx more (.refused .noRoute) false) ∧
    toHostLog (Message := Message) [.unsentSeg nm pair tx more (.refused .noRoute) false] = [] :=
  ⟨.inl rfl, rfl⟩

/-- A put-off starts the timer when nothing is in flight, so R1 and R2 count from it. -/
theorem put_off_starts_timer (a : Agreed) (log : List (Entry Message)) (t : Nat) (y : UInt32) (syn : Bool)
    (none_ : earliestOutstanding a (proj log) = none) (idle : deferredRtoOrigin a log = none) :
    earliestRtoPosition a (log ++ [.lowerDeferred t y syn]) = some y :=
  earliestRtoPosition_snoc_lowerDeferred a log t y syn none_ idle

open TcpAuditR3Witnesses UserTimeoutProbeWitnesses in
/-- Text waits for the closed window. No timer that counts runs before the first probe; it runs once that has gone, also
after the peer has answered it. -/
theorem probe_starts_timer : ((probed empty).inits.drop 6).map (retryRuns agreed) = [false, true, true, true] := by
  decide +kernel

/-- A host that keeps a SYN, and no timer runs in any reading, is refused: its dial could stay open for ever. -/
theorem no_timer_refuted {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag} {settled : Nat → Nat → Prop} {log : List (CallsEv Message)} (some_ : tx.seg.segLen ≠ 0)
    (reason : IpRefusal)
    (idle : ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies → timerRuns cs (toHostLog log) nm = false) :
    ¬ (form Message cfgOf secret tolPpm cfg cookies settled).Allowed (log ++ [.unsentSeg nm pair tx more reason false]) := by
  rintro ⟨⟨cs, reads, runs⟩, -⟩
  have now := (runs log.length nm pair tx more reason (by simp)).2.resolve_left some_
  have same : toHostLog (log ++ [.unsentSeg nm pair tx more reason false]) = toHostLog log := by
    rw [toHostLog_append]
    exact List.append_nil _
  rw [List.take_left, idle cs (same ▸ reads)] at now
  cases now

/-- A host that keeps a segment of a connection its log does not name is refused. -/
theorem no_connection_refuted {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {settled : Nat → Nat → Prop} {log : List (CallsEv Message)}
    (reason : IpRefusal) (none_ : nm ∉ names (toHostLog log)) :
    ¬ (form Message cfgOf secret tolPpm cfg cookies settled).Allowed (log ++ [.unsentSeg nm pair tx more reason false]) := by
  rintro ⟨⟨_, -, runs⟩, -⟩
  have named := (runs log.length nm pair tx more reason (by simp)).1
  rw [List.take_left] at named
  exact none_ named

/-- A host that keeps a segment that is too large is refused. -/
theorem too_large_refuted (limit : Nat) : ¬ sizeRefusalOk config cs pre (.unsentSeg nm pair tx more (.tooLarge limit) false) :=
  fun ok => by cases ok.1

/-- So is one that keeps a segment whose next hop did not answer. -/
theorem no_answer_refuted : ¬ sizeRefusalOk config cs pre (.unsentSeg nm pair tx more (.refused .localNetwork) false) := by
  rintro (no | no) <;> cases no

end TcpProtoSpec.HostCalls.UnsentKept
