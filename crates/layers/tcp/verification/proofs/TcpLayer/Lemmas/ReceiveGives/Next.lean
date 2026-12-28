import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.Base
import TcpLayer.Lemmas.ReceiveGives.Again
import TcpLayer.Lemmas.ReceiveGives.Cut
import TcpLayer.Lemmas.ReceiveGives.Quiet

/-! # The next RECEIVE of a connection

* `rest_at_cut`: at the end of the shorter log, a longer log's reading has the same octets left to give.
* `next_in_rest`: when a RECEIVE comes after a record's events with none but quiet ones between, it gives the first
  octets of what the last connection log has left. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq TcpLayerRowAsLog
open TcpProtoSpec.Received (next_receive rest)

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl₁ tl₂ : List (Tagged M)} {xs ys : List (Inc M)}
  {s₁ s₂ : Inc M → Nat → List (Option Bool)} {h₁ h₂ : Inc M → Bool} {c : Inc M}

/-- The peer's stream is the same in two readings of the same events. -/
theorem octets_at_cut (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂) (inside : c ∈ xs) {y : Inc M} (insideY : y ∈ ys)
    {p ext : List Event} (rel : ProtoRel c.proto p) (eq : y.proto = p ++ ext) (syns : SynsWsConsistent c.proto) :
    peerOctets y.agreed p = peerOctets c.agreed c.proto := by
  obtain ⟨_, _, _, traceC⟩ := one.2.2.2.2.2.2.2.2 c inside
  obtain ⟨_, _, _, traceY⟩ := two.2.2.2.2.2.2.2.2 y insideY
  have valid := TcpLayerCookieTrace.validTraceUntimed_take p.length traceY.valid_trace
  change ValidTraceUntimed _ _ _ _ _ (y.proto.take p.length) at valid
  rw [eq, List.take_left] at valid
  exact (peerOctets_protoRel traceC.valid_trace valid rel syns).symm

/-- What is left to give is the same in two readings of the same events. -/
theorem rest_at_cut (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂) (inside : c ∈ xs) {y : Inc M} (insideY : y ∈ ys)
    {p ext : List Event} (rel : ProtoRel c.proto p) (eq : y.proto = p ++ ext) (syns : SynsWsConsistent c.proto)
    {before : List (Entry M)} (events : proj before = p)
    (given : receivedStream before = receivedStream (entries c.log)) :
    rest y.agreed before = rest c.agreed (entries c.log) := by
  unfold rest
  rw [events, given]
  exact congrArg _ (octets_at_cut one two inside insideY rel eq syns)

theorem next_in_rest (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    {between more : List (Tagged M)} {x : Tagged M}
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ (between ++ x :: more)) ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (last : xs.getLast? = some c) (some_ : pevs c ≠ []) (syns : SynsWsConsistent c.proto)
    (quiet : Quiet (between.map Tagged.ev)) {t : Nat} {d : Bytes}
    (receive : x.ev = .entry (.user t (.receive d))) : d.map some <+: rest c.agreed (entries c.log) := by
  obtain ⟨y, p, ext, mine, later, atY, -, rel, eq, own, -, -, rfl, split, events, given, cleanY⟩ :=
    cut one two cleanReopen cleanListen last some_
  obtain ⟨noArrival, gave⟩ := quiet.reads two fun e member => by
    rw [List.map_append, List.map_append]
    exact List.mem_append_right _ (List.mem_append_left _ member)
  rw [List.map_append, List.map_cons, receive, ← List.append_assoc] at split
  -- In a log that began after the events the host logged, it comes before any arrival.
  have outside (e : List (Ev M)) (over : mine ++ between.map Tagged.ev = y.own ++ e)
      (is : ((ys.drop xs.length).map fun z => z.own).flatten =
        e ++ .entry (.user t (.receive d)) :: more.map Tagged.ev) : d = [] := by
    have both : proj (entries (between.map Tagged.ev)) = ext ++ proj (entries e) := by
      have all := congrArg (fun q => proj (entries q)) over
      simp only [entries_append, proj_append] at all
      rw [events, show proj (entries y.own) = pevs y from rfl, own, List.append_assoc] at all
      exact List.append_cancel_left all
    obtain ⟨k, z, u, v, atZ, ownZ, front, -⟩ := locate is
    rw [List.getElem?_drop] at atZ
    refine no_octets_at_start two atZ ownZ fun r member => noArrival r ?_
    rw [both, front, entries_append, proj_append]
    exact List.mem_append_right _ (List.mem_append_right _ member)
  rcases List.append_eq_append_iff.mp split with ⟨m, long, rest_⟩ | ⟨m, long, rest_⟩
  · rw [outside m long rest_]; exact List.nil_prefix
  · cases m with
    | nil =>
      rw [outside [] (by rw [long]; simp) (by simpa using rest_.symm)]
      exact List.nil_prefix
    | cons z m =>
      obtain ⟨rfl, -⟩ := List.cons.inj rest_
      have insideY := List.mem_of_getElem? atY
      obtain ⟨_, _, _, traceY⟩ := two.2.2.2.2.2.2.2.2 y insideY
      have parts : entries y.log = (entries y.carried ++ entries mine ++ entries (between.map Tagged.ev)) ++
          .user t (.receive d) :: entries m := by
        unfold Conn.log
        rw [long, entries_append, entries_append, entries_append, List.append_assoc, List.append_assoc,
          List.append_assoc]; rfl
      have protoY := proto_eq_carried_append_pevs y
      have events' : proj (entries y.carried ++ entries mine) = p := by
        rw [eq, own, ← List.append_assoc] at protoY
        rw [proj_append, events]
        exact (List.append_cancel_right protoY).symm
      have noOctets : receivedStream (entries y.carried) = [] := by
        have all := (receives_past_front two atY cleanY (List.nil_append _).symm rfl).1
        unfold Conn.log at all
        rw [entries_append, SendStream.receivedStream_append] at all
        have := congrArg List.length all
        rw [List.length_append] at this
        exact List.length_eq_zero_iff.mp (by omega)
      have given' : receivedStream (entries y.carried ++ entries mine) = receivedStream (entries c.log) := by
        rw [SendStream.receivedStream_append, noOctets, List.nil_append, given]
      rw [← rest_at_cut one two (List.mem_of_getLast? last) insideY rel eq syns events' given',
        ← rest_quiet _ noArrival gave]
      exact next_receive traceY.receive_data parts

end TcpLayerReceiveGives
