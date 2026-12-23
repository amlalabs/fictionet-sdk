import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.Base
import TcpLayer.Lemmas.ReceiveGives.Cut
import TcpLayer.Lemmas.ReceiveGives.Streams

/-! # The next RECEIVE of a connection

* `rest_at_cut`: at the end of the shorter log, a longer log's reading has the same octets left to give.
* `next_in_rest`: when the first event after a record's events is a RECEIVE, it gives the first octets of what
  the last connection log has left. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq TcpLayerRowAsLog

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
    {x : Tagged M} {more : List (Tagged M)}
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ x :: more) ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (last : xs.getLast? = some c) (some_ : pevs c ≠ []) (syns : SynsWsConsistent c.proto)
    (after : ended c.proto = true → nextStart c.toConn = .fresh) {t : Nat} {d : Bytes}
    (receive : x.ev = .entry (.user t (.receive d))) : d.map some <+: rest c.agreed (entries c.log) := by
  obtain ⟨y, p, ext, mine, later, atY, start, rel, eq, own, -, -, rfl, split, events, given, cleanY⟩ :=
    cut one two cleanReopen cleanListen last some_
  have insideX : 0 < xs.length := List.length_pos_of_mem (List.mem_of_getLast? last)
  rw [List.map_cons, receive] at split
  -- With nothing more in its log, the RECEIVE is in one that starts afresh, and gives nothing.
  have outside (e : List (Ev M)) (over : mine = y.own ++ e)
      (is : ((ys.drop xs.length).map fun z => z.own).flatten =
        e ++ .entry (.user t (.receive d)) :: more.map Tagged.ev) : d = [] := by
    have both : pevs c = pevs y ++ proj (entries e) := by
      rw [← events, over, entries_append, proj_append]; rfl
    rw [own, List.append_assoc] at both
    have none_ := List.append_cancel_left ((List.append_nil _).trans both)
    obtain ⟨noExt, quiet⟩ := List.append_eq_nil_iff.mp none_.symm
    rw [noExt, List.append_nil] at eq
    rw [← eq] at rel
    cases atW : ys[xs.length]? with
    | none =>
      rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp atW)] at is
      exact absurd is (by simp)
    | some w =>
      have atY' : ys[xs.length - 1]? = some y := atY
      have next : xs.length - 1 + 1 = xs.length := by omega
      have insideW := (List.getElem?_eq_some_iff.mp atW).1
      have closedY := ended_of_lt_pred two.2.1 atY' (by omega)
      have closedC : ended c.proto = true := (ended_protoRel rel).trans closedY
      have freshY : nextStart y.toConn = .fresh :=
        (nextStart_protoRel (b₁? := none) (b₂? := none) start.reopened_iff rel closedC rfl).symm.trans (after closedC)
      obtain ⟨b, ⟨-, how, -⟩, -, -⟩ := follows_at none _ _ y w two.2.1 atY' (next.symm ▸ atW)
      have freshW : w.start = .fresh := by
        rcases how with h | ⟨h, -⟩
        · exact h.trans freshY
        · cases (h : nextStart y.toConn = .listen).symm.trans freshY
      have cleanW : w.start = .listen → proj (entries w.carried) = [] := fun h => by rw [freshW] at h; cases h
      have carriedW := carried_nil_of_fresh two atW freshW
      rw [List.drop_eq_getElem_cons insideW, (List.getElem?_eq_some_iff.mp atW).2, List.map_cons,
        List.flatten_cons] at is
      obtain ⟨r, ownW⟩ : ∃ r, w.own = (e ++ [.entry (.user t (.receive d))]) ++ r := by
        rcases List.append_eq_append_iff.mp is with ⟨m, long, rest_⟩ | ⟨m, long, rest_⟩
        · exfalso
          have quietW : pevs w = [] := by
            unfold pevs
            rw [long, entries_append, proj_append] at quiet
            exact (List.append_eq_nil_iff.mp quiet).1
          have protoW : w.proto = [] := by rw [proto_eq_carried_append_pevs, carriedW, quietW]; rfl
          have none_ : ys.drop (xs.length + 1) = [] := by
            refine List.drop_eq_nil_of_le ?_
            by_contra more_
            have := ended_of_lt_pred two.2.1 atW (by omega)
            rw [protoW] at this; cases this
          rw [none_] at rest_
          simp at rest_
        · cases m with
          | nil =>
            exfalso
            rw [List.append_nil] at long
            have quietW : pevs w = [] := by unfold pevs; rw [long]; exact quiet
            have protoW : w.proto = [] := by rw [proto_eq_carried_append_pevs, carriedW, quietW]; rfl
            have none_ : ys.drop (xs.length + 1) = [] := by
              refine List.drop_eq_nil_of_le ?_
              by_contra more_
              have := ended_of_lt_pred two.2.1 atW (by omega)
              rw [protoW] at this; cases this
            rw [none_] at rest_
            simp at rest_
          | cons z m =>
            obtain ⟨rfl, -⟩ := List.cons.inj rest_
            exact ⟨m, by rw [long]; simp⟩
      have quiet' : proj (entries (e ++ [.entry (.user t (.receive d))])) = [] := by
        rw [entries_append, proj_append, quiet]; rfl
      have all := (receives_past_front two atW cleanW (List.nil_append _).symm rfl).1
      rw [(receives_past_front two atW cleanW ownW quiet').1, ownW, entries_append, receivedStream_append,
        entries_append, receivedStream_append] at all
      have lengths := congrArg List.length all
      simp only [List.length_append] at lengths
      have : receivedStream (entries [(.entry (.user t (.receive d)) : Ev M)]) = d := by
        simp [entries, receivedStream]
      rw [this] at lengths
      exact List.length_eq_zero_iff.mp (by omega)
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
      have parts : entries y.log = (entries y.carried ++ entries mine) ++ .user t (.receive d) :: entries m := by
        unfold Conn.log
        rw [long, entries_append, entries_append, List.append_assoc]; rfl
      have protoY := proto_eq_carried_append_pevs y
      have events' : proj (entries y.carried ++ entries mine) = p := by
        rw [eq, own, ← List.append_assoc] at protoY
        rw [proj_append, events]
        exact (List.append_cancel_right protoY).symm
      have noOctets : receivedStream (entries y.carried) = [] := by
        have all := (receives_past_front two atY cleanY (List.nil_append _).symm rfl).1
        unfold Conn.log at all
        rw [entries_append, receivedStream_append] at all
        have := congrArg List.length all
        rw [List.length_append] at this
        exact List.length_eq_zero_iff.mp (by omega)
      have given' : receivedStream (entries y.carried ++ entries mine) = receivedStream (entries c.log) := by
        rw [receivedStream_append, noOctets, List.nil_append, given]
      rw [← rest_at_cut one two (List.mem_of_getLast? last) insideY rel eq syns events' given']
      exact next_receive traceY.receive_data parts

end TcpLayerReceiveGives
