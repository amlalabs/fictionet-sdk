import TcpLayer.Lemmas.Handshake.SynSent.Est.PreLog
import TcpLayer.Lemmas.ReceiveGives.SameRecord

/-! # What a RECEIVE would give now

The octets that a call would give next are read in a record that goes on otherwise than the one of the run. `read_now`: the connection
that gives them there is the one in place in the run's own reading: up to the call the two logs have the same gists. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf then_ : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}

/-- An octet is given only behind a segment that was processed. -/
private theorem gists_of_given {a : Agreed} {front more after : List (Entry M)} (shape : ShapeOk (front ++ more ++ after))
    (ok : ReceiveDataOk a (front ++ more ++ after)) (none_ : Unbegun more) (given : receivedStream (front ++ more) ≠ []) : gists front ≠ [] := by
  intro quiet
  have unprocessed : TcpLayerTopHandshakeSynSentAgreedBase.NoProc (proj (front ++ more)) := by
    intro r here process
    obtain ⟨w, crossed, is⟩ := List.mem_filterMap.mp here
    obtain rfl : w = .received r := by cases w <;> cases is; rfl
    obtain ⟨e, inside, event⟩ := List.mem_filterMap.mp crossed
    have shaped := shape e (List.mem_append_left _ inside)
    obtain ⟨m, rfl⟩ : ∃ m, e = .received r m := by
      cases e with
      | wire w => cases Option.some.inj event; exact shaped.elim
      | received y m => cases Option.some.inj event; exact ⟨m, rfl⟩
      | user t call => cases call <;> cases event
      | _ => cases event
    rcases List.mem_append.mp inside with old | new
    · have := List.filterMap_eq_nil_iff.mp quiet _ old
      simp [gist, process] at this
    · exact (none_ _ new).2 r m rfl process
  have most := (Received.received_prefix ok _ _ rfl).length_le
  rw [TcpLayerTopDataProcRfc.peerOctets_length_eq_rcvdData,
    TcpLayerTopHandshakeSynSentEstPreLog.rcvdData_zero_of_noProc a unprocessed, List.length_map] at most
  exact given (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp most))

variable {cookies cookies' : Option Cookie.Tag} {log log' : List (HostEv M)} {cs cs' : Nat → List (Inc M)} {nm : Nat} {k : Nat} {z : Inc M}
  {before more after : List (Ev M)}

/-- **The connection in place gives the octets of the next call**, whatever memory the connections of the other record have. -/
theorem read_now (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log) (at_ : (cs nm)[k]? = some z)
    (events : (subLog nm log).map Tagged.ev = before ++ after)
    (opens : ∀ k e, ((subLog nm log).map Tagged.ev)[k]? = some e → e.isOpen = true → k = 0) (place : InPlace (cs nm) k z before.length)
    (now : HostReads then_ secret tolPpm cfg log' cs' cookies') (named' : nm ∈ names log')
    (events' : (subLog nm log').map Tagged.ev = before ++ more) (still : ∀ e ∈ more, Still e) (given : receivedStream (entries more) ≠ []) :
    ∃ j y new, (cs' nm)[j]? = some y ∧ (∀ m ≤ before.length, gists (logTo (cs' nm) j y m) = gists (logTo (cs nm) k z m)) ∧
      logTo (cs' nm) j y (before.length + more.length) = logTo (cs' nm) j y before.length ++ new ∧ Unbegun new ∧
      receivedStream (logTo (cs' nm) j y (before.length + more.length)) =
        receivedStream (logTo (cs nm) k z before.length) ++ receivedStream (entries more) := by
  have split : (subLog nm log').map Tagged.ev = before ++ (more ++ []) := by rw [events', List.append_nil]
  obtain ⟨j, y, there, place'⟩ := placed_of_given now named' split still given
  have grown := (log_of_call now named' there split still place').2
  have longer := log_longer (z := y) (start_of_begun place'.1) more.length
  have quiet := unbegun_of_still (part_still now named' there split still)
  have some_ : receivedStream (logTo (cs' nm) j y (before.length + more.length)) ≠ [] := by
    rw [grown]; exact fun none_ => given (List.append_eq_nil_iff.mp none_).2
  obtain ⟨rest, begins⟩ := log_begins (cs' nm) j y (before.length + more.length)
  have same' {m : Nat} := log_gists now named' there events' (fun k e is open_ => by
    rw [events'] at is
    by_cases old : k < before.length
    · exact opens k e (by rw [events, List.getElem?_append_left old, ← List.getElem?_append_left old, is]) open_
    · rw [List.getElem?_append_right (Nat.le_of_not_lt old)] at is
      cases open_.symm.trans (still e (List.mem_of_getElem? is)).1) place' (.inr fun none_ => some_ (by
        rw [← begins, SendStream.receivedStream_append, List.append_eq_nil_iff] at none_; exact none_.1)) (m := m)
  have live : since before ≠ [] := by
    obtain ⟨_, _, _, trace⟩ := (now.1 nm named').2.2.2.2.2.2.2.2 y (List.mem_of_getElem? there)
    have := same' (Nat.le_refl _)
    rw [List.drop_length, List.take_length, ite_eq_left (List.forall_mem_nil _)] at this
    rw [longer] at begins some_
    rw [← this]
    exact gists_of_given (after := rest) (begins ▸ trace.1) (begins ▸ trace.receive_data) quiet some_
  have same {m : Nat} (within : m ≤ before.length) := (same' within).trans (log_gists reads named at_ events opens place (.inl live) within).symm
  refine ⟨j, y, _, there, fun m => same, longer, quiet, ?_⟩
  rw [grown, receivedStream_gists, same (Nat.le_refl _), ← receivedStream_gists]

end TcpLayerReceiveGives
