import TcpLayer.Lemmas.Handshake.Icmp.NoMatch
import TcpLayer.Top.Calls.TakesFirst
import TcpLayer.Top.Join.RecordHeld

/-! # The connection of an active OPEN, as TCP's log has it now

`dial_now`: in the reading of the invariant the connection that the name of an active OPEN has now is over, or it is
between the two sockets of the OPEN and past `Phase.start`, or there with the OPEN as its last one. The state of the
row says which: CLOSED; SYN-SENT before the first SYN went; every other state but LISTEN. A connection that is not over
held its pair at every place of the log after the OPEN (`held_since_open`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A connection log with no segment and no OPEN is at the start, and no OPEN of it was active. -/
theorem quiet_log {Message : Type} {c : Inc Message} (quiet : NoSegments c.proto)
    (unopened : (entries c.log).any Entry.openCall = false) :
    ¬ (phase c.agreed c.proto ≠ .start ∨ activeOpen c.log = true) := by
  rintro (begun | active)
  · exact begun (phase_of_noSegments quiet)
  · unfold activeOpen at active
    rw [lastCall_of_unopened unopened fun c b read => by cases c <;> first | rfl | cases read] at active
    cases active

/-- For `option` a function that gives the first of the values. -/
theorem dial_now (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (option : List Nat → Nat)
    (first : ∀ v vs, option (v :: vs) = v) {i nm t : Nat} {pair : Option (Lookup.Pair Address)} {here : Address}
    {port : UInt16} {remote : Lookup.Socket Address} {b : Bool} {route : Option (List Nat)}
    (opened : (toHostLog (project l))[i]? = some
      (.conn nm ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩)) :
    ∃ cs c, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (project l)) cs (tcpCookieTags cookieKey) ∧
      current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, c.log) ∧
      (∀ syn rest, peerSyns c.proto = syn :: rest →
        (syn.mssValues ≠ [] → c.agreed.sendMss = flooredMss (option syn.mssValues)) ∧
        (syn.wsValues ≠ [] → c.agreed.sndShift = effectiveShift (option syn.wsValues))) ∧
      (ended c.proto = true ∨ (c.pair = ⟨⟨here, port⟩, remote⟩ ∧
        (phase c.agreed c.proto ≠ .start ∨ activeOpen c.log = true) ∧
        ∀ j, i < j → nm ∈ names ((toHostLog (project l)).take j) ∧
          (recordAt cs ((toHostLog (project l)).take j) nm).tcbs = [⟨⟨here, port⟩, remote⟩])) := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨cs, reads, rows, -⟩ := base.witness
  have named := mem_names_of_conn_mem (List.mem_of_getElem? opened)
  have record := reads.1 nm named
  have dialled := TcpLayerCookie.mem_subLog_of_conn_mem' (List.mem_of_getElem? opened)
  have openFirst := base.open_first nm
  have clean := rows.rows.listen_start_clean nm named
  obtain ⟨c, last⟩ : ∃ c, (cs nm).getLast? = some c := by
    obtain ⟨⟨_, _, is, -⟩, -⟩ := record
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [is]; exact List.cons_ne_nil _ _)⟩
  have inside := List.mem_of_getLast? last
  have length : (subLog nm (toHostLog (project l))).length = ((cs nm).map fun c => c.own).flatten.length := by
    rw [← record.ownEvents, List.length_map]
  refine ⟨cs, c, reads, by rw [length, Uniq.current_last _ _ last],
    fun _ _ => agreed_takes_first reads rows.rows.first_values named inside first, ?_⟩
  by_cases over : ended c.proto = true
  · exact .inl over
  rcases TcpLayerTopHandshakeIcmpNoMatch.canonical_last reads rows.rows named last with yes | ⟨-, listens⟩ | holds
  · exact (over yes).elim
  · obtain ⟨_, call, inLog, passive⟩ := Uniq.lastCall_some (by simpa [HostForm.listens] using listens)
    cases call <;> first | exact (no_passive reads openFirst dialled inside _ _ inLog).elim | cases passive
  · have opens : phase c.agreed c.proto ≠ .start ∨ activeOpen c.log = true := by
      unfold Uniq.tcbsOf at holds
      grind
    have loud := fun quiet : _ ∧ _ => quiet_log quiet.1 quiet.2 opens
    exact .inr ⟨(log_of_active reads openFirst clean dialled c inside).resolve_right loud, opens,
      fun _ => held_since_open reads openFirst clean opened last (Bool.eq_false_iff.mpr over) loud⟩

#print axioms dial_now

end TcpTop
