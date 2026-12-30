import TcpLayer.Lemmas.Late.SameEvents
import TcpLayer.Lemmas.ReceiveGives.Restart
import TcpLayer.Top.Calls.RecordPlaces
import TcpLayer.Top.Join.RecordHeld
import TcpLayer.Top.Join.RecordSyn

/-! # How the connections of a record begin

RFC 9293 3.6.1 lets a SYN reopen a connection from TIME-WAIT. Where no arrival of a record does (`Stays`), each of its connections
begins afresh or in LISTEN (`begins_anew`), and what it takes over from the one before has no segment that lives (`carried_lives`).
A connection that an active OPEN began does not go back to LISTEN (`clean_of_dial`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerReceiveGives TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm k : Nat} {c : Inc Message}

/-- The connection sent a segment, and no reset, or it processed one. -/
def Lives : Entry Message → Prop
  | .sent y _ => y.seg.header.flags.rst = false
  | .received x _ => x.d.action = .process
  | _ => False

/-- A connection that no event restarts does not go back to LISTEN. -/
private theorem not_back {es : List (Ev Message)} (calm : ∀ e ∈ es, Calm e) (is : c.log = es) :
    nextStart c.toConn ≠ .listen := fun back => by
  have none_ : ∀ w ∈ c.proto, restart w = none := fun w inside => by
    obtain ⟨x, listed, event⟩ := List.mem_filterMap.mp inside
    obtain ⟨e, there, of_⟩ := mem_entries.mp (is ▸ listed)
    have := (calm e there).1
    obtain none_ | ⟨y, one⟩ := entries_one e
    · rw [none_] at of_; cases of_
    · obtain rfl := List.mem_singleton.mp (one ▸ of_)
      simpa [mark, one, event] using this
  rcases nextStart_listen_cases c.toConn none back with ⟨p, x, whole, ends⟩ | ⟨p, t, whole⟩ | ⟨p, t, whole⟩ <;>
    have := none_ _ (whole ▸ List.mem_append_right _ (List.mem_singleton_self _)) <;> simp_all [restart]

/-- What a log has before its first SYN is the longest part of it with none. -/
private theorem prefix_startPrefix {a : Agreed} {l l' : List (Ev Message)} (start : phase a (proj (entries l)) = .start) :
    l <+: startPrefix a (l ++ l') := by
  induction l' using List.reverseRecOn with
  | nil => rw [List.append_nil, startPrefix_of_phase_start a l start]
  | append_singleton l' e ih =>
    rw [← List.append_assoc]
    by_cases still : phase a (proj (entries (l ++ l' ++ [e]))) = .start
    · rw [startPrefix_of_phase_start a _ still, List.append_assoc]; exact List.prefix_append ..
    · rwa [startPrefix_snoc a _ e still]

/-- What the record says of the sockets of an event is what its connection says. -/
theorem InLog.tag {q : Nat} {x : Tagged Message} (inLog : InLog log cs nm k q x)
    (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (at_ : (cs nm)[k]? = some c) : TagOk c.pair x := by
  obtain ⟨atLog, before, c', after, j, split, rfl, count, own⟩ := inLog
  obtain ⟨d, inc, tag⟩ := (reads.1 nm (mem_names_of_conn_mem (List.mem_of_getElem? atLog))).tagAt (in_record atLog)
  rw [count, split, incAt_split before after c' (List.getElem?_eq_some_iff.mp own).1] at inc
  rw [split, List.getElem?_append_right le_rfl, Nat.sub_self] at at_
  cases inc; cases at_
  exact tag

section Reading

variable (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (named : nm ∈ names log)
  (stays : Stays (subLog nm log))
include reads named stays

/-- **No connection of the record is one that a SYN reopened.** -/
theorem begins_anew (at_ : (cs nm)[k]? = some c) : c.start.isReopened = false := by
  have record := reads.1 nm named
  induction k generalizing c with
  | zero => rw [(first_of_recReads record at_).1]; rfl
  | succ k ih =>
    have before := List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)
    obtain ⟨net, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 _ (List.mem_of_getElem? before)
    have again := TcpLayerLate.not_reopened_next record stays before at_ fun r carried action => ?_
    · obtain ⟨_, ⟨-, -, kept⟩, -⟩ := follows_at none _ k _ c record.2.1 before at_
      cases start : c.start with
      | reopened => exact (again start).elim
      | resumed => simp only [start] at kept
      | _ => rfl
    -- What the log before took over restarts nothing.
    obtain ⟨x, listed, event⟩ := List.mem_filterMap.mp carried
    obtain ⟨e, there, of_⟩ := mem_entries.mp listed
    have calm := (calm_of_start trace (Uniq.entries_append _ _) (carried_start reads named before (ih before)).1 there).1
    obtain none_ | ⟨y, one⟩ := entries_one e
    · rw [none_] at of_; cases of_
    · obtain rfl := List.mem_singleton.mp (one ▸ of_)
      simp [mark, one, event, restart, action] at calm

/-- **What a connection takes over has no segment that lives.** -/
theorem carried_lives (at_ : (cs nm)[k]? = some c) {e : Entry Message} (carried : e ∈ entries c.carried) :
    ¬ Lives e := fun lives => by
  obtain ⟨net, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c (List.mem_of_getElem? at_)
  obtain ⟨v, there, of_⟩ := mem_entries.mp carried
  have calm := (calm_of_start trace (Uniq.entries_append _ _) (carried_start reads named at_ (begins_anew reads named stays at_)).1 there).2
  have := List.filterMap_eq_nil_iff.mp calm e of_
  cases e <;> simp_all [Lives, gist]

/-- **No connection on the record of an active OPEN goes back to LISTEN.** -/
theorem clean_of_dial (openFirst : OpenFirst (subLog nm log)) {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address}
    {port : UInt16} {remote : Lookup.Socket Address} {b : Bool} {route : Option (List Nat)}
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log) :
    AllListenStartClean (cs nm) := by
  have record := reads.1 nm named
  suffices never : ∀ (k : Nat) (c : Inc Message), (cs nm)[k]? = some c → nextStart c.toConn ≠ .listen from fun c inside back =>
    let ⟨k, at_⟩ := List.mem_iff_getElem?.mp inside
    (never k c at_ back).elim
  intro k
  induction k with
  | zero =>
    intro c at_ back
    have inside := List.mem_of_getElem? at_
    obtain ⟨before, after, split⟩ := List.append_of_mem inside
    obtain ⟨-, passive, -⟩ := TcpLayerTopRecoverable.listen_start_facts reads named split
      (TcpLayerTopRecoverable.carried_not_ended reads named c inside) back
    obtain ⟨own, isOwn⟩ := List.head?_eq_some_iff.mp (List.head?_eq_getElem?.trans (open_of_first reads openFirst opened at_))
    have whole : c.log = [.entry (.user t (.openActive (some here) b route))] ++ own := by
      rw [Conn.log, (first_of_recReads record at_).2, isOwn]; rfl
    have front : [.entry (.user t (.openActive (some here) b route))] <+: startPrefix c.agreed c.log :=
      whole ▸ prefix_startPrefix (phase_of_noSegments fun _ no => nomatch no)
    refine Bool.false_ne_true (passive.symm.trans (active_of_opened (t := t) (here := some here) (b := b) (route := route)
      (mem_entries.mpr ⟨_, front.subset (List.mem_singleton_self _), List.mem_singleton_self _⟩) fun t' w listed => ?_).2)
    exact no_passive reads openFirst opened inside t' w (entries_subset (startPrefix_prefix c.agreed c.log).subset listed)
  | succ k ih =>
    intro c at_
    have before := List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1)
    obtain ⟨b, ⟨-, how, carried⟩, -⟩ := follows_at none _ k _ c record.2.1 before at_
    obtain ⟨net, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c (List.mem_of_getElem? at_)
    have again := begins_anew reads named stays at_
    have start : c.start = .fresh := by
      cases start : c.start with
      | fresh => rfl
      | listen => exact (ih _ before (nextStart_listen_none _ _ (how.elim (·.symm.trans start) And.left))).elim
      | reopened => rw [start] at again; cases again
      | resumed => simp only [start] at carried
    simp only [start] at carried
    have quiet := (quiet_of_carried reads openFirst opened at_ (by rw [carried]; exact fun _ no => nomatch no)).1
    refine not_back (es := c.log) (fun e there => calm_of_start (after := []) trace (List.append_nil _).symm ?_ there) rfl
    exact (phase_eq_start_iff c.agreed _).symm.trans (beq_iff_eq.mpr (phase_of_noSegments quiet))

end Reading

end TcpTop
