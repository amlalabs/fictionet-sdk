import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryTurn

/-! # The log of a datagram from a named source after it was accepted

The native steps of `Turn` and the whole-table source check, as extensions of the
one history. Each log entry is the step's own: the check written to each named
entry, the SEND given to IP, the octets written, or the reason it was refused. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The check a native source check at `c` wrote to each entry from a named source of `entries`,
each `back` places on after it. -/
def publicSourceRechecks (c : Cfg) (back : Nat) (entries : List PublicSourceEntry) : PublicUdpLog :=
  entries.filterMap fun
    | .named t => some (.source (.named (.recheck t.occ t.pos (t.pos - back) t.check
        (t.rechecked c.s4 c.s6 c.addrs).check)))
    | .late (.named occ) pos => some (.source (.named (.recheck occ pos (pos - back) .Held
        (ExplicitUdpTracked.rechecked c.s4 c.s6 c.addrs ⟨occ, pos, .Held⟩).check)))
    | .wildcard _ | .bootstrap _ | .late .. => none

theorem publicSourceRechecks_quiet (c : Cfg) (back : Nat) (entries : List PublicSourceEntry) :
    (publicSourceRechecks c back entries).model = [] ∧ (publicSourceRechecks c back entries).lookups = [] := by
  constructor <;>
  · induction entries with
    | nil => rfl
    | cons e rest ih => rcases e with _ | _ | _ | ⟨_ | _ | _, _⟩ <;> exact ih

/-- The entries of row `i`, and those behind its first. -/
def publicSourceOn (entries : List PublicSourceEntry) (i : Usize) : List PublicSourceEntry :=
  entries.filter fun e => decide (e.slot = i)

def publicSourceBehind (entries : List PublicSourceEntry) (i : Usize) : List PublicSourceEntry :=
  entries.filter fun e => decide (e.slot = i ∧ e.pos ≠ 0)

/-- What native `pull` answered for the named entry `t` at the front of the row it
chose, and the history after it. `c` is the host's configuration. -/
inductive PublicNamedPull (c : Cfg) (history : PublicSourceHistory) (t : ExplicitUdpTracked) :
    fictionet_core.layer.Pulled Ab → PublicSourceHistory → Prop
  /-- It stays for `prepare` with its check as it was. -/
  | ready (host : toAddress t.occ.source ∈ hostAddressesOf c) :
      PublicNamedPull c history t .Nothing
        (history.next [] [] (history.entries.map (·.settled)) history.refusal history.lookups)
  /-- Its source was looked up and the host has it. -/
  | found (check : t.check ≠ .Held) (host : toAddress t.occ.source ∈ hostAddressesOf c) :
      PublicNamedPull c history t .Nothing
        (history.next [] (publicSourceRechecks c 0 (publicSourceOn history.entries t.occ.slot))
          ((history.entries.map (·.settled)).map (.onRow t.occ.slot (·.rechecked c.s4 c.s6 c.addrs)))
          history.refusal history.lookups)
  | refused (m : Meta) (why : fictionet_interface_datagrams_with_ports.SendRefusal)
      (reason : ExplicitUdpRefusal c t.occ t.check m why) :
      PublicNamedPull c history t (.Up (.Sent (.Refused why)))
        (history.next [] (.source (.named (.refuse t.occ why)) ::
            publicSourceRechecks c 1 (publicSourceBehind history.entries t.occ.slot))
          (publicSourceDropped c history.entries t.occ.slot) history.refusal
          (history.lookups.set t.occ.slot .none))

/-- A lookup that stays has the same first entry. -/
theorem PublicSourceLookupsLogged.kept {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {log : List PublicSourceLookupEvent}
    (old : PublicSourceLookupsLogged entries lookups log)
    (same_ : ∀ i hop, (lookups' i).hop? = some hop → (lookups i).hop? = some hop ∧
      ∀ e ∈ entries, e.slot = i → e.pos = 0 → ∃ e' ∈ entries', e'.occ = e.occ ∧ e'.pos = 0) :
    PublicSourceLookupsLogged entries' lookups' log := by
  intro i hop some_
  obtain ⟨before, heads⟩ := same_ i hop some_
  obtain ⟨e, he, slot, pos, source, logged⟩ := old i hop before
  obtain ⟨e', he', occ, pos'⟩ := heads e he slot pos
  exact ⟨e', he', by unfold PublicSourceEntry.slot at slot ⊢; rw [occ]; exact slot, pos', source,
    by rw [occ]; exact logged⟩

theorem PublicSourceLookupsLogged.map {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries lookups log)
    (f : PublicSourceEntry → PublicSourceEntry) (keeps : ∀ e, (f e).occ = e.occ ∧ (f e).pos = e.pos) :
    PublicSourceLookupsLogged (entries.map f) lookups log :=
  old.kept fun _ _ some_ => ⟨some_, fun e he _ pos =>
    ⟨_, List.mem_map_of_mem he, (keeps e).1, (keeps e).2.trans pos⟩⟩

theorem PublicSourceEntry.onRow_keeps {i : Usize} {g : PublicSourceEntry → PublicSourceEntry}
    (keeps : ∀ e, (g e).occ = e.occ ∧ (g e).pos = e.pos) (e : PublicSourceEntry) :
    (e.onRow i g).occ = e.occ ∧ (e.onRow i g).pos = e.pos := by
  unfold onRow; split
  · exact keeps e
  · exact ⟨rfl, rfl⟩

/-- The first entry of row `i` left with its lookup. -/
theorem PublicSourceLookupsLogged.left {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries lookups log) (i : Usize) :
    PublicSourceLookupsLogged (publicSourceLeft entries i) (lookups.set i .none) log := by
  refine old.kept fun j hop some_ => ?_
  have other : j ≠ i := by
    rintro rfl
    rw [show lookups.set j .none j = .none from Function.update_self ..] at some_; cases some_
  rw [show lookups.set i .none j = lookups j from Function.update_of_ne other ..] at some_
  exact ⟨some_, fun e he slot pos => ⟨e, mem_publicSourceLeft.mpr ⟨e, he, fun z => other (slot.symm.trans z.1),
    (PublicSourceEntry.onRow_other (slot ▸ other)).symm⟩, rfl, pos⟩⟩

section Record

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- `history` extended by `log`, which the model does not read, at the UDP state
`u'`. -/
theorem PublicSourceHistory.recorded {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {history : PublicSourceHistory} {set : Sockets} {u' : UdpState}
    {ordinary : List RetainedUdpEvent} {log : PublicUdpLog} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {lookups : ColdWildcardLookups} (quiet : log.model = [] ∧ log.lookups = [])
    (logged : PublicSourceLookupsLogged entries lookups history.log.lookups)
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n u' (history.ordinary ++ ordinary) history.log.model q tagged
      entries lookups refusal) :
    (history.next ordinary log entries refusal lookups).OnRows udp c₀ facts₀ n
      { set with udp := { set.udp with udp := u' } } := by
  refine ⟨?_, q, tagged, ?_⟩
  · change PublicSourceLookupsLogged entries lookups (PublicUdpLog.lookups (history.log ++ log))
    rw [PublicUdpLog.lookups_append, quiet.2, List.append_nil]; exact logged
  · change PublicSourceState _ c₀ facts₀ n u' (history.ordinary ++ ordinary)
      (PublicUdpLog.model (history.log ++ log)) q tagged entries lookups refusal
    rw [PublicUdpLog.model_append, quiet.1, List.append_nil]; exact st

theorem publicSource_pull_named_on_rows {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {s1 u' : UdpState} {t : ExplicitUdpTracked} {now : U64}
    {p : fictionet_core.layer.Pulled Ab} (initial : history.OnRows udp c₀ facts₀ n set)
    (idle : set.udp.udp.send_error = none) (queued : .named t ∈ history.entries) (head : t.pos = 0)
    (select : UdpSelectRun (udpMemOf udp) n set.udp.udp now s1 (some t.occ.slot))
    (run : udpPull (udpMemOf udp) set.udp.udp now = ok (p, u')) :
    ∃ c after, SimConfig (udpMemOf udp) c set.udp.udp.source4 set.udp.udp.source6 set.udp.udp.size4_max
        set.udp.udp.size6_max set.udp.udp.addresses set.udp.udp.send_error set.udp.udp.send_error_at ∧
      PublicNamedPull c history t p after ∧
      after.OnRows udp c₀ facts₀ n { set with udp := { set.udp with udp := u' } } := by
  obtain ⟨logged, q, tagged, st⟩ := initial
  have settled := logged.map (·.settled) fun e => ⟨e.settled_occ, e.settled_pos⟩
  let c := cfgWithLive c₀ q.live
  have keeps : ∀ e : PublicSourceEntry, (e.rechecked c.s4 c.s6 c.addrs).occ = e.occ ∧
      (e.rechecked c.s4 c.s6 c.addrs).pos = e.pos := fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_pos _ _ _⟩
  obtain ⟨m, _, _, ⟨rfl, _, _, host, _, next⟩ | ⟨rfl, check, host, next⟩ | ⟨why, rfl, reason, next⟩⟩ :=
    st.pull_named storage idle queued head select run
  · exact ⟨_, _, st.body.config, .ready host, PublicSourceHistory.recorded ⟨rfl, rfl⟩ settled
      (by rw [List.append_nil]; exact next)⟩
  · exact ⟨_, _, st.body.config, .found check host, PublicSourceHistory.recorded (publicSourceRechecks_quiet ..)
      (settled.map _ (PublicSourceEntry.onRow_keeps keeps)) (by rw [List.append_nil]; exact next)⟩
  · exact ⟨_, _, st.body.config, .refused m why reason, PublicSourceHistory.recorded
      (publicSourceRechecks_quiet ..) ((settled.left _).map _ (PublicSourceEntry.onRow_keeps keeps))
      (by rw [List.append_nil]; exact next)⟩

theorem publicSource_prepare_named_on_rows {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {u' : UdpState} {t : ExplicitUdpTracked} {now : U64}
    {header : fictionet_core.layer.Header Rd} (initial : history.OnRows udp c₀ facts₀ n set)
    (queued : .named t ∈ history.entries) (head : t.pos = 0)
    (run : udpPrepare (udpMemOf udp) set.udp.udp now = ok (some header, u')) (chosen : u'.chosen = t.occ.slot) :
    ExplicitUdpHeader t.occ header ∧ (∃ s1, UdpPreparedHead (udpMemOf udp) n set.udp.udp s1 u' now header) ∧
      (history.next [] [.source (.named (.select t.occ))] (history.entries.map (·.settled)) history.refusal
        history.lookups).OnRows udp c₀ facts₀ n { set with udp := { set.udp with udp := u' } } := by
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨asked, prepared, _, next⟩ := st.prepare_named storage queued head run chosen
  exact ⟨asked, prepared, PublicSourceHistory.recorded ⟨rfl, rfl⟩
    (logged.map (·.settled) fun e => ⟨e.settled_occ, e.settled_pos⟩) (by rw [List.append_nil]; exact next)⟩

theorem publicSource_emit_named_on_rows {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {u₀ s1 u' : UdpState} {t : ExplicitUdpTracked}
    {now tick : U64} {header : fictionet_core.layer.Header Rd} {out wire : Slice U8}
    (initial : history.OnRows udp c₀ facts₀ n set) (queued : .named t ∈ history.entries) (head : t.pos = 0)
    (chosen : set.udp.udp.chosen = t.occ.slot)
    (prepared : UdpPreparedHead (udpMemOf udp) n u₀ s1 set.udp.udp tick header)
    (asked : ExplicitUdpHeader t.occ header) (size : out.length = header.len.val)
    (run : udpEmit (udpMemOf udp) set.udp.udp now out = ok (u', wire)) :
    (∃ addrs : Udp.IpAddrs, SameIp t.occ.source t.occ.remote addrs ∧ UdpHeadEmitted (udpMemOf udp) set.udp.udp u'
      ⟨t.occ.srcPort.val, t.occ.dstPort.val, octs t.occ.payload⟩ addrs wire) ∧
      (history.next [] [.source (.named (.emit t.occ wire.val))]
        (publicSourceLeft (history.entries.map (·.settled)) t.occ.slot) history.refusal
        (history.lookups.set t.occ.slot .none)).OnRows udp c₀ facts₀ n
          { set with udp := { set.udp with udp := u' } } := by
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨emitted, next⟩ := st.emit_named storage queued head chosen prepared asked size run
  exact ⟨emitted, PublicSourceHistory.recorded ⟨rfl, rfl⟩
    ((logged.map (·.settled) fun e => ⟨e.settled_occ, e.settled_pos⟩).left _) (by rw [List.append_nil]; exact next)⟩

theorem publicSource_unsent_named_on_rows {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {u' : UdpState} {t : ExplicitUdpTracked} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} (initial : history.OnRows udp c₀ facts₀ n set)
    (idle : set.udp.udp.send_error = none) (queued : .named t ∈ history.entries) (head : t.pos = 0)
    (chosen : set.udp.udp.chosen = t.occ.slot) (run : udpUnsent (udpMemOf udp) set.udp.udp now why = ok u') :
    u'.send_error = some why ∧ u'.send_error_at = t.occ.slot ∧
      (history.next [] [.source (.named (.unsent t.occ why))]
        (publicSourceLeft (history.entries.map (·.settled)) t.occ.slot) (some (.named t.occ, why))
        (history.lookups.set t.occ.slot .none)).OnRows udp c₀ facts₀ n
          { set with udp := { set.udp with udp := u' } } := by
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨error, at_, next⟩ := st.unsent_named storage idle queued head chosen run
  exact ⟨error, at_, PublicSourceHistory.recorded ⟨rfl, rfl⟩
    ((logged.map (·.settled) fun e => ⟨e.settled_occ, e.settled_pos⟩).left _) (by rw [List.append_nil]; exact next)⟩

/-- The whole-table source check. `set` holds the installed sources, and the
history was last true at `old4`, `old6` and `oldAddrs`. -/
theorem publicSource_check_on_rows {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {set : Sockets} {u' : UdpState} {old4 : U32} {old6 : U128} {oldAddrs : Addr}
    {a : UdpEffect.AddressLists}
    (initial : history.OnRows udp c₀ facts₀ n { set with udp := { set.udp with udp :=
      { set.udp.udp with source4 := old4, source6 := old6, addresses := oldAddrs } } })
    (reads : UdpEffect.ReadsAs (udpMemOf udp).AddressListInst set.udp.udp.addresses a)
    (installedOk : CfgOk (cfgWithLive c₀ (some (udpCheckedLive set.udp.udp a))))
    (run : Udp.check_sources (udpMemOf udp) set.udp.udp = ok u') :
    (history.next [.refresh (udpCheckedLive set.udp.udp a)]
      (publicSourceRechecks (cfgWithLive c₀ (some (udpCheckedLive set.udp.udp a))) 0 history.entries)
      (history.entries.map (·.rechecked (udpCheckedLive set.udp.udp a).s4 (udpCheckedLive set.udp.udp a).s6 a))
      history.refusal history.lookups).OnRows udp c₀ facts₀ n { set with udp := { set.udp with udp := u' } } := by
  obtain ⟨logged, q, tagged, st⟩ := initial
  exact PublicSourceHistory.recorded (publicSourceRechecks_quiet ..)
    (logged.map _ fun e => ⟨e.rechecked_occ _ _ _, e.rechecked_pos _ _ _⟩)
    (st.check_sources storage reads installedOk run)

end Record

#print axioms publicSource_pull_named_on_rows
#print axioms publicSource_prepare_named_on_rows
#print axioms publicSource_emit_named_on_rows
#print axioms publicSource_unsent_named_on_rows
#print axioms publicSource_check_on_rows

end StackGlue.Poll
