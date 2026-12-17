import StackProofs.Top.Glue.PollPublicReachedSettingsSteps

/-! # After any sequence of calls the handle `tcp_at` gives has a tag other than 0

`TcpNamedTagged` says that every entry in use has a tag other than 0. A new
socket set has no entry in use, and every public call keeps the fact. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- Every entry in use has a tag other than 0. -/
structure TcpNamedTagged (tcp : sockets.TcpMemory TM TE B G C O) (table : TcpSocks) : Prop where
  tagged : ∀ entries, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok entries →
    ∀ (i : Nat) (entry : sockets.TcpEntry), entries.val[i]? = some entry → entry.state = .Named → entry.tag ≠ 0#u64

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- The handle of a row in use has a tag other than 0. -/
theorem TcpNamedTagged.tcp_at {ss : Socks} (table : TcpNamedTagged tcp ss.tcp) {row : Usize}
    {handle : sockets.TcpHandle} (ran : sockets.SocketSet.tcp_at tcp udp ss row = ok (some handle)) :
    handle.tag ≠ 0#u64 := by
  unfold sockets.SocketSet.tcp_at sockets.tcp.TcpSockets.handle_at at ran
  obtain ⟨entries, read, ran⟩ := Library.bind_ok_inv ran
  simp only [core.slice.Slice.get, Std.bind_ok] at ran
  cases here : entries[row]? with
  | none => rw [here] at ran; cases Library.ok_inj ran
  | some entry =>
    rw [here] at ran
    obtain ⟨place, _, ran⟩ := Library.bind_ok_inv ran
    cases state : entry.state with
    | Free | Leaving => rw [state] at ran; cases Library.ok_inj ran
    | Named =>
      rw [state] at ran
      cases place with
      | none => cases Library.ok_inj ran
      | some _ => cases Library.ok_inj ran; exact table.tagged entries read row.val entry here state

variable (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include entriesLaw

private theorem TcpNamedTagged.written {before after : TcpSocks} (table : TcpNamedTagged tcp before)
    {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {slot : Usize}
    {next : Option sockets.TcpEntry}
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut before.entries = ok (entries, back))
    (gave : after.entries = back (entries.set_opt slot next))
    (tag : ∀ new, next = some new → new.state = .Named → new.tag ≠ 0#u64 ∨
      ∃ old, entries[slot]? = some old ∧ old.state = .Named ∧ new.tag = old.tag) : TcpNamedTagged tcp after := by
  obtain ⟨actual, restore, readBefore, native, readBack⟩ := entriesLaw before.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans lent)
  refine ⟨fun finish read i entry found state => ?_⟩
  rw [gave] at read
  obtain rfl := Library.ok_inj (read.symm.trans (readBack _ (by simp [Slice.length])))
  rw [Slice.set_opt_val_eq] at found
  cases next with
  | none =>
    have same : actual.val.set_opt slot.val none = actual.val := by
      generalize actual.val = l
      generalize slot.val = k
      induction l generalizing k with
      | nil => cases k <;> rfl
      | cons hd tl ih => cases k <;> simp [List.set_opt, ih]
    rw [same] at found
    exact table.tagged _ readBefore i entry found state
  | some new =>
    rw [list_set_opt_some, List.getElem?_set] at found
    split at found
    · split at found
      · cases Option.some.inj found
        rcases tag _ rfl state with nonzero | ⟨old, at_, named, same⟩
        · exact nonzero
        · rw [same]; exact table.tagged _ readBefore slot.val old at_ named
      · cases found
    · exact table.tagged _ readBefore i entry found state

theorem tcpNamedTagged_frame : TcpSettingsFrame tcp (TcpNamedTagged tcp) where
  same table eq := ⟨by rw [eq]; exact table.tagged⟩
  written table lent gave left := table.written entriesLaw lent gave fun new eq state => by
    rcases left new eq with ⟨_, nonzero⟩ | ⟨old, at_, _, kept⟩
    · exact .inl nonzero
    · exact .inr ⟨old, at_, kept state⟩

theorem tcpNamedTagged_set : TcpSettingsSet tcp (TcpNamedTagged tcp) := by
  intro before after handle options answer run table
  unfold sockets.tcp.TcpSockets.set_options at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).2; exact table
  | Ok slot =>
    obtain ⟨⟨_, invalid⟩, _, run⟩ := Library.bind_ok_inv run
    cases invalid with
    | true => cases (Library.ok_pair_inj run).2; exact table
    | false =>
      pop run; pop run; pop run; pop run
      obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
      obtain ⟨t, write, run⟩ := Library.bind_ok_inv run
      have wrote : TcpNamedTagged tcp { before with entries := t } := by
        cases here : entries[slot]? with
        | none => rw [here] at write; cases Library.ok_inj write; exact table.written entriesLaw lent rfl nofun
        | some e =>
          rw [here] at write; cases Library.ok_inj write
          exact table.written entriesLaw lent rfl fun _ eq state => .inr ⟨e, here, by cases eq; exact ⟨state, rfl⟩⟩
      obtain ⟨socketName, _, run⟩ := Library.bind_ok_inv run
      cases socketName with
      | none => cases (Library.ok_pair_inj run).2; exact wrote
      | some _ =>
        obtain ⟨_, gave, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).2
        have kept := tcp_give_changed_keeps_entries gave
        exact ⟨by rw [kept]; exact wrote.tagged⟩

omit entriesLaw in
/-- The reset of a new socket set leaves every entry empty. -/
private theorem entries_reset {rows : Usize} : ∀ (before : Slice sockets.TcpEntry) (at_ : Usize) after,
    sockets.tcp.TcpSockets.entries_match_loop rows before at_ = ok after → before.length = rows.val →
    (∀ i entry, i < at_.val → before.val[i]? = some entry → entry = sockets.TcpEntry.EMPTY) →
    after.length = rows.val ∧ ∀ (i : Nat) (entry : sockets.TcpEntry), after.val[i]? = some entry →
      entry = sockets.TcpEntry.EMPTY := by
  apply sockets.tcp.TcpSockets.entries_match_loop.fixpoint_induct rows
    (motive := fun f => ∀ before at_ after, f before at_ = ok after → before.length = rows.val →
      (∀ i entry, i < at_.val → before.val[i]? = some entry → entry = sockets.TcpEntry.EMPTY) →
      after.length = rows.val ∧ ∀ (i : Nat) (entry : sockets.TcpEntry), after.val[i]? = some entry →
        entry = sockets.TcpEntry.EMPTY)
  · exact Loop.answers_admissible2 _
  · intro loop ih before at_ after run count reset
    dsimp only at run
    split at run
    · rename_i inside
      obtain ⟨_, write, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
      have within : at_.val < before.length := by rw [count]; exact inside
      obtain ⟨_, actual, replace⟩ := Library.ok_of_spec
        (Slice.update_spec before at_ sockets.TcpEntry.EMPTY within)
      obtain rfl := Library.ok_inj (actual.symm.trans write)
      have step : next.val = at_.val + 1 := Library.add_val advance
      refine ih _ next after run (by simpa [Slice.length, replace] using count) fun i entry less read => ?_
      rw [replace, Slice.set_val_eq, List.getElem?_set] at read
      split at read
      · exact (Option.some.inj read).symm
      · exact reset i entry (by omega) read
    · rename_i outside
      cases Library.ok_inj run
      refine ⟨count, fun i entry read => reset i entry ?_ read⟩
      have less : i < before.val.length := (List.getElem?_eq_some_iff.mp read).1
      have : before.val.length = rows.val := count
      have : ¬ at_.val < rows.val := outside
      omega

/-- A new socket set has no TCP entry in use. -/
theorem socketSet_new_tcp_named_tagged {id : U32} {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE} {caps : sockets.Capacities} {start : Socks}
    (constructed : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok start)) : TcpNamedTagged tcp start.tcp := by
  unfold sockets.SocketSet.new sockets.tcp.TcpSockets.new sockets.udp.UdpSockets.new at constructed
  simp only [Std.bind_ok] at constructed
  obtain ⟨⟨tcpMatch, t⟩, reset, constructed⟩ := Library.bind_ok_inv constructed
  cases tcpMatch with
  | false => cases Library.ok_inj constructed
  | true =>
    obtain ⟨⟨udpMatch, _⟩, _, constructed⟩ := Library.bind_ok_inv constructed
    cases udpMatch with
    | false => cases Library.ok_inj constructed
    | true =>
      iterate 4 obtain ⟨_, _, constructed⟩ := Library.bind_ok_inv constructed
      split at constructed
      · cases Library.ok_inj constructed
      · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj constructed)
        unfold sockets.tcp.TcpSockets.entries_match at reset
        obtain ⟨count, _, reset⟩ := Library.bind_ok_inv reset
        obtain ⟨⟨entries, back⟩, lent, reset⟩ := Library.bind_ok_inv reset
        obtain ⟨actual, restore, _, native, readBack⟩ := entriesLaw tcpEntries
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (native.symm.trans lent)
        change (if (actual.len != count) = true then _ else _) = ok (true, t) at reset
        split at reset
        · cases (Library.ok_pair_inj reset).1
        · rename_i matched
          have length : actual.length = count.val := by
            have same : actual.len = count := by simpa only [bne_iff_ne, ne_eq, not_not] using matched
            rw [← same]; rfl
          obtain ⟨fresh, loop, reset⟩ := Library.bind_ok_inv reset
          cases (Library.ok_pair_inj reset).2
          obtain ⟨size, empty⟩ := entries_reset _ _ _ loop length fun i _ less => absurd less (Nat.not_lt_zero i)
          refine ⟨fun finish read i entry found state => ?_⟩
          obtain rfl := Library.ok_inj (read.symm.trans (readBack fresh (size.trans length.symm)))
          rw [empty i entry found, sockets.TcpEntry.EMPTY] at state
          cases state

/-- After any sequence of public calls on a new socket set, the handle `tcp_at`
gives has a tag other than 0. -/
theorem socketSet_history_tcp_at_tagged {id : U32} {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE} {caps : sockets.Capacities}
    {start reached : Socks}
    (constructed : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok start))
    (history : Relation.ReflTransGen (SocketSetStep tcp udp) start reached) {row : Usize}
    {handle : sockets.TcpHandle} (ran : sockets.SocketSet.tcp_at tcp udp reached row = ok (some handle)) :
    handle.tag ≠ 0#u64 :=
  ((tcpNamedTagged_frame entriesLaw).history (tcpNamedTagged_set entriesLaw) history
    (socketSet_new_tcp_named_tagged entriesLaw constructed)).tcp_at ran

#print axioms socketSet_new_tcp_named_tagged
#print axioms socketSet_history_tcp_at_tagged

end StackGlue.Poll
