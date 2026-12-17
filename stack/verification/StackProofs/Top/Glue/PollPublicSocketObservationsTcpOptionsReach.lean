import StackProofs.Top.Glue.PollPublicSocketObservationsTcpOptions
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import FictionetStack.Groups.sockets_tcp_TcpSockets_give
import FictionetStack.Groups.sockets_Capacities
import CoreProofs.Lemmas.Loop.Admissible

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst

/-- Every readable entry holds durations that the native options query can return. -/
def TcpTableSettingsFit (tcp : sockets.TcpMemory TM TE B G C O) (table : TcpSocks) : Prop :=
  ∀ {entries : Slice sockets.TcpEntry}, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref
    table.entries = ok entries → ∀ {i : Nat} {entry : sockets.TcpEntry},
    entries.val[i]? = some entry → TcpSettingsFit entry.settings

theorem TcpTableSettingsFit.same_entries {before after : TcpSocks}
    (fit : TcpTableSettingsFit tcp before) (same : after.entries = before.entries) :
    TcpTableSettingsFit tcp after := by
  intro entries read i entry at_
  rw [same] at read
  exact fit read at_

theorem TcpTableSettingsFit.written {before after : TcpSocks} {slot : Usize}
    {entries : Slice sockets.TcpEntry} {next : sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE}
    (entriesLaw : SliceLawful EntriesRef EntriesMut) (fit : TcpTableSettingsFit tcp before)
    (write : (EntriesMut).as_mut before.entries = ok (entries, back))
    (afterEntries : after.entries = back (entries.set_opt slot (some next)))
    (nextFit : TcpSettingsFit next.settings) :
    TcpTableSettingsFit tcp after := by
  obtain ⟨actual, restore, readBefore, native, readBack⟩ := entriesLaw before.entries
  obtain ⟨sameSlice, sameRestore⟩ := Library.ok_pair_inj (native.symm.trans write)
  subst actual
  subst restore
  have written : (entries.set_opt slot (some next)).val = entries.val.set slot.val next := by
    rw [Slice.set_opt_val_eq, list_set_opt_some]
  have readAfter := readBack (entries.set_opt slot (some next)) (by simp [Slice.length, written])
  intro finish read i entry found
  rw [afterEntries] at read
  obtain rfl := Library.ok_inj (read.symm.trans readAfter)
  rw [written, List.getElem?_set] at found
  split at found
  · split at found
    · cases Option.some.inj found
      exact nextFit
    · cases found
  · exact fit readBefore found

private theorem tcpGive_keeps_entries {before after : TcpSocks} {socketName : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : sockets.tcp.TcpSockets.give tcp before socketName setting = ok after) :
    after.entries = before.entries := by
  unfold sockets.tcp.TcpSockets.give sockets.tcp.TcpSockets.mark_input at run
  simp only [Std.bind_ok] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

private theorem tcpGiveEach_keeps_entries {before after : TcpSocks}
    {socketName : fictionet_interface_streams.tcp.TcpName} {old next : sockets.tcp.Settings}
    (run : sockets.tcp.TcpSockets.give_each tcp before socketName old next = ok after) :
    after.entries = before.entries := by
  unfold sockets.tcp.TcpSockets.give_each at run
  obtain ⟨delay, delayRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨ts, tsRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨nagle, nagleRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨hop, hopRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨tos, tosRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨algorithm, algorithmRun, run⟩ := Library.bind_ok_inv run
  obtain ⟨timeout, timeoutRun, run⟩ := Library.bind_ok_inv run
  have delayEq : delay.entries = before.entries := by
    split at delayRun
    · exact tcpGive_keeps_entries delayRun
    · cases Library.ok_inj delayRun
      rfl
  have tsEq : ts.entries = delay.entries := by
    split at tsRun
    · exact tcpGive_keeps_entries tsRun
    · cases Library.ok_inj tsRun
      rfl
  have nagleEq : nagle.entries = ts.entries := by
    split at nagleRun
    · exact tcpGive_keeps_entries nagleRun
    · cases Library.ok_inj nagleRun
      rfl
  have hopEq : hop.entries = nagle.entries := by
    split at hopRun
    · cases Library.ok_inj hopRun
      rfl
    · obtain ⟨_, _, give⟩ := Library.bind_ok_inv hopRun
      exact tcpGive_keeps_entries give
  have tosEq : tos.entries = hop.entries := by
    split at tosRun
    · exact tcpGive_keeps_entries tosRun
    · cases Library.ok_inj tosRun
      rfl
  have algEq : algorithm.entries = tos.entries := by
    split at algorithmRun
    · cases Library.ok_inj algorithmRun
      rfl
    · obtain ⟨_, _, give⟩ := Library.bind_ok_inv algorithmRun
      exact tcpGive_keeps_entries give
  have timeoutEq : timeout.entries = algorithm.entries := by
    split at timeoutRun
    · exact tcpGive_keeps_entries timeoutRun
    · cases Library.ok_inj timeoutRun
      rfl
  have keepEq : after.entries = timeout.entries := by
    split at run
    · obtain ⟨_, interval, keep⟩ := Library.bind_ok_inv run
      exact (tcpGive_keeps_entries keep).trans (tcpGive_keeps_entries interval)
    · cases Library.ok_inj run
      rfl
  exact keepEq.trans (timeoutEq.trans (algEq.trans (tosEq.trans (hopEq.trans
    (nagleEq.trans (tsEq.trans delayEq))))))

private theorem tcpGiveChanged_keeps_entries {before after : TcpSocks}
    {socketName : fictionet_interface_streams.tcp.TcpName} {old next : sockets.tcp.Settings}
    (run : sockets.tcp.TcpSockets.give_changed tcp before socketName old next = ok after) :
    after.entries = before.entries := by
  unfold sockets.tcp.TcpSockets.give_changed at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run
    rfl
  · exact tcpGiveEach_keeps_entries run

/-- A literal setter either leaves the entries alone or writes durations
converted from the options on its actual selected entry. -/
theorem TcpTableSettingsFit.set_options (entriesLaw : SliceLawful EntriesRef EntriesMut)
    {before after : TcpSocks} {handle : sockets.TcpHandle} {options : sockets.tcp.TcpOptions}
    {answer : core.result.Result Unit sockets.tcp.OptionsError}
    (fit : TcpTableSettingsFit tcp before)
    (run : sockets.tcp.TcpSockets.set_options tcp before handle options = ok (answer, after)) :
    TcpTableSettingsFit tcp after := by
  unfold sockets.tcp.TcpSockets.set_options at run
  rcases tcpSocketAt_or_refused entriesLaw before handle with refused | ⟨slot, oldEntry, selected⟩
  · rw [refused, Std.bind_ok] at run
    cases (Library.ok_pair_inj run).2
    exact fit
  · rw [selected.selected, Std.bind_ok] at run
    obtain ⟨⟨hop, invalid⟩, _, run⟩ := Library.bind_ok_inv run
    cases invalid with
    | true =>
      cases (Library.ok_pair_inj run).2
      exact fit
    | false =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨delay, delayRun, run⟩ := Library.bind_ok_inv run
      obtain ⟨timeout, timeoutRun, run⟩ := Library.bind_ok_inv run
      obtain ⟨keep, keepRun, run⟩ := Library.bind_ok_inv run
      let settings : sockets.tcp.Settings :=
        { ack_delay_ms := delay, timestamps := options.timestamps, nagle := options.nagle_enabled,
          hop_limit := hop, tos := options.tos, algorithm := options.congestion_control,
          user_timeout_ms := timeout, keep_alive_ms := keep }
      let next := { oldEntry with settings := settings }
      obtain ⟨entries, read, here⟩ := selected.entryAt
      obtain ⟨_, back, read', writable, _⟩ := entriesLaw before.entries
      obtain rfl := Library.ok_inj (read.symm.trans read')
      have readAt : entries[slot]? = some oldEntry := here
      simp only [writable, Std.bind_ok, Std.uncurry_apply_pair, core.slice.Slice.get_mut, readAt] at run
      have nextFit : TcpSettingsFit next.settings := tcpSettingsFit_given timeoutRun keepRun delayRun
      have written : TcpTableSettingsFit tcp
          { before with entries := back (entries.set_opt slot (some next)) } :=
        fit.written entriesLaw writable rfl nextFit
      obtain ⟨socketName, _, run⟩ := Library.bind_ok_inv run
      cases socketName with
      | none =>
        cases (Library.ok_pair_inj run).2
        exact @written
      | some socketName =>
        obtain ⟨_, gave, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).2
        have finalFit : TcpTableSettingsFit tcp after :=
          written.same_entries (tcpGiveChanged_keeps_entries gave)
        exact @finalFit

/-- Options on a table satisfying the entry invariant return the actual
observed value for every handle. -/
theorem TcpTableSettingsFit.options_returns (entriesLaw : SliceLawful EntriesRef EntriesMut)
    {table : TcpSocks} (fit : TcpTableSettingsFit tcp table) (handle : sockets.TcpHandle) :
    ∃ answer, sockets.tcp.TcpSockets.options tcp table handle = ok answer ∧
      TcpOptionsObserved tcp table handle answer := by
  apply tcpSockets_options_returns entriesLaw table handle
  intro slot entry selected
  obtain ⟨_, read, at_⟩ := selected.entryAt
  exact fit read at_

private def tcpSettingsPrefixFit (entries : Slice sockets.TcpEntry) (bound : Nat) : Prop :=
  ∀ {i : Nat} {entry : sockets.TcpEntry}, i < bound →
    entries.val[i]? = some entry → TcpSettingsFit entry.settings

private theorem tcpEntriesMatch_tail {rows pos : Usize} {before after : Slice sockets.TcpEntry}
    (run : sockets.tcp.TcpSockets.entries_match_loop rows before pos = ok after)
    (count : before.length = rows.val) (fit : tcpSettingsPrefixFit before pos.val) :
    after.length = rows.val ∧ tcpSettingsPrefixFit after after.length := by
  revert run count fit
  refine sockets.tcp.TcpSockets.entries_match_loop.fixpoint_induct rows
    (motive := fun f => ∀ before pos after, f before pos = ok after →
      before.length = rows.val → tcpSettingsPrefixFit before pos.val →
      after.length = rows.val ∧ tcpSettingsPrefixFit after after.length)
    (Loop.answers_admissible2 _) ?_ before pos after
  intro recur ih before pos after run count fit
  dsimp only at run
  by_cases inside : pos < rows
  · rw [ite_eq_left inside] at run
    obtain ⟨updated, write, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
    have insideSlice : pos.val < before.length := by rw [count]; exact inside
    obtain ⟨result, actual, replace⟩ := Library.ok_of_spec
      (Slice.update_spec before pos sockets.TcpEntry.EMPTY insideSlice)
    obtain rfl := Library.ok_inj (actual.symm.trans write)
    have count' : result.length = rows.val := by
      change result.val.length = rows.val
      rw [replace, Slice.set_val_eq, List.length_set]
      exact count
    have step : next.val = pos.val + 1 := by
      have sum := UScalar.add_equiv pos 1#usize
      rw [advance] at sum
      exact sum.2.1
    refine ih result next after run count' ?_
    intro i entry within read
    rw [replace, Slice.set_val_eq] at read
    by_cases same : i = pos.val
    · subst i
      rw [List.getElem?_set_self insideSlice] at read
      cases Option.some.inj read
      rw [sockets.TcpEntry.EMPTY]
      exact tcpSettingsFit_new
    · rw [List.getElem?_set_ne (Ne.symm same)] at read
      exact fit (by omega) read
  · rw [ite_eq_right inside] at run
    obtain rfl := Library.ok_inj run
    refine ⟨count, ?_⟩
    intro i entry within read
    have outside : ¬ pos.val < rows.val := inside
    exact fit (by rw [count] at within; omega) read

/-- The successful native entry initialization resets every position. -/
theorem tcpTableSettingsFit_entries_match (entriesLaw : SliceLawful EntriesRef EntriesMut)
    {before after : TcpSocks}
    (run : sockets.tcp.TcpSockets.entries_match tcp before = ok (true, after)) :
    TcpTableSettingsFit tcp after := by
  unfold sockets.tcp.TcpSockets.entries_match at run
  obtain ⟨count, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨entries, back⟩, written, run⟩ := Library.bind_ok_inv run
  obtain ⟨actual, restore, _, native, readBack⟩ := entriesLaw before.entries
  have writeEq := Library.ok_pair_inj (native.symm.trans written)
  obtain ⟨sameEntries, sameBack⟩ := writeEq
  subst actual
  subst restore
  change (if (entries.len != count) = true then _ else _) = ok (true, after) at run
  split at run
  · cases (Library.ok_pair_inj run).1
  · rename_i noMismatch
    have same : Slice.len entries = count := by
      by_contra h
      exact noMismatch (by simp [h])
    obtain ⟨fresh, reset, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    have oldCount : entries.length = count.val := congrArg (fun x : Usize => x.val) same
    have vacuous : tcpSettingsPrefixFit entries (0#usize : Usize).val := by
      intro i entry smaller at_
      have zero : (0#usize : Usize).val = 0 := rfl
      omega
    obtain ⟨newCount, fit⟩ := tcpEntriesMatch_tail reset oldCount vacuous
    have read := readBack fresh (newCount.trans oldCount.symm)
    intro viewed viewedRun i item at_
    obtain rfl := Library.ok_inj (viewedRun.symm.trans read)
    exact fit (List.getElem?_eq_some_iff.mp at_).choose at_

/-- An actual successful public SocketSet constructor establishes the
native duration read bound on both memory forms. -/
theorem socketSet_new_tcp_settings_fit
    {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {id : U32} {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpLayer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (entriesLaw : SliceLawful EntriesRef EntriesMut)
    (constructed : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpLayer, udpEntries) caps =
      ok (.Ok ss)) :
    TcpTableSettingsFit tcp ss.tcp := by
  unfold sockets.SocketSet.new sockets.tcp.TcpSockets.new sockets.udp.UdpSockets.new at constructed
  simp only [Std.bind_ok] at constructed
  obtain ⟨⟨tcpMatch, tcpReady⟩, tcpRan, constructed⟩ := Library.bind_ok_inv constructed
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
        intro entries read i entry at_
        exact (tcpTableSettingsFit_entries_match entriesLaw tcpRan) read at_

#print axioms TcpTableSettingsFit.set_options
#print axioms TcpTableSettingsFit.options_returns
#print axioms socketSet_new_tcp_settings_fit

end StackGlue.Poll
