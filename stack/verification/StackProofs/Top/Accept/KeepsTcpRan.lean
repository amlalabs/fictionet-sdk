import StackProofs.Top.Accept.GivenOfHeld
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Accept.TcpRowWritten
import StackProofs.Top.Glue.PollTcpOpenRefusedCalls
import StackProofs.Top.Glue.PollTcpTableRanOpenEntries
import TcpLayer.Top.Calls.HostCounts
import TcpLayer.Top.Join.SettleCount

/-! # The ledger after a call on the TCP table

What the step laws of the TCP calls share. `StandsWith.keeps_tcp`: the ledger stands after the call, given its TCP part.
`StandsWith.keeps_written`: the same for a call that wrote the row of one handle, given what is true of that handle.
`StandsWith.keeps_opened`: the same for a call that opened a connection on the row (`connect`), and
`StandsWith.keeps_listening` for one that did so by `listen`.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (NumbersWithin TcpSettleCall TcpSettleAnswer opensCall)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {o : Offsets} {s : Settings}
  {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {g base told : Program} {r : Records}
  {step : Step} {items : List UdpItem} {tcpNow : Nat} {steps : List TcpLayerTopJoin.TcpSettleEv}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {opens : Usize → Prop} {timed : Bool} {handle : sockets.TcpHandle}

/-! ## What the call showed -/

/-- Extract the host-call step from `PublicCall.Saw` for any call on the TCP table. -/
theorem saw_tcp_step (saw : call.Saw m next seen) (has : call.TcpCallsOf calls) :
    ∃ calls steps, call.TcpCallsOf calls ∧ (calls = [] → steps = []) ∧
      next = m.tcpRan steps calls ∧ seen = tcpRanSeen steps calls := by
  rcases saw.cases has.no_poll with ⟨_, _, noTcp, _, _⟩ | hTcp | ⟨_, hUdp, _, _⟩ | hSet | hMade
  · exact (noTcp calls has).elim
  · exact hTcp
  · exact (has.not_udp m _ hUdp).elim
  · exact (hSet.no_tcp calls has).elim
  · exact (has.not_made hMade).elim

/-- The records of a call on the TCP table are those of its host calls. -/
theorem saw_tcp_records (saw : call.Saw m next seen) (has : call.TcpCallsOf calls)
    (read : UdpItemsOf (PublicObservation.udps seen) items) : ∃ steps, next = m.tcpRan steps calls ∧
      recordsSeen seen items = { tcpLog := steps, tcpEvents := tcpHostEvents calls } := by
  obtain ⟨_, steps, has', -, rfl, rfl⟩ := saw_tcp_step saw has
  obtain rfl := has'.unique has
  obtain rfl := no_items read (udps_tcpRanSeen steps _)
  exact ⟨steps, rfl, recordsSeen_tcpRanSeen steps _⟩

/-- A call on the TCP table is no poll, takes nothing from the device, and leaves no poll settled. -/
private theorem tcp_step_quiet (has : call.TcpCallsOf calls) (shown : StepOf call step) :
    step.noPoll ∧ polls step.call = false ∧ step.read = [] ∧
      ∀ (g : Program) (r more : Records) (t : Nat), (g.after o s step r more t).settledAt = none := by
  have said := shown.said
  obtain ⟨_, -, -, device⟩ := shown.device
  cases call <;> first
    | exact (has : False).elim
    | exact ⟨by simp [Step.noPoll, said, shownBy], by simp [polls, said, shownBy], device.1,
        fun _ _ _ _ => by simp [Program.after, said, shownBy]⟩

/-! ## The host calls -/

/-- Host calls that leave the number of TCP's rows. -/
def KeepCountCall : TcpSettleCall → Prop
  | .inl (.OpenPassive .., _) | .inl (.OpenActive .., _) | .inl (.Set .., _)
  | .inl (.Abort .., _) | .inl (.Close .., _) | .inl (.Release .., _) | .inr (.inl _) | .inr (.inr ()) => True
  | _ => False

theorem tcpHostRan_keeps_count {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {laws : TcpLayerTopInv.TcpStorageLaws mem} {mtu : U32} {now : U64} {host last : fictionet_layer_tcp.Tcp TM B G C O}
    (ran : TcpHostRan mem laws mtu opens timed now host calls last) (counts : ∀ c ∈ calls, KeepCountCall c.1) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count last.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count host.rows := by
  induction ran with
  | nil _ => rfl
  | @call _ _ _ question _ _ _ _ ran _ ih =>
    refine (ih fun c mem => counts c (List.mem_cons_of_mem _ mem)).trans ?_
    have counts := counts _ (List.mem_cons_self ..)
    unfold TcpLayerTopJoin.tcpHostApiWithSettleOn at ran
    rcases question with ⟨call, _⟩ | _ | ⟨⟩ <;> simp only at ran <;>
      obtain ⟨⟨_, _⟩, asked, ran⟩ := Library.bind_ok_inv ran <;> obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
    · cases call with
      | OpenPassive => exact TcpTop.host_call_open_passive_keeps_count laws asked
      | OpenActive => exact TcpTop.host_call_open_active_keeps_count laws asked
      | Set => exact TcpTop.host_call_set_keeps_count laws asked
      | Abort => exact TcpTop.host_call_abort_keeps_count laws asked
      | Close => exact TcpTop.host_call_close_keeps_count laws asked
      | Release => exact TcpTop.host_call_release_keeps_count laws asked
      | _ => exact counts.elim
    · exact TcpTop.settle_keeps_count laws asked
    · exact TcpTop.pull_report_at_keeps_count laws asked
  | rows same _ ih => exact (ih counts).trans same.count
  | room held _ ih => exact (ih counts).trans held.count
  | sent | received => exact (counts _ (List.mem_cons_self ..)).elim

/-- The table has its places after host calls that leave the number of TCP's rows. -/
theorem TcpPlaces.ran {one two : p.TcpTable} {mtu : U32} (places : TcpPlaces s one)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer mtu opens timed one calls two)
    (counts : ∀ c ∈ calls, KeepCountCall c.1)
    (length : ∃ es, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref two.entries = ok es ∧
      es.length = s.tcpPlaces) : TcpPlaces s two := by
  obtain ⟨⟨n, rows, count⟩, -, small⟩ := places
  refine ⟨⟨n, ?_, count⟩, length, small⟩
  unfold sockets.tcp.TcpSockets.rows fictionet_layer_tcp.Tcp.memory at rows ⊢
  simp only [lift, Std.bind_ok] at rows ⊢
  exact (tcpHostRan_keeps_count ran.ran counts).trans rows

theorem TcpRowWritten.places {set set' : p.Sockets} {old new : sockets.TcpEntry}
    (written : TcpRowWritten set set' handle calls old new) (places : TcpPlaces s set.tcp) :
    ∃ es, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set'.tcp.entries = ok es ∧
      es.length = s.tcpPlaces := by
  obtain ⟨-, ⟨_, read, count⟩, -⟩ := places
  obtain ⟨_, es', read', left, length⟩ := written.length
  cases Library.ok_inj (read.symm.trans read')
  exact ⟨es', left, length.trans count⟩

/-- A host call of a call on the row `slot` that receives nothing: it leaves the number of rows, sets options on that
row alone, and changes who holds no other. -/
structure OnRow (slot : Usize) (c : TcpSettleCall × TcpSettleAnswer) : Prop where
  counts : KeepCountCall c.1
  sets : ∀ n setting data, c.1 = .inl (.Set n setting, data) → n.row = slot
  within : NumbersWithin (· = slot) c.1 c.2

/-- The host calls of a call that opened the connection `nm` on the row `slot`. -/
private theorem onRow_of_open {slot : Usize} {nm : TcpName} {asked : TcpHostCall}
    {pre post : List (TcpSettleCall × TcpSettleAnswer)}
    (split : calls = pre ++ [(.inl (asked, tcpNoOctets), .inl (.Named nm, []))] ++ post)
    (opening : opensCall asked = true) (onRow : nm.row = slot)
    (unopened : ∀ c ∈ pre, TcpUnopened (opensCall · = true) slot c)
    (given : ∀ c ∈ post, ∃ setting answer, c = (.inl (.Set nm setting, tcpNoOctets), .inl (answer, [])))
    (within : ∀ c ∈ calls, NumbersWithin (· = slot) c.1 c.2) : ∀ c ∈ calls, OnRow slot c := by
  have counts {call data} (opening : opensCall call = true) : KeepCountCall (.inl (call, data)) := by
    cases call <;> first | trivial | cases opening
  intro c mem
  have here := within c mem
  rw [split] at mem
  rcases List.mem_append.mp mem with early | late
  · rcases List.mem_append.mp early with early | is
    · have unopened := unopened c early
      refine ⟨?_, fun n setting data is => (unopened.not_set (fun _ => id) n setting data is).elim, here⟩
      cases unopened with
      | pull | abort => trivial
      | refused opening => exact counts opening
    · cases List.mem_singleton.mp is
      exact ⟨counts opening, fun _ _ _ is => by cases is; cases opening, here⟩
  · obtain ⟨_, _, rfl⟩ := given c late
    exact ⟨trivial, fun _ _ _ is => by cases is; exact onRow, here⟩

/-! ## The ledger -/

/-- **The step of the ledger for a call on the TCP table**, given its TCP part with the reports of the call written
in. -/
theorem StandsWith.keeps_tcp (stands : StandsWith o s n before m g r) (has : call.TcpCallsOf calls)
    (shown : StepOf call step)
    (tells : Tells o s (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } g told step)
    (clock : TcpClock g step tcpNow) (udp : after.sockets.udp = before.sockets.udp)
    (now : after.sockets.tcp.now = before.sockets.tcp.now) (sameUdp : Program.SameUdp g told)
    (table : TcpTableOf o s after.sockets (told.reported (tcpHostEvents calls))
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })) :
    ProgramOf o s after
      (told.after o s step (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
        { tcpLog := steps, tcpEvents := tcpHostEvents calls } tcpNow)
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) := by
  obtain ⟨noPoll, unpolled, noFrame, unsettled⟩ := tcp_step_quiet (o := o) (s := s) has shown
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, unpolled] using clock
  have held : SettingsHeld after _ := .step (r' := r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
    (tcpNow := g.tcpNow) stands.reached stands.settings shown tells
  have same := Program.after_reported o s told step (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
    { tcpLog := steps, tcpEvents := tcpHostEvents calls } g.tcpNow noPoll noFrame fun _ => rfl
  have toldUdp : Program.SameUdp g (told.reported (tcpHostEvents calls)) := { sameUdp with }
  obtain ⟨_, ran, at_, -⟩ := shown.device
  exact stands.program.frame_tcp_records udp (List.append_nil _) (List.append_nil _) (List.append_nil _)
    (toldUdp.then same) (table.same same) held.limit held.anyIp ⟨_, ran, at_⟩ ⟨_, shown.addressing, rfl⟩ held.givenOf
    (stands.program.tcpNow.trans (congrArg UScalar.val now).symm)
    fun _ last => nomatch (unsettled _ _ _ _).symm.trans last

/-- **The step of the ledger for a call that wrote the row of one handle.** `mid` is the table the row was written in, and
`base` the ledger of it: what stood before the call, or that with a row added for the handle. `here` is what the law of
the call shows: that what it told of the handle is true. -/
theorem StandsWith.keeps_written {mid : p.Sockets} {old new : sockets.TcpEntry}
    (stands : StandsWith codeOffsets s n before m g r) (reached : PublicReached p after (m.tcpRan steps calls))
    (has : call.TcpCallsOf calls)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (onRow : ∀ c ∈ calls, OnRow (UScalar.cast .Usize handle.row) c) (shown : StepOf call step)
    (tells : Tells codeOffsets s (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } g told step)
    (clock : TcpClock g step tcpNow) (udp : after.sockets.udp = before.sockets.udp)
    (sameUdp : Program.SameUdp g told)
    (table : TcpTableOf codeOffsets s mid base r) (alike : Program.SameOthers handle g base)
    (written : TcpRowWritten mid after.sockets handle calls old new) (same : Program.SameOthers handle base told)
    (rows : told.tcpRows = base.tcpRows) (once : told.tcps.Nodup)
    (here : TcpHandleHeld codeOffsets s after.sockets told
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) handle calls new) :
    ProgramOf codeOffsets s after
      (told.after codeOffsets s step (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
        { tcpLog := steps, tcpEvents := tcpHostEvents calls } tcpNow)
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) := by
  refine stands.keeps_tcp has shown tells clock udp ran.2.2 sameUdp (table.written written
    (stands.program.tcpPlaces.ran ran (fun c mem => (onRow c mem).counts) (written.places table.tcpPlaces)) same rows once
    here rfl (fun c mem => (onRow c mem).sets) (fun k nm ne over has => ?_) fun k ne => ?_)
  · rw [same.over k ne, alike.over k ne] at over
    rw [same.nm k ne, alike.nm k ne] at has
    exact stands.over_after reached ran rfl rfl over has
  · rw [same.nm k ne, alike.nm k ne, same.shown k ne, alike.shown k ne]
    refine stands.shown_after reached ran rfl rfl (fun nm has c mem => (onRow c mem).within.mono fun _ on same_ => ?_)
      fun _ _ _ _ _ _ mem => (onRow _ mem).counts.elim
    exact table.others_apart ((table.tcps handle).mpr ⟨_, written.was⟩) ne ((alike.nm k ne).trans has)
      (same_.symm.trans on)

/-- What an OPEN on the handle changes of the ledger. -/
private theorem Program.opened_others (g : Program) (h : sockets.TcpHandle) (nm : TcpName)
    (listens : Option sockets.ListenEndpoint) : Program.SameOthers h g (g.opened h nm listens) := by
  constructor <;> intro k ne <;> simp_all [Program.opened, put]

/-- **The step of the ledger for a call that opened a connection on the row of one handle.** `mid` and `base` are as in
`StandsWith.keeps_written`. -/
theorem StandsWith.keeps_opened {mid : p.Sockets} {old : sockets.TcpEntry} {before_ : Option TcpName}
    {nm nm' : TcpName} {listens : Option sockets.ListenEndpoint} {dials : List Dial} {asked asked' : TcpHostCall}
    {pre post : List (TcpSettleCall × TcpSettleAnswer)}
    (stands : StandsWith codeOffsets s n before m g r) (reached : PublicReached p after (m.tcpRan steps calls))
    (has : call.TcpCallsOf calls)
    (ran : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (within : ∀ c ∈ calls, NumbersWithin (· = UScalar.cast .Usize handle.row) c.1 c.2) (shown : StepOf call step)
    (tells : Tells codeOffsets s (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } g told step)
    (clock : TcpClock g step tcpNow) (udp : after.sockets.udp = before.sockets.udp)
    (sameUdp : Program.SameUdp g base)
    (table : TcpTableOf codeOffsets s mid base r) (alike : Program.SameOthers handle g base)
    (split : calls = pre ++ [(.inl (asked, tcpNoOctets), .inl (.Named nm, []))] ++ post)
    (opening : opensCall asked = true) (onRow : nm.row = UScalar.cast .Usize handle.row)
    (unopened : ∀ c ∈ pre, TcpUnopened (opensCall · = true) (UScalar.cast .Usize handle.row) c)
    (given : ∀ c ∈ post, ∃ setting answer, c = (.inl (.Set nm setting, tcpNoOctets), .inl (answer, [])))
    (written : TcpRowWritten mid after.sockets handle calls old { old with
      opened := some nm.generation, listen := listens.getD ⟨none, 0#u16⟩, icmp := none, abandoned := 0#u64,
      room := 0#usize })
    (toldIs : told = { base.opened handle nm' listens with dials })
    (once : OpensOnce (userCalls (tcpHostEvents calls)) before_ asked' nm')
    (runs : RunsWith (userCalls (r.tcpEvents ++ tcpHostEvents calls)) nm' (told.options handle)) :
    ProgramOf codeOffsets s after
      (told.after codeOffsets s step (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
        { tcpLog := steps, tcpEvents := tcpHostEvents calls } tcpNow)
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) := by
  obtain ⟨-, rfl⟩ := once.eq_of_mem (split ▸ mem_userCalls_open opening)
  subst toldIs
  have held : handle ∈ base.tcps := (table.tcps handle).mpr ⟨_, written.was⟩
  have was := table.tcp handle old written.was
  refine stands.keeps_written reached has ran (onRow_of_open split opening onRow unopened given within) shown tells clock
    udp { sameUdp with } table alike written { base.opened_others handle nm' listens with } rfl table.tcpOnce
    { kept := fun _ => ⟨written.was.2.2,
        { named := was.named
          nm := by rw [← onRow]; simp [Program.opened, put]
          listens := by simp [Program.opened, put]
          icmp := by simp [Program.opened, put]
          abandoned := by simp [Program.opened, put]
          options := was.options
          room := by simp [Program.opened, put] }⟩
      gone := fun not_ => (not_ held).elim
      unreported := fun nm has => ?_
      over := fun over _ => by simp [Program.opened, put] at over
      shown := fun some_ => by simp [Program.opened, put] at some_
      runs := fun nm has => ?_ }
  all_goals obtain rfl : nm' = nm := by simpa [Program.opened, put] using has
  · exact stands.not_reported ran split opening given
  · exact runs

/-- The same where the connection was opened by `listen`. -/
theorem StandsWith.keeps_listening {mid : p.Sockets} {before_ : Option TcpName} {nm : TcpName}
    {endpoint : sockets.ListenEndpoint} {asked : TcpHostCall}
    (stands : StandsWith codeOffsets s n before m g r) (reached : PublicReached p after (m.tcpRan steps calls))
    (has : call.TcpCallsOf calls)
    (made : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens timed before.sockets.tcp calls after.sockets.tcp)
    (shown : StepOf call step)
    (tells : Tells codeOffsets s (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } g told step)
    (clock : TcpClock g step tcpNow) (udp : after.sockets.udp = before.sockets.udp)
    (sameUdp : Program.SameUdp g base)
    (table : TcpTableOf codeOffsets s mid base r) (alike : Program.SameOthers handle g base) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp mid.tcp handle endpoint = ok (.Ok (), after.sockets.tcp))
    (named : tcpListenCalls p.tcp mid.tcp handle endpoint = ok calls)
    (toldIs : told = base.opened handle nm (some endpoint))
    (once : OpensOnce (userCalls (tcpHostEvents calls)) before_ asked nm)
    (runs : RunsWith (userCalls (r.tcpEvents ++ tcpHostEvents calls)) nm (told.options handle)) :
    ProgramOf codeOffsets s after
      (told.after codeOffsets s step (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
        { tcpLog := steps, tcpEvents := tcpHostEvents calls } tcpNow)
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) := by
  obtain ⟨-, ⟨es, entries, -⟩, -⟩ := table.tcpPlaces
  obtain ⟨-, -, -, epoch, slot, nm', bound, es', pre, post, row, onRow, -, -, entries', length, here, others, split,
    first, given, -⟩ := public_tcp_listen_ok_entries p.storage.tcpEntries ran named entries
  obtain rfl := tcp_row_of_slot row
  obtain ⟨old, was, written⟩ := TcpRowWritten.of_entries minted row entries entries' length others epoch
  obtain ⟨_, again, listened⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := (· = UScalar.cast .Usize handle.row)) (timed := true) p.storage.tcpLayer.rows (fun _ => tcp_row_of_slot) ran
  cases Library.ok_inj (named.symm.trans again)
  exact stands.keeps_opened reached has made listened.1.within shown tells clock udp sameUdp table alike split rfl onRow
    (fun c mem => tcpUnopened_iff.mpr ((first c mem).imp_right (.imp_left fun ⟨e, is⟩ => ⟨_, e, rfl, is⟩))) given
    (written _ (here old was) rfl) toldIs once runs

#print axioms tcpHostRan_keeps_count
#print axioms StandsWith.keeps_tcp
#print axioms StandsWith.keeps_written
#print axioms StandsWith.keeps_opened
#print axioms StandsWith.keeps_listening

end StackAccept
