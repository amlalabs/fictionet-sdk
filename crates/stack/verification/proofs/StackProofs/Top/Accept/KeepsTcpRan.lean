import StackProofs.Top.Accept.GivenOfHeld
import StackProofs.Top.Accept.RunsAfter
import StackProofs.Top.Accept.TcpRowWritten
import StackProofs.Top.Glue.PollTcpOpenRefusedCalls
import StackProofs.Top.Glue.PollTcpTableRanOpenEntries

/-! # The ledger after a call on the TCP table

What the step laws of the TCP calls share. `StandsWith.keeps_tcp`: the ledger stands after the call, given its TCP part.
`StandsWith.keeps_written`: the same for a call that wrote the row of one handle, given what is true of that handle.
`StandsWith.keeps_opened`: the same for a call that opened a connection on the row (`connect`), and
`StandsWith.keeps_listening` for one that did so by `listen`.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (NumbersWithin TcpSettleCall TcpSettleAnswer opensCall)
open TcpProtoSpec.HostCalls (toHostLog toHostLog_append)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {o : Offsets} {s : Settings}
  {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {g base told : Program} {r : Records}
  {step : Step} {items : List UdpItem} {tcpNow : Nat} {steps : List TcpLayerTopJoin.TcpSettleEv}
  {calls : List (TcpSettleCall × TcpSettleAnswer)} {opens opens' : Usize → Prop}
  {handle : sockets.TcpHandle}

/-! ## What the call showed -/

/-- The records of a call on the TCP table are those of its host calls. -/
theorem saw_tcp_records (saw : call.Saw m next seen) (has : call.TcpCallsOf calls)
    (read : UdpItemsOf (PublicObservation.udps seen) items) : ∃ steps, next = m.tcpRan steps calls ∧
      recordsSeen seen items = { tcpLog := steps, tcpEvents := tcpHostEvents calls } := by
  obtain ⟨steps, -, -, rfl, rfl⟩ := saw.of_tcp has
  obtain rfl := no_items read (udps_tcpRanSeen steps _)
  exact ⟨steps, rfl, recordsSeen_tcpRanSeen steps _⟩

/-- A call on the TCP table is no poll, takes nothing from the device, and leaves no poll settled. -/
private theorem tcp_step_quiet (has : call.TcpCallsOf calls) (shown : StepOf call step) :
    step.noPoll ∧ setsTcpClock step.call = false ∧ step.read = [] ∧
      ∀ (g : Program) (r more : Records) (t : Nat), (g.after o s step r more t).settledAt = none := by
  have said := shown.said
  obtain ⟨_, -, -, device⟩ := shown.device
  cases call <;> first
    | exact (has : False).elim
    | exact ⟨by simp [Step.noPoll, said, shownBy], by simp [setsTcpClock, polls, said, shownBy], device.1,
        fun _ _ _ _ => by simp [Program.after, said, shownBy]⟩

/-! ## The host calls -/

/-- A host call of a call on the row `slot`: it sets options on that row alone, receives on that row alone, and changes
who holds no other. -/
structure OnRow (slot : Usize) (c : TcpSettleCall × TcpSettleAnswer) : Prop where
  sets : ∀ n setting data, c.1 = .inl (.Set n setting, data) → n.row = slot
  receives : ∀ n count data, c.1 = .inl (.ReceiveRead n count, data) → n.row = slot
  within : NumbersWithin (· = slot) c.1 c.2

/-- A host call that opened nothing. -/
theorem _root_.StackGlue.Poll.TcpUnopened.onRow {slot : Usize} {aborts : Prop} {c : TcpSettleCall × TcpSettleAnswer}
    (unopened : TcpUnopened (opensCall · = true) slot aborts c) : OnRow slot c where
  sets n setting data is := (unopened.not_set n setting data is).elim
  receives := by
    cases unopened with
    | pull | abort => nofun
    | refused opening => exact fun _ _ _ is => by cases is; cases opening
  within := unopened.numbers

/-- A settlement of the row `slot`. -/
def Settles (slot : Usize) (c : TcpSettleCall × TcpSettleAnswer) : Prop :=
  ∃ sizes did, c = (.inr (.inl (slot, sizes)), .inr (.inl did))

theorem Settles.onRow {slot : Usize} {c : TcpSettleCall × TcpSettleAnswer} : Settles slot c → OnRow slot c := by
  rintro ⟨_, did, rfl⟩
  exact ⟨nofun, nofun, by cases did <;> trivial⟩

/-- Settlements are no calls of TCP's user. -/
theorem userCalls_settles {early : List (TcpSettleCall × TcpSettleAnswer)} (settles : ∀ c ∈ early, ∃ slot, Settles slot c) :
    userCalls (tcpHostEvents early) = [] := by
  induction early with
  | nil => rfl
  | cons c rest ih =>
    obtain ⟨_, _, _, rfl⟩ := settles c (.head _)
    exact ih fun c mem => settles c (.tail _ mem)

/-- Settlements of the row before the calls leave the entries. -/
theorem TcpRowWritten.settled {set set' : p.Sockets} {host} {old new : sockets.TcpEntry}
    {early late : List (TcpSettleCall × TcpSettleAnswer)} {slot : Usize} (settles : ∀ c ∈ early, Settles slot c)
    (written : TcpRowWritten { set with tcp := { set.tcp with host } } set' handle late old new) :
    TcpRowWritten set set' handle (early ++ late) old new :=
  { written with
    others := fun row e ne => (written.others row e ne).trans (exists_congr fun was => and_congr_right fun _ => by
      rw [tcpEntryAfterCalls_append, tcpEntryAfterCalls_of_no_reports (calls := early) _ was fun c mem _ is => by
        obtain ⟨_, _, rfl⟩ := settles c mem
        cases is]) }

/-- The host calls of a call that opened the connection `nm` on the row `slot`. -/
private theorem onRow_of_open {slot : Usize} {nm : TcpName} {asked : TcpHostCall}
    {pre post : List (TcpSettleCall × TcpSettleAnswer)}
    (split : calls = pre ++ [(.inl (asked, tcpNoOctets), .inl (.Named nm, []))] ++ post)
    (opening : opensCall asked = true) (onRow : nm.row = slot)
    (first : ∀ c ∈ pre, OnRow slot c)
    (given : ∀ c ∈ post, ∃ setting answer, c = (.inl (.Set nm setting, tcpNoOctets), .inl (answer, [])))
    (within : ∀ c ∈ calls, NumbersWithin (· = slot) c.1 c.2) : ∀ c ∈ calls, OnRow slot c := by
  intro c mem
  have here := within c mem
  rw [split] at mem
  rcases List.mem_append.mp mem with early | late
  · rcases List.mem_append.mp early with early | is
    · exact first c early
    · cases List.mem_singleton.mp is
      exact ⟨fun _ _ _ is => (by cases is; cases opening), fun _ _ _ is => (by cases is; cases opening), here⟩
  · obtain ⟨_, _, rfl⟩ := given c late
    exact ⟨fun _ _ _ is => by cases is; exact onRow, nofun, here⟩

/-! ## The ledger -/

/-- **The step of the ledger for a call on the TCP table**, given its TCP part with the reports of the call written
in. -/
theorem StandsWith.keeps_tcp (stands : StandsWith o s n before m g r) (has : call.TcpCallsOf calls)
    (shown : StepOf call step)
    (tells : TellsOne o s r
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
    { tcpLog := steps, tcpEvents := tcpHostEvents calls } g.tcpNow noPoll noFrame fun _ _ => rfl
  have toldUdp : Program.SameUdp g (told.reported (tcpHostEvents calls)) := { sameUdp with }
  obtain ⟨_, ran, at_, -⟩ := shown.device
  exact stands.program.frame_tcp_records udp (List.append_nil _) (List.append_nil _)
    (toldUdp.then same) (table.same same.sameTcp) held.limit held.anyIp ⟨_, ran, at_⟩ ⟨_, shown.addressing, rfl⟩
    held.givenOf
    (stands.program.tcpNow.trans (congrArg UScalar.val now).symm)
    fun _ last => nomatch (unsettled _ _ _ _).symm.trans last

/-- **The step of the ledger for a call that wrote the row of one handle.** `mid` is the table the row was written in, and
`base` the ledger of it: what stood before the call, or that with a row added for the handle. `here` is what the law of
the call shows: that what it told of the handle is true. -/
theorem StandsWith.keeps_written {mid : p.Sockets} {old new : sockets.TcpEntry}
    (stands : StandsWith codeOffsets s n before m g r) (reached : PublicReached p after (m.tcpRan steps calls))
    (has : call.TcpCallsOf calls)
    (ran : TcpGrewRan p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls after.sockets.tcp)
    (from_ : TcpTableFrom p s r mid.tcp)
    (wrote : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens' mid.tcp calls after.sockets.tcp)
    (onRow : ∀ c ∈ calls, OnRow (UScalar.cast .Usize handle.row) c) (shown : StepOf call step)
    (tells : TellsOne codeOffsets s r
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
  refine stands.keeps_tcp has shown tells clock udp ran.now sameUdp (table.written written
    ((from_.live stands.holds).heldBut_of wrote fun c mem => (onRow c mem).within)
    same rows once
    here rfl (fun c mem => (onRow c mem).sets) (fun k nm ne over has => ?_) (fun k ne => ?_)
    fun k e nm ne named has => ?_)
  · rw [same.over k ne, alike.over k ne] at over
    rw [same.nm k ne, alike.nm k ne] at has
    exact stands.over_after reached ran rfl rfl over has
  · rw [same.nm k ne, alike.nm k ne, same.shown k ne, alike.shown k ne]
    have apart {nm} (has : g.nm k = some nm) : nm.row ≠ UScalar.cast .Usize handle.row :=
      table.others_apart ((table.tcps handle).mpr ⟨_, written.was⟩) ne ((alike.nm k ne).trans has)
    exact stands.shown_after reached ran rfl rfl (taken := [])
      (fun nm has c mem => (onRow c mem).within.mono fun place on (same : place = nm.row) =>
        apart has (same.symm.trans on))
      fun _ has => gave_nothing fun _ _ _ _ mem is => apart has (is ▸ (onRow _ mem).receives _ _ _ rfl)
  · rw [same.nm k ne] at has
    rw [same.shown k ne]
    exact (table.ahead k e nm named has).ran from_ stands.holds wrote (List.prefix_append _ _) fun _ _ _ _ mem is =>
      table.others_apart ((table.tcps handle).mpr ⟨_, written.was⟩) ne has
        (is.symm.trans ((onRow _ mem).receives _ _ _ rfl))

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
    (ran : TcpGrewRan p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls after.sockets.tcp)
    (from_ : TcpTableFrom p s r mid.tcp)
    (wrote : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens' mid.tcp calls after.sockets.tcp)
    (within : ∀ c ∈ calls, NumbersWithin (· = UScalar.cast .Usize handle.row) c.1 c.2) (shown : StepOf call step)
    (tells : TellsOne codeOffsets s r
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } g told step)
    (clock : TcpClock g step tcpNow) (udp : after.sockets.udp = before.sockets.udp)
    (sameUdp : Program.SameUdp g base)
    (table : TcpTableOf codeOffsets s mid base r) (alike : Program.SameOthers handle g base)
    (split : calls = pre ++ [(.inl (asked, tcpNoOctets), .inl (.Named nm, []))] ++ post)
    (opening : opensCall asked = true) (onRow : nm.row = UScalar.cast .Usize handle.row)
    (first : ∀ c ∈ pre, OnRow (UScalar.cast .Usize handle.row) c)
    (given : ∀ c ∈ post, ∃ setting answer, c = (.inl (.Set nm setting, tcpNoOctets), .inl (answer, [])))
    (written : TcpRowWritten mid after.sockets handle calls old { old with
      opened := some nm.generation, listen := listens.getD ⟨none, 0#u16⟩, icmp := none, abandoned := 0#u64,
      room := 0#usize, shown := 0#usize })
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
  refine stands.keeps_written reached has ran from_ wrote (onRow_of_open split opening onRow first given within)
    shown tells clock udp { sameUdp with } table alike written { base.opened_others handle nm' listens with } rfl table.tcpOnce
    { kept := fun _ => ⟨written.was.2.2,
        { named := was.named
          nm := by rw [← onRow]; simp [Program.opened, put]
          listens := by simp [Program.opened, put]
          icmp := by simp [Program.opened, put]
          abandoned := by simp [Program.opened, put]
          options := was.options
          room := by simp [Program.opened, put]
          dated := fun some_ => (some_ rfl).elim
          follows := was.follows }⟩
      gone := fun not_ => (not_ held).elim
      unreported := fun nm has => ?_
      over := fun over _ => by simp [Program.opened, put] at over
      shown := fun some_ => by simp [Program.opened, put] at some_
      ahead := fun nm has => .of_whole ?_ ?_
      runs := fun nm has => ?_ }
  all_goals obtain rfl : nm' = nm := by simpa [Program.opened, put] using has
  · exact stands.not_reported ran split opening given
  · obtain ⟨_, _, _, _, _, _, _, entry⟩ := TcpTop.opened_entry (nm := nm') (out := [])
      (tcpRel_of_reached stands.reached stands.records stands.holds) (rel_ran stands.records stands.holds reached)
      (by simp [split, tcpHostEvents, Machines.Calls.ups])
    have there := List.mem_append_right (toHostLog (TcpLayerTopJoin.project r.tcpLog)) entry
    rw [← toHostLog_append, ← TcpLayerTopJoin.project_append] at there
    exact TcpProtoSpec.HostForm.mem_names_of_conn_mem there
  · obtain ⟨_, _, rel⟩ := from_
    rw [split, List.append_assoc, List.singleton_append] at wrote
    have runs := (ran_at stands.holds wrote).opened_runs opening rel (takenOf_eq_zero fun _ _ _ _ mem => by
      obtain ⟨_, _, is⟩ := given _ mem; cases is) (rel_ran stands.records stands.holds reached) rfl
    exact runs
  · exact runs

/-- The same where the connection was opened by `listen`. The row may have been settled before (`early`). -/
theorem StandsWith.keeps_listening {mid : p.Sockets} {before_ : Option TcpName} {nm : TcpName}
    {endpoint : sockets.ListenEndpoint} {asked : TcpHostCall} {early late : List (TcpSettleCall × TcpSettleAnswer)} {host}
    (stands : StandsWith codeOffsets s n before m g r) (reached : PublicReached p after (m.tcpRan steps calls))
    (has : call.TcpCallsOf calls)
    (made : TcpGrewRan p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls after.sockets.tcp)
    (shown : StepOf call step)
    (tells : TellsOne codeOffsets s r
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } g told step)
    (clock : TcpClock g step tcpNow) (udp : after.sockets.udp = before.sockets.udp)
    (sameUdp : Program.SameUdp g base)
    (table : TcpTableOf codeOffsets s mid base r) (alike : Program.SameOthers handle g base)
    (from_ : TcpTableFrom p s r mid.tcp) (minted : handle.tag ≠ 0#u64) (is : calls = early ++ late)
    (settles : ∀ c ∈ early, Settles (UScalar.cast .Usize handle.row) c)
    (settled : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu (fun _ => True) mid.tcp early { mid.tcp with host })
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp { mid.tcp with host } handle endpoint = ok (.Ok (), after.sockets.tcp))
    (named : tcpListenCalls p.tcp { mid.tcp with host } handle endpoint = ok late)
    (toldIs : told = base.opened handle nm (some endpoint))
    (once : OpensOnce (userCalls (tcpHostEvents calls)) before_ asked nm)
    (runs : RunsWith (userCalls (r.tcpEvents ++ tcpHostEvents calls)) nm (told.options handle)) :
    ProgramOf codeOffsets s after
      (told.after codeOffsets s step (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
        { tcpLog := steps, tcpEvents := tcpHostEvents calls } tcpNow)
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) := by
  subst is
  obtain ⟨es, _, entries, -⟩ := p.storage.tcpEntries mid.tcp.entries
  obtain ⟨-, -, -, epoch, slot, nm', bound, es', pre, post, row, onRow, -, -, entries', length, here, others, rfl,
    first, given, -⟩ := public_tcp_listen_ok_entries p.storage.tcpEntries ran named entries
  obtain rfl := tcp_row_of_slot row
  obtain ⟨old, was, written⟩ := TcpRowWritten.of_entries (set := { mid with tcp := { mid.tcp with host } }) minted row entries entries' length others epoch
  obtain ⟨_, again, listened⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := (· = UScalar.cast .Usize handle.row)) p.storage.tcpLayer.rows (fun _ => tcp_row_of_slot) ran
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨_, again, listenedAt⟩ := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => True) p.storage.tcpLayer.rows (fun _ _ => trivial) ran
  cases Library.ok_inj (named.symm.trans again)
  exact stands.keeps_opened (nm := nm') (listens := some endpoint)
    (asked := .OpenPassive (UScalar.cast .Usize handle.row) endpoint.port bound)
    (pre := early ++ pre) (post := post) reached has made from_
    (settled.trans listenedAt)
    (List.forall_mem_append.mpr ⟨fun c mem => (settles c mem).onRow.within, listened.1.within⟩) shown tells
    clock udp sameUdp table alike (by simp only [List.append_assoc]) rfl onRow
    (List.forall_mem_append.mpr ⟨fun c mem => (settles c mem).onRow, fun c mem => TcpUnopened.onRow <| tcpUnopened_iff.mpr <|
      (first c mem).imp_right (.imp_left fun ⟨e, is⟩ => ⟨_, e, rfl, is⟩)⟩) given
    ((written _ (here old was) rfl).settled settles) toldIs once runs

#print axioms StandsWith.keeps_tcp
#print axioms StandsWith.keeps_written
#print axioms StandsWith.keeps_opened
#print axioms StandsWith.keeps_listening

end StackAccept
