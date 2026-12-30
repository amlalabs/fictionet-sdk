import StackProofs.Top.Accept.DialInPoll
import StackProofs.Top.Accept.PolledRecords
import StackProofs.Top.Glue.PollTcpRowsRuns
import TcpLayer.Top.Calls.TextArrives

/-! # The first octets that come for a dial, in a poll

`StandsWith.octets_polled`: after a poll whose last frame has the first octets after the answer to a dial, the program
may receive them, or the connection of the dial is over and nothing waits. The receive ring of the dial starts where it
did, as no RECEIVE gave octets of it (`StandsWith.dial_whole`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open TcpTop (DialOn NameAnswered NameTaken RunHolds receivedOn)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before at_ after : p.State} {call : PublicCall p before after} {s : Settings} {n k : Nat}
  {m next last : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {g : Program} {r : Records}
  {step : Step} {d : Dial} {time : Int} {seq window theirs offered : Nat}

local notation "Memory" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- What waits on the row of a dial when a poll took its last frame may be received after the poll, or the connection is
over and nothing waits. -/
theorem StandsWith.taken_shown (stands : StandsWith codeOffsets s n before m g r) (up : setsTcpClock (shownBy call) = true)
    (valid : call.Valid p m next seen) (reached : PublicReached p after next)
    (read : UdpItemsOf (PublicObservation.udps seen) items) (dialled : d ∈ g.dials) (here : InPoll before m seen k at_ last)
    (synced : PublicSynced p at_ last) (ends : PollEnds seen at_ after last next)
    (quiet : ∀ call, .above (.call (.inl call)) ∉ PublicObservation.tcps seen) {octets : List U8}
    (taken : NameTaken p.storage.tcpLayer at_.sockets.tcp.host d.nm (tcpOcts octets)) :
    ShownWaits codeOffsets s (r.and (recordsSeen seen items)) (some d.nm) octets := by
  intro some_
  refine ⟨_, rfl, ?_⟩
  obtain ⟨_, _, _, _, opened⟩ := stands.syns.opened dialled
  have has := (stands.dials.each d dialled).nm
  have rel := tcpRel_of_reached reached (stands.records.step valid read) (stands.holds.follows valid.follows reached)
  -- The row of the dial, before the poll, after its last frame and after the poll.
  obtain ⟨numbered, first, there, owned⟩ := stands.program.row_owns stands.table has
  obtain ⟨_, _, whole⟩ := stands.reached.tcp_polled call up
  obtain ⟨_, row, prior, slot, held⟩ := stands.row_since up has whole
  obtain rfl := Option.some.inj (Library.ok_inj (prior.choose_spec.2.2.symm.trans there))
  have owned := And.intro (held.generation.trans owned.1) (held.orphaned.trans owned.2)
  have mid := here.reached
  obtain ⟨_, among, follows, -⟩ := ends.rest
  obtain ⟨old, _, prior, slot', held⟩ := stands.row_since up has ends.moved
  obtain rfl := TcpLayerTopJoin.SlotSome.unique slot slot'
  have was := And.intro (held.generation.symm.trans owned.1) (held.orphaned.symm.trans owned.2)
  have rel₂ := reached.tcp.1
  rw [follows.base, follows.tcpLog, follows.tcpEvents] at rel₂
  obtain ⟨front, back, runs⟩ := TcpTop.readable_ok (tcp_synced mid synced) d.nm
  obtain ⟨front', back', runs'⟩ := TcpTop.readable_ok rel d.nm
  have over (closed : TcpTop.NameClosed Memory after.sockets.tcp.host d.nm) (nothing : front'.val ++ back'.val = []) :
      NoneWaits codeOffsets s (r.and (recordsSeen seen items)) d.nm ∧
        Over codeOffsets s (r.and (recordsSeen seen items)) d.nm :=
    ⟨noneWaits_of_empty_readable rel ⟨numbered, row, slot.choose_spec.2.2, owned⟩ runs'
        (List.append_eq_nil_iff.mp nothing),
      connectionNow_of_log (TcpTop.unheld_connectionLog rel
        (named_after rfl (TcpProtoSpec.HostForm.mem_names_of_conn_mem opened)) closed)⟩
  rcases taken old prior was.1 with spent | waits
  · obtain ⟨closed, empty⟩ := (TcpTop.Onward.of_held held).spent spent
    refine .inr (over (fun _ slot' _ => TcpLayerTopJoin.SlotSome.unique slot slot' ▸ closed) ?_)
    exact List.eq_nil_of_length_eq_zero
      ((TcpTop.owned_runs rel slot.choose_spec.2.2 owned runs').2.trans (congrArg UScalar.val (empty owned.2)))
  rw [(TcpTop.owned_runs (tcp_synced mid synced) prior.choose_spec.2.2 was runs).1] at waits
  rcases TcpTop.waits_after (octets := octets) (.nothing fun _ _ _ asked =>
    (quiet _ (List.filterMap_subset _ among.subset asked)).elim) mid.tcp.1 rel₂
    prior.choose_spec.2.2 slot.choose_spec.2.2 was numbered held runs runs'
    (.inl (TcpTop.tcpOcts_injective (waits ▸ List.prefix_rfl))) with shown | ⟨nothing, _, _, _, -, reads, now, -, ended⟩
  · exact .inl (receivable_of_readable rel runs' shown some_)
  · have closed := TcpTop.NameClosed.of_reading rel₂ reads now ended
    exact .inr (over closed nothing)

/-- The whole ring of a dial whose row took the answer alone lies ahead after the poll. -/
theorem StandsWith.dial_whole (stands : StandsWith codeOffsets s n before m g r) (up : setsTcpClock (shownBy call) = true)
    (dialled : d ∈ g.dials) (here : InPoll before m seen k at_ last) (synced : PublicSynced p at_ last)
    {reads : U64}
    (moved : TcpTablePolled p.tcp p.udp reads at_.sockets.tcp after.sockets)
    (on : DialOn Memory at_.sockets.tcp.host last.tcpLog d.nm d.toFlow.pair 1 seq window) {irs edge : Nat}
    (answered : NameAnswered Memory at_.sockets.tcp.host d.nm irs edge offered) :
    RunHolds Memory s.tcp after.sockets.tcp.host d.nm.row s.tcp.receive_bytes.val := by
  have has := (stands.dials.each d dialled).nm
  by_cases none_ : receivedOn last.tcpLog d.nm = []
  · obtain ⟨_, _, whole⟩ := stands.reached.tcp_polled call up
    obtain ⟨_, named⟩ := (stands.program.tcps _).mp (stands.program.tcpTable.name_row has).1
    obtain ⟨_, -, follows, _⟩ := here.follows
    rw [follows.tcpLog, ← stands.records.tcpLog, TcpTop.receivedOn_append] at none_
    have fresh := (stands.program.ahead _ _ _ named has).fresh
    rw [(List.append_eq_nil_iff.mp none_).1] at fresh
    exact whole.run_holds le_rfl fresh
  · obtain ⟨_, first, there, owned⟩ := stands.program.row_owns stands.table has
    refine moved.run_holds le_rfl fun row slot open_ => ?_
    obtain ⟨old, prior, held⟩ := here.rows.back _ row slot
    obtain rfl := Option.some.inj (Library.ok_inj (prior.choose_spec.2.2.symm.trans there))
    exact absurd ((answered.none_received (tcp_synced here.reached synced) on slot
      (held.generation.trans owned.1)).resolve_right none_) open_

/-- **The first octets**, as the last frame of a poll, where the row of the dial took the answer alone. -/
theorem StandsWith.text_shown (stands : StandsWith codeOffsets s n before m g r)
    (finished : FinishesPoll (shownBy call)) (valid : call.Valid p m next seen)
    (reached : PublicReached p after next) (ran : RunStepOf call step)
    (read : UdpItemsOf (PublicObservation.udps seen) items) (ip : s.medium = .Ip) (dialled : d ∈ g.dials)
    (quiet : ∀ call, .above (.call (.inl call)) ∉ PublicObservation.tcps seen)
    (went : SynOf s.medium g d time seq window) (takes : TakesFrom step.addressing d) {frame : Slice U8}
    (fits : frame.val.length ≤ min g.limit.val s.mtu.val) (text : FirstOctets d.toFlow seq theirs window frame.val)
    (here : InPoll before m seen k at_ last) (synced : PublicSynced p at_ last)
    (on : DialOn Memory at_.sockets.tcp.host last.tcpLog d.nm d.toFlow.pair 1 seq window)
    (answered : NameAnswered Memory at_.sockets.tcp.host d.nm (2 ^ 32 + theirs) (2 ^ 32 + theirs + 1 + window) offered)
    {stack : stackOn! p.link p.ip} {set : p.Sockets} {dev : p.D} {model : PublicModel p}
    (run : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) at_.ifaceState.stack at_.sockets frame
      = ok (stack, set))
    (rest : PollFrames before m seen after next (k + 1) ⟨{ at_.ifaceState with stack }, dev, set⟩ model []) :
    ShownWaits codeOffsets s (r.and (recordsSeen seen items)) (g.nm d.handle) (frame.val.drop 40) ∧
      ∀ nm, g.nm d.handle = some nm →
        RunHolds Memory s.tcp after.sockets.tcp.host nm.row s.tcp.receive_bytes.val := by
  have whole := stands.dial_whole finished.setsTcpClock dialled here synced
    (PollFrames.frame here synced run rest).moved on answered
  obtain ⟨intact, header, flags, seqs, acks, some_, short⟩ := text
  obtain ⟨_, x, found, brought, bytes⟩ := stands.brought finished ran dialled went takes
    (stands.hands_bare ip fits intact.2.2.1 here) List.prefix_rfl intact header here synced run
  obtain ⟨flagsIs, seqIs, ackIs, -⟩ := header_segmentOf frame.val
  rw [seqs, ofNat_next] at seqIs
  rw [acks, ofNat_next] at ackIs
  rw [← bytes] at flagsIs seqIs ackIs
  have length : x.bytes.length = frame.val.length - 20 := by simp [bytes]
  have taken := TcpTop.text_arrives found.rel (found.dial_on on)
    (answered.still (es := []) (more := []) (.of_holders found.rows.holders) (tcp_synced here.reached synced)
      (by simpa using found.rel) on (by simp [project, toHostLog, subLog])) brought
    (flags.imp (flagsIs.trans <| congrArg _ ·) (flagsIs.trans <| congrArg _ ·))
    (seqIs.trans (congrArg (· + 1) (UInt32.toNat_inj.mp (by simp)))) ackIs (by omega) (by omega)
  rw [bytes, segmentOf, TcpSegmentRfc.tb, ← List.map_drop, List.drop_drop] at taken
  cases rest with | over here' synced' ends =>
  rw [(stands.dials.each d dialled).nm]
  exact ⟨stands.taken_shown finished.setsTcpClock valid reached read dialled here' synced' ends
    quiet taken, fun _ is => Option.some.inj is ▸ whole⟩

/-- **The octets of `OctetsCame`**, whose answer came in the poll or before it. -/
theorem StandsWith.octets_polled (stands : StandsWith codeOffsets s n before m g r)
    (finished : FinishesPoll (shownBy call)) (valid : call.Valid p m next seen)
    (reached : PublicReached p after next) (ran : RunStepOf call step)
    (read : UdpItemsOf (PublicObservation.udps seen) items) (dialled : d ∈ g.dials)
    (came : OctetsCame s g step (r.and (recordsSeen seen items)) d)
    (apart : Outside s (r.and (recordsSeen seen items)) d →
      ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps seen) d.toFlow.pair)
    (quiet : ∀ call, .above (.call (.inl call)) ∉ PublicObservation.tcps seen) :
    ShownWaits codeOffsets s (r.and (recordsSeen seen items)) (g.nm d.handle)
      ((step.read.getLast?.getD []).drop 40) ∧
      ∀ nm, g.nm d.handle = some nm →
        RunHolds Memory s.tcp after.sockets.tcp.host nm.row s.tcp.receive_bytes.val := by
  obtain ⟨ip, some_, none_in, time, seq, window, theirs, answer, data, all, ⟨first, isFirst, went⟩, each, answers, text⟩ := came
  have outside : Outside s (r.and (recordsSeen seen items)) d := .of_none none_in
  have apart := apart outside
  obtain ⟨frames, _, _, is, run⟩ := frames_read stands.reached valid ran finished some_
  have paired : (g.under.drop d.got).length = (g.got.drop d.got).length := by
    rw [List.length_drop, List.length_drop, stands.answered.under]
  rcases before_ : g.got.drop d.got with _ | ⟨one, more⟩
  -- Both frames came in the poll.
  · rw [before_, List.map_nil, List.nil_append] at all
    rw [before_] at paired
    rw [List.length_eq_zero_iff.mp paired, List.nil_append, all] at isFirst each
    obtain rfl := (Option.some.inj isFirst).symm
    obtain ⟨_, _, rfl, rfl, tail⟩ := List.map_eq_cons_iff.mp (is.symm.trans all)
    obtain ⟨_, rfl, rfl⟩ := List.map_eq_singleton_iff.mp tail
    have ⟨fits, takes⟩ := each _ (.head _)
    have ⟨fits', _⟩ := each _ (.tail _ (.head _))
    have went := went.of_take
    have on := stands.dial_on dialled went (k := 0) (by simp [before_]) outside.before
    rw [all]
    cases run with | frame here synced run rest =>
    cases rest with | frame here' synced' run' rest =>
    exact stands.text_shown finished valid reached ran read ip dialled quiet went takes fits' text here' synced'
      (here'.dial_on stands.reached on apart)
      (stands.answer_taken finished ran dialled before_ outside.before apart went takes
        (stands.hands_bare ip fits answers.1.2.2.1 here)
        List.prefix_rfl answers here synced run) run' rest
  -- The answer came before it.
  · have two := congrArg List.length all
    have more_ := List.length_pos_of_ne_nil some_
    rw [before_] at two
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at two
    obtain rfl : more = [] := List.length_eq_zero_iff.mp (by omega)
    rw [before_] at all paired
    obtain ⟨x, settings⟩ := List.length_eq_one_iff.mp paired
    obtain ⟨rfl, alone⟩ := List.cons.inj all
    change step.read = [data] at alone
    rw [settings, alone] at isFirst each
    obtain rfl := (Option.some.inj isFirst).symm
    obtain ⟨_, rfl, rfl⟩ := List.map_eq_singleton_iff.mp (is.symm.trans alone)
    have ⟨fits, takes⟩ := each _ (.head _)
    have ⟨fits', takes'⟩ := each _ (.tail _ (.head _))
    obtain ⟨_, answered⟩ := stands.answered.rows d dialled outside.before theirs window
      ⟨ip, time, seq, one.2, first, by rw [before_]; rfl, settings, went, fits, takes, answers⟩
    have went := went.of_take
    have on := stands.dial_on dialled went (k := 1) (by simp [before_]) outside.before
    rw [alone]
    cases run with | frame here synced run rest =>
    obtain ⟨_, among, follows, few⟩ := here.follows
    obtain ⟨_, _, _, _, opened⟩ := on.opened_after follows
    exact stands.text_shown finished valid reached ran read ip dialled quiet went takes' fits' text here synced
      (here.dial_on stands.reached on apart)
      (answered_on stands.reached here.reached follows
        ((heard_le_frames stands.reached here.reached follows opened fun inside => apart (inside.mono among.subset)).trans few)
        (.of_holders here.rows.holders) on answered) run rest

end StackAccept
