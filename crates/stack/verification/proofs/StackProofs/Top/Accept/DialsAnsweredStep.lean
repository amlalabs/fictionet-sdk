import StackProofs.Top.Accept.DialInPoll

/-! # Every call keeps what stands of an answered dial

`StandsWith.answered_step`: a call that read no frame leaves the row of the dial as it was. A call that read a frame is
a poll, and where this is the first since the dial it is the answer (`StandsWith.answer_taken`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll
open TcpProtoSpec.HostCalls (tcpNameId)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {o : Offsets} {s : Settings}
  {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {g told : Program}
  {r : Records} {step : Step}

/-- Only a poll reads frames. -/
theorem StepOf.finishes (shown : StepOf call step) (some_ : step.read ≠ []) : FinishesPoll (shownBy call) := by
  obtain ⟨_, -, -, device⟩ := shown.device
  cases call <;> first | trivial | exact (some_ device.1).elim

/-- A poll tells nothing of its own. -/
theorem Tells.of_finished {more : Records} (tells : Tells o s r more g told step) (shown : StepOf call step)
    (finished : FinishesPoll (shownBy call)) : told = g :=
  tells.2.2 (by rw [shown.said]; revert finished; cases shownBy call <;> simp [FinishesPoll, onInterface])

/-- A SYN that went stays one when more frames go. -/
private theorem SynOf.grown {medium : fictionet_layer_link.Medium} {d : Dial} {time : Int} {seq window : Nat} {g' : Program}
    {more : List (Int × List U8)} (went : SynOf medium g d time seq window) (sent : g'.sent = g.sent ++ more) :
    SynOf medium g' d time seq window := by
  obtain ⟨frame, inside, rest⟩ := went
  exact ⟨frame, by rw [sent, List.drop_append]; exact List.mem_append_left _ inside, rest⟩

/-- **The answer that the program knows of** after a call. -/
private theorem StandsWith.known_step {d : Dial} (stands : StandsWith o s n before m g r) (valid : call.Valid p m next seen)
    (outside : Outside s (r.and (recordsSeen seen items)) d) (apart : ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps seen)
        d.toFlow.pair)
    (heard : (recordOf (recordsSeen seen items) (tcpNameId d.nm)).countP (TcpTop.Heard ·.ev) ≤ step.read.length)
    (reached : PublicReached p after next) (ran : RunStepOf call step)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) {tcpNow offered : Nat}
    (dialled : d ∈ told.dials)
    (answered : (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow).answered d.handle =
      some offered) (single : ((told.got ++ step.read.map (step.now, ·)).drop d.got).length = 1) :
    ∃ at_ seq window irs edge, SynOf s.medium told d at_ seq window ∧ TcpTop.NameAnswered
      p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host d.nm irs edge offered := by
  obtain ⟨got, sent, -⟩ := tells.dials
  simp only [Program.after] at answered
  split at answered
  · rename_i came
    obtain ⟨d', dialled', same, came⟩ := came
    obtain rfl : d' = d :=
      List.inj_on_of_nodup_map (tells.dialsKept (stands.dials.and _)).once dialled' dialled same
    have ⟨_, _, _, _, _, _, _, _, _, _, _, octets, _, read, _⟩ := came
    have some_ : step.read ≠ [] := by simp [read]
    have finished := ran.shown.finishes some_
    obtain rfl := tells.of_finished ran.shown finished
    obtain ⟨frames, _, _, is, run⟩ := frames_read stands.reached valid ran finished some_
    obtain ⟨frame, rfl, rfl⟩ := List.map_eq_singleton_iff.mp (is.symm.trans read)
    rw [read] at answered
    obtain rfl := Option.some.inj answered
    cases run with | frame here synced delivered rest =>
    cases rest with | over here' synced' ends =>
    obtain ⟨at_, seq, window, irs, edge, went, held⟩ :=
      stands.known_taken finished ran dialled came outside.before apart read here synced delivered
    exact ⟨at_, seq, window, irs, edge, went, ends.answered here' synced' reached apart
      (here'.dial_on stands.reached (stands.dial_on dialled went (by simp [came.2.2.2.2.2.2.1]) outside.before) apart) held⟩
  · obtain ⟨old, knew⟩ := tells.answered dialled answered
    have kept := stands.dials.each d old
    obtain ⟨_, _, _, _, _, _, -, first, -⟩ := kept.answered _ knew
    rw [got, List.drop_append_of_le_length kept.got, List.length_append, first, List.length_cons, List.length_map] at single
    have none_ : step.read.length = 0 := by omega
    have alone : (g.got.drop d.got).length = 1 := by rw [first, List.length_cons]; omega
    obtain ⟨at_, seq, window, irs, edge, went, held⟩ := stands.answered.known d old outside.before _ knew alone
    have on := stands.dial_on old went alone.le outside.before
    exact ⟨at_, seq, window, irs, edge, went.grown (more := []) (by simp [sent]), answered_on stands.reached reached valid.follows
      (heard.trans none_.le) (stands.reached.name_kept call on.named) on held⟩

theorem StandsWith.answered_step (stands : StandsWith o s n before m g r) (valid : call.Valid p m next seen)
    (apart : ∀ d ∈ told.dials, Outside s (r.and (recordsSeen seen items)) d →
      ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps seen) d.toFlow.pair)
    (heard : ∀ d ∈ told.dials, Outside s (r.and (recordsSeen seen items)) d →
      (recordOf (recordsSeen seen items) (tcpNameId d.nm)).countP (TcpTop.Heard ·.ev) ≤ step.read.length)
    (reached : PublicReached p after next) (ran : RunStepOf call step)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) (tcpNow : Nat) :
    DialsAnswered s after (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨got, sent, under, -⟩ := id tells.dials
  have was := stands.answered
  refine ⟨by simp [Program.after, got, under, was.under], fun x inside => ?_, fun d dialled outside theirs window since => ?_,
    fun d dialled outside offered answered single => ?_⟩
  · simp only [Program.after, sent, under, List.length_append] at inside ⊢
    rcases List.mem_append.mp inside with old | new
    · exact Nat.le_add_right_of_le (was.sent x old)
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp new
      exact Nat.le_add_right ..
  rotate_left
  · obtain ⟨at_, seq, window, irs, edge, went, held⟩ :=
      stands.known_step valid outside (apart d dialled outside) (heard d dialled outside) reached ran tells dialled answered single
    exact ⟨at_, seq, window, irs, edge, went.grown rfl, held⟩
  have apart := apart d dialled outside
  have heard := heard d dialled outside
  obtain ⟨ip, time, seq, answer, x, came, settings, went, fits, takes, answers⟩ := since
  simp only [Program.after, got, sent, under] at came settings went
  by_cases none_ : step.read = []
  · simp only [none_, List.map_nil, List.append_nil] at came settings
    have old : d ∈ g.dials := (tells.dials.2.2.2 d dialled).resolve_right fun new => by simp [new.1] at came
    rw [List.take_append_of_le_length
      (was.sent x (List.mem_of_mem_drop (settings ▸ List.mem_singleton_self x)))] at went
    have on := stands.dial_on old went.of_take (k := 1) (by simpa using (congrArg List.length came).le) outside.before
    obtain ⟨offered, held⟩ :=
      was.rows d old outside.before theirs window ⟨ip, time, seq, answer, x, came, settings, went, fits, takes, answers⟩
    exact ⟨offered, answered_on stands.reached reached valid.follows (heard.trans (by rw [none_]; rfl))
      (stands.reached.name_kept call on.named) on held⟩
  have finished := ran.shown.finishes none_
  obtain rfl := tells.of_finished ran.shown finished
  obtain ⟨frames, mid, model, read, run⟩ := frames_read stands.reached valid ran finished none_
  rw [List.drop_append_of_le_length (stands.dials.each d dialled).got, List.map_append, List.map_map] at came
  have alone := congrArg List.length came
  have some_ := List.length_pos_of_ne_nil none_
  simp only [List.length_append, List.length_map, List.length_singleton] at alone
  have first : told.got.drop d.got = [] := List.length_eq_zero_iff.mp (by omega)
  rw [first, List.map_nil, List.nil_append] at came
  have came : step.read = [answer] := by simpa [Function.comp_def] using came
  rw [List.drop_append_of_le_length (was.under ▸ (stands.dials.each d dialled).got), List.drop_eq_nil_iff.mpr
    (was.under ▸ List.drop_eq_nil_iff.mp first), came] at settings
  obtain rfl := (List.singleton_inj.mp settings).symm
  rw [List.take_left] at went
  rw [read] at came
  obtain ⟨frame, rfl, rfl⟩ := List.map_eq_singleton_iff.mp came
  cases run with | frame here synced delivered rest =>
  cases rest with | over here' synced' ends =>
  exact ⟨_, ends.answered here' synced' reached apart
    (here'.dial_on stands.reached (stands.dial_on dialled went (first ▸ Nat.le_refl 0) outside.before) apart)
    (stands.answer_taken finished ran dialled first outside.before apart went takes (stands.hands_bare ip fits answers.1.2.2.1 here)
      List.prefix_rfl answers here synced delivered)⟩

end StackAccept
