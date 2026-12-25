import StackProofs.Top.Glue.PollReportMarks
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollUdpTcpFrame
import StackProofs.Effect.Tx.SendTcpIp
import StackProofs.Effect.Tx.SendTcpEth
import StackProofs.Effect.Tx.SendUdpIp
import StackProofs.Effect.Tx.SendUdpEth

/-! # The egress loop clears no mark

A frame sent and the pull after a retry write no mark of the sockets but `touched`, which
they set. The bit of the loop stays set once it is. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem tcp_step_kept {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set')) :
    SocketsKept set set' := by
  unfold iface.egress.InterfaceOf.tcp_step at step
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
  all_goals
    obtain ⟨⟨plan, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases plan with
    | None | Retry => cases Library.ok_inj step; exact ⟨⟨id, id, id⟩, rfl, rfl⟩
    | Emit _ =>
      obtain ⟨⟨_, _, set1, _⟩, send, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      have first : SocketsKept set set1 := by
        first
        | cases StackEffect.Tx.SendTcpIp.of_run send <;> exact ⟨⟨id, id, id⟩, rfl, rfl⟩
        | cases StackEffect.Tx.SendTcpEth.of_run send <;> exact ⟨⟨id, id, id⟩, rfl, rfl⟩
      split at step <;> (cases Library.ok_inj step; exact first)

theorem udp_step_kept {isIp : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set')) :
    SocketsKept set set' := by
  unfold iface.egress.InterfaceOf.udp_step at step
  cases isIp <;> simp only [Bool.false_eq_true, ↓reduceIte] at step
  all_goals
    obtain ⟨⟨plan, _, _⟩, _, step⟩ := Library.bind_ok_inv step
    simp only [uncurry_apply_pair] at step
    cases plan with
    | None | Retry => cases Library.ok_inj step; exact ⟨⟨id, id, id⟩, rfl, rfl⟩
    | Emit _ =>
      obtain ⟨⟨_, _, set1, _⟩, send, step⟩ := Library.bind_ok_inv step
      simp only [uncurry_apply_pair] at step
      have first : SocketsKept set set1 := by
        first
        | cases StackEffect.Tx.SendUdpIp.of_run send <;> exact ⟨⟨id, id, id⟩, rfl, rfl⟩
        | cases StackEffect.Tx.SendUdpEth.of_run send <;> exact ⟨⟨id, id, id⟩, rfl, rfl⟩
      split at step <;> (cases Library.ok_inj step; exact first)

/-- What one part of the loop did to the marks and to the loop's bit. -/
private structure Kept (before after : Socks) (bit out : Bool) : Prop where
  marks : SocketMarksKept before after
  bit : bit = true → out = true

private theorem Kept.trans {a b c : Socks} {x y z : Bool} (first : Kept a b x y) (second : Kept b c y z) :
    Kept a c x z := ⟨first.marks.trans second.marks, second.bit ∘ first.bit⟩

private theorem tcp_leg_kept {isIp may udpMay before marked : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : (if may then iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp s now dev set udpMay before
      else ok (.Nothing, s, dev, set, before)) = ok (went, s', dev', set', marked)) :
    Kept set set' before marked := by
  cases may with
  | false => cases Library.ok_inj run; exact ⟨.refl _, id⟩
  | true =>
    obtain ⟨mid, _, _, steps, done, rfl, rfl⟩ := tcp_turn_to_run run
    have walked : SocketMarksKept set mid := by
      clear run done
      generalize false = sent at steps
      induction steps with
      | stop _ step | sentYield step _ _ => exact (tcp_step_kept step).toSocketMarksKept
      | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ => exact (tcp_step_kept step).toSocketMarksKept.trans ⟨id, id, id⟩
      | sentMore step _ _ _ ih => exact (tcp_step_kept step).toSocketMarksKept.trans ih
      | sentMoreWake step _ _ _ _ _ ih =>
        refine (tcp_step_kept step).toSocketMarksKept.trans (SocketMarksKept.trans ?_ ih)
        exact ⟨id, id, id⟩
    refine ⟨walked.trans ?_, fun was => by simp [was]⟩
    unfold sockets.tcp.TcpSockets.egress_done at done
    split at done
    · obtain rfl := Library.ok_inj done; exact ⟨id, fun _ => rfl, id⟩
    · obtain ⟨_, _, done⟩ := Library.bind_ok_inv done
      obtain rfl := Library.ok_inj done
      exact ⟨id, fun _ => rfl, id⟩

private theorem udp_leg_kept {isIp may tcpDue before marked : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : (if may then iface.egress.InterfaceOf.udp_turn isIp driver tcp udp s now dev set tcpDue before
      else ok (.Nothing, s, dev, set, before)) = ok (went, s', dev', set', marked)) :
    Kept set set' before marked := by
  cases may with
  | false => cases Library.ok_inj run; exact ⟨.refl _, id⟩
  | true =>
    obtain ⟨_, steps, rfl⟩ := udp_turn_to_run run
    refine ⟨?_, fun was => by simp [was]⟩
    clear run
    generalize false = sent at steps
    induction steps with
    | stop _ step | sentYield step _ => exact (udp_step_kept step).toSocketMarksKept
    | sentMore step _ _ ih => exact (udp_step_kept step).toSocketMarksKept.trans ih

private theorem turn_kept {isIp due waits before marked : Bool} {s s' : iface.InterfaceOf R MB} {dev dev' : D}
    {set set' : Socks} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev set (due, waits) before =
      ok (went, s', dev', set', marked)) : Kept set set' before marked := by
  cases first : s.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
    obtain ⟨⟨a, _, _, _, _⟩, leg, rest⟩ := Library.bind_ok_inv run
    have one := tcp_leg_kept leg
    cases a with
    | Sent | Retry | Full => cases Library.ok_inj rest; exact one
    | Nothing => exact one.trans (udp_leg_kept (tcpDue := false) rest)
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
    obtain ⟨⟨a, _, _, _, _⟩, leg, rest⟩ := Library.bind_ok_inv run
    have one := udp_leg_kept leg
    cases a with
    | Sent | Retry | Full => cases Library.ok_inj rest; exact one
    | Nothing => exact one.trans (tcp_leg_kept (udpMay := false) rest)

private theorem pulled_kept {s : State} {ready : Socks} (pull : udpPulled udp s = ok ready) :
    SocketMarksKept s.sockets ready := by
  obtain ⟨_, _, _, _, _, rfl⟩ := udpPulled_ran pull; exact ⟨id, id, id⟩

private theorem pull_after_retry_kept {s : State} {ready : Socks} (pull : pullAfterRetry udp s = ok ready) :
    SocketMarksKept s.sockets ready := by
  obtain ⟨_, rfl⟩ | ⟨_, pull⟩ := pullAfterRetry_pulled pull
  · exact .refl _
  · exact pulled_kept pull

/-- The bit of a drain stays set once it is. -/
theorem lower_drain_bit {s s' : Stack R MB} {dev dev' : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before s' dev' continues marked) (set_ : before = true) : marked = true := by
  induction run with
  | idle | retry | blocked => exact set_
  | sent _ _ ih => exact ih rfl

private theorem round_kept {isIp udpEmpty tcpIdle : Bool} {s : State} {before : Bool} {result : EgressAdvance State}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp s before = ok result) :
    match result with
    | .next out marked | .stop out marked _ => Kept s.sockets out.sockets before marked := by
  unfold egressRound egressRoundBody at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, waits⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases some_ : (due || waits) with
  | false =>
    simp only [some_, Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run; exact ⟨⟨id, id, id⟩, fun set_ => by rw [set_, Bool.true_or]⟩
  | true =>
    simp only [some_, ↓reduceIte] at run
    obtain ⟨⟨went, _, _, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    have last := turn_kept turned
    have marks : SocketMarksKept s.sockets _ := ⟨last.marks.arrived, last.marks.touched, last.marks.reported⟩
    cases went with
    | Sent => cases Library.ok_inj run; exact ⟨marks, fun _ => rfl⟩
    | Nothing =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact ⟨marks, fun set_ => by rw [last.bit set_, Bool.true_or]⟩
    | Full => cases Library.ok_inj run; exact ⟨marks, last.bit⟩
    | Retry =>
      obtain ⟨⟨low, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases low with
      | Retry | Nothing => cases Library.ok_inj run; exact ⟨marks, fun _ => rfl⟩
      | Full =>
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact ⟨marks.trans (pull_after_retry_kept pulled), fun _ => rfl⟩
      | Sent =>
        obtain ⟨⟨continues, _, _, _⟩, drain, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, pulled, run⟩ := Library.bind_ok_inv run
        have bit := lower_drain_bit (lower_drain_to_run drain) rfl
        cases continues <;>
          (cases Library.ok_inj run; exact ⟨marks.trans (pull_after_retry_kept pulled), fun _ => bit⟩)

private theorem rounds_kept {isIp udpEmpty tcpIdle : Bool} {s out : State} {before changed : Bool} {ended : EgressEnd}
    (walk : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s before out changed ended) :
    Kept s.sockets out.sockets before changed := by
  induction walk with
  | stop done => exact round_kept done
  | next round _ ih => exact (round_kept round).trans ih

/-- The bit of a run of rounds stays set once it is. -/
theorem until_run_bit {isIp udpEmpty tcpIdle : Bool} {s out : State} {before changed : Bool} {ended : EgressEnd}
    (walk : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s before out changed ended) :
    before = true → changed = true := (rounds_kept walk).bit

private theorem until_blocked_kept {isIp udpEmpty tcpIdle : Bool} {s out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle s before out changed resume) :
    Kept s.sockets out.sockets before changed := by
  refine run.keeps (fun run => ?_) fun _ kept => kept
  cases run with
  | full lower _ => exact ⟨.refl _, lower_drain_bit lower⟩
  | ready lower turns =>
    have last := rounds_kept turns
    exact ⟨last.marks, last.bit ∘ lower_drain_bit lower⟩

/-- The egress loop clears no mark, and its bit stays set. -/
theorem egress_loop_keeps_marks {isIp udpEmpty : Bool} {s out : State} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty s out before changed) :
    SocketMarksKept s.sockets out.sockets ∧ (before = true → changed = true) := by
  obtain ⟨_, _, resume, _, phase, rest⟩ := run
  have one := until_blocked_kept phase
  refine ⟨?_, one.bit⟩
  cases resume with
  | false => rw [rest]; exact one.marks
  | true =>
    refine one.marks.trans ?_
    clear one phase
    induction rest with
    | @stop start _ ready _ pulled phase =>
      exact (pulled_kept pulled).trans
        (until_blocked_kept (egress_phase_to_run (start := { start with sockets := ready }) phase)).marks
    | @again start _ _ ready _ pulled phase _ ih =>
      exact ((pulled_kept pulled).trans
        (until_blocked_kept (egress_phase_to_run (start := { start with sockets := ready }) phase)).marks).trans ih

/-- What the loop did to the sockets when it says nothing changed: the drain of the lower
layers stopped it, or no transport had output, or one turn sent nothing and was not told to
try again. The pulls inside the loop follow a turn that was, so none of them ran. -/
inductive EgressLoopNoPull (driver : device.Device D) (now : time.Instant) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (isIp : Bool) (start : Socks) (out : State) : Prop where
  | blocked (same : out.sockets = start)
  | idle {tick : U64} (same : out.sockets = { start with tcp := { start.tcp with now := tick } })
  | turned {tick : U64} {due waits : Bool} {s : iface.InterfaceOf R MB} {dev : D} {went : iface.Went}
      (turn : iface.egress.InterfaceOf.turn isIp driver tcp udp s now dev
        { start with tcp := { start.tcp with now := tick } } (due, waits) false =
          ok (went, out.ifaceState, out.dev, out.sockets, false))
      (sent : went ≠ .Sent) (again : went ≠ .Retry)

private theorem round_no_pull {isIp udpEmpty tcpIdle : Bool} {s : State} {result : EgressAdvance State}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp s false = ok result) :
    match result with
    | .next _ marked => marked = true
    | .stop out marked ended =>
      marked = false → ended.resumes = false ∧ EgressLoopNoPull driver now tcp udp isIp s.sockets out := by
  unfold egressRound egressRoundBody at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨table, waits⟩, asked, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain rfl : table = s.sockets.udp := by
    split at asked
    · exact (Library.ok_pair_inj asked).1.symm
    · obtain ⟨_, _, asked⟩ := Library.bind_ok_inv asked
      exact (Library.ok_pair_inj asked).1.symm
  cases some_ : (due || waits) with
  | false =>
    simp only [some_, Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run; exact fun quiet => ⟨quiet, .idle rfl⟩
  | true =>
    simp only [some_, ↓reduceIte] at run
    obtain ⟨⟨went, _, _, _, _⟩, turned, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases went with
    | Sent => cases Library.ok_inj run; rfl
    | Nothing =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      intro quiet
      obtain ⟨rfl, rests⟩ := Bool.or_eq_false_iff.mp quiet
      exact ⟨rests, .turned turned nofun nofun⟩
    | Full =>
      cases Library.ok_inj run
      rintro rfl
      exact ⟨rfl, .turned turned nofun nofun⟩
    | Retry =>
      obtain ⟨⟨low, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases low with
      | Retry | Nothing => cases Library.ok_inj run; exact nofun
      | Full =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; exact nofun
      | Sent =>
        obtain ⟨⟨continues, _, _, _⟩, drain, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        have bit := lower_drain_bit (lower_drain_to_run drain) rfl
        cases continues <;> cases Library.ok_inj run
        · exact fun none_ => nomatch bit.symm.trans none_
        · exact bit

private theorem phase_no_pull {isIp udpEmpty tcpIdle resume : Bool} {s out : State}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle s false out false resume) :
    resume = false ∧ EgressLoopNoPull driver now tcp udp isIp s.sockets out := by
  refine run.keeps (fun run => ?_) fun _ kept => kept
  cases run with
  | full _ _ => exact ⟨rfl, .blocked rfl⟩
  | ready lower turns =>
    rename_i sent
    cases sent with
    | true => cases (rounds_kept turns).bit rfl
    | false =>
      cases turns with
      | stop done => exact round_no_pull done rfl
      | next round more =>
        cases round_no_pull round
        cases (rounds_kept more).bit rfl

/-- A phase that is to be resumed says something changed. -/
theorem until_blocked_resumed {isIp udpEmpty tcpIdle : Bool} {s out : State} {before changed : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle s before out changed true) : changed = true := by
  cases before with
  | true => exact (until_blocked_kept run).bit rfl
  | false =>
    cases changed with
    | true => rfl
    | false => exact nomatch (phase_no_pull run).1

/-- An egress loop that says nothing changed pulled nothing. -/
theorem egress_loop_no_pull {isIp udpEmpty : Bool} {s out : State}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty s out false false) :
    EgressLoopNoPull driver now tcp udp isIp s.sockets out := by
  obtain ⟨_, _, _, _, phase, rest⟩ := run
  obtain ⟨rfl, stays⟩ := phase_no_pull phase
  rw [rest]
  exact stays

#print axioms egress_loop_keeps_marks
#print axioms egress_loop_no_pull

end StackGlue.Poll
