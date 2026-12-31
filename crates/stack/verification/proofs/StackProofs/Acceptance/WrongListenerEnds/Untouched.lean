import StackProofs.Acceptance.OpensElsewhere
import StackProofs.OnePair.CallLog
import TcpLayer.Top.Calls.UnheardOver

/-! # A listener that nothing reached is still in LISTEN on every record

The steps of `Refused.lean` bring no frame, and their program neither dials nor ends anything. So whatever TCP's record says of them, it
has no segment, no active OPEN and no CLOSE, ABORT or RELEASE (`Replay.untouched`), and no reading of it has a connection past LISTEN
or ended by the user (`listening`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project project_append subLog_hostLog_append)
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace StackAccept.ListenerEnds

local notation "Msg" => fictionet_interface_datagrams.IcmpMessage

variable {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records}

/-- The user dials, or ends the connection. -/
def Moves : UserAsk → Prop
  | .openActive .. | .close | .abort | .release => True
  | _ => False

/-- No segment made the event, and no call that dials or ends. -/
def Untouched (x : Tagged Msg) : Prop :=
  ¬ TcpTop.Heard x.ev ∧ ∀ t c, x.ev = .entry (.user t c) → ¬ Moves c.toAsk

/-- The call neither dials nor ends a connection. -/
def Calm : UserCall → Prop
  | .refused .. | .set .. | .opened (.OpenPassive ..) _ => True
  | _ => False

/-- The event of TCP's log behind a CLOSE, ABORT or RELEASE took that call and said that it was done. -/
private theorem behind {log : List (CallsEv Msg)} {id t : Nat} {x : Tagged Msg} {c : TcpProtoSpec.UserCall}
    (entry : .conn id x ∈ toHostLog log) (is : x.ev = .entry (.user t c)) (ends : c = .close ∨ c = .abort ∨ c = .release) :
    ∃ e ∈ log, ∃ ask, e.above = [ask] ∧ e.up = [.user id .taken] ∧ ∃ a, Moves a ∧ (ask = .call id a ∨ ∃ b, ask = .opens b a) := by
  obtain ⟨pair, opens, _⟩ := x
  obtain rfl := is
  induction log with
  | nil => cases entry
  | cons e rest ih =>
    by_cases later : .conn id ⟨pair, opens, .entry (.user t c)⟩ ∈ toHostLog rest
    · obtain ⟨e, inside, is⟩ := ih later
      exact ⟨e, List.mem_cons_of_mem _ inside, is⟩
    refine ⟨e, List.mem_cons_self, ?_⟩
    cases e with
    | host e =>
      obtain rfl := (List.mem_cons.mp entry).resolve_right later
      rcases ends with rfl | rfl | rfl <;> rcases opens with _ | b
      · exact ⟨_, rfl, rfl, .close, trivial, .inl rfl⟩
      · exact ⟨_, rfl, rfl, .close, trivial, .inr ⟨b, rfl⟩⟩
      · exact ⟨_, rfl, rfl, .abort, trivial, .inl rfl⟩
      · exact ⟨_, rfl, rfl, .abort, trivial, .inr ⟨b, rfl⟩⟩
      · exact ⟨_, rfl, rfl, .release, trivial, .inl rfl⟩
      · exact ⟨_, rfl, rfl, .release, trivial, .inr ⟨b, rfl⟩⟩
    | abortOwe _ nm =>
      obtain rfl : id = nm := by grind [toHostLog]
      exact ⟨_, rfl, rfl, .abort, trivial, .inl rfl⟩
    | release _ nm =>
      obtain rfl : id = nm := by grind [toHostLog]
      exact ⟨_, rfl, rfl, .release, trivial, .inl rfl⟩
    | _ => exact (later (by grind [toHostLog])).elim

theorem moves_setting (setting : fictionet_interface_streams.tcp.TcpSetting) : ¬ Moves (tcpSettingAsk setting) := by
  unfold tcpSettingAsk
  repeat' split
  all_goals exact id

theorem Replay.untouched {told : Program} {more : Records} {step : Step} (before : Replay o s steps g r)
    (hold : RecordsHold o s (r.and more)) (bare : CallsOnly more) (tells : Tells o s r more g told step)
    (calm : ∀ c ∈ userCalls more.tcpEvents, Calm c) {nm : TcpName} {x : Tagged Msg}
    (inside : x ∈ subLog (tcpNameId nm) (toHostLog (project more.tcpLog))) : Untouched x := by
  have kept := OnePair.kept_of_replay before
  have answered := (OnePair.calls_octets ⟨0#usize, 0#u64⟩ bare (OnePair.TellsSockets.moved tells.1).answered).1
  obtain ⟨-, above, up, -⟩ := kept.step hold.crossed.tcp
  constructor
  · intro heard
    have none_ := OnePair.nothing_below kept hold.crossed.tcp bare
    have := TcpTop.heard_le (K := fun _ => True) (P := fun _ => True) (nm := tcpNameId nm)
        (log := project more.tcpLog) fun x inside heard => by
      have entry : .conn (tcpNameId nm) x ∈ toHostLog (project (r.and more).tcpLog) := by
        rw [show (r.and more).tcpLog = r.tcpLog ++ more.tcpLog from rfl, project_append, toHostLog_append]
        exact List.mem_append_right _ (Uniq.mem_subLog inside)
      obtain ⟨_, _, _, -, reads, -⟩ := hold.read nm (mem_names_of_conn_mem entry)
      obtain ⟨_, is⟩ := Option.isSome_iff_exists.mp (TcpTop.named_of_heard reads entry heard)
      obtain ⟨_, _, ev⟩ := x
      obtain rfl := is
      cases ev with
      | entry e => cases e <;> first | exact heard.elim | exact ⟨_, List.mem_singleton_self _, trivial⟩
      | rebuilt => exact heard.elim
      | _ => exact ⟨_, List.mem_singleton_self _, trivial⟩
    rw [none_, List.countP_nil, Nat.le_zero, List.countP_eq_zero] at this
    exact this x inside (by simpa using heard)
  · intro t c is moves
    obtain ⟨pair, opens, ev⟩ := x
    obtain rfl := is
    by_cases dials : ∃ la b r, c = .openActive la b r
    · obtain ⟨la, b, route, rfl⟩ := dials
      obtain ⟨call, data, nm, opened, -, reads⟩ := before.open_told hold (fun _ => bare) tells inside rfl
      have calm := calm _ opened
      cases call <;> first | exact calm | (cases opens <;> cases reads)
    · obtain ⟨e, member, ask, asks, taken, a, moves, is⟩ := behind (Uniq.mem_subLog inside) rfl (t := t) (c := c) (by
        cases c <;> first | exact moves.elim | simp_all)
      obtain ⟨a', ⟨call, data⟩, ⟨answer, out⟩, b, split, reads, told⟩ :=
        TcpTop.answer_of_call answered above up (TcpTop.base_of_project member asks) asks taken
      have calm := calm (userCallOf call data answer out) (by
        rw [split, userCalls_append_of_start (by rintro _ ⟨⟩)]
        exact List.mem_append_right _ List.mem_cons_self)
      have done : answer = .Taken := by
        cases answer with
        | Taken => rfl
        | Refused _ => rcases told with ⟨_, _, same⟩ | ⟨_, _, _, same⟩ <;> cases same
        | Named _ => cases told
        | _ => obtain ⟨_, same⟩ := told; cases same
      subst done
      rw [← reads] at is
      cases call <;> simp only [TcpProtoSpec.HostCalls.tcpReading, Above.call.injEq, Above.opens.injEq, reduceCtorEq, false_or,
        exists_false, or_false] at is
      case Set n setting => exact moves_setting setting (is.2 ▸ moves)
      all_goals grind [Moves, Calm, userCallOf]

/-- **No reading of a record that nothing touched has a connection past LISTEN, or ended by its user.** -/
theorem listening {nm : TcpName} (untouched : ∀ x ∈ subLog (tcpNameId nm) (toHostLog (project r.tcpLog)), Untouched x) :
    ¬ ConnectionNow o s r nm fun _ log => pastListen log = true ∨ userEnded log = true := by
  rintro ⟨cs, c, log, named, reads, now, -, moved⟩
  obtain ⟨member, more, whole⟩ := Uniq.current_mem _ _ _ _ now
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
  have unheard := fun x inside => (untouched x inside).1
  have grown : entries c.log = entries log ++ entries more := by rw [← whole, Uniq.entries_append]
  have calls {t} {call : TcpProtoSpec.UserCall} (inside : .user t call ∈ entries log) : ¬ Moves call.toAsk := by
    obtain ⟨x, there, is⟩ := TcpTop.entry_of_unheard reads named unheard at_ (grown ▸ List.mem_append_left _ inside)
    exact (untouched x there).2 t call is
  have silent : rxs (proj (entries log)) = [] := List.eq_nil_of_sublist_nil
    (TcpTop.proto_unheard reads named unheard at_ ▸ by
      rw [Conn.proto, grown]; exact ((List.sublist_append_left ..).filterMap _).filterMap _)
  simp only [pastListen, userEnded, peerSyn, silent, List.find?_nil, Option.isSome_none, Bool.false_or, List.any_eq_true] at moved
  rcases moved with ⟨e, inside, is⟩ | ⟨e, inside, is⟩ <;> split at is <;>
    first | exact calls inside trivial | exact (Bool.false_ne_true is).elim

end StackAccept.ListenerEnds
