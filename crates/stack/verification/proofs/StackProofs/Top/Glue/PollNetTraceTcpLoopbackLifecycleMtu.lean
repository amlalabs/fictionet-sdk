import StackProofs.Effect.CountedUserTimeout
import StackProofs.Effect.Sockets.TcpListen
import StackProofs.Effect.Sockets.TcpOpen
import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Top.Glue.PollTcpHostIgnoresMtu
import StackProofs.Top.Glue.PollToldSockets
import FictionetStack.Groups.sockets_Capacities
import FictionetStack.Groups.sockets_tag_of
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_abort_before_open
import FictionetStack.Groups.sockets_tcp_calls_bad_remote
import CoreProofs.Lemmas.Loop.Admissible
import StackProofs.Effect.Stack.SocketSetNew
import TcpLayer.Top.Calls.InUse
import TcpLayer.Top.Calls.Sizes
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_connect
import FictionetStack.Groups.sockets_SocketSet_add_tcp
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_listen
import FictionetStack.Groups.sockets_tcp_ListenError
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_passive

/-! # The sockets before the first connect, told of an interface

The constructors leave TCP without the interface's device MTU. The word of the addresses writes it and marks the table
(`toldTable`). `add_tcp` and `listen` read none of that and leave it as it was, and `connect` writes the device MTU over what
it finds. So the calls whose runs are known on sockets that had the MTU from the start are known on told sockets, and the
connect returns the very same table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The table with another device MTU in its TCP host. -/
abbrev tableAtMtu {TM TE B G C O : Type} (ts : sockets.tcp.TcpSockets TM TE B G C O) (mtu : U32) :
    sockets.tcp.TcpSockets TM TE B G C O := { ts with host := { ts.host with device_mtu := mtu } }

/-- A step of the table that gives the same after the word of any device MTU, and keeps what the word wrote. -/
private def Same (run : TcpSocks → Result TcpSocks) : Prop :=
  ∀ (ts : TcpSocks) (mtu : U32), run (toldTable ts mtu) = (do let next ← run ts; ok (toldTable next mtu))

private theorem Same.at {run : TcpSocks → Result TcpSocks} (same_ : Same run) {ts next : TcpSocks}
    (ran : run ts = ok next) (mtu : U32) : run (toldTable ts mtu) = ok (toldTable next mtu) := by
  rw [same_ ts mtu, ran, Std.bind_ok]

private theorem bind_after {α β γ : Type} {x : Result α} {k : α → Result β} {after : β → Result γ} {k' : α → Result γ}
    (each : ∀ a, k' a = (do let b ← k a; after b)) : (do let a ← x; k' a) = (do let b ← (do let a ← x; k a); after b) := by
  rw [Std.bind_assoc]
  exact congrArg _ (funext each)

private theorem bind_pair_after {α δ β γ : Type} {x : Result (α × δ)} {k : α × δ → Result β} {after : β → Result γ}
    {k' : α × δ → Result γ} (each : ∀ a d, k' (a, d) = (do let b ← k (a, d); after b)) :
    (do let a ← x; k' a) = (do let b ← (do let a ← x; k a); after b) :=
  bind_after fun (a, d) => each a d

/-- Follows both runs through the same native text. -/
local macro "same_text" : tactic =>
  `(tactic| repeat' first
    | rfl
    | (refine bind_pair_after fun _ _ => ?_)
    | (refine bind_after fun _ => ?_)
    | simp only [Std.bind_ok, Std.uncurry_apply_pair]
    | split)

/-! ## The reports -/

private theorem keep_report_same (named report) :
    Same fun ts : TcpSocks => sockets.tcp.TcpSockets.keep_report tcp ts named report := by
  intro ts mtu
  unfold sockets.tcp.TcpSockets.keep_report
  same_text

private theorem pull_one_at {ts next : TcpSocks} {now : U64} {more : Bool}
    (run : sockets.tcp.TcpSockets.pull_one tcp ts now = ok (more, next)) (mtu : U32) :
    sockets.tcp.TcpSockets.pull_one tcp (toldTable ts mtu) now = ok (more, toldTable next mtu) := by
  unfold sockets.tcp.TcpSockets.pull_one at run ⊢
  obtain ⟨⟨pulled, host⟩, one, run⟩ := Library.bind_ok_inv run
  rw [(tcp_pull_ignores_mtu now).at one mtu, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at run ⊢
  cases pulled with
  | Nothing | Taken => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl
  | Up notice =>
    cases notice with
    | Readable _ | Refused _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl
    | Report report =>
      obtain ⟨kept, keep, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      have again := (keep_report_same (tcp := tcp) report.name report.report).at keep mtu
      dsimp only at again ⊢
      rw [again, Std.bind_ok]

private theorem keep_reports_at (now : U64) (mtu : U32) : ∀ (ts : TcpSocks) (next : TcpSocks),
    sockets.tcp.TcpSockets.keep_reports_loop tcp ts now = ok next →
      sockets.tcp.TcpSockets.keep_reports_loop tcp (toldTable ts mtu) now = ok (toldTable next mtu) := by
  apply sockets.tcp.TcpSockets.keep_reports_loop.fixpoint_induct tcp now
    (motive := fun loop => ∀ (ts next : TcpSocks), loop ts = ok next →
      sockets.tcp.TcpSockets.keep_reports_loop tcp (toldTable ts mtu) now = ok (toldTable next mtu))
  · exact Loop.answers_admissible1 _
  · intro loop ih ts next run
    obtain ⟨⟨more, one⟩, pulled, run⟩ := Library.bind_ok_inv run
    rw [sockets.tcp.TcpSockets.keep_reports_loop, pull_one_at pulled mtu, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
    cases more with
    | true => exact ih _ _ run
    | false => cases Library.ok_inj run; rfl

private theorem pull_reports_at {ts next : TcpSocks} {now : U64} {some_ : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp ts now = ok (some_, next)) (mtu : U32) :
    sockets.tcp.TcpSockets.pull_reports tcp (toldTable ts mtu) now = ok (some_, toldTable next mtu) := by
  unfold sockets.tcp.TcpSockets.pull_reports at run ⊢
  obtain ⟨⟨more, one⟩, pulled, run⟩ := Library.bind_ok_inv run
  rw [pull_one_at pulled mtu, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at run ⊢
  cases more with
  | true =>
    obtain ⟨_, kept, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    simp only [↓reduceIte]
    unfold sockets.tcp.TcpSockets.keep_reports at kept ⊢
    rw [keep_reports_at now mtu _ _ kept, Std.bind_ok]
  | false => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl

/-! ## The settings an open gives -/

private theorem give_same (named setting) : Same fun ts : TcpSocks => sockets.tcp.TcpSockets.give tcp ts named setting := by
  intro ts mtu
  unfold sockets.tcp.TcpSockets.give sockets.tcp.TcpSockets.mark_input
  dsimp only
  simp only [Std.bind_ok]
  have again := tcp_host_call_ignores_mtu (mem := TcpMem) ts.now (.Set named setting) nofun ts.host mtu
  dsimp only at again
  rw [again, Std.bind_assoc, Std.bind_assoc]
  refine congrArg _ (funext fun (_, _) => ?_)
  simp only [Std.bind_ok, Std.uncurry_apply_pair]

private theorem give_if_same (b : Bool) (named setting) :
    Same fun ts : TcpSocks => if b then sockets.tcp.TcpSockets.give tcp ts named setting else ok ts := by
  intro ts mtu
  cases b with
  | true => exact give_same named setting ts mtu
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok]

private theorem Same.andThen {one two : TcpSocks → Result TcpSocks} (first : Same one) (second : Same two) :
    Same (fun ts => do let next ← one ts; two next) := by
  intro ts mtu
  dsimp only
  rw [first ts mtu, Std.bind_assoc, Std.bind_assoc]
  exact congrArg _ (funext fun next => (Std.bind_ok _ _).trans (second next mtu))

private theorem Same.after {α : Type} (x : Result α) {run : α → TcpSocks → Result TcpSocks} (each : ∀ a, Same (run a)) :
    Same (fun ts => do let a ← x; run a ts) := by
  intro ts mtu
  exact bind_after fun a => each a ts mtu

private theorem give_each_same (named old new) :
    Same fun ts : TcpSocks => sockets.tcp.TcpSockets.give_each tcp ts named old new := by
  unfold sockets.tcp.TcpSockets.give_each
  obtain ⟨_, counted⟩ := StackEffect.counted_user_timeout_returns new.user_timeout_us
  simp only [counted, Std.bind_ok]
  refine (give_if_same _ _ _).andThen <| (give_if_same _ _ _).andThen <| (give_if_same _ _ _).andThen <|
    Same.after _ fun same4 => Same.andThen ?_ <| (give_if_same _ _ _).andThen <| Same.after _ fun same6 =>
      Same.andThen ?_ <| (give_if_same _ _ _).andThen ?_
  · cases same4 with
    | true => exact fun _ _ => by simp only [↓reduceIte, Std.bind_ok]
    | false => exact Same.after _ fun _ => give_same _ _
  · cases same6 with
    | true => exact fun _ _ => by simp only [↓reduceIte, Std.bind_ok]
    | false => exact Same.after _ fun _ => give_same _ _
  · intro ts mtu
    dsimp only
    split
    · exact ((give_same _ _).andThen (give_same _ _)) ts mtu
    · simp only [Std.bind_ok]

private theorem give_changed_same (named old new) :
    Same fun ts : TcpSocks => sockets.tcp.TcpSockets.give_changed tcp ts named old new := by
  unfold sockets.tcp.TcpSockets.give_changed
  refine Same.after _ fun b => ?_
  cases b with
  | true => exact fun _ _ => by simp only [↓reduceIte, Std.bind_ok]
  | false => exact give_each_same _ _ _

private theorem finish_open_same (at_ named local_) :
    Same fun ts : TcpSocks => sockets.tcp.TcpSockets.finish_open tcp ts at_ named local_ := by
  intro ts mtu
  have settings : sockets.tcp.TcpSockets.settings_at tcp (toldTable ts mtu) at_ =
      sockets.tcp.TcpSockets.settings_at tcp ts at_ := rfl
  unfold sockets.tcp.TcpSockets.finish_open sockets.tcp.TcpSockets.mark_input
  dsimp only
  rw [settings]
  refine bind_after fun _ => bind_pair_after fun _ _ => bind_pair_after fun _ _ => bind_pair_after fun _ _ => ?_
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  exact give_changed_same (tcp := tcp) _ _ _
    { ts with entries := _, due_at := 0#u64, input := true, touched := true, called := true } mtu

/-! ## The passive open -/

private theorem open_refused_at {ts next : TcpSocks} {at_ : Usize} {port : U16} {bound} {error} {answer}
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp ts (.OpenPassive at_ port bound) error = ok (answer, next))
    (mtu : U32) : sockets.tcp_calls.TcpSockets.open_refused tcp (toldTable ts mtu) (.OpenPassive at_ port bound) error =
      ok (answer, toldTable next mtu) := by
  unfold sockets.tcp_calls.TcpSockets.open_refused at run ⊢
  obtain ⟨again, asked, run⟩ := Library.bind_ok_inv run
  rw [asked, Std.bind_ok]
  cases again with
  | false => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl
  | true =>
    simp only [↓reduceIte] at run ⊢
    obtain ⟨⟨some_, one⟩, pulled, run⟩ := Library.bind_ok_inv run
    rw [pull_reports_at pulled mtu, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
    cases some_ with
    | false => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl
    | true =>
      simp only [↓reduceIte] at run ⊢
      obtain ⟨⟨host_, host⟩, called, run⟩ := Library.bind_ok_inv run
      rw [(tcp_host_call_ignores_mtu (mem := TcpMem) one.now (.OpenPassive at_ port bound) nofun).at called mtu, Std.bind_ok]
      simp only [Std.uncurry_apply_pair] at run ⊢
      cases host_ <;> (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl)

private theorem open_passive_at {ts next : TcpSocks} {at_ : Usize} {port : U16} {bound}
    {answer} (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts at_ port bound = ok (answer, next)) (mtu : U32) :
    sockets.tcp_calls.TcpSockets.open_passive tcp (toldTable ts mtu) at_ port bound = ok (answer, toldTable next mtu) := by
  unfold sockets.tcp_calls.TcpSockets.open_passive at run ⊢
  obtain ⟨⟨host_, host⟩, called, run⟩ := Library.bind_ok_inv run
  rw [(tcp_host_call_ignores_mtu (mem := TcpMem) ts.now (.OpenPassive at_ port bound) nofun).at called mtu, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at run ⊢
  cases host_ with
  | Refused _ => exact open_refused_at run mtu
  | Named _ | Taken | Received _ | Status _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl

private theorem abort_before_open_same (at_) :
    Same fun ts : TcpSocks => sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_ := by
  intro ts mtu
  unfold sockets.tcp_calls.TcpSockets.abort_before_open sockets.tcp.TcpSockets.mark_input
  dsimp only
  have again := tcp_abort_at_ignores_mtu (mem := TcpMem) ts.now at_ ts.host mtu
  dsimp only at again
  rw [again, Std.bind_assoc, Std.bind_assoc]
  refine congrArg _ (funext fun (aborted, host) => ?_)
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  cases aborted with
  | none => simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
  | some b => cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]

private theorem listen_after_time_wait_at {ts next : TcpSocks} {at_ : Usize} {port : U16} {bound} {answer}
    (run : sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp ts at_ port bound = ok (answer, next)) (mtu : U32) :
    sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp (toldTable ts mtu) at_ port bound =
      ok (answer, toldTable next mtu) := by
  unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at run ⊢
  obtain ⟨state, asked, run⟩ := Library.bind_ok_inv run
  have same_ : stream.Tcp.row_state TcpMem (toldTable ts mtu).host at_ = ok state := asked
  rw [same_, Std.bind_ok]
  obtain ⟨waits, waiting, run⟩ := Library.bind_ok_inv run
  rw [waiting, Std.bind_ok]
  cases waits with
  | false => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl
  | true =>
    simp only [↓reduceIte] at run ⊢
    obtain ⟨one, aborted, run⟩ := Library.bind_ok_inv run
    rw [(abort_before_open_same (tcp := tcp) at_).at aborted mtu, Std.bind_ok]
    obtain ⟨⟨opened, two⟩, open_, run⟩ := Library.bind_ok_inv run
    rw [open_passive_at open_ mtu, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
    cases opened <;> (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl)

/-- `listen` gives the same after the word of any device MTU. -/
theorem tcp_listen_told {ts next : TcpSocks} {handle : sockets.TcpHandle} {local_ : sockets.ListenEndpoint} {answer}
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts handle local_ = ok (answer, next)) (mtu : U32) :
    sockets.tcp_calls.TcpSockets.listen tcp (toldTable ts mtu) handle local_ = ok (answer, toldTable next mtu) := by
  unfold sockets.tcp_calls.TcpSockets.listen at run ⊢
  obtain ⟨found, lookup, run⟩ := Library.bind_ok_inv run
  have same_ : sockets.tcp.TcpSockets.row_of tcp (toldTable ts mtu) handle = ok found := lookup
  rw [same_, Std.bind_ok]
  cases found with
  | Err _ => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl
  | Ok at_ =>
    dsimp only at run ⊢
    by_cases zero : local_.port = 0#u16
    · rw [ite_eq_left zero] at run ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl
    · rw [ite_eq_right zero] at run ⊢
      obtain ⟨bound, isBound, run⟩ := Library.bind_ok_inv run
      rw [isBound, Std.bind_ok]
      obtain ⟨⟨opened, one⟩, open_, run⟩ := Library.bind_ok_inv run
      rw [open_passive_at open_ mtu, Std.bind_ok]
      simp only [Std.uncurry_apply_pair] at run ⊢
      cases opened with
      | Ok _ =>
        obtain ⟨_, finished, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        dsimp only
        rw [(finish_open_same (tcp := tcp) at_ _ local_).at finished mtu, Std.bind_ok]
      | Err _ =>
        dsimp only at run ⊢
        obtain ⟨⟨waited, two⟩, after, run⟩ := Library.bind_ok_inv run
        rw [listen_after_time_wait_at after mtu, Std.bind_ok]
        simp only [Std.uncurry_apply_pair] at run ⊢
        obtain ⟨flow, branch, run⟩ := Library.bind_ok_inv run
        rw [branch, Std.bind_ok]
        cases flow with
        | Continue _ =>
          obtain ⟨_, finished, run⟩ := Library.bind_ok_inv run
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          dsimp only
          rw [(finish_open_same (tcp := tcp) at_ _ local_).at finished mtu, Std.bind_ok]
        | Break _ =>
          obtain ⟨_, back, run⟩ := Library.bind_ok_inv run
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
          dsimp only
          rw [back, Std.bind_ok]

/-- A `listen` that is taken marks the table as the word of an interface does. -/
theorem tcp_listen_marks {ts next : TcpSocks} {handle : sockets.TcpHandle} {local_ : sockets.ListenEndpoint}
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts handle local_ = ok (.Ok (), next)) (mtu : U32) :
    toldTable next mtu = tableAtMtu next mtu := by
  obtain ⟨-, _, _, opened, -, -, finish⟩ := StackEffect.tcp_listen_taken run
  obtain ⟨_, _, _, -, -, gave⟩ := StackEffect.tcpSockets_finish_open_ran finish
  have marked := Library.ok_inj (gave.symm.trans ((give_changed_same (tcp := tcp) _ _ _).at gave opened.host.device_mtu))
  rw [marked]

private theorem abort_before_open_at_mtu {ts next : TcpSocks} {at_ : Usize}
    (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_ = ok next) (mtu : U32) :
    sockets.tcp_calls.TcpSockets.abort_before_open tcp (tableAtMtu ts mtu) at_ = ok (tableAtMtu next mtu) := by
  obtain ⟨aborted, host, abort, rfl⟩ := StackEffect.tcpSockets_abort_before_open_ran run
  unfold sockets.tcp_calls.TcpSockets.abort_before_open sockets.tcp.TcpSockets.mark_input
  rw [(tcp_abort_at_ignores_mtu (mem := TcpMem) ts.now at_).at abort mtu, Std.bind_ok]
  rcases aborted with _ | _ | _ <;> simp [tableAtMtu]

/-- `connect` writes the interface's device MTU over what it finds, so a connect that opens a
connection returns the same table. -/
theorem tcp_connect_at_mtu {ts next : TcpSocks} {handle : sockets.TcpHandle} {i i' : ifaceOn! lm im}
    {remote : addresses.Endpoint} {local_ : sockets.ListenEndpoint}
    (run : sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem ts handle i remote local_ = ok (.Ok (), next, i')) (mtu : U32) :
    sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem (tableAtMtu ts mtu) handle i remote local_ = ok (.Ok (), next, i') := by
  unfold sockets.tcp_calls.TcpSockets.connect at run ⊢
  obtain ⟨found, lookup, run⟩ := Library.bind_ok_inv run
  have same_ : sockets.tcp.TcpSockets.row_of tcp (tableAtMtu ts mtu) handle = ok found := lookup
  rw [same_, Std.bind_ok]
  cases found with
  | Err _ => cases (Library.ok_pair_inj run).1
  | Ok at_ =>
    dsimp only at run ⊢
    obtain ⟨state, asked, run⟩ := Library.bind_ok_inv run
    have same_ : sockets.tcp.TcpSockets.state_at tcp (tableAtMtu ts mtu) at_ = ok state := asked
    rw [same_, Std.bind_ok]
    obtain ⟨may, opens, run⟩ := Library.bind_ok_inv run
    rw [opens, Std.bind_ok]
    cases may with
    | false => cases (Library.ok_pair_inj run).1
    | true =>
      simp only [↓reduceIte] at run ⊢
      obtain ⟨ends, active, run⟩ := Library.bind_ok_inv run
      rw [active, Std.bind_ok]
      obtain ⟨flow, branch, run⟩ := Library.bind_ok_inv run
      rw [branch, Std.bind_ok]
      cases flow with
      | Break residual =>
        obtain ⟨_, back, run⟩ := Library.bind_ok_inv run
        obtain rfl := (Library.ok_pair_inj run).1
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at back
        cases residual with
        | Ok none_ => cases none_
        | Err _ =>
          obtain ⟨_, -, back⟩ := Library.bind_ok_inv back
          cases Library.ok_inj back
      | Continue ends =>
        obtain ⟨source, drawn⟩ := ends
        simp only [Std.uncurry_apply_pair] at run ⊢
        obtain ⟨⟨cx1, port⟩, drew, run⟩ := Library.bind_ok_inv run
        rw [drew, Std.bind_ok]
        simp only [Std.uncurry_apply_pair] at run ⊢
        obtain ⟨waits, waiting, run⟩ := Library.bind_ok_inv run
        rw [waiting, Std.bind_ok]
        obtain ⟨one, aborted, run⟩ := Library.bind_ok_inv run
        have again : (if waits then sockets.tcp_calls.TcpSockets.abort_before_open tcp (tableAtMtu ts mtu) at_
            else ok (tableAtMtu ts mtu)) = ok (tableAtMtu one mtu) := by
          cases waits with
          | true => exact abort_before_open_at_mtu aborted mtu
          | false => cases Library.ok_inj aborted; rfl
        rw [again, Std.bind_ok]
        exact run

/-- `add_tcp` gives the same after the word of any device MTU, whatever else is in the set. -/
theorem add_tcp_told {ss next : Socks} {answer}
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (answer, next)) (other : Socks) (mtu : U32) :
    sockets.SocketSet.add_tcp tcp udp { other with tcp := toldTable ss.tcp mtu } =
      ok (answer, { other with tcp := toldTable next.tcp mtu }) := by
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add at run ⊢
  obtain ⟨⟨_, _⟩, added, run⟩ := Library.bind_ok_inv run
  obtain ⟨rows, count, added⟩ := Library.bind_ok_inv added
  obtain ⟨⟨_, _, _⟩, loop, added⟩ := Library.bind_ok_inv added
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj added
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have same_ : sockets.tcp.TcpSockets.rows tcp (toldTable ss.tcp mtu) = ok rows := count
  simp only [same_, loop, Std.bind_ok, Std.uncurry_apply_pair]

/-- `add_tcp` reads only the entries of TCP's table and how many are in use. -/
theorem adds_tcp_of_same {ss other : Socks} {answer} (entries : other.tcp.entries = ss.tcp.entries)
    (count : other.tcp.count = ss.tcp.count) (set : other.tcp.set = ss.tcp.set) (rows : other.tcp.host.rows = ss.tcp.host.rows) :
    (∃ after, sockets.SocketSet.add_tcp tcp udp ss = ok (answer, after)) →
      ∃ after, sockets.SocketSet.add_tcp tcp udp other = ok (answer, after) := by
  rintro ⟨_, run⟩
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add at run ⊢
  obtain ⟨⟨_, _⟩, added, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, counted, added⟩ := Library.bind_ok_inv added
  obtain ⟨⟨_, _, _⟩, loop, added⟩ := Library.bind_ok_inv added
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj added
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj run
  rw [StackEffect.tcpSockets_rows_eq, ← rows, ← StackEffect.tcpSockets_rows_eq] at counted
  simp [entries, count, set, counted, loop]

theorem socket_set_new_at_mtu {id : U32} {host : Tcp TM B G C O} {entries : TE} {layer_ : fictionet_layer_udp.Udp UM U P Rows Addr}
    {udpEntries : UE} {caps : sockets.Capacities} {ss : Socks}
    (run : sockets.SocketSet.new tcp udp id (host, entries) (layer_, udpEntries) caps = ok (.Ok ss)) (mtu : U32) :
    sockets.SocketSet.new tcp udp id ({ host with device_mtu := mtu }, entries) (layer_, udpEntries) caps =
      ok (.Ok { ss with tcp := tableAtMtu ss.tcp mtu }) := by
  obtain ⟨one, _, two, _, _, _, _, _, made, udpMade, matched, udpMatched, tcpCount, tcpWidth, udpCount, udpWidth,
    tcpFree, udpFree, ⟨_, _, tcpTold, udpTold, sizes⟩, rfl⟩ := StackEffect.socketSet_new_ok_iff.mp run
  have made' : sockets.tcp.TcpSockets.new tcp id { host with device_mtu := mtu } entries caps.tcp_receive caps.tcp_send =
      ok (tableAtMtu one mtu) := by
    unfold sockets.tcp.TcpSockets.new at made ⊢
    cases Library.ok_inj made; rfl
  have matched' : sockets.tcp.TcpSockets.entries_match tcp (tableAtMtu one mtu) = ok (true, tableAtMtu two mtu) := by
    unfold sockets.tcp.TcpSockets.entries_match at matched ⊢
    obtain ⟨rows, count, matched⟩ := Library.bind_ok_inv matched
    have count' : sockets.tcp.TcpSockets.rows tcp (tableAtMtu one mtu) = ok rows := count
    rw [count', Std.bind_ok]
    obtain ⟨⟨_, _⟩, view, matched⟩ := Library.bind_ok_inv matched
    dsimp only
    rw [view, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at matched ⊢
    split at matched <;> rename_i rowsFit
    · cases (Library.ok_pair_inj matched).1
    · rw [ite_eq_right rowsFit]
      obtain ⟨_, looped, matched⟩ := Library.bind_ok_inv matched
      rw [looped, Std.bind_ok]
      cases (Library.ok_pair_inj matched).2; rfl
  exact StackEffect.socketSet_new_ok_iff.mpr ⟨_, _, _, _, _, _, _, _, made', udpMade, matched', udpMatched,
    tcpCount, tcpWidth, udpCount, udpWidth,
    (TcpLayerTopStart.set_device_mtu_in_use _ two.host mtu).trans tcpFree, udpFree,
    ⟨_, _, (TcpTop.set_device_mtu_buffer_sizes two.host mtu).trans tcpTold, udpTold, sizes⟩, rfl⟩

#print axioms tcp_listen_told
#print axioms tcp_listen_marks
#print axioms tcp_connect_at_mtu
#print axioms add_tcp_told
#print axioms adds_tcp_of_same
#print axioms socket_set_new_at_mtu

end StackGlue.Poll
