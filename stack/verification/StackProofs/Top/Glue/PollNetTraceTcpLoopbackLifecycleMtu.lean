import StackProofs.Top.Glue.PollTcpHostIgnoresMtu
import FictionetStack.Groups.sockets_Capacities
import FictionetStack.Groups.sockets_tag_of
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_abort_before_open
import FictionetStack.Groups.sockets_tcp_calls_bad_remote
import CoreProofs.Lemmas.Loop.Admissible

/-! # The sockets before the first connect, at any device MTU

The constructors leave TCP without the interface's device MTU. The first connect writes it.
`SocketSet.new`, `add_tcp` and `listen` do not read it and leave it as it was. `connect` does not
read what it finds there. So a listen and a connect whose runs are known at one MTU are known at
the other: the connect returns the very same table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The table with another device MTU in its TCP host. -/
abbrev tableAtMtu {TM TE B G C O : Type} (ts : sockets.tcp.TcpSockets TM TE B G C O) (mtu : U32) :
    sockets.tcp.TcpSockets TM TE B G C O := { ts with host := { ts.host with device_mtu := mtu } }

/-- A step of the table that gives the same at any device MTU, and keeps the one it finds. -/
private def Same (run : TcpSocks → Result TcpSocks) : Prop :=
  ∀ (ts : TcpSocks) (mtu : U32), run (tableAtMtu ts mtu) = (do let next ← run ts; ok (tableAtMtu next mtu))

private theorem Same.at {run : TcpSocks → Result TcpSocks} (same_ : Same run) {ts next : TcpSocks}
    (ran : run ts = ok next) (mtu : U32) : run (tableAtMtu ts mtu) = ok (tableAtMtu next mtu) := by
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
    sockets.tcp.TcpSockets.pull_one tcp (tableAtMtu ts mtu) now = ok (more, tableAtMtu next mtu) := by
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
      sockets.tcp.TcpSockets.keep_reports_loop tcp (tableAtMtu ts mtu) now = ok (tableAtMtu next mtu) := by
  apply sockets.tcp.TcpSockets.keep_reports_loop.fixpoint_induct tcp now
    (motive := fun loop => ∀ (ts next : TcpSocks), loop ts = ok next →
      sockets.tcp.TcpSockets.keep_reports_loop tcp (tableAtMtu ts mtu) now = ok (tableAtMtu next mtu))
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
    sockets.tcp.TcpSockets.pull_reports tcp (tableAtMtu ts mtu) now = ok (some_, tableAtMtu next mtu) := by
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
  have settings : sockets.tcp.TcpSockets.settings_at tcp (tableAtMtu ts mtu) at_ =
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
    (mtu : U32) : sockets.tcp_calls.TcpSockets.open_refused tcp (tableAtMtu ts mtu) (.OpenPassive at_ port bound) error =
      ok (answer, tableAtMtu next mtu) := by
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
    sockets.tcp_calls.TcpSockets.open_passive tcp (tableAtMtu ts mtu) at_ port bound = ok (answer, tableAtMtu next mtu) := by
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
    sockets.tcp_calls.TcpSockets.listen_after_time_wait tcp (tableAtMtu ts mtu) at_ port bound =
      ok (answer, tableAtMtu next mtu) := by
  unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at run ⊢
  obtain ⟨state, asked, run⟩ := Library.bind_ok_inv run
  have same_ : stream.Tcp.row_state TcpMem (tableAtMtu ts mtu).host at_ = ok state := asked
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

/-- `listen` gives the same at any device MTU. -/
theorem tcp_listen_at_mtu {ts next : TcpSocks} {handle : sockets.TcpHandle} {local_ : sockets.ListenEndpoint} {answer}
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts handle local_ = ok (answer, next)) (mtu : U32) :
    sockets.tcp_calls.TcpSockets.listen tcp (tableAtMtu ts mtu) handle local_ = ok (answer, tableAtMtu next mtu) := by
  unfold sockets.tcp_calls.TcpSockets.listen at run ⊢
  obtain ⟨found, lookup, run⟩ := Library.bind_ok_inv run
  have same_ : sockets.tcp.TcpSockets.row_of tcp (tableAtMtu ts mtu) handle = ok found := lookup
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

/-- `connect` writes the interface's device MTU over what it finds, so a connect that opens a
connection returns the same table. -/
theorem tcp_connect_at_mtu {ts next : TcpSocks} {handle : sockets.TcpHandle} {cx cx' : iface.context.Context}
    {remote : sockets.Endpoint} {local_ : sockets.ListenEndpoint}
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts handle cx remote local_ = ok (.Ok (), next, cx')) (mtu : U32) :
    sockets.tcp_calls.TcpSockets.connect tcp (tableAtMtu ts mtu) handle cx remote local_ = ok (.Ok (), next, cx') := by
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
          | true => exact (abort_before_open_same (tcp := tcp) at_).at aborted mtu
          | false => cases Library.ok_inj aborted; rfl
        rw [again, Std.bind_ok]
        exact run

theorem add_tcp_at_mtu {ss next : Socks} {answer}
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (answer, next)) (mtu : U32) :
    sockets.SocketSet.add_tcp tcp udp { ss with tcp := tableAtMtu ss.tcp mtu } =
      ok (answer, { next with tcp := tableAtMtu next.tcp mtu }) := by
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add at run ⊢
  obtain ⟨⟨_, _⟩, added, run⟩ := Library.bind_ok_inv run
  obtain ⟨rows, count, added⟩ := Library.bind_ok_inv added
  obtain ⟨⟨_, _, _⟩, loop, added⟩ := Library.bind_ok_inv added
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj added
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have same_ : sockets.tcp.TcpSockets.rows tcp (tableAtMtu ss.tcp mtu) = ok rows := count
  simp only [same_, loop, Std.bind_ok, Std.uncurry_apply_pair]

theorem socket_set_new_at_mtu {id : U32} {host : Tcp TM B G C O} {entries : TE} {layer_ : fictionet_layer_udp.Udp UM U P Rows Addr}
    {udpEntries : UE} {caps : sockets.Capacities} {ss : Socks}
    (run : sockets.SocketSet.new tcp udp id (host, entries) (layer_, udpEntries) caps = ok (.Ok ss)) (mtu : U32) :
    sockets.SocketSet.new tcp udp id ({ host with device_mtu := mtu }, entries) (layer_, udpEntries) caps =
      ok (.Ok { ss with tcp := tableAtMtu ss.tcp mtu }) := by
  unfold sockets.SocketSet.new at run ⊢
  simp only [Std.uncurry_apply_pair] at run ⊢
  obtain ⟨one, made, run⟩ := Library.bind_ok_inv run
  have made' : sockets.tcp.TcpSockets.new tcp id { host with device_mtu := mtu } entries caps.tcp_receive caps.tcp_send =
      ok (tableAtMtu one mtu) := by
    unfold sockets.tcp.TcpSockets.new at made ⊢
    cases Library.ok_inj made; rfl
  rw [made', Std.bind_ok]
  obtain ⟨_, udpMade, run⟩ := Library.bind_ok_inv run
  rw [udpMade, Std.bind_ok]
  obtain ⟨⟨fits, two⟩, matched, run⟩ := Library.bind_ok_inv run
  have matched' : sockets.tcp.TcpSockets.entries_match tcp (tableAtMtu one mtu) = ok (fits, tableAtMtu two mtu) := by
    unfold sockets.tcp.TcpSockets.entries_match at matched ⊢
    obtain ⟨rows, count, matched⟩ := Library.bind_ok_inv matched
    have count' : sockets.tcp.TcpSockets.rows tcp (tableAtMtu one mtu) = ok rows := count
    rw [count', Std.bind_ok]
    obtain ⟨⟨_, _⟩, view, matched⟩ := Library.bind_ok_inv matched
    dsimp only
    rw [view, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at matched ⊢
    split at matched <;> rename_i rowsFit
    · rw [ite_eq_left rowsFit]
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj matched; rfl
    · rw [ite_eq_right rowsFit]
      obtain ⟨_, looped, matched⟩ := Library.bind_ok_inv matched
      rw [looped, Std.bind_ok]
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj matched; rfl
  rw [matched', Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at run ⊢
  cases fits with
  | false => cases Library.ok_inj run
  | true =>
    simp only [↓reduceIte] at run ⊢
    obtain ⟨⟨udpFits, _⟩, udpMatched, run⟩ := Library.bind_ok_inv run
    rw [udpMatched, Std.bind_ok]
    simp only [Std.uncurry_apply_pair] at run ⊢
    cases udpFits with
    | false => cases Library.ok_inj run
    | true =>
      simp only [↓reduceIte] at run ⊢
      obtain ⟨rows, count, run⟩ := Library.bind_ok_inv run
      have count' : sockets.tcp.TcpSockets.rows tcp (tableAtMtu two mtu) = ok rows := count
      rw [count', Std.bind_ok]
      obtain ⟨_, small, run⟩ := Library.bind_ok_inv run
      rw [small, Std.bind_ok]
      obtain ⟨_, udpCount, run⟩ := Library.bind_ok_inv run
      rw [udpCount, Std.bind_ok]
      obtain ⟨_, udpSmall, run⟩ := Library.bind_ok_inv run
      rw [udpSmall, Std.bind_ok]
      split at run <;> rename_i small
      · cases Library.ok_inj run
      · rw [ite_eq_right small]
        cases Library.ok_inj run; rfl

#print axioms tcp_listen_at_mtu
#print axioms tcp_connect_at_mtu
#print axioms add_tcp_at_mtu
#print axioms socket_set_new_at_mtu

end StackGlue.Poll
