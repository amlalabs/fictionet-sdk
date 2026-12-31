import Library
import FictionetStack.Groups.sockets_listener_SocketSet_accept
import FictionetStack.Groups.sockets_listener_SocketSet_abort_listener
import FictionetStack.Groups.sockets_listener_SocketSet_close_listener
import FictionetStack.Groups.sockets_listener_SocketSet_listen
import FictionetStack.Groups.sockets_listener_SocketSet_nothing_to_hand_over
import FictionetStack.Groups.sockets_listener_TcpSockets_set_listener_options_loop

/-! # What the calls on a listener do to its sockets, one after the other

A listener's sockets form a list, each naming the next (`next_of`). `listen` and `accept` take fresh sockets (`FillRun`),
`accept` goes along the list for one with a connection to hand over (`MadeRun`), and `close_listener` and
`abort_listener` give up each of them (`GiveUpRun`); crates/stack/src/sockets/listener.rs. Every rule below is one
turn of a loop of the generated code, with the checks that pick it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} (tcp : sockets.TcpMemory TM TE B G C O)
  (udp : sockets.UdpMemory UM UE U P Rows Addr)

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Table" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Listening" => sockets.listener.Listening
local notation "AcceptAnswer" => core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError

/-- What `listen_fresh` did: the host has no name left; no socket is free, or its memory is refused; or a fresh one,
which it asked for the listener's options and for LISTEN. What the two answered is not looked at. -/
inductive ListenFreshRun (ss : Socks) (listener : Listening) : Option sockets.TcpHandle → Socks → Prop where
  | noName (none_ : fictionet_layer_tcp.stream.Tcp.names_left tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host =
      ok false) : ListenFreshRun ss listener none ss
  | full {ss' : Socks}
      (left : fictionet_layer_tcp.stream.Tcp.names_left tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host = ok true)
      (add : sockets.SocketSet.add_tcp tcp udp ss listener.buffers = ok (.Err (), ss')) :
      ListenFreshRun ss listener none ss'
  | listening {h : sockets.TcpHandle} {ss1 : Socks} {ts ts1 : Table}
      {taken : core.result.Result Unit sockets.tcp.OptionsError}
      {listened : core.result.Result Unit sockets.tcp.ListenError}
      (left : fictionet_layer_tcp.stream.Tcp.names_left tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host = ok true)
      (add : sockets.SocketSet.add_tcp tcp udp ss listener.buffers = ok (.Ok h, ss1))
      (set : sockets.tcp.TcpSockets.set_options tcp ss1.tcp h listener.options = ok (taken, ts))
      (listen : sockets.tcp_calls.TcpSockets.listen tcp ts h listener.«local» = ok (listened, ts1)) :
      ListenFreshRun ss listener (some h) { ss1 with tcp := ts1 }

/-- `next` is written as what follows `last`, if there is a last socket. -/
inductive LinkedAfter (table : Table) (next : Option sockets.TcpHandle) : Option sockets.TcpHandle → Table → Prop where
  | first : LinkedAfter table next none table
  | after {last : sockets.TcpHandle} {table' : Table}
      (run : sockets.tcp_calls.TcpSockets.set_next tcp table last next = ok table') :
      LinkedAfter table next (some last) table'

/-- The listener takes fresh sockets until it holds its backlog or one is refused. -/
inductive FillRun : Socks → Listening → Socks → Listening → Prop where
  | whole {ss : Socks} {listener : Listening} (enough : ¬ listener.held < listener.backlog) :
      FillRun ss listener ss listener
  | refused {ss ss' : Socks} {listener : Listening} (short : listener.held < listener.backlog)
      (fresh : ListenFreshRun tcp udp ss listener none ss') : FillRun ss listener ss' listener
  | socket {ss mid last : Socks} {table : Table} {listener kept : Listening} {h : sockets.TcpHandle} {held : Usize}
      (short : listener.held < listener.backlog) (fresh : ListenFreshRun tcp udp ss listener (some h) mid)
      (linked : LinkedAfter tcp mid.tcp (some h) listener.last table) (one : held.val = listener.held.val + 1)
      (more : FillRun { mid with tcp := table }
        { listener with first := listener.last.elim (some h) fun _ => listener.first, last := some h, held } last kept) :
      FillRun ss listener last kept

/-- The handshake of the socket is not over: it is in LISTEN or SYN-RECEIVED, or in a later state with its own SYN not
acknowledged, as after a CLOSE in SYN-RECEIVED (RFC 9293 3.10.4). -/
def AcceptWaits (table : Table) (h : sockets.TcpHandle) (state : sockets.tcp.State) : Prop :=
  state = .Listen ∨ state = .SynReceived ∨
    (state ≠ .Closed ∧ sockets.tcp.TcpSockets.syn_acknowledged tcp table h = ok false)

/-- The socket has a connection to hand over: its SYN is acknowledged, or it is closed with an octet or another end
left to read. -/
def AcceptReady (ss : Socks) (h : sockets.TcpHandle) (state : sockets.tcp.State) : Prop :=
  state = .Closed ∧ sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok false ∨
    (state ≠ .Closed ∧ state ≠ .Listen ∧ state ≠ .SynReceived) ∧ sockets.tcp.TcpSockets.syn_acknowledged tcp ss.tcp h = ok true

/-- The socket `h` stands in the row `at_`, in the state `state`. -/
structure StandsAt (table : Table) (h : sockets.TcpHandle) (at_ : Usize) (state : sockets.tcp.State) : Prop where
  row : sockets.tcp.TcpSockets.row_of tcp table h = ok (.Ok at_)
  state : sockets.tcp.TcpSockets.state_at tcp table at_ = ok state

/-- Along the list from `here`, `left` sockets at most, for the first with a connection to hand over. `refused` is
whether a socket could not listen again. -/
inductive MadeRun (at_ : sockets.ListenEndpoint) : Socks → Option sockets.TcpHandle → Option sockets.TcpHandle → Usize → Bool →
    core.result.Result (Option (Option sockets.TcpHandle × sockets.TcpHandle)) sockets.listener.AcceptError → Socks → Prop where
  | end_ {ss : Socks} {before here : Option sockets.TcpHandle} {left : Usize} {refused : Bool}
      (over : left = 0#usize ∨ here = none) :
      MadeRun at_ ss before here left refused (if refused then .Err .InvalidState else .Ok none) ss
  | stale {ss : Socks} {before : Option sockets.TcpHandle} {h : sockets.TcpHandle} {left : Usize} {refused : Bool}
      (some_ : 0 < left.val) (row : sockets.tcp.TcpSockets.row_of tcp ss.tcp h = ok (.Err ())) :
      MadeRun at_ ss before (some h) left refused (.Err .InvalidHandle) ss
  | made {ss : Socks} {before : Option sockets.TcpHandle} {h : sockets.TcpHandle} {left row : Usize} {refused : Bool}
      {state : sockets.tcp.State} (some_ : 0 < left.val) (stands : StandsAt tcp ss.tcp h row state)
      (ready : AcceptReady tcp udp ss h state) : MadeRun at_ ss before (some h) left refused (.Ok (some (before, h))) ss
  | waits {ss last : Socks} {before next : Option sockets.TcpHandle} {h : sockets.TcpHandle} {left less row : Usize}
      {refused : Bool} {state : sockets.tcp.State} {answer} (one : left.val = less.val + 1)
      (stands : StandsAt tcp ss.tcp h row state) (waits : AcceptWaits tcp ss.tcp h state)
      (follows : sockets.tcp_calls.TcpSockets.next_of tcp ss.tcp h = ok next)
      (more : MadeRun at_ ss (some h) next less refused answer last) :
      MadeRun at_ ss before (some h) left refused answer last
  | again {ss last : Socks} {table : Table} {before next : Option sockets.TcpHandle} {h : sockets.TcpHandle}
      {left less row : Usize} {refused : Bool} {listened : core.result.Result Unit sockets.tcp.ListenError} {answer}
      (one : left.val = less.val + 1) (stands : StandsAt tcp ss.tcp h row .Closed)
      (nothing : sockets.listener.SocketSet.nothing_to_hand_over tcp udp ss h = ok true)
      (listen : sockets.tcp_calls.TcpSockets.listen tcp ss.tcp h at_ = ok (listened, table))
      (follows : sockets.tcp_calls.TcpSockets.next_of tcp table h = ok next)
      (more : MadeRun at_ { ss with tcp := table } (some h) next less (refused || listened matches .Err _) answer last) :
      MadeRun at_ ss before (some h) left refused answer last

/-- `h`, which came after `before`, leaves the list. -/
inductive UnlinkRun (ss : Socks) (listener : Listening) (before : Option sockets.TcpHandle) (h : sockets.TcpHandle) :
    Socks → Listening → Prop where
  | left {next : Option sockets.TcpHandle} {alone table : Table} {held : Usize}
      (follows : sockets.tcp_calls.TcpSockets.next_of tcp ss.tcp h = ok next)
      (ends : sockets.tcp_calls.TcpSockets.set_next tcp ss.tcp h none = ok alone)
      (linked : LinkedAfter tcp alone next before table) (one : listener.held.val = held.val + 1) :
      UnlinkRun ss listener before h { ss with tcp := table }
        { listener with
          first := before.elim next fun _ => listener.first
          last := if next = none then before else listener.last, held }

/-- What `accept` did. -/
inductive AcceptRun (ss : Socks) (listener : Listening) : AcceptAnswer → Socks → Listening → Prop where
  | refused {why : sockets.listener.AcceptError} {ss' : Socks}
      (made : MadeRun tcp udp listener.«local» ss none listener.first listener.held false (.Err why) ss') :
      AcceptRun ss listener (.Err why) ss' listener
  | none {mid last : Socks} {kept : Listening}
      (made : MadeRun tcp udp listener.«local» ss none listener.first listener.held false (.Ok none) mid)
      (fill : FillRun tcp udp mid listener last kept) : AcceptRun ss listener (.Ok none) last kept
  | client {mid without last : Socks} {less kept : Listening} {before : Option sockets.TcpHandle} {h : sockets.TcpHandle}
      (made : MadeRun tcp udp listener.«local» ss none listener.first listener.held false (.Ok (some (before, h))) mid)
      (unlink : UnlinkRun tcp mid listener before h without less) (fill : FillRun tcp udp without less last kept) :
      AcceptRun ss listener (.Ok (some h)) last kept

/-- Each of the `left` sockets from `here` on is given up; `gently`, one in SYN-RECEIVED is released. -/
inductive GiveUpRun (gently : Bool) :
    Socks → Option sockets.TcpHandle → Usize → core.result.Result Unit sockets.InvalidHandle → Socks → Prop where
  | end_ {ss : Socks} {here : Option sockets.TcpHandle} {left : Usize} (over : left = 0#usize ∨ here = none) :
      GiveUpRun gently ss here left (.Ok ()) ss
  | stale {ss : Socks} {h : sockets.TcpHandle} {left : Usize} (some_ : 0 < left.val)
      (row : sockets.tcp.TcpSockets.row_of tcp ss.tcp h = ok (.Err ())) : GiveUpRun gently ss (some h) left (.Err ()) ss
  | release {ss last : Socks} {table : Table} {next : Option sockets.TcpHandle} {h : sockets.TcpHandle}
      {left less row : Usize} {answer} (one : left.val = less.val + 1) (gentle : gently = true)
      (stands : StandsAt tcp ss.tcp h row .SynReceived)
      (follows : sockets.tcp_calls.TcpSockets.next_of tcp ss.tcp h = ok next)
      (run : sockets.tcp.TcpSockets.release tcp ss.tcp row = ok table)
      (more : GiveUpRun gently { ss with tcp := table } next less answer last) : GiveUpRun gently ss (some h) left answer last
  | remove {ss last : Socks} {table : Table} {next : Option sockets.TcpHandle} {h : sockets.TcpHandle}
      {left less row : Usize} {answer} (one : left.val = less.val + 1)
      (stands : sockets.tcp.TcpSockets.row_of tcp ss.tcp h = ok (.Ok row))
      (other : gently = true → ∃ state, sockets.tcp.TcpSockets.state_at tcp ss.tcp row = ok state ∧ state ≠ .SynReceived)
      (follows : sockets.tcp_calls.TcpSockets.next_of tcp ss.tcp h = ok next)
      (run : sockets.tcp.TcpSockets.remove tcp ss.tcp row = ok table)
      (more : GiveUpRun gently { ss with tcp := table } next less answer last) : GiveUpRun gently ss (some h) left answer last

/-- What `listen` did: an argument is refused; the sockets of the backlog are there; or one was refused, and those taken
before it are removed. -/
inductive OpenRun (ss : Socks) (at_ : sockets.ListenEndpoint) (backlog : Usize) (buffers : sockets.layout.TcpBuffers)
    (options : sockets.tcp.TcpOptions) : core.result.Result Listening sockets.listener.OpenError → Socks → Prop where
  | invalid (bad : backlog = 0#usize ∨ sockets.layout.tcp_fits buffers = ok false ∨ options.hop_limit = some 0#u8) :
      OpenRun ss at_ backlog buffers options (.Err .InvalidOption) ss
  | port (some_ : backlog ≠ 0#usize) (fits : sockets.layout.tcp_fits buffers = ok true)
      (hop : options.hop_limit ≠ some 0#u8) (zero : at_.port = 0#u16) :
      OpenRun ss at_ backlog buffers options (.Err .Unaddressable) ss
  | opened {ss' : Socks} {listener : Listening} (some_ : backlog ≠ 0#usize)
      (fits : sockets.layout.tcp_fits buffers = ok true) (hop : options.hop_limit ≠ some 0#u8) (port : at_.port ≠ 0#u16)
      (fill : FillRun tcp udp ss ⟨none, none, 0#usize, backlog, at_, buffers, options⟩ ss' listener)
      (whole : ¬ listener.held < backlog) : OpenRun ss at_ backlog buffers options (.Ok listener) ss'
  | full {mid ss' : Socks} {listener : Listening} {answer : core.result.Result Unit sockets.InvalidHandle}
      (some_ : backlog ≠ 0#usize)
      (fits : sockets.layout.tcp_fits buffers = ok true) (hop : options.hop_limit ≠ some 0#u8) (port : at_.port ≠ 0#u16)
      (fill : FillRun tcp udp ss ⟨none, none, 0#usize, backlog, at_, buffers, options⟩ mid listener)
      (short : listener.held < backlog) (back : GiveUpRun tcp false mid listener.first listener.held answer ss') :
      OpenRun ss at_ backlog buffers options (.Err .Full) ss'

/-- `set_listener_options`: each of the `left` sockets from `here` on is asked in turn, and one that refuses ends it. -/
inductive SetEachRun (options : sockets.tcp.TcpOptions) :
    Table → Option sockets.TcpHandle → Usize → core.result.Result Unit sockets.tcp.OptionsError → Table → Prop where
  | invalid {table : Table} {here : Option sockets.TcpHandle} {left : Usize} (over : left = 0#usize ∨ here = none)
      (hop : options.hop_limit = some 0#u8) : SetEachRun options table here left (.Err .InvalidOption) table
  | end_ {table : Table} {here : Option sockets.TcpHandle} {left : Usize} (over : left = 0#usize ∨ here = none)
      (hop : options.hop_limit ≠ some 0#u8) : SetEachRun options table here left (.Ok ()) table
  | refused {table table' : Table} {h : sockets.TcpHandle} {left : Usize} {why : sockets.tcp.OptionsError}
      (some_ : 0 < left.val) (set : sockets.tcp.TcpSockets.set_options tcp table h options = ok (.Err why, table')) :
      SetEachRun options table (some h) left (.Err why) table'
  | set {table table' last : Table} {next : Option sockets.TcpHandle} {h : sockets.TcpHandle} {left less : Usize} {answer}
      (one : left.val = less.val + 1)
      (set : sockets.tcp.TcpSockets.set_options tcp table h options = ok (.Ok (), table'))
      (follows : sockets.tcp_calls.TcpSockets.next_of tcp table' h = ok next)
      (more : SetEachRun options table' next less answer last) : SetEachRun options table (some h) left answer last

variable {tcp udp}

/-! ## Every run of the generated code is one of these -/

private theorem less_one {left less : Usize} (run : left - 1#usize = ok less) : left.val = less.val + 1 := by
  have := UScalar.sub_equiv left 1#usize
  rw [run] at this
  exact this.2.1

/-- Every run of `listen_fresh` is one of its arms. -/
theorem listen_fresh_run {ss ss' : Socks} {listener : Listening} {fresh : Option sockets.TcpHandle}
    (run : sockets.listener.SocketSet.listen_fresh tcp udp ss listener = ok (fresh, ss')) :
    ListenFreshRun tcp udp ss listener fresh ss' := by
  unfold sockets.listener.SocketSet.listen_fresh at run
  obtain ⟨said, left, run⟩ := Library.bind_ok_inv run
  cases said with
  | false =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .noName left
  | true =>
    obtain ⟨⟨added, ss1⟩, add, run⟩ := Library.bind_ok_inv run
    cases added with
    | Err _ =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .full left add
    | Ok h =>
      obtain ⟨⟨_, ts⟩, set, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, ts1⟩, listen, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .listening left add set listen

/-- Every run of `fill` is one of `FillRun`. -/
theorem fill_run {ss ss' : Socks} {listener kept : Listening}
    (filled : sockets.listener.SocketSet.fill tcp udp ss listener = ok (ss', kept)) : FillRun tcp udp ss listener ss' kept := by
  obtain ⟨⟨last, first, final, held, backlog, at_, buffers, options⟩, loop, run⟩ := Library.bind_ok_inv filled
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  clear run filled
  generalize short : listener.backlog.val - listener.held.val = n
  induction n using Nat.strongRecOn generalizing ss listener with
  | _ n ih =>
  unfold sockets.listener.SocketSet.fill_loop at loop
  split at loop
  · next room =>
    obtain ⟨⟨fresh, mid⟩, took, loop⟩ := Library.bind_ok_inv loop
    cases fresh with
    | none =>
      cases Library.ok_inj loop
      exact .refused room (listen_fresh_run took)
    | some h =>
      obtain ⟨⟨linked, first'⟩, link, loop⟩ := Library.bind_ok_inv loop
      obtain ⟨one, more, loop⟩ := Library.bind_ok_inv loop
      have grown : one.val = listener.held.val + 1 := by
        have := UScalar.add_equiv listener.held 1#usize
        rw [more] at this
        exact this.2.1
      obtain ⟨table, is, rfl, rfl⟩ : ∃ table, LinkedAfter tcp mid.tcp (some h) listener.last table ∧
          linked = { mid with tcp := table } ∧ first' = listener.last.elim (some h) fun _ => listener.first := by
        cases last_ : listener.last with
        | none =>
          rw [last_] at link
          cases Library.ok_inj link
          exact ⟨_, .first, rfl, rfl⟩
        | some last =>
          rw [last_] at link
          obtain ⟨table, set, link⟩ := Library.bind_ok_inv link
          cases Library.ok_inj link
          exact ⟨table, .after set, rfl, rfl⟩
      have fewer : listener.held.val < listener.backlog.val := room
      refine .socket room (listen_fresh_run took) is grown (ih _ ?_ loop rfl)
      dsimp only
      omega
  · next enough =>
    cases Library.ok_inj loop
    exact .whole enough

/-- Every run of `made` is one of `MadeRun`. -/
theorem made_run {ss ss' : Socks} {at_ : sockets.ListenEndpoint} {before here : Option sockets.TcpHandle} {left : Usize}
    {refused : Bool} {answer}
    (run : sockets.listener.SocketSet.made_loop tcp udp ss at_ before here left refused = ok (answer, ss')) :
    MadeRun tcp udp at_ ss before here left refused answer ss' := by
  generalize count : left.val = n
  induction n generalizing ss before here left refused with
  | zero =>
    obtain rfl : left = 0#usize := UScalar.eq_of_val_eq count
    unfold sockets.listener.SocketSet.made_loop at run
    rw [ite_eq_right (by simp)] at run
    cases refused <;> cases Library.ok_inj run <;> exact .end_ (.inl rfl)
  | succ n ih =>
    have some_ : 0 < left.val := by omega
    unfold sockets.listener.SocketSet.made_loop at run
    rw [ite_eq_left (by simpa using some_)] at run
    cases here with
    | none => cases refused <;> cases Library.ok_inj run <;> exact .end_ (.inr rfl)
    | some h =>
      obtain ⟨row_, row, run⟩ := Library.bind_ok_inv run
      cases row_ with
      | Err _ =>
        cases Library.ok_inj run
        exact .stale some_ row
      | Ok row_ =>
        obtain ⟨state, stands, run⟩ := Library.bind_ok_inv run
        have stands : StandsAt tcp ss.tcp h row_ state := ⟨row, stands⟩
        cases state with
        | Closed =>
          obtain ⟨nothing_, nothing, run⟩ := Library.bind_ok_inv run
          cases nothing_ with
          | false =>
            cases Library.ok_inj run
            exact .made some_ stands (.inl ⟨rfl, nothing⟩)
          | true =>
            obtain ⟨⟨listened, table⟩, listen, run⟩ := Library.bind_ok_inv run
            obtain ⟨well, said, run⟩ := Library.bind_ok_inv run
            obtain ⟨next, follows, run⟩ := Library.bind_ok_inv run
            obtain ⟨less, one, run⟩ := Library.bind_ok_inv run
            refine .again (less_one one) stands nothing listen follows (ih ?_ (by have := less_one one; omega))
            cases listened <;> cases Library.ok_inj said <;> exact run
        | Listen | SynReceived =>
          obtain ⟨next, follows, run⟩ := Library.bind_ok_inv run
          obtain ⟨less, one, run⟩ := Library.bind_ok_inv run
          exact .waits (less_one one) stands (by simp [AcceptWaits]) follows (ih run (by have := less_one one; omega))
        | _ =>
          obtain ⟨acked, syn, run⟩ := Library.bind_ok_inv run
          cases acked with
          | true =>
            cases Library.ok_inj run
            exact .made some_ stands (.inr ⟨⟨nofun, nofun, nofun⟩, syn⟩)
          | false =>
            obtain ⟨next, follows, run⟩ := Library.bind_ok_inv run
            obtain ⟨less, one, run⟩ := Library.bind_ok_inv run
            exact .waits (less_one one) stands (.inr (.inr ⟨nofun, syn⟩)) follows
              (ih run (by have := less_one one; omega))

private theorem unlink_run {ss ss' : Socks} {listener kept : Listening} {before : Option sockets.TcpHandle}
    {h : sockets.TcpHandle} (run : sockets.listener.SocketSet.unlink tcp udp ss listener before h = ok (ss', kept)) :
    UnlinkRun tcp ss listener before h ss' kept := by
  obtain ⟨next, follows, run⟩ := Library.bind_ok_inv run
  obtain ⟨alone, ends, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨table, first⟩, link, run⟩ := Library.bind_ok_inv run
  obtain ⟨last, lasts, run⟩ := Library.bind_ok_inv run
  obtain ⟨held, less, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨linked, rfl⟩ : LinkedAfter tcp alone next before table ∧
      first = { listener with first := before.elim next fun _ => listener.first } := by
    cases before with
    | none => cases Library.ok_inj link; exact ⟨.first, rfl⟩
    | some b =>
      obtain ⟨_, set, link⟩ := Library.bind_ok_inv link
      cases Library.ok_inj link
      exact ⟨.after set, rfl⟩
  have := less_one less
  cases next <;> cases Library.ok_inj lasts <;> exact .left follows ends linked this

/-- Every run of `accept` is one of its arms. -/
theorem accept_run {ss ss' : Socks} {listener kept : Listening} {answer : AcceptAnswer}
    (run : sockets.listener.SocketSet.accept tcp udp ss listener = ok (answer, ss', kept)) :
    AcceptRun tcp udp ss listener answer ss' kept := by
  obtain ⟨⟨found, mid⟩, made, run⟩ := Library.bind_ok_inv run
  have made := made_run made
  cases found with
  | Err why =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair, Library.result_residual_same] at run
    cases Library.ok_inj run
    exact .refused made
  | Ok found =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at run
    obtain ⟨⟨without, less, client⟩, unlink, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨last, kept'⟩, fill, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    cases found with
    | none => cases Library.ok_inj unlink; exact .none made (fill_run fill)
    | some found =>
      obtain ⟨_, unlinked, unlink⟩ := Library.bind_ok_inv unlink
      cases Library.ok_inj unlink
      exact .client made (unlink_run unlinked) (fill_run fill)

/-- Every run of `give_up` is one of `GiveUpRun`. -/
theorem give_up_run {ss ss' : Socks} {gently : Bool} {here : Option sockets.TcpHandle} {left : Usize} {answer}
    (run : sockets.listener.SocketSet.give_up_loop tcp ss gently here left = ok (answer, ss')) :
    GiveUpRun tcp gently ss here left answer ss' := by
  generalize count : left.val = n
  induction n generalizing ss here left with
  | zero =>
    obtain rfl : left = 0#usize := UScalar.eq_of_val_eq count
    unfold sockets.listener.SocketSet.give_up_loop at run
    rw [ite_eq_right (by simp)] at run
    cases Library.ok_inj run
    exact .end_ (.inl rfl)
  | succ n ih =>
    have some_ : 0 < left.val := by omega
    unfold sockets.listener.SocketSet.give_up_loop at run
    rw [ite_eq_left (by simpa using some_)] at run
    cases here with
    | none => cases Library.ok_inj run; exact .end_ (.inr rfl)
    | some h =>
      obtain ⟨row_, row, run⟩ := Library.bind_ok_inv run
      cases row_ with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Library.result_residual_same] at run
        cases Library.ok_inj run
        exact .stale some_ row
      | Ok row_ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
        obtain ⟨next, follows, run⟩ := Library.bind_ok_inv run
        obtain ⟨table, gives, run⟩ := Library.bind_ok_inv run
        obtain ⟨less, one, run⟩ := Library.bind_ok_inv run
        have more := ih run (by have := less_one one; omega)
        cases gently with
        | false => exact .remove (less_one one) row nofun follows gives more
        | true =>
          obtain ⟨state, stands, gives⟩ := Library.bind_ok_inv gives
          cases state with
          | SynReceived =>
            simp only [Std.bind_ok, ite_true] at gives
            exact .release (less_one one) rfl ⟨row, stands⟩ follows gives more
          | _ =>
            simp only [Std.bind_ok, Bool.false_eq_true, ite_false] at gives
            exact .remove (less_one one) row (fun _ => ⟨_, stands, nofun⟩) follows gives more

/-- How the calls look at the hop limit. -/
theorem hop_limit_look (hop : Option U8) :
    (match hop with
      | none => ok (none, false)
      | some i => do
        let zero ← match i with
          | 0#uscalar => ok true
          | _ => ok false
        ok (hop, zero)) = ok (hop, decide (hop = some 0#u8)) := by
  cases hop with
  | none => rfl
  | some i =>
    dsimp only
    split
    · rw [Std.bind_ok]
      exact congrArg (fun zero => ok (some 0#u8, zero)) (decide_eq_true (p := some 0#u8 = some 0#u8) rfl).symm
    · next other =>
      rw [Std.bind_ok]
      exact congrArg (fun zero => ok (some i, zero))
        (decide_eq_false (p := some i = some 0#u8) (mt Option.some.inj other)).symm

/-- Every run of `listen` is one of its arms. -/
theorem listen_run {ss ss' : Socks} {at_ : sockets.ListenEndpoint} {backlog : Usize} {buffers : sockets.layout.TcpBuffers}
    {options : sockets.tcp.TcpOptions} {answer}
    (run : sockets.listener.SocketSet.listen tcp udp ss at_ backlog buffers options = ok (answer, ss')) :
    OpenRun tcp udp ss at_ backlog buffers options answer ss' := by
  obtain ⟨fits, fit, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, look, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj ((hop_limit_look options.hop_limit).symm.trans look)
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · next bad =>
    cases Library.ok_inj run
    refine .invalid ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq] at bad
    rcases bad with (zero | no) | hop
    · exact .inl zero
    · exact .inr (.inl (Bool.eq_false_of_ne_true no ▸ fit))
    · exact .inr (.inr hop)
  · next good =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Classical.not_not] at good
    obtain ⟨⟨some_, is⟩, hop⟩ := good
    rw [is] at fit
    split at run
    · next zero => cases Library.ok_inj run; exact .port some_ fit hop zero
    · next port =>
      obtain ⟨⟨mid, listener⟩, fill, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      split at run
      · next short =>
        obtain ⟨⟨_, _⟩, back, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact .full some_ fit hop port (fill_run fill) short (give_up_run back)
      · next whole =>
        cases Library.ok_inj run
        exact .opened some_ fit hop port (fill_run fill) whole

/-- Every run of `set_listener_options` is one of `SetEachRun`; the listener has the options after it when each socket took
them. -/
theorem set_listener_options_run {table table' : Table} {options was now : sockets.tcp.TcpOptions}
    {here : Option sockets.TcpHandle} {left : Usize} {answer}
    (run : sockets.listener.TcpSockets.set_listener_options_loop tcp table was options here left = ok (answer, table', now)) :
    SetEachRun tcp options table here left answer table' ∧ now = match (generalizing := false) answer with | .Ok _ => options | .Err _ => was := by
  unfold sockets.listener.TcpSockets.set_listener_options_loop at run
  by_cases over : left = 0#usize ∨ here = none
  · have run : (do
          let (hop, zero) ← ok (options.hop_limit, decide (options.hop_limit = some 0#u8))
          if zero then ok (.Err .InvalidOption, table, was) else ok (.Ok (), table, { options with hop_limit := hop })) =
        ok (answer, table', now) := by
      rw [← hop_limit_look]
      rcases over with rfl | rfl
      · exact run
      · exact (ite_self _).symm.trans run
    simp only [Std.bind_ok, uncurry_apply_pair, decide_eq_true_eq] at run
    split at run <;> next hop => cases Library.ok_inj run; exact ⟨by constructor <;> assumption, rfl⟩
  · obtain ⟨some_, more⟩ := not_or.mp over
    obtain ⟨h, rfl⟩ := Option.ne_none_iff_exists'.mp more
    have some_ : 0 < left.val := Nat.pos_of_ne_zero fun zero => some_ (UScalar.eq_of_val_eq zero)
    rw [ite_eq_left (by simpa using some_)] at run
    obtain ⟨⟨said, _⟩, set, run⟩ := Library.bind_ok_inv run
    cases said with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair, Library.result_residual_same] at run
      cases Library.ok_inj run; exact ⟨.refused some_ set, rfl⟩
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at run
      obtain ⟨next, follows, run⟩ := Library.bind_ok_inv run
      obtain ⟨less, one, run⟩ := Library.bind_ok_inv run
      have one := less_one one
      obtain ⟨each, now_⟩ := set_listener_options_run run
      exact ⟨.set one set follows each, now_⟩
termination_by left.val

end StackGlue.Poll
