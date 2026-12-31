import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Sockets.SynAcknowledged
import StackProofs.Top.Glue.PollNetTraceStepListener
import StackProofs.Top.Glue.PollReturnsTcpAdd
import StackProofs.Top.Glue.PollReturnsTcpOpen
import StackProofs.Top.Glue.PollReturnsTcpReads
import StackProofs.Top.Glue.PollReturnsTcpSettings
import StackProofs.Top.Glue.PollReturnsTcpTable
import StackProofs.Top.Glue.PollTcpStateAtRow
import TcpLayer.Top.Calls.NamesLeft

/-! # Every call on a listener returns

Each call it makes on one of its sockets returns from a reached state, and leaves one (`ListenerStep.reached`), so every
turn of its loops is made from a socket set that `Stands`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open WP (spec_bind spec_ok spec_mono)

set_option autoImplicit false

namespace StackGlue.Poll

private theorem gives {α : Type} {call : Result α} {P : α → Prop} (returns : ∃ a, call = ok a ∧ P a) : call ⦃ P ⦄ := by
  obtain ⟨a, run, holds⟩ := returns
  rw [run]
  exact (spec_ok a).mpr holds

private theorem runs {α : Type} {call : Result α} (returns : ∃ a, call = ok a) : call ⦃ fun a => call = ok a ⦄ :=
  gives (returns.imp fun _ run => ⟨run, run⟩)

private theorem one_less {n : Nat} {left : Usize} (count : left.val = n + 1) : left - 1#usize ⦃ fun less => less.val = n ⦄ :=
  spec_mono (Usize.sub_spec (by scalar_tac)) fun less is => by scalar_tac

variable {p : PublicProfile}

/-- The socket set is that of a reached state, and its table is kept. -/
private def Stands (before : p.State) (ss : p.Sockets) : Prop :=
  ∃ m, PublicReached p (before.withSockets ss) m ∧ PublicTcpTableKept p ss.tcp

/-- A handle that comes, if any, has a tag. -/
private abbrev Tagged (handle : Option sockets.TcpHandle) : Prop := ∀ h, handle = some h → h.tag ≠ 0#u64

/-- The hop limit is looked at. -/
local macro "hop_read " options:term : tactic => `(tactic|
  cases ($options).hop_limit with
  | none => exact (spec_ok _).mpr trivial
  | some limit =>
    refine spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => (spec_ok _).mpr trivial
    split <;> exact (spec_ok _).mpr trivial)

/-- A handle that names no socket ends the call. -/
local macro "no_socket" : tactic => `(tactic| (
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair,
    Library.result_residual_same]
  exact (spec_ok _).mpr trivial))

namespace Stands

variable {before : p.State} {ss after : p.Sockets} {h : sockets.TcpHandle}

private theorem steps (stands : Stands before ss) (steps : ListenerSteps p.tcp p.udp (·.tag ≠ 0#u64) ss after) :
    Stands before after := by
  obtain ⟨m, reached, kept⟩ := stands
  have moved := SocketSetStep.listener steps
  obtain ⟨numbered, ready⟩ := reached.tcpLive.listener_kept kept.toTcpRowsNumbered kept.ready steps
  obtain ⟨_, _, -, there⟩ := steps.reached reached
  exact ⟨_, there, numbered, ready,
    moved.keeps_settings_fit p.storage.tcpEntries p.storage.tcpLayer p.storage.tcpMemory kept.fit,
    (tcpNamedTagged_frame p.storage.tcpEntries).step (tcpNamedTagged_set p.storage.tcpEntries) p.storage.tcpLayer
      p.storage.tcpMemory moved kept.tagged⟩

private theorem step (stands : Stands before ss) (step : ListenerStep p.tcp p.udp (·.tag ≠ 0#u64) ss after) :
    Stands before after := stands.steps (.single step)

private theorem names (p : PublicProfile) :
    ListenerNames p.tcp p.udp (·.tag ≠ 0#u64) fun ss => TcpNamedTagged p.tcp ss.tcp :=
  tcpNamedTagged_names p.storage.tcpEntries p.storage.tcpLayer p.storage.tcpMemory

/-- The socket that follows is found, and has a tag. -/
private theorem next_of (stands : Stands before ss) (h : sockets.TcpHandle) :
    sockets.tcp_calls.TcpSockets.next_of p.tcp ss.tcp h ⦃ Tagged ⦄ := by
  obtain ⟨_, -, kept⟩ := stands
  suffices returns : ∃ next, sockets.tcp_calls.TcpSockets.next_of p.tcp ss.tcp h = ok next from
    gives (returns.imp fun _ run => ⟨run, fun _ is => kept.tagged.next_of (is ▸ run)⟩)
  obtain ⟨row, read⟩ := tcp_row_of_returns ss.tcp h
  obtain ⟨entries, _, view, -⟩ := p.storage.tcpEntries ss.tcp.entries
  unfold sockets.tcp_calls.TcpSockets.next_of
  cases row with
  | Err _ => simp only [read, Std.bind_ok]; exact ⟨_, rfl⟩
  | Ok row =>
    simp only [read, view, core.slice.Slice.get, Std.bind_ok]
    cases entries[row]? <;> exact ⟨_, rfl⟩

private theorem set_next (stands : Stands before ss) (h : sockets.TcpHandle) {next : Option sockets.TcpHandle}
    (tagged : Tagged next) :
    sockets.tcp_calls.TcpSockets.set_next p.tcp ss.tcp h next ⦃ fun table => Stands before { ss with tcp := table } ⦄ := by
  suffices returns : ∃ table, sockets.tcp_calls.TcpSockets.set_next p.tcp ss.tcp h next = ok table from
    gives (returns.imp fun _ run => ⟨run, stands.step (.next tagged run)⟩)
  obtain ⟨row, read⟩ := tcp_row_of_returns ss.tcp h
  obtain ⟨entries, _, _, lent, -⟩ := p.storage.tcpEntries ss.tcp.entries
  unfold sockets.tcp_calls.TcpSockets.set_next
  cases row with
  | Err _ => simp only [read, Std.bind_ok]; exact ⟨_, rfl⟩
  | Ok row =>
    simp only [read, lent, core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair]
    cases entries[row]? <;> exact ⟨_, rfl⟩

private theorem set_options (stands : Stands before ss) (minted : h.tag ≠ 0#u64) (options : sockets.tcp.TcpOptions) :
    sockets.tcp.TcpSockets.set_options p.tcp ss.tcp h options ⦃ fun r => Stands before { ss with tcp := r.2 } ⦄ := by
  obtain ⟨_, reached, -⟩ := id stands
  obtain ⟨answer, table, run⟩ := reached.setTcpOptions_returns h minted options
  exact gives ⟨(answer, table), StackEffect.tcp_view_set_options _ ▸ run,
    stands.step (.setOptions minted (StackEffect.tcp_view_set_options _ ▸ run))⟩

private theorem listen (stands : Stands before ss) (minted : h.tag ≠ 0#u64) (at_ : sockets.ListenEndpoint) :
    sockets.tcp_calls.TcpSockets.listen p.tcp ss.tcp h at_ ⦃ fun r => Stands before { ss with tcp := r.2 } ⦄ := by
  obtain ⟨_, reached, -⟩ := id stands
  obtain ⟨answer, table, run⟩ := reached.listen_returns h minted at_
  exact gives ⟨(answer, table), StackEffect.tcp_view_listen _ ▸ run,
    stands.step (.listen minted (StackEffect.tcp_view_listen _ ▸ run))⟩

/-- `listen_fresh` returns, and a socket it took has a tag. -/
private theorem fresh (stands : Stands before ss) (listener : sockets.listener.Listening) :
    sockets.listener.SocketSet.listen_fresh p.tcp p.udp ss listener ⦃ fun r => Stands before r.2 ∧ Tagged r.1 ⦄ := by
  unfold sockets.listener.SocketSet.listen_fresh
  refine spec_bind (gives ((TcpTop.names_left_spec p.tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host))) fun left _ => ?_
  cases left with
  | false => exact (spec_ok _).mpr ⟨stands, nofun⟩
  | true =>
    obtain ⟨_, reached, kept⟩ := id stands
    obtain ⟨answer, added, add⟩ := reached.addTcp_returns kept.seated.sized kept.ready.entries listener.buffers
    refine spec_bind (runs ⟨(answer, added), add⟩) fun ⟨answer, added⟩ add => ?_
    have stands := stands.step (.add add)
    cases answer with
    | Err _ => exact (spec_ok _).mpr ⟨stands, nofun⟩
    | Ok h =>
      have minted := (StackEffect.add_tcp_named p.storage.tcpEntries add).1
      refine spec_bind (stands.set_options minted _) fun ⟨_, table⟩ stands => ?_
      refine spec_bind (stands.listen minted _) fun ⟨_, table⟩ stands => ?_
      exact (spec_ok _).mpr ⟨stands, fun _ is => Option.some.inj is ▸ minted⟩

/-- `fill` returns, and leaves a first socket with a tag. -/
private theorem fill (stands : Stands before ss) (listener : sockets.listener.Listening) (first : Tagged listener.first) :
    sockets.listener.SocketSet.fill p.tcp p.udp ss listener ⦃ fun r => Stands before r.1 ∧ Tagged r.2.first ⦄ := by
  suffices returns : ∃ r, sockets.listener.SocketSet.fill p.tcp p.udp ss listener = ok r by
    obtain ⟨⟨after, kept⟩, run⟩ := returns
    obtain ⟨_, -, table⟩ := id stands
    obtain ⟨steps, tagged⟩ := (names p).fill (fill_run run) table.tagged
    exact gives ⟨_, run, stands.steps steps, tagged first⟩
  refine Library.ok_of_spec (P := fun _ => True) (spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => (spec_ok _).mpr trivial) |>.imp
    fun _ => And.left
  clear first
  generalize short : listener.backlog.val - listener.held.val = n
  induction n using Nat.strongRecOn generalizing ss listener with
  | _ n ih =>
  unfold sockets.listener.SocketSet.fill_loop
  split
  · next room =>
    have room : listener.held.val < listener.backlog.val := room
    refine spec_bind (stands.fresh listener) fun ⟨fresh, mid⟩ ⟨stands, tagged⟩ => ?_
    cases fresh with
    | none => exact (spec_ok _).mpr trivial
    | some h =>
      refine spec_bind (Pₘ := fun r => Stands before r.1) ?_ fun ⟨linked, first⟩ stands => ?_
      · cases listener.last with
        | none => exact (spec_ok _).mpr stands
        | some last => exact spec_bind (stands.set_next last tagged) fun _ stands => (spec_ok _).mpr stands
      · refine spec_bind (Usize.add_spec (x := listener.held) (y := 1#usize) (by scalar_tac)) fun held one => ?_
        exact ih _ (by dsimp only; scalar_tac) stands _ rfl
  · exact (spec_ok _).mpr trivial

/-- `made` returns, and a socket it found is one of those that were left. -/
private theorem made (stands : Stands before ss) (at_ : sockets.ListenEndpoint) (prior : Option sockets.TcpHandle)
    {here : Option sockets.TcpHandle} (first : Tagged here) (left : Usize) (refused : Bool) :
    sockets.listener.SocketSet.made_loop p.tcp p.udp ss at_ prior here left refused ⦃ fun r =>
      Stands before r.2 ∧ ∀ found, r.1 = .Ok (some found) → 0 < left.val ⦄ := by
  generalize count : left.val = n
  induction n generalizing ss prior here left refused with
  | zero =>
    obtain rfl : left = 0#usize := UScalar.eq_of_val_eq count
    unfold sockets.listener.SocketSet.made_loop
    rw [ite_eq_right (by simp)]
    cases refused <;> exact (spec_ok _).mpr ⟨stands, nofun⟩
  | succ n ih =>
    unfold sockets.listener.SocketSet.made_loop
    rw [ite_eq_left (by scalar_tac)]
    cases here with
    | none => cases refused <;> exact (spec_ok _).mpr ⟨stands, nofun⟩
    | some h =>
      have minted := first h rfl
      have found {answer : core.result.Result (Option (Option sockets.TcpHandle × sockets.TcpHandle)) sockets.listener.AcceptError} : ok (answer, ss) ⦃ fun r => Stands before r.2 ∧ ∀ found, r.1 = .Ok (some found) → 0 < n + 1 ⦄ :=
        (spec_ok _).mpr ⟨stands, fun _ _ => Nat.succ_pos n⟩
      have goes_on {ss : p.Sockets} (stands : Stands before ss) (refused : Bool) :
          (do let next ← sockets.tcp_calls.TcpSockets.next_of p.tcp ss.tcp h
              let less ← left - 1#usize
              sockets.listener.SocketSet.made_loop p.tcp p.udp ss at_ (some h) next less refused) ⦃ fun r =>
            Stands before r.2 ∧ ∀ found, r.1 = .Ok (some found) → 0 < n + 1 ⦄ :=
        spec_bind (stands.next_of h) fun _ tagged => spec_bind (one_less count) fun less is =>
          spec_mono (ih stands _ tagged less refused is) fun _ => And.imp_right fun _ _ _ => Nat.succ_pos n
      refine spec_bind (runs (tcp_row_of_returns ss.tcp h)) fun row named => ?_
      cases row with
      | Err _ => exact found
      | Ok row =>
      refine spec_bind (runs (tcp_state_at_returns p.storage.tcpLayer.rows ss.tcp row)) fun state _ => ?_
      cases state with
      | Closed =>
        obtain ⟨_, reached, -⟩ := id stands
        obtain ⟨read, peeks⟩ := reached.tcpPeek_returns h minted 1#usize
        refine spec_bind (Pₘ := fun _ => True) (spec_bind (runs ⟨read, peeks⟩) fun read _ => ?_) fun nothing _ => ?_
        · rcases read with _ | why
          · exact (spec_ok _).mpr trivial
          · cases why <;> exact (spec_ok _).mpr trivial
        cases nothing with
        | false => exact found
        | true =>
          refine spec_bind (stands.listen minted at_) fun ⟨listened, table⟩ stands => ?_
          cases listened <;> (simp only [Std.bind_ok, uncurry_apply_pair]; exact goes_on stands _)
      | Listen | SynReceived => exact goes_on stands _
      | _ =>
        refine spec_bind (runs (StackEffect.tcpSockets_syn_acknowledged_returns p.storage.tcpLayer named)) fun acked _ => ?_
        cases acked with
        | false => exact goes_on stands _
        | true => exact found

private theorem unlink (stands : Stands before ss) (listener : sockets.listener.Listening)
    (first : Tagged listener.first) (prior : Option sockets.TcpHandle) (h : sockets.TcpHandle)
    (holds : 0 < listener.held.val) :
    sockets.listener.SocketSet.unlink p.tcp p.udp ss listener prior h ⦃ fun r => Stands before r.1 ∧ Tagged r.2.first ⦄ := by
  unfold sockets.listener.SocketSet.unlink
  refine spec_bind (stands.next_of h) fun next tagged => ?_
  refine spec_bind (stands.set_next h (next := none) nofun) fun alone stands => ?_
  refine spec_bind (Pₘ := fun r => Stands before { ss with tcp := r.1 } ∧ Tagged r.2.first ∧ r.2.held = listener.held)
    ?_ fun ⟨table, less⟩ ⟨stands, first, held⟩ => ?_
  · cases prior with
    | none => exact (spec_ok _).mpr ⟨stands, tagged, rfl⟩
    | some prior => exact spec_bind (stands.set_next prior tagged) fun _ stands => (spec_ok _).mpr ⟨stands, first, rfl⟩
  · refine spec_bind (Pₘ := fun r => Tagged r.first ∧ r.held = listener.held) ?_ fun _ ⟨first, held⟩ =>
      spec_bind (one_less (n := listener.held.val - 1) (by rw [held]; omega)) fun _ _ => (spec_ok _).mpr ⟨stands, first⟩
    split <;> exact (spec_ok _).mpr ⟨first, held⟩

private theorem give_up (stands : Stands before ss) (gently : Bool) {here : Option sockets.TcpHandle} (first : Tagged here)
    (left : Usize) :
    sockets.listener.SocketSet.give_up_loop p.tcp ss gently here left ⦃ fun _ => True ⦄ := by
  generalize count : left.val = n
  induction n generalizing ss here left with
  | zero =>
    obtain rfl : left = 0#usize := UScalar.eq_of_val_eq count
    unfold sockets.listener.SocketSet.give_up_loop
    rw [ite_eq_right (by simp)]
    exact (spec_ok _).mpr trivial
  | succ n ih =>
    unfold sockets.listener.SocketSet.give_up_loop
    rw [ite_eq_left (by scalar_tac)]
    cases here with
    | none => exact (spec_ok _).mpr trivial
    | some h =>
      have minted := first h rfl
      refine spec_bind (runs (tcp_row_of_returns ss.tcp h)) fun row named => ?_
      cases row with
      | Err _ => no_socket
      | Ok row =>
      obtain ⟨_, reached, -⟩ := id stands
      have removed : sockets.tcp.TcpSockets.remove p.tcp ss.tcp row ⦃ fun table => Stands before { ss with tcp := table } ⦄ :=
        gives ((reached.tcpLive.remove row).imp fun _ run => ⟨run, stands.step (.remove minted (remove_tcp_of_row named run))⟩)
      refine spec_bind (Pₘ := fun row_ => row_ = .Continue row) ((spec_ok _).mpr rfl) fun _ is => ?_
      subst is
      refine spec_bind (stands.next_of h) fun _ tagged => ?_
      refine spec_bind (Pₘ := fun table => Stands before { ss with tcp := table }) ?_ fun table stands =>
        spec_bind (one_less count) fun less is => ih stands tagged less is
      cases gently with
      | false => exact removed
      | true =>
        refine spec_bind (runs (tcp_state_at_returns p.storage.tcpLayer.rows ss.tcp row)) fun state _ => ?_
        have released : sockets.tcp.TcpSockets.release p.tcp ss.tcp row ⦃ fun table =>
            Stands before { ss with tcp := table } ⦄ := gives ((reached.tcpLive.release row).imp fun _ run =>
          ⟨run, stands.step (.release minted (release_tcp_of_row named run))⟩)
        cases state <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;> first | exact released | exact removed

private theorem set_each (stands : Stands before ss) (kept options : sockets.tcp.TcpOptions)
    {here : Option sockets.TcpHandle} (first : Tagged here) (left : Usize) :
    sockets.listener.TcpSockets.set_listener_options_loop p.tcp ss.tcp kept options here left ⦃ fun _ => True ⦄ := by
  generalize count : left.val = n
  induction n generalizing ss here left with
  | zero =>
    obtain rfl : left = 0#usize := UScalar.eq_of_val_eq count
    unfold sockets.listener.TcpSockets.set_listener_options_loop
    rw [ite_eq_right (by simp)]
    refine spec_bind (Pₘ := fun _ => True) (by hop_read options) fun ⟨_, bad⟩ _ => ?_
    cases bad <;> exact (spec_ok _).mpr trivial
  | succ n ih =>
    unfold sockets.listener.TcpSockets.set_listener_options_loop
    rw [ite_eq_left (by scalar_tac)]
    cases here with
    | none =>
      refine spec_bind (Pₘ := fun _ => True) (by hop_read options) fun ⟨_, bad⟩ _ => ?_
      cases bad <;> exact (spec_ok _).mpr trivial
    | some h =>
      refine spec_bind (stands.set_options (first h rfl) options) fun ⟨answer, table⟩ stands => ?_
      cases answer with
      | Err _ =>
        no_socket
      | Ok _ =>
        exact spec_bind (Pₘ := fun more => more = .Continue ()) ((spec_ok _).mpr rfl) fun _ is => is ▸
          spec_bind (stands.next_of h) fun _ tagged => spec_bind (one_less count) fun less is => ih stands tagged less is

private theorem status (stands : Stands before ss) (minted : h.tag ≠ 0#u64) :
    sockets.tcp.TcpSockets.status p.tcp ss.tcp h ⦃ fun _ => True ⦄ := by
  obtain ⟨_, reached, -⟩ := stands
  exact gives ((reached.tcpStatus_returns h minted).imp fun _ run => ⟨run, trivial⟩)

/-- The status of one socket is the answer. -/
local macro "status_read " status:term : tactic => `(tactic|
  exact spec_bind (Pₖ := fun _ => True) $status fun status _ => by
    cases status <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Library.result_residual_same] <;>
      exact (spec_ok _).mpr trivial)

private theorem listener_status (stands : Stands before ss) {one : sockets.TcpHandle} (minted : one.tag ≠ 0#u64)
    {here : Option sockets.TcpHandle} (first : Tagged here) (left : Usize) :
    sockets.listener.TcpSockets.listener_status_loop p.tcp ss.tcp one here left ⦃ fun _ => True ⦄ := by
  generalize count : left.val = n
  induction n generalizing here left with
  | zero =>
    obtain rfl : left = 0#usize := UScalar.eq_of_val_eq count
    unfold sockets.listener.TcpSockets.listener_status_loop
    rw [ite_eq_right (by simp)]
    status_read (stands.status minted)
  | succ n ih =>
    unfold sockets.listener.TcpSockets.listener_status_loop
    rw [ite_eq_left (by scalar_tac)]
    cases here with
    | none => status_read (stands.status minted)
    | some h =>
      refine spec_bind (runs (tcp_row_of_returns ss.tcp h)) fun row named => ?_
      cases row with
      | Err _ => no_socket
      | Ok row =>
      refine spec_bind (Pₘ := fun row_ => row_ = .Continue row) ((spec_ok _).mpr rfl) fun _ is => ?_
      subst is
      refine spec_bind (runs (tcp_state_at_returns p.storage.tcpLayer.rows ss.tcp row)) fun state _ => ?_
      cases state <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
        first
        | exact spec_bind (stands.next_of h) fun _ tagged => spec_bind (one_less count) fun less is => ih tagged less is
        | status_read (stands.status (first h rfl))

end Stands

variable {before : p.State} {m : PublicModel p}

private theorem returned {α : Type} {call : Result α} {P : α → Prop} (returns : call ⦃ P ⦄) : ∃ a, call = ok a :=
  (Library.ok_of_spec returns).imp fun _ => And.left

theorem PublicReached.openListener_returns (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (at_ : sockets.ListenEndpoint) (backlog : Usize)
    (buffers : sockets.layout.TcpBuffers) (options : sockets.tcp.TcpOptions) :
    (PublicAsk.openListener at_ backlog buffers options : PublicAsk p).Returns before := by
  suffices returns : ∃ r, sockets.listener.SocketSet.listen p.tcp p.udp before.sockets at_ backlog buffers options = ok r by
    obtain ⟨⟨answer, next⟩, run⟩ := returns
    exact ⟨answer, next, run⟩
  have stands : Stands before before.sockets := ⟨m, reached, kept⟩
  refine returned (P := fun _ => True) ?_
  unfold sockets.listener.SocketSet.listen
  refine spec_bind (Pₘ := fun _ => True) (spec_bind (Pₘ := fun _ => True) ?_ fun _ _ => (spec_ok _).mpr trivial)
    fun fits _ => ?_
  · rw [fictionet_layer_tcp.memory.MAX_HALF]; exact (spec_ok _).mpr trivial
  refine spec_bind (Pₘ := fun _ => True) (by hop_read options) fun ⟨_, bad⟩ _ => ?_
  simp only [uncurry_apply_pair]
  split
  · exact (spec_ok _).mpr trivial
  split
  · exact (spec_ok _).mpr trivial
  refine spec_bind (stands.fill _ nofun) fun ⟨mid, listener⟩ ⟨stands, first⟩ => ?_
  simp only [uncurry_apply_pair]
  split
  · exact spec_bind (stands.give_up false first _) fun _ _ => (spec_ok _).mpr trivial
  · exact (spec_ok _).mpr trivial

theorem PublicReached.accept_returns (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (listener : sockets.listener.Listening)
    (minted : ListenerMinted listener) : (PublicAsk.accept listener minted : PublicAsk p).Returns before := by
  suffices returns : ∃ r, sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok r by
    obtain ⟨⟨answer, next, kept⟩, run⟩ := returns
    exact ⟨answer, next, kept, run⟩
  have stands : Stands before before.sockets := ⟨m, reached, kept⟩
  refine returned (P := fun _ => True) ?_
  unfold sockets.listener.SocketSet.accept
  refine spec_bind (stands.made listener.«local» none minted.first listener.held false) fun ⟨found, mid⟩ ⟨stands, holds⟩ => ?_
  cases found with
  | Err _ => no_socket
  | Ok found =>
    refine spec_bind (Pₘ := fun more => more = .Continue found) ((spec_ok _).mpr rfl) fun _ is => ?_
    subst is
    refine spec_bind (Pₘ := fun r => Stands before r.1 ∧ Tagged r.2.1.first) ?_ fun ⟨_, _, _⟩ ⟨stands, first⟩ =>
      spec_bind (stands.fill _ first) fun _ _ => (spec_ok _).mpr trivial
    cases found with
    | none => exact (spec_ok _).mpr ⟨stands, minted.first⟩
    | some found =>
      exact spec_bind (stands.unlink listener minted.first found.1 found.2 (holds _ rfl)) fun _ left => (spec_ok _).mpr left

/-- `close_listener` and `abort_listener` return. -/
private theorem PublicReached.give_up_returns (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (listener : sockets.listener.Listening)
    (minted : ListenerMinted listener) (gently : Bool) : ∃ answer next,
      sockets.listener.SocketSet.give_up p.tcp p.udp before.sockets listener gently = ok (answer, next) := by
  have stands : Stands before before.sockets := ⟨m, reached, kept⟩
  obtain ⟨⟨answer, next⟩, run⟩ := returned (stands.give_up gently minted.first listener.held)
  exact ⟨answer, next, run⟩

theorem PublicReached.closeListener_returns (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (listener : sockets.listener.Listening)
    (minted : ListenerMinted listener) : (PublicAsk.closeListener listener minted : PublicAsk p).Returns before :=
  reached.give_up_returns kept listener minted true

theorem PublicReached.abortListener_returns (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (listener : sockets.listener.Listening)
    (minted : ListenerMinted listener) : (PublicAsk.abortListener listener minted : PublicAsk p).Returns before :=
  reached.give_up_returns kept listener minted false

theorem PublicReached.setListenerOptions_returns (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (listener : sockets.listener.Listening)
    (minted : ListenerMinted listener) (options : sockets.tcp.TcpOptions) :
    (PublicAsk.setListenerOptions listener minted options : PublicAsk p).Returns before := by
  suffices returns : ∃ r, sockets.calls.TcpCallsMutATcpSockets.set_listener_options p.tcp before.sockets.tcp listener
      options = ok r by
    obtain ⟨⟨answer, next, kept⟩, run⟩ := returns
    exact ⟨answer, next, kept, run⟩
  have stands : Stands before before.sockets := ⟨m, reached, kept⟩
  exact returned (P := fun _ => True) (spec_bind (Pₘ := fun _ => True)
    (spec_bind (stands.set_each listener.options options minted.first listener.held) fun _ _ => (spec_ok _).mpr trivial)
    fun _ _ => (spec_ok _).mpr trivial)

theorem PublicReached.listenerStatus_returns (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (listener : sockets.listener.Listening)
    (minted : ListenerMinted listener) : (PublicAsk.listenerStatus listener minted : PublicAsk p).Returns before := by
  have stands : Stands before before.sockets := ⟨m, reached, kept⟩
  unfold PublicAsk.Returns sockets.listener.TcpSockets.listener_status
  cases first : listener.first with
  | none =>
    simp only [first]
    exact ⟨_, rfl⟩
  | some one =>
    simp only [first]
    exact returned (stands.listener_status (minted.first one first) (fun h is => minted.first h (first.trans is)) listener.held)

theorem PublicAsk.listenerOptions_returns (listener : sockets.listener.Listening) (minted : ListenerMinted listener) :
    (PublicAsk.listenerOptions listener minted : PublicAsk p).Returns before := by
  unfold PublicAsk.Returns sockets.listener.TcpSockets.listener_options
  cases first : listener.first with
  | none =>
    simp only [first]
    exact ⟨_, rfl⟩
  | some h =>
    obtain ⟨row, read⟩ := tcp_row_of_returns before.sockets.tcp h
    simp only [first, read, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases row <;> simp only [Std.bind_ok, Library.result_residual_same] <;> exact ⟨_, rfl⟩

end StackGlue.Poll
