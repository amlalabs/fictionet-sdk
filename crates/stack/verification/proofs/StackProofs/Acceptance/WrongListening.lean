import StackProofs.Acceptance.Listeners
import StackProofs.Top.Glue.PollPublicNetListenerCases

/-! # Why `accept` speaks of listeners with a port and without a hop limit of zero

`ListenerMinted` says so of the listener that `accept` is handed. `listen_fresh` does not look at what `set_options` and `listen`
answer, so for a listener without a port, or with a hop limit of zero, `accept` takes a socket that does not listen, and `Accepts`
says that none is taken (`accepts_nothing_wrong`). No program holds such a listener (`StackGlue.Poll.listener_minted`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {o : Offsets} {s : Settings} {r now : Records} {step : Step} {calls : List UserCall} {g g' : Program}
  {listener kept : sockets.listener.Listening}

/-- Such a listener takes no socket by the text. -/
private theorem Fills.none_taken (fills : Fills o s r step calls g listener g' kept)
    (wrong : listener.«local».port = 0#u16 ∨ listener.options.hop_limit = some 0#u8) : kept.held = listener.held := by
  cases fills with
  | socket _ _ _ options listen =>
    exact wrong.elim (fun zero => absurd zero listen.2.choose_spec.choose_spec.2.1.1) fun zero => absurd zero options.2.2.1
  | _ => rfl

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss added ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

private theorem _root_.StackGlue.Poll.FillRun.held_le {listener : sockets.listener.Listening} (run : FillRun tcp udp ss listener ss' kept) :
    listener.held.val ≤ kept.held.val := by
  induction run with
  | socket _ _ _ one _ ih => exact (Nat.le_add_right _ 1).trans (one.symm.le.trans ih)
  | _ => exact le_rfl

/-- The run: a listener that has no socket yet and wants one, a free place, and `accept` returns. It holds a socket after it, and
the text says that it does not. -/
theorem accepts_nothing_wrong {h : sockets.TcpHandle} {answer} (none_ : listener.first = none) (held : listener.held = 0#usize)
    (one : listener.backlog = 1#usize) (wrong : listener.«local».port = 0#u16 ∨ listener.options.hop_limit = some 0#u8)
    (left : fictionet_layer_tcp.stream.Tcp.names_left tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host = ok true)
    (add : sockets.SocketSet.add_tcp tcp udp ss listener.buffers = ok (.Ok h, added))
    (ran : sockets.listener.SocketSet.accept tcp udp ss listener = ok (answer, ss', kept)) :
    ¬ Accepts o s r step now calls g g' listener kept answer := by
  have alone {answer mid} (made : MadeRun tcp udp listener.«local» ss none listener.first listener.held false answer mid) :
      answer = .Ok none ∧ mid = ss := by
    rw [none_, held] at made
    cases made
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, more⟩ : answer = .Ok none ∧ kept.held ≠ listener.held := by
    cases accept_run ran with
    | refused made => cases (alone made).1
    | client made => cases (alone made).1
    | none made fill =>
      obtain ⟨-, rfl⟩ := alone made
      cases fill with
      | whole enough => simp [held, one] at enough
      | refused _ fresh =>
        cases fresh with
        | noName no => cases Library.ok_inj (left.symm.trans no)
        | full _ full => cases Library.ok_inj (add.symm.trans full)
      | socket _ _ _ count more => exact ⟨rfl, fun is => by have := more.held_le; simp_all⟩
  rintro ⟨_, _, _, _, _, _, -, -, -, -, -, fills⟩
  exact more (fills.none_taken wrong)

end StackAccept
