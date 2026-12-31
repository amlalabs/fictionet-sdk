import StackProofs.Top.Accept.ListenerLater
import StackProofs.Top.Accept.ListenerOnward
import StackProofs.Top.Accept.ListenerParts
import StackProofs.Top.Glue.PollTcpFreshListens

/-! # A listener takes one fresh socket

`listen_fresh` adds a socket, gives it the listener's options and has it listen. `TakesFresh` is what the three calls told, as
`Fills` asks it of each socket, and `ListenerAlong.fresh` has it of the run. What they told stands with later records in which
nobody sets options on the new connection (`TakesFresh.later`), so also when the socket is given up again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {i : p.Iface} {ss mid : p.Sockets} {began g listens : Program}
  {r more rest : Records} {step : Step} {listener : sockets.listener.Listening} {h : sockets.TcpHandle} {calls : List UserCall}

/-- The socket `h` was added, got the listener's options and listens where the listener does. -/
def TakesFresh (o : Offsets) (s : Settings) (r : Records) (step : Step) (listener : sockets.listener.Listening)
    (h : sockets.TcpHandle) (calls : List UserCall) (g listens : Program) : Prop :=
  ∃ added set setting opening, calls = setting ++ opening ∧
    TellsTcp o s r step [] g added (.tcpAdd listener.buffers (.Ok h)) ∧
    TellsTcp o s r step setting added set (.tcpOptions h listener.options (.Ok ())) ∧
    TellsTcp o s r step opening set listens (.tcpListen h listener.«local» (.Ok ()))

/-- A socket that was added has no connection. -/
private theorem unnamed {added : Program} {buffers} (tells : TellsTcp o s r step calls g added (.tcpAdd buffers (.Ok h))) :
    added.nm h = none := by
  obtain ⟨-, -, -, -, _, -, rfl⟩ := tells
  simp [Program.withoutTcp, put]

/-- The options of a socket without a connection. -/
private theorem options_later {set : Program} {options} (none_ : g.nm h = none)
    (tells : TellsTcp o s r step calls g set (.tcpOptions h options (.Ok ()))) :
    TellsTcp o s (r.and rest) step calls g set (.tcpOptions h options (.Ok ())) := by
  have no (r : Records) : ¬ ∃ nm, g.nm h = some nm ∧ Over o s r nm := by simp [none_]
  simp only [TellsTcp, ite_eq_right (no _)] at tells ⊢
  exact ⟨tells.1, tells.2.1, tells.2.2.1, tells.2.2.2.1, fun _ named => nomatch none_.symm.trans named⟩

theorem TakesFresh.later (takes : TakesFresh o s r step listener h calls g listens)
    {asked : List (TcpSettleCall × TcpSettleAnswer)} (events : rest.tcpEvents = tcpHostEvents asked)
    (memory : s.tcpAtOpen = false → ∀ e ∈ rest.tcpLog, ∀ slot, e.fitted slot = none)
    (unset : ∀ nm, listens.nm h = some nm → NoSetOn nm (userCalls rest.tcpEvents)) :
    TakesFresh o s (r.and rest) step listener h calls g listens := by
  obtain ⟨_, _, _, _, is, add, options, listen⟩ := takes
  exact ⟨_, _, _, _, is, add.later_added fun keeps e member => memory keeps e member _, options_later (unnamed add) options,
    listen.later_listens events unset⟩

/-- **The run of `listen_fresh` that took a socket.** The listener has a port and no hop limit of zero. -/
theorem ListenerAlong.fresh (along : ListenerAlong s n i began r step ss g more)
    (run : ListenFreshRun p.tcp p.udp ss listener (some h) mid) (port : listener.«local».port ≠ 0#u16)
    (hop : listener.options.hop_limit ≠ some 0#u8) (at_ : AtInterface i step) :
    ∃ listens later, TakesFresh codeOffsets s (r.and (more.and later)) step listener h (userCalls later.tcpEvents) g listens ∧
      ListenerAlong s n i began r step mid listens (more.and later) ∧
      ListenerOnward s (r.and more) (· = h) (fun _ => False) ss mid g listens later ∧
      ListenerParts s r (TakesPart listener) g more listens (more.and later) ∧ h ∉ g.tcps ∧ listens.tcps = h :: g.tcps := by
  obtain ⟨dev, _, stood⟩ := along.stands
  cases run with
  | listening left add set listen =>
  obtain ⟨rfl, rfl⟩ := stood.with_.reached.tcpLive.fresh_listens stood.with_.table.toTcpRowsNumbered stood.with_.places.filled
    port hop left add set listen
  have names := tcpNamedTagged_names (udp := p.udp) p.storage.tcpEntries p.storage.tcpLayer p.storage.tcpMemory
  have tagged := names.added stood.with_.table.tagged add
  obtain ⟨_, l₁, added, shown₁, tells₁, along₁⟩ := along.call (driver := p.driver) (device := dev) (.addTcp _ _ _ add) rfl at_
  have onward₁ := along.onward _ rfl shown₁ tells₁
  obtain ⟨_, l₂, optioned, shown₂, tells₂, along₂⟩ := along₁.call (driver := p.driver) (device := dev)
    (.setTcpOptions h tagged _ _ _ (StackEffect.tcp_view_set_options p.tcp ▸ set)) rfl at_
  have onward₂ := along₁.onward _ rfl shown₂ tells₂
  obtain ⟨_, l₃, listens, shown₃, tells₃, along₃⟩ := along₂.call (driver := p.driver) (device := dev)
    (.listen h tagged _ _ _ (StackEffect.tcp_view_listen p.tcp ▸ listen)) rfl at_
  have onward₃ := along₂.onward _ rfl shown₃ tells₃
  have one := tells₁.tells
  have two := tells₂.tells
  have three := tells₃.tells
  rw [shown₁.said] at one onward₁
  rw [shown₂.said] at two onward₂
  rw [shown₃.said] at three onward₃
  obtain ⟨_, events₁⟩ := onward₁.events
  obtain ⟨_, events₂⟩ := onward₂.events
  obtain ⟨_, events₃⟩ := onward₃.events
  have none_ := unnamed one
  have fresh : h ∉ g.tcps := one.2.1
  have quiet : userCalls l₁.tcpEvents = [] := one.1
  have tcps : listens.tcps = h :: g.tcps := by
    obtain ⟨-, -, -, -, _, -, rfl⟩ := one
    obtain ⟨-, rfl, -⟩ := two
    obtain ⟨-, _, _, -, -, rfl, -⟩ := three
    simp [Program.opened, Program.withoutTcp]
  have all : more.and (l₁.and (l₂.and l₃)) = ((more.and l₁).and l₂).and l₃ := by simp only [Records.and_and]
  refine ⟨listens, l₁.and (l₂.and l₃), ⟨added, optioned, userCalls l₂.tcpEvents, userCalls l₃.tcpEvents, ?_, ?_, ?_, ?_⟩, all ▸ along₃,
    ?_, all ▸ ((ListenerParts.one tells₁ (.inl ⟨_, shown₁.said⟩)).call tells₂ (.inr (.inl ⟨_, shown₂.said⟩))).call tells₃
      (.inr (.inr ⟨_, shown₃.said⟩)), fresh, tcps⟩
  · rw [show (l₁.and (l₂.and l₃)).tcpEvents = l₁.tcpEvents ++ (l₂.tcpEvents ++ l₃.tcpEvents) from rfl, ← List.append_assoc,
      events₃, userCalls_append_tcpHostEvents, events₂, userCalls_append_tcpHostEvents, quiet]
    rfl
  · rw [quiet] at one
    have := (show TellsTcp codeOffsets s (r.and (more.and l₁)) step [] g added (.tcpAdd listener.buffers (.Ok h)) from one).later_added
      (more := l₂.and l₃) fun keeps e member => (List.mem_append.mp member).elim (onward₂.memory keeps e · _) (onward₃.memory keeps e · _)
    rwa [Records.and_and, Records.and_and] at this
  · have := options_later (rest := l₃) none_
      (show TellsTcp codeOffsets s (r.and ((more.and l₁).and l₂)) step _ added optioned (.tcpOptions h listener.options (.Ok ())) from two)
    rwa [Records.and_and, ← all] at this
  · rw [all]; exact three
  · rw [← Records.and_and] at onward₂
    rw [← Records.and_and, ← Records.and_and] at onward₃
    exact (onward₁.trans (onward₂.trans onward₃)).mono
      (fun _ => Or.rec nofun (Or.rec (fun is => (Option.some.inj is).symm) fun is => (Option.some.inj is).symm))
      fun _ => Or.rec nofun (Or.rec nofun nofun)

end StackAccept
