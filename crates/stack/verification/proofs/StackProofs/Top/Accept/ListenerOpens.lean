import StackProofs.Top.Accept.ListenerFills
import StackProofs.Top.Accept.ListenerGivesUp
import StackProofs.Top.Accept.ListenerList
import StackProofs.Top.Accept.TcpFits

/-! # The call that opens a listener has the law `OpensListener`

It is a fill of a listener without sockets (`ListenerFills.lean`), and where that falls short of the backlog, all that it took is
given up again (`ListenerGivesUp.lean`), which leaves the program the sockets it had. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {ss last : p.Sockets} {began g : Program}
  {r more : Records} {step : Step} {at_ : sockets.ListenEndpoint} {backlog : Usize} {buffers : sockets.layout.TcpBuffers}
  {options : sockets.tcp.TcpOptions}

private theorem GiveUpRun.nothing {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {ss last : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {gently : Bool} {here : Option sockets.TcpHandle}
    {left : Usize} {answer} (run : GiveUpRun tcp gently ss here left answer last) (none_ : left.val = 0) : last = ss := by
  cases run with
  | end_ => rfl
  | stale some_ => omega
  | release one | remove one => omega

/-- What stands after the call, and what it told: sockets taken for the listener, and then such as were given up. -/
structure Opened (s : Settings) (n : Nat) (i : p.Iface) (began : Program) (r : Records) (step : Step) (ss last : p.Sockets)
    (g : Program) (more : Records) (at_ : sockets.ListenEndpoint) (backlog : Usize) (buffers : sockets.layout.TcpBuffers)
    (options : sockets.tcp.TcpOptions) (answer : core.result.Result sockets.listener.Listening sockets.listener.OpenError)
    (told : Program) (later : Records) : Prop where
  stands : ListenerAlong s n i began r step last told (more.and later)
  onward : ∃ on linked, ListenerOnward s (r.and more) on linked ss last g told later
  parts : ∃ middle taken, ListenerParts s r (TakesPart ⟨none, none, 0#usize, backlog, at_, buffers, options⟩) g more middle taken ∧
    ListenerParts s r GivesPart middle taken told (more.and later)
  opens : OpensListener codeOffsets s (r.and (more.and later)) step (userCalls later.tcpEvents) g told at_ backlog buffers options answer

theorem Opened.nothing {answer} (along : ListenerAlong s n i began r step ss g more)
    (opens : OpensListener codeOffsets s (r.and more) step [] g g at_ backlog buffers options answer) :
    Opened s n i began r step ss ss g more at_ backlog buffers options answer g {} where
  stands := by rwa [Records.and_nothing]
  onward := ⟨fun _ => False, fun _ => False, .refl⟩
  parts := ⟨g, more, .start, by rw [Records.and_nothing]; exact .start⟩
  opens := by rwa [Records.and_nothing]

/-- **The law of `listen` for a listener.** `denies` says that the step has what the storage refused: of the table before the call
and the one after it, where the backlog is one. -/
theorem ListenerAlong.opens (along : ListenerAlong s n i began r step ss g more) {answer}
    (run : OpenRun p.tcp p.udp ss at_ backlog buffers options answer last) (here : AtInterface i step)
    (denies : ∀ asked left what, (backlog = 1#usize → asked = ss.tcp ∧ left = last.tcp) →
      TcpStorageDenies asked left what → step.denied what) :
    ∃ told later, Opened s n i began r step ss last g more at_ backlog buffers options answer told later := by
  obtain ⟨_, fits_, misfit⟩ := tcp_fits_spec buffers
  have right (some_ : backlog ≠ 0#usize) (fits : sockets.layout.tcp_fits buffers = ok true) (hop : options.hop_limit ≠ some 0#u8) :
      ¬ (backlog = 0#usize ∨ TcpMisfit buffers ∨ options.hop_limit = some 0#u8) :=
    not_or.mpr ⟨some_, not_or.mpr ⟨misfit.mp (Library.ok_inj (fits_.symm.trans fits)), hop⟩⟩
  have empty : OnList g ⟨none, none, 0#usize, backlog, at_, buffers, options⟩ [] := ⟨rfl, rfl, rfl, nofun, .nil, nofun⟩
  cases run with
  | invalid bad =>
    refine ⟨g, {}, .nothing along ⟨bad.imp_right (Or.imp_left fun no => ?_), rfl, rfl⟩⟩
    by_contra fits
    cases Library.ok_inj (no.symm.trans (misfit.mpr fits ▸ fits_))
  | port _ _ _ zero => exact ⟨g, {}, .nothing along ⟨zero, rfl, rfl⟩⟩
  | @opened _ listener some_ fits hop port fill whole =>
    obtain ⟨told, later, filled⟩ := along.fill fill port hop here fun asked what _ alone =>
      denies asked _ what fun one => ⟨alone (by simp [one]), rfl⟩
    obtain ⟨_, on, -⟩ := (filled.fills {} .nothing).on_list empty
    refine ⟨told, later, filled.stands, ⟨_, _, filled.onward⟩, ⟨told, _, filled.parts, .start⟩, right some_ fits hop, port, ?_, ?_⟩
    · obtain ⟨most, same⟩ := (filled.fills {} .nothing).held_le (by simp)
      exact UScalar.eq_of_val_eq (Nat.le_antisymm (most.trans_eq same) (not_lt.mp whole))
    · simpa only [Records.and_nothing] using filled.fills {} .nothing
  | @full mid _ part _ some_ fits hop port fill short back =>
    obtain ⟨middle, first, filled⟩ := along.fill fill port hop here fun asked what _ alone =>
      denies asked _ what fun one => ⟨alone (by simp [one]), by
        rw [GiveUpRun.nothing back (by have : part.held.val < backlog.val := short; simp [one] at this; omega)]⟩
    obtain ⟨new, on, tcps, others⟩ := (filled.fills {} .nothing).on_list empty
    have tagged := (tcpNamedTagged_names (udp := p.udp) p.storage.tcpEntries p.storage.tcpLayer p.storage.tcpMemory).fill fill
      along.stands.choose_spec.choose_spec.with_.table.tagged
    obtain ⟨told, later, gone⟩ := filled.stands.gives_up (before := middle) (now := r) back here
      (tagged.2 nofun) ⟨nofun, fun _ has => ⟨has, rfl⟩⟩
    have gives := gone.gives.aborts (also := r.and (more.and (first.and later)))
    have fills := filled.fills later ⟨gone.onward.events, by rw [Records.and_and]; exact gone.parts.no_place, gone.onward.memory,
      fun _ nm _ _ => gone.unset nm⟩
    obtain ⟨_, events⟩ := gone.onward.events
    have list : middle.socketsFrom part.first part.held.val = new := on.sockets
    rw [Records.and_and] at gives fills
    obtain ⟨rfl, left⟩ := gives.whole (by rw [list]; exact on.has) (by rw [list]; exact on.once)
    refine ⟨told, first.and later, Records.and_and ▸ gone.stands, ⟨_, _, filled.onward.trans (Records.and_and ▸ gone.onward)⟩,
      ⟨middle, _, filled.parts, Records.and_and ▸ gone.parts⟩, right some_ fits hop, port, _, _, middle, part, ?_, fills, short, ?_, gives⟩
    · rw [show (first.and later).tcpEvents = first.tcpEvents ++ later.tcpEvents from rfl, events, userCalls_append_tcpHostEvents]
    · rw [left, tcps, list, List.filter_append, List.filter_eq_nil_iff.mpr (by simp), List.nil_append, List.filter_eq_self]
      simpa using fun h has there => others h there has

end StackAccept
