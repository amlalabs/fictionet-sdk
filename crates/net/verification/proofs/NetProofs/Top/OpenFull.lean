import NetProofs.Acceptance.OpenCalls
import NetProofs.Lemmas.Calls.Routed
import NetProofs.Top.Calls.Connect
import NetProofs.Top.Calls.Listen
import StackProofs.Top.Glue.PollNetTraceTcpRowWidth

/-! # When `listen` and `connect` answer `Full`

"`Full` when no row is free": the second half of the clauses `listen` and `connect` of `RefusalsMeet`, with the
clauses' own text, for the calls that run. Their first half, what another refusal leaves, is not here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n left : NetOf p}

/-- `add_tcp` answers `Full` on a network a program reached only when no row is free that can be used once more. -/
private theorem no_room (reached : Reached n) {next : p.Sockets}
    (added : sockets.SocketSet.add_tcp p.tcp p.udp n.sockets = ok (.Err (), next)) : ¬ TcpRoom n := by
  rintro ⟨entries, free, read, held, state, room⟩
  obtain ⟨dev, _, ⟨start⟩, ⟨calls⟩⟩ := reached
  obtain ⟨fits, rows, counted, enough⟩ := public_net_tcp_entries_fit start calls read
  obtain ⟨i, here⟩ := List.mem_iff_getElem?.mp held
  have inside : i < entries.length := (List.getElem?_eq_some_iff.mp here).1
  have number : (U32.ofNatCore i (Nat.lt_trans inside fits)).val = i := UScalar.ofNatCore_val_eq _
  refine StackEffect.add_tcp_finds (r := U32.ofNatCore i (Nat.lt_trans inside fits)) p.storage.tcpEntries added counted read
    (by omega) ?_ state room
  rw [slice_getElem?_eq_val, U32.cast_Usize_val_eq, number]
  exact here

/-- "`Full` when no row is free." -/
theorem listen_with_full {T : Type} {into : core.convert.Into T ListenEnd} {at_ : T}
    {e : ListenError} {options : TcpOptions} (reached : Reached n)
    (ran : nativeOpens.listenWith p into n at_ options = ok (.Err e, left)) : e = .Full → ¬ TcpRoom n := by
  intro full
  obtain ⟨dev, _⟩ := id reached
  obtain ⟨_, _, calls, made⟩ := listen_with (dev := dev) ran
  generalize stateOf left dev = last at calls made
  generalize took : (.Err e : SocketAnswer TcpListener ListenError) = answer at made
  cases made with
  | full next added => exact no_room reached added
  | refusedOptions | refused => cases took; cases full
  | taken => cases took

/-- "`Full` when no row is free." -/
theorem connect_with_full {T S : Type} {toRemote : core.convert.Into T RemoteEnd} {toLocal : core.convert.Into S LocalEnd}
    {to_ : T} {from_ : S} {e : ConnectError} {options : TcpOptions} {asked : NetOf p} (reached : Reached n)
    (routes : routed n = ok asked) (ran : nativeOpens.connectWith p toRemote toLocal n to_ from_ options
      = ok (.Err e, left)) : e = .Full → ¬ TcpRoom asked := by
  intro full
  have reached := reached.after_routed routes
  obtain ⟨dev, _⟩ := id reached
  obtain ⟨_, _, _, _, _, again, calls, made⟩ := connect_with (dev := dev) ran
  cases Library.ok_inj (again.symm.trans routes)
  generalize stateOf left dev = last at calls made
  generalize took : (.Err e : SocketAnswer TcpStream ConnectError) = answer at made
  cases made with
  | full next added => exact no_room reached added
  | refusedOptions | noPort => cases took; cases full
  | refused _ _ _ _ _ _ _ _ why => cases why <;> cases took <;> cases full
  | taken => cases took

#print axioms listen_with_full
#print axioms connect_with_full

end NetAccept
