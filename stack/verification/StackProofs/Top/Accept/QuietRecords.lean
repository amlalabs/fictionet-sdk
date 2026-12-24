import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Accept.TcpCallsBridge

/-! # Records with no call of the program

Where the new part of a record holds no call of the program and no answer to one, the calls read from the record are
those of the old part: of TCP `userCalls`, of UDP `udpCalls` and `permittedAt`.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackAccept

/-- TCP's events hold no call of the program and no answer to one. -/
structure NoTcpCall (events : List TcpLayerTopJoin.LayerEvSettle) : Prop where
  calls : ∀ call, .above (.call (.inl call)) ∉ events
  answers : ∀ answer, .up (.answer (.inl answer)) ∉ events

theorem NoTcpCall.userCalls_append {new : List TcpLayerTopJoin.LayerEvSettle} (none_ : NoTcpCall new)
    (old : List TcpLayerTopJoin.LayerEvSettle) : userCalls (old ++ new) = userCalls old := by
  have empty : userCalls new = [] := by
    induction new with
    | nil => rfl
    | cons e rest ih =>
      have later := ih ⟨fun c here => none_.calls c (.tail _ here), fun a here => none_.answers a (.tail _ here)⟩
      rw [userCalls.eq_3, later]
      · rintro call data _ _ _ rfl -; exact none_.calls (call, data) (.head _)
      · rintro call data rfl; exact none_.calls (call, data) (.head _)
  rw [StackAccept.userCalls_append (fun a first => none_.answers a (List.mem_of_mem_head? first)), empty,
    List.append_nil]

/-- UDP's events hold no call of the program and no answer to one. -/
structure NoUdpCall (events : List UdpEv) : Prop where
  calls : ∀ call, .above (.call (.inl (.inl call))) ∉ events
  answers : ∀ answer, .up (.answer (.inl (.inl answer))) ∉ events

/-- The calls of the program in the items, each with its answer. -/
private def callsIn : List UdpEv → List UdpEv
  | .above (.call (.inl (.inl call))) :: .up (.answer (.inl (.inl answer))) :: rest =>
    .above (.call (.inl (.inl call))) :: .up (.answer (.inl (.inl answer))) :: callsIn rest
  | _ :: rest => callsIn rest
  | [] => []

private theorem udpCalls_callsIn (log : List UdpEv) : udpCalls (callsIn log) = udpCalls log := by
  fun_induction callsIn log <;> simp_all [udpCalls]

private theorem permittedAt_callsIn (slot : Usize) (log : List UdpEv) :
    ∀ now, permittedAt slot (callsIn log) now = permittedAt slot log now := by
  fun_induction callsIn log with
  | case1 _ _ _ ih => intro now; simp only [permittedAt, ih]
  | _ => intro now; simp_all [permittedAt]

private theorem NoUdpCall.callsIn_append {new : List UdpEv} (none_ : NoUdpCall new) (old : List UdpEv) :
    callsIn (old ++ new) = callsIn old := by
  fun_induction callsIn old with
  | case1 call answer rest ih => rw [List.cons_append, List.cons_append, callsIn, ih]
  | case2 e rest single ih =>
    rw [List.cons_append, callsIn.eq_2, ih]
    intro call answer tail is was
    cases rest with
    | nil => exact none_.answers answer ((show new = _ from was) ▸ List.mem_cons_self)
    | cons b tail' => exact single call answer tail' is (by rw [(List.cons.inj was).1])
  | case3 =>
    rw [List.nil_append]
    induction new with
    | nil => rfl
    | cons e rest ih =>
      rw [callsIn.eq_2]
      · exact ih ⟨fun c here => none_.calls c (.tail _ here), fun a here => none_.answers a (.tail _ here)⟩
      · rintro call _ _ rfl -; exact none_.calls call (.head _)

theorem NoUdpCall.udpCalls_append {new : List UdpEv} (none_ : NoUdpCall new) (old : List UdpEv) :
    udpCalls (old ++ new) = udpCalls old := by
  rw [← udpCalls_callsIn, none_.callsIn_append, udpCalls_callsIn]

theorem NoUdpCall.permittedAt_append {new : List UdpEv} (none_ : NoUdpCall new) (slot : Usize) (old : List UdpEv)
    (now : Bool) : permittedAt slot (old ++ new) now = permittedAt slot old now := by
  rw [← permittedAt_callsIn, none_.callsIn_append, permittedAt_callsIn]

theorem ordinaryIn_append (old new : List UdpItem) : ordinaryIn (old ++ new) = ordinaryIn old ++ ordinaryIn new :=
  List.filterMap_append

#print axioms NoTcpCall.userCalls_append
#print axioms NoUdpCall.udpCalls_append
#print axioms NoUdpCall.permittedAt_append

end StackAccept
