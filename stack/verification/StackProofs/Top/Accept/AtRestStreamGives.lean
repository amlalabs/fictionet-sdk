import StackProofs.Acceptance.Tells

/-! # What a call does to the names and the octets of the ledger

`Tells.gives`: a call opens at most one connection, or sends octets on one, or does neither. An OPEN empties `gave` of its
socket, a SEND adds to it the octets that the call's SENDs have, and no other call changes it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpProtoSpec.HostCalls (tcpNameId)

set_option autoImplicit false

namespace StackAccept

/-- The octets that the calls sent on `nm`, SEND by SEND. -/
def sentIn (nm : Nat) (calls : List UserCall) : List (List U8) :=
  calls.filterMap fun | .sent who octets => if tcpNameId who = nm then some octets else none | _ => none

/-- What a call did to the names and to the octets given: nothing, but that a name may go; or it opened a connection; or
it sent on one. -/
inductive Gives (calls : List UserCall) (g told : Program) : Prop where
  | neither (silent : ∀ nm, sentIn nm calls = [])
      (same : ∀ h nm, told.nm h = some nm → g.nm h = some nm ∧ told.gave h = g.gave h)
  | opened (h : sockets.TcpHandle) (nm : TcpName) (named : ∃ call, .opened call nm ∈ calls)
      (silent : ∀ nm, sentIn nm calls = []) (now : told.nm h = some nm) (gave : told.gave h = [])
      (same : ∀ k ≠ h, ∀ nm, told.nm k = some nm → g.nm k = some nm ∧ told.gave k = g.gave k)
  | sent (h : sockets.TcpHandle) (nm : TcpName) (octets : List U8) (now : g.nm h = some nm)
      (sends : SendsOf calls nm octets) (names : told.nm = g.nm) (gave : told.gave = put g.gave h (g.gave h ++ octets))

variable {calls : List UserCall} {g told : Program}

theorem silent_of (none_ : ∀ who octets, .sent who octets ∉ calls) (nm : Nat) : sentIn nm calls = [] :=
  List.filterMap_eq_nil_iff.mpr fun c inside => by
    cases c <;> first | rfl | exact (none_ _ _ inside).elim

/-- **The frame.** A call without a SEND, and a ledger with the same names and octets. -/
theorem Gives.frame (silent : ∀ who octets, .sent who octets ∉ calls) (names : told.nm = g.nm)
    (gave : told.gave = g.gave) : Gives calls g told :=
  .neither (silent_of silent) fun _ _ has => ⟨names ▸ has, by rw [gave]⟩

/-- The connection of `h` left the ledger. -/
theorem Gives.of_gone {h : sockets.TcpHandle} (silent : ∀ who octets, .sent who octets ∉ calls)
    (names : told.nm = put g.nm h none) (gave : told.gave = put g.gave h []) : Gives calls g told :=
  .neither (silent_of silent) fun k _ has => by
    by_cases same : k = h <;> simp_all [put]

theorem Gives.of_opened {h : sockets.TcpHandle} {call : TcpHostCall} {nm : TcpName} {old : Option TcpName}
    (once : OpensOnce calls old call nm) (names : told.nm = put g.nm h (some nm)) (gave : told.gave = put g.gave h []) :
    Gives calls g told := by
  obtain ⟨before, after, rfl, around⟩ := once
  refine .opened h nm ⟨call, by simp⟩ (silent_of fun who octets inside => ?_) (by simp [names, put]) (by simp [gave, put])
    fun k other nm has => ?_
  · simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at inside
    exact around _ (List.mem_append.mpr inside)
  · simpa [names, gave, put, other] using has

theorem Tells.gives {o : Offsets} {s : Settings} {r more : Records} {step : Step}
    (tells : Tells o s r more g told step) : Gives (userCalls more.tcpEvents) g told := by
  obtain ⟨tt, tu, ti⟩ := tells
  generalize step.call = call at tt tu ti
  generalize userCalls more.tcpEvents = calls at tt ⊢
  have ended {nm : Option TcpName} {ends : TcpName → UserCall} (is : Ends o s r calls nm ends)
      (none_ : ∀ n who octets, ends n ≠ .sent who octets) : ∀ who octets, .sent who octets ∉ calls := by
    unfold Ends at is
    split at is <;> grind [Refusals]
  cases call <;> try exact (ti rfl) ▸ .frame (by simp_all [TellsTcp]) rfl rfl
  case tcpListen h at_ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, once, -, rfl, -⟩ := tt
      exact .of_opened once rfl rfl
    · exact tt.2.2 ▸ .frame (fun _ _ inside => tt.1 _ inside) rfl rfl
  case tcpConnect h remote from_ answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, _, _, _, _, once, -, -, rfl, -⟩ := tt
      exact .of_opened once rfl rfl
    · exact tt.2.1 ▸ .frame (fun _ _ inside => tt.1 _ inside) rfl rfl
  case tcpAccept listener answer kept =>
    have relisted {g₀ : Program} {row : sockets.TcpHandle} {kept} (a : Relisted calls g₀ told r row kept)
        (same : (g₀.nm, g₀.gave) = (g.nm, g.gave)) : Gives calls g told := by
      obtain ⟨_, _, once, -, rfl, -⟩ := a
      obtain ⟨names, gave⟩ := Prod.mk.inj same
      rw [names] at once
      exact .of_opened once (by rw [← names]; rfl) (by rw [← gave]; rfl)
    have next {kept} (a : NextRow calls g told s r listener kept) : Gives calls g told := by
      rcases a with ⟨-, refused, rfl, -⟩ | ⟨_, -, -, -, a⟩
      · exact .frame (fun _ _ inside => nomatch refused _ inside) rfl rfl
      · exact relisted a rfl
    rcases answer with (_ | h) | _
    · obtain ⟨-, -, a⟩ := tt
      cases row : listener.row with
      | none => rw [row] at a; exact next a
      | some h =>
        rw [row] at a
        rcases a.2 with ⟨rfl, rfl, -⟩ | a
        · exact .frame nofun rfl rfl
        · exact relisted a rfl
    · exact next tt.2.2.2.1
    · exact tt.2.1 ▸ .frame (fun _ _ inside => tt.1 _ inside) rfl rfl
  case tcpSend h data answer =>
    rcases answer with n | _
    · obtain ⟨-, -, rfl, -, nm, now, sends⟩ := tt
      exact .sent h nm _ now sends rfl rfl
    · exact tt.2.1 ▸ .frame (fun _ _ inside => nomatch tt.1 _ inside) rfl rfl
  case tcpWritten h count answer =>
    rcases answer with ⟨⟨⟩⟩ | _
    · obtain ⟨-, -, rfl, ⟨none_, rfl⟩ | ⟨-, nm, now, sends⟩⟩ := tt
      · exact .frame nofun rfl (by funext k; by_cases k = h <;> simp_all [put])
      · exact .sent h nm _ now sends rfl rfl
    · exact tt.2.1 ▸ .frame (fun _ _ inside => nomatch tt.1 _ inside) rfl rfl
  all_goals rename_i answer; rcases answer with answer | answer
  case tcpAdd.Ok => obtain ⟨rfl, -, -, -, rfl⟩ := tt; exact .of_gone nofun rfl rfl
  case tcpRelease.Ok => obtain ⟨-, rfl, _⟩ := tt; exact .of_gone (by grind [Refusals, Ends]) rfl rfl
  case tcpRemove.Ok => obtain ⟨-, ends, rfl⟩ := tt; exact .of_gone (ended ends nofun) rfl rfl
  case tcpAbort.Ok => obtain ⟨-, ends, rfl⟩ := tt; exact .frame (ended ends nofun) rfl rfl
  all_goals
    simp only [TellsTcp, TellsUdp] at tt tu
    refine .frame ?_ ?_ ?_ <;> grind [Refusals, ReceivesOf, Program.withoutUdp, Program.ending]

end StackAccept
