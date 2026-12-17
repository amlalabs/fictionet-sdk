import StackProofs.Top.Glue.PollNetTraceIpTransport

/-! # A step of TCP or UDP sends no message that IP owes

Among the calls listed for it are `header`, `want` and `wrap`. Only `emit` sends such a
message. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {s : Stack R MB} {calls : List (IpCallAt R MB)}

private theorem sent_append {a b : List (IpCallAt R MB)} (first : ipCallsSent a = []) (next : ipCallsSent b = []) :
    ipCallsSent (a ++ b) = [] := by
  unfold ipCallsSent at *
  rw [List.filterMap_append, first, next]; rfl

private theorem want_silent {now : U64} {ip : StackEffect.StackIp R MB} {request answer}
    (made : wantCalls now ip request answer = ok calls) : ipCallsSent calls = [] := by
  unfold wantCalls at made
  cases answer with
  | Later =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made; rfl
  | Now | Never => cases Library.ok_inj made; rfl

private theorem read_silent {offered} (made : readAskCalls s offered = ok calls) : ipCallsSent calls = [] := by
  unfold readAskCalls at made
  cases offered with
  | none => cases Library.ok_inj made; rfl
  | some =>
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    exact want_silent made

private theorem header_silent {offered} (made : headerAskCalls s offered = ok calls) : ipCallsSent calls = [] := by
  unfold headerAskCalls at made
  cases offered with
  | none => cases Library.ok_inj made; rfl
  | some =>
    obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨_, want, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made
    exact sent_append (a := [_]) rfl (want_silent want)

private theorem wrap_silent {write request} {start header total : Usize} {out : Slice U8}
    (made : wrapCalls s write request start header total out = ok calls) : ipCallsSent calls = [] := by
  unfold wrapCalls at made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  cases Library.ok_inj made; rfl

private theorem bare_silent {write plan room} (made : bareEmitCalls s write plan room = ok calls) :
    ipCallsSent calls = [] := by
  unfold bareEmitCalls at made
  cases room with
  | none => cases Library.ok_inj made; rfl
  | some =>
    dsimp only at made
    split at made
    · exact wrap_silent made
    · cases Library.ok_inj made; rfl

private theorem ether_silent {write plan room} (made : etherEmitCalls s write plan room = ok calls) :
    ipCallsSent calls = [] := by
  unfold etherEmitCalls at made
  cases room with
  | none => cases Library.ok_inj made; rfl
  | some =>
    dsimp only at made
    split at made
    · exact wrap_silent made
    · cases Library.ok_inj made; rfl

variable {D TM UM TE UE B G C O P Q Rows Addr : Type} {driver : device.Device D}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE P Q Rows Addr} {isIp : Bool}
  {now : time.Instant} {dev : D}

/-- **The calls listed for a step of TCP send no message IP owes.** -/
theorem tcpStepCalls_silent {host : fictionet_layer_tcp.Tcp TM B G C O}
    (made : tcpStepCalls driver tcp isIp now s dev host = ok calls) : ipCallsSent calls = [] := by
  unfold tcpStepCalls at made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨_, ask, made⟩ := Library.bind_ok_inv made
  have first := read_silent ask
  cases isIp with
  | true =>
    simp only [↓reduceIte] at made
    obtain ⟨⟨step, _, _⟩, _, made⟩ := Library.bind_ok_inv made
    cases step with
    | None | Retry => cases Library.ok_inj made; exact first
    | Emit =>
      obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain ⟨_, emit, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      exact sent_append first (bare_silent emit)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at made
    obtain ⟨⟨step, _, _⟩, _, made⟩ := Library.bind_ok_inv made
    cases step with
    | None | Retry => cases Library.ok_inj made; exact first
    | Emit =>
      obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      obtain ⟨_, emit, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      exact sent_append first (ether_silent emit)

/-- **The same for a step of UDP.** -/
theorem udpStepCalls_silent {host : fictionet_layer_udp.Udp UM P Q Rows Addr}
    (made : udpStepCalls driver udp isIp now s dev host = ok calls) : ipCallsSent calls = [] := by
  unfold udpStepCalls at made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  cases isIp with
  | true =>
    simp only [↓reduceIte] at made
    obtain ⟨_, ask, made⟩ := Library.bind_ok_inv made
    have first := read_silent ask
    obtain ⟨⟨step, _, _⟩, _, made⟩ := Library.bind_ok_inv made
    cases step with
    | None | Retry => cases Library.ok_inj made; exact first
    | Emit =>
      obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      obtain ⟨_, emit, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      exact sent_append first (bare_silent emit)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at made
    obtain ⟨_, ask, made⟩ := Library.bind_ok_inv made
    have first := header_silent ask
    obtain ⟨⟨step, _, _⟩, _, made⟩ := Library.bind_ok_inv made
    cases step with
    | None | Retry => cases Library.ok_inj made; exact first
    | Emit =>
      obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
      obtain ⟨_, emit, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      exact sent_append first (ether_silent emit)

#print axioms tcpStepCalls_silent
#print axioms udpStepCalls_silent

end StackGlue.Poll
