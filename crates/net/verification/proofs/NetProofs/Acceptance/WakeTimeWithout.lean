import NetProofs.Acceptance.WakeTime

/-! # `poll_at` and `poll_delay` over some of the layers

`wakesOf least` answers as `Net::poll_at` and `Net::poll_delay` do, from the wake `least` instead of
the first of the four layers' own. `withoutLink` leaves out Link's, and `withoutIp` IP's. That the
statement refuses calls that leave out TCP's is not shown. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- The time and the delay for the wake `wake`. -/
def answers (last : U64) (asked : fictionet_core.Time) (wake : U64) : Result (Option fictionet_core.Time × Option core.time.Duration) := do
  let raw ← fictionet_core.Time.as_millis asked
  let now := if raw < last then last else raw
  let base ← facade.effective last asked
  let at_ ← facade.poll_at base
    (if wake = core.num.U64.MAX then none else if wake < now then some now else some wake)
  match at_ with
  | none => ok (none, none)
  | some at_ => do
    let wait ← at_.micros - base.micros
    let delay ← core.time.Duration.from_micros wait
    ok (some at_, some delay)

/-- The two calls, from the wake `least`. -/
def wakesOf (least : ∀ p : PublicProfile, NetOf p → Result U64) : Wakes where
  pollAt p n asked := do
    let wake ← least p n
    let (at_, _) ← answers n.iface.core.stack.last_now asked wake
    ok at_
  pollDelay p n asked := do
    let wake ← least p n
    let (_, delay) ← answers n.iface.core.stack.last_now asked wake
    ok delay

/-- The first of two wakes. -/
def first (a b : Result U64) : Result U64 := do
  let x ← a
  let y ← b
  ok (if x < y then x else y)

def linkWake (p : PublicProfile) (n : NetOf p) : Result U64 :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake p.link.mem
    n.iface.core.stack.link

def ipWake (p : PublicProfile) (n : NetOf p) : Result U64 :=
  fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wake
    (StackEffect.Tx.ipMem p.ip) n.iface.core.stack.ip

def tcpWake (p : PublicProfile) (n : NetOf p) : Result U64 := tcpHostWake p.tcp n.sockets
def udpWake (p : PublicProfile) (n : NetOf p) : Result U64 := udpLayerWake p.udp n.sockets

def withoutLink : Wakes := wakesOf fun p n => first (ipWake p n) (first (tcpWake p n) (udpWake p n))
def withoutIp : Wakes := wakesOf fun p n => first (linkWake p n) (first (tcpWake p n) (udpWake p n))

/-- Two layers with nothing to wait for. -/
theorem first_never {a b : Result U64} (left : a = ok core.num.U64.MAX) (right : b = ok core.num.U64.MAX) :
    first a b = ok core.num.U64.MAX := by
  simp [first, left, right]

/-- When the layers left have nothing to wait for, both calls answer `None`. -/
theorem wakesOf_never {least : ∀ p : PublicProfile, NetOf p → Result U64} {p : PublicProfile} {n : NetOf p}
    (never : least p n = ok core.num.U64.MAX) (asked : fictionet_core.Time) :
    (wakesOf least).pollAt p n asked = ok none ∧ (wakesOf least).pollDelay p n asked = ok none := by
  have none_ : answers n.iface.core.stack.last_now asked core.num.U64.MAX = ok (none, none) := by
    obtain ⟨_, raw, _⟩ := Machines.as_millis_spec asked
    obtain ⟨_, base, _⟩ := effective_spec n.iface.core.stack.last_now asked
    unfold answers
    simp only [raw, base, Std.bind_ok, ↓reduceIte, facade.poll_at]
  constructor <;> simp only [wakesOf, never, none_, Std.bind_ok, Std.uncurry_apply_pair]

end NetAccept
