import SshWork.Basic

/-! # Check 5: the channel table walks (RFC 4254 sections 5.1-5.4)

Every lookup in the channel table walks channels or pending opens, and
allocating a channel number (`allocate`, core's `Admission.firstFree`) tests
one candidate per entry plus one, each test walking the table. With
`held s = channels + openings`, these cost at most `2 * held s + 1` per walk
and `(2 * held s + 5) * (held s + 2)` for an allocation. The table stays
within `Config.channelLimit` on every reachable state
(`Channels.reachable_channel_bound`). -/

set_option autoImplicit false

namespace SshSpec.Counted

open Ssh SshSpec SshSpec.Channels

/-- A walk whose cells cost nothing beyond the visit. -/
theorem walk_unit {α : Type} (l : List α) : walk (fun _ : α => 1) l = 2 * l.length + 1 := by
  induction l with
  | nil => simp [walk]
  | cons x xs ih => simp only [walk, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

/-- RFC 4254 section 5: the channel a recipient number names. -/
def channelW (s : State) (id : UInt32) : Option Channel × Nat :=
  findW (fun c => (c.localId == id, 1)) s.channels

theorem channelW_value (s : State) (id : UInt32) : (channelW s id).1 = channel s id := by
  rw [channelW, findW_value]; rfl

theorem channelW_work (s : State) (id : UInt32) : (channelW s id).2 ≤ 2 * held s + 1 := by
  have := findW_work (fun c : Channel => (c.localId == id, 1)) s.channels
  rw [walk_unit] at this
  unfold channelW held
  omega

/-- Replacing one channel maps the channel list once. -/
def putChannelW (s : State) (ch : Channel) : State × Nat := (putChannel s ch, s.channels.length + 1)

theorem putChannelW_work (s : State) (ch : Channel) : (putChannelW s ch).2 ≤ held s + 1 := by
  unfold putChannelW held; omega

@[simp] theorem held_putChannelW (s : State) (ch : Channel) : held (putChannelW s ch).1 = held s :=
  held_putChannel s ch

/-- RFC 4254 sections 5.1, 5.3: the peer number is not live. -/
def peerFreeW (s : State) (peer : UInt32) : Bool × Nat :=
  let chans := anyW (fun c => (c.peer == peer && !(c.sentClose && c.receivedClose), 1)) s.channels
  let opens := anyW (fun o => (o.peer == some peer, 1)) s.openings
  (!chans.1 && !opens.1, chans.2 + opens.2)

theorem peerFreeW_value (s : State) (peer : UInt32) : (peerFreeW s peer).1 = peerFree s peer := by
  simp only [peerFreeW, anyW_value, peerFree]

theorem peerFreeW_work (s : State) (peer : UInt32) : (peerFreeW s peer).2 ≤ 2 * held s + 2 := by
  have h1 := anyW_work (fun c : Channel => (c.peer == peer && !(c.sentClose && c.receivedClose), 1))
    s.channels
  have h2 := anyW_work (fun o : Opening => (o.peer == some peer, 1)) s.openings
  rw [walk_unit] at h1 h2
  simp only [peerFreeW, held]
  omega

/-- RFC 4254 section 6.3: the session with an unspent X11 grant. -/
def x11GrantW (s : State) (localSession : Bool) : Option Channel × Nat :=
  findW (fun ch => (ch.kind == .session && ch.localSession == localSession &&
    !ch.closing && !ch.receivedClose && ch.x11.isSome &&
      !(ch.x11 == some true && ch.x11Used), 1)) s.channels

theorem x11GrantW_value (s : State) (localSession : Bool) :
    (x11GrantW s localSession).1 = x11Grant s localSession := by
  rw [x11GrantW, findW_value]; rfl

theorem x11GrantW_work (s : State) (localSession : Bool) :
    (x11GrantW s localSession).2 ≤ 2 * held s + 1 := by
  have := findW_work (fun ch : Channel => (ch.kind == .session && ch.localSession == localSession &&
    !ch.closing && !ch.receivedClose && ch.x11.isSome &&
      !(ch.x11 == some true && ch.x11Used), 1)) s.channels
  rw [walk_unit] at this
  unfold x11GrantW held
  omega

/-- RFC 4254 section 5.1: whether a candidate number is held. -/
def channelTakenW (s : State) (n : Nat) : Bool × Nat :=
  let chans := anyW (fun c => (c.localId.toNat == n, 1)) s.channels
  let opens := anyW (fun o => (o.localId.toNat == n, 1)) s.openings
  (!decide (n < 2 ^ 32) || chans.1 || opens.1, chans.2 + opens.2 + 1)

theorem channelTakenW_value (s : State) (n : Nat) : (channelTakenW s n).1 = channelTaken s n := by
  simp only [channelTakenW, anyW_value, channelTaken]

theorem channelTakenW_work (s : State) (n : Nat) : (channelTakenW s n).2 ≤ 2 * held s + 3 := by
  have h1 := anyW_work (fun c : Channel => (c.localId.toNat == n, 1)) s.channels
  have h2 := anyW_work (fun o : Opening => (o.localId.toNat == n, 1)) s.openings
  rw [walk_unit] at h1 h2
  simp only [channelTakenW, held]
  omega

/-- RFC 4254 sections 5.1, 5.3: allocation tests the candidates
`0 .. held s` in order (`Admission.firstFree`); building the candidate
range is one per candidate. -/
def allocateW (s : State) : Option UInt32 × Nat :=
  let search := findW (fun k => let t := channelTakenW s k; (!t.1, t.2))
    (List.range (s.channels.length + s.openings.length + 1))
  (search.1.map UInt32.ofNat, search.2 + (s.channels.length + s.openings.length + 2))

theorem allocateW_value (s : State) : (allocateW s).1 = allocate s := by
  simp only [allocateW, findW_value, channelTakenW_value, allocate, Admission.firstFree]

theorem allocateW_work (s : State) : (allocateW s).2 ≤ (2 * held s + 5) * (held s + 2) := by
  have walked := findW_work (fun k => let t := channelTakenW s k; (!t.1, t.2))
    (List.range (s.channels.length + s.openings.length + 1))
  have each := walk_le (fun k => (let t := channelTakenW s k; (!t.1, t.2)).2)
    (List.range (s.channels.length + s.openings.length + 1)) (2 * held s + 3)
    (fun k _ => channelTakenW_work s k)
  rw [List.length_range] at each
  have shape : held s = s.channels.length + s.openings.length := rfl
  have expand : (2 * held s + 3 + 1) * (s.channels.length + s.openings.length + 1) +
      (s.channels.length + s.openings.length + 3) ≤ (2 * held s + 5) * (held s + 2) := by
    rw [← shape]; grind
  have unfolded : (allocateW s).2 = (findW (fun k => let t := channelTakenW s k; (!t.1, t.2))
      (List.range (s.channels.length + s.openings.length + 1))).2 +
      (s.channels.length + s.openings.length + 2) := rfl
  omega

/-- RFC 4254 sections 6.3.2, 7.2: an incoming X11 open needs a grant; a
forwarded-tcpip open needs a requested remote forward for its port. -/
def incomingOpenAllowedW (s : State) : ChanType → Bool × Nat
  | .x11 .. => let g := x11GrantW s true; (g.1.isSome, g.2)
  | .forwardedTcpip _ p _ _ => anyW (fun f => (f.port == p, 1)) s.remoteForwards
  | _ => (true, 1)

theorem incomingOpenAllowedW_value (s : State) (kind : ChanType) :
    (incomingOpenAllowedW s kind).1 = incomingOpenAllowed s kind := by
  cases kind <;> simp [incomingOpenAllowedW, incomingOpenAllowed, x11GrantW_value, anyW_value]

theorem incomingOpenAllowedW_work (s : State) (kind : ChanType) :
    (incomingOpenAllowedW s kind).2 ≤ 2 * held s + 2 * s.remoteForwards.length + 1 := by
  cases kind with
  | x11 =>
    have := x11GrantW_work s true
    simp only [incomingOpenAllowedW]; omega
  | forwardedTcpip a p b q =>
    have := anyW_work (fun f : Forward => (f.port == p, 1)) s.remoteForwards
    rw [walk_unit] at this
    simp only [incomingOpenAllowedW]; omega
  | _ => simp only [incomingOpenAllowedW]; omega

/-- RFC 4254 section 7.1: the address scope of a bind address, by
comparison with the six fixed names in order. -/
def bindScopeW (a : Bytes) : Ssh.BindScope × Nat :=
  let e1 := bytesEqW a []
  if e1.1 then (.allFamilies, e1.2) else
  let e2 := bytesEqW a (nm "0.0.0.0")
  if e2.1 then (.allIpv4, e1.2 + e2.2) else
  let e3 := bytesEqW a (nm "::")
  if e3.1 then (.allIpv6, e1.2 + e2.2 + e3.2) else
  let e4 := bytesEqW a (nm "localhost")
  if e4.1 then (.loopbackFamilies, e1.2 + e2.2 + e3.2 + e4.2) else
  let e5 := bytesEqW a (nm "127.0.0.1")
  if e5.1 then (.loopbackIpv4, e1.2 + e2.2 + e3.2 + e4.2 + e5.2) else
  let e6 := bytesEqW a (nm "::1")
  if e6.1 then (.loopbackIpv6, e1.2 + e2.2 + e3.2 + e4.2 + e5.2 + e6.2)
  else (.host a, e1.2 + e2.2 + e3.2 + e4.2 + e5.2 + e6.2)

theorem bindScopeW_value (a : Bytes) : (bindScopeW a).1 = Ssh.bindScope a := by
  simp only [bindScopeW, bytesEqW_value, Ssh.bindScope]
  by_cases h1 : a = [] <;> simp only [h1, decide_true, decide_false, ite_true, ite_false,
    Bool.false_eq_true]
  by_cases h2 : a = nm "0.0.0.0" <;> simp only [h2, decide_true, decide_false, ite_true, ite_false,
    Bool.false_eq_true]
  by_cases h3 : a = nm "::" <;> simp only [h3, decide_true, decide_false, ite_true, ite_false,
    Bool.false_eq_true]
  by_cases h4 : a = nm "localhost" <;> simp only [h4, decide_true, decide_false, ite_true, ite_false,
    Bool.false_eq_true]
  by_cases h5 : a = nm "127.0.0.1" <;> simp only [h5, decide_true, decide_false, ite_true, ite_false,
    Bool.false_eq_true]
  by_cases h6 : a = nm "::1" <;> simp only [h6, decide_true, decide_false, ite_true, ite_false,
    Bool.false_eq_true]

/-- At most the six fixed names' lengths plus one each: a constant. -/
theorem bindScopeW_work (a : Bytes) : (bindScopeW a).2 ≤ 36 := by
  have l1 := bytesEqW_le_right a []
  have l2 := bytesEqW_le_right a (nm "0.0.0.0")
  have l3 := bytesEqW_le_right a (nm "::")
  have l4 := bytesEqW_le_right a (nm "localhost")
  have l5 := bytesEqW_le_right a (nm "127.0.0.1")
  have l6 := bytesEqW_le_right a (nm "::1")
  have n2 : (nm "0.0.0.0").length = 7 := rfl
  have n3 : (nm "::").length = 2 := rfl
  have n4 : (nm "localhost").length = 9 := rfl
  have n5 : (nm "127.0.0.1").length = 9 := rfl
  have n6 : (nm "::1").length = 3 := rfl
  simp only [List.length_nil] at l1
  simp only [bindScopeW]
  repeat' split
  all_goals omega

/-- RFC 4254 sections 6.3.2, 7.2: an outgoing forwarded-tcpip open needs a
granted local listener; each listener is a port comparison, its scope and
one `listenerMatches` policy call. -/
def outgoingOpenAllowedW (c : Config) (s : State) : ChanType → Bool × Nat
  | .forwardedTcpip addr port _ _ =>
      anyW (fun f => let b := bindScopeW f.address
        (f.port == port && c.listenerMatches b.1 addr, b.2 + 2)) s.localForwards
  | .x11 .. => let g := x11GrantW s false; (g.1.isSome, g.2)
  | .session | .directTcpip .. => (true, 1)
  | .other .. => (false, 1)

theorem outgoingOpenAllowedW_value (c : Config) (s : State) (kind : ChanType) :
    (outgoingOpenAllowedW c s kind).1 = outgoingOpenAllowed c s kind := by
  cases kind <;> simp [outgoingOpenAllowedW, outgoingOpenAllowed, x11GrantW_value, anyW_value,
    bindScopeW_value]

theorem outgoingOpenAllowedW_work (c : Config) (s : State) (kind : ChanType) :
    (outgoingOpenAllowedW c s kind).2 ≤ 2 * held s + 39 * s.localForwards.length + 1 := by
  cases kind with
  | forwardedTcpip a p b q =>
    have := Nat.le_trans (anyW_work (fun f : Forward => let b := bindScopeW f.address
        (f.port == p && c.listenerMatches b.1 a, b.2 + 2)) s.localForwards)
      (walk_le _ s.localForwards 38
        (fun f _ => by have := bindScopeW_work f.address; simp only; omega))
    refine Nat.le_trans this ?_
    omega
  | x11 =>
    have := x11GrantW_work s false
    simp only [outgoingOpenAllowedW]; omega
  | _ => simp only [outgoingOpenAllowedW]; omega

#print axioms allocateW_value
#print axioms allocateW_work

end SshSpec.Counted
