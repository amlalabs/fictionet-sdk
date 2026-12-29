import LinkLayer.Lemmas.Nd.Recv.PlaceFirst

/-! # The step of an accepted message after a place was given up

`PlaceGiven.learns` gives the `.nd` step, and `MessageRead` what the record of
the whole receive shows. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Only a Redirect reads the receiver's first hop. -/
theorem receives_accept_firstHop {useNonce : Bool} {rx : Receiver} {ip : IpFields} {icmp : _root_.Link.Bytes}
    {body : Body} {os : List Option'} (hop : Ip6 → Option Ip6) (role : rx.role = .host)
    (first : ∀ target dest, body = .redirect target dest → hop dest = some ip.src)
    (receives : ReceivesConfiguredFor useNonce rx ip icmp (.accept body os)) :
    ReceivesConfiguredFor useNonce { rx with firstHop := hop } ip icmp (.accept body os) := by
  cases rx
  dsimp only at role
  subst role
  obtain ⟨k, valid⟩ := receives_accept_valid rfl receives
  obtain ⟨formed, outcome⟩ := receives
  refine ⟨formed, ?_⟩
  simp only [reduceCtorEq, false_and, ↓reduceIte] at outcome ⊢
  rcases outcome with ⟨_, discard⟩ | ⟨m, ⟨_, k', kind, _, _, decoded⟩, used⟩
  · cases discard
  obtain rfl : k' = k := Option.some.inj (kind.symm.trans valid.kind_of)
  refine .inr ⟨m, ⟨formed, k', kind, ?_, fun _ => rfl, decoded⟩, used⟩
  have unbroken := valid.broken_nil
  unfold broken at unbroken ⊢
  simp only [valid.not_short, valid.body, ↓reduceIte] at unbroken ⊢
  cases body with
  | redirect target dest =>
    have other : k' ≠ .routerSolicitation := fun h => by simpa [h, bodyOf] using valid.body
    simp [other, valid.common_nil, first target dest rfl, brokenIf]
  | _ => exact unbroken

/-- A message accepted before a place is given up is accepted after it, unless
it is a Redirect of the neighbour that lost its place. -/
theorem PlaceGiven.receives {useNonce : Bool} {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {t : Nat} {m0 : Bool} {before : List _root_.Link.Calls.Ev} (given : PlaceGiven c q t m0 before q')
    {ip : IpFields} {icmp : _root_.Link.Bytes} {body : Body} {os : List Option'}
    (sender : ∀ target dest, body = .redirect target dest → ∀ claim, .evict t claim ip.src ∉ before)
    (receives : ReceivesConfiguredFor useNonce (q.nd.rx c t) ip icmp (.accept body os)) :
    ReceivesConfiguredFor useNonce (q'.nd.rx c t) ip icmp (.accept body os) := by
  have same : q'.nd.rx c t = { q.nd.rx c t with firstHop := q'.nd.firstHopRouter t } := by
    rw [given.kept]; rfl
  rw [same]
  refine receives_accept_firstHop _ rfl (fun target dest eq => ?_) receives
  subst eq
  have first := (receives_accept_redirect receives).2.2.2
  have cache := given.cache ip.src (sender target dest rfl)
  unfold _root_.Link.Calls.NdState.firstHopRouter at first ⊢
  rw [given.dest]
  cases found : q.nd.dest dest with
  | none => simp [found] at first
  | some hop =>
    simp only [found] at first ⊢
    split at first
    · cases first; rename_i alive; rw [given.routers, cache]; exact ite_eq_left alive
    · cases first

/-- The step of an accepted message in the state after a place was given up. -/
theorem PlaceGiven.learns {c : _root_.Link.Calls.Config} {s : lm.State} {q q' : _root_.Link.Calls.State}
    (inv : StateInv c s q) {m0 : Bool} {before : List _root_.Link.Calls.Ev}
    (given : PlaceGiven c q s.now.val m0 before q') {b : _root_.Link.Bytes} {f : Frame} {ip : IpFields}
    {icmp : _root_.Link.Bytes} {body : Body} {os : List Option'} {declined : Bool} {router : Option Ip6}
    (carries : _root_.Link.Calls.CarriesNd b f ip icmp) (recognized : c.station.recog.Recognizes f.dst)
    (identifies : Identifies q.nd.own (fun _ => false) ip.dst)
    (loopback : isLoopback ip.src = false) (multicast : isMulticast ip.src = false)
    (sender : ∀ target dest, body = .redirect target dest → ∀ claim, .evict s.now.val claim ip.src ∉ before)
    (receives : ReceivesConfiguredFor true (q.nd.rx c s.now.val) ip icmp (.accept body os))
    (tested : ∀ target, body = .ns target → q.nd.tentative target = false)
    (noAdvert : ∀ r s o target, body ≠ .na r s o target)
    {n : _root_.Link.Calls.NdState}
    (accepts : _root_.Link.Calls.Accepts c q'.nd s.now.val ip icmp body os n declined router)
    (enabled : n.ipv6Disabled = q.nd.ipv6Disabled) :
    _root_.Link.Calls.Step c q' (.nd b f s.now.val ip icmp (.accept body os) false declined router)
      { q' with nd := { n with missedDeadline := n.missedDeadline || m0 } } := by
  have clock : q'.arp.clock = s.now.val := (congrArg (·.clock) given.arp).trans inv.clock_eq
  refine LinkStep.nd_iff.mpr ⟨m0, {
    clock_le := clock.le, ethernet := inv.bareIp_false, carries, recognized, missed := given.missed
    receives := by
      simp only [given.ipv6Disabled, inv.ipv6_enabled, given.own, identifies, loopback, multicast, and_self,
        inv.enhancedDad_c, Bool.or_true, ↓reduceIte]
      exact given.receives sender receives
    outcome := ⟨n, accepts, by simp [enabled, given.ipv6Disabled], ?_⟩ }⟩
  rw [state_at_eq clock]
  cases body with
  | ns target =>
    have settled : q'.nd.tentative target = false := by
      rw [_root_.Link.Calls.NdState.tentative, _root_.Link.Calls.NdState.test, given.own]
      exact tested target rfl
    simp [settled]
  | na r s o target => exact (noAdvert r s o target rfl).elim
  | _ => rfl

/-- What the record `es` of a receive of `b` at `t` shows, from the state `q`. -/
structure MessageRead (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) (t : Nat) (b : _root_.Link.Bytes)
    (es : List _root_.Link.Calls.Ev) : Prop where
  below : es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b]
  above : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t
  clean : ∀ e ∈ es, IsRecvCleanEv t e
  places : PlacesForHeard (AbsentAfter c q) es

/-- A message between evictions and queued advertisements that take a new link address. -/
theorem messageRead {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {t : Nat} {m0 : Bool}
    {b : _root_.Link.Bytes} {x : Ip6} {after : Option nd.Entry}
    {before rest : List _root_.Link.Calls.Ev} {f : Frame} {ip : IpFields} {icmp : _root_.Link.Bytes}
    {body : Body} {os : List Option'} {declined : Bool} {router : Option Ip6}
    (given : PlaceGiven c q t m0 before q')
    (kind : ∀ e ∈ before ++ rest, (∃ claim v, TakesFor q.nd.cache x after claim v ∧ e = .evict t claim v) ∨
      ∃ sol mac, e = .retargetNa sol mac)
    (named : ip.src = x ∨ ∃ destination, body = .redirect x destination)
    (order : (∀ e ∈ rest, ∃ sol mac, e = .retargetNa sol mac) ∨ before = [] ∧
      (∃ destination, body = .redirect x destination) ∧ ∃ claim tail, rest = .evict t claim ip.src :: tail ∧
        ∀ e ∈ tail, ∃ sol mac, e = .retargetNa sol mac) :
    MessageRead c q t b (before ++ .nd b f t ip icmp (.accept body os) false declined router :: rest) := by
  have silent : ∀ e ∈ before ++ rest, SilentAt c t e := fun e member => by
    rcases kind e member with ⟨claim, v, _, rfl⟩ | ⟨sol, mac, rfl⟩
    · exact nd_step_silent_of_evict
    · exact nd_step_silent_of_retargetNa
  have clean : ∀ e ∈ before ++ rest, IsRecvCleanEv t e := fun e member => by
    rcases kind e member with ⟨claim, v, _, rfl⟩ | ⟨sol, mac, rfl⟩
    · rfl
    · trivial
  obtain ⟨first, last⟩ := List.forall_mem_append.mp silent
  obtain ⟨cleanFirst, cleanLast⟩ := List.forall_mem_append.mp clean
  have stay {events : List _root_.Link.Calls.Ev} (moved : ∀ e ∈ events, ∃ sol mac, e = .retargetNa sol mac) :
      ∀ e ∈ events, KeepsPlaces e := fun e member => by obtain ⟨_, _, rfl⟩ := moved e member; trivial
  have places : PlacesForHeard (AbsentAfter c q)
      (before ++ .nd b f t ip icmp (.accept body os) false declined router :: rest) := by
    rcases order with moved | ⟨rfl, ⟨destination, rfl⟩, claim, tail, rfl, moved⟩
    · rcases given.place with rfl | ⟨claim, v, rfl⟩
      · exact .inl (List.forall_mem_cons.mpr ⟨trivial, stay moved⟩)
      obtain ⟨_, _, taken, same⟩ := (kind _ List.mem_cons_self).resolve_right (by simp)
      cases same
      exact .inr ⟨[], [_, _], rest, claim, v, x, rfl, stay moved, ⟨q, .nil rfl, taken.absent⟩, taken.named,
        .before named⟩
    · obtain ⟨_, _, taken, same⟩ := (kind _ List.mem_cons_self).resolve_right (by simp)
      cases same
      exact .inr ⟨[], [_, _], tail, claim, _, x, rfl, stay moved, ⟨q, .nil rfl, taken.absent⟩, taken.named,
        .redirected rfl⟩
  exact {
    places
    below := by
      rw [List.flatMap_append, List.flatMap_cons, flatMap_silent_below first, flatMap_silent_below last]; rfl
    above := by
      rw [List.flatMap_append, List.flatMap_cons, flatMap_silent_above first, flatMap_silent_above last]; rfl
    up := by rw [List.flatMap_append, List.flatMap_cons, flatMap_silent_up first, flatMap_silent_up last]; rfl
    down := by
      rw [List.flatMap_append, List.flatMap_cons, flatMap_silent_down first, flatMap_silent_down last]; rfl
    time := List.forall_mem_append.mpr ⟨fun e h => (first e h).time_eq,
      List.forall_mem_cons.mpr ⟨.inr rfl, fun e h => (last e h).time_eq⟩⟩
    clean := List.forall_mem_append.mpr ⟨cleanFirst, List.forall_mem_cons.mpr ⟨rfl, cleanLast⟩⟩ }

end LinkLayerNdRecv
