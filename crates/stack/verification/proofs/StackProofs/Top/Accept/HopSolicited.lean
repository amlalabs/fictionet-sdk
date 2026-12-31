import StackProofs.Acceptance.LinkRules
import StackProofs.Acceptance.Wire

/-! # An IPv6 hop that Link counts as solicited was asked for in a frame that Link made

Link's rules count a Neighbor Solicitation (`sent`) in the step that makes its frame, or in the step in which the device
refuses it for good. The stack never tells Link of such a refusal, so for each solicitation that Link counts there is a frame
among those Link made (`solicits_made`), and that frame asks for the neighbor (`SolicitationFor.asksFor`). The rules let a
solicitation have extension headers; the code writes none (`PlainSolicits`). A neighbor that Link looks up and never asked for is
still owed its first solicitation (`asks_first`). -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackAccept

open _root_.Link.Nd (Ip6 IpFields ip6At)
open _root_.Link.Calls (Config NdState State Ev Accepts EvictClaim Up pushOwedUp slla tlla)
open _root_.Link.Nd.Host (Entry nudStep nsLearn naUpdate raLearn redirectLearn)

/-- The octets are those of an Ethernet frame with a Neighbor Solicitation (RFC 4861 4.3) for `hop`, right after the IPv6
header. -/
def SolicitationFor (wire hop : _root_.Link.Bytes) : Prop :=
  (wire.drop 12).take 2 = [0x86, 0xDD] ∧ (wire.drop 20).take 1 = [58] ∧ (wire.drop 54).take 1 = [135] ∧
    (wire.drop 62).take 16 = hop

/-- No solicitation on the record has an extension header. -/
def PlainSolicits (log : List LinkEvent) : Prop :=
  ∀ t target act opts ip icmp r w, .rule (.ns t target act opts ip icmp r w) ∈ log →
    ip.extensionHeaders = [] ∧ ip.securityOverhead = 0

/-- A lookup ends in failure only at the timer after the third solicitation. -/
theorem fails_after {en : Option Entry} {ev : _root_.Link.Nd.Host.Event}
    (fails : (nudStep en ev).2.contains .addressUnreachable = true) : ∃ k, ev = .retransTimeout k ∧ 3 ≤ k := by
  unfold nudStep at fails
  grind [_root_.Link.Nd.Host.maxMulticastSolicit]

/-- A chain that adds no octet is the message alone. -/
private theorem chain_plain {layer : _root_.Link.Nd.Ipv6Layer} {packet icmp payload : _root_.Link.Bytes} {kind : Nat}
    {route : Option Ip6} (chain : _root_.Link.Nd.ExtensionChain layer packet icmp true true kind payload [] 0 route) :
    kind = 58 ∧ payload = icmp := by
  generalize none_ : ([] : _root_.Link.Bytes) = headers at chain
  generalize zero : 0 = extra at chain
  have long {h rest : _root_.Link.Bytes} (none_ : [] = h ++ rest) (some_ : 0 < h.length) : False := by
    rw [(List.append_eq_nil_iff.mp none_.symm).1] at some_; cases some_
  cases chain with
  | upper => exact ⟨rfl, rfl⟩
  | options _ _ _ _ _ _ _ _ _ size => exact (long none_ (by omega)).elim
  | routing _ _ _ _ _ _ _ size => exact (long none_ (by omega)).elim
  | authentication _ _ _ _ _ _ _ least => exact (long none_ (by omega)).elim
  | esp _ _ _ _ _ _ _ _ _ size => omega

private theorem octet_at {wire : _root_.Link.Bytes} {i k : Nat} (is : _root_.Link.byteAt wire i = k) (some_ : i < wire.length)
    (small : k < 256) : (wire.drop i).take 1 = [UInt8.ofNat k] := by
  subst is
  simp [_root_.Link.byteAt, List.take_one, List.getElem?_eq_getElem some_]

private theorem target_at {icmp : _root_.Link.Bytes} {target : Ip6} (is : ip6At icmp 8 = target) (long : 24 ≤ icmp.length) :
    (icmp.drop 8).take 16 = target.toList := by
  subst is
  refine List.ext_getElem (by simp; omega) fun i inside _ => ?_
  have : i < 16 := by simp at inside; omega
  simp [ip6At, List.getElem?_eq_getElem (show 8 + i < icmp.length by omega)]

/-- The frame of a plain solicitation has the neighbor after 14 octets of Ethernet header, 40 of IPv6 header and 8 of ICMP. -/
theorem solicitation_octets {mtu : Nat} {s : _root_.Link.Nd.Sender} {target : Ip6} {opts : List _root_.Link.Nd.RawOption}
    {ip : IpFields} {icmp wire : _root_.Link.Bytes} {r : _root_.Link.Eth.Request}
    (encodes : _root_.Link.Nd.EncodesInEthernetUpTo mtu s .none (.ns target) opts ip icmp r wire)
    (plain : ip.extensionHeaders = [] ∧ ip.securityOverhead = 0) : SolicitationFor wire target.toList := by
  obtain ⟨⟨-, -, -, long, type, -, body, -⟩, -, ⟨-, untagged, -⟩, ⟨-, -, -, -, -, pad, -, rfl⟩, packet, is,
    ⟨header, payload, _, rfl, size, -, -, -, -, -, chain, -⟩, -⟩ := encodes
  rw [plain.1, plain.2] at chain
  obtain ⟨next, rfl⟩ := chain_plain chain
  have long : 24 ≤ payload.length := long
  have ends : (r.dst.toList ++ r.src.toList).length = 12 := by simp
  have header14 : _root_.Link.Eth.header r = (r.dst.toList ++ r.src.toList) ++ [0x86, 0xDD] := by
    unfold _root_.Link.Eth.header; rw [untagged, is, List.append_nil]
    exact congrArg _ (show _root_.Link.u16 _root_.Link.Eth.etherTypeIPv6 = [0x86, 0xDD] by decide)
  rw [header14, is]
  generalize r.dst.toList ++ r.src.toList = ends_ at ends
  have next := octet_at next (by omega) (by decide)
  have type : payload.take 1 = [135] := octet_at (k := 135) type (by omega) (by decide)
  have named := target_at (target := target) (by injection body) long
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [_root_.Link.Eth.Client.data, List.drop_append, List.take_append, ends, size,
      show 1 - payload.length = 0 by omega,
      show 16 - (payload.length - 8) = 0 by omega, next, type, named]

section Count

variable {n n' : NdState} {c : Config} {a : Ip6}

/-- How many solicitations for the neighbor went, in this lookup or at all. -/
def solicits (n : NdState) (a : Ip6) : Nat := max (n.sent a) (n.nsTimes a).length

/-- The entry is that of a neighbor that is looked up. -/
def LooksUp (e : Option Entry) : Prop := ∃ en, e = some en ∧ en.reach = .incomplete

/-- While the neighbor is looked up, a solicitation for it is owed or one went in this lookup. -/
def AsksFirst (n : NdState) (a : Ip6) : Prop := LooksUp (n.cache a) → (a, .multicastNs) ∈ n.owedNs ∨ n.sent a ≠ 0

/-- From `n` to `n'` no neighbor gets a higher count of solicitations, none a lookup that failed, none a lookup that asks for
nothing, and none is one that IP must be told did not answer. -/
structure NoNewLookup (n n' : NdState) : Prop where
  count {a : Ip6} : solicits n' a ≤ solicits n a
  cools {a : Ip6} {til : Nat} : n'.failedUntil a = some til → n.failedUntil a = some til
  asks {a : Ip6} : AsksFirst n a → AsksFirst n' a
  silent {a : Ip6} : .unreachable a.toList true ∈ n'.owedUp → .unreachable a.toList true ∈ n.owedUp

/-- More that Link owes IP, with no word of a neighbor that did not answer. -/
private theorem push_silent {cap : Option Nat} {owed more : List Up} {a : Ip6} (quiet : .unreachable a.toList true ∉ more)
    (is : .unreachable a.toList true ∈ pushOwedUp cap owed more) : .unreachable a.toList true ∈ owed := by
  unfold pushOwedUp at is
  split at is
  · exact is
  · exact (List.mem_append.mp is).resolve_right quiet

private theorem act_silent {b acts cap} (alive : acts.contains .addressUnreachable = false) :
    .unreachable a.toList true ∈ (n.act b acts cap).owedUp → .unreachable a.toList true ∈ n.owedUp :=
  push_silent (by rw [alive]; exact List.not_mem_nil)

theorem NoNewLookup.of_same (sent : n'.sent = n.sent) (failed : n'.failedUntil = n.failedUntil)
    (times : n'.nsTimes = n.nsTimes) (cache : n'.cache = n.cache) (owed : n'.owedNs = n.owedNs)
    (up : ∀ a : Ip6, .unreachable a.toList true ∈ n'.owedUp → .unreachable a.toList true ∈ n.owedUp  := by exact fun _ => id) :
    NoNewLookup n n' := by
  refine ⟨?_, fun is => failed ▸ is, ?_, up _⟩ <;> simp only [solicits, AsksFirst, sent, times, cache, owed]
  · exact le_rfl
  · exact id

theorem NoNewLookup.tell {cap d} (quiet : NoNewLookup n n') : NoNewLookup n (n'.tell cap d) := by
  unfold NdState.tell; split <;> exact { quiet with silent := fun is => quiet.silent (by simpa using is) }

/-- What an entry's change asks for takes nothing away. -/
private theorem NoNewLookup.act {b acts cap} (quiet : NoNewLookup n n') (alive : acts.contains .addressUnreachable = false) :
    NoNewLookup n (n'.act b acts cap) :=
  ⟨quiet.count, quiet.cools, fun asks looks => (quiet.asks asks looks).imp_left (List.mem_append_left _),
    fun is => quiet.silent (act_silent alive is)⟩

section Learned

/-! No message and no timer starts a lookup: a neighbor is looked up after it only when it was before. -/

local macro "starts_none" e:ident rule:ident : tactic =>
  `(tactic| (rcases $e:ident with _ | ⟨_ | _ | _ | _ | _, _, _⟩ <;> simp_all [LooksUp, $rule:ident] <;> grind))

variable {b d : Ip6} {r s o : Bool} {mac : Option _root_.Link.Eth.Mac} {e : Option Entry}

private theorem ns_starts : LooksUp (nsLearn b mac e) → LooksUp e := by cases mac <;> starts_none e nsLearn
private theorem na_starts : LooksUp (naUpdate r s o mac e).1 → LooksUp e := by starts_none e naUpdate
private theorem ra_starts : LooksUp (raLearn mac e) → LooksUp e := by cases mac <;> starts_none e raLearn
private theorem redirect_starts : LooksUp (redirectLearn b d mac e) → LooksUp e := by
  cases mac <;> starts_none e redirectLearn
private theorem nud_starts {ev} (timer : e = none → ∀ router, ev ≠ .send router) : LooksUp (nudStep e ev).1 → LooksUp e := by
  cases ev <;> starts_none e nudStep

/-- An advertisement never says that the neighbor did not answer. -/
private theorem na_alive : (naUpdate r s o mac e).2.contains .addressUnreachable = false := by
  rcases e with _ | ⟨_ | _ | _ | _ | _, _, _⟩ <;> cases mac <;> simp only [naUpdate] <;> grind

/-- A send and a confirmation never say that the neighbor did not answer. -/
private theorem calm_alive {ev} (calm : ev = .upperConfirm ∨ ∃ router, ev = .send router) :
    (nudStep e ev).2.contains .addressUnreachable = false := by
  rcases e with _ | ⟨_ | _ | _ | _ | _, _, _⟩ <;> rcases calm with rfl | ⟨_, rfl⟩ <;> rfl

end Learned

/-- An entry that changes counts from none. -/
private theorem entry_count {t b e confirmed} : solicits (n.setEntry t b e confirmed) a ≤ solicits n a := by
  unfold solicits NdState.setEntry; dsimp only; split <;> omega

theorem NoNewLookup.of_entry {t b e confirmed} (none_ : LooksUp e → LooksUp (n.cache b)) :
    NoNewLookup n (n.setEntry t b e confirmed) := by
  refine ⟨entry_count, id, fun {a} asks looks => ?_, id⟩
  by_cases is : a = b
  · subst is
    replace looks : LooksUp e := by simpa [NdState.setEntry] using looks
    obtain ⟨en, found, waits⟩ := looks
    obtain ⟨_, was, waited⟩ := none_ ⟨en, found, waits⟩
    exact (asks ⟨_, was, waited⟩).imp (List.mem_filter.mpr ⟨·, by simp [found, waits]⟩)
      (by simp [NdState.setEntry, was, waited, found, waits])
  · exact (asks (by simpa [NdState.setEntry, is] using looks)).imp (List.mem_filter.mpr ⟨·, by simp [is]⟩)
      (by simp [NdState.setEntry, is])

private theorem quiet_seen {t b e confirmed} (none_ : LooksUp e → LooksUp (n.cache b)) :
    NoNewLookup n (n.setObservedEntry t b e confirmed) :=
  { NoNewLookup.of_entry (t := t) (confirmed := confirmed) none_ with
    cools := fun is => by unfold NdState.setObservedEntry at is; grind }

private theorem quiet_observe {t b e declined} (none_ : LooksUp e → LooksUp (n.cache b)) :
    NoNewLookup n (n.observe t b e declined) := by
  cases declined
  · exact quiet_seen none_
  · exact .of_same rfl rfl rfl rfl rfl

private theorem quiet_changed {cap d m} (changed : m.RoutersChanged cap d n') (quiet : NoNewLookup n m) : NoNewLookup n n' := by
  obtain ⟨-, rfl⟩ := changed; split <;> [exact quiet; exact quiet.tell]

private theorem quiet_ends {b v} (ends_ : n.Ends c b v n') : NoNewLookup n n' := by
  obtain ⟨_, _, -, rfl⟩ := ends_
  refine ⟨le_rfl, fun is => by dsimp only at is; split at is <;> [cases is; exact is], fun asks looks => ?_,
    push_silent (by simp)⟩
  dsimp only at looks ⊢
  split at looks
  · obtain ⟨_, no, -⟩ := looks; cases no
  · next on => simpa [on] using asks looks

/-- A message of Neighbor Discovery that the host acts on. -/
theorem NoNewLookup.of_accepts {t ip icmp body os declined selected}
    (accepts : Accepts c n t ip icmp body os n' declined selected) : NoNewLookup n n' := by
  unfold Accepts at accepts
  cases body with
  | ns target =>
    have quiet := quiet_observe (n := n) (t := t) (b := ip.src) (e := nsLearn ip.src (slla os) (n.cache ip.src))
      (declined := declined) ns_starts
    dsimp only [NdState.WithObservation] at accepts
    repeat' split at accepts
    all_goals first
      | exact accepts.elim
      | exact quiet_ends accepts
      | (have ended := quiet_ends accepts; exact { ended with })
      | (subst accepts; exact .of_same rfl rfl rfl rfl rfl)
      | (obtain ⟨-, rfl⟩ := accepts; exact { quiet with })
  | na router solicited override target =>
    have quiet := quiet_seen (n := n) (t := t) (b := target)
      (e := (naUpdate router solicited override (tlla os) (n.cache target)).1)
      (confirmed := solicited && (naUpdate router solicited override (tlla os) (n.cache target)).1.any (·.reach == .reachable))
      na_starts
    dsimp only at accepts
    repeat' split at accepts
    all_goals first
      | exact accepts.elim
      | exact quiet_ends accepts
      | (subst accepts; first | exact .of_same rfl rfl rfl rfl rfl | exact quiet.act na_alive)
      | exact quiet_changed accepts { quiet.act na_alive with }
  | ra =>
    have quiet := quiet_observe (n := n) (t := t) (b := ip.src)
      (e := raLearn (slla os) (n.cache ip.src)) (declined := declined) ra_starts
    obtain ⟨_, _, -, -, -, ⟨-, -, -, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := accepts <;>
      split <;> first | exact .tell { quiet with } | exact { quiet with }
  | redirect target destination =>
    obtain ⟨-, rfl⟩ := accepts
    have quiet := quiet_observe (n := n) (t := t) (b := target) (e := redirectLearn target destination (tlla os) (n.cache target))
      (declined := declined) redirect_starts
    exact { quiet with }
  | rs =>
    dsimp only at accepts
    split at accepts
    · exact accepts.elim
    · subst accepts; exact .of_same rfl rfl rfl rfl rfl

/-- The timer of a neighbor starts no lookup. -/
private theorem nud_quiet {t b ev router} (timer : ∀ router, ev ≠ .send router) :
    solicits (n.afterNud c t b ev router) a ≤ solicits n a ∧ (AsksFirst n a → AsksFirst (n.afterNud c t b ev router) a) := by
  have applied : solicits (n.applyNud c.resolutionOwedUp t b ev) a ≤ solicits n a ∧
      (AsksFirst n a → AsksFirst (n.applyNud c.resolutionOwedUp t b ev) a) := by
    have quiet := NoNewLookup.of_entry (n := n) (t := t) (b := b) (e := (nudStep (n.cache b) ev).1)
      (confirmed := false) (nud_starts fun _ => timer)
    have acts (asks : AsksFirst n a) looks := (quiet.asks asks looks).imp_left
      (List.mem_append_left (((nudStep (n.cache b) ev).2.filter fun x => x == .multicastNs || x == .unicastNs).map (b, ·)))
    unfold NdState.applyNud
    dsimp only
    split
    · exact ⟨le_rfl, id⟩
    · cases ev <;> split <;> exact ⟨quiet.count, acts⟩
  have passed : solicits (n.passedNud c t b ev) a ≤ solicits n a ∧
      (AsksFirst n a → AsksFirst (n.passedNud c t b ev) a) := by
    unfold NdState.passedNud; dsimp only; split <;> exact applied
  have told := NoNewLookup.tell (cap := c.maxOwedUp) (d := router)
    (.of_same (n := n.passedNud c t b ev) rfl rfl rfl rfl rfl)
  unfold NdState.afterNud
  dsimp only
  split
  · exact ⟨told.count.trans passed.1, told.asks ∘ passed.2⟩
  · exact passed

/-- Only a solicitation that went, the timer of a neighbor and a refusal of the device give a neighbor a count or a failure. -/
theorem NoNewLookup.of_step {q q' : State} {e : Ev} (step : _root_.Link.Calls.Step c q e q')
    (ns : ∀ t a act opts ip icmp r w, e ≠ .ns t a act opts ip icmp r w) (nud : ∀ t a ev router, e ≠ .nud t a ev router)
    (told : ∀ why dropped, e ≠ .deviceRefusedOwn why dropped) : NoNewLookup q.nd q'.nd := by
  have gone t b : NoNewLookup q.nd (q.nd.setEntry t b none false) := .of_entry nofun
  cases e with
  | ns => exact absurd rfl (ns _ _ _ _ _ _ _ _)
  | nud => exact absurd rfl (nud _ _ _ _)
  | deviceRefusedOwn => exact absurd rfl (told _ _)
  | nd b f t ip icmp out disables declined router =>
    obtain ⟨-, -, -, -, -, _, -, step⟩ := step
    cases out with
    | accept => obtain ⟨_, accepts, -, rfl⟩ := step; exact { of_accepts accepts with }
    | _ => refine .of_same ?_ ?_ ?_ ?_ ?_ ?_ <;> grind [State.at]
  | dadEnd => obtain ⟨-, _, -, -, _, _, ends_, -, rfl⟩ := step; exact { quiet_ends ends_ with }
  | nsEnds t target =>
    obtain ⟨-, -, -, -, -, -, _, -, _, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · exact { gone t target with silent := fun is => (List.mem_append.mp is).resolve_right (by simp) }
    · exact { gone t target with }
  | resolve t a =>
    obtain ⟨-, -, -, -, -, -, -, -, -, _, -, rfl⟩ := step
    refine ⟨entry_count (t := t) (confirmed := false), id, fun {b} asks looks => ?_,
      fun is => act_silent (n := q.nd) (b := a) (acts := [.multicastNs]) (cap := none) rfl is⟩
    by_cases is : b = a
    · exact .inl (List.mem_append_right _ (by simp [is, nudStep]))
    · exact (asks (by simpa [NdState.act, NdState.setEntry, is] using looks)).imp
        (fun owed => List.mem_append_left _ (List.mem_filter.mpr ⟨owed, by simp [is]⟩))
        (by simp [NdState.act, NdState.setEntry, is])
  | send6 t f hop =>
    obtain ⟨-, -, -, -, -, -, -, -, _, -, step⟩ := step
    dsimp only at step
    split at step
    · subst step; split <;> exact .of_same rfl rfl rfl rfl rfl
    · obtain ⟨en, _, known, -, -, -, rfl⟩ := step
      have quiet := NoNewLookup.of_entry (n := q.nd) (t := t) (b := hop) (confirmed := false)
        (e := (nudStep (some en) (.send en.isRouter)).1) (by rw [known]; exact nud_starts nofun)
      split <;> exact ⟨quiet.count, id, fun asks looks => (quiet.asks asks looks).imp_left (List.mem_append_left _),
        fun is => act_silent (n := q.nd) (b := hop) (calm_alive (.inr ⟨_, rfl⟩)) is⟩
  | collect t a =>
    obtain ⟨-, -, _, _, -, -, -, rfl⟩ := step
    exact { gone t a with }
  | evict t claim a =>
    obtain ⟨-, -, -, -, _, -, step⟩ := step
    have freed {til b} (is : (if b = a then none else q.nd.failedUntil b) = some til) : q.nd.failedUntil b = some til := by grind
    cases claim <;> dsimp only [EvictClaim.Removes] at step
    case' peer | send => rcases step with step | step
    case' router => rcases step with step | step | step
    all_goals first
      | (obtain ⟨-, -, rfl⟩ := step; exact ⟨le_rfl, freed, id, id⟩)
      | (obtain ⟨_, -, -, rfl⟩ := step; exact { gone t a with })
      | (obtain ⟨_, -, -, -, rfl⟩ := step
         exact { gone t a with silent := fun is => (List.mem_append.mp is).resolve_right (by simp) })
      | (obtain ⟨_, -, -, -, -, rfl⟩ := step; exact { gone t a with })
  | confirm t cf =>
    obtain ⟨-, _, -, ⟨a, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · have quiet := quiet_seen (n := q.nd) (t := t) (b := a) (e := (nudStep (q.nd.cache a) .upperConfirm).1)
        (confirmed := (nudStep (q.nd.cache a) .upperConfirm).1.any (·.reach == .reachable)) (nud_starts nofun)
      exact { quiet.act (b := a) (acts := (nudStep (q.nd.cache a) .upperConfirm).2) (cap := none)
        (calm_alive (.inl rfl)) with }
    · exact .of_same rfl rfl rfl rfl rfl
  | collectRouter =>
    obtain ⟨-, -, _, -, _, changed, rfl⟩ := step
    have quiet := quiet_changed changed (.of_same (n := q.nd) rfl rfl rfl rfl rfl)
    exact { quiet with }
  | routerExpires =>
    obtain ⟨-, _, -, -, _, -, _, changed, rfl⟩ := step
    have quiet := quiet_changed changed (.of_same (n := q.nd) rfl rfl rfl rfl rfl)
    exact { quiet with }
  | age => obtain ⟨-, -, _, -, rfl⟩ := step; exact .of_same rfl rfl rfl rfl rfl fun _ is => push_silent (by simp) is
  | request =>
    obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step
    · exact .of_same rfl rfl rfl rfl rfl
    · exact .of_same rfl rfl rfl rfl rfl fun _ is => push_silent (by simp) is
  | up =>
    obtain ⟨post, owed, step⟩ := step
    have less {u : Up} (is : u ∈ post) : u ∈ q.nd.owedUp := owed ▸ .tail _ is
    split at step
    · obtain ⟨-, rfl⟩ := step
      dsimp only
      split
      · exact .of_same rfl rfl rfl rfl rfl fun _ => less
      · exact .tell (.of_same rfl rfl rfl rfl rfl fun _ => less)
    · obtain ⟨-, rfl⟩ := step; exact .of_same rfl rfl rfl rfl rfl fun _ => less
  | _ =>
    refine .of_same ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [_root_.Link.Calls.Step, State.at] at step; grind [NdState.setTest, NdState.withDeferral])

/-- What gives a neighbor a higher count: the event is a solicitation for it, and counts for one. -/
theorem step_solicits {q q' : State} {e : Ev} (step : _root_.Link.Calls.Step c q e q')
    (told : ∀ why dropped, e ≠ .deviceRefusedOwn why dropped) :
    solicits q'.nd a ≤ solicits q.nd a ∨ solicits q'.nd a ≤ solicits q.nd a + 1 ∧ c.bareIp = false ∧
      ∃ t act opts ip icmp r w, e = .ns t a act opts ip icmp r w ∧
        _root_.Link.Nd.EncodesInEthernetUpTo c.deviceMtu (q.nd.solicitationSender c) .none (.ns a) opts ip icmp r w := by
  cases e with
  | ns t target act opts ip icmp r w =>
    obtain ⟨-, ether, -, -, -, -, encodes, _, -, rfl⟩ := step
    by_cases is : a = target
    · subst is; exact .inr ⟨by simp [solicits], ether, _, _, _, _, _, _, _, rfl, encodes⟩
    · left; simp [solicits, is]
  | nud =>
    obtain ⟨-, when_, -, _, -, -, rfl⟩ := step
    exact .inl (nud_quiet (by rintro router rfl; simp at when_)).1
  | _ => exact .inl (NoNewLookup.of_step step nofun nofun told).count

theorem step_asks_first {q q' : State} {e : Ev} (step : _root_.Link.Calls.Step c q e q')
    (told : ∀ why dropped, e ≠ .deviceRefusedOwn why dropped) (asks : AsksFirst q.nd a) : AsksFirst q'.nd a := by
  cases e with
  | ns t target =>
    obtain ⟨-, -, -, -, -, -, -, _, -, rfl⟩ := step
    intro looks
    by_cases is : a = target
    · exact .inr (by simp [is])
    · exact (asks looks).imp (List.mem_erase_of_ne (by simp [is])).mpr (by simp [is])
  | nud =>
    obtain ⟨-, when_, -, _, -, -, rfl⟩ := step
    exact (nud_quiet (by rintro router rfl; simp at when_)).2 asks
  | _ => exact (NoNewLookup.of_step step nofun nofun told).asks asks

end Count

/-- **A neighbor that Link looks up** is owed a solicitation, or one went in this lookup. -/
theorem asks_first {c : Config} {log : List LinkEvent} {x : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log x)
    (told : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ log) {a : Ip6} : AsksFirst x.state.nd a := by
  induction runs with
  | nil first => cases first; exact fun looks => nomatch (looks : LooksUp none)
  | @snoc log q q' e _ step ih =>
    have before := ih fun why dropped mem => told why dropped (List.mem_append_left _ mem)
    cases e with
    | rule e =>
      obtain ⟨-, _, step, rfl⟩ := step
      exact step_asks_first step (fun why dropped is => told why dropped (by simp [is])) before
    | address4 | address6 => obtain ⟨_, step, rfl⟩ := step; exact step_asks_first step (by simp) before
    | broadcasts | station | neighbour => cases step; exact before
    | dropped => obtain ⟨-, rfl⟩ := step; exact before

/-- **For each solicitation that Link counts** there is a frame that asks for the neighbor among those Link made. -/
theorem solicits_made {c : Config} {log : List LinkEvent} {x : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log x)
    (told : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ log) (plain : PlainSolicits log) (a : Ip6) :
    ∃ wires : List _root_.Link.Bytes, (wires.map .frame).Sublist ((linkForm c).madeDown log) ∧
      solicits x.state.nd a ≤ wires.length ∧ ∀ wire ∈ wires, c.bareIp = false ∧ SolicitationFor wire a.toList := by
  induction runs with
  | nil first => cases first; exact ⟨[], List.nil_sublist _, le_rfl, nofun⟩
  | @snoc log q q' e _ step ih =>
    obtain ⟨wires, made, count, asks⟩ := ih (fun why dropped mem => told why dropped (List.mem_append_left _ mem))
      fun _ _ _ _ _ _ _ _ mem => plain _ _ _ _ _ _ _ _ (List.mem_append_left _ mem)
    unfold Machines.Rfc.madeDown at made ⊢
    rw [List.flatMap_append]
    have before (less : solicits q'.state.nd a ≤ solicits q.state.nd a) :
        ∃ wires : List _root_.Link.Bytes,
          (wires.map .frame).Sublist (log.flatMap (linkForm c).down ++ [e].flatMap (linkForm c).down) ∧
          solicits q'.state.nd a ≤ wires.length ∧ ∀ wire ∈ wires, c.bareIp = false ∧ SolicitationFor wire a.toList :=
      ⟨wires, made.trans (List.sublist_append_left ..), less.trans count, asks⟩
    cases e with
    | rule e =>
      obtain ⟨-, state, step, rfl⟩ := step
      rcases step_solicits step (fun why dropped is => told why dropped (by simp [is])) with
        less | ⟨one, ether, _, _, _, _, _, _, wire, is, encodes⟩
      · exact before less
      · subst is
        refine ⟨wires ++ [wire], ?_, by simpa using one.trans (Nat.succ_le_succ count), fun w inside => ?_⟩
        · rw [List.map_append]
          exact made.append (List.singleton_sublist.mpr (List.mem_flatMap.mpr ⟨_, List.mem_singleton.mpr rfl, .head _⟩))
        · rcases List.mem_append.mp inside with old | new
          · exact asks w old
          · cases List.mem_singleton.mp new
            exact ⟨ether, solicitation_octets encodes (plain _ _ _ _ _ _ _ _ (List.mem_append_right _ (.head _)))⟩
    | address4 | address6 =>
      obtain ⟨state, step, rfl⟩ := step
      exact (step_solicits step (by simp)).elim before fun ⟨_, _, _, _, _, _, _, _, _, no, _⟩ => nomatch no
    | broadcasts | station | neighbour => cases step; exact before le_rfl
    | dropped => obtain ⟨-, rfl⟩ := step; exact before le_rfl

/-- So a neighbor that Link solicited has a frame that asks for it. -/
theorem solicited_made {c : Config} {log : List LinkEvent} {x : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log x)
    (told : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ log) (plain : PlainSolicits log) {a : Ip6}
    (counted : 0 < solicits x.state.nd a) :
    c.bareIp = false ∧ ∃ wire, .frame wire ∈ (linkForm c).madeDown log ∧ SolicitationFor wire a.toList := by
  obtain ⟨wires, made, count, asks⟩ := solicits_made runs told plain a
  obtain ⟨wire, inside⟩ := List.exists_mem_of_length_pos (counted.trans_le count)
  exact ⟨(asks wire inside).1, wire, made.subset (List.mem_map_of_mem inside), (asks wire inside).2⟩

/-- The frame with these octets asks for the hop, as the whole-stack statement reads a frame. -/
theorem SolicitationFor.asksFor {frame : List U8} {hop : List UInt8}
    (asks : SolicitationFor (frame.map _root_.Link.ofWire) hop) : AsksFor .Ethernet frame hop := by
  obtain ⟨type, next, message, target⟩ := asks
  have one {at_ : Nat} {a : UInt8} (is : ((frame.map _root_.Link.ofWire).drop at_).take 1 = [a]) :
      octet frame at_ = a.toNat := by
    rw [← List.map_drop, ← List.map_take] at is
    have first := congrArg (·[0]?) is
    simp [List.getElem?_drop] at first
    obtain ⟨x, atX, rfl⟩ := first
    simp [octet, atX, _root_.Link.ofWire]
  have two : word frame 12 = 0x86DD := by
    rw [← List.map_drop, ← List.map_take] at type
    have first := congrArg (·[0]?) type
    have second := congrArg (·[1]?) type
    simp [List.getElem?_drop] at first second
    obtain ⟨x, atX, isX⟩ := first
    obtain ⟨y, atY, isY⟩ := second
    have x' := congrArg UInt8.toNat isX
    have y' := congrArg UInt8.toNat isY
    simp [_root_.Link.ofWire] at x' y'
    simp [word, octet, atX, atY, x', y']
  refine ⟨rfl, .inr ⟨two, one next, one message, ?_⟩⟩
  rw [← target, ← List.map_drop, ← List.map_take]
  rfl

end StackAccept
