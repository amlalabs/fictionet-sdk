import LinkLayerState
import LinkLayerReceive
import LinkLayerArp
import LinkLayerNdCore
import LinkNdHostRfc
import LinkRfc

/-! # Link layer Neighbor Discovery receive path

Refinement proofs for `layers/link/src/discovery.rs`'s Neighbor Discovery
receive handlers (`nd.redirect_learn`, `discovery.Link.solicited`,
`discovery.Link.advertised`, `discovery.Link.router_advertised`,
`discovery.Link.redirected`, and `discovery.Link.discovery`) against
`Link.Calls.Step.nd` (`core/verification/rfc-form/RfcFormLinkCalls.lean`),
parameterized by the clean helper-spec bundle `NdRecvDeps`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdRecv

private theorem bind_ok_pair {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  simp [Std.bind_ok]

private theorem bind_ok_triple {α β γ δ : Type _} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by
  simp [Std.bind_ok]

/-! ## Section 1: Pure helpers, predicates, and `redirect_learn_rfc` -/

/-- An event that produces no external I/O and occurs at time `t` (or untimed). -/
def SilentAt (c : _root_.Link.Calls.Config) (t : Nat) (e : _root_.Link.Calls.Ev) : Prop :=
  (_root_.Link.Calls.rfc c).below e = [] ∧
  (_root_.Link.Calls.rfc c).above e = [] ∧
  (_root_.Link.Calls.rfc c).up e = [] ∧
  (_root_.Link.Calls.rfc c).down e = [] ∧
  ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)

theorem silentAt_append {c : _root_.Link.Calls.Config} {t : Nat}
    {es₁ es₂ : List _root_.Link.Calls.Ev}
    (h1 : ∀ e ∈ es₁, SilentAt c t e) (h2 : ∀ e ∈ es₂, SilentAt c t e) :
    ∀ e ∈ es₁ ++ es₂, SilentAt c t e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

theorem flatMap_silent_below {c : _root_.Link.Calls.Config} {t : Nat}
    {es : List _root_.Link.Calls.Ev} (hs : ∀ e ∈ es, SilentAt c t e) :
    es.flatMap (_root_.Link.Calls.rfc c).below = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, (hs e (List.mem_cons_self ..)).1, List.nil_append]
    exact ih (fun x hx => hs x (List.mem_cons_of_mem e hx))

theorem flatMap_silent_above {c : _root_.Link.Calls.Config} {t : Nat}
    {es : List _root_.Link.Calls.Ev} (hs : ∀ e ∈ es, SilentAt c t e) :
    es.flatMap (_root_.Link.Calls.rfc c).above = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, (hs e (List.mem_cons_self ..)).2.1, List.nil_append]
    exact ih (fun x hx => hs x (List.mem_cons_of_mem e hx))

theorem flatMap_silent_up {c : _root_.Link.Calls.Config} {t : Nat}
    {es : List _root_.Link.Calls.Ev} (hs : ∀ e ∈ es, SilentAt c t e) :
    es.flatMap (_root_.Link.Calls.rfc c).up = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, (hs e (List.mem_cons_self ..)).2.2.1, List.nil_append]
    exact ih (fun x hx => hs x (List.mem_cons_of_mem e hx))

theorem flatMap_silent_down {c : _root_.Link.Calls.Config} {t : Nat}
    {es : List _root_.Link.Calls.Ev} (hs : ∀ e ∈ es, SilentAt c t e) :
    es.flatMap (_root_.Link.Calls.rfc c).down = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, (hs e (List.mem_cons_self ..)).2.2.2.1, List.nil_append]
    exact ih (fun x hx => hs x (List.mem_cons_of_mem e hx))

theorem runs_append {S E : Type} {Init : S → Prop} {Step : S → E → S → Prop}
    {es₁ es₂ : List E} {q₁ q₂ : S}
    (h1 : Machines.Rfc.Runs Init Step es₁ q₁)
    (h2 : Machines.Rfc.Runs (fun x => x = q₁) Step es₂ q₂) :
    Machines.Rfc.Runs Init Step (es₁ ++ es₂) q₂ := by
  induction h2 with
  | nil h => subst h; simpa using h1
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact .snoc ih hstep

theorem runs_single {S E : Type} {Step : S → E → S → Prop} {q q' : S} {e : E}
    (h : Step q e q') :
    Machines.Rfc.Runs (fun x => x = q) Step [e] q' := by
  have h1 : Machines.Rfc.Runs (fun x => x = q) Step ([] ++ [e]) q' :=
    .snoc (.nil (rfl : q = q)) h
  simpa using h1

/-- Convert `nd.Actions` to the RFC host action list. -/
def readActions (a : nd.Actions) : List _root_.Link.Nd.Host.Action :=
  (match a.routers with | .Remove => [.removeRouter] | .Keep => []) ++
  (match a.solicit with | .Multicast => [.multicastNs] | .Unicast => [.unicastNs] | .Nothing => []) ++
  (match a.queued with | .Send => [.sendQueued] | .Unreachable => [.addressUnreachable] | .Keep => [])

@[simp] theorem readActions_noActions : readActions nd.NO_ACTIONS = [] := by
  simp [readActions, nd.NO_ACTIONS]

/-- DAD and router timers are in the future. The live cache timer may be due
when an exhausted incomplete entry is waiting for space in the upward queue. -/
def TimersQuiescent (s : ArrayLink) : Prop :=
  (∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
    o.dad.sent.val = 1 → s.now.val < o.last.val + s.nd.retrans_ms.val) ∧
  (∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.want_ns = .Nothing →
    (n.entry.reach = .Reachable → s.now.val < n.since.val + s.nd.reachable_ms.val) ∧
    (n.entry.reach = .Delay → s.now.val < n.since.val + 5000) ∧
    ((n.entry.reach = .Incomplete ∧ (n.sent.val < 3 ∨ s.owed_up_len.val < 32) ∨
        n.entry.reach = .Probe) →
      s.now.val < n.since.val + s.nd.retrans_ms.val)) ∧
  (∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)

/-- No queued anycast Neighbor Advertisement in `s.owed` has exceeded its
`MAX_ANYCAST_DELAY_TIME` window at `s.now`. -/
def NoExpiredAnycast (s : ArrayLink) : Prop :=
  ∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
    ∀ t : U64, out.anycast_at = .At t → s.now.val < t.val + 1001

theorem activeAt_le (n : Nat) : activeAt n ≤ n := Nat.min_le_left _ _

theorem timersQuiescent_of_lt_due {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hlt : s.now.val < s.due.val) :
    TimersQuiescent s := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi o ho htent hsent
    have hdue := inv.due_bound.2.1 i hi o ho htent
    have hd := (inv.own_dad_inv i hi o ho htent).2.2.2.2 hsent
    have hle := activeAt_le (o.last.val + s.nd.retrans_ms.val)
    omega
  · intro n hn hnz hlive hwn
    have hdue := (inv.due_bound.2.2.1 n hn hnz).1
    have hcf := inv.cache_fields n hn hnz
    have hdl : n.deadline.val = cacheDeadline s.nd n := hcf.2.2.2.2.2.2.2.2.1 hlive
    refine ⟨?_, ?_, ?_⟩
    · intro hr
      simp only [cacheDeadline, hr] at hdl
      have hle := activeAt_le (n.since.val + s.nd.reachable_ms.val)
      omega
    · intro hr
      simp only [cacheDeadline, hr] at hdl
      have hle := activeAt_le (n.since.val + 5000)
      omega
    · intro hr
      rcases hr with ⟨hr, _⟩ | hr <;> simp only [cacheDeadline, hr, hwn] at hdl <;>
        have hle := activeAt_le (n.since.val + s.nd.retrans_ms.val) <;> omega
  · intro r hr hnz
    have hdue := inv.due_bound.2.2.2 r hr hnz
    have hrf := inv.routers_fields r hr hnz
    have hle := activeAt_le (r.since.val + r.lifetime_ms.val)
    omega

theorem ip6Of_eq_linkWire (x : U128) : ip6Of x = LinkWire.ip6 x.val := by
  rw [← LinkRfc.ip6At_beBytes]; rfl

theorem isLinkLocal_props {x : U128} (h : _root_.Link.Nd.isLinkLocal (ip6Of x) = true) :
    x ≠ 0#u128 ∧ x ≠ 1#u128 ∧ x.val / 2 ^ 120 ≠ 0xff := by
  have h0 : (ip6Of x)[0] = _root_.Link.ofWire (Wire.byte (x.val / 2 ^ 120)) := by
    have := LinkNdHostRfc.addr_get x.val 0 (by decide)
    have hpow : (256 : Nat) ^ 15 = 2 ^ 120 := by decide
    simpa [ip6Of, bytes16, hpow] using this
  have hlt : x.val / 2 ^ 120 < 256 := by
    have := x.hBounds; simp [UScalarTy.numBits] at this; omega
  have hto : ((ip6Of x)[0]).toNat = x.val / 2 ^ 120 := by
    rw [h0]
    have hv : (Wire.byte (x.val / 2 ^ 120)).val = x.val / 2 ^ 120 := by
      rw [Wire.byte_val, Nat.mod_eq_of_lt hlt]
    exact hv
  unfold _root_.Link.Nd.isLinkLocal at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hbyte0 : x.val / 2 ^ 120 = 0xfe := by
    rw [← hto]
    have := congrArg UInt8.toNat h.1
    simpa using this
  refine ⟨?_, ?_, by omega⟩
  · intro heq; subst heq; simp at hbyte0
  · intro heq; subst heq; simp at hbyte0

theorem ip6Of_ne_zero_iff (x : U128) : _root_.Link.Nd.isUnspecified (ip6Of x) = false ↔ x ≠ 0#u128 := by
  rw [isUnspecified_ip6Of]
  simp

theorem ip6Of_not_multicast_iff (x : U128) :
    _root_.Link.Nd.isMulticast (ip6Of x) = false ↔ x.val / 2 ^ 120 ≠ 0xff := by
  rw [isMulticast_ip6Of]
  simp

theorem ip6Of_not_loopback_iff (x : U128) :
    _root_.Link.Nd.isLoopback (ip6Of x) = false ↔ x ≠ 1#u128 := by
  rw [isLoopback_ip6Of]
  simp

theorem state_at_eq {q : _root_.Link.Calls.State} {t : Nat} (h : q.arp.clock = t) :
    q.at t = q := by
  rcases q with ⟨⟨tbl, ask, ow, clk⟩, a4, dups, nd⟩
  simp only at h; subst h; rfl

theorem nd_step_silent_of_collect {c : _root_.Link.Calls.Config} {t : Nat} {a : _root_.Link.Nd.Ip6} :
    SilentAt c t (.collect t a) :=
  ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩

theorem nd_step_silent_of_nsUnsendable {c : _root_.Link.Calls.Config} {t : Nat}
    {a : _root_.Link.Nd.Ip6} {act : _root_.Link.Nd.Host.Action} :
    SilentAt c t (.nsUnsendable t a act) :=
  ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩

theorem nd_step_silent_of_resolve {c : _root_.Link.Calls.Config} {t : Nat} {a : _root_.Link.Nd.Ip6} :
    SilentAt c t (.resolve t a) :=
  ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩

theorem nd_step_silent_of_dropUnresolvedNa {c : _root_.Link.Calls.Config} {t : Nat}
    {sol : _root_.Link.Calls.Solicited} :
    SilentAt c t (.dropUnresolvedNa t sol) :=
  ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩

/-! ### `nd.redirect_learn` vs `Link.Nd.Host.redirectLearn` (RFC 4861 §8.3) -/

/-- A valid Redirect for `target` and `destination` with Target Link-Layer
Address `tlla`: `nd.redirect_learn` computes exactly `Link.Nd.Host.redirectLearn`. -/
theorem redirect_learn_rfc (target destination : U128)
    (tlla : Option (Std.Array U8 6#usize)) (e : Option nd.Entry) :
    ∃ r, nd.redirect_learn target destination tlla e = ok r ∧
      r.map readEntry =
        _root_.Link.Nd.Host.redirectLearn (ip6Of target) (ip6Of destination)
          (tlla.map macOf) (e.map readEntry) := by
  unfold nd.redirect_learn _root_.Link.Nd.Host.redirectLearn
  have htd : ip6Of target = ip6Of destination ↔ target = destination :=
    ⟨ip6Of_inj, fun h => h ▸ rfl⟩
  cases e with
  | none =>
    cases tlla with
    | none => exact ⟨none, rfl, rfl⟩
    | some link =>
      by_cases h : target = destination
      · simp [h, htd.mpr h, readEntry, readReach]
      · simp [h, show ip6Of target ≠ ip6Of destination from fun e => h (htd.mp e),
          readEntry, readReach]
  | some en =>
    by_cases h : target = destination
    · have h' : ip6Of target = ip6Of destination := htd.mpr h
      simp only [h, h', ↓reduceIte, Std.bind_tc_ok, Std.bind_ok]
      cases tlla with
      | none =>
        refine ⟨some { en with router := en.router }, rfl, ?_⟩
        simp [readEntry, readReach]
      | some link =>
        obtain ⟨b, hb, hbv⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.holds_spec en link)
        have hbv' : b = decide ((readEntry en).linkAddr = some (macOf link)) := hbv
        by_cases hmatch : (readEntry en).linkAddr = some (macOf link)
        · have hbt : b = true := by rw [hbv']; exact decide_eq_true hmatch
          refine ⟨some en, by simp [hb, hbt], ?_⟩
          simp only [Option.map_some, hmatch, ↓reduceIte, Option.some.injEq]
          cases hre : readEntry en
          simp only [hre] at hmatch
          simp [hmatch]
        · have hbf : b = false := by rw [hbv']; exact decide_eq_false hmatch
          refine ⟨some { en with reach := .Stale, link := link }, by simp [hb, hbf], ?_⟩
          simp only [Option.map_some, hmatch, ↓reduceIte, Option.some.injEq]
          simp [readEntry, readReach]
    · have h' : ip6Of target ≠ ip6Of destination := fun e => h (htd.mp e)
      simp only [h, h', ↓reduceIte, Std.bind_tc_ok, Std.bind_ok]
      cases tlla with
      | none =>
        refine ⟨some { en with router := .Yes }, rfl, ?_⟩
        cases hr : en.reach <;> simp [readEntry, readReach, hr]
      | some link =>
        obtain ⟨b, hb, hbv⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.holds_spec en link)
        have hbv' : b = decide ((readEntry en).linkAddr = some (macOf link)) := hbv
        by_cases hmatch : (readEntry en).linkAddr = some (macOf link)
        · have hbt : b = true := by rw [hbv']; exact decide_eq_true hmatch
          refine ⟨some { en with router := .Yes }, by simp [hb, hbt], ?_⟩
          simp only [Option.map_some, hmatch, ↓reduceIte, Option.some.injEq]
          cases hr : en.reach <;> simp [readEntry, readReach, hr] at hmatch ⊢ <;> exact hmatch
        · have hbf : b = false := by rw [hbv']; exact decide_eq_false hmatch
          refine ⟨some { en with reach := .Stale, link := link, router := .Yes }, by simp [hb, hbf], ?_⟩
          simp only [Option.map_some, hmatch, ↓reduceIte, Option.some.injEq]
          simp [readEntry, readReach]

/-- Clean wrapper around `LinkNdHostRfc.ns_learn_rfc` using `LinkLayerState` maps. -/
theorem ns_learn_ok (source : U128) (slla : Option (Std.Array U8 6#usize)) (e : Option nd.Entry) :
    ∃ r, nd.ns_learn source slla e = ok r ∧
      r.map readEntry = _root_.Link.Nd.Host.nsLearn (ip6Of source) (slla.map macOf) (e.map readEntry) := by
  obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.ns_learn_rfc source slla e)
  exact ⟨r, hr, hrv⟩

/-- Clean wrapper around `LinkNdHostRfc.ra_learn_rfc` using `LinkLayerState` maps. -/
theorem ra_learn_ok (slla : Option (Std.Array U8 6#usize)) (e : Option nd.Entry) :
    ∃ r, nd.ra_learn slla e = ok r ∧
      r.map readEntry = _root_.Link.Nd.Host.raLearn (slla.map macOf) (e.map readEntry) := by
  obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.ra_learn_rfc slla e)
  exact ⟨r, hr, hrv⟩

/-- Clean wrapper around `LinkNdHostRfc.na_update_rfc` using `LinkLayerState` maps. -/
theorem na_update_ok (router solicited overrides : Bool)
    (tlla : Option (Std.Array U8 6#usize)) (e : Option nd.Entry) :
    ∃ r acts, nd.na_update router solicited overrides tlla e = ok (r, acts) ∧
      (r.map readEntry, readActions acts) =
        _root_.Link.Nd.Host.naUpdate router solicited overrides (tlla.map macOf) (e.map readEntry) ∧
      acts.solicit = .Nothing ∧ acts.queued ≠ .Unreachable := by
  obtain ⟨⟨r, acts⟩, hr, hrv⟩ :=
    LinkStationSend.ok_of_spec (LinkNdHostRfc.na_update_rfc router solicited overrides tlla e)
  have hrv' : (r.map readEntry, readActions acts) =
      _root_.Link.Nd.Host.naUpdate router solicited overrides (tlla.map macOf) (e.map readEntry) := hrv
  have hact_props : acts.solicit = .Nothing ∧ acts.queued ≠ .Unreachable := by
    have hact_eq : readActions acts =
        (_root_.Link.Nd.Host.naUpdate router solicited overrides (tlla.map macOf) (e.map readEntry)).2 :=
      congrArg Prod.snd hrv'
    have hno_sol : _root_.Link.Nd.Host.Action.multicastNs ∉ readActions acts ∧
        _root_.Link.Nd.Host.Action.unicastNs ∉ readActions acts ∧
        _root_.Link.Nd.Host.Action.addressUnreachable ∉ readActions acts := by
      rw [hact_eq]
      unfold _root_.Link.Nd.Host.naUpdate
      cases he : e.map readEntry with
      | none => simp
      | some en =>
        cases hr0 : en.reach <;> cases ht0 : tlla.map macOf <;> cases hir : en.isRouter <;>
          cases router <;> cases solicited <;> cases overrides <;>
          simp [hr0, ht0, hir] <;> (try split <;> simp)
    refine ⟨?_, ?_⟩
    · cases hs : acts.solicit with
      | Nothing => rfl
      | Multicast => exfalso; apply hno_sol.1; simp [readActions, hs]
      | Unicast => exfalso; apply hno_sol.2.1; simp [readActions, hs]
    · intro hu; apply hno_sol.2.2; simp [readActions, hu]
  exact ⟨r, acts, hr, hrv', hact_props⟩

/-- Clean wrapper around `LinkNdHostRfc.na_reply_rfc` using `LinkLayerState` maps. -/
theorem na_reply_ok (router : Bool) (link : Std.Array U8 6#usize)
    (source destination target : U128) (anycast proxied incl : Bool) :
    ∃ r, nd.na_reply router link source destination target anycast proxied incl = ok r ∧
      ({ destination := ip6Of r.destination
         router := r.router
         solicited := r.solicited
         override := r.overrides
         target := ip6Of r.target
         tlla := r.tlla.map macOf } : _root_.Link.Nd.Host.Reply) =
      _root_.Link.Nd.Host.naReply router (macOf link) (ip6Of source) (ip6Of destination)
        (ip6Of target) anycast proxied incl := by
  obtain ⟨r, hr, hrv⟩ :=
    LinkStationSend.ok_of_spec
      (LinkNdHostRfc.na_reply_rfc router link source destination target anycast proxied incl)
  exact ⟨r, hr, hrv⟩

/-- Clean wrapper around `LinkNdHostRfc.is_multicast_spec`. -/
theorem is_multicast_ok (x : U128) :
    nd.is_multicast x = ok (_root_.Link.Nd.isMulticast (ip6Of x)) := by
  obtain ⟨b, hb, hbv⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.is_multicast_spec x)
  rw [hb, hbv]; rfl

/-! ### Extraction lemmas from `Link.Nd.Receives` -/

theorem brokenIf_eq_nil_iff {cond : Bool} {e : _root_.Link.Nd.Error} :
    _root_.Link.Nd.brokenIf cond e = [] ↔ cond = false := by
  unfold _root_.Link.Nd.brokenIf
  cases cond <;> simp

theorem receives_accept_valid {rx : _root_.Link.Nd.Receiver} {ip : _root_.Link.Nd.IpFields}
    {icmp : _root_.Link.Bytes} {body : _root_.Link.Nd.Body} {os : List _root_.Link.Nd.Option'}
    (hrole : rx.role = .host)
    (hrec : _root_.Link.Nd.Receives rx ip icmp (.accept body os)) :
    ∃ k, _root_.Link.Nd.kindOf (_root_.Link.byteAt icmp 0) = some k ∧
      _root_.Link.Nd.broken rx k ip icmp = [] ∧
      _root_.Link.Nd.commonBroken k ip icmp true = [] ∧
      ¬ icmp.length < k.fixedLen ∧
      _root_.Link.Nd.bodyOf k icmp = body := by
  unfold _root_.Link.Nd.Receives at hrec
  rw [hrole] at hrec
  simp only [reduceCtorEq, false_and, ↓reduceIte] at hrec
  rcases hrec.2 with ⟨-, hdis⟩ | ⟨m, ⟨-, k, hk, hbr, -, hdec⟩, hcase⟩
  · cases hdis
  · rcases hcase with ⟨ign, -, heq⟩ | ⟨-, hdis⟩
    · cases heq
      unfold _root_.Link.Nd.decodeFields at hdec
      split at hdec
      · cases hdec
      · rename_i hnotshort
        cases hpo : _root_.Link.Nd.parseOptions (icmp.drop k.fixedLen) with
        | error _ => rw [hpo] at hdec; cases hdec
        | ok _ =>
          rw [hpo] at hdec; cases hdec
          have hcb : _root_.Link.Nd.commonBroken k ip icmp true = [] := by
            unfold _root_.Link.Nd.broken at hbr
            rw [hrole] at hbr
            by_cases hrs : k = .routerSolicitation
            · subst hrs; simp at hbr
            · simp only [hrs, and_false, reduceCtorEq, false_and, ↓reduceIte, beq_self_eq_true] at hbr
              exact (List.append_eq_nil_iff.mp hbr).1
          exact ⟨k, hk, hbr, hcb, hnotshort, rfl⟩
    · cases hdis

theorem kindOf_eq_iff {b : Nat} {k : _root_.Link.Nd.Kind} :
    _root_.Link.Nd.kindOf b = some k → b = k.type := by
  unfold _root_.Link.Nd.kindOf _root_.Link.Nd.Kind.type
  split <;> intro h <;> cases h <;> rfl

theorem receives_accept_ns {n : _root_.Link.Calls.NdState} {t : Nat}
    {ip : _root_.Link.Nd.IpFields} {icmp : _root_.Link.Bytes}
    {target : _root_.Link.Nd.Ip6} {os : List _root_.Link.Nd.Option'}
    (hrec : _root_.Link.Nd.Receives (n.rx t) ip icmp (.accept (.ns target) os)) :
    _root_.Link.byteAt icmp 0 = _root_.Link.Nd.Kind.neighborSolicitation.type ∧
    _root_.Link.Nd.commonBroken .neighborSolicitation ip icmp = [] ∧
    _root_.Link.Nd.ip6At icmp 8 = target ∧
    _root_.Link.Nd.isMulticast target = false := by
  obtain ⟨k, hk, _, hcb, hnotshort, hbody⟩ := receives_accept_valid rfl hrec
  have hk_ns : k = .neighborSolicitation := by
    cases k <;> simp [_root_.Link.Nd.bodyOf] at hbody
    rfl
  subst hk_ns
  have htyp := kindOf_eq_iff hk
  have htar : _root_.Link.Nd.ip6At icmp 8 = target := by
    simpa [_root_.Link.Nd.bodyOf] using hbody
  have hnm : _root_.Link.Nd.isMulticast target = false := by
    unfold _root_.Link.Nd.commonBroken at hcb
    simp only [hnotshort, ↓reduceIte, hbody] at hcb
    repeat rw [List.append_eq_nil_iff] at hcb
    exact brokenIf_eq_nil_iff.mp hcb.2.1.1
  exact ⟨htyp, hcb, htar, hnm⟩

theorem receives_accept_na {n : _root_.Link.Calls.NdState} {t : Nat}
    {ip : _root_.Link.Nd.IpFields} {icmp : _root_.Link.Bytes}
    {router solicited override : Bool} {target : _root_.Link.Nd.Ip6}
    {os : List _root_.Link.Nd.Option'}
    (hrec : _root_.Link.Nd.Receives (n.rx t) ip icmp (.accept (.na router solicited override target) os)) :
    _root_.Link.Nd.isMulticast target = false := by
  obtain ⟨k, _, _, hcb, hnotshort, hbody⟩ := receives_accept_valid rfl hrec
  have hk_na : k = .neighborAdvertisement := by
    cases k <;> simp [_root_.Link.Nd.bodyOf] at hbody
    rfl
  subst hk_na
  unfold _root_.Link.Nd.commonBroken at hcb
  simp only [hnotshort, ↓reduceIte, hbody] at hcb
  repeat rw [List.append_eq_nil_iff] at hcb
  exact brokenIf_eq_nil_iff.mp hcb.2.1

theorem receives_accept_ra {n : _root_.Link.Calls.NdState} {t : Nat}
    {ip : _root_.Link.Nd.IpFields} {icmp : _root_.Link.Bytes}
    {hop : Option Nat} {managed other : Bool} {lifetime : Nat}
    {reachable retrans : Option Nat} {os : List _root_.Link.Nd.Option'}
    (hrec : _root_.Link.Nd.Receives (n.rx t) ip icmp
      (.accept (.ra hop managed other lifetime reachable retrans) os)) :
    _root_.Link.Nd.isLinkLocal ip.src = true := by
  obtain ⟨k, _, _, hcb, hnotshort, hbody⟩ := receives_accept_valid rfl hrec
  have hk_ra : k = .routerAdvertisement := by
    cases k <;> simp [_root_.Link.Nd.bodyOf] at hbody
    rfl
  subst hk_ra
  unfold _root_.Link.Nd.commonBroken at hcb
  simp only [hnotshort, ↓reduceIte, hbody] at hcb
  repeat rw [List.append_eq_nil_iff] at hcb
  have hll := brokenIf_eq_nil_iff.mp hcb.2
  simpa using hll

theorem receives_accept_redirect {n : _root_.Link.Calls.NdState} {t : Nat}
    {ip : _root_.Link.Nd.IpFields} {icmp : _root_.Link.Bytes}
    {target dest : _root_.Link.Nd.Ip6} {os : List _root_.Link.Nd.Option'}
    (hrec : _root_.Link.Nd.Receives (n.rx t) ip icmp (.accept (.redirect target dest) os)) :
    _root_.Link.Nd.isLinkLocal ip.src = true ∧
    _root_.Link.Nd.isMulticast dest = false ∧
    (_root_.Link.Nd.isLinkLocal target = true ∨ target = dest) ∧
    n.firstHopRouter t dest = some ip.src := by
  obtain ⟨k, _, hbr, hcb, hnotshort, hbody⟩ := receives_accept_valid rfl hrec
  have hk_rd : k = .redirect := by
    cases k <;> simp [_root_.Link.Nd.bodyOf] at hbody
    rfl
  subst hk_rd
  have hspec : _root_.Link.Nd.isLinkLocal ip.src = true ∧
      _root_.Link.Nd.isMulticast dest = false ∧
      (_root_.Link.Nd.isLinkLocal target = true ∨ target = dest) := by
    unfold _root_.Link.Nd.commonBroken at hcb
    simp only [hnotshort, ↓reduceIte, hbody, Bool.not_true, Bool.false_eq_true] at hcb
    repeat rw [List.append_eq_nil_iff] at hcb
    have h1 := brokenIf_eq_nil_iff.mp hcb.2.1.1
    have h2 := brokenIf_eq_nil_iff.mp hcb.2.1.2
    have h3 := brokenIf_eq_nil_iff.mp hcb.2.2
    simp only [Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at h1 h3
    exact ⟨h1, h2, h3⟩
  have hfh : n.firstHopRouter t dest = some ip.src := by
    unfold _root_.Link.Nd.broken at hbr
    simp only [_root_.Link.Calls.NdState.rx, reduceCtorEq, and_false, false_and, ↓reduceIte,
      beq_self_eq_true, hnotshort, hbody, Bool.true_and] at hbr
    have h2 := (List.append_eq_nil_iff.mp hbr).2
    have hneq := brokenIf_eq_nil_iff.mp h2
    simpa [bne_iff_ne] using hneq
  exact ⟨hspec.1, hspec.2.1, hspec.2.2, hfh⟩

/-! ### `StateInv` helpers for `own_place`, `found_duplicate`, and step lifting -/

theorem own_take_getElem_of_lt {s : ArrayLink} {i : Nat} (hi : i < s.nd.own_len.val)
    (hlen : s.nd.own_len.val ≤ 4) :
    ∃ o, s.nd.own.val[i]? = some o ∧ o ∈ s.nd.own.val.take s.nd.own_len.val := by
  have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hlt : i < s.nd.own.val.length := by omega
  refine ⟨s.nd.own.val[i]'hlt, List.getElem?_eq_getElem hlt, ?_⟩
  have htake_lt : i < (s.nd.own.val.take s.nd.own_len.val).length := by
    rw [List.length_take]; omega
  have hmem := List.getElem_mem htake_lt
  simpa [List.getElem_take] using hmem

theorem own_nodup_unique {s : ArrayLink} (hnodup : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).Nodup)
    (hlen : s.nd.own_len.val ≤ 4) {i j : Nat} (hi : i < s.nd.own_len.val) (hj : j < s.nd.own_len.val)
    {o1 o2 : nd.Own} (h1 : s.nd.own.val[i]? = some o1) (h2 : s.nd.own.val[j]? = some o2)
    (heq : o1.address = o2.address) : i = j := by
  have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hlt1 : i < (s.nd.own.val.take s.nd.own_len.val).length := by rw [List.length_take]; omega
  have hlt2 : j < (s.nd.own.val.take s.nd.own_len.val).length := by rw [List.length_take]; omega
  have hm1 : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[i]'(by simpa using hlt1) = o1.address := by
    simp only [List.getElem_map, List.getElem_take]
    have hg := List.getElem?_eq_getElem (by omega : i < s.nd.own.val.length)
    rw [h1] at hg; cases hg; rfl
  have hm2 : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[j]'(by simpa using hlt2) = o2.address := by
    simp only [List.getElem_map, List.getElem_take]
    have hg := List.getElem?_eq_getElem (by omega : j < s.nd.own.val.length)
    rw [h2] at hg; cases hg; rfl
  by_contra hne
  have hlt_map1 : i < ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length := by simpa using hlt1
  have hlt_map2 : j < ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length := by simpa using hlt2
  have hpair := List.pairwise_iff_getElem.mp hnodup
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hpair i j hlt_map1 hlt_map2 hlt (hm1.trans (heq.trans hm2.symm))
  · exact hpair j i hlt_map2 hlt_map1 hgt (hm2.trans (heq.symm.trans hm1.symm))

theorem own_mem_iff_of_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (addr : U128) :
    (q.nd.test (ip6Of addr) = none ∧ q.nd.assigned (ip6Of addr) = false ↔
      ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.address = addr → o.state = .Duplicate) ∧
    (∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.address = addr →
      (o.state = .Tentative →
        q.nd.test (ip6Of addr) = some ⟨o.dad.sent.val, o.dad.received.val⟩ ∧
        q.nd.assigned (ip6Of addr) = false) ∧
      (o.state = .Assigned →
        q.nd.test (ip6Of addr) = none ∧
        q.nd.assigned (ip6Of addr) = true) ∧
      (o.state = .Duplicate →
        q.nd.test (ip6Of addr) = none ∧
        q.nd.assigned (ip6Of addr) = false)) := by
  have hlen := inv.own_len_le
  have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
  have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take]; omega
  have hmem_iff : ∀ o' ∈ q.nd.own, ∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧
      ((o.state = .Tentative ∧ o' = ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩) ∨
       (o.state = .Assigned ∧ o' = ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩)) := by
    intro o' ho'
    rw [inv.own_eq, List.mem_filterMap] at ho'
    obtain ⟨o, hom, hfm⟩ := ho'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hom
    have hi' : i < s.nd.own_len.val := by omega
    have hg : s.nd.own.val[i]? = some ((s.nd.own.val.take s.nd.own_len.val)[i]'hi) := by
      rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
    cases hs : ((s.nd.own.val.take s.nd.own_len.val)[i]'hi).state with
    | Tentative => rw [hs] at hfm; cases hfm; exact ⟨i, hi', _, hg, Or.inl ⟨hs, rfl⟩⟩
    | Assigned => rw [hs] at hfm; cases hfm; exact ⟨i, hi', _, hg, Or.inr ⟨hs, rfl⟩⟩
    | Duplicate => rw [hs] at hfm; cases hfm
  have htest_none : ∀ (hno : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.address = addr → o.state ≠ .Tentative),
      q.nd.test (ip6Of addr) = none := by
    intro hno
    unfold _root_.Link.Calls.NdState.test
    cases hf : q.nd.own.findSome? (fun o => if o.address = ip6Of addr then
        match o.status with | .tentative d => some d | .assigned _ => none else none) with
    | none => rfl
    | some d =>
      obtain ⟨o', ho', hmatch⟩ := List.exists_of_findSome?_eq_some hf
      obtain ⟨i, hi, o, hg, ⟨hst, rfl⟩ | ⟨hst, rfl⟩⟩ := hmem_iff o' ho'
      · split at hmatch
        · rename_i haddr; exact absurd hst (hno i hi o hg (ip6Of_inj haddr))
        · cases hmatch
      · split at hmatch <;> cases hmatch
  have hass_false : ∀ (hno : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.address = addr → o.state ≠ .Assigned),
      q.nd.assigned (ip6Of addr) = false := by
    intro hno
    unfold _root_.Link.Calls.NdState.assigned
    rw [List.any_eq_false]
    intro o' ho'
    obtain ⟨i, hi, o, hg, ⟨hst, rfl⟩ | ⟨hst, rfl⟩⟩ := hmem_iff o' ho'
    · simp
    · simp only [Bool.and_true, beq_iff_eq]
      intro haddr
      exact hno i hi o hg (ip6Of_inj haddr) hst
  have hpart2 : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.address = addr →
      (o.state = .Tentative →
        q.nd.test (ip6Of addr) = some ⟨o.dad.sent.val, o.dad.received.val⟩ ∧
        q.nd.assigned (ip6Of addr) = false) ∧
      (o.state = .Assigned →
        q.nd.test (ip6Of addr) = none ∧
        q.nd.assigned (ip6Of addr) = true) ∧
      (o.state = .Duplicate →
        q.nd.test (ip6Of addr) = none ∧
        q.nd.assigned (ip6Of addr) = false) := by
    intro i hi o hg haddr
    have huniq : ∀ j < s.nd.own_len.val, ∀ o2, s.nd.own.val[j]? = some o2 → o2.address = addr → o2 = o := by
      intro j hj o2 hg2 ha2
      have hij := own_nodup_unique inv.own_nodup hlen hj hi hg2 hg (ha2.trans haddr.symm)
      subst hij; rw [hg] at hg2; exact Option.some.inj hg2.symm
    refine ⟨?_, ?_, ?_⟩
    · intro hst
      refine ⟨?_, hass_false (fun j hj o2 hg2 ha2 h => by rw [huniq j hj o2 hg2 ha2, hst] at h; cases h)⟩
      unfold _root_.Link.Calls.NdState.test
      have hmem_q : (⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩ :
          _root_.Link.Nd.Host.OwnAddress) ∈ q.nd.own := by
        rw [inv.own_eq, List.mem_filterMap]
        obtain ⟨o', hg', hmem'⟩ := own_take_getElem_of_lt hi hlen
        rw [hg] at hg'; cases hg'
        exact ⟨o, hmem', by simp [hst]⟩
      cases hf : q.nd.own.findSome? (fun x => if x.address = ip6Of addr then
          match x.status with | .tentative d => some d | .assigned _ => none else none) with
      | none =>
        have hnone := List.findSome?_eq_none_iff.mp hf _ hmem_q
        simp [haddr] at hnone
      | some d =>
        obtain ⟨o', ho', hm⟩ := List.exists_of_findSome?_eq_some hf
        obtain ⟨j, hj, o2, hg2, ⟨hst2, rfl⟩ | ⟨hst2, rfl⟩⟩ := hmem_iff o' ho'
        · split at hm
          · rename_i heq
            have h2 := huniq j hj o2 hg2 (ip6Of_inj heq)
            subst h2; cases hm; rfl
          · cases hm
        · split at hm <;> cases hm
    · intro hst
      refine ⟨htest_none (fun j hj o2 hg2 ha2 h => by rw [huniq j hj o2 hg2 ha2, hst] at h; cases h), ?_⟩
      unfold _root_.Link.Calls.NdState.assigned
      rw [List.any_eq_true]
      obtain ⟨o', hg', hmem'⟩ := own_take_getElem_of_lt hi hlen
      rw [hg] at hg'; cases hg'
      refine ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩, ?_, by simp [haddr]⟩
      rw [inv.own_eq, List.mem_filterMap]
      exact ⟨o, hmem', by simp [hst]⟩
    · intro hst
      exact ⟨htest_none (fun j hj o2 hg2 ha2 h => by rw [huniq j hj o2 hg2 ha2, hst] at h; cases h),
             hass_false (fun j hj o2 hg2 ha2 h => by rw [huniq j hj o2 hg2 ha2, hst] at h; cases h)⟩
  refine ⟨⟨?_, ?_⟩, hpart2⟩
  · rintro ⟨ht, ha⟩ i hi o hg haddr
    cases hst : o.state with
    | Duplicate => rfl
    | Tentative =>
      have := (hpart2 i hi o hg haddr).1 hst
      rw [ht] at this; cases this.1
    | Assigned =>
      have := (hpart2 i hi o hg haddr).2.1 hst
      rw [ha] at this; cases this.2
  · intro hdup
    exact ⟨htest_none (fun i hi o hg ha h => by rw [hdup i hi o hg ha] at h; cases h),
           hass_false (fun i hi o hg ha h => by rw [hdup i hi o hg ha] at h; cases h)⟩

theorem filterMap_set_duplicate (l : List nd.Own) (idx : Nat) (o : nd.Own) (dad' : nd.Dad)
    (hget : l[idx]? = some o) (hnodup : (l.map nd.Own.address).Nodup) :
    ((l.set idx { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX }).filterMap fun x =>
      match x.state with
      | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
      | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
      | .Duplicate => none) =
    _root_.Link.Nd.Host.without
      (l.filterMap fun x =>
        match x.state with
        | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
        | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
        | .Duplicate => none)
      (ip6Of o.address) := by
  let fm : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
    match x.state with
    | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
    | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
    | .Duplicate => none
  change (l.set idx { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX }).filterMap fm =
    _root_.Link.Nd.Host.without (l.filterMap fm) (ip6Of o.address)
  induction l generalizing idx with
  | nil => simp at hget
  | cons a tl ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.map_cons, List.nodup_cons] at hnodup
      simp only [List.set_cons_zero, List.filterMap_cons, _root_.Link.Nd.Host.without]
      have htl : (tl.filterMap fm).filter (fun y => y.address != ip6Of a.address) = tl.filterMap fm := by
        rw [List.filter_eq_self]
        intro y hy
        rw [List.mem_filterMap] at hy
        obtain ⟨x, hx, hfx⟩ := hy
        have hne : x.address ≠ a.address := fun e => hnodup.1 (e ▸ List.mem_map_of_mem hx)
        have hne' : ip6Of x.address ≠ ip6Of a.address := fun e => hne (ip6Of_inj e)
        cases hxst : x.state <;> simp [fm, hxst] at hfx <;> cases hfx <;> simp [hne']
      cases host : a.state <;> simp [fm, host, htl]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hne : a.address ≠ o.address := by
        intro e
        have hmem : o ∈ tl := List.mem_of_getElem? hget
        exact hnodup.1 (e ▸ List.mem_map_of_mem hmem)
      have hne' : ip6Of a.address ≠ ip6Of o.address := fun e => hne (ip6Of_inj e)
      simp only [List.set_cons_succ, List.filterMap_cons, _root_.Link.Nd.Host.without]
      have hrec := ih k hget hnodup.2
      unfold _root_.Link.Nd.Host.without at hrec
      cases hast : a.state <;> simp [fm, hast, hne', hrec]

theorem missed_of_dropped_mem {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {dropped live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm (dropped ++ live))
    (hdrop : ∀ x ∈ dropped, q.nd.missedDeadline = true ∨
      ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
        (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val))
    {m : Bool} (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) :
    ∀ x ∈ dropped, m = true := by
  intro x hx
  apply hm.mpr
  rcases hdrop x hx with hmd | ⟨hanyc, hres, hexp⟩
  · exact Or.inl hmd
  · right
    refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, hanyc, hres, hexp⟩)))⟩
    exact hperm.mem_iff.mpr (List.mem_append_left live hx)

/-- Shared StateInv preservation when `found_duplicate` transitions a tentative
address `o` at `at'` to `Duplicate` under `Step.nd`. -/
theorem found_duplicate_stateInv {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (at' : Usize) (o : nd.Own) (dad' : nd.Dad)
    (hat_lt : at'.val < s.nd.own_len.val)
    (ho : s.nd.own.val[at'.val]? = some o)
    (htent : o.state = .Tentative)
    (hs'_eq : s' = { s with
      nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len })
    (hown_val : s'.nd.own.val = s.nd.own.val.set at'.val { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX })
    (hup_len' : s'.owed_up_len.val ≤ 32)
    (hup_ring : (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp =
      _root_.Link.Calls.pushOwedUp (some 16)
        ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
        [readOwedUp (OwedUp.Address (.Duplicate o.address false))])
    {m : Bool} (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) :
    let n' : _root_.Link.Calls.NdState :=
      { q.nd with
        own := _root_.Link.Nd.Host.without q.nd.own (ip6Of o.address)
        owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp
          [.report (.duplicate (ip6Of o.address).toList false)] }
    let q' : _root_.Link.Calls.State :=
      { q.at s.now.val with
        nd := { n' with missedDeadline := n'.missedDeadline || m }
        dups := if q.dups.any (fun p => p.1 == ip6Of o.address) then q.dups
          else q.dups ++ [(ip6Of o.address, false)] }
    q.nd.Ends c (ip6Of o.address) .duplicate n' ∧
    n'.ipv6Disabled = false ∧
    q.nd.tentative (ip6Of o.address) = true ∧
    n'.tentative (ip6Of o.address) = false ∧
    n'.assigned (ip6Of o.address) = false ∧
    StateInv c s' q' := by
  intro n' q'
  have hlen := inv.own_len_le
  have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hat4 : at'.val < 4 := by omega
  have htake_set : s'.nd.own.val.take s'.nd.own_len.val =
      (s.nd.own.val.take s.nd.own_len.val).set at'.val
        { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX } := by
    have h1 : s'.nd.own_len = s.nd.own_len := by rw [hs'_eq]
    rw [h1, hown_val, List.take_set]
  have htake_get : (s.nd.own.val.take s.nd.own_len.val)[at'.val]? = some o := by
    rw [List.getElem?_take_of_lt hat_lt, ho]
  have hown_eq' : n'.own = (s'.nd.own.val.take s'.nd.own_len.val).filterMap fun x =>
      match x.state with
      | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
      | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
      | .Duplicate => none := by
    rw [htake_set, filterMap_set_duplicate _ _ o dad' htake_get inv.own_nodup]
    exact congrArg (fun l => _root_.Link.Nd.Host.without l (ip6Of o.address)) inv.own_eq
  have hmap_addr : (s'.nd.own.val.take s'.nd.own_len.val).map nd.Own.address =
      (s.nd.own.val.take s.nd.own_len.val).map nd.Own.address := by
    rw [htake_set]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map]
      by_cases hi : i = at'.val
      · subst hi
        rw [List.getElem_set_self]
        have h2' : at'.val < (s.nd.own.val.take s.nd.own_len.val).length := by
          simp only [List.length_map] at h2; exact h2
        have hg := List.getElem?_eq_getElem h2'
        rw [htake_get] at hg; cases hg; rfl
      · rw [List.getElem_set_ne (Ne.symm hi)]
  have hnodup' : ((s'.nd.own.val.take s'.nd.own_len.val).map nd.Own.address).Nodup := by
    rw [hmap_addr]; exact inv.own_nodup
  have hends : q.nd.Ends c (ip6Of o.address) .duplicate n' := by
    refine ⟨_root_.Link.Nd.Host.without q.nd.own (ip6Of o.address),
      [.duplicate (ip6Of o.address).toList false], ⟨false, by simp, rfl, rfl⟩, ?_⟩
    simp [n', inv.ipv6_enabled]
  have ht_before : q.nd.tentative (ip6Of o.address) = true := by
    have h := ((own_mem_iff_of_stateInv inv o.address).2 at'.val hat_lt o ho rfl).1 htent
    simp [_root_.Link.Calls.NdState.tentative, h.1]
  have hta_after : n'.tentative (ip6Of o.address) = false ∧ n'.assigned (ip6Of o.address) = false := by
    have hnotmem : ∀ x ∈ n'.own, x.address ≠ ip6Of o.address := by
      intro x hx
      simp only [n', _root_.Link.Nd.Host.without, List.mem_filter, bne_iff_ne] at hx
      exact hx.2
    refine ⟨?_, ?_⟩
    · unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test
      have hfn : n'.own.findSome? (fun x => if x.address = ip6Of o.address then
          match x.status with | .tentative d => some d | .assigned _ => none else none) = none := by
        rw [List.findSome?_eq_none_iff]
        intro x hx; simp [hnotmem x hx]
      exact congrArg Option.isSome hfn
    · unfold _root_.Link.Calls.NdState.assigned
      rw [List.any_eq_false]
      intro x hx; simp [hnotmem x hx]
  have hm_mono : q.nd.missedDeadline = true → m = true := fun h => hm.mpr (Or.inl h)
  have hm_or : (n'.missedDeadline || m) = m := by
    change (q.nd.missedDeadline || m) = m
    cases hq : q.nd.missedDeadline
    · simp
    · simp [hm_mono hq]
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hnot_in_dups : q.dups.any (fun p => p.1 == ip6Of o.address) = false := by
    rw [List.any_eq_false]
    intro p hp
    simp only [beq_iff_eq]
    intro heq
    have hmem := (inv.dups_mem (ip6Of o.address)).mp ⟨p.2, heq ▸ hp⟩
    obtain ⟨o2, ho2m, ho2st, ho2a⟩ := hmem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho2m
    have hj' : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
    have hg2 : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
      rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
    have hij := own_nodup_unique inv.own_nodup hlen hj' hat_lt hg2 ho (ip6Of_inj ho2a)
    subst hij; rw [ho] at hg2; cases hg2; rw [htent] at ho2st; cases ho2st
  have hq'_dups : q'.dups = q.dups ++ [(ip6Of o.address, false)] := by
    simp [q', hnot_in_dups]
  have hinv_fields :
      s'.medium = s.medium ∧ s'.address = s.address ∧ s'.addresses = s.addresses ∧
      s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.keep_ms = s.keep_ms ∧ s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧
      s'.owed_len = s.owed_len ∧ s'.owed_up_start = s.owed_up_start ∧
      s'.now = s.now ∧ s'.due = s.due ∧ s'.unheld_since = s.unheld_since ∧
      s'.arp_due = s.arp_due ∧
      s'.nd.own_len = s.nd.own_len ∧ s'.nd.cache = s.nd.cache ∧
      s'.nd.routers = s.nd.routers ∧ s'.nd.base_reachable_ms = s.nd.base_reachable_ms ∧
      s'.nd.reachable_ms = s.nd.reachable_ms ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
      s'.nd.cur_hop_limit = s.nd.cur_hop_limit ∧ s'.nd.link_mtu = s.nd.link_mtu ∧
      s'.nd.dad_transmits = s.nd.dad_transmits ∧ s'.nd.loopback = s.nd.loopback ∧
      s'.nd.solicitations = s.nd.solicitations ∧ s'.nd.solicit_at = s.nd.solicit_at ∧
      s'.nd.dests = s.nd.dests ∧ s'.nd.enabled = s.nd.enabled ∧
      s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧
      s'.nd.last_rs = s.nd.last_rs ∧ s'.nd.ns_unheld = s.nd.ns_unheld ∧
      s'.nd.dest_next = s.nd.dest_next := by
    rw [hs'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hends, inv.ipv6_enabled, ht_before, hta_after.1, hta_after.2, ?_⟩
  refine
    { medium := hinv_fields.1.trans inv.medium
      bareIp_false := inv.bareIp_false
      maxAddrs4_eq := inv.maxAddrs4_eq
      maxAddrs6_eq := inv.maxAddrs6_eq
      maxOwedUp_eq := inv.maxOwedUp_eq
      maxResolutionOwedUp_eq := inv.maxResolutionOwedUp_eq
      supportsLifetimes_eq := inv.supportsLifetimes_eq
      station_hrd := inv.station_hrd
      station_hw := by rw [hinv_fields.2.1]; exact inv.station_hw
      station_mac := by rw [hinv_fields.2.1]; exact inv.station_mac
      station_active := inv.station_active
      station_promisc := inv.station_promisc
      station_timeout := by rw [hinv_fields.2.2.2.2.2.1]; exact inv.station_timeout
      keep_ms_eq := hinv_fields.2.2.2.2.2.1.trans inv.keep_ms_eq
      transmits_eq := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.transmits_eq
      dad_one := hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans inv.dad_one
      loopback_c := inv.loopback_c
      loopback_s := hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans inv.loopback_s
      timerSlack_eq := inv.timerSlack_eq
      clock_eq := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.1]; simp only [q', hqat]; exact inv.clock_eq
      addrs4_len := by rw [hinv_fields.2.2.2.1]; exact inv.addrs4_len
      addrs4_nodup := by rw [hinv_fields.2.2.1, hinv_fields.2.2.2.1]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hinv_fields.2.2.1, hinv_fields.2.2.2.1]; simp only [q', hqat]; exact inv.addrs4_eq
      nb_nodup := by rw [hinv_fields.2.2.2.2.1]; exact inv.nb_nodup
      nb_resolved_in_table := by
        rw [hinv_fields.2.2.2.2.1, hinv_fields.2.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.2.2.2.1]
        simp only [q', hqat]; exact inv.nb_resolved_in_table
      table_in_nb := by
        rw [hinv_fields.2.2.2.2.1, hinv_fields.2.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.2.2.2.1,
          hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.1]
        simp only [q', hqat]; exact inv.table_in_nb
      table_pro := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.1]; simp only [q', hqat]; exact inv.table_pro
      table_nodup := by simp only [q', hqat]; exact inv.table_nodup
      asked_bound := by
        rw [hinv_fields.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.2.2.2.1]
        simp only [q', hqat]; exact inv.asked_bound
      asked_spacing := by simp only [q', hqat]; exact inv.asked_spacing
      nb_asked_le := by rw [hinv_fields.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
      unheld_le := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
      arp_due_bound := by
        rw [hinv_fields.2.2.2.1, hinv_fields.2.2.2.2.1, hinv_fields.2.2.2.2.2.1,
          hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact inv.arp_due_bound
      nb_want_unicast := by rw [hinv_fields.2.2.2.2.1]; exact inv.nb_want_unicast
      station_broadcasts := by rw [hs'_eq]; exact inv.station_broadcasts
      nb_arp_unresolved_wanted := by rw [hinv_fields.2.2.2.2.1]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by
        rw [hinv_fields.2.2.2.2.1]; simp only [q', hqat]; exact inv.nb_arp_attempts
      nb_arp_waiting := by
        rw [hinv_fields.2.2.2.2.1, hinv_fields.2.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.2.2.2.1]
        simp only [q', hqat]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by
        rw [hinv_fields.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.2.2.2.1]
        simp only [q', hqat]; exact inv.nb_arp_cooldown
      owed_start_lt := by rw [hinv_fields.2.2.2.2.2.2.2.1]; exact inv.owed_start_lt
      owed_len_le := by rw [hinv_fields.2.2.2.2.2.2.2.2.1]; exact inv.owed_len_le
      owed_arp_rel := by
        rw [hinv_fields.2.1, hinv_fields.2.2.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.1,
          hinv_fields.2.2.2.2.2.2.2.2.1]
        simp only [q', hqat]; exact inv.owed_arp_rel
      owed_nd_rel := by
        obtain ⟨dr, lv, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
        refine ⟨dr, lv, hperm, ?_, ?_⟩
        · intro x hx
          left
          have := missed_of_dropped_mem inv hperm hdrop hm x hx
          simp [q', n', hm_or, this]
        · rw [hinv_fields.2.1, hinv_fields.2.2.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.1,
            hinv_fields.2.2.2.2.2.2.2.2.1]
          refine hlive.imp fun out sol hrel => ?_
          have hne_tar : sol.target ≠ ip6Of o.address := by
            intro heq
            have ha := hrel.2.2.2.2.2.2.1
            rw [heq] at ha
            have := ((own_mem_iff_of_stateInv inv o.address).2 at'.val hat_lt o ho rfl).1 htent
            rw [this.2] at ha; cases ha
          have hanyc_eq : (q'.nd.own.any fun x => x.address == sol.target && x.anycast) =
              (q.nd.own.any fun x => x.address == sol.target && x.anycast) := by
            rw [Bool.eq_iff_iff]; simp only [q', n', _root_.Link.Nd.Host.without, List.any_eq_true,
              List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
            constructor
            · rintro ⟨x, ⟨hx, -⟩, h1, h2⟩; exact ⟨x, hx, h1, h2⟩
            · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, ⟨hx, h1.symm ▸ hne_tar⟩, h1, h2⟩
          have hass_eq : q'.nd.assigned sol.target = q.nd.assigned sol.target := by
            rw [Bool.eq_iff_iff]; simp only [q', n', _root_.Link.Calls.NdState.assigned,
              _root_.Link.Nd.Host.without, List.any_eq_true, List.mem_filter, Bool.and_eq_true,
              beq_iff_eq, bne_iff_ne]
            constructor
            · rintro ⟨x, ⟨hx, -⟩, h1, h2⟩; exact ⟨x, hx, h1, h2⟩
            · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, ⟨hx, h1.symm ▸ hne_tar⟩, h1, h2⟩
          unfold NdNaRel at hrel ⊢
          simp only [hanyc_eq, hass_eq] at hrel ⊢
          simpa [q', hqat, n'] using hrel
      owed_up_start_lt := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_start_lt
      owed_up_len_le := hup_len'
      owed_up_eq := by
        rw [hup_ring, ← inv.owed_up_eq]
        simp [q', n', inv.maxOwedUp_eq, readOwedUp, readAddressReport, ip6Of_toList]
      ipv6_enabled := inv.ipv6_enabled
      own_len_le := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.own_len_le
      own_nonzero := by
        intro i hi o' ho'
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hi
        rw [hown_val] at ho'
        by_cases heq : i = at'.val
        · subst heq
          rw [List.getElem?_set_self (by omega)] at ho'; cases ho'
          exact inv.own_nonzero at'.val hat_lt o ho
        · rw [List.getElem?_set_ne (Ne.symm heq)] at ho'
          exact inv.own_nonzero i hi o' ho'
      own_nodup := hnodup'
      own_eq := hown_eq'
      dups_mem := by
        intro a
        rw [hq'_dups]
        constructor
        · rintro ⟨d, hd⟩
          rcases List.mem_append.mp hd with h1 | h2
          · obtain ⟨o2, ho2m, ho2st, ho2a⟩ := (inv.dups_mem a).mp ⟨d, h1⟩
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho2m
            have hj' : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
            have hg2 : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
              rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
            have hne : j ≠ at'.val := by
              intro e; subst e; rw [ho] at hg2; cases hg2; rw [htent] at ho2st; cases ho2st
            have hmem' : (s.nd.own.val.take s.nd.own_len.val)[j]'hj ∈ s'.nd.own.val.take s'.nd.own_len.val := by
              rw [htake_set]
              have hlt' : j < ((s.nd.own.val.take s.nd.own_len.val).set at'.val
                  { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX }).length := by simpa using hj
              have hge := List.getElem_set_ne (l := s.nd.own.val.take s.nd.own_len.val)
                (i := at'.val) (j := j) (a := { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX })
                (Ne.symm hne) hlt'
              rw [← hge]; exact List.getElem_mem hlt'
            exact ⟨_, hmem', ho2st, ho2a⟩
          · simp only [List.mem_singleton, Prod.mk.injEq] at h2
            refine ⟨{ o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX }, ?_, rfl, h2.1.symm⟩
            rw [htake_set]
            have hlt' : at'.val < (s.nd.own.val.take s.nd.own_len.val).length := by
              rw [List.length_take]; omega
            have hmem_s := List.getElem_mem (l := (s.nd.own.val.take s.nd.own_len.val).set at'.val
              { o with dad := dad', state := .Duplicate, deadline := core.num.U64.MAX })
              (n := at'.val) (by simpa using hlt')
            simpa [List.getElem_set_self] using hmem_s
        · rintro ⟨o2, ho2m, ho2st, ho2a⟩
          rw [htake_set] at ho2m
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem ho2m
          have hj_len : j < (s.nd.own.val.take s.nd.own_len.val).length := by simpa using hj
          by_cases hja : j = at'.val
          · subst hja
            rw [List.getElem_set_self] at hjeq
            subst hjeq
            exact ⟨false, List.mem_append_right _ (List.mem_singleton.mpr (Prod.ext ho2a.symm rfl))⟩
          · rw [List.getElem_set_ne (Ne.symm hja)] at hjeq
            subst hjeq
            obtain ⟨d, hd⟩ := (inv.dups_mem a).mpr ⟨_, List.getElem_mem hj_len, ho2st, ho2a⟩
            exact ⟨d, List.mem_append_left _ hd⟩
      dups_false := by
        intro p hp
        rw [hq'_dups] at hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact inv.dups_false p h1
        · simp only [List.mem_singleton] at h2; subst h2; rfl
      own_dad_inv := by
        intro i hi o' ho' htent'
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hi
        rw [hown_val] at ho'
        by_cases hia : i = at'.val
        · subst hia
          rw [List.getElem?_set_self (by omega)] at ho'; cases ho'; cases htent'
        · rw [List.getElem?_set_ne (Ne.symm hia)] at ho'
          rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.1,
            hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact inv.own_dad_inv i hi o' ho' htent'
      own_refused_inv := by
        intro i hi o' ho' htent'
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hi
        rw [hown_val] at ho'
        by_cases hia : i = at'.val
        · subst hia
          rw [List.getElem?_set_self (by omega)] at ho'; cases ho'; cases htent'
        · rw [List.getElem?_set_ne (Ne.symm hia)] at ho'
          (try rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.1]);
            (try rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
          exact inv.own_refused_inv i hi o' ho' htent'
      active_count_lt := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.active_count_lt
      cache_nodup := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_nodup
      cache_nonmcast := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_nonmcast
      cache_failed := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_failed
      nd_cooldown := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact inv.nd_cooldown
      cache_eq := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_eq
      cache_fields := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.2.2.2.1]
        intro nb hnb hnz
        have hcf := inv.cache_fields nb hnb hnz
        have hdl : cacheDeadline s'.nd nb = cacheDeadline s.nd nb := by
          simp [cacheDeadline, hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rw [hdl]; exact hcf
      owedNs_perm := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.owedNs_perm
      nsTimes_bound := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact inv.nsTimes_bound
      ns_unheld_le := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hinv_fields.2.2.2.2.2.2.2.2.2.2.1]
        exact inv.ns_unheld_le
      cache_spaced_le_since := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_spaced_le_since
      retransChangedAt_le := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_nodup
      routers_eq := by rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_eq
      routers_fields := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hinv_fields.2.2.2.2.2.2.2.2.2.2.1]
        exact inv.routers_fields
      dests_nodup := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.dests_nodup
      dests_nonmcast := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.dests_nonmcast
      dest_next_lt := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.dest_next_lt
      dests_eq := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.dests_eq
      vars_eq := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact inv.vars_eq
      mtu_bounds := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.mtu_bounds
      retrans_bounds := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retrans_bounds
      reachable_bounds := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact inv.reachable_bounds
      enabled_eq := by
        rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact inv.enabled_eq
      enabled_inv := by rw [hs'_eq]; exact inv.enabled_inv
      rs_len := by rw [hs'_eq]; exact inv.rs_len
      rs_last := by rw [hs'_eq]; exact inv.rs_last
      rs_solicit_at := by rw [hs'_eq]; exact inv.rs_solicit_at
      due_bound := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.1,
            hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact inv.due_bound.1
        · intro i hi o' ho' htent'
          rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hi
          rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.1]
          rw [hown_val] at ho'
          by_cases hia : i = at'.val
          · subst hia; rw [List.getElem?_set_self (by omega)] at ho'; cases ho'; cases htent'
          · rw [List.getElem?_set_ne (Ne.symm hia)] at ho'
            exact inv.due_bound.2.1 i hi o' ho' htent'
        · rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.1,
            hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact inv.due_bound.2.2.1
        · rw [hinv_fields.2.2.2.2.2.2.2.2.2.2.2.1,
            hinv_fields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact inv.due_bound.2.2.2 }

/-! ### Step-lifting helpers for `collect` / `nsUnsendable` / `resolve` / `dropUnresolvedNa` -/

theorem overdue_dest_irrel (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (t : Nat) (d : _root_.Link.Nd.Host.DestinationCache) :
    ({ n with dest := d } : _root_.Link.Calls.NdState).Overdue c t ↔ n.Overdue c t := by
  rfl

/-- Actions that owe no solicitation and report no unreachable neighbour
(at most removing the router `a`) create no overdue timer. -/
theorem overdue_of_act_quiet {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {a : _root_.Link.Nd.Ip6} {acts : List _root_.Link.Nd.Host.Action} {cap : Option Nat} {t : Nat}
    (hf : acts.filter (fun x => x == .multicastNs || x == .unicastNs) = [])
    (hu : _root_.Link.Nd.Host.Action.addressUnreachable ∉ acts)
    (h : (n.act a acts cap).Overdue c t) : n.Overdue c t := by
  have hcu : acts.contains .addressUnreachable = false := by simpa using hu
  obtain ⟨hen, hb⟩ := h
  refine ⟨hen, ?_⟩
  rcases _root_.Link.Calls.or5_last hb with ⟨b, d, hb', hlt⟩ | h1 | ⟨x, en, hc, hcase⟩ | ⟨x, act, hm, hlt⟩ |
      ⟨s, hs, hany, hr, hlt⟩
  · right; right; right; right
    refine ⟨b, d, ?_, hlt⟩
    simp only [_root_.Link.Calls.NdState.act] at hb'
    split at hb'
    · by_cases hba : b = a
      · subst hba; simp at hb'
      · simpa [hba] using hb'
    · exact hb'
  · exact Or.inl h1
  · right; left
    refine ⟨x, en, hc, ?_⟩
    simpa [_root_.Link.Calls.NdState.act, hf] using hcase
  · right; right; left
    exact ⟨x, act, by simpa [_root_.Link.Calls.NdState.act, hf] using hm, hlt⟩
  · right; right; right; left
    exact ⟨s, by simpa [_root_.Link.Calls.NdState.act, hu] using hs, hany, hr, hlt⟩

theorem overdue_append_fresh_sol (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (t : Nat) (sol : _root_.Link.Calls.Solicited) (hrec : sol.received = t) :
    ({ n with owedNa := n.owedNa ++ [sol] } : _root_.Link.Calls.NdState).Overdue c t ↔
      n.Overdue c t := by
  unfold _root_.Link.Calls.NdState.Overdue
  constructor
  · rintro ⟨hen, h1 | h2 | h3 | ⟨x, hx, hanyc, hres, hexp⟩ | h5⟩
    · exact ⟨hen, Or.inl h1⟩
    · exact ⟨hen, Or.inr (Or.inl h2)⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
    · rcases List.mem_append.mp hx with hm | hm
      · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hm, hanyc, hres, hexp⟩)))⟩
      · simp only [List.mem_singleton] at hm; subst hm
        rw [hrec] at hexp; unfold _root_.Link.Nd.Host.maxAnycastDelayTime at hexp; omega
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  · rintro ⟨hen, h1 | h2 | h3 | ⟨x, hx, hanyc, hres, hexp⟩ | h5⟩
    · exact ⟨hen, Or.inl h1⟩
    · exact ⟨hen, Or.inr (Or.inl h2)⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, List.mem_append_left _ hx, hanyc, hres, hexp⟩)))⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

/-- Lift a run of `collect` / `nsUnsendable` steps across a `dest` replacement. -/
theorem lift_runs_dest {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (d : _root_.Link.Nd.Host.DestinationCache)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, (∃ a, e = .collect t a) ∨ (∃ a act, e = .nsUnsendable t a act)) :
    Machines.Rfc.Runs
      (fun x => x = { q₁ with nd := { q₁.nd with dest := d } })
      (_root_.Link.Calls.Step c) es
      { q₂ with nd := { q₂.nd with dest := d } } := by
  induction hrun with
  | nil h => subst h; exact .nil rfl
  | snoc hpre hstep ih =>
    have hk_pre : ∀ e ∈ _, (∃ a, e = _root_.Link.Calls.Ev.collect t a) ∨
        (∃ a act, e = _root_.Link.Calls.Ev.nsUnsendable t a act) :=
      fun e he => hkind e (List.mem_append_left _ he)
    have hk_e := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    refine .snoc (ih hk_pre) ?_
    rcases hk_e with ⟨a, rfl⟩ | ⟨a, act, rfl⟩
    · rcases hstep with ⟨hclk, en, m, hca, hreach, hmiss, hq'⟩
      refine ⟨hclk, en, m, hca, hreach, ?_, ?_⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_dest_irrel] using hmiss
      · subst hq'; rfl
    · rcases hstep with ⟨hclk, hen, hmem, hnoa, m, hmiss, hq'⟩
      refine ⟨hclk, hen, hmem, hnoa, m, ?_, ?_⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_dest_irrel] using hmiss
      · subst hq'; rfl

/-- Lift a run of `collect` / `nsUnsendable` / `resolve` / `dropUnresolvedNa`
steps at time `t` across appending a freshly received `sol` (`sol.received = t`)
to `owedNa`. -/
theorem lift_runs_append_sol {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (sol : _root_.Link.Calls.Solicited) (hrec : sol.received = t)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es,
      (∃ a, e = .collect t a) ∨
      (∃ a act, e = .nsUnsendable t a act) ∨
      (∃ a, e = .resolve t a) ∨
      (∃ s0, e = .dropUnresolvedNa t s0)) :
    Machines.Rfc.Runs
      (fun x => x = { q₁ with nd := { q₁.nd with owedNa := q₁.nd.owedNa ++ [sol] } })
      (_root_.Link.Calls.Step c) es
      { q₂ with nd := { q₂.nd with owedNa := q₂.nd.owedNa ++ [sol] } } := by
  induction hrun with
  | nil h => subst h; exact .nil rfl
  | snoc hpre hstep ih =>
    have hk_pre := fun e he => hkind e (List.mem_append_left _ he)
    have hk_e := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    refine .snoc (ih hk_pre) ?_
    rcases hk_e with ⟨a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨a, rfl⟩ | ⟨s0, rfl⟩
    · rcases hstep with ⟨hclk, en, m, hca, hreach, hmiss, hq'⟩
      refine ⟨hclk, en, m, hca, hreach, ?_, ?_⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hmiss
      · subst hq'; rfl
    · rcases hstep with ⟨hclk, hen, hmem, hnoa, m, hmiss, hq'⟩
      refine ⟨hclk, hen, hmem, hnoa, m, ?_, ?_⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hmiss
      · subst hq'; rfl
    · rcases hstep with ⟨hclk, hb, hen, hca, hcool, hunsp, hlb, hmc, m, hmiss, hq'⟩
      refine ⟨hclk, hb, hen, hca, hcool, hunsp, hlb, hmc, m, ?_, ?_⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hmiss
      · subst hq'; rfl
    · rcases hstep with ⟨hclk, hen, pre, post, m, howed, hmiss, hunsp, hinc, ⟨s', hs', hs'u, hs'i⟩, hq'⟩
      rename_i qm qn
      refine ⟨hclk, hen, pre, post ++ [sol], m, ?_, ?_, hunsp, hinc,
        ⟨s', by rw [← List.append_assoc]; exact List.mem_append_left [sol] hs', hs'u, hs'i⟩, ?_⟩
      · simp [howed, List.append_assoc]
      · simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hmiss
      · subst hq'; rcases qm with ⟨⟨_, _, _, _⟩, _, _, _⟩; simp [_root_.Link.Calls.State.at, List.append_assoc]

theorem overdue_after_collect {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {m : Bool}
    (h : ({ n.setEntry t a none false with missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t) :
    n.Overdue c t := by
  rcases h with ⟨hen, h1 | ⟨x, ex, hcx, hbody⟩ | ⟨x, act, hmem, hto⟩ | ⟨s0, hs0, hanyc, hres, hexp⟩ | h5⟩
  · exact ⟨hen, Or.inl h1⟩
  · by_cases hxa : x = a
    · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hcx
    · simp only [_root_.Link.Calls.NdState.setEntry, hxa, ↓reduceIte, false_and] at hcx hbody
      refine ⟨hen, Or.inr (Or.inl ⟨x, ex, hcx, ?_⟩)⟩
      rcases hbody with hdel | ⟨hreach, hnm, hnu, hto⟩
      · exact Or.inl hdel
      · right
        refine ⟨hreach, ?_, ?_, hto⟩
        · intro hm; apply hnm
          rw [List.mem_filter]; exact ⟨hm, by simp [hxa]⟩
        · intro hu; apply hnu
          rw [List.mem_filter]; exact ⟨hu, by simp [hxa]⟩
  · simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem hto
    have hne : x ≠ a := by
      intro hxa; subst hxa
      simp at hmem
    simp only [hne, false_and, ↓reduceIte] at hto
    exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
  · refine ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, hs0, hanyc, ?_, hexp⟩)))⟩
    rcases hres with hunsp | hca
    · exact Or.inl hunsp
    · right
      by_cases hxa : s0.ip.src = a
      · simp [_root_.Link.Calls.NdState.setEntry, hxa] at hca
      · simpa [_root_.Link.Calls.NdState.setEntry, hxa] using hca
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

theorem overdue_after_nsUnsendable {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {act : _root_.Link.Nd.Host.Action} {m : Bool}
    (h : ({ n with
        owedNs := n.owedNs.erase (a, act)
        sent := fun x => if x = a then n.sent x + 1 else n.sent x
        since := fun x => if x = a then t else n.since x
        missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t) :
    n.Overdue c t := by
  rcases h with ⟨hen, h1 | ⟨x, ex, hcx, hbody⟩ | ⟨x, act', hmem, hto⟩ | ⟨s0, hs0, hanyc, hres, hexp⟩ | h5⟩
  · exact ⟨hen, Or.inl h1⟩
  · by_cases hxa : x = a
    · subst hxa
      rcases hbody with ⟨_, hto⟩ | ⟨_, _, _, hto⟩ <;> simp at hto <;> omega
    · simp only [hxa, ↓reduceIte] at hbody
      refine ⟨hen, Or.inr (Or.inl ⟨x, ex, hcx, ?_⟩)⟩
      rcases hbody with hdel | ⟨hreach, hnm, hnu, hto⟩
      · exact Or.inl hdel
      · right
        refine ⟨hreach, ?_, ?_, hto⟩
        · intro hm; apply hnm
          have hne_pair : (x, _root_.Link.Nd.Host.Action.multicastNs) ≠ (a, act) :=
            fun e => hxa (congrArg Prod.fst e)
          exact (List.mem_erase_of_ne hne_pair).mpr hm
        · intro hu; apply hnu
          have hne_pair : (x, _root_.Link.Nd.Host.Action.unicastNs) ≠ (a, act) :=
            fun e => hxa (congrArg Prod.fst e)
          exact (List.mem_erase_of_ne hne_pair).mpr hu
  · have hmem' : (x, act') ∈ n.owedNs := List.mem_of_mem_erase hmem
    by_cases hxa : x = a
    · subst hxa; simp at hto; omega
    · simp only [hxa, ↓reduceIte] at hto
      exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act', hmem', hto⟩))⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, hs0, hanyc, hres, hexp⟩)))⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

/-- The 4th (anycast NA) disjunct of `Overdue`, which is independent of `vars`,
`routers`, `dest`, `ras`, `retransChangedAt`, and `owedUp`. -/
def OverdueAnycastNa (n : _root_.Link.Calls.NdState) (t : Nat) : Prop :=
  n.ipv6Disabled = false ∧
  ∃ s0 ∈ n.owedNa, (n.own.any fun o => o.address == s0.target && o.anycast) = true ∧
    (_root_.Link.Nd.isUnspecified s0.ip.src = true ∨
      (n.cache s0.ip.src).any (·.reach != .incomplete) = true) ∧
    s0.received + _root_.Link.Nd.Host.maxAnycastDelayTime < t

theorem overdue_of_anycastNa {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState} {t : Nat}
    (h : OverdueAnycastNa n t) : n.Overdue c t :=
  ⟨h.1, Or.inr (Or.inr (Or.inr (Or.inl h.2)))⟩

theorem owedNs_reach_compat {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {x : _root_.Link.Nd.Ip6} {ex : _root_.Link.Nd.Host.Entry}
    (hcx : q.nd.cache x = some ex) :
    ((x, _root_.Link.Nd.Host.Action.multicastNs) ∈ q.nd.owedNs → ex.reach = .incomplete) ∧
    ((x, _root_.Link.Nd.Host.Action.unicastNs) ∈ q.nd.owedNs → ex.reach = .probe) := by
  have hfind : ∀ act, (x, act) ∈ q.nd.owedNs →
      ∃ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 ∧ ip6Of nb.address = x ∧
        readSolicit nb.want_ns = some act := by
    intro act hmem
    have hm' := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hm'
    obtain ⟨nb, hnb, hfm⟩ := hm'
    by_cases hnz : nb.address = 0#u128
    · simp [hnz] at hfm
    · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      obtain ⟨a', ha', hx, rfl⟩ := hfm
      exact ⟨nb, hnb, hnz, hx, ha'⟩
  have hnb_eq : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → ip6Of nb.address = x →
      readEntry nb.entry = ex := by
    intro nb hnb hnz hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnb
    have hlen8 : s.nd.cache.val.length = 8 := s.nd.cache.property
    have hi8 : i < 8 := by omega
    rw [inv.cache_eq x] at hcx
    cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = x)) with
    | none => rw [hf] at hcx; cases hcx
    | some nb0 =>
      rw [hf] at hcx; simp only [Option.bind_some] at hcx
      split at hcx
      · cases hcx
      simp only [Option.some.injEq] at hcx
      obtain ⟨hpred, j, hj, hj_eq, _⟩ := List.find?_eq_some_iff_getElem.mp hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpred
      have hj8 : j < 8 := by omega
      have hij : i = j := by
        by_contra hne
        have h1 := inv.cache_nodup i j hi8 hj8 hne _ _
          (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hnz (hj_eq ▸ hpred.1)
        exact h1 (ip6Of_inj (hx.trans (hj_eq ▸ hpred.2).symm))
      subst hij; rw [← hj_eq] at hcx; exact hcx
  refine ⟨?_, ?_⟩
  · intro hm
    obtain ⟨nb, hnb, hnz, hx, hws⟩ := hfind .multicastNs hm
    have hw : nb.want_ns = .Multicast := by cases h : nb.want_ns <;> simp [readSolicit, h] at hws; rfl
    have hcf := inv.cache_fields nb hnb hnz
    have hinc := hcf.2.2.2.2.2.1 hw
    have he := hnb_eq nb hnb hnz hx
    rw [← he]; simp [readEntry, hinc, readReach]
  · intro hu
    obtain ⟨nb, hnb, hnz, hx, hws⟩ := hfind .unicastNs hu
    have hw : nb.want_ns = .Unicast := by cases h : nb.want_ns <;> simp [readSolicit, h] at hws; rfl
    have hcf := inv.cache_fields nb hnb hnz
    have hne_inc := hcf.2.2.2.2.1 hw
    have hip := (hcf.2.2.2.2.2.2.1 (by rw [hw]; intro h; cases h)).2
    have hpr : nb.entry.reach = .Probe := by rcases hip with h | h; exact absurd h hne_inc; exact h
    have he := hnb_eq nb hnb hnz hx
    rw [← he]; simp [readEntry, hpr, readReach]

theorem overdue_after_raLearn_or_na {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {t : Nat} {src : _root_.Link.Nd.Ip6} {slla : Option _root_.Link.Eth.Mac}
    (h : (q.nd.setObservedEntry t src (_root_.Link.Nd.Host.raLearn slla (q.nd.cache src)) false).Overdue c t) :
    q.nd.Overdue c t ∨
    OverdueAnycastNa (q.nd.setObservedEntry t src (_root_.Link.Nd.Host.raLearn slla (q.nd.cache src)) false) t := by
  let e' := _root_.Link.Nd.Host.raLearn slla (q.nd.cache src)
  have he'_reach : ∀ ex, e' = some ex →
      ex.reach = .stale ∨ (∃ ex0, q.nd.cache src = some ex0 ∧ ex0.reach = ex.reach) := by
    intro ex hex
    simp only [e', _root_.Link.Nd.Host.raLearn] at hex
    cases hc : q.nd.cache src with
    | none =>
      rw [hc] at hex
      cases slla with
      | none => simp at hex
      | some m => simp at hex; subst hex; exact Or.inl rfl
    | some en =>
      rw [hc] at hex
      cases slla with
      | none => simp at hex; subst hex; exact Or.inr ⟨en, rfl, rfl⟩
      | some m =>
        simp only at hex
        split at hex
        · cases hex; exact Or.inr ⟨en, rfl, rfl⟩
        · cases hex; exact Or.inl rfl
  rcases h with ⟨hen, h1 | ⟨x, ex, hcx, hbody⟩ | ⟨x, act, hmem, hto⟩ | hna⟩
  · exact Or.inl ⟨hen, Or.inl h1⟩
  · left
    by_cases hxs : x = src
    · subst hxs
      simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, ↓reduceIte, Bool.or_false, true_and] at hcx hbody
      rcases he'_reach ex hcx with hst | ⟨ex0, hcx0, hreq⟩
      · rcases hbody with ⟨hd, _⟩ | ⟨hinc | hpr, _⟩
        · rw [hst] at hd; cases hd
        · rw [hst] at hinc; cases hinc
        · rw [hst] at hpr; cases hpr
      · have hnotmoved : decide ((q.nd.cache x).map (·.reach) ≠ (_root_.Link.Nd.Host.raLearn slla (q.nd.cache x)).map (·.reach)) = false := by
          have hcx'' : _root_.Link.Nd.Host.raLearn slla (some ex0) = some ex := hcx0 ▸ hcx
          simp [hcx0, hcx'', hreq]
        simp only [hnotmoved, ↓reduceIte] at hbody
        refine ⟨hen, Or.inr (Or.inl ⟨x, ex0, hcx0, ?_⟩)⟩
        rcases hbody with ⟨hd, hto⟩ | ⟨hreach, hnm, hnu, hto⟩
        · exact Or.inl ⟨hreq.trans hd, hto⟩
        · right
          have hcompat := owedNs_reach_compat inv hcx0
          refine ⟨by rw [hreq]; exact hreach, ?_, ?_, hto⟩
          · intro hm
            have hinc0 := hcompat.1 hm
            apply hnm; rw [List.mem_filter]; refine ⟨hm, ?_⟩
            simp [hcx, ← hreq, hinc0]
          · intro hu
            have hpr0 := hcompat.2 hu
            apply hnu; rw [List.mem_filter]; refine ⟨hu, ?_⟩
            simp [hcx, ← hreq, hpr0]
    · simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hxs, ↓reduceIte, false_and] at hcx hbody
      refine ⟨hen, Or.inr (Or.inl ⟨x, ex, hcx, ?_⟩)⟩
      rcases hbody with hdel | ⟨hreach, hnm, hnu, hto⟩
      · exact Or.inl hdel
      · right
        refine ⟨hreach, ?_, ?_, hto⟩
        · intro hm; apply hnm; rw [List.mem_filter]; exact ⟨hm, by simp [hxs]⟩
        · intro hu; apply hnu; rw [List.mem_filter]; exact ⟨hu, by simp [hxs]⟩
  · left
    simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem hto
    by_cases hxs : x = src
    · subst hxs
      by_cases hmv : decide ((q.nd.cache x).map (·.reach) ≠ (_root_.Link.Nd.Host.raLearn slla (q.nd.cache x)).map (·.reach)) = true
      · simp only [hmv, Bool.true_or, true_and, ↓reduceIte] at hto
        omega
      · simp only [Bool.not_eq_true] at hmv
        simp only [hmv, Bool.false_or, and_false, ↓reduceIte] at hto
        exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
    · simp only [hxs, false_and, ↓reduceIte] at hto
      exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
  · rcases hna with hna | hro
    · exact Or.inr ⟨hen, hna⟩
    · exact Or.inl ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr hro)))⟩

/-- Lift a run of `collect` / `nsUnsendable` steps at time `t` across RA field
updates (`vars`, `routers`, `dest`, `ras`, `retransChangedAt`, `owedUp`,
`missedDeadline`), preserving `q₂.nd.missedDeadline = true → m2 = true` whenever
every `Overdue` condition in `q₁` is already accounted for by `q₁.nd.missedDeadline`
or `OverdueAnycastNa q₁.nd t`. -/
theorem lift_runs_ra_fields {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (vars' : _root_.Link.Nd.Host.Variables)
    (routers' : _root_.Link.Nd.Ip6 → Option Nat)
    (dest' : _root_.Link.Nd.Host.DestinationCache)
    (ras' : List Nat) (rca' : Nat) (owedUp' : List _root_.Link.Calls.Up)
    (m0 : Bool) (hm0 : q₁.nd.missedDeadline = true → m0 = true)
    (hov1 : q₁.nd.Overdue c t → q₁.nd.missedDeadline = true ∨ OverdueAnycastNa q₁.nd t)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, (∃ a, e = .collect t a) ∨ (∃ a act, e = .nsUnsendable t a act)) :
    ∃ m2 : Bool, (q₂.nd.missedDeadline = true → m2 = true) ∧
      (q₂.nd.Overdue c t → q₂.nd.missedDeadline = true ∨ OverdueAnycastNa q₂.nd t) ∧
      Machines.Rfc.Runs
        (fun x => x = { q₁ with nd := { q₁.nd with
          vars := vars', routers := routers', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m0 } })
        (_root_.Link.Calls.Step c) es
        { q₂ with nd := { q₂.nd with
          vars := vars', routers := routers', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m2 } } := by
  induction hrun with
  | nil h => subst h; exact ⟨m0, hm0, hov1, .nil rfl⟩
  | snoc hpre hstep ih =>
    have hk_pre := fun e he => hkind e (List.mem_append_left _ he)
    have hk_e := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨m1, hm1, hovm, hrun1⟩ := ih hk_pre
    rcases hk_e with ⟨a, rfl⟩ | ⟨a, act, rfl⟩
    · rcases hstep with ⟨hclk, en, m, hca, hreach, hmiss, hq'⟩
      rename_i qm qn
      let qm_ra : _root_.Link.Calls.State := { qm with nd := { qm.nd with
        vars := vars', routers := routers', dest := dest',
        ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m1 } }
      obtain ⟨m2, hm2⟩ := _root_.Link.Calls.exists_missedAt c qm_ra.nd t
      refine ⟨m2, ?_, ?_, .snoc hrun1 ⟨hclk, en, m2, hca, hreach, hm2, ?_⟩⟩
      · intro hqn
        subst hq'
        have hm_t : m = true := hqn
        rcases hmiss.mp hm_t with hmd | hov
        · exact hm2.mpr (Or.inl (hm1 hmd))
        · rcases hovm hov with hmd | hna
          · exact hm2.mpr (Or.inl (hm1 hmd))
          · exact hm2.mpr (Or.inr (overdue_of_anycastNa hna))
      · intro hovn
        subst hq'
        left
        exact hmiss.mpr (Or.inr (overdue_after_collect hovn))
      · subst hq'; rfl
    · rcases hstep with ⟨hclk, hen, hmem, hnoa, m, hmiss, hq'⟩
      rename_i qm qn
      let qm_ra : _root_.Link.Calls.State := { qm with nd := { qm.nd with
        vars := vars', routers := routers', dest := dest',
        ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m1 } }
      obtain ⟨m2, hm2⟩ := _root_.Link.Calls.exists_missedAt c qm_ra.nd t
      refine ⟨m2, ?_, ?_, .snoc hrun1 ⟨hclk, hen, hmem, hnoa, m2, hm2, ?_⟩⟩
      · intro hqn
        subst hq'
        have hm_t : m = true := hqn
        rcases hmiss.mp hm_t with hmd | hov
        · exact hm2.mpr (Or.inl (hm1 hmd))
        · rcases hovm hov with hmd | hna
          · exact hm2.mpr (Or.inl (hm1 hmd))
          · exact hm2.mpr (Or.inr (overdue_of_anycastNa hna))
      · intro hovn
        subst hq'
        left
        exact hmiss.mpr (Or.inr (overdue_after_nsUnsendable hovn))
      · subst hq'; rfl

/-! ## Section 2: Helper-spec dependency bundle `NdRecvDeps` -/

open LinkLayerNdCore in
/-- `NdRecvDeps.drop_oldest_unresolved_spec`: `drop_oldest_unresolved` either leaves the
state alone or removes one queued Resolve advertisement for `destination`; the model side
is the matching `owedNa` element taken out, with no step (the receive path makes its own
`dropUnresolvedNa` step after it has queued the new answer). -/
theorem drop_oldest_unresolved_dep {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (dst : U128) :
    ∃ s', discovery.Link.drop_oldest_unresolved Mem s dst = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      (s' = s ∨
        (s'.owed_len.val + 1 = s.owed_len.val ∧
          ∃ sol pre post m, q.nd.owedNa = pre ++ sol :: post ∧
            _root_.Link.Calls.missedAt c q.nd s.now.val m ∧
            _root_.Link.Nd.isUnspecified sol.ip.src = false ∧
            (q.nd.cache sol.ip.src).all (·.reach == .incomplete) = true ∧
            StateInv c s' { q with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } })) := by
  obtain ⟨s', hdrop, hs'_eq, hs'_st, -, hres0⟩ :=
    drop_oldest_unresolved_pure s dst inv.owed_start_lt inv.owed_len_le
  refine ⟨s', hdrop, hs'_eq, ?_⟩
  rcases hres0 with ⟨-, hsame⟩ | hres
  · exact Or.inl hsame
  right
  obtain ⟨off, out, hoff, htl, -, -, hsplit, hring, hs'_len⟩ : ∃ off out, off < s.owed_len.val ∧
      out.target_link = .Resolve ∧ out.destination = dst ∧
      (∀ i < off, ∀ x, (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[i]? = some x →
        pendingFor dst x = false) ∧
      ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
          Owed.Nd out :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
      ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off ++
          (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1) ∧
      s'.owed_len.val = s.owed_len.val - 1 := by
    exact hres
  have harps : owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    rw [hring]; conv_rhs => rw [hsplit]
    rw [owedArps_append, owedArps_append]; simp [owedArps, List.filterMap_cons]
  have hnds_s : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) =
      owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off) ++
        out :: owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1)) := by
    conv_lhs => rw [hsplit]
    rw [owedNds_append]; simp [owedNds, List.filterMap_cons]
  have hnds_s' : owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take off) ++
        owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (off + 1)) := by
    rw [hring, owedNds_append]
  obtain ⟨dropped, live, hperm, hdrop_inv, hlive⟩ := inv.owed_nd_rel
  rw [hnds_s] at hlive
  obtain ⟨l1, sol, l2, rfl, hl1, hrel_sol, hl2⟩ := list_forall2_split_mid hlive
  have hlive' := list_forall2_append hl1 hl2
  have hsol_mem : sol ∈ q.nd.owedNa :=
    hperm.mem_iff.mpr (List.mem_append_right dropped (List.mem_append_right l1 (List.mem_cons_self ..)))
  obtain ⟨pre, post, hsplit_q⟩ := List.append_of_mem hsol_mem
  have hperm_rem : (pre ++ post).Perm (dropped ++ (l1 ++ l2)) := by
    have h1 : (sol :: (pre ++ post)).Perm q.nd.owedNa := by
      rw [hsplit_q]; exact List.perm_middle.symm
    have h2 : (sol :: (dropped ++ (l1 ++ l2))).Perm (dropped ++ (l1 ++ sol :: l2)) := by
      have ha : dropped ++ (l1 ++ sol :: l2) = (dropped ++ l1) ++ sol :: l2 := by simp [List.append_assoc]
      have hb : dropped ++ (l1 ++ l2) = (dropped ++ l1) ++ l2 := by simp [List.append_assoc]
      rw [ha, hb]; exact List.perm_middle.symm
    exact (List.perm_cons sol).mp ((h1.trans hperm).trans h2.symm)
  obtain ⟨hsrc_nu, hsrc_cache, _⟩ := ndNaRel_resolve_src hrel_sol htl
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  refine ⟨by omega, sol, pre, post, m, hsplit_q, hm, hsrc_nu, hsrc_cache, ?_⟩
  have hnd' : ∃ dropped live,
      (pre ++ post).Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, m = true ∨
        ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val)) ∧
      List.Forall₂ (NdNaRel c { q with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } } s'.address)
        (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live := by
    refine ⟨dropped, l1 ++ l2, hperm_rem, fun x hx => ?_, ?_⟩
    · rcases hdrop_inv x hx with hmd | hrest
      · exact Or.inl (hm.mpr (Or.inl hmd))
      · exact Or.inr hrest
    · have haddr : s'.address = s.address := by rw [hs'_eq]
      rw [hnds_s', haddr]
      exact hlive'.imp fun {o1 o2} h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  have hsf : s'.medium = s.medium ∧ s'.address = s.address ∧ s'.addresses = s.addresses ∧
      s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧ s'.keep_ms = s.keep_ms ∧
      s'.nd = s.nd ∧ s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧
      s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now ∧ s'.due = s.due ∧
      s'.unheld_since = s.unheld_since ∧ s'.arp_due = s.arp_due := by
    rw [hs'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact
    { hinv_m with
      medium := hsf.1.trans inv.medium
      station_hw := by rw [hsf.2.1]; exact inv.station_hw
      station_mac := by rw [hsf.2.1]; exact inv.station_mac
      station_timeout := by rw [hsf.2.2.2.2.2.1]; exact inv.station_timeout
      station_broadcasts := by rw [hs'_eq]; exact inv.station_broadcasts
      nb_arp_unresolved_wanted := by rw [hs'_eq]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by rw [hs'_eq]; exact inv.nb_arp_attempts
      nb_arp_waiting := by rw [hs'_eq]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by rw [hs'_eq]; exact inv.nb_arp_cooldown
      keep_ms_eq := by rw [hsf.2.2.2.2.2.1]; exact inv.keep_ms_eq
      transmits_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.transmits_eq
      dad_one := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dad_one
      loopback_s := by rw [hsf.2.2.2.2.2.2.1]; exact inv.loopback_s
      clock_eq := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
      addrs4_len := by rw [hsf.2.2.2.1]; exact inv.addrs4_len
      addrs4_nodup := by rw [hsf.2.2.1, hsf.2.2.2.1]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hsf.2.2.1, hsf.2.2.2.1]; exact inv.addrs4_eq
      nb_nodup := by rw [hsf.2.2.2.2.1]; exact inv.nb_nodup
      nb_resolved_in_table := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
      table_in_nb := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_in_nb
      table_pro := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
      asked_bound := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
      nb_asked_le := by rw [hsf.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
      unheld_le := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
      arp_due_bound := by rw [hsf.2.2.2.1, hsf.2.2.2.2.1, hsf.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
      nb_want_unicast := by rw [hsf.2.2.2.2.1]; exact inv.nb_want_unicast
      owed_start_lt := hs'_st
      owed_len_le := by have := inv.owed_len_le; omega
      owed_arp_rel := by rw [hsf.2.1, harps]; exact inv.owed_arp_rel
      owed_nd_rel := by simpa [hsf.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1] using hnd'
      owed_up_start_lt := by rw [hsf.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_start_lt
      owed_up_len_le := by rw [hsf.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_len_le
      owed_up_eq := by rw [hsf.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_eq
      own_len_le := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_len_le
      own_nonzero := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_nonzero
      own_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_nodup
      own_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.own_eq
      dups_mem := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dups_mem
      own_dad_inv := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.own_dad_inv
      own_refused_inv := by (try rw [hsf.2.2.2.2.2.2.1]); (try rw [hsf.2.2.2.2.2.2.2.2.2.2.1]); exact inv.own_refused_inv
      active_count_lt := by rw [hsf.2.2.2.2.2.2.1]; exact inv.active_count_lt
      cache_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_nodup
      cache_nonmcast := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_nonmcast
      cache_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_eq
      cache_fields := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_fields
      cache_failed := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_failed
      nd_cooldown := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nd_cooldown
      owedNs_perm := by rw [hsf.2.2.2.2.2.2.1]; exact inv.owedNs_perm
      nsTimes_bound := by rw [hsf.2.2.2.2.2.2.1]; exact inv.nsTimes_bound
      ns_unheld_le := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
      cache_spaced_le_since := by rw [hsf.2.2.2.2.2.2.1]; exact inv.cache_spaced_le_since
      retransChangedAt_le := by rw [hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.routers_nodup
      routers_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.routers_eq
      routers_fields := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_fields
      dests_nodup := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dests_nodup
      dests_nonmcast := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dests_nonmcast
      dest_next_lt := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dest_next_lt
      dests_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.dests_eq
      vars_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.vars_eq
      mtu_bounds := by rw [hsf.2.2.2.2.2.2.1]; exact inv.mtu_bounds
      retrans_bounds := by rw [hsf.2.2.2.2.2.2.1]; exact inv.retrans_bounds
      reachable_bounds := by rw [hsf.2.2.2.2.2.2.1]; exact inv.reachable_bounds
      enabled_eq := by rw [hsf.2.2.2.2.2.2.1]; exact inv.enabled_eq
      enabled_inv := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
      rs_len := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
      rs_last := by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
      rs_solicit_at := by rw [hsf.2.2.2.2.2.2.1]; exact inv.rs_solicit_at
      due_bound := by
        obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
        exact ⟨by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h1,
               by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h2,
               by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h3,
               by rw [hsf.2.2.2.2.2.2.1, hsf.2.2.2.2.2.2.2.2.2.2.2.1]; exact h4⟩ }


/-- A fresh STALE or REACHABLE entry for which the cache has neither a free place nor an
inactive one (native `victim` finds none): native `apply6` leaves the state as it is, and the
model learns the entry and garbage-collects it at once (`collect`, RFC 4861 section 7.3.1:
an entry not in use may be deleted at any time). -/
theorem apply6_no_victim {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (addr : U128) (en : nd.Entry) (confirmed : discovery.Confirmed)
    (hreach : en.reach = .Stale ∨ en.reach = .Reachable)
    (hnorow : ∀ nb ∈ s.nd.cache.val, nb.address ≠ addr)
    (hnov : ∀ nb ∈ s.nd.cache.val,
      ¬ (nb.address = 0#u128 ∨ ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing)))
    (cb : Bool) :
    ∃ q', discovery.Link.apply6 Mem s s.now addr (some en) nd.NO_ACTIONS confirmed = ok s ∧
      Machines.Rfc.Runs (fun x => x =
        { q with nd := ((q.nd.setObservedEntry s.now.val (ip6Of addr) (some (readEntry en)) cb).act
            (ip6Of addr) (readActions nd.NO_ACTIONS)) })
        (_root_.Link.Calls.Step c) [.collect s.now.val (ip6Of addr)] q' ∧
      StateInv c s q' := by
  have hplace : nd.Nd.place Mem s.nd addr = ok 8#usize := by
    obtain ⟨p, hp, hple, -, hplt, -⟩ := LinkLayerNdCore.place_spec s.nd addr
    have hp8 : p = 8#usize := by
      apply UScalar.eq_of_val_eq
      by_contra hne
      have h8 : (8#usize).val = 8 := rfl
      have hlt : p.val < 8 := by omega
      obtain ⟨-, nb, hnb, hna⟩ := hplt hlt
      exact hnorow nb (List.mem_of_getElem? hnb) hna
    rwa [hp8] at hp
  have hvic : nd.Nd.victim Mem s.nd = ok 8#usize := by
    obtain ⟨v, hv, hvle, hvlt, -⟩ := LinkLayerNdCore.victim_spec s.nd
    have hv8 : v = 8#usize := by
      apply UScalar.eq_of_val_eq
      by_contra hne
      have h8 : (8#usize).val = 8 := rfl
      have hlt : v.val < 8 := by omega
      obtain ⟨nb, hnb, hfree⟩ := hvlt hlt
      exact hnov nb (List.mem_of_getElem? hnb) hfree
    rwa [hv8] at hv
  have happ : discovery.Link.apply6 Mem s s.now addr (some en) nd.NO_ACTIONS confirmed = ok s := by
    unfold discovery.Link.apply6
    simp [nd.NO_ACTIONS, hplace, LinkLayerNdCore.cache_len_eq, hvic]
  have hclk : q.arp.clock = s.now.val := inv.clock_eq
  have hq_none : q.nd.cache (ip6Of addr) = none := by
    rw [inv.cache_eq]
    have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of addr)) = none := by
      rw [List.find?_eq_none]
      intro nb hnb h
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
      exact hnorow nb hnb (ip6Of_inj h.2)
    rw [hf]; rfl
  have hns : ∀ p ∈ q.nd.owedNs, p.1 ≠ ip6Of addr := by
    intro p hp heq
    have hm' := inv.owedNs_perm.mem_iff.mp hp
    rw [List.mem_filterMap] at hm'
    obtain ⟨nb, hnb, hfm⟩ := hm'
    by_cases hnz : nb.address = 0#u128
    · simp [hnz] at hfm
    · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff] at hfm
      obtain ⟨a', -, hpe⟩ := hfm
      rw [← hpe] at heq
      exact hnorow nb hnb (ip6Of_inj heq)
  let n1 := (q.nd.setObservedEntry s.now.val (ip6Of addr) (some (readEntry en)) cb).act
    (ip6Of addr) (readActions nd.NO_ACTIONS)
  let q_app : _root_.Link.Calls.State := { q with nd := n1 }
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c n1 s.now.val
  let q' : _root_.Link.Calls.State :=
    { q_app.at s.now.val with nd := { (n1.setEntry s.now.val (ip6Of addr) none false) with missedDeadline := m } }
  have hcache_app : n1.cache (ip6Of addr) = some (readEntry en) := by
    simp [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
  have hstep : _root_.Link.Calls.Step c q_app (.collect s.now.val (ip6Of addr)) q' := by
    refine ⟨by simp [q_app, hclk], readEntry en, m, hcache_app, ?_, hm, rfl⟩
    rcases hreach with h | h <;> simp [readEntry, readReach, h]
  let nX := n1.setEntry s.now.val (ip6Of addr) none false
  have hnd_eq : ({ nX with missedDeadline := m } :
        _root_.Link.Calls.NdState) =
      { q.nd with failedUntil := nX.failedUntil, since := nX.since, sent := nX.sent, missedDeadline := m } := by
    have hcache : nX.cache = q.nd.cache := by
      funext x
      simp only [nX, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
      by_cases hx : x = ip6Of addr
      · subst hx; simp [hq_none]
      · simp [hx]
    have hfilt : ∀ (l : List (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action)), (∀ p ∈ l, p.1 ≠ ip6Of addr) →
        ∀ (G : _root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action → Bool),
          l.filter (fun p => if p.1 = ip6Of addr then G p else true) = l := by
      intro l hl G
      apply List.filter_eq_self.mpr
      intro p hp
      simp [hl p hp]
    have hns_eq : nX.owedNs = q.nd.owedNs := by
      simp only [nX, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, readActions_noActions,
        List.filter_nil, List.map_nil, List.append_nil]
      rw [hfilt _ hns, hfilt _ hns]
    have hrest : nX =
        { q.nd with failedUntil := nX.failedUntil, cache := nX.cache, since := nX.since, sent := nX.sent, owedNs := nX.owedNs } := by
      simp [nX, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, readActions_noActions]
    rw [hrest, hcache, hns_eq]
  have hq'_eq : q' = { q with nd := { q.nd with failedUntil := nX.failedUntil, since := nX.since, sent := nX.sent, missedDeadline := m } } := by
    show ({ q.at s.now.val with nd := { nX with missedDeadline := m } } :
      _root_.Link.Calls.State) = _
    rw [state_at_eq hclk, hnd_eq]
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  refine ⟨q', happ, runs_single hstep, ?_⟩
  rw [hq'_eq]
  exact
    { hinv_m with
      nd_cooldown := inv.nd_cooldown.clearWithoutFailure
        (key := addr) (fun row member _ same _ => (hnorow row member same).elim) (by
          intro address
          by_cases same : address = addr
          · subst address; simp [nX, n1, _root_.Link.Calls.NdState.setObservedEntry,
              _root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act]
          · have different : ip6Of address ≠ ip6Of addr := fun h => same (ip6Of_inj h)
            simp [nX, n1, _root_.Link.Calls.NdState.setObservedEntry,
              _root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act, same, different])
      cache_fields := by
        intro nb hnb hnz
        have hcf := inv.cache_fields nb hnb hnz
        have hne : ip6Of nb.address ≠ ip6Of addr := fun h => hnorow nb hnb (ip6Of_inj h)
        refine ⟨fun hl => ?_, hcf.2.1, fun hl => ?_, hcf.2.2.2⟩
        · simp only [nX, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hne, false_and,
            ↓reduceIte]
          exact hcf.1 hl
        · simp only [nX, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hne, false_and,
            ↓reduceIte]
          exact hcf.2.2.1 hl }

/-- Exact helper-spec bundle linking `LinkLayerNdCore` and `LinkLayerNdWire`
into `LinkLayerNdRecv`. Every field from `LinkLayerNdCore`/`LinkLayerNdWire`
matches its proved theorem signature directly. -/
structure NdRecvDeps (c : _root_.Link.Calls.Config) : Prop where
  owned_spec :
    ∀ (n : ArrayNd), n.own_len.val ≤ 4 →
      ∃ sl, nd.Nd.owned Mem n = ok sl ∧
        sl.val = n.own.val.take n.own_len.val ∧ sl.length = n.own_len.val
  own_place_spec :
    ∀ (n : ArrayNd) (addr : U128), n.own_len.val ≤ 4 →
      ∃ idx, nd.Nd.own_place Mem n addr = ok idx ∧
        idx.val ≤ n.own_len.val ∧
        (∀ j < idx.val, (n.own.val[j]?).map nd.Own.address ≠ some addr) ∧
        (idx.val < n.own_len.val → ∃ o, n.own.val[idx.val]? = some o ∧ o.address = addr)
  listens_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q → ∀ dst : U128,
        nd.Nd.listens Mem s.nd dst =
          ok (decide (_root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) (ip6Of dst)))
  entry_spec :
    ∀ (n : ArrayNd) (addr : U128),
      ∃ r, nd.Nd.entry Mem n addr = ok r ∧
        r = (n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
          (fun nb => if nb.failed then none else some nb.entry)
  resolved_spec :
    ∀ (n : ArrayNd) (addr : U128),
      ∃ r, nd.Nd.resolved Mem n addr = ok r ∧
        r = (n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
          (fun nb => if nb.failed then none else
            match nb.entry.reach with | .Incomplete => none | _ => some nb.entry.link)
  set_dest_pure :
    ∀ (n : ArrayNd) (dst hop : U128),
      n.dest_next.val < 8 → dst ≠ 0#u128 →
      (∀ i j, i < 8 → j < 8 → i ≠ j →
        ∀ d1 d2, n.dests.val[i]? = some d1 → n.dests.val[j]? = some d2 →
          d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination) →
      ∃ (n' : ArrayNd) (at2 : Usize), nd.Nd.set_dest Mem n dst hop = ok n' ∧
        at2.val < 8 ∧
        n' = { n with dests := n'.dests, dest_next := n'.dest_next } ∧
        n'.dest_next.val < 8 ∧
        n'.dests.val = n.dests.val.set at2.val { destination := dst, hop := hop } ∧
        (∀ j < 8, j ≠ at2.val → ∀ d, n.dests.val[j]? = some d → d.destination ≠ dst) ∧
        ((∃ d, n.dests.val[at2.val]? = some d ∧ (d.destination = dst ∨ d.destination = 0#u128)) ∨
          (∃ d, n.dests.val[at2.val]? = some d ∧ d.destination ≠ 0#u128 ∧ d.destination ≠ dst))
  owe_up_spec :
    ∀ (s : ArrayLink) (item : OwedUp),
      s.owed_up_start.val < 32 → s.owed_up_len.val < 16 →
      ∃ s', fictionet_layer_link.Link.owe_up Mem s item = ok (true, s') ∧
        s'.owed_up_start = s.owed_up_start ∧
        s'.owed_up_len.val = s.owed_up_len.val + 1 ∧
        s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
        ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32 =
          ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32 ++ [item]
  owe_up_any_spec :
    ∀ (s : ArrayLink) (item : OwedUp),
      s.owed_up_start.val < 32 → s.owed_up_len.val ≤ 32 →
      ∃ b s', fictionet_layer_link.Link.owe_up Mem s item = ok (b, s') ∧
        s'.owed_up_start = s.owed_up_start ∧
        s'.owed_up_len.val ≤ 32 ∧
        s.owed_up_len.val ≤ s'.owed_up_len.val ∧
        s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
        (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp =
          _root_.Link.Calls.pushOwedUp (some 16)
            ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
            [readOwedUp item]
  drop_oldest_unresolved_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q → ∀ (destination : U128),
      ∃ s', discovery.Link.drop_oldest_unresolved Mem s destination = ok s' ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        (s' = s ∨
          (s'.owed_len.val + 1 = s.owed_len.val ∧
            ∃ sol pre post m, q.nd.owedNa = pre ++ sol :: post ∧
              _root_.Link.Calls.missedAt c q.nd s.now.val m ∧
              _root_.Link.Nd.isUnspecified sol.ip.src = false ∧
              (q.nd.cache sol.ip.src).all (·.reach == .incomplete) = true ∧
              StateInv c s' { q with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }))
  next_due_spec :
    ∀ (s : ArrayLink), s.nd.own_len.val ≤ 4 →
      ∃ d, discovery.Link.next_due Mem s = ok d ∧
        dueBound { s with due := d } ∧
        (d = s.nd.solicit_at ∨
          (∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Tentative ∧ d = o.deadline) ∨
          (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧
            (d = n.deadline ∨ (n.want_ns ≠ .Nothing ∧
              d.val = activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val)))) ∨
          (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ d = r.until))
  found_duplicate_spec :
    ∀ (s : ArrayLink) (at' : Usize) (o : nd.Own),
      at'.val < 4 → s.nd.own.val[at'.val]? = some o →
      s.owed_up_start.val < 32 → s.owed_up_len.val ≤ 32 →
      ∃ s', discovery.Link.found_duplicate Mem s at' = ok s' ∧
        s' = { s with
          nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
          owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
        s'.nd.own.val = s.nd.own.val.set at'.val { o with state := .Duplicate, deadline := core.num.U64.MAX } ∧
        s'.owed_up_len.val ≤ 32 ∧
        (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp =
          _root_.Link.Calls.pushOwedUp (some 16)
            ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
            [readOwedUp (OwedUp.Address (.Duplicate o.address false))]
  refresh_deadlines_spec :
    ∀ (s : ArrayLink), s.nd.own_len.val ≤ 4 →
      ∃ s', discovery.Link.refresh_deadlines Mem s = ok s' ∧
        s' = { s with nd := { s.nd with own := s'.nd.own, cache := s'.nd.cache } } ∧
        (∀ j < 4, ∀ o, s.nd.own.val[j]? = some o →
          ∃ o', s'.nd.own.val[j]? = some o' ∧
            o' = { o with deadline := o'.deadline } ∧
            (j < s.nd.own_len.val ∧ o.state = .Tentative →
              o'.deadline.val = dadDeadlineVal o s.nd.retrans_ms) ∧
            (¬ (j < s.nd.own_len.val ∧ o.state = .Tentative) → o' = o)) ∧
        (∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n →
          ∃ n', s'.nd.cache.val[j]? = some n' ∧
            n' = { n with deadline := n'.deadline } ∧
            (n.address ≠ 0#u128 ∧ n.failed = false → n'.deadline.val = cacheDeadline s.nd n) ∧
            (n.address = 0#u128 ∨ n.failed = true → n' = n))
  router_lifetime_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q → ∀ (router : U128) (seconds : U16),
      router ≠ 0#u128 →
      (∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val) →
      let q_ra : _root_.Link.Calls.State :=
        if seconds = 0#u16 then
          { q with nd := { q.nd with
              routers := fun x => if x = ip6Of router then none else q.nd.routers x
              dest := if (q.nd.routers (ip6Of router)).isSome then q.nd.dest.dropRouter (ip6Of router) else q.nd.dest } }
        else
          { q with nd := { q.nd with
              routers := fun x => if x = ip6Of router then some (s.now.val + 1000 * seconds.val) else q.nd.routers x } }
      ∃ s' es q',
        discovery.Link.router_lifetime Mem s s.now router seconds = ok s' ∧
        s' = { s with
          nd := { s.nd with routers := s'.nd.routers, dests := s'.nd.dests, generation := s'.nd.generation }
          due := s'.due } ∧
        Machines.Rfc.Runs (fun x => x = q_ra) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, ∃ a, e = .collectRouter s.now.val a) ∧
        (∃ m, (q_ra.nd.missedDeadline = true → m = true) ∧
          q' = { q_ra with nd := { q_ra.nd with routers := q'.nd.routers, dest := q'.nd.dest, missedDeadline := m } }) ∧
        StateInv c s' q'
  group_link_spec :
    ∀ (g : U128), ∃ m, nd.group_link g = ok m ∧ macOf m = _root_.Link.Nd.multicastMac (ip6Of g)
  owe_nd_na_writable :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q → ∀ (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited),
        NdNaRel c q s.address out sol →
        ndwire.writable out s.address = ok true
  apply6_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q →
      (q.nd.Overdue c s.now.val → q.nd.missedDeadline = true) →
      ∀ (addr : U128) (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed),
      (after.isSome → addr ≠ 0#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff) →
      (∀ en, after = some en →
        (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → addr ≠ 1#u128) →
      actions.queued ≠ .Unreachable →
      actions.solicit = .Nothing →
      (∀ en, after = some en →
        (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
        ∃ nb ∈ s.nd.cache.val, nb.address = addr ∧ nb.failed = false ∧ nb.entry.reach = en.reach) →
      (∀ en, after = some en → (∀ nb ∈ s.nd.cache.val, nb.address ≠ addr) → actions = nd.NO_ACTIONS) →
      let confBool : Bool := (match confirmed with | .Yes => true | .No => false) &&
        after.any (fun e => match e.reach with | .Reachable => true | _ => false)
      let q_app : _root_.Link.Calls.State :=
        { q with nd :=
            ((q.nd.setObservedEntry s.now.val (ip6Of addr) (after.map readEntry) confBool).act
              (ip6Of addr) (readActions actions)) }
      ∃ s' es q',
        discovery.Link.apply6 Mem s s.now addr after actions confirmed = ok s' ∧
        s' = { s with
          nd := { s.nd with
            cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
            generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
          owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
          owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
        (actions = nd.NO_ACTIONS →
          s'.nd.routers = s.nd.routers ∧ s'.nd.dests = s.nd.dests ∧
          s'.nd.generation = s.nd.generation ∧
          s'.owed_up = s.owed_up ∧ s'.owed_up_len = s.owed_up_len ∧
          s'.owed_len.val ≤ s.owed_len.val ∧
          (TimersQuiescent s →
            (∀ en, after = some en → en.reach = .Stale ∨
              ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
                (fun nb => if nb.failed then none else some nb.entry) = some en0 ∧
                en0.reach = en.reach) →
            TimersQuiescent s')) ∧
        Machines.Rfc.Runs (fun x => x = q_app) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ (∃ act, e = .nsUnsendable s.now.val (ip6Of addr) act)) ∧
        StateInv c s' q'
  resolve6_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q →
      TimersQuiescent s →
      (∃ a, q.nd.assigned a = true) →
      ∀ (addr : U128),
      (q.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true →
      ∃ s' es q',
        discovery.Link.resolve6 Mem s s.now addr = ok s' ∧
        s' = { s with
          nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld, solicit_at := s'.nd.solicit_at }
          due := s'.due } ∧
        (s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ e = .resolve s.now.val (ip6Of addr)) ∧
        (q'.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true ∧
        StateInv c s' q'
  timers_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q →
      s.due.val ≤ s.now.val →
      ∃ s' es q',
        discovery.Link.timers Mem s s.now = ok s' ∧
        s'.now = s.now ∧
        s'.nd.solicitations = s.nd.solicitations ∧
        s'.nd.enabled_at = s.nd.enabled_at ∧
        s'.nd.rs_delay = s.nd.rs_delay ∧
        s'.nd.last_rs = s.nd.last_rs ∧
        (s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
          q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
        StateInv c s' q' ∧
        TimersQuiescent s'
  expire_anycast_owed_spec :
    ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
      StateInv c s q →
      ∃ s' es q',
        discovery.Link.expire_anycast_owed Mem s s.now = ok s' ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_len.val ≤ s.owed_len.val ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        q'.nd.own = q.nd.own ∧ q'.nd.cache = q.nd.cache ∧ q'.nd.routers = q.nd.routers ∧
        q'.nd.dest = q.nd.dest ∧ q'.nd.vars = q.nd.vars ∧ q'.nd.ipv6Disabled = q.nd.ipv6Disabled ∧
        (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
          q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
        StateInv c s' q' ∧
        NoExpiredAnycast s'

/-- Preservation of the 5 Router Solicitation fields needed by `SolicitAtInv`. -/
def RsFieldsPreserved (s s' : ArrayLink) : Prop :=
  s'.nd.solicitations = s.nd.solicitations ∧
  s'.nd.enabled_at = s.nd.enabled_at ∧
  s'.nd.rs_delay = s.nd.rs_delay ∧
  s'.nd.last_rs = s.nd.last_rs ∧
  (s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX)

theorem rsFieldsPreserved_refl (s : ArrayLink) : RsFieldsPreserved s s :=
  ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩

theorem rsFieldsPreserved_trans {s₁ s₂ s₃ : ArrayLink}
    (h1 : RsFieldsPreserved s₁ s₂) (h2 : RsFieldsPreserved s₂ s₃) :
    RsFieldsPreserved s₁ s₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.elim (fun h => h1.2.2.2.2.elim (fun h' => Or.inl (h.trans h')) (fun h' => Or.inr (h.trans h'))) Or.inr⟩

/-- Events produced during ND packet receive/dispatch that preserve `missedDeadline = false`,
`¬ Overdue c t`, and non-expired anycast NAs at `t`. -/
def IsRecvCleanEv (t : Nat) : _root_.Link.Calls.Ev → Prop
  | .nd _ _ t' _ _ _ _ => t' = t
  | .collect t' _ => t' = t
  | .nsUnsendable t' _ _ => t' = t
  | .collectRouter t' _ => t' = t
  | .resolve t' _ => t' = t
  | .dropUnresolvedNa t' _ => t' = t
  | .expireUnresolvedAnycastNa t' _ => t' = t
  | _ => False

private theorem own_any_anycast_of_without (own : List _root_.Link.Nd.Host.OwnAddress)
    (a target : _root_.Link.Nd.Ip6)
    (h : ((_root_.Link.Nd.Host.without own a).any fun o => o.address == target && o.anycast) = true) :
    (own.any fun o => o.address == target && o.anycast) = true := by
  simp only [_root_.Link.Nd.Host.without, List.any_eq_true, List.mem_filter] at h ⊢
  obtain ⟨o, ⟨ho, -⟩, hpred⟩ := h
  exact ⟨o, ho, hpred⟩

private theorem own_any_anycast_of_setTest (own : List _root_.Link.Nd.Host.OwnAddress)
    (a target : _root_.Link.Nd.Ip6) (d : _root_.Link.Nd.Host.Dad)
    (h : ((own.map fun o => if o.address = a then
        match o.status with | .tentative _ => { o with status := .tentative d } | .assigned _ => o
      else o).any fun o => o.address == target && o.anycast) = true) :
    (own.any fun o => o.address == target && o.anycast) = true := by
  simp only [List.any_eq_true, List.mem_map] at h ⊢
  obtain ⟨_, ⟨o, ho, rfl⟩, hpred⟩ := h
  refine ⟨o, ho, ?_⟩
  split at hpred
  · cases hst : o.status <;> rw [hst] at hpred <;> exact hpred
  · exact hpred

private theorem test_of_without_some (own : List _root_.Link.Nd.Host.OwnAddress)
    (a b : _root_.Link.Nd.Ip6) (d : _root_.Link.Nd.Host.Dad)
    (h : ((_root_.Link.Nd.Host.without own a).findSome? fun o => if o.address = b then
      match o.status with | .tentative d' => some d' | .assigned _ => none else none) = some d) :
    (own.findSome? fun o => if o.address = b then
      match o.status with | .tentative d' => some d' | .assigned _ => none else none) = some d ∨
    ∃ o ∈ own, o.address = b ∧ o.status = .tentative d := by
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l1, o, l2, hsplit, hsome, -⟩ := h
  have ho : o ∈ _root_.Link.Nd.Host.without own a := by rw [hsplit]; simp
  rw [_root_.Link.Nd.Host.without, List.mem_filter] at ho
  split at hsome
  · rename_i hab
    cases hst : o.status with
    | assigned _ => rw [hst] at hsome; cases hsome
    | tentative d' =>
      rw [hst] at hsome; cases hsome
      exact Or.inr ⟨o, ho.1, hab, hst⟩
  · cases hsome

private theorem overdue_of_ends_step {c : _root_.Link.Calls.Config} {n n' : _root_.Link.Calls.NdState}
    {a : _root_.Link.Nd.Ip6} {v : _root_.Link.Nd.Host.DadVerdict} {t : Nat}
    (hends : n.Ends c a v n') (hnod : ¬ n.Overdue c t)
    (hnoexp : ∀ sol ∈ n.owedNa, (n.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) :
    ¬ n'.Overdue c t ∧
    (∀ sol ∈ n'.owedNa, (n'.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) := by
  obtain ⟨own', reports, hte, rfl⟩ := hends
  have hown_sub : ∀ o ∈ own', o ∈ n.own ∨
      ∃ o0 ∈ n.own, o0.address = o.address ∧ o0.anycast = o.anycast ∧
        (∀ d, o.status ≠ .tentative d) := by
    intro o ho
    obtain ⟨_, -, -, hown'⟩ := hte
    cases v with
    | unique =>
      dsimp only at hown'; subst hown'
      simp only [List.mem_map] at ho
      obtain ⟨o0, ho0, rfl⟩ := ho
      split
      · exact Or.inr ⟨o0, ho0, rfl, rfl, fun _ h => by cases h⟩
      · exact Or.inl ho0
    | duplicate =>
      dsimp only at hown'; subst hown'
      rw [_root_.Link.Nd.Host.without, List.mem_filter] at ho
      exact Or.inl ho.1
    | pending =>
      dsimp only at hown'; subst hown'
      exact Or.inl ho
  have hnoexp' : ∀ sol ∈ (if (n.ipv6Disabled || reports.any fun | .duplicate _ d => d | _ => false) then [] else n.owedNa),
      ((if (n.ipv6Disabled || reports.any fun | .duplicate _ d => d | _ => false) then
          own'.filter (fun o => match o.status with | .assigned _ => true | .tentative _ => false)
        else own').any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000 := by
    intro sol hsol hany
    split at hsol
    · cases hsol
    · rename_i hndis
      simp only [hndis, ↓reduceIte, List.any_eq_true] at hany
      obtain ⟨o, ho, hpred⟩ := hany
      apply hnoexp sol hsol
      rw [List.any_eq_true]
      rcases hown_sub o ho with hm | ⟨o0, ho0, ha0, hany0, -⟩
      · exact ⟨o, hm, hpred⟩
      · exact ⟨o0, ho0, by rw [ha0, hany0]; exact hpred⟩
  refine ⟨?_, hnoexp'⟩
  intro hov
  obtain ⟨hdis_f, hbody⟩ := hov
  dsimp only at hdis_f
  have hn_en : n.ipv6Disabled = false := by cases h : n.ipv6Disabled <;> simp [h] at hdis_f ⊢
  apply hnod
  refine ⟨hn_en, ?_⟩
  rcases _root_.Link.Calls.or5_last hbody with h5 | ⟨x, d, htx, hdt⟩ | ⟨x, en, hcx, hor⟩ | ⟨x, act, hm, hlt⟩ | ⟨sol, hsol, hany, -, hgt⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  · left
    have htx' : ({ n with own := own' }.test x) = some d := by
      simpa [_root_.Link.Calls.NdState.test, hdis_f] using htx
    have hmem_o : ∃ o ∈ own', o.address = x ∧ o.status = .tentative d := by
      unfold _root_.Link.Calls.NdState.test at htx'
      dsimp only at htx'
      rw [List.findSome?_eq_some_iff] at htx'
      obtain ⟨_, o, _, hsp, hs, -⟩ := htx'
      split at hs
      · rename_i hax
        cases hst : o.status with
        | assigned _ => rw [hst] at hs; cases hs
        | tentative d' => rw [hst] at hs; cases hs; exact ⟨o, by rw [hsp]; simp, hax, hst⟩
      · cases hs
    obtain ⟨o, ho, hox, host⟩ := hmem_o
    have htest_n : n.test x = some d := by
      obtain ⟨_, -, -, hown'⟩ := hte
      cases v with
      | unique =>
        dsimp only at hown'; subst hown'
        unfold _root_.Link.Calls.NdState.test at htx' ⊢
        have hxa : x ≠ a := by
          intro h; subst h
          simp only [List.mem_map] at ho
          obtain ⟨o0, -, ho0_eq⟩ := ho
          by_cases h0a : o0.address = x
          · simp only [h0a, ↓reduceIte] at ho0_eq; rw [← ho0_eq] at host; cases host
          · simp only [h0a, ↓reduceIte] at ho0_eq; rw [← ho0_eq] at hox; exact h0a hox
        dsimp only at htx'
        rw [List.findSome?_map] at htx'
        rw [← htx']
        congr 1; funext o; simp only [Function.comp]
        by_cases hoa : o.address = a
        · simp [hoa, hxa.symm]
        · simp [hoa]
      | duplicate =>
        dsimp only at hown'; subst hown'
        unfold _root_.Link.Calls.NdState.test at htx' ⊢
        have hxa : x ≠ a := by
          rw [_root_.Link.Nd.Host.without, List.mem_filter] at ho
          intro h; subst h; simp [hox] at ho
        dsimp only at htx'
        have hfilt : ∀ (l : List _root_.Link.Nd.Host.OwnAddress)
            (f : _root_.Link.Nd.Host.OwnAddress → Option _root_.Link.Nd.Host.Dad),
            (∀ y, y.address = a → f y = none) →
            (_root_.Link.Nd.Host.without l a).findSome? f = l.findSome? f := by
          intro l f hf
          induction l with
          | nil => rfl
          | cons y ys ih =>
            simp only [_root_.Link.Nd.Host.without, List.filter_cons, List.findSome?_cons]
            by_cases hya : y.address = a
            · simp only [hya, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hf y hya]
              exact ih
            · have hbn : (y.address != a) = true := bne_iff_ne.mpr hya
              simp only [hbn, ↓reduceIte, List.findSome?_cons]
              unfold _root_.Link.Nd.Host.without at ih
              rw [ih]
        rw [hfilt] at htx'
        · exact htx'
        · intro y hya; have : y.address ≠ x := fun e => hxa (e.symm.trans hya); simp [this]
      | pending =>
        dsimp only at hown'; subst hown'
        exact htx'
    exact ⟨x, d, htest_n, hdt⟩
  · dsimp only at hcx hor
    simp only [hdis_f, Bool.false_eq_true, ↓reduceIte] at hcx hor
    exact Or.inr (Or.inl ⟨x, en, hcx, hor⟩)
  · dsimp only at hm
    simp only [hdis_f, Bool.false_eq_true, ↓reduceIte] at hm
    exact Or.inr (Or.inr (Or.inl ⟨x, act, hm, hlt⟩))
  · exfalso
    have hle := hnoexp' sol hsol hany
    have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
    omega

private def OwedNsReachCompat (n : _root_.Link.Calls.NdState) : Prop :=
  ∀ a act, (a, act) ∈ n.owedNs →
    (act = .multicastNs → (n.cache a).any (·.reach == .incomplete) = true) ∧
    (act = .unicastNs → (n.cache a).any (·.reach == .probe) = true)

private theorem owedNsReachCompat_setEntry {n : _root_.Link.Calls.NdState} {t : Nat}
    {a : _root_.Link.Nd.Ip6} {after : Option _root_.Link.Nd.Host.Entry} {conf : Bool}
    (h : OwedNsReachCompat n) :
    OwedNsReachCompat (n.setEntry t a after conf) := by
  intro x act hmem
  simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem ⊢
  by_cases hxa : x = a
  · subst hxa
    simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmem ⊢
    constructor
    · intro hact; subst hact
      rcases hmem.2 with ⟨-, hinc⟩ | ⟨habs, -⟩
      · exact hinc
      · cases habs
    · intro hact; subst hact
      rcases hmem.2 with ⟨habs, -⟩ | ⟨-, hpr⟩
      · cases habs
      · exact hpr
  · simp only [hxa, ↓reduceIte]
    exact h x act hmem.1

private theorem naUpdate_actions_mem (router solicited overrides : Bool)
    (tlla : Option _root_.Link.Eth.Mac) (before : Option _root_.Link.Nd.Host.Entry)
    (x : _root_.Link.Nd.Host.Action)
    (hx : x ∈ (_root_.Link.Nd.Host.naUpdate router solicited overrides tlla before).2) :
    x ≠ .multicastNs ∧ x ≠ .unicastNs ∧ x ≠ .addressUnreachable := by
  cases before with
  | none => simp [_root_.Link.Nd.Host.naUpdate] at hx
  | some en0 =>
    obtain ⟨r0, la0, ir0⟩ := en0
    unfold _root_.Link.Nd.Host.naUpdate at hx
    have hdisj : x = .sendQueued ∨ x = .removeRouter := by
      cases r0 <;> cases tlla <;> cases solicited <;> cases overrides <;> cases router <;> cases ir0 <;>
        dsimp only at hx <;> (try split at hx) <;> (try split at hx) <;> simp at hx <;>
        first | exact Or.inl hx | exact Or.inr hx | exact hx | exact hx.symm
    rcases hdisj with rfl | rfl <;> decide

private theorem naUpdate_reach_stable (router solicited overrides : Bool)
    (tlla : Option _root_.Link.Eth.Mac) (before : Option _root_.Link.Nd.Host.Entry)
    (en : _root_.Link.Nd.Host.Entry)
    (h : (_root_.Link.Nd.Host.naUpdate router solicited overrides tlla before).1 = some en) :
    en.reach = .stale ∨ en.reach = .reachable ∨ ∃ en0, before = some en0 ∧ en0.reach = en.reach := by
  cases before with
  | none => simp [_root_.Link.Nd.Host.naUpdate] at h
  | some en0 =>
    obtain ⟨r0, la0, ir0⟩ := en0
    unfold _root_.Link.Nd.Host.naUpdate at h
    have hreach : en.reach = .stale ∨ en.reach = .reachable ∨ en.reach = r0 := by
      have h1 := congrArg (Option.map _root_.Link.Nd.Host.Entry.reach) h
      simp only [Option.map_some] at h1
      cases r0 <;> cases tlla <;> cases solicited <;> cases overrides <;> cases router <;>
        simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true, Bool.true_and,
          Bool.false_and, Bool.not_true, Bool.not_false, ↓reduceIte, Option.isSome_none,
          Option.isSome_some, Option.map_some, Option.some.injEq] at h1 <;>
        (try split at h1) <;> (try split at h1) <;>
        (try simp only [Option.map_some, Option.some.injEq] at h1) <;>
        (try (rw [← h1]; simp))
    rcases hreach with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨⟨r0, la0, ir0⟩, rfl, h3.symm⟩)

private theorem overdue_after_setEntry_stable {c : _root_.Link.Calls.Config}
    {n : _root_.Link.Calls.NdState} {t : Nat} {a : _root_.Link.Nd.Ip6}
    {after : Option _root_.Link.Nd.Host.Entry} {conf : Bool}
    (hnod : ¬ n.Overdue c t) (hcomp : OwedNsReachCompat n)
    (hnoexp : ∀ sol ∈ n.owedNa, (n.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000)
    (hstable : ∀ en, after = some en → en.reach = .stale ∨ en.reach = .reachable ∨
      ∃ en0, n.cache a = some en0 ∧ en0.reach = en.reach) :
    ¬ (n.setEntry t a after conf).Overdue c t := by
  intro hov
  obtain ⟨hen, hbody⟩ := hov
  rcases _root_.Link.Calls.or5_last hbody with h5 | h1 | ⟨x, en, hcx, hor⟩ | ⟨x, act, hmem, hlt⟩ | ⟨sol, hsol, hany, -, hgt⟩
  · exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  · exact hnod ⟨hen, Or.inl h1⟩
  · simp only [_root_.Link.Calls.NdState.setEntry] at hcx hor
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte] at hcx
      rcases hstable en hcx with hst | hrch | ⟨en0, hca0, hr0⟩
      · rcases hor with ⟨h, -⟩ | ⟨h | h, -⟩ <;> rw [hst] at h <;> cases h
      · rcases hor with ⟨h, -⟩ | ⟨h | h, -⟩ <;> rw [hrch] at h <;> cases h
      · apply hnod; refine ⟨hen, Or.inr (Or.inl ⟨x, en0, hca0, ?_⟩)⟩
        have hmv_eq : (n.cache x).map (·.reach) = after.map (·.reach) := by
          rw [hca0, hcx, Option.map_some, Option.map_some, hr0]
        rcases hor with ⟨hd, hlt⟩ | ⟨hact, hnm, hnu, hlt⟩
        · left
          refine ⟨hr0.trans hd, ?_⟩
          cases hc : conf
          · simpa [hmv_eq, hc] using hlt
          · simp [hmv_eq, hc] at hlt; omega
        · right
          have hnm0 : (x, _root_.Link.Nd.Host.Action.multicastNs) ∉ n.owedNs := by
            intro hm
            rcases hact with hinc | hpr
            · apply hnm; rw [List.mem_filter]; exact ⟨hm, by simp [hcx, hinc]⟩
            · have := (hcomp x .multicastNs hm).1 rfl; rw [hca0] at this; simp [hr0, hpr] at this
          have hnu0 : (x, _root_.Link.Nd.Host.Action.unicastNs) ∉ n.owedNs := by
            intro hm
            rcases hact with hinc | hpr
            · have := (hcomp x .unicastNs hm).2 rfl; rw [hca0] at this; simp [hr0, hinc] at this
            · apply hnu; rw [List.mem_filter]; exact ⟨hm, by simp [hcx, hpr]⟩
          refine ⟨hr0 ▸ hact, hnm0, hnu0, ?_⟩
          cases hc : conf
          · simpa [hmv_eq, hc] using hlt
          · simp [hmv_eq, hc] at hlt; omega
    · simp only [hxa, ↓reduceIte, false_and] at hcx hor
      apply hnod; refine ⟨hen, Or.inr (Or.inl ⟨x, en, hcx, ?_⟩)⟩
      rcases hor with ⟨hd, hlt⟩ | ⟨hact, hnm, hnu, hlt⟩
      · exact Or.inl ⟨hd, hlt⟩
      · refine Or.inr ⟨hact, fun hm => hnm (List.mem_filter.mpr ⟨hm, by simp [hxa]⟩),
          fun hm => hnu (List.mem_filter.mpr ⟨hm, by simp [hxa]⟩), hlt⟩
  · simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem hlt
    apply hnod; refine ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, ?_⟩))⟩
    by_cases hxa : x = a
    · subst hxa
      by_cases hmv : ¬ (n.cache x).map (·.reach) = after.map (·.reach) ∨ conf = true
      · simp [hmv] at hlt; omega
      · simpa [hmv] using hlt
    · simp [hxa] at hlt; exact hlt
  · have hle := hnoexp sol hsol hany
    have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
    omega

private theorem test_setTest_ne (n : _root_.Link.Calls.NdState) (target x : _root_.Link.Nd.Ip6)
    (d' : _root_.Link.Nd.Host.Dad) (hne : x ≠ target) :
    (n.setTest target d').test x = n.test x := by
  unfold _root_.Link.Calls.NdState.test _root_.Link.Calls.NdState.setTest
  dsimp only
  rw [List.findSome?_map]
  congr 1; funext o; simp only [Function.comp]
  by_cases hot : o.address = target
  · cases o.status <;> simp [hot, hne.symm]
  · simp [hot]

private theorem test_setTest_eq (n : _root_.Link.Calls.NdState) (target : _root_.Link.Nd.Ip6)
    (d d' : _root_.Link.Nd.Host.Dad) (htest : n.test target = some d) :
    (n.setTest target d').test target = some d' := by
  unfold _root_.Link.Calls.NdState.test at htest ⊢
  unfold _root_.Link.Calls.NdState.setTest
  dsimp only
  have hgen : ∀ l : List _root_.Link.Nd.Host.OwnAddress,
      (l.findSome? fun o => if o.address = target then match o.status with | .tentative d => some d | .assigned _ => none else none) = some d →
      ((l.map fun o => if o.address = target then match o.status with | .tentative _ => { o with status := .tentative d' } | .assigned _ => o else o).findSome?
        fun o => if o.address = target then match o.status with | .tentative d => some d | .assigned _ => none else none) = some d' := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons y ys ih =>
      intro h
      simp only [List.map_cons, List.findSome?_cons] at h ⊢
      by_cases hy : y.address = target
      · cases hys : y.status with
        | assigned _ => simp only [hy, hys, ↓reduceIte] at h ⊢; exact ih h
        | tentative _ => simp [hy, hys]
      · simp only [hy, ↓reduceIte] at h ⊢; exact ih h
  exact hgen n.own htest

private theorem dadOnNs_sent_eq (lb : Bool) (src : _root_.Link.Nd.Ip6) (d : _root_.Link.Nd.Host.Dad) :
    (_root_.Link.Nd.Host.dadOnNs lb src d).1.sent = d.sent := by
  unfold _root_.Link.Nd.Host.dadOnNs
  split
  · rfl
  · dsimp only; split <;> (split <;> rfl)

theorem step_recv_clean_preserves {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q₁ e q₂) (he : IsRecvCleanEv t e)
    (hnm : q₁.nd.missedDeadline = false) (hnod : ¬ q₁.nd.Overdue c t)
    (hcomp : OwedNsReachCompat q₁.nd)
    (hnoexp : ∀ sol ∈ q₁.nd.owedNa, (q₁.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) :
    q₂.nd.missedDeadline = false ∧ ¬ q₂.nd.Overdue c t ∧
    OwedNsReachCompat q₂.nd ∧
    (∀ sol ∈ q₂.nd.owedNa, (q₂.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) := by
  have hm_false_of : ∀ {m : Bool}, _root_.Link.Calls.missedAt c q₁.nd t m → m = false := by
    intro m hm
    cases hm_v : m with
    | false => rfl
    | true =>
      exfalso; rcases hm.mp hm_v with h1 | h2
      · rw [hnm] at h1; cases h1
      · exact hnod h2
  cases e with
  | collect t' a =>
    subst he
    obtain ⟨-, -, m, -, -, hm, rfl⟩ := hstep
    have hmf := hm_false_of hm
    refine ⟨hmf, fun hov => hnod (overdue_after_collect hov),
      owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp⟩
  | nsUnsendable t' a act =>
    subst he
    obtain ⟨-, -, -, -, m, hm, rfl⟩ := hstep
    have hmf := hm_false_of hm
    refine ⟨hmf, fun hov => hnod (overdue_after_nsUnsendable hov), ?_, hnoexp⟩
    intro x act' hmem
    exact hcomp x act' (List.mem_of_mem_erase hmem)
  | collectRouter t' a =>
    subst he
    obtain ⟨-, -, m, hm, rfl⟩ := hstep
    have hmf := hm_false_of hm
    refine ⟨hmf, fun hov => hnod (_root_.Link.Calls.overdue_of_routers_sub c q₁.nd t'
      (fun x => if x = a then none else q₁.nd.routers x) (q₁.nd.dest.dropRouter a)
      (fun x dd h => by split at h <;> first | exact h | cases h) hov), hcomp, hnoexp⟩
  | dropUnresolvedNa t' sol =>
    subst he
    obtain ⟨-, -, pre, post, m, hona, hm, -, -, -, rfl⟩ := hstep
    have hmf := hm_false_of hm
    have hsub : ∀ x ∈ pre ++ post, x ∈ q₁.nd.owedNa := fun x hx => by
      rw [hona]; rcases List.mem_append.mp hx with h | h <;> simp [h]
    refine ⟨hmf, ?_, hcomp, fun s hs ha => hnoexp s (hsub s hs) ha⟩
    intro hov; apply hnod; refine ⟨hov.1, ?_⟩
    rcases _root_.Link.Calls.or5_last hov.2 with h5 | h1 | h2 | h3 | ⟨s, hs, ha, hrest⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hsub s hs, ha, hrest⟩)))
  | expireUnresolvedAnycastNa t' sol =>
    subst he
    obtain ⟨-, -, pre, post, m, hona, hm, -, -, -, -, rfl⟩ := hstep
    have hmf := hm_false_of hm
    have hsub : ∀ x ∈ pre ++ post, x ∈ q₁.nd.owedNa := fun x hx => by
      rw [hona]; rcases List.mem_append.mp hx with h | h <;> simp [h]
    refine ⟨hmf, ?_, hcomp, fun s hs ha => hnoexp s (hsub s hs) ha⟩
    intro hov; apply hnod; refine ⟨hov.1, ?_⟩
    rcases _root_.Link.Calls.or5_last hov.2 with h5 | h1 | h2 | h3 | ⟨s, hs, ha, hrest⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hsub s hs, ha, hrest⟩)))
  | resolve t' a =>
    subst he
    obtain ⟨-, -, -, hnone, -, -, -, -, m, hm, rfl⟩ := hstep
    have hmf := hm_false_of hm
    refine ⟨hmf, ?_, ?_, hnoexp⟩
    · intro hov
      obtain ⟨hen, hbody⟩ := hov
      rcases _root_.Link.Calls.or5_last hbody with h5 | h1 | ⟨x, en, hcx, hor⟩ | ⟨x, act, hmem, hlt⟩ | ⟨s, hs, ha, -, hgt⟩
      · apply hnod; refine ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
        obtain ⟨b, d, hb, hlt⟩ := h5
        refine ⟨b, d, ?_, hlt⟩
        simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, _root_.Link.Nd.Host.nudStep] using hb
      · exact hnod ⟨hen, Or.inl h1⟩
      · simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          _root_.Link.Nd.Host.nudStep] at hcx hor
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte, Option.some.injEq] at hcx
          subst hcx
          rcases hor with ⟨h, -⟩ | ⟨-, hnm_ns, -, -⟩
          · cases h
          · apply hnm_ns; simp
        · simp only [hxa, ↓reduceIte, false_and] at hcx hor
          apply hnod; refine ⟨hen, Or.inr (Or.inl ⟨x, en, hcx, ?_⟩)⟩
          rcases hor with ⟨hd, hlt⟩ | ⟨hact, hnm_ns, hnu_ns, hlt⟩
          · exact Or.inl ⟨hd, hlt⟩
          · refine Or.inr ⟨hact, ?_, ?_, hlt⟩
            · intro hm; apply hnm_ns; simp [List.mem_filter, hm, hxa]
            · intro hm; apply hnu_ns; simp [List.mem_filter, hm, hxa]
      · simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          _root_.Link.Nd.Host.nudStep, List.mem_append, List.mem_filter] at hmem hlt
        rcases hmem with ⟨hm, -⟩ | hm
        · by_cases hxa : x = a
          · subst hxa; simp [hnone] at hlt; omega
          · simp [hxa] at hlt; exact hnod ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hm, hlt⟩))⟩
        · simp only [List.mem_map, List.mem_filter] at hm
          obtain ⟨act', ⟨hact', -⟩, hpair⟩ := hm
          have hxa : x = a := (Prod.mk.inj hpair).1.symm
          subst hxa; simp [hnone] at hlt; omega
      · have hle := hnoexp s hs ha
        have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
        omega
    · intro x act hmem
      simp only [_root_.Link.Calls.NdState.act, _root_.Link.Nd.Host.nudStep, List.mem_append] at hmem ⊢
      rcases hmem with h1 | h2
      · exact owedNsReachCompat_setEntry hcomp x act h1
      · simp only [List.mem_map, List.mem_filter, List.mem_singleton] at h2
        obtain ⟨_, ⟨rfl, -⟩, hpair⟩ := h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        simp [_root_.Link.Calls.NdState.setEntry]
  | nd b f t' ip icmp out dis =>
    subst he
    obtain ⟨-, -, -, -, -, m, hm, hrest⟩ := hstep
    have hmf := hm_false_of hm
    cases out with
    | routerRedirect => cases hrest
    | discard =>
      obtain ⟨-, rfl⟩ := hrest
      exact ⟨hmf, hnod, hcomp, hnoexp⟩
    | accept body os =>
      obtain ⟨n', hacc, -, rfl⟩ := hrest
      cases body with
      | rs =>
        rw [hacc]
        exact ⟨by simp [hnm, hmf], hnod, hcomp, hnoexp⟩
      | ns target =>
        simp only [_root_.Link.Calls.Accepts] at hacc
        cases htest : q₁.nd.test target with
        | some d =>
          rw [htest] at hacc
          dsimp only at hacc
          cases hvr : (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).2 with
          | pending =>
            rw [hvr] at hacc; subst hacc
            refine ⟨by simp [hnm, hmf, _root_.Link.Calls.NdState.setTest], ?_, hcomp,
              fun s hs ha => hnoexp s hs (own_any_anycast_of_setTest _ _ _ _ ha)⟩
            intro hov
            obtain ⟨hen, hbody⟩ := hov
            apply hnod; refine ⟨hen, ?_⟩
            rcases _root_.Link.Calls.or5_last hbody with h5 | ⟨x, dx, htx, hdt⟩ | h2 | h3 | ⟨s, hs, ha, -, hgt⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · left
              dsimp only at htx
              by_cases hxt : x = target
              · subst hxt
                have htx' : (q₁.nd.setTest x (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).1).test x = some dx := htx
                rw [test_setTest_eq q₁.nd x d _ htest] at htx'
                cases htx'
                rw [dadOnNs_sent_eq] at hdt
                exact ⟨x, d, htest, hdt⟩
              · have htx' : (q₁.nd.setTest target (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).1).test x = some dx := htx
                rw [test_setTest_ne q₁.nd target x _ hxt] at htx'
                exact ⟨x, dx, htx', hdt⟩
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exfalso
              have hle := hnoexp s hs (own_any_anycast_of_setTest _ _ _ _ ha)
              have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
              omega
          | unique | duplicate =>
            rw [hvr] at hacc
            have hst_nod : ¬ (q₁.nd.setTest target (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).1).Overdue c t' := by
              intro hov
              obtain ⟨hen, hbody⟩ := hov
              apply hnod; refine ⟨hen, ?_⟩
              rcases _root_.Link.Calls.or5_last hbody with h5 | ⟨x, dx, htx, hdt⟩ | h2 | h3 | ⟨s, hs, ha, -, hgt⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
              · left
                by_cases hxt : x = target
                · subst hxt
                  rw [test_setTest_eq q₁.nd x d _ htest] at htx
                  cases htx
                  rw [dadOnNs_sent_eq] at hdt
                  exact ⟨x, d, htest, hdt⟩
                · rw [test_setTest_ne q₁.nd target x _ hxt] at htx
                  exact ⟨x, dx, htx, hdt⟩
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl h3))
              · exfalso
                have hle := hnoexp s hs (own_any_anycast_of_setTest _ _ _ _ ha)
                have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
                omega
            have hst_noexp : ∀ sol ∈ (q₁.nd.setTest target (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).1).owedNa,
                ((q₁.nd.setTest target (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).1).own.any fun o => o.address == sol.target && o.anycast) = true →
                t' ≤ sol.received + 1000 := fun s hs ha => hnoexp s hs (own_any_anycast_of_setTest _ _ _ _ ha)
            obtain ⟨hnod', hnoexp'⟩ := overdue_of_ends_step hacc hst_nod hst_noexp
            have hmd_n' : n'.missedDeadline = false := by
              obtain ⟨_, _, _, rfl⟩ := hacc; exact hnm
            have hcomp' : OwedNsReachCompat n' := by
              obtain ⟨_, _, _, rfl⟩ := hacc
              intro x act hm
              split at hm
              · cases hm
              · rename_i hndis; simp only [hndis, ↓reduceIte]; exact hcomp x act hm
            refine ⟨by simp [hmd_n', hmf], hnod', hcomp', hnoexp'⟩
        | none =>
          rw [htest] at hacc
          by_cases hass : q₁.nd.assigned target = true
          · simp only [hass, ↓reduceIte] at hacc; subst hacc
            have hstab : ∀ en, _root_.Link.Nd.Host.nsLearn ip.src (_root_.Link.Calls.slla os) (q₁.nd.cache ip.src) = some en →
                en.reach = .stale ∨ en.reach = .reachable ∨ ∃ en0, q₁.nd.cache ip.src = some en0 ∧ en0.reach = en.reach := by
              intro en hns
              unfold _root_.Link.Nd.Host.nsLearn at hns
              split at hns
              · exact Or.inr (Or.inr ⟨en, hns, rfl⟩)
              · cases hs : _root_.Link.Calls.slla os with
                | none => rw [hs] at hns; exact Or.inr (Or.inr ⟨en, hns, rfl⟩)
                | some mac =>
                  cases h0 : q₁.nd.cache ip.src with
                  | none => simp only [hs, h0, Option.some.injEq] at hns; subst hns; exact Or.inl rfl
                  | some en0 =>
                    simp only [hs, h0] at hns
                    split at hns
                    · exact Or.inr (Or.inr ⟨en0, rfl, congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hns)⟩)
                    · cases hns; exact Or.inl rfl
            have hnod_se := overdue_after_setEntry_stable (conf := false) hnod hcomp hnoexp hstab
            have hnoexp' : ∀ sol ∈ q₁.nd.owedNa ++ [⟨t', ip, icmp, target⟩],
                (q₁.nd.own.any fun o => o.address == sol.target && o.anycast) = true → t' ≤ sol.received + 1000 := by
              intro sol hsol ha
              rcases List.mem_append.mp hsol with h1 | h2
              · exact hnoexp sol h1 ha
              · simp only [List.mem_singleton] at h2; subst h2; dsimp only; omega
            refine ⟨by simp [hnm, hmf, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry], ?_,
              owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp'⟩
            intro hov
            rcases _root_.Link.Calls.or5_last hov.2 with h5 | h1 | h2 | h3 | ⟨s, hs, ha, -, hgt⟩
            · exact hnod_se ⟨hov.1, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
            · exact hnod_se ⟨hov.1, Or.inl h1⟩
            · exact hnod_se ⟨hov.1, Or.inr (Or.inl h2)⟩
            · exact hnod_se ⟨hov.1, Or.inr (Or.inr (Or.inl h3))⟩
            · have hle := hnoexp' s hs ha
              have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
              omega
          · simp only [hass, ↓reduceIte] at hacc; subst hacc
            exact ⟨by simp [hnm, hmf], hnod, hcomp, hnoexp⟩
      | na router solicited overrides target =>
        simp only [_root_.Link.Calls.Accepts] at hacc
        cases htest : q₁.nd.test target with
        | some d =>
          rw [htest] at hacc
          obtain ⟨hnod', hnoexp'⟩ := overdue_of_ends_step hacc hnod hnoexp
          have hmd_n' : n'.missedDeadline = false := by obtain ⟨_, _, _, rfl⟩ := hacc; exact hnm
          have hcomp' : OwedNsReachCompat n' := by
            obtain ⟨_, _, _, rfl⟩ := hacc
            intro x act hm
            split at hm
            · cases hm
            · rename_i hndis; simp only [hndis, ↓reduceIte]; exact hcomp x act hm
          exact ⟨by simp [hmd_n', hmf], hnod', hcomp', hnoexp'⟩
        | none =>
          rw [htest] at hacc
          by_cases hass : q₁.nd.assigned target = true
          · simp only [hass, ↓reduceIte] at hacc; subst hacc
            exact ⟨by simp [hnm, hmf], hnod, hcomp, hnoexp⟩
          · simp only [hass, ↓reduceIte] at hacc; subst hacc
            have hnod_se := overdue_after_setEntry_stable
              (conf := solicited && (_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).1.any (·.reach == .reachable))
              hnod hcomp hnoexp
              (naUpdate_reach_stable router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target))
            have hna_act := naUpdate_actions_mem router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)
            have hact_filt : ((_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).2.filter
                fun x => x == .multicastNs || x == .unicastNs) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              obtain ⟨h1, h2, -⟩ := hna_act x hx
              simp [h1, h2]
            have hno_unreach_mem : _root_.Link.Nd.Host.Action.addressUnreachable ∉
                (_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).2 :=
              fun hx => (hna_act _ hx).2.2 rfl
            let n_se := q₁.nd.setObservedEntry t' target
              (_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).1
              (solicited && (_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).1.any (·.reach == .reachable))
            have hnod_se' : ¬ n_se.Overdue c t' := hnod_se
            have hcomp_se : OwedNsReachCompat n_se :=
              owedNsReachCompat_setEntry (t := t')
                (conf := solicited && (_root_.Link.Nd.Host.naUpdate router solicited overrides
                  (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).1.any (·.reach == .reachable)) hcomp
            have hmd_se : n_se.missedDeadline = false := hnm
            have hnoexp_se : ∀ sol ∈ n_se.owedNa, (n_se.own.any fun o => o.address == sol.target && o.anycast) = true → t' ≤ sol.received + 1000 := hnoexp
            change ((n_se.act target (_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).2).missedDeadline || m) = false ∧ _
            refine ⟨by simp [_root_.Link.Calls.NdState.act, hmd_se, hmf], ?_, ?_, ?_⟩
            · intro hov; apply hnod_se'
              exact overdue_of_act_quiet (n := n_se) (a := target) (cap := none) hact_filt hno_unreach_mem hov
            · simpa [OwedNsReachCompat, _root_.Link.Calls.NdState.act, hact_filt, n_se] using hcomp_se
            · simpa [_root_.Link.Calls.NdState.act, hno_unreach_mem, n_se] using hnoexp_se
      | ra hop _ _ lifetime reachable retrans =>
        obtain ⟨sample, vars', -, hvars', rfl⟩ := hacc
        have hstab : ∀ en, _root_.Link.Nd.Host.raLearn (_root_.Link.Calls.slla os) (q₁.nd.cache ip.src) = some en →
            en.reach = .stale ∨ en.reach = .reachable ∨ ∃ en0, q₁.nd.cache ip.src = some en0 ∧ en0.reach = en.reach := by
          intro en hra
          unfold _root_.Link.Nd.Host.raLearn at hra
          cases hs : _root_.Link.Calls.slla os with
          | none =>
            cases h0 : q₁.nd.cache ip.src with
            | none => simp [hs, h0] at hra
            | some en0 => simp [hs, h0] at hra; rw [← hra]; exact Or.inr (Or.inr ⟨en0, rfl, rfl⟩)
          | some mac =>
            cases h0 : q₁.nd.cache ip.src with
            | none => simp [hs, h0] at hra; rw [← hra]; exact Or.inl rfl
            | some en0 =>
              simp only [hs, h0] at hra
              split at hra <;> (cases hra; first | exact Or.inl rfl | exact Or.inr (Or.inr ⟨en0, rfl, rfl⟩))
        have hnod_se := overdue_after_setEntry_stable (conf := false) hnod hcomp hnoexp hstab
        refine ⟨by simp [hnm, hmf, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry], ?_,
          owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp⟩
        intro hov
        have hrouter : ∀ ra rd, (if ra = ip.src then _root_.Link.Nd.Host.routerUpdate t' lifetime (q₁.nd.routers ip.src) else q₁.nd.routers ra) = some rd →
            rd + c.timerSlack < t' → False := by
          intro ra rd hra hrlt
          split at hra
          · revert hra; unfold _root_.Link.Nd.Host.routerUpdate
            cases q₁.nd.routers ip.src <;> dsimp only <;> split <;> intro hra <;> cases hra <;> omega
          · exact hnod_se ⟨hov.1, Or.inr (Or.inr (Or.inr (Or.inr ⟨ra, rd, hra, hrlt⟩)))⟩
        by_cases hrt_eq : vars'.retransTimer = q₁.nd.vars.retransTimer
        · apply hnod_se
          refine ⟨hov.1, ?_⟩
          rcases _root_.Link.Calls.or5_last hov.2 with ⟨ra, rd, hra, hrlt⟩ | ⟨x, d, htx, hdt⟩ | ⟨x, en, hcx, hor⟩ | ⟨x, act, hm, hlt⟩ | ⟨s, hs, ha, -, hgt⟩
          · exact (hrouter ra rd hra hrlt).elim
          · left; refine ⟨x, d, htx, ?_⟩; simpa [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hrt_eq] using hdt
          · right; left; refine ⟨x, en, hcx, ?_⟩; simpa [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hrt_eq] using hor
          · right; right; left; refine ⟨x, act, hm, ?_⟩; simpa [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hrt_eq] using hlt
          · exfalso; have hle := hnoexp s hs ha; have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl; omega
        · rcases _root_.Link.Calls.or5_last hov.2 with ⟨ra, rd, hra, hrlt⟩ | ⟨_, _, _, ⟨_, hlt⟩ | ⟨_, hlt⟩⟩ | ⟨x, en, hcx, ⟨hd, hlt⟩ | ⟨_, _, _, hlt⟩⟩ | ⟨_, _, _, hlt⟩ | ⟨s, hs, ha, -, hgt⟩
          · exact (hrouter ra rd hra hrlt).elim
          · simp [hrt_eq] at hlt; omega
          · simp [hrt_eq] at hlt; omega
          · exact hnod_se ⟨hov.1, Or.inr (Or.inl ⟨x, en, hcx, Or.inl ⟨hd, hlt⟩⟩)⟩
          · simp [hrt_eq] at hlt; omega
          · simp [hrt_eq] at hlt; omega
          · have hle := hnoexp s hs ha; have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl; omega
      | redirect target destination =>
        subst hacc
        have hstab : ∀ en, _root_.Link.Nd.Host.redirectLearn target destination (_root_.Link.Calls.tlla os) (q₁.nd.cache target) = some en →
            en.reach = .stale ∨ en.reach = .reachable ∨ ∃ en0, q₁.nd.cache target = some en0 ∧ en0.reach = en.reach := by
          intro en hrd
          unfold _root_.Link.Nd.Host.redirectLearn at hrd
          cases ht : _root_.Link.Calls.tlla os with
          | none =>
            cases h0 : q₁.nd.cache target with
            | none => simp [ht, h0] at hrd
            | some en0 => simp [ht, h0] at hrd; rw [← hrd]; exact Or.inr (Or.inr ⟨en0, rfl, rfl⟩)
          | some mac =>
            cases h0 : q₁.nd.cache target with
            | none => simp [ht, h0] at hrd; rw [← hrd]; exact Or.inl rfl
            | some en0 =>
              simp only [ht, h0] at hrd
              split at hrd <;> (cases hrd; first | exact Or.inl rfl | exact Or.inr (Or.inr ⟨en0, rfl, rfl⟩))
        have hnod_se := overdue_after_setEntry_stable (conf := false) hnod hcomp hnoexp hstab
        refine ⟨by simp [hnm, hmf, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry], ?_,
          owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp⟩
        intro hov; exact hnod_se hov
  | _ => cases he

theorem runs_recv_clean_preserves {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hclean : ∀ e ∈ es, IsRecvCleanEv t e)
    (hnm : q₁.nd.missedDeadline = false) (hnod : ¬ q₁.nd.Overdue c t)
    (hcomp : OwedNsReachCompat q₁.nd)
    (hnoexp : ∀ sol ∈ q₁.nd.owedNa, (q₁.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) :
    q₂.nd.missedDeadline = false ∧ ¬ q₂.nd.Overdue c t ∧
    OwedNsReachCompat q₂.nd ∧
    (∀ sol ∈ q₂.nd.owedNa, (q₂.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) := by
  induction hrun with
  | nil h => subst h; exact ⟨hnm, hnod, hcomp, hnoexp⟩
  | snoc _ hstep ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun e he => hclean e (List.mem_append_left _ he))
    exact step_recv_clean_preserves hstep (hclean _ (List.mem_append_right _ (List.mem_singleton_self _))) h1 h2 h3 h4

theorem no_expired_of_clean_noExpiredAnycast {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hnoexp : NoExpiredAnycast s)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c s.now.val) :
    ∀ sol ∈ q.nd.owedNa, (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
      s.now.val ≤ sol.received + 1000 := by
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdnil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hxm : x ∈ dropped := by rw [hd]; exact List.mem_cons_self
      rcases hdrop x hxm with hmd | ⟨ha, hres, hgt⟩
      · rw [hnm] at hmd; cases hmd
      · apply hnod
        refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, ha, hres, hgt⟩)))⟩
        exact hperm.symm.subset (List.mem_append_left live hxm)
  rw [hdnil, List.nil_append] at hperm
  intro sol hsol hany
  have hsol_live : sol ∈ live := hperm.subset hsol
  have hfor : ∀ {l1 : List ndwire.NdOut} {l2 : List _root_.Link.Calls.Solicited},
      List.Forall₂ (NdNaRel c q s.address) l1 l2 → ∀ y ∈ l2, ∃ x ∈ l1, NdNaRel c q s.address x y := by
    intro l1 l2 hf
    induction hf with
    | nil => intro _ hy; cases hy
    | cons h _ ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨o, ho, hr⟩ := ih _ hm; exact ⟨o, List.mem_cons_of_mem _ ho, hr⟩
  obtain ⟨out, hout_mem, hrel⟩ := hfor hlive sol hsol_live
  have hany_if := hrel.2.2.2.2.2.1
  simp only [hany, ↓reduceIte] at hany_if
  obtain ⟨t0, ht0, ht0_val⟩ := hany_if
  have hlt := hnoexp out hout_mem t0 ht0
  omega

private theorem active_existing_of_find {s : ArrayLink} {addr : U128} {after : Option nd.Entry}
    (hres : ∀ en, after = some en → en.reach = .Stale ∨ en.reach = .Reachable ∨
      ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
        (fun nb => if nb.failed then none else some nb.entry) = some en0 ∧ en0.reach = en.reach) :
    ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      ∃ nb ∈ s.nd.cache.val, nb.address = addr ∧ nb.failed = false ∧ nb.entry.reach = en.reach := by
  intro en ha hact
  rcases hres en ha with hst | hrch | ⟨en0, hfind, hreq⟩
  · rcases hact with h | h | h <;> rw [hst] at h <;> cases h
  · rcases hact with h | h | h <;> rw [hrch] at h <;> cases h
  · rw [Option.bind_eq_some_iff] at hfind
    obtain ⟨nb, hnb_f, hnb_e⟩ := hfind
    have hlive : nb.failed = false := by
      cases hfl : nb.failed
      · rfl
      · simp [hfl] at hnb_e
    have hnb_e : nb.entry = en0 := by simpa [hlive] using hnb_e
    have hnb_mem := List.mem_of_find?_eq_some hnb_f
    have hnb_pred := List.find?_some hnb_f
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hnb_pred
    exact ⟨nb, hnb_mem, ip6Of_inj hnb_pred.2, hlive, by rw [hnb_e, hreq]⟩

/-! ## Section 3: `owe_nd_spec`, `advertised_spec`, and `redirected_spec` -/

/-- `discovery.Link.owe_nd` queues an NA `out` matching `sol` when `s.owed_len < 8`. -/
theorem owe_nd_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited)
    (hlen : s.owed_len.val < 8)
    (hrel : NdNaRel c q s.address out sol) :
    ∃ s', discovery.Link.owe_nd Mem s out = ok (true, s') ∧
      s' = { s with owed := s'.owed, owed_len := s'.owed_len } ∧
      StateInv c s' { q with nd := { q.nd with owedNa := q.nd.owedNa ++ [sol] } } := by
  unfold discovery.Link.owe_nd
  have hwr := deps.owe_nd_na_writable inv out sol hrel
  rw [hwr, Std.bind_ok]
  simp only [↓reduceIte]
  obtain ⟨s', howe, hst', hlen', hs'_eq, hring'⟩ :=
    LinkLayerArp.owe_spec s (Owed.Nd out) inv.owed_start_lt hlen
  refine ⟨s', howe, hs'_eq, ?_⟩
  have hf : s'.medium = s.medium ∧ s'.address = s.address ∧ s'.addresses = s.addresses ∧
      s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.keep_ms = s.keep_ms ∧ s'.nd = s.nd ∧ s'.owed_start = s.owed_start ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧
      s'.owed_up_len = s.owed_up_len ∧ s'.now = s.now ∧ s'.due = s.due ∧
      s'.unheld_since = s.unheld_since ∧ s'.arp_due = s.arp_due := by
    rw [hs'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine
    { medium := hf.1.trans inv.medium
      bareIp_false := inv.bareIp_false
      maxAddrs4_eq := inv.maxAddrs4_eq
      maxAddrs6_eq := inv.maxAddrs6_eq
      maxOwedUp_eq := inv.maxOwedUp_eq
      maxResolutionOwedUp_eq := inv.maxResolutionOwedUp_eq
      supportsLifetimes_eq := inv.supportsLifetimes_eq
      station_hrd := inv.station_hrd
      station_hw := by rw [hf.2.1]; exact inv.station_hw
      station_mac := by rw [hf.2.1]; exact inv.station_mac
      station_active := inv.station_active
      station_promisc := inv.station_promisc
      station_timeout := by rw [hf.2.2.2.2.2.1]; exact inv.station_timeout
      keep_ms_eq := hf.2.2.2.2.2.1.trans inv.keep_ms_eq
      transmits_eq := by rw [hf.2.2.2.2.2.2.1]; exact inv.transmits_eq
      dad_one := by rw [hf.2.2.2.2.2.2.1]; exact inv.dad_one
      loopback_c := inv.loopback_c
      loopback_s := by rw [hf.2.2.2.2.2.2.1]; exact inv.loopback_s
      timerSlack_eq := inv.timerSlack_eq
      clock_eq := by rw [hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.clock_eq
      addrs4_len := by rw [hf.2.2.2.1]; exact inv.addrs4_len
      addrs4_nodup := by rw [hf.2.2.1, hf.2.2.2.1]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hf.2.2.1, hf.2.2.2.1]; exact inv.addrs4_eq
      nb_nodup := by rw [hf.2.2.2.2.1]; exact inv.nb_nodup
      nb_resolved_in_table := by
        rw [hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_resolved_in_table
      table_in_nb := by
        rw [hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact inv.table_in_nb
      table_pro := by rw [hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.table_pro
      table_nodup := inv.table_nodup
      asked_bound := by rw [hf.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.asked_bound
      asked_spacing := inv.asked_spacing
      nb_asked_le := by rw [hf.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nb_asked_le
      unheld_le := by rw [hf.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.unheld_le
      arp_due_bound := by
        rw [hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv.arp_due_bound
      nb_want_unicast := by rw [hf.2.2.2.2.1]; exact inv.nb_want_unicast
      station_broadcasts := by rw [hs'_eq]; exact inv.station_broadcasts
      nb_arp_unresolved_wanted := by rw [hs'_eq]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by rw [hs'_eq]; exact inv.nb_arp_attempts
      nb_arp_waiting := by rw [hs'_eq]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by rw [hs'_eq]; exact inv.nb_arp_cooldown
      owed_start_lt := by rw [hst']; exact inv.owed_start_lt
      owed_len_le := by omega
      owed_arp_rel := by
        rw [hf.2.1, hring']
        have : owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8 ++ [Owed.Nd out]) =
            owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
          simp [owedArps]
        rw [this]; exact inv.owed_arp_rel
      owed_nd_rel := by
        obtain ⟨dr, lv, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
        refine ⟨dr, lv ++ [sol], ?_, ?_, ?_⟩
        · rw [← List.append_assoc]
          exact hperm.append_right [sol]
        · rw [hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact hdrop
        · rw [hf.2.1, hring']
          have : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8 ++ [Owed.Nd out]) =
              owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) ++ [out] := by
            simp [owedNds]
          rw [this]
          have happ2 : ∀ {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β},
              List.Forall₂ R l1 r1 → List.Forall₂ R l2 r2 → List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
            intro α β R l1 l2 r1 r2 h1 h2
            induction h1 with
            | nil => exact h2
            | cons hx _ ih => exact .cons hx ih
          exact happ2 (hlive.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h)
            (.cons (by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using hrel) .nil)
      owed_up_start_lt := by rw [hf.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_start_lt
      owed_up_len_le := by rw [hf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_len_le
      owed_up_eq := by
        rw [hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1]; exact inv.owed_up_eq
      ipv6_enabled := inv.ipv6_enabled
      own_len_le := by rw [hf.2.2.2.2.2.2.1]; exact inv.own_len_le
      own_nonzero := by rw [hf.2.2.2.2.2.2.1]; exact inv.own_nonzero
      own_nodup := by rw [hf.2.2.2.2.2.2.1]; exact inv.own_nodup
      own_eq := by rw [hf.2.2.2.2.2.2.1]; exact inv.own_eq
      dups_mem := by rw [hf.2.2.2.2.2.2.1]; exact inv.dups_mem
      dups_false := inv.dups_false
      own_dad_inv := by rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.own_dad_inv
      own_refused_inv := by (try rw [hf.2.2.2.2.2.2.1]); (try rw [hf.2.2.2.2.2.2.2.2.2.2.2.1]); exact inv.own_refused_inv
      active_count_lt := by rw [hf.2.2.2.2.2.2.1]; exact inv.active_count_lt
      cache_nodup := by rw [hf.2.2.2.2.2.2.1]; exact inv.cache_nodup
      cache_nonmcast := by rw [hf.2.2.2.2.2.2.1]; exact inv.cache_nonmcast
      cache_failed := by rw [hf.2.2.2.2.2.2.1]; exact inv.cache_failed
      nd_cooldown := by rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.nd_cooldown
      cache_eq := by rw [hf.2.2.2.2.2.2.1]; exact inv.cache_eq
      cache_fields := by rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.cache_fields
      owedNs_perm := by rw [hf.2.2.2.2.2.2.1]; exact inv.owedNs_perm
      nsTimes_bound := by rw [hf.2.2.2.2.2.2.1]; exact inv.nsTimes_bound
      ns_unheld_le := by rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.ns_unheld_le
      cache_spaced_le_since := by rw [hf.2.2.2.2.2.2.1]; exact inv.cache_spaced_le_since
      retransChangedAt_le := by rw [hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hf.2.2.2.2.2.2.1]; exact inv.routers_nodup
      routers_eq := by rw [hf.2.2.2.2.2.2.1]; exact inv.routers_eq
      routers_fields := by rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.routers_fields
      dests_nodup := by rw [hf.2.2.2.2.2.2.1]; exact inv.dests_nodup
      dests_nonmcast := by rw [hf.2.2.2.2.2.2.1]; exact inv.dests_nonmcast
      dest_next_lt := by rw [hf.2.2.2.2.2.2.1]; exact inv.dest_next_lt
      dests_eq := by rw [hf.2.2.2.2.2.2.1]; exact inv.dests_eq
      vars_eq := by rw [hf.2.2.2.2.2.2.1]; exact inv.vars_eq
      mtu_bounds := by rw [hf.2.2.2.2.2.2.1]; exact inv.mtu_bounds
      retrans_bounds := by rw [hf.2.2.2.2.2.2.1]; exact inv.retrans_bounds
      reachable_bounds := by rw [hf.2.2.2.2.2.2.1]; exact inv.reachable_bounds
      enabled_eq := by rw [hf.2.2.2.2.2.2.1]; exact inv.enabled_eq
      enabled_inv := by rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.enabled_inv
      rs_len := by rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_len
      rs_last := by rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.rs_last
      rs_solicit_at := by rw [hf.2.2.2.2.2.2.1]; exact inv.rs_solicit_at
      due_bound := by unfold dueBound; rw [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv.due_bound }

private theorem naUpdate_reach_nonact (router solicited overrides : Bool)
    (tlla : Option _root_.Link.Eth.Mac) (en0 en : _root_.Link.Nd.Host.Entry)
    (hrs : en0.reach = .reachable ∨ en0.reach = .stale)
    (h : (_root_.Link.Nd.Host.naUpdate router solicited overrides tlla (some en0)).1 = some en) :
    en.reach = .reachable ∨ en.reach = .stale := by
  unfold _root_.Link.Nd.Host.naUpdate at h
  cases tlla with
  | none =>
    rcases hrs with hr0 | hr0 <;> cases solicited <;>
      simp only [hr0, Option.isSome_none, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h <;>
      (rw [← h]; simp [hr0])
  | some m =>
    cases hne : (some m != en0.linkAddr) <;> cases overrides <;> cases solicited <;>
      rcases hrs with hr0 | hr0 <;>
      simp only [hr0, hne, Option.isSome_some, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, reduceCtorEq, Option.some.injEq] at h <;>
      (rw [← h]; simp [hr0])

private theorem setEntry_act_missed (n : _root_.Link.Calls.NdState) (t : Nat)
    (a : _root_.Link.Nd.Ip6) (e : Option _root_.Link.Nd.Host.Entry) (conf : Bool)
    (acts : List _root_.Link.Nd.Host.Action) (m : Bool) (hm : n.missedDeadline = true → m = true) :
    { ((n.setObservedEntry t a e conf).act a acts) with
      missedDeadline := ((n.setObservedEntry t a e conf).act a acts).missedDeadline || m } =
    (({ n with missedDeadline := m } : _root_.Link.Calls.NdState).setObservedEntry t a e conf).act a acts := by
  have hm_or : (n.missedDeadline || m) = m := by cases h : n.missedDeadline <;> simp [hm, h]
  simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm_or]

private theorem na_update_after_lb {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (router solicited overrides : Bool) (target : U128)
    (tlla : Option _root_.Link.Eth.Mac) (after : Option nd.Entry) (acts : nd.Actions)
    (hna_eq : (after.map readEntry, readActions acts) =
      _root_.Link.Nd.Host.naUpdate router solicited overrides tlla (q.nd.cache (ip6Of target))) :
    ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → target ≠ 1#u128 := by
  intro en ha hact h1; subst h1
  have hbefore_nonact : ∀ en0, q.nd.cache (ip6Of 1#u128) = some en0 →
      en0.reach = .reachable ∨ en0.reach = .stale := by
    intro en0 hc1
    rw [inv.cache_eq] at hc1
    cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of 1#u128)) with
    | none => rw [hf] at hc1; cases hc1
    | some nb =>
      rw [hf] at hc1; simp only [Option.bind_some] at hc1
      split at hc1
      · cases hc1
      simp only [Option.some.injEq] at hc1
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpred
      have hnb1 : nb.address = 1#u128 := ip6Of_inj hpred.2
      have hcf := inv.cache_fields nb hmem hpred.1
      have hna_lb := hcf.2.2.2.2.2.2.2.1
      rw [← hc1]
      cases hr : nb.entry.reach with
      | Reachable => exact Or.inl (by simp [readEntry, readReach, hr])
      | Stale => exact Or.inr (by simp [readEntry, readReach, hr])
      | Incomplete => exact absurd hnb1 (hna_lb (Or.inl hr))
      | Delay => exact absurd hnb1 (hna_lb (Or.inr (Or.inl hr)))
      | Probe => exact absurd hnb1 (hna_lb (Or.inr (Or.inr hr)))
  have hna_r := congrArg Prod.fst hna_eq
  rw [ha] at hna_r
  cases hc1 : q.nd.cache (ip6Of 1#u128) with
  | none =>
    rw [hc1] at hna_r; simp only [_root_.Link.Nd.Host.naUpdate, Option.map_some] at hna_r; cases hna_r
  | some en0 =>
    have hrs := hbefore_nonact en0 hc1
    rw [hc1] at hna_r
    have hre_not : (readEntry en).reach = .reachable ∨ (readEntry en).reach = .stale :=
      naUpdate_reach_nonact router solicited overrides tlla en0 (readEntry en) hrs hna_r.symm
    simp only [readEntry, readReach] at hre_not
    rcases hact with h | h | h <;> rw [h] at hre_not <;> simp at hre_not

private theorem setEntry_act_ipv6Disabled (n : _root_.Link.Calls.NdState) (t : Nat)
    (a : _root_.Link.Nd.Ip6) (e : Option _root_.Link.Nd.Host.Entry) (conf : Bool)
    (acts : List _root_.Link.Nd.Host.Action) :
    ((n.setObservedEntry t a e conf).act a acts).ipv6Disabled = n.ipv6Disabled := by
  simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]

private theorem accepts_na_cache {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {ip : _root_.Link.Nd.IpFields} {icmp : _root_.Link.Bytes}
    {router solicited overrides : Bool}
    {target : _root_.Link.Nd.Ip6} {os : List _root_.Link.Nd.Option'}
    {e : Option _root_.Link.Nd.Host.Entry} {acts : List _root_.Link.Nd.Host.Action}
    (htest : n.test target = none) (hass : n.assigned target = false)
    (hna : (e, acts) = _root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (n.cache target)) :
    _root_.Link.Calls.Accepts c n t ip icmp (.na router solicited overrides target) os
      ((n.setObservedEntry t target e (solicited && e.any (·.reach == .reachable))).act target acts) := by
  simp only [_root_.Link.Calls.Accepts, htest, hass, Bool.false_eq_true, ↓reduceIte]
  rw [← hna]

private theorem advertised_cache_branch {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (router solicited overrides : Bool) (target : U128)
    (tlla : Option (Std.Array U8 6#usize)) (os : List _root_.Link.Nd.Option')
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
      (.accept (.na router solicited overrides (ip6Of target)) os))
    (htlla : tlla.map macOf = _root_.Link.Calls.tlla os)
    (htest_none : q.nd.test (ip6Of target) = none)
    (hass_false : q.nd.assigned (ip6Of target) = false) :
    ∃ s' es q',
      (do
        let before ← nd.Nd.entry Mem s.nd target
        let (after1, actions) ← nd.na_update router solicited overrides tlla before
        let confirmed ← if solicited then ok discovery.Confirmed.Yes else ok discovery.Confirmed.No
        discovery.Link.apply6 Mem s s.now target after1 actions confirmed) = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      (∀ e ∈ es, IsRecvCleanEv s.now.val e) ∧
      RsFieldsPreserved s s' ∧
      StateInv c s' q' := by
  have htar_nm : target.val / 2 ^ 120 ≠ 0xff :=
    (ip6Of_not_multicast_iff target).mp (receives_accept_na hrec)
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm_mono : q.nd.missedDeadline = true → m = true := fun h => hm.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hcond_nd : q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false :=
    ⟨inv.ipv6_enabled, hident, hnlb, hnmc⟩
  obtain ⟨before, hbefore_ok, hbefore_eq⟩ := deps.entry_spec s.nd target
  have hbefore_map : before.map readEntry = q.nd.cache (ip6Of target) := by
    rw [hbefore_eq, inv.cache_eq]
    cases (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of target))) with
    | none => rfl
    | some nb => cases h : nb.failed <;> simp [h]
  obtain ⟨after, acts, hna_ok, hna_eq, hno_sol, hno_unreach⟩ :=
    na_update_ok router solicited overrides tlla before
  rw [hbefore_map, htlla] at hna_eq
  have hafter_nz : after.isSome → target ≠ 0#u128 ∧ target.val / 2 ^ 120 ≠ 0xff := by
    intro hsome
    refine ⟨?_, htar_nm⟩
    intro h0; subst h0
    have hnone : q.nd.cache (ip6Of 0#u128) = none := by
      rw [inv.cache_eq]
      have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of 0#u128)) = none := by
        rw [List.find?_eq_none]
        intro nb _ h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
        exact h.1 (ip6Of_inj h.2)
      rw [hf]; rfl
    rw [hnone] at hna_eq
    have h1 := congrArg Prod.fst hna_eq
    simp only [_root_.Link.Nd.Host.naUpdate] at h1
    cases h : after <;> simp [h] at hsome h1
  have hafter_lb := na_update_after_lb inv router solicited overrides target (_root_.Link.Calls.tlla os) after acts hna_eq
  have hafter_existing : ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      ∃ nb ∈ s.nd.cache.val, nb.address = target ∧ nb.failed = false ∧ nb.entry.reach = en.reach := by
    apply active_existing_of_find
    intro en ha
    have hreach_inj : ∀ r1 r2 : nd.Reach, readReach r1 = readReach r2 → r1 = r2 := by
      intro r1 r2 h; cases r1 <;> cases r2 <;> simp [readReach] at h <;> rfl
    have h1 := congrArg Prod.fst hna_eq
    rw [ha, Option.map_some] at h1
    rcases naUpdate_reach_stable router solicited overrides (_root_.Link.Calls.tlla os) (q.nd.cache (ip6Of target)) (readEntry en) h1.symm with
      hst | hrch | ⟨en0', hca0, hr0⟩
    · exact Or.inl (hreach_inj en.reach .Stale hst)
    · exact Or.inr (Or.inl (hreach_inj en.reach .Reachable hrch))
    · rw [← hbefore_map, Option.map_eq_some_iff] at hca0
      obtain ⟨en0, hb0, rfl⟩ := hca0
      exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb0], hreach_inj en0.reach en.reach hr0⟩)
  let conf : discovery.Confirmed := if solicited then .Yes else .No
  let q_m : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m } }
  have inv_m : StateInv c s q_m := inv.with_missedDeadline m hm_mono
  obtain ⟨s', es2, q', happ_ok, hs'_eq, _, hrun2, hkind2, inv'⟩ :=
    deps.apply6_spec inv_m (fun h => hm.mpr (Or.inr h)) target after acts conf hafter_nz hafter_lb
      hno_unreach hno_sol hafter_existing (fun en ha hnorow => by
        exfalso
        have hnone : q.nd.cache (ip6Of target) = none := by
          rw [inv.cache_eq]
          have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of target)) = none := by
            rw [List.find?_eq_none]
            intro nb hnb h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
            exact hnorow nb hnb (ip6Of_inj h.2)
          rw [hf]; rfl
        have h1 := congrArg Prod.fst hna_eq
        rw [hnone] at h1
        simp only [_root_.Link.Nd.Host.naUpdate] at h1
        rw [ha] at h1; simp at h1)
  let confBool : Bool := (match conf with | .Yes => true | .No => false) &&
    after.any (fun e => match e.reach with | .Reachable => true | _ => false)
  have hconf_eq : confBool = (solicited && (after.map readEntry).any (·.reach == .reachable)) := by
    have hany : after.any (fun e => match e.reach with | .Reachable => true | _ => false) =
        (after.map readEntry).any (·.reach == .reachable) := by
      cases after with
      | none => rfl
      | some en => cases hr : en.reach <;> simp [readEntry, readReach, hr]
    cases solicited <;> simp [confBool, conf, hany]
  let n_nd : _root_.Link.Calls.NdState :=
    (q.nd.setObservedEntry s.now.val (ip6Of target) (after.map readEntry)
      (solicited && (after.map readEntry).any (·.reach == .reachable))).act
      (ip6Of target) (readActions acts)
  let q_app : _root_.Link.Calls.State :=
    { q_m with nd :=
        ((q_m.nd.setObservedEntry s.now.val (ip6Of target) (after.map readEntry) confBool).act
          (ip6Of target) (readActions acts)) }
  have hnd_eq_qapp :
      { q.at s.now.val with nd := { n_nd with missedDeadline := n_nd.missedDeadline || m } } = q_app := by
    rw [hqat]
    dsimp only [q_app, q_m]
    rw [hconf_eq]
    exact congrArg (fun x => { q with nd := x })
      (setEntry_act_missed q.nd s.now.val (ip6Of target) (after.map readEntry)
        (solicited && (after.map readEntry).any (·.reach == .reachable)) (readActions acts) m hm_mono)
  have hacc_nd : _root_.Link.Calls.Accepts c q.nd s.now.val ip icmp
      (.na router solicited overrides (ip6Of target)) os n_nd :=
    accepts_na_cache htest_none hass_false hna_eq
  have hstep_nd : _root_.Link.Calls.Step c q
      (.nd b f s.now.val ip icmp (.accept (.na router solicited overrides (ip6Of target)) os) false) q_app := by
    refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m, hm, n_nd, hacc_nd, ?_, ?_⟩
    · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
    · rw [Bool.or_false]
      exact setEntry_act_ipv6Disabled q.nd s.now.val (ip6Of target) (after.map readEntry)
        (solicited && (after.map readEntry).any (·.reach == .reachable)) (readActions acts)
    · simp only [_root_.Link.Calls.NdState.tentative, htest_none, Option.isSome_none,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hnd_eq_qapp.symm
  have hsil2 : ∀ e ∈ es2, SilentAt c s.now.val e := by
    intro e he
    rcases hkind2 e he with ⟨a, rfl⟩ | ⟨act, rfl⟩
    · exact nd_step_silent_of_collect
    · exact nd_step_silent_of_nsUnsendable
  let ev_nd := _root_.Link.Calls.Ev.nd b f s.now.val ip icmp
    (.accept (.na router solicited overrides (ip6Of target)) os) false
  have hconf_ok : (if solicited then ok discovery.Confirmed.Yes else ok discovery.Confirmed.No) = ok conf := by
    cases solicited <;> rfl
  have hrun2' : Machines.Rfc.Runs (fun x => x = q_app) (_root_.Link.Calls.Step c) es2 q' := by
    have hruns_eq : ∀ {s1 s2 : _root_.Link.Calls.State}, s1 = s2 →
        Machines.Rfc.Runs (fun x => x = s1) (_root_.Link.Calls.Step c) es2 q' →
        Machines.Rfc.Runs (fun x => x = s2) (_root_.Link.Calls.Step c) es2 q' :=
      fun heq h => heq ▸ h
    refine hruns_eq ?_ hrun2
    dsimp only [q_app, confBool]
    refine congrArg (fun x => { q_m with nd := x }) ?_
    refine congrArg (fun (y : _root_.Link.Calls.NdState) => y.act (ip6Of target) (readActions acts)) ?_
    refine congrArg (fun b => q_m.nd.setObservedEntry s.now.val (ip6Of target) (after.map readEntry) b) ?_
    dsimp only [conf]
    cases solicited <;> (cases after with | none => rfl | some e => cases e.reach <;> rfl)
  refine ⟨s', [ev_nd] ++ es2, q', ?_, runs_append (runs_single hstep_nd) hrun2',
    by rw [List.flatMap_append, flatMap_silent_below hsil2]; rfl,
    by rw [List.flatMap_append, flatMap_silent_above hsil2]; rfl,
    by rw [List.flatMap_append, flatMap_silent_up hsil2]; rfl,
    by rw [List.flatMap_append, flatMap_silent_down hsil2]; rfl, ?_, ?_,
    by rw [hs'_eq]; exact rsFieldsPreserved_refl s, inv'⟩
  · rw [hbefore_ok, Std.bind_ok, hna_ok, bind_ok_pair, hconf_ok, Std.bind_ok]
    exact happ_ok
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
    · exact (hsil2 e h2).2.2.2.2
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; rfl
    · rcases hkind2 e h2 with ⟨a, rfl⟩ | ⟨act, rfl⟩ <;> rfl

/-- Refinement of `discovery.Link.advertised` against `Step.nd (.accept (.na ...) os)`. -/
theorem advertised_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (router solicited overrides : Bool) (target : U128)
    (tlla : Option (Std.Array U8 6#usize)) (os : List _root_.Link.Nd.Option')
    (hup_len : s.owed_up_len.val ≤ 32)
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
      (.accept (.na router solicited overrides (ip6Of target)) os))
    (htlla : tlla.map macOf = _root_.Link.Calls.tlla os) :
    ∃ s' es q',
      discovery.Link.advertised Mem s s.now target (router, solicited, overrides) tlla = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      (∀ e ∈ es, IsRecvCleanEv s.now.val e) ∧
      RsFieldsPreserved s s' ∧
      StateInv c s' q' := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm_mono : q.nd.missedDeadline = true → m = true := fun h => hm.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hcond_nd : q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false :=
    ⟨inv.ipv6_enabled, hident, hnlb, hnmc⟩
  have hcache_branch :=
    advertised_cache_branch deps inv b f ip icmp router solicited overrides target tlla os
      hcarries hrecog hident hnlb hnmc hrec htlla
  unfold discovery.Link.advertised
  obtain ⟨idx, hidx_ok, hidx_le, hidx_ne, hidx_lt⟩ :=
    deps.own_place_spec s.nd target inv.own_len_le
  rw [hidx_ok, Std.bind_ok]
  by_cases hlt : idx < s.nd.own_len
  · simp only [hlt, ↓reduceIte, mem_own_ref, array_as_ref_eq, Std.bind_ok]
    have hlt_val : idx.val < s.nd.own_len.val := by scalar_tac
    obtain ⟨o, ho, ho_addr⟩ := hidx_lt hlt_val
    have hidx_get : Slice.index_usize s.nd.own.to_slice idx = ok o := by
      have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, ho]
    rw [hidx_get, Std.bind_ok]
    cases host : o.state with
    | Tentative =>
      simp only [bind_ok_pair, ↓reduceIte]
      have hidx4 : idx.val < 4 := by have := inv.own_len_le; omega
      obtain ⟨s', hfd_ok, hs'_eq, hown_val, hup_len', hup_ring⟩ :=
        deps.found_duplicate_spec s idx o hidx4 ho inv.owed_up_start_lt hup_len
      obtain ⟨hends, hdis, ht_b, ht_a, ha_a, inv'⟩ :=
        found_duplicate_stateInv inv idx o o.dad hlt_val ho host hs'_eq hown_val hup_len' hup_ring hm
      have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).1 host
      let n' : _root_.Link.Calls.NdState :=
        { q.nd with
          own := _root_.Link.Nd.Host.without q.nd.own (ip6Of o.address)
          owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp
            [.report (.duplicate (ip6Of o.address).toList false)] }
      let q' : _root_.Link.Calls.State :=
        { q.at s.now.val with
          nd := { n' with missedDeadline := n'.missedDeadline || m }
          dups := if q.dups.any (fun p => p.1 == ip6Of o.address) then q.dups
            else q.dups ++ [(ip6Of o.address, false)] }
      have hstep_nd : _root_.Link.Calls.Step c q
          (.nd b f s.now.val ip icmp (.accept (.na router solicited overrides (ip6Of target)) os) false) q' := by
        refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m, hm, n', ?_, ?_, ?_⟩
        · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
        · simp only [_root_.Link.Calls.Accepts, hta.1, _root_.Link.Nd.Host.dadOnNa]
          rw [← ho_addr]; exact hends
        · simp [n', inv.ipv6_enabled]
        · simp only [ho_addr, inv.ipv6_enabled] at ht_b ht_a ha_a ⊢
          simp [q', n', ht_b, ht_a, ha_a, hdis, ho_addr, inv.ipv6_enabled]
      refine ⟨s', [.nd b f s.now.val ip icmp (.accept (.na router solicited overrides (ip6Of target)) os) false], q',
        hfd_ok, runs_single hstep_nd, rfl, rfl, rfl, rfl, ?_, ?_,
        by rw [hs'_eq]; exact rsFieldsPreserved_refl s, inv'⟩
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
      · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
    | Assigned =>
      simp only [bind_ok_pair, Bool.false_eq_true, ↓reduceIte]
      simp only [Std.bind_ok, ↓reduceIte]
      have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).2.1 host
      have hm_or : (q.nd.missedDeadline || m) = m := by
        cases hqm : q.nd.missedDeadline
        · simp
        · simp [hm_mono hqm]
      let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m } }
      have hstep_nd : _root_.Link.Calls.Step c q
          (.nd b f s.now.val ip icmp (.accept (.na router solicited overrides (ip6Of target)) os) false) q' := by
        refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m, hm, q.nd, ?_, ?_, ?_⟩
        · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
        · simp only [_root_.Link.Calls.Accepts, hta.1, hta.2, ↓reduceIte]
        · simp
        · simp [q', hqat, _root_.Link.Calls.NdState.tentative, hta.1, hm_or]
      refine ⟨s, [.nd b f s.now.val ip icmp (.accept (.na router solicited overrides (ip6Of target)) os) false], q',
        rfl, runs_single hstep_nd, rfl, rfl, rfl, rfl, ?_, ?_, rsFieldsPreserved_refl s,
        inv.with_missedDeadline m hm_mono⟩
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
      · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
    | Duplicate =>
      simp only [bind_ok_pair, Bool.false_eq_true, ↓reduceIte]
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).2.2 host
      exact hcache_branch hta.1 hta.2
  · simp only [hlt, ↓reduceIte]
    have hge : idx.val = s.nd.own_len.val := by scalar_tac
    have hnone_both : q.nd.test (ip6Of target) = none ∧ q.nd.assigned (ip6Of target) = false := by
      apply (own_mem_iff_of_stateInv inv target).1.mpr
      intro i hi o ho ha
      have hne := hidx_ne i (by omega)
      rw [ho] at hne; exact absurd ha (by simpa using hne)
    exact hcache_branch hnone_both.1 hnone_both.2

/-- Refinement of `discovery.Link.redirected` against `Step.nd (.accept (.redirect ...) os)`. -/
theorem redirected_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (target destination : U128)
    (tlla : Option (Std.Array U8 6#usize)) (os : List _root_.Link.Nd.Option')
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
      (.accept (.redirect (ip6Of target) (ip6Of destination)) os))
    (htlla : tlla.map macOf = _root_.Link.Calls.tlla os) :
    ∃ s' es q',
      discovery.Link.redirected Mem s s.now target destination tlla = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      (∀ e ∈ es, IsRecvCleanEv s.now.val e) ∧
      RsFieldsPreserved s s' ∧
      StateInv c s' q' := by
  obtain ⟨_, hdst_nm_b, htar_ll_or_eq, hfh⟩ := receives_accept_redirect hrec
  have hdest_some : q.nd.dest (ip6Of destination) = some ip.src := by
    unfold _root_.Link.Calls.NdState.firstHopRouter at hfh
    cases hd : q.nd.dest (ip6Of destination) with
    | none => rw [hd] at hfh; cases hfh
    | some h =>
      rw [hd] at hfh; simp only [Option.bind_some] at hfh
      split at hfh
      · exact Option.some.inj hfh ▸ rfl
      · cases hfh
  have hdst_in_dests : ∃ d ∈ s.nd.dests.val, d.destination ≠ 0#u128 ∧ d.destination = destination := by
    rw [inv.dests_eq] at hdest_some
    cases hf : s.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = ip6Of destination)) with
    | none => rw [hf] at hdest_some; cases hdest_some
    | some d =>
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      exact ⟨d, hm, hp.1, ip6Of_inj hp.2⟩
  obtain ⟨d0, hd0_mem, hd0_nz, hd0_eq⟩ := hdst_in_dests
  have hdst_nz : destination ≠ 0#u128 := hd0_eq ▸ hd0_nz
  have hdst_nm : destination.val / 2 ^ 120 ≠ 0xff :=
    (ip6Of_not_multicast_iff destination).mp hdst_nm_b
  have htar_nz_nm : target ≠ 0#u128 ∧ target.val / 2 ^ 120 ≠ 0xff := by
    rcases htar_ll_or_eq with hll | heq
    · have hp := isLinkLocal_props hll; exact ⟨hp.1, hp.2.2⟩
    · have hteq : target = destination := ip6Of_inj heq
      subst hteq; exact ⟨hdst_nz, hdst_nm⟩
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm_mono : q.nd.missedDeadline = true → m = true := fun h => hm.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  unfold discovery.Link.redirected
  obtain ⟨before, hbefore_ok, hbefore_eq⟩ := deps.entry_spec s.nd target
  have hbefore_map : before.map readEntry = q.nd.cache (ip6Of target) := by
    rw [hbefore_eq, inv.cache_eq]
    cases (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of target))) with
    | none => rfl
    | some nb => cases h : nb.failed <;> simp [h]
  obtain ⟨after, hrl_ok, hrl_eq⟩ := redirect_learn_rfc target destination tlla before
  rw [hbefore_map, htlla] at hrl_eq
  have hafter_lb : ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → target ≠ 1#u128 := by
    intro en ha hact h1; subst h1
    have hbefore_nonact : ∀ en0, q.nd.cache (ip6Of 1#u128) = some en0 →
        en0.reach = .reachable ∨ en0.reach = .stale := by
      intro en0 hc1
      rw [inv.cache_eq] at hc1
      cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of 1#u128)) with
      | none => rw [hf] at hc1; cases hc1
      | some nb =>
        rw [hf] at hc1; simp only [Option.bind_some] at hc1
        split at hc1
        · cases hc1
        simp only [Option.some.injEq] at hc1
        have hmem := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpred
        have hnb1 : nb.address = 1#u128 := ip6Of_inj hpred.2
        have hcf := inv.cache_fields nb hmem hpred.1
        rw [← hc1]
        cases hr : nb.entry.reach with
        | Reachable => exact Or.inl (by simp [readEntry, readReach, hr])
        | Stale => exact Or.inr (by simp [readEntry, readReach, hr])
        | Incomplete => exact absurd hnb1 (hcf.2.2.2.2.2.2.2.1 (Or.inl hr))
        | Delay => exact absurd hnb1 (hcf.2.2.2.2.2.2.2.1 (Or.inr (Or.inl hr)))
        | Probe => exact absurd hnb1 (hcf.2.2.2.2.2.2.2.1 (Or.inr (Or.inr hr)))
    rw [ha] at hrl_eq
    have hre_not : (readEntry en).reach = .reachable ∨ (readEntry en).reach = .stale := by
      cases hc1 : q.nd.cache (ip6Of 1#u128) with
      | none =>
        rw [hc1] at hrl_eq; unfold _root_.Link.Nd.Host.redirectLearn at hrl_eq
        cases ht : _root_.Link.Calls.tlla os <;> simp [ht] at hrl_eq
        rw [hrl_eq]; exact Or.inr rfl
      | some en0 =>
        have hrs := hbefore_nonact en0 hc1
        rw [hc1] at hrl_eq; unfold _root_.Link.Nd.Host.redirectLearn at hrl_eq
        cases ht : _root_.Link.Calls.tlla os <;> simp [ht] at hrl_eq
        · rw [hrl_eq]; exact hrs
        · split at hrl_eq
          · rw [Option.some.inj hrl_eq]; exact hrs
          · rw [Option.some.inj hrl_eq]; exact Or.inr rfl
    simp only [readEntry, readReach] at hre_not
    rcases hact with h | h | h <;> rw [h] at hre_not <;> simp at hre_not
  have inv_m : StateInv c s { q with nd := { q.nd with missedDeadline := m } } :=
    inv.with_missedDeadline m hm_mono
  have hafter_existing : ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      ∃ nb ∈ s.nd.cache.val, nb.address = target ∧ nb.failed = false ∧ nb.entry.reach = en.reach := by
    apply active_existing_of_find
    intro en ha
    have hreach_inj : ∀ r1 r2 : nd.Reach, readReach r1 = readReach r2 → r1 = r2 := by
      intro r1 r2 h; cases r1 <;> cases r2 <;> simp [readReach] at h <;> rfl
    rw [ha, Option.map_some, ← hbefore_map] at hrl_eq
    unfold _root_.Link.Nd.Host.redirectLearn at hrl_eq
    cases ht : _root_.Link.Calls.tlla os with
    | none =>
      rw [ht] at hrl_eq
      cases hb : before with
      | none => rw [hb] at hrl_eq; cases hrl_eq
      | some en0 =>
        rw [hb] at hrl_eq; simp only [Option.map_some, Option.some.injEq] at hrl_eq
        exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb], (hreach_inj en.reach en0.reach (congrArg _root_.Link.Nd.Host.Entry.reach hrl_eq)).symm⟩)
    | some mac =>
      rw [ht] at hrl_eq
      cases hb : before with
      | none =>
        rw [hb] at hrl_eq; simp only [Option.map_none, Option.map_some, Option.some.injEq] at hrl_eq
        exact Or.inl (hreach_inj en.reach .Stale (by simpa [readEntry, readReach] using congrArg _root_.Link.Nd.Host.Entry.reach hrl_eq))
      | some en0 =>
        rw [hb] at hrl_eq; simp only [Option.map_some] at hrl_eq
        split at hrl_eq
        · exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb], (hreach_inj en.reach en0.reach (congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hrl_eq))).symm⟩)
        · exact Or.inl (hreach_inj en.reach .Stale (by simpa [readEntry, readReach] using congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hrl_eq)))
  obtain ⟨s1, es2, q1, happ_ok, hs1_eq, hs1_noact, hrun2, hkind2, inv1⟩ :=
    deps.apply6_spec inv_m (fun h => hm.mpr (Or.inr h)) target after nd.NO_ACTIONS .No
      (fun _ => htar_nz_nm) hafter_lb (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS]) hafter_existing
      (fun _ _ _ => rfl)
  obtain ⟨hs1_routers, hs1_dests, -, -, -, -, -⟩ := hs1_noact rfl
  let dest_new := q.nd.dest.redirect (ip6Of destination) (ip6Of target)
  have hq1_dest_eq : q1.nd.dest = q.nd.dest := by
    have hq_app_dest : ({ q with nd := { q.nd with missedDeadline := m } }).nd.dest = q.nd.dest := rfl
    have haux : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
        (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ (∃ act, e = .nsUnsendable s.now.val (ip6Of target) act)) →
        qb.nd.dest = qa.nd.dest := by
      intro qa qb es hr hk
      induction hr with
      | nil h => subst h; rfl
      | snoc _ hst ih =>
        have hprev := ih (fun e he => hk e (List.mem_append_left _ he))
        rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨a, rfl⟩ | ⟨act, rfl⟩
        · rcases hst with ⟨_, _, _, _, _, _, hq'⟩; subst hq'; exact hprev
        · rcases hst with ⟨_, _, _, _, _, _, hq'⟩; subst hq'; exact hprev
    have h := haux hrun2 hkind2
    simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using h
  obtain ⟨nd', at2, hset_ok, hat2, hnd'_eq, hnext', hdests', hother, hcase⟩ :=
    deps.set_dest_pure s1.nd destination target inv1.dest_next_lt hdst_nz inv1.dests_nodup
  rw [hbefore_ok, Std.bind_ok, hrl_ok, Std.bind_ok, happ_ok, Std.bind_ok, hset_ok, Std.bind_ok]
  let s' : ArrayLink := { s1 with nd := nd' }
  let q_nd : _root_.Link.Calls.State :=
    { q with nd :=
        { (({ q with nd := { q.nd with missedDeadline := m } }).nd.setObservedEntry s.now.val (ip6Of target)
            (after.map readEntry) false) with dest := dest_new } }
  let q' : _root_.Link.Calls.State := { q1 with nd := { q1.nd with dest := dest_new } }
  have hstep_nd : _root_.Link.Calls.Step c q
      (.nd b f s.now.val ip icmp (.accept (.redirect (ip6Of target) (ip6Of destination)) os) false) q_nd := by
    have hm_or : (q.nd.missedDeadline || m) = m := by
      cases hqm : q.nd.missedDeadline
      · simp
      · simp [hm_mono hqm]
    refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m, hm,
      { (q.nd.setObservedEntry s.now.val (ip6Of target)
          (_root_.Link.Nd.Host.redirectLearn (ip6Of target) (ip6Of destination) (_root_.Link.Calls.tlla os)
            (q.nd.cache (ip6Of target))) false) with dest := dest_new }, rfl, by simp [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry], ?_⟩
    · simp only [inv.ipv6_enabled, hident, hnlb, hnmc, and_self, ↓reduceIte]; exact hrec
    · rw [hqat]
      simp only [q_nd, hrl_eq, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm_or]
  have hrun2_lift : Machines.Rfc.Runs (fun x => x = q_nd) (_root_.Link.Calls.Step c) es2 q' := by
    have hq_app_eq :
        { q with nd :=
            ((({ q with nd := { q.nd with missedDeadline := m } }).nd.setObservedEntry s.now.val (ip6Of target)
              (after.map readEntry) false).act (ip6Of target) []) } =
        { q with nd :=
            (({ q with nd := { q.nd with missedDeadline := m } }).nd.setObservedEntry s.now.val (ip6Of target)
              (after.map readEntry) false) } := by
      simp [_root_.Link.Calls.NdState.act]
    have hrun2' : Machines.Rfc.Runs
        (fun x => x = { q with nd :=
          (({ q with nd := { q.nd with missedDeadline := m } }).nd.setObservedEntry s.now.val (ip6Of target)
            (after.map readEntry) false) })
        (_root_.Link.Calls.Step c) es2 q1 := by
      simpa [hq_app_eq] using hrun2
    exact lift_runs_dest dest_new hrun2' (fun e he => by
      rcases hkind2 e he with ⟨a, rfl⟩ | ⟨act, rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨ip6Of target, act, rfl⟩)
  -- Prove `StateInv c s' q'` from `inv1` + `set_dest_pure` (in-place update, no eviction)
  have hat2_dest : s1.nd.dests.val[at2.val]? = some d0 := by
    have hd0_in_s1 : d0 ∈ s1.nd.dests.val := by rw [hs1_dests]; exact hd0_mem
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hd0_in_s1
    have hj8 : j < 8 := by rw [s1.nd.dests.property] at hj; exact hj
    have hja : j = at2.val := by
      by_contra hne
      exact hother j hj8 hne d0 (hjeq ▸ List.getElem?_eq_getElem hj) hd0_eq
    subst hja; exact hjeq ▸ List.getElem?_eq_getElem hj
  have hlen8 : s1.nd.dests.val.length = 8 := s1.nd.dests.property
  have inv' : StateInv c s' q' := by
    have hnd_f : nd'.own = s1.nd.own ∧ nd'.own_len = s1.nd.own_len ∧
        nd'.cache = s1.nd.cache ∧ nd'.routers = s1.nd.routers ∧
        nd'.base_reachable_ms = s1.nd.base_reachable_ms ∧ nd'.reachable_ms = s1.nd.reachable_ms ∧
        nd'.retrans_ms = s1.nd.retrans_ms ∧ nd'.cur_hop_limit = s1.nd.cur_hop_limit ∧
        nd'.link_mtu = s1.nd.link_mtu ∧ nd'.dad_transmits = s1.nd.dad_transmits ∧
        nd'.loopback = s1.nd.loopback ∧ nd'.solicitations = s1.nd.solicitations ∧
        nd'.solicit_at = s1.nd.solicit_at ∧ nd'.enabled = s1.nd.enabled ∧
        nd'.enabled_at = s1.nd.enabled_at ∧ nd'.rs_delay = s1.nd.rs_delay ∧
        nd'.last_rs = s1.nd.last_rs ∧ nd'.ns_unheld = s1.nd.ns_unheld := by
      rw [hnd'_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine
      { medium := inv1.medium
        bareIp_false := inv1.bareIp_false
        maxAddrs4_eq := inv1.maxAddrs4_eq
        maxAddrs6_eq := inv1.maxAddrs6_eq
        maxOwedUp_eq := inv1.maxOwedUp_eq
        maxResolutionOwedUp_eq := inv1.maxResolutionOwedUp_eq
        supportsLifetimes_eq := inv1.supportsLifetimes_eq
        station_hrd := inv1.station_hrd
        station_hw := inv1.station_hw
        station_mac := inv1.station_mac
        station_active := inv1.station_active
        station_promisc := inv1.station_promisc
        station_timeout := inv1.station_timeout
        keep_ms_eq := inv1.keep_ms_eq
        transmits_eq := by simp only [s']; rw [hnd_f.2.2.2.2.2.2.2.2.2.1]; exact inv1.transmits_eq
        dad_one := by simp only [s']; rw [hnd_f.2.2.2.2.2.2.2.2.2.1]; exact inv1.dad_one
        loopback_c := inv1.loopback_c
        loopback_s := by simp only [s']; rw [hnd_f.2.2.2.2.2.2.2.2.2.2.1]; exact inv1.loopback_s
        timerSlack_eq := inv1.timerSlack_eq
        clock_eq := inv1.clock_eq
        addrs4_len := inv1.addrs4_len
        addrs4_nodup := inv1.addrs4_nodup
        addrs4_eq := inv1.addrs4_eq
        nb_nodup := inv1.nb_nodup
        nb_resolved_in_table := inv1.nb_resolved_in_table
        table_in_nb := inv1.table_in_nb
        table_pro := inv1.table_pro
        table_nodup := inv1.table_nodup
        asked_bound := inv1.asked_bound
        asked_spacing := inv1.asked_spacing
        nb_asked_le := inv1.nb_asked_le
        unheld_le := inv1.unheld_le
        arp_due_bound := inv1.arp_due_bound
        nb_want_unicast := inv1.nb_want_unicast
        station_broadcasts := inv1.station_broadcasts
        nb_arp_unresolved_wanted := inv1.nb_arp_unresolved_wanted
        nb_arp_attempts := inv1.nb_arp_attempts
        nb_arp_waiting := inv1.nb_arp_waiting
        nb_arp_cooldown := inv1.nb_arp_cooldown
        owed_start_lt := inv1.owed_start_lt
        owed_len_le := inv1.owed_len_le
        owed_arp_rel := inv1.owed_arp_rel
        owed_nd_rel := inv1.owed_nd_rel
        owed_up_start_lt := inv1.owed_up_start_lt
        owed_up_len_le := inv1.owed_up_len_le
        owed_up_eq := inv1.owed_up_eq
        ipv6_enabled := inv1.ipv6_enabled
        own_len_le := by simp only [s']; rw [hnd_f.2.1]; exact inv1.own_len_le
        own_nonzero := by simp only [s']; rw [hnd_f.1, hnd_f.2.1]; exact inv1.own_nonzero
        own_nodup := by simp only [s']; rw [hnd_f.1, hnd_f.2.1]; exact inv1.own_nodup
        own_eq := by simp only [s']; rw [hnd_f.1, hnd_f.2.1]; exact inv1.own_eq
        dups_mem := by simp only [s']; rw [hnd_f.1, hnd_f.2.1]; exact inv1.dups_mem
        dups_false := inv1.dups_false
        own_dad_inv := by simp only [s']; rw [hnd_f.1, hnd_f.2.1, hnd_f.2.2.2.2.2.2.1]; exact inv1.own_dad_inv
        own_refused_inv := by simp only [s']; (try rw [hnd_f.1]); (try rw [hnd_f.2.1]); (try rw [hnd_f.2.2.2.2.2.2.1]); exact inv1.own_refused_inv
        active_count_lt := by simp only [s']; rw [hnd_f.2.2.1]; exact inv1.active_count_lt
        cache_nodup := by simp only [s']; rw [hnd_f.2.2.1]; exact inv1.cache_nodup
        cache_nonmcast := by simp only [s']; rw [hnd_f.2.2.1]; exact inv1.cache_nonmcast
        cache_failed := by simp only [s']; rw [hnd_f.2.2.1]; exact inv1.cache_failed
        nd_cooldown := by simp only [s']; rw [hnd_f.2.2.1]; exact inv1.nd_cooldown
        cache_eq := by simp only [s']; rw [hnd_f.2.2.1]; exact inv1.cache_eq
        cache_fields := by
          simp only [s']; rw [hnd_f.2.2.1]
          intro nb hnb hnz
          have hcf := inv1.cache_fields nb hnb hnz
          have hdl : cacheDeadline nd' nb = cacheDeadline s1.nd nb := by
            simp [cacheDeadline, hnd_f.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.1]
          rw [hdl]; exact hcf
        owedNs_perm := by simp only [s']; rw [hnd_f.2.2.1]; exact inv1.owedNs_perm
        nsTimes_bound := by simp only [s']; rw [hnd_f.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv1.nsTimes_bound
        ns_unheld_le := by simp only [s']; rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv1.ns_unheld_le
        cache_spaced_le_since := by simp only [s']; rw [hnd_f.2.2.1]; exact inv1.cache_spaced_le_since
        retransChangedAt_le := inv1.retransChangedAt_le
        routers_nodup := by simp only [s']; rw [hnd_f.2.2.2.1]; exact inv1.routers_nodup
        routers_eq := by simp only [s']; rw [hnd_f.2.2.2.1]; exact inv1.routers_eq
        routers_fields := by simp only [s']; rw [hnd_f.2.2.2.1]; exact inv1.routers_fields
        dests_nodup := by
          intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
          simp only [s'] at hd1 hd2; rw [hdests'] at hd1 hd2
          by_cases hi2 : i = at2.val
          · subst hi2
            rw [List.getElem?_set_self (by omega)] at hd1; cases hd1
            rw [List.getElem?_set_ne hij] at hd2
            exact Ne.symm (hother j hj (Ne.symm hij) d2 hd2)
          · by_cases hj2 : j = at2.val
            · subst hj2
              rw [List.getElem?_set_self (by omega)] at hd2; cases hd2
              rw [List.getElem?_set_ne (Ne.symm hij)] at hd1
              exact hother i hi hi2 d1 hd1
            · rw [List.getElem?_set_ne (Ne.symm hi2)] at hd1
              rw [List.getElem?_set_ne (Ne.symm hj2)] at hd2
              exact inv1.dests_nodup i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
        dests_nonmcast := by
          intro d hd hnz
          simp only [s'] at hd; rw [hdests'] at hd
          obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hd
          have hj8 : j < 8 := by rw [List.length_set, hlen8] at hj; exact hj
          by_cases hj2 : j = at2.val
          · subst hj2
            rw [List.getElem_set_self] at hjeq; subst hjeq
            exact ⟨hdst_nm, htar_nz_nm.1, htar_nz_nm.2⟩
          · rw [List.getElem_set_ne (Ne.symm hj2)] at hjeq; subst hjeq
            exact inv1.dests_nonmcast _ (List.getElem_mem (by omega)) hnz
        dest_next_lt := hnext'
        dests_eq := by
          intro a
          simp only [q', s', dest_new, _root_.Link.Nd.Host.DestinationCache.redirect]
          rw [hdests']
          by_cases ha : a = ip6Of destination
          · subst ha
            simp only [↓reduceIte]
            have hf : (s1.nd.dests.val.set at2.val { destination := destination, hop := target }).find?
                (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = ip6Of destination)) =
                some { destination := destination, hop := target } := by
              rw [List.find?_eq_some_iff_getElem]
              refine ⟨by simp [hdst_nz], at2.val, by rw [List.length_set, hlen8]; exact hat2,
                by rw [List.getElem_set_self], ?_⟩
              intro j hj
              have hj8 : j < 8 := by omega
              rw [List.getElem_set_ne (by omega)]
              rw [Bool.not_eq_true']
              by_contra h
              simp only [Bool.not_eq_false, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
              exact hother j hj8 (by omega) _ (List.getElem?_eq_getElem (by omega)) (ip6Of_inj h.2)
            rw [hf]; rfl
          · simp only [ha, ↓reduceIte]
            rw [← hq1_dest_eq, inv1.dests_eq a]
            have hpred : ∀ (l : List nd.Dest6) (k : Nat),
                l[at2.val]? = some d0 →
                (l.set at2.val { destination := destination, hop := target }).find?
                  (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a)) =
                l.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a)) := by
              intro l _ hget
              have hne_d0 : (d0.destination != 0#u128 && decide (ip6Of d0.destination = a)) = false := by
                simp [hd0_eq, Ne.symm ha]
              have hne_new : (destination != 0#u128 && decide (ip6Of destination = a)) = false := by
                simp [Ne.symm ha]
              have haux : ∀ (xs : List nd.Dest6) (idx : Nat), xs[idx]? = some d0 →
                  (xs.set idx { destination := destination, hop := target }).find?
                    (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a)) =
                  xs.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a)) := by
                intro xs
                induction xs with
                | nil => intro idx h; simp at h
                | cons y ys ihy =>
                  intro idx h
                  cases idx with
                  | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
                    simp [List.set_cons_zero, hne_d0, hne_new]
                  | succ k =>
                    simp only [List.getElem?_cons_succ] at h
                    simp only [List.set_cons_succ, List.find?_cons]
                    split <;> [rfl; exact ihy k h]
              exact haux l at2.val hget
            rw [hpred s1.nd.dests.val 0 hat2_dest]
        vars_eq := by
          simp only [s']
          rw [hnd_f.2.2.2.2.1, hnd_f.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.1,
            hnd_f.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.1]
          exact inv1.vars_eq
        mtu_bounds := by simp only [s']; rw [hnd_f.2.2.2.2.2.2.2.2.1]; exact inv1.mtu_bounds
        retrans_bounds := by simp only [s']; rw [hnd_f.2.2.2.2.2.2.1]; exact inv1.retrans_bounds
        reachable_bounds := by
          simp only [s']; rw [hnd_f.2.2.2.2.1, hnd_f.2.2.2.2.2.1]; exact inv1.reachable_bounds
        enabled_eq := by
          simp only [s']; rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact inv1.enabled_eq
        enabled_inv := by
          simp only [s']
          rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact inv1.enabled_inv
        rs_len := by simp only [s']; rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1.rs_len
        rs_last := by
          simp only [s']; rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact inv1.rs_last
        rs_solicit_at := by
          simp only [s']; rw [hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact inv1.rs_solicit_at
        due_bound := by
          simp only [dueBound, s']
          rw [hnd_f.1, hnd_f.2.1, hnd_f.2.2.1, hnd_f.2.2.2.1, hnd_f.2.2.2.2.2.2.1,
            hnd_f.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact inv1.due_bound }
  have hsil2 : ∀ e ∈ es2, SilentAt c s.now.val e := by
    intro e he
    rcases hkind2 e he with ⟨a, rfl⟩ | ⟨act, rfl⟩
    · exact nd_step_silent_of_collect
    · exact nd_step_silent_of_nsUnsendable
  let ev_nd := _root_.Link.Calls.Ev.nd b f s.now.val ip icmp
    (.accept (.redirect (ip6Of target) (ip6Of destination)) os) false
  refine ⟨s', [ev_nd] ++ es2, q', rfl, runs_append (runs_single hstep_nd) hrun2_lift,
    by rw [List.flatMap_append, flatMap_silent_below hsil2]; rfl,
    by rw [List.flatMap_append, flatMap_silent_above hsil2]; rfl,
    by rw [List.flatMap_append, flatMap_silent_up hsil2]; rfl,
    by rw [List.flatMap_append, flatMap_silent_down hsil2]; rfl, ?_, ?_, ?_, inv'⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
    · exact (hsil2 e h2).2.2.2.2
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; rfl
    · rcases hkind2 e h2 with ⟨a, rfl⟩ | ⟨act, rfl⟩ <;> rfl
  · simp only [RsFieldsPreserved, s']
    rw [hnd'_eq]; dsimp only
    rw [hs1_eq]; exact rsFieldsPreserved_refl s

/-! ## Section 4: `router_advertised_spec` -/

theorem drop_router_loop_congr (router : U128) :
    ∀ (rem : Nat) (k : Usize) (n1 n2 : ArrayNd),
      8 - k.val = rem → k.val ≤ 8 → n1.dests = n2.dests →
      ∀ n1', nd.Nd.drop_router_loop n1 router k = ok n1' →
        nd.Nd.drop_router_loop n2 router k = ok { n2 with dests := n1'.dests } ∧
        n1' = { n1 with dests := n1'.dests } := by
  intro rem
  induction rem with
  | zero =>
    intro k n1 n2 hrem hk hdeq n1' hok
    have hk8 : k = nd.DESTS6 := UScalar.eq_of_val_eq (by
      have : (nd.DESTS6 : Usize).val = 8 := by simp [nd.DESTS6]
      omega)
    rw [nd.Nd.drop_router_loop] at hok ⊢
    rw [hk8] at hok ⊢
    simp only [lt_irrefl, ↓reduceIte, ok.injEq] at hok ⊢
    subst hok
    exact ⟨by cases n2; simp [hdeq], rfl⟩
  | succ rem ih =>
    intro k n1 n2 hrem hk hdeq n1' hok
    have hklt : k < nd.DESTS6 := by
      have : (nd.DESTS6 : Usize).val = 8 := by simp [nd.DESTS6]
      scalar_tac
    have hidx : ∃ d, Array.index_usize n1.dests k = ok d := by
      have hlen : n1.dests.val.length = 8 := n1.dests.property
      have hk8 : k.val < 8 := by omega
      refine ⟨n1.dests.val[k.val]'(by omega), ?_⟩
      simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega : k.val < n1.dests.val.length)]
    obtain ⟨d, hd⟩ := hidx
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
    rw [nd.Nd.drop_router_loop] at hok ⊢
    simp only [hklt, ↓reduceIte] at hok ⊢
    rw [← hdeq]
    rw [hd, Std.bind_ok] at hok ⊢
    by_cases hhit : d.hop = router
    · simp only [hhit, ↓reduceIte] at hok ⊢
      obtain ⟨d', hd', _⟩ := LinkStationSend.ok_of_spec
        (Array.update_spec n1.dests k nd.NO_DEST6 (by simp; omega))
      rw [hd', Std.bind_ok, hk1, Std.bind_ok] at hok ⊢
      obtain ⟨h2, h1⟩ := ih k1 { n1 with dests := d' } { n2 with dests := d' }
        (by omega) (by omega) rfl n1' hok
      refine ⟨h2, ?_⟩
      rw [h1]
    · simp only [hhit, ↓reduceIte] at hok ⊢
      rw [hk1, Std.bind_ok] at hok ⊢
      exact ih k1 n1 n2 (by omega) (by omega) hdeq n1' hok

theorem drop_router_congr (n1 n2 : ArrayNd) (router : U128) (hdeq : n1.dests = n2.dests)
    {n1' : ArrayNd} (hok : nd.Nd.drop_router Mem n1 router = ok n1') :
    nd.Nd.drop_router Mem n2 router = ok { n2 with dests := n1'.dests } ∧
    n1' = { n1 with dests := n1'.dests } := by
  unfold nd.Nd.drop_router at hok ⊢
  by_cases h0 : router = 0#u128
  · simp only [h0, ↓reduceIte, ok.injEq] at hok ⊢
    subst hok
    exact ⟨by cases n2; simp [hdeq], rfl⟩
  · simp only [h0, ↓reduceIte] at hok ⊢
    exact drop_router_loop_congr router 8 0#usize n1 n2 rfl (by decide) hdeq n1' hok

theorem router_lifetime_congr (s1 s2 : ArrayLink) (now : U64) (router : U128) (seconds : U16)
    (hr : s1.nd.routers = s2.nd.routers) (hd : s1.nd.dests = s2.nd.dests)
    (hg : s1.nd.generation = s2.nd.generation) (hdue : s1.due = s2.due)
    {s1' : ArrayLink}
    (hok : discovery.Link.router_lifetime Mem s1 now router seconds = ok s1')
    (heq1 : s1' = { s1 with
      nd := { s1.nd with routers := s1'.nd.routers, dests := s1'.nd.dests, generation := s1'.nd.generation }
      due := s1'.due }) :
    discovery.Link.router_lifetime Mem s2 now router seconds =
      ok { s2 with
        nd := { s2.nd with routers := s1'.nd.routers, dests := s1'.nd.dests, generation := s1'.nd.generation }
        due := s1'.due } := by
  have hplace : ∀ x, discovery.Link.router_place Mem s2 x = discovery.Link.router_place Mem s1 x := by
    intro x
    unfold discovery.Link.router_place
    simp only [mem_routers_ref, array_as_ref_eq, hr]
  have hlen : nd.Nd.routers_len Mem s2.nd = nd.Nd.routers_len Mem s1.nd := by
    unfold nd.Nd.routers_len
    simp only [mem_routers_ref, array_as_ref_eq, hr]
  have hvic : discovery.Link.router_victim Mem s2 = discovery.Link.router_victim Mem s1 := by
    unfold discovery.Link.router_victim
    simp only [hplace, hlen, mem_routers_ref, array_as_ref_eq, hr]
  unfold discovery.Link.router_lifetime at hok ⊢
  rw [hplace]
  obtain ⟨at0, hp, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
  rw [hp, Std.bind_ok]
  by_cases hsec : seconds = 0#u16
  · simp only [hsec, ↓reduceIte] at hok ⊢
    rw [hlen]
    obtain ⟨rl, hl, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
    rw [hl, Std.bind_ok]
    by_cases hlt : at0 < rl
    · simp only [hlt, ↓reduceIte, mem_routers_mut, array_as_mut_eq, bind_ok_pair] at hok ⊢
      rw [← hr]
      obtain ⟨sl1, hu, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
      rw [hu, Std.bind_ok]
      obtain ⟨n1', hdr, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
      obtain ⟨hdr2, hn1'_eq⟩ := drop_router_congr
        { s1.nd with routers := arrayMutBack s1.nd.routers sl1 }
        { s2.nd with routers := arrayMutBack s1.nd.routers sl1 } router hd hdr
      rw [hdr2, Std.bind_ok]
      simp only [lift, Std.bind_ok, ok.injEq] at hok ⊢
      rw [← hok]
      have hgen_eq : n1'.generation = s2.nd.generation := by rw [hn1'_eq]; exact hg
      have hrou_eq : n1'.routers = arrayMutBack s1.nd.routers sl1 := by rw [hn1'_eq]
      simp [hgen_eq, hrou_eq, hdue]
    · simp only [hlt, ↓reduceIte, ok.injEq] at hok ⊢
      subst hok; cases s2; simp [hr, hd, hg, hdue]
  · simp only [hsec, ↓reduceIte, lift, Std.bind_ok] at hok ⊢
    obtain ⟨lms, hm, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
    rw [hm, Std.bind_ok]
    obtain ⟨unt, ha, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
    rw [ha, Std.bind_ok, hlen]
    obtain ⟨rl, hl, hok⟩ := LinkLayerReceive.bind_eq_ok_iff hok
    rw [hl, Std.bind_ok]
    have hstep_tail : ∀ (n1' n2' : ArrayNd) (at1 : Usize),
        n1'.routers = n2'.routers → n1'.dests = n2'.dests → n1'.generation = n2'.generation →
        n2' = { s2.nd with routers := n2'.routers, dests := n2'.dests, generation := n2'.generation } →
        (do
          let (s, as_mut_back) ← Mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut n1'.routers
          let s1_ ← Slice.update s at1 ({ address := router, since := now, lifetime_ms := lms, «until» := unt } : nd.Router6)
          let t := as_mut_back s1_
          fictionet_layer_link.Link.schedule Mem { s1 with nd := { n1' with routers := t } } unt) = ok s1' →
        (do
          let (s, as_mut_back) ← Mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut n2'.routers
          let s1_ ← Slice.update s at1 ({ address := router, since := now, lifetime_ms := lms, «until» := unt } : nd.Router6)
          let t := as_mut_back s1_
          fictionet_layer_link.Link.schedule Mem { s2 with nd := { n2' with routers := t } } unt) =
        ok { s2 with nd := { s2.nd with routers := s1'.nd.routers, dests := s1'.nd.dests, generation := s1'.nd.generation }, due := s1'.due } := by
      intro n1' n2' at1 hr' hd' hg' hn2' htail
      simp only [mem_routers_mut, array_as_mut_eq, bind_ok_pair] at htail ⊢
      rw [← hr']
      obtain ⟨sl1, hu, htail⟩ := LinkLayerReceive.bind_eq_ok_iff htail
      rw [hu, Std.bind_ok]
      unfold fictionet_layer_link.Link.schedule at htail ⊢
      simp only [← hdue] at htail ⊢
      by_cases hlt_d : unt < s1.due
      · simp only [hlt_d, ↓reduceIte, ok.injEq] at htail ⊢
        rw [← htail, hn2']; simp [hd', hg']
      · simp only [hlt_d, ↓reduceIte, ok.injEq] at htail ⊢
        rw [← htail, hn2']; simp [hd', hg', hdue]
    by_cases heq_at : at0 = rl
    · simp only [heq_at, ↓reduceIte, hvic] at hok ⊢
      obtain ⟨⟨n_res, at_res⟩, hbranch, htail⟩ := LinkLayerReceive.bind_eq_ok_iff hok
      obtain ⟨at2, hv, hbranch⟩ := LinkLayerReceive.bind_eq_ok_iff hbranch
      rw [hv, Std.bind_ok]
      simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok] at hbranch ⊢
      rw [← hr]
      obtain ⟨r, hi, hbranch⟩ := LinkLayerReceive.bind_eq_ok_iff hbranch
      rw [hi, Std.bind_ok]
      by_cases hrz : r.address != 0#u128
      · simp only [hrz, ↓reduceIte] at hbranch ⊢
        obtain ⟨n1', hdr, hbranch⟩ := LinkLayerReceive.bind_eq_ok_iff hbranch
        obtain ⟨hdr2, hn1'_eq⟩ := drop_router_congr s1.nd s2.nd r.address hd hdr
        rw [hdr2, Std.bind_ok]
        simp only [lift, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hbranch
        rcases hbranch with ⟨rfl, rfl⟩
        simp only [lift, Std.bind_ok]
        have hr1 : n1'.routers = s2.nd.routers := by rw [hn1'_eq]; exact hr
        have hg1 : n1'.generation = s2.nd.generation := by rw [hn1'_eq]; exact hg
        exact hstep_tail { n1' with generation := core.num.U64.wrapping_add n1'.generation 1#u64 }
          { s2.nd with dests := n1'.dests, generation := core.num.U64.wrapping_add s2.nd.generation 1#u64 }
          at2 hr1 rfl (by simp [hg1]) rfl htail
      · simp only [hrz, Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hbranch
        rcases hbranch with ⟨rfl, rfl⟩
        simp only [hrz, Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok]
        exact hstep_tail { s1.nd with generation := core.num.U64.wrapping_add s1.nd.generation 1#u64 }
          { s2.nd with generation := core.num.U64.wrapping_add s2.nd.generation 1#u64 }
          at2 hr hd (by simp [hg]) rfl htail
    · simp only [heq_at, ↓reduceIte, Std.bind_ok] at hok ⊢
      exact hstep_tail s1.nd s2.nd at0 hr hd hg rfl hok

theorem lift_runs_collectRouter_ra {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (vars' : _root_.Link.Nd.Host.Variables)
    (ras' : List Nat) (rca' : Nat) (owedUp' : List _root_.Link.Calls.Up)
    (m0 : Bool) (hm0 : q₁.nd.missedDeadline = true → m0 = true)
    (hov1 : q₁.nd.Overdue c t → q₁.nd.missedDeadline = true ∨ OverdueAnycastNa q₁.nd t)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, ∃ a, e = .collectRouter t a) :
    ∃ m2 : Bool, (q₂.nd.missedDeadline = true → m2 = true) ∧
      Machines.Rfc.Runs
        (fun x => x = { q₁ with nd := { q₁.nd with
          vars := vars', ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m0 } })
        (_root_.Link.Calls.Step c) es
        { q₂ with nd := { q₂.nd with
          vars := vars', ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m2 } } := by
  have haux :
      ∃ m2 : Bool, (q₂.nd.missedDeadline = true → m2 = true) ∧
        (q₂.nd.Overdue c t → q₂.nd.missedDeadline = true ∨ OverdueAnycastNa q₂.nd t) ∧
        Machines.Rfc.Runs
          (fun x => x = { q₁ with nd := { q₁.nd with
            vars := vars', ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m0 } })
          (_root_.Link.Calls.Step c) es
          { q₂ with nd := { q₂.nd with
            vars := vars', ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m2 } } := by
    induction hrun with
    | nil h => subst h; exact ⟨m0, hm0, hov1, .nil rfl⟩
    | snoc hpre hstep ih =>
      have hk_pre := fun e he => hkind e (List.mem_append_left _ he)
      obtain ⟨a, rfl⟩ := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨m1, hm1, hovm, hrun1⟩ := ih hk_pre
      rcases hstep with ⟨hclk, htwo, m, hmiss, hq'⟩
      rename_i qm qn
      let qm_ra : _root_.Link.Calls.State := { qm with nd := { qm.nd with
        vars := vars', ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m1 } }
      obtain ⟨m2, hm2⟩ := _root_.Link.Calls.exists_missedAt c qm_ra.nd t
      refine ⟨m2, ?_, ?_, .snoc hrun1 ⟨hclk, htwo, m2, hm2, ?_⟩⟩
      · intro hqn
        subst hq'
        have hm_t : m = true := hqn
        rcases hmiss.mp hm_t with hmd | hov
        · exact hm2.mpr (Or.inl (hm1 hmd))
        · rcases hovm hov with hmd | hna
          · exact hm2.mpr (Or.inl (hm1 hmd))
          · exact hm2.mpr (Or.inr (overdue_of_anycastNa hna))
      · intro hovn
        subst hq'
        left
        refine hmiss.mpr (Or.inr ?_)
        rcases hovn with ⟨hen, h1 | h2 | h3 | h4 | ⟨b, dd, hb, hlt⟩⟩
        · exact ⟨hen, Or.inl h1⟩
        · exact ⟨hen, Or.inr (Or.inl h2)⟩
        · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
        · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
        · simp only at hb; split at hb
          · cases hb
          · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr ⟨b, dd, hb, hlt⟩)))⟩
      · subst hq'; rfl
  obtain ⟨m2, hm2, -, hrun2⟩ := haux
  exact ⟨m2, hm2, hrun2⟩

theorem foldl_mtu_range (ms : List Nat) (cur : Nat) (hcur : cur = 0 ∨ (1280 ≤ cur ∧ cur ≤ 1500)) :
    let res := ms.foldl (fun m x => if 1280 ≤ x ∧ x ≤ 1500 then x else m) cur
    res = 0 ∨ (1280 ≤ res ∧ res ≤ 1500) := by
  induction ms generalizing cur with
  | nil => exact hcur
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · rename_i h; exact ih x (Or.inr h)
    · exact ih cur hcur

/-- The interface's addresses after their deadlines were recomputed for the
`RetransTimer` `r` (`refresh_deadlines`, or none changed): the address
fields of `StateInv` hold of the new state, whose reading keeps the tests'
start times, solicitation times and refusals. -/
theorem own_inv_after_refresh {c : _root_.Link.Calls.Config} {s1 sf : ArrayLink}
    {q1 qf : _root_.Link.Calls.State} (inv1 : StateInv c s1 q1) (r : U64)
    (hlen : sf.nd.own_len = s1.nd.own_len) (hnow : sf.now = s1.now) (hrn : sf.nd.retrans_ms = r)
    (hstarted : qf.nd.started = q1.nd.started) (hdt : qf.nd.dadTimes = q1.nd.dadTimes)
    (hdr : qf.nd.dadRefused = q1.nd.dadRefused)
    (hown_get : ∀ j < 4, ∀ o', sf.nd.own.val[j]? = some o' →
      ∃ o, s1.nd.own.val[j]? = some o ∧ o' = { o with deadline := o'.deadline } ∧
        (j < s1.nd.own_len.val ∧ o.state = .Tentative → o'.deadline.val = dadDeadlineVal o r) ∧
        (¬ (j < s1.nd.own_len.val ∧ o.state = .Tentative) → o' = o)) :
    (∀ i < sf.nd.own_len.val, ∀ o, sf.nd.own.val[i]? = some o → o.state = .Tentative →
      o.dad.sent.val ≤ 1 ∧
      o.dad.received = 0#u32 ∧
      qf.nd.started (ip6Of o.address) ≤ sf.now.val ∧
      (o.dad.sent.val = 0 → qf.nd.dadTimes (ip6Of o.address) = [] ∧
        o.deadline.val = activeAt (max (qf.nd.started (ip6Of o.address))
          (ownRetryAt o sf.nd.retrans_ms))) ∧
      (o.dad.sent.val = 1 →
        qf.nd.dadTimes (ip6Of o.address) = [o.last.val] ∧
        o.last.val ≤ sf.now.val ∧
        o.deadline.val = activeAt (o.last.val + sf.nd.retrans_ms.val))) ∧
    (∀ i < sf.nd.own_len.val, ∀ o, sf.nd.own.val[i]? = some o → o.state = .Tentative →
      qf.nd.dadRefused (ip6Of o.address) =
        (match o.refused with | .Never => none | .At t => some t.val) ∧
      (∀ t : U64, o.refused = .At t →
        o.dad.sent.val = 0 ∧ qf.nd.started (ip6Of o.address) ≤ t.val ∧ t.val ≤ sf.now.val)) := by
  rw [hstarted, hdt, hdr, hnow, hlen, hrn]
  constructor
  · intro i hi o' ho' htent'
    have hi4 : i < 4 := by have := inv1.own_len_le; omega
    obtain ⟨o, ho, heq, hdl1, -⟩ := hown_get i hi4 o' ho'
    have htent : o.state = .Tentative := by rw [heq] at htent'; exact htent'
    have hdi := inv1.own_dad_inv i hi o ho htent
    have hri := inv1.own_refused_inv i hi o ho htent
    have hdl := hdl1 ⟨hi, htent⟩
    have haddr : o'.address = o.address := by rw [heq]
    have hsent' : o'.dad = o.dad := by rw [heq]
    have hlast' : o'.last = o.last := by rw [heq]
    have href' : o'.refused = o.refused := by rw [heq]
    rw [haddr, hsent', hlast']
    refine ⟨hdi.1, hdi.2.1, hdi.2.2.1, ?_, ?_⟩
    · intro hs0
      refine ⟨(hdi.2.2.2.1 hs0).1, ?_⟩
      rw [hdl]
      unfold dadDeadlineVal ownRetryAt
      rw [href']
      cases href : o.refused with
      | At t =>
        obtain ⟨-, hst, -⟩ := hri.2 t href
        rw [Nat.max_eq_right (show q1.nd.started (ip6Of o.address) ≤ t.val + r.val by omega)]
      | Never =>
        simp only [hs0, ↓reduceIte]
        have h2 := (hdi.2.2.2.1 hs0).2
        unfold ownRetryAt at h2
        rw [href] at h2
        exact h2
    · intro hs1
      have h1 := hdi.2.2.2.2 hs1
      refine ⟨h1.1, h1.2.1, ?_⟩
      have hnv : o.refused = .Never := by
        cases href : o.refused with
        | Never => rfl
        | At t => have := (hri.2 t href).1; omega
      rw [hdl]
      unfold dadDeadlineVal
      simp only [hnv, hs1, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  · intro i hi o' ho' htent'
    have hi4 : i < 4 := by have := inv1.own_len_le; omega
    obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 o' ho'
    have htent : o.state = .Tentative := by rw [heq] at htent'; exact htent'
    have hri := inv1.own_refused_inv i hi o ho htent
    have haddr : o'.address = o.address := by rw [heq]
    have hsent' : o'.dad = o.dad := by rw [heq]
    have href' : o'.refused = o.refused := by rw [heq]
    rw [haddr, href', hsent']
    exact hri

/-- Refinement of `discovery.Link.router_advertised` against
`Step.nd (.accept (.ra ...) os)`. -/
theorem router_advertised_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (env : ndwire.Envelope) (rd : ndwire.Read)
    (hop : U8) (managed other : Bool) (lifetime : U16) (reachable_time retrans_timer : U32)
    (os : List _root_.Link.Nd.Option')
    (hup_len : s.owed_up_len.val ≤ 32)
    (hlive : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hip_src : ip.src = ip6Of env.source)
    (hrd_hdr : rd.header = .RouterAdvertisement hop managed other lifetime reachable_time retrans_timer)
    (hrec : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
      (.accept (LinkNdValidate.bodyView rd.header) os))
    (hslla : rd.slla.map macOf = _root_.Link.Calls.slla os)
    (hmtu : ∀ cur : Nat,
      (_root_.Link.Calls.mtus os).foldl (fun m x => if 1280 ≤ x ∧ x ≤ 1500 then x else m) cur =
        if rd.mtu = 0#u32 then cur else rd.mtu.val) :
    ∃ s' es q',
      discovery.Link.router_advertised Mem s s.now env rd = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      (∀ e ∈ es, IsRecvCleanEv s.now.val e) ∧
      RsFieldsPreserved s s' ∧
      StateInv c s' q' := by
  have hrec' : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
      (.accept (.ra (if hop.val = 0 then none else some hop.val) managed other lifetime.val
        (if reachable_time.val = 0 then none else some reachable_time.val)
        (if retrans_timer.val = 0 then none else some retrans_timer.val)) os) := by
    simpa [hrd_hdr, LinkNdValidate.bodyView] using hrec
  have hll : _root_.Link.Nd.isLinkLocal (ip6Of env.source) = true := by
    rw [← hip_src]; exact receives_accept_ra hrec'
  obtain ⟨hsrc_nz, hsrc_nlb, hsrc_nm⟩ := isLinkLocal_props hll
  obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm0_mono : q.nd.missedDeadline = true → m0 = true := fun h => hm0.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  -- Step 1: `entry`, `ra_learn`, `apply6`
  obtain ⟨before, hbefore_ok, hbefore_eq⟩ := deps.entry_spec s.nd env.source
  have hbefore_map : before.map readEntry = q.nd.cache (ip6Of env.source) := by
    rw [hbefore_eq, inv.cache_eq]
    cases (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of env.source))) with
    | none => rfl
    | some nb => cases h : nb.failed <;> simp [h]
  obtain ⟨after, hra_ok, hra_eq⟩ := ra_learn_ok rd.slla before
  rw [hbefore_map, hslla] at hra_eq
  have inv_m0 : StateInv c s { q with nd := { q.nd with missedDeadline := m0 } } :=
    inv.with_missedDeadline m0 hm0_mono
  have hafter_existing : ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      ∃ nb ∈ s.nd.cache.val, nb.address = env.source ∧ nb.failed = false ∧ nb.entry.reach = en.reach := by
    apply active_existing_of_find
    intro en ha
    have hreach_inj : ∀ r1 r2 : nd.Reach, readReach r1 = readReach r2 → r1 = r2 := by
      intro r1 r2 h; cases r1 <;> cases r2 <;> simp [readReach] at h <;> rfl
    rw [ha, Option.map_some, ← hbefore_map] at hra_eq
    unfold _root_.Link.Nd.Host.raLearn at hra_eq
    cases hs : _root_.Link.Calls.slla os with
    | none =>
      rw [hs] at hra_eq
      cases hb : before with
      | none => rw [hb] at hra_eq; cases hra_eq
      | some en0 =>
        rw [hb] at hra_eq; simp only [Option.map_some, Option.some.injEq] at hra_eq
        exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb], (hreach_inj en.reach en0.reach (congrArg _root_.Link.Nd.Host.Entry.reach hra_eq)).symm⟩)
    | some mac =>
      rw [hs] at hra_eq
      cases hb : before with
      | none =>
        rw [hb] at hra_eq; simp only [Option.map_none, Option.map_some, Option.some.injEq] at hra_eq
        exact Or.inl (hreach_inj en.reach .Stale (by simpa [readEntry, readReach] using congrArg _root_.Link.Nd.Host.Entry.reach hra_eq))
      | some en0 =>
        rw [hb] at hra_eq; simp only [Option.map_some] at hra_eq
        split at hra_eq
        · exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb], (hreach_inj en.reach en0.reach (congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hra_eq))).symm⟩)
        · exact Or.inl (hreach_inj en.reach .Stale (by simpa [readEntry, readReach] using congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hra_eq)))
  obtain ⟨s1, es1, q1, happ_ok, hs1_eq, hs1_noact, hrun1, hkind1, inv1⟩ :=
    deps.apply6_spec inv_m0 (fun h => hm0.mpr (Or.inr h)) env.source after nd.NO_ACTIONS .No
      (fun _ => ⟨hsrc_nz, hsrc_nm⟩) (fun _ _ _ => hsrc_nlb)
      (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS]) hafter_existing (fun _ _ _ => rfl)
  obtain ⟨hs1_routers, hs1_dests, hs1_gen, hs1_up, hs1_up_len, -, -⟩ := hs1_noact rfl
  have hs1_f : s1.now = s.now ∧ s1.nd.cur_hop_limit = s.nd.cur_hop_limit ∧
      s1.nd.base_reachable_ms = s.nd.base_reachable_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
      s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.link_mtu = s.nd.link_mtu ∧
      s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
      s1.nd.solicit_at = s.nd.solicit_at ∧ s1.nd.solicitations = s.nd.solicitations ∧
      s1.nd.enabled = s.nd.enabled ∧ s1.nd.enabled_at = s.nd.enabled_at ∧
      s1.nd.rs_delay = s.nd.rs_delay ∧ s1.nd.last_rs = s.nd.last_rs ∧
      s1.nd.dad_transmits = s.nd.dad_transmits ∧ s1.nd.loopback = s.nd.loopback ∧
      s1.nd.dest_next = s.nd.dest_next := by
    rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hlive1 : ∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 → s1.now.val < r.since.val + r.lifetime_ms.val := by
    rw [hs1_routers, hs1_f.1]; exact hlive
  -- Step 2: Variable updates & `sample_reachable`
  have fromU64U32_val : ∀ x : U32, (core.convert.num.FromU64U32.from x).val = x.val := by
    intro x
    simp only [core.convert.num.FromU64U32.from, UScalar.val, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := x.hBounds; simp [U32.numBits, UScalarTy.numBits] at this ⊢; omega)
  let hop_new : U8 := if hop != 0#u8 then hop else s1.nd.cur_hop_limit
  let reachable : U64 := core.convert.num.FromU64U32.from reachable_time
  have hreach_val : reachable.val = reachable_time.val := fromU64U32_val reachable_time
  have hreach_changed_spec :
      ∃ base_new reach_new seed_new,
        (if (reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms) then do
          let (i15, n) ← nd.Nd.sample_reachable Mem
            { s1.nd with base_reachable_ms := reachable, cur_hop_limit := hop_new } reachable
          ok (n.own, n.own_len, n.cache, n.routers, n.base_reachable_ms, i15,
            n.retrans_ms, n.cur_hop_limit, n.link_mtu, n.dad_transmits,
            n.loopback, n.solicitations, n.solicit_at, n.seed, n.generation,
            n.dests, n.enabled, n.enabled_at, n.rs_delay, n.last_rs, n.ns_unheld,
            n.dest_next)
        else
          ok (s1.nd.own, s1.nd.own_len, s1.nd.cache, s1.nd.routers,
            s1.nd.base_reachable_ms, s1.nd.reachable_ms,
            s1.nd.retrans_ms, hop_new, s1.nd.link_mtu, s1.nd.dad_transmits,
            s1.nd.loopback, s1.nd.solicitations, s1.nd.solicit_at,
            s1.nd.seed, s1.nd.generation, s1.nd.dests, s1.nd.enabled,
            s1.nd.enabled_at, s1.nd.rs_delay, s1.nd.last_rs, s1.nd.ns_unheld,
            s1.nd.dest_next)) =
        ok (s1.nd.own, s1.nd.own_len, s1.nd.cache, s1.nd.routers,
          base_new, reach_new,
          s1.nd.retrans_ms, hop_new, s1.nd.link_mtu, s1.nd.dad_transmits,
          s1.nd.loopback, s1.nd.solicitations, s1.nd.solicit_at,
          seed_new, s1.nd.generation, s1.nd.dests, s1.nd.enabled,
          s1.nd.enabled_at, s1.nd.rs_delay, s1.nd.last_rs, s1.nd.ns_unheld,
          s1.nd.dest_next) ∧
        base_new.val = (if reachable_time.val = 0 then s.nd.base_reachable_ms.val else reachable_time.val) ∧
        0 < reach_new.val ∧ base_new.val ≤ U32.max ∧
        _root_.Link.Nd.Host.ReachableTimeOk base_new.val reach_new.val ∧
        (base_new.val = s.nd.base_reachable_ms.val → reach_new = s1.nd.reachable_ms) := by
    by_cases hrc : ((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) = true
    · simp only [hrc, ↓reduceIte]
      simp only [Bool.and_eq_true, bne_iff_ne] at hrc
      have hrt_le : reachable_time.val ≤ U32.max := by
        have := reachable_time.hBounds
        simp [U32.max, U32.rMax, U32.numBits, UScalar.max, UScalar.size, UScalarTy.numBits] at this ⊢
        omega
      obtain ⟨sam, sd', hsam_ok, hsam_ok_prop⟩ :=
        sample_from_spec s1.nd.seed reachable (by rw [hreach_val]; exact hrt_le)
      have hsr : nd.Nd.sample_reachable Mem
          { s1.nd with base_reachable_ms := reachable, cur_hop_limit := hop_new } reachable =
          ok (sam, { s1.nd with base_reachable_ms := reachable, cur_hop_limit := hop_new, seed := sd' }) := by
        unfold nd.Nd.sample_reachable
        rw [hsam_ok, Std.bind_ok]
        rfl
      rw [hsr, Std.bind_ok]
      have hrt_nz : reachable_time.val ≠ 0 := fun h => hrc.1 (UScalar.eq_of_val_eq (by rw [hreach_val, h]; rfl))
      have hsam_pos : 0 < sam.val := by
        unfold _root_.Link.Nd.Host.ReachableTimeOk at hsam_ok_prop
        omega
      refine ⟨reachable, sam, sd', rfl, by simp [hreach_val, hrt_nz], hsam_pos,
        by rw [hreach_val]; exact hrt_le, hsam_ok_prop, ?_⟩
      intro heq
      exfalso
      apply hrc.2
      exact UScalar.eq_of_val_eq (by rw [hs1_f.2.2.1]; exact heq)
    · simp only [hrc, ↓reduceIte]
      have hcase : reachable_time.val = 0 ∨ reachable_time.val = s.nd.base_reachable_ms.val := by
        by_contra h
        push Not at h
        apply hrc
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨fun e => h.1 (by rw [← hreach_val, e]; rfl),
               fun e => h.2 (by rw [← hreach_val, e, hs1_f.2.2.1])⟩
      have hbase_eq : s1.nd.base_reachable_ms.val =
          (if reachable_time.val = 0 then s.nd.base_reachable_ms.val else reachable_time.val) := by
        rw [hs1_f.2.2.1]
        rcases hcase with h0 | heq
        · simp [h0]
        · simp [heq]
      refine ⟨s1.nd.base_reachable_ms, s1.nd.reachable_ms, s1.nd.seed, rfl, hbase_eq,
        by rw [hs1_f.2.2.2.1]; exact inv.reachable_bounds.1,
        by rw [hs1_f.2.2.1]; exact inv.reachable_bounds.2.1,
        by rw [hs1_f.2.2.1, hs1_f.2.2.2.1]; exact inv.reachable_bounds.2.2,
        fun _ => rfl⟩
  obtain ⟨base_new, reach_new, seed_new, hreach_eq, hbase_val, hreach_pos, hbase_le, hreach_rok, hreach_same⟩ :=
    hreach_changed_spec
  let retrans_new : U64 :=
    if retrans_timer != 0#u32 then core.convert.num.FromU64U32.from retrans_timer else s1.nd.retrans_ms
  have hretrans_val : retrans_new.val =
      (if retrans_timer.val = 0 then s.nd.retrans_ms.val else retrans_timer.val) := by
    by_cases h0 : retrans_timer = 0#u32
    · subst h0; simp [retrans_new, hs1_f.2.2.2.2.1]
    · have h0v : retrans_timer.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      simp only [retrans_new, bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte, h0v]
      exact fromU64U32_val retrans_timer
  have hretrans_bounds' : 0 < retrans_new.val ∧ retrans_new.val ≤ U32.max := by
    rw [hretrans_val]
    split
    · exact inv.retrans_bounds
    · rename_i hnz
      exact ⟨by omega, by
        have := retrans_timer.hBounds
        simp only [U32.max, U32.rMax, UScalar.max, UScalar.size, U32.numBits] at this ⊢
        omega⟩
  let mtu_new : U32 :=
    if (rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU) then rd.mtu else s1.nd.link_mtu
  have hmtu_range : rd.mtu = 0#u32 ∨ (1280 ≤ rd.mtu.val ∧ rd.mtu.val ≤ 1500) := by
    have h0 := hmtu 0
    have hr := foldl_mtu_range (_root_.Link.Calls.mtus os) 0 (Or.inl rfl)
    rw [h0] at hr
    by_cases hz : rd.mtu = 0#u32
    · exact Or.inl hz
    · simp only [hz, ↓reduceIte] at hr
      rcases hr with h0v | hrg
      · exact absurd (UScalar.eq_of_val_eq h0v) hz
      · exact Or.inr hrg
  have hmtu_val : mtu_new.val =
      (_root_.Link.Calls.mtus os).foldl (fun m x => if 1280 ≤ x ∧ x ≤ 1500 then x else m) s.nd.link_mtu.val := by
    rw [hmtu s.nd.link_mtu.val]
    have hmin : (nd.MIN_LINK_MTU : U32).val = 1280 := by simp [nd.MIN_LINK_MTU]
    have hmax : (nd.MAX_ETHERNET_MTU : U32).val = 1500 := by simp [nd.MAX_ETHERNET_MTU]
    have h0v : (0#u32).val = 0 := rfl
    rcases hmtu_range with hz | ⟨hlo, hhi⟩
    · have hcond : ((0#u32 >= nd.MIN_LINK_MTU) && (0#u32 <= nd.MAX_ETHERNET_MTU)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, ge_iff_le]
        left; intro hle; have hle' : nd.MIN_LINK_MTU.val ≤ (0#u32).val := hle; omega
      simp only [mtu_new, hz, hcond, Bool.false_eq_true, ↓reduceIte, hs1_f.2.2.2.2.2.1]
    · have hnz : rd.mtu ≠ 0#u32 := fun e => by rw [e] at hlo; simp at hlo
      have hcond : ((rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
        exact ⟨show nd.MIN_LINK_MTU.val ≤ rd.mtu.val by omega,
               show rd.mtu.val ≤ nd.MAX_ETHERNET_MTU.val by omega⟩
      simp only [mtu_new, hnz, hcond, ↓reduceIte]
  have hmtu_bounds' : 1280 ≤ mtu_new.val ∧ mtu_new.val ≤ 1500 := by
    have hmin : (nd.MIN_LINK_MTU : U32).val = 1280 := by simp [nd.MIN_LINK_MTU]
    have hmax : (nd.MAX_ETHERNET_MTU : U32).val = 1500 := by simp [nd.MAX_ETHERNET_MTU]
    have h0v : (0#u32).val = 0 := rfl
    rcases hmtu_range with hz | ⟨hlo, hhi⟩
    · have hcond : ((rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU)) = false := by
        rw [hz]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, ge_iff_le]
        left; intro hle; have hle' : nd.MIN_LINK_MTU.val ≤ (0#u32).val := hle; omega
      simp only [mtu_new, hcond, Bool.false_eq_true, ↓reduceIte, hs1_f.2.2.2.2.2.1]
      exact inv.mtu_bounds
    · have hcond : ((rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
        exact ⟨show nd.MIN_LINK_MTU.val ≤ rd.mtu.val by omega,
               show rd.mtu.val ≤ nd.MAX_ETHERNET_MTU.val by omega⟩
      simp only [mtu_new, hcond, ↓reduceIte]; exact ⟨hlo, hhi⟩
  have hhop_val : hop_new.val = (if hop.val = 0 then s.nd.cur_hop_limit.val else hop.val) := by
    by_cases h0 : hop = 0#u8
    · subst h0; simp [hop_new, hs1_f.2.1]
    · have h0v : hop.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      simp [hop_new, h0, h0v]
  let vars' : _root_.Link.Nd.Host.Variables :=
    ⟨mtu_new.val, hop_new.val, base_new.val, reach_new.val, retrans_new.val⟩
  have hvars'_eq : vars' = _root_.Link.Nd.Host.raVariables q.nd.vars
      ((if hop.val = 0 then none else some hop.val).getD 0)
      ((if reachable_time.val = 0 then none else some reachable_time.val).getD 0)
      ((if retrans_timer.val = 0 then none else some retrans_timer.val).getD 0)
      (_root_.Link.Calls.mtus os) _root_.Link.Nd.maxEthernetMtu reach_new.val := by
    have hh : (if hop.val = 0 then none else some hop.val).getD 0 = hop.val := by
      split <;> simp [*]
    have hr : (if reachable_time.val = 0 then none else some reachable_time.val).getD 0 = reachable_time.val := by
      split <;> simp [*]
    have hrt : (if retrans_timer.val = 0 then none else some retrans_timer.val).getD 0 = retrans_timer.val := by
      split <;> simp [*]
    rw [hh, hr, hrt, inv.vars_eq]
    unfold _root_.Link.Nd.Host.raVariables _root_.Link.Nd.minLinkMtu _root_.Link.Nd.maxEthernetMtu
    have hreach_field : reach_new.val =
        if (if reachable_time.val = 0 then s.nd.base_reachable_ms.val else reachable_time.val) =
            s.nd.base_reachable_ms.val then
          s.nd.reachable_ms.val
        else reach_new.val := by
      by_cases hbe : (if reachable_time.val = 0 then s.nd.base_reachable_ms.val else reachable_time.val) = s.nd.base_reachable_ms.val
      · simp only [hbe, ↓reduceIte]
        have := hreach_same (hbase_val.trans hbe)
        rw [this, hs1_f.2.2.2.1]
      · simp only [hbe, ↓reduceIte]
    simp only [vars', _root_.Link.Nd.Host.Variables.mk.injEq]
    exact ⟨hmtu_val, hhop_val, hbase_val, hreach_field, hretrans_val⟩
  -- Step 3: Parameters upward report if `hop` or `mtu` changed
  let nd_vars : ArrayNd :=
    { s1.nd with
      base_reachable_ms := base_new, reachable_ms := reach_new, retrans_ms := retrans_new,
      cur_hop_limit := hop_new, link_mtu := mtu_new, seed := seed_new }
  let s1_vars : ArrayLink := { s1 with nd := nd_vars }
  have hparams_changed_iff :
      ((hop_new != s1.nd.cur_hop_limit) || (mtu_new != s1.nd.link_mtu)) = true ↔
        vars'.parameters ≠ q.nd.vars.parameters := by
    rw [inv.vars_eq]
    simp only [vars', _root_.Link.Nd.Host.Variables.parameters, Bool.or_eq_true, bne_iff_ne, ne_eq,
      StackBoundary.LinkParameters.mk.injEq, not_and_or, hs1_f.2.1, hs1_f.2.2.2.2.2.1]
    constructor
    · rintro (h | h)
      · exact Or.inr (fun e => h (UScalar.eq_of_val_eq e))
      · exact Or.inl (fun e => h (UScalar.eq_of_val_eq e))
    · rintro (h | h)
      · exact Or.inr (fun e => h (congrArg UScalar.val e))
      · exact Or.inl (fun e => h (congrArg UScalar.val e))
  have hs2_exists :
      ∃ s2 : ArrayLink,
        (if (hop_new != s1.nd.cur_hop_limit) || (mtu_new != s1.nd.link_mtu) then do
          let lp ← discovery.Link.parameters Mem s1_vars
          let (_, self3) ← fictionet_layer_link.Link.owe_up Mem s1_vars (OwedUp.Parameters lp)
          ok self3
        else ok s1_vars) = ok s2 ∧
        s2 = { s1_vars with owed_up := s2.owed_up, owed_up_len := s2.owed_up_len } ∧
        s2.owed_up_len.val ≤ 32 ∧
        (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp =
          _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp
            (if vars'.parameters = q.nd.vars.parameters then [] else [.parameters vars'.parameters]) := by
    by_cases hpc : ((hop_new != s1.nd.cur_hop_limit) || (mtu_new != s1.nd.link_mtu)) = true
    · have hne_p : vars'.parameters ≠ q.nd.vars.parameters := hparams_changed_iff.mp hpc
      simp only [hpc, ↓reduceIte, hne_p]
      have upperHeadBound : s1_vars.owed_up_start.val < 32 := inv1.owed_up_start_lt
      have upperLengthBound : s1_vars.owed_up_len.val ≤ 32 := by simp [s1_vars, hs1_up_len]; exact hup_len
      obtain ⟨_, s2, howe_ok, -, hlen2, -, hs2_eq, hring2⟩ :=
        deps.owe_up_any_spec s1_vars (OwedUp.Parameters { link_mtu := mtu_new, cur_hop_limit := hop_new }) upperHeadBound upperLengthBound
      refine ⟨s2, ?_, hs2_eq, hlen2, ?_⟩
      · unfold discovery.Link.parameters
        simp only [s1_vars, nd_vars, Std.bind_ok, howe_ok]
        rfl
      · rw [hring2, inv.maxOwedUp_eq]
        have hprev : (ringElems s1_vars.owed_up.val s1_vars.owed_up_start.val s1_vars.owed_up_len.val 32).map readOwedUp = q.nd.owedUp := by
          have hs1_st : s1.owed_up_start = s.owed_up_start := by rw [hs1_eq]
          simp only [s1_vars, hs1_up, hs1_up_len, hs1_st]
          exact inv.owed_up_eq.symm
        rw [hprev]; rfl
    · have heq_p : vars'.parameters = q.nd.vars.parameters := by
        by_contra hne; exact hpc (hparams_changed_iff.mpr hne)
      simp only [hpc, ↓reduceIte, heq_p, _root_.Link.Calls.pushOwedUp, List.append_nil]
      refine ⟨s1_vars, rfl, rfl, by simp [s1_vars, hs1_up_len]; exact hup_len, ?_⟩
      have hs1_st : s1.owed_up_start = s.owed_up_start := by rw [hs1_eq]
      simp only [s1_vars, hs1_up, hs1_up_len, hs1_st, ite_self]
      exact inv.owed_up_eq.symm
  obtain ⟨s2, hs2_ok, hs2_eq, hs2_up_le, hs2_up_ring⟩ := hs2_exists
  -- Step 4: `router_lifetime` via `deps.router_lifetime_spec` on `inv1` + `router_lifetime_congr`
  obtain ⟨s1_rl, es_rl, q1_rl, hrl1_ok, hs1_rl_eq, hrun_rl, hkind_rl, ⟨m_rl, hm_rl_mono, hq1_rl_eq⟩, inv1_rl⟩ :=
    deps.router_lifetime_spec inv1 env.source lifetime hsrc_nz hlive1
  have hs2_congr_eqs : s1.nd.routers = s2.nd.routers ∧ s1.nd.dests = s2.nd.dests ∧
      s1.nd.generation = s2.nd.generation ∧ s1.due = s2.due := by
    rw [hs2_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  let s3 : ArrayLink :=
    { s2 with
      nd := { s2.nd with routers := s1_rl.nd.routers, dests := s1_rl.nd.dests, generation := s1_rl.nd.generation }
      due := s1_rl.due }
  have hrl2_ok : discovery.Link.router_lifetime Mem s2 s2.now env.source lifetime = ok s3 := by
    have hnow2 : s2.now = s1.now := by rw [hs2_eq]
    rw [hnow2]
    exact router_lifetime_congr s1 s2 s1.now env.source lifetime
      hs2_congr_eqs.1 hs2_congr_eqs.2.1 hs2_congr_eqs.2.2.1 hs2_congr_eqs.2.2.2 hrl1_ok hs1_rl_eq
  -- Step 5: Construct `Step.nd` and lift both `es1` and `es_rl`
  let dl_ra := _root_.Link.Nd.Host.routerUpdate s.now.val lifetime.val (q.nd.routers (ip6Of env.source))
  let routers_ra : _root_.Link.Nd.Ip6 → Option Nat :=
    fun x => if x = ip6Of env.source then dl_ra else q.nd.routers x
  let dest_ra : _root_.Link.Nd.Host.DestinationCache :=
    if (q.nd.routers (ip6Of env.source)).isSome && dl_ra = none then
      q.nd.dest.dropRouter (ip6Of env.source)
    else q.nd.dest
  let ras_ra : List Nat := if lifetime.val = 0 then q.nd.ras else q.nd.ras ++ [s.now.val]
  let rca_ra : Nat :=
    if vars'.retransTimer ≠ q.nd.vars.retransTimer then
      s.now.val
    else q.nd.retransChangedAt
  let owedUp_ra : List _root_.Link.Calls.Up :=
    _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp
      (if vars'.parameters = q.nd.vars.parameters then [] else [.parameters vars'.parameters])
  let n_nd : _root_.Link.Calls.NdState :=
    { q.nd.setObservedEntry s.now.val (ip6Of env.source) (after.map readEntry) false with
      vars := vars', routers := routers_ra, dest := dest_ra,
      ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra }
  have hm0_or : (q.nd.missedDeadline || m0) = m0 := by
    cases hqm : q.nd.missedDeadline
    · simp
    · simp [hm0_mono hqm]
  let q_nd : _root_.Link.Calls.State := { q with nd := { n_nd with missedDeadline := m0 } }
  have hstep_nd : _root_.Link.Calls.Step c q
      (.nd b f s.now.val ip icmp (.accept (LinkNdValidate.bodyView rd.header) os) false) q_nd := by
    refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, n_nd, ?_, ?_, ?_⟩
    · simp only [inv.ipv6_enabled, hident, hnlb, hnmc, and_self, ↓reduceIte]; exact hrec
    · simp only [hrd_hdr, LinkNdValidate.bodyView, _root_.Link.Calls.Accepts]
      refine ⟨reach_new.val, vars', ?_, hvars'_eq, ?_⟩
      · have hbase_match : (if (if reachable_time.val = 0 then none else some reachable_time.val).getD 0 = 0
            then q.nd.vars.baseReachableTime
            else (if reachable_time.val = 0 then none else some reachable_time.val).getD 0) = base_new.val := by
          rw [inv.vars_eq, hbase_val]
          by_cases h0 : reachable_time.val = 0 <;> simp [h0]
        rw [hbase_match]; exact hreach_rok
      · simp only [n_nd, hip_src, hra_eq, dl_ra, routers_ra, dest_ra, ras_ra, rca_ra, owedUp_ra]
    · simp [n_nd, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
    · simp only [hrd_hdr, LinkNdValidate.bodyView, q_nd, hqat]
      simp [n_nd, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm0_or]
  -- Lift `es1` (from `apply6`) onto `q_nd`
  let q_app0 : _root_.Link.Calls.State :=
    { q with nd :=
        (({ q with nd := { q.nd with missedDeadline := m0 } }).nd.setObservedEntry s.now.val (ip6Of env.source)
          (after.map readEntry) false) }
  have hrun1' : Machines.Rfc.Runs (fun x => x = q_app0) (_root_.Link.Calls.Step c) es1 q1 := by
    simpa [q_app0, _root_.Link.Calls.NdState.act] using hrun1
  have hov_app0 : q_app0.nd.Overdue c s.now.val → q_app0.nd.missedDeadline = true ∨ OverdueAnycastNa q_app0.nd s.now.val := by
    intro hov
    have hov_q : (q.nd.setObservedEntry s.now.val (ip6Of env.source)
        (_root_.Link.Nd.Host.raLearn (_root_.Link.Calls.slla os) (q.nd.cache (ip6Of env.source))) false).Overdue c s.now.val := by
      simpa [q_app0, hra_eq, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.Overdue,
        _root_.Link.Calls.NdState.test] using hov
    rcases overdue_after_raLearn_or_na inv hov_q with hq_ov | hna
    · exact Or.inl (hm0.mpr (Or.inr hq_ov))
    · exact Or.inr (by simpa [q_app0, hra_eq, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, OverdueAnycastNa] using hna)
  obtain ⟨m1_ra, hm1_ra, hov1_ra, hrun1_lift⟩ :=
    lift_runs_ra_fields vars' routers_ra dest_ra ras_ra rca_ra owedUp_ra m0 id hov_app0 hrun1'
      (fun e he => by
        rcases hkind1 e he with ⟨a, rfl⟩ | ⟨act, rfl⟩
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr ⟨ip6Of env.source, act, rfl⟩)
  -- Check that `q1`'s `routers` & `dest` equal `q.nd.routers` & `q.nd.dest`
  have hq1_rd : q1.nd.routers = q.nd.routers ∧ q1.nd.dest = q.nd.dest ∧ q1.nd.vars = q.nd.vars ∧
      q1.nd.ras = q.nd.ras ∧ q1.nd.retransChangedAt = q.nd.retransChangedAt ∧ q1.nd.owedUp = q.nd.owedUp := by
    have haux : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
        (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act)) →
        qb.nd.routers = qa.nd.routers ∧ qb.nd.dest = qa.nd.dest ∧ qb.nd.vars = qa.nd.vars ∧
        qb.nd.ras = qa.nd.ras ∧ qb.nd.retransChangedAt = qa.nd.retransChangedAt ∧ qb.nd.owedUp = qa.nd.owedUp := by
      intro qa qb es hr hk
      induction hr with
      | nil h => subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      | snoc _ hst ih =>
        have hp := ih (fun e he => hk e (List.mem_append_left _ he))
        rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨a, rfl⟩ | ⟨act, rfl⟩
        · rcases hst with ⟨_, _, _, _, _, _, hq'⟩; subst hq'; exact hp
        · rcases hst with ⟨_, _, _, _, _, _, hq'⟩; subst hq'; exact hp
    simpa [q_app0, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry] using haux hrun1' hkind1
  -- Show `q1_rl_pre` (starting state of `hrun_rl`) matches `q1` with `routers_ra`, `dest_ra`
  let q1_rl_pre : _root_.Link.Calls.State :=
    if lifetime = 0#u16 then
      { q1 with nd := { q1.nd with
          routers := fun x => if x = ip6Of env.source then none else q1.nd.routers x
          dest := if (q1.nd.routers (ip6Of env.source)).isSome then q1.nd.dest.dropRouter (ip6Of env.source) else q1.nd.dest } }
    else
      { q1 with nd := { q1.nd with
          routers := fun x => if x = ip6Of env.source then some (s1.now.val + 1000 * lifetime.val) else q1.nd.routers x } }
  have hq1_rl_pre_eq : q1_rl_pre = { q1 with nd := { q1.nd with routers := routers_ra, dest := dest_ra } } := by
    by_cases h0 : lifetime = 0#u16
    · subst h0
      have hdl : dl_ra = none := by
        simp only [dl_ra, _root_.Link.Nd.Host.routerUpdate, show (0#u16).val = 0 from rfl, ↓reduceIte]
        cases q.nd.routers (ip6Of env.source) <;> rfl
      simp only [q1_rl_pre, ↓reduceIte, routers_ra, dest_ra, hdl, hq1_rd.1, hq1_rd.2.1,
        decide_true, Bool.and_true]
    · have h0v : lifetime.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
      have hdl : dl_ra = some (s.now.val + 1000 * lifetime.val) := by
        simp only [dl_ra, _root_.Link.Nd.Host.routerUpdate, h0v, ↓reduceIte]
        cases q.nd.routers (ip6Of env.source) <;> rfl
      simp only [q1_rl_pre, h0, ↓reduceIte, routers_ra, dest_ra, hdl, hq1_rd.1, hq1_rd.2.1, hs1_f.1,
        reduceCtorEq, decide_false, Bool.and_false, Bool.false_eq_true]
  have hov_rl_pre : q1_rl_pre.nd.Overdue c s.now.val →
      q1_rl_pre.nd.missedDeadline = true ∨ OverdueAnycastNa q1_rl_pre.nd s.now.val := by
    rw [hq1_rl_pre_eq]
    intro hov
    have hov1 : q1.nd.Overdue c s.now.val := _root_.Link.Calls.overdue_of_routers_update c q1.nd s.now.val routers_ra dest_ra
      (fun a dd h => by
        simp only [routers_ra] at h
        split at h
        · right
          revert h
          simp only [dl_ra, _root_.Link.Nd.Host.routerUpdate]
          cases q.nd.routers (ip6Of env.source) <;> dsimp only <;> split <;> intro h <;> cases h <;> omega
        · left; rw [hq1_rd.1]; exact h) hov
    exact hov1_ra hov1
  -- Lift `es_rl` onto `q1` with RA fields
  have hrun_rl_s : Machines.Rfc.Runs (fun x => x = q1_rl_pre) (_root_.Link.Calls.Step c) es_rl q1_rl := by
    simpa [q1_rl_pre, hs1_f.1] using hrun_rl
  obtain ⟨m2_ra, hm2_ra, hrun_rl_lift⟩ :=
    lift_runs_collectRouter_ra vars' ras_ra rca_ra owedUp_ra m1_ra
      (by rw [hq1_rl_pre_eq]; exact hm1_ra) hov_rl_pre hrun_rl_s
      (by simpa [hs1_f.1] using hkind_rl)
  have hrun_rl_lift' : Machines.Rfc.Runs
      (fun x => x = { q1 with nd := { q1.nd with
        vars := vars', routers := routers_ra, dest := dest_ra,
        ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, missedDeadline := m1_ra } })
      (_root_.Link.Calls.Step c) es_rl
      { q1_rl with nd := { q1_rl.nd with
        vars := vars', ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, missedDeadline := m2_ra } } := by
    simpa [hq1_rl_pre_eq] using hrun_rl_lift
  let q_final : _root_.Link.Calls.State :=
    { q1_rl with nd := { q1_rl.nd with
      vars := vars', ras := ras_ra, retransChangedAt := rca_ra, owedUp := owedUp_ra, missedDeadline := m2_ra } }
  -- Step 6: `solicit_at` update + optional `refresh_deadlines` + `next_due`
  let s4 : ArrayLink :=
    if lifetime != 0#u16 then { s3 with nd := { s3.nd with solicit_at := core.num.U64.MAX } } else s3
  have hs4_ok : (if lifetime != 0#u16 then ok { s3 with nd := { s3.nd with solicit_at := core.num.U64.MAX } } else ok s3) = ok s4 := by
    by_cases h0 : (lifetime != 0#u16) = true <;> simp [s4, h0]
  have hs4_f : s4.medium = s1_rl.medium ∧ s4.address = s1_rl.address ∧ s4.addresses = s1_rl.addresses ∧
      s4.addresses_len = s1_rl.addresses_len ∧ s4.neighbours = s1_rl.neighbours ∧
      s4.keep_ms = s1_rl.keep_ms ∧ s4.owed = s1_rl.owed ∧ s4.owed_start = s1_rl.owed_start ∧
      s4.owed_len = s1_rl.owed_len ∧ s4.owed_up_start = s1_rl.owed_up_start ∧
      s4.owed_up = s2.owed_up ∧ s4.owed_up_len = s2.owed_up_len ∧
      s4.now = s1_rl.now ∧ s4.due = s1_rl.due ∧ s4.unheld_since = s1_rl.unheld_since ∧
      s4.arp_due = s1_rl.arp_due ∧
      s4.nd.own = s1_rl.nd.own ∧ s4.nd.own_len = s1_rl.nd.own_len ∧
      s4.nd.cache = s1_rl.nd.cache ∧ s4.nd.routers = s1_rl.nd.routers ∧
      s4.nd.base_reachable_ms = base_new ∧ s4.nd.reachable_ms = reach_new ∧
      s4.nd.retrans_ms = retrans_new ∧ s4.nd.cur_hop_limit = hop_new ∧
      s4.nd.link_mtu = mtu_new ∧ s4.nd.dad_transmits = s1_rl.nd.dad_transmits ∧
      s4.nd.loopback = s1_rl.nd.loopback ∧ s4.nd.solicitations = s1_rl.nd.solicitations ∧
      s4.nd.dests = s1_rl.nd.dests ∧ s4.nd.enabled = s1_rl.nd.enabled ∧
      s4.nd.enabled_at = s1_rl.nd.enabled_at ∧ s4.nd.rs_delay = s1_rl.nd.rs_delay ∧
      s4.nd.last_rs = s1_rl.nd.last_rs ∧ s4.nd.ns_unheld = s1_rl.nd.ns_unheld ∧
      s4.nd.dest_next = s1_rl.nd.dest_next := by
    have h1 : s3.medium = s1_rl.medium ∧ s3.address = s1_rl.address ∧ s3.addresses = s1_rl.addresses ∧
        s3.addresses_len = s1_rl.addresses_len ∧ s3.neighbours = s1_rl.neighbours ∧
        s3.keep_ms = s1_rl.keep_ms ∧ s3.owed = s1_rl.owed ∧ s3.owed_start = s1_rl.owed_start ∧
        s3.owed_len = s1_rl.owed_len ∧ s3.owed_up_start = s1_rl.owed_up_start ∧
        s3.owed_up = s2.owed_up ∧ s3.owed_up_len = s2.owed_up_len ∧
        s3.now = s1_rl.now ∧ s3.due = s1_rl.due ∧ s3.unheld_since = s1_rl.unheld_since ∧
        s3.arp_due = s1_rl.arp_due ∧
        s3.nd.own = s1_rl.nd.own ∧ s3.nd.own_len = s1_rl.nd.own_len ∧
        s3.nd.cache = s1_rl.nd.cache ∧ s3.nd.routers = s1_rl.nd.routers ∧
        s3.nd.base_reachable_ms = base_new ∧ s3.nd.reachable_ms = reach_new ∧
        s3.nd.retrans_ms = retrans_new ∧ s3.nd.cur_hop_limit = hop_new ∧
        s3.nd.link_mtu = mtu_new ∧ s3.nd.dad_transmits = s1_rl.nd.dad_transmits ∧
        s3.nd.loopback = s1_rl.nd.loopback ∧ s3.nd.solicitations = s1_rl.nd.solicitations ∧
        s3.nd.dests = s1_rl.nd.dests ∧ s3.nd.enabled = s1_rl.nd.enabled ∧
        s3.nd.enabled_at = s1_rl.nd.enabled_at ∧ s3.nd.rs_delay = s1_rl.nd.rs_delay ∧
        s3.nd.last_rs = s1_rl.nd.last_rs ∧ s3.nd.ns_unheld = s1_rl.nd.ns_unheld ∧
        s3.nd.dest_next = s1_rl.nd.dest_next := by
      dsimp only [s3]; rw [hs2_eq]; dsimp only [s1_vars, nd_vars]
      rw [hs1_rl_eq]
      repeat' (first | exact ⟨rfl, rfl⟩ | refine ⟨rfl, ?_⟩)
    by_cases h0 : (lifetime != 0#u16) = true <;> simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;> exact h1
  have hbc4 : s4.ipv4_broadcasts = s1_rl.ipv4_broadcasts := by
    have h3 : s3.ipv4_broadcasts = s1_rl.ipv4_broadcasts := by
      dsimp only [s3]; rw [hs2_eq]; dsimp only [s1_vars, nd_vars]
      rw [hs1_rl_eq]
    by_cases h0 : (lifetime != 0#u16) = true <;> simp only [s4, h0, ↓reduceIte, Bool.false_eq_true] <;> exact h3
  have hs4_sol : s4.nd.solicit_at = if lifetime != 0#u16 then core.num.U64.MAX else s1_rl.nd.solicit_at := by
    have hs3_sol : s3.nd.solicit_at = s1_rl.nd.solicit_at := by
      rw [hs1_rl_eq]; simp only [s3]; rw [hs2_eq]
    by_cases h0 : (lifetime != 0#u16) = true <;> simp [s4, h0, hs3_sol]
  have hcool4 : NdCooldownInv s4.nd.cache.val s4.now.val q_final.nd := by
    rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.1, hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact inv1_rl.nd_cooldown
  have hs_final_exists :
      ∃ s_fin : ArrayLink,
        (if ((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) || (retrans_timer != 0#u32) then do
          let self5 ← discovery.Link.refresh_deadlines Mem s4
          let i17 ← discovery.Link.next_due Mem self5
          ok { self5 with due := i17 }
        else ok s4) = ok s_fin ∧
        RsFieldsPreserved s s_fin ∧
        StateInv c s_fin q_final := by
    -- Helper to assemble `StateInv c sf q_final` once deadlines & due_bound match
    have hmk_inv : ∀ (sf : ArrayLink),
        sf = { s4 with nd := { s4.nd with own := sf.nd.own, cache := sf.nd.cache }, due := sf.due } →
        (∀ j < 4, ∀ o, s4.nd.own.val[j]? = some o →
          ∃ o', sf.nd.own.val[j]? = some o' ∧
            o' = { o with deadline := o'.deadline } ∧
            (j < s4.nd.own_len.val ∧ o.state = .Tentative →
              o'.deadline.val = dadDeadlineVal o retrans_new) ∧
            (¬ (j < s4.nd.own_len.val ∧ o.state = .Tentative) → o' = o)) →
        (∀ j < 8, ∀ n, s4.nd.cache.val[j]? = some n →
          ∃ n', sf.nd.cache.val[j]? = some n' ∧
            n' = { n with deadline := n'.deadline } ∧
            (n.address ≠ 0#u128 ∧ n.failed = false → n'.deadline.val = cacheDeadline sf.nd n') ∧
            (n.address = 0#u128 ∨ n.failed = true → n' = n)) →
        dueBound sf →
        NdCooldownInv sf.nd.cache.val sf.now.val q_final.nd →
        StateInv c sf q_final := by
      intro sf hsf_eq hown_ref hcache_ref hdue_sf hcool
      have hsf_f : sf.medium = s1_rl.medium ∧ sf.address = s1_rl.address ∧ sf.addresses = s1_rl.addresses ∧
          sf.addresses_len = s1_rl.addresses_len ∧ sf.neighbours = s1_rl.neighbours ∧
          sf.keep_ms = s1_rl.keep_ms ∧ sf.owed = s1_rl.owed ∧ sf.owed_start = s1_rl.owed_start ∧
          sf.owed_len = s1_rl.owed_len ∧ sf.owed_up_start = s1_rl.owed_up_start ∧
          sf.owed_up = s2.owed_up ∧ sf.owed_up_len = s2.owed_up_len ∧
          sf.now = s1_rl.now ∧ sf.unheld_since = s1_rl.unheld_since ∧ sf.arp_due = s1_rl.arp_due ∧
          sf.nd.own_len = s1_rl.nd.own_len ∧ sf.nd.routers = s1_rl.nd.routers ∧
          sf.nd.base_reachable_ms = base_new ∧ sf.nd.reachable_ms = reach_new ∧
          sf.nd.retrans_ms = retrans_new ∧ sf.nd.cur_hop_limit = hop_new ∧
          sf.nd.link_mtu = mtu_new ∧ sf.nd.dad_transmits = s1_rl.nd.dad_transmits ∧
          sf.nd.loopback = s1_rl.nd.loopback ∧ sf.nd.solicitations = s1_rl.nd.solicitations ∧
          sf.nd.solicit_at = s4.nd.solicit_at ∧ sf.nd.dests = s1_rl.nd.dests ∧
          sf.nd.enabled = s1_rl.nd.enabled ∧ sf.nd.enabled_at = s1_rl.nd.enabled_at ∧
          sf.nd.rs_delay = s1_rl.nd.rs_delay ∧ sf.nd.last_rs = s1_rl.nd.last_rs ∧
          sf.nd.ns_unheld = s1_rl.nd.ns_unheld ∧ sf.nd.dest_next = s1_rl.nd.dest_next := by
        rcases hs4_f with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h15, h16, _, h18, _, h20,
          h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35⟩
        rw [hsf_eq]
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h15, h16, h18, h20, h21, h22, h23, h24,
          h25, h26, h27, h28, rfl, h29, h30, h31, h32, h33, h34, h35⟩
      have hown_get : ∀ j < 4, ∀ o', sf.nd.own.val[j]? = some o' →
          ∃ o, s1_rl.nd.own.val[j]? = some o ∧ o' = { o with deadline := o'.deadline } ∧
            (j < s1_rl.nd.own_len.val ∧ o.state = .Tentative →
              o'.deadline.val = dadDeadlineVal o retrans_new) ∧
            (¬ (j < s1_rl.nd.own_len.val ∧ o.state = .Tentative) → o' = o) := by
        intro j hj o' ho'
        have hlen4 : s4.nd.own.val.length = 4 := s4.nd.own.property
        let o := s4.nd.own.val[j]'(by omega)
        have ho : s4.nd.own.val[j]? = some o := List.getElem?_eq_getElem (by omega)
        obtain ⟨o'', ho'', heq1, h1, h2⟩ := hown_ref j hj o ho
        rw [ho'] at ho''; cases ho''
        rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at ho
        rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1 h2
        exact ⟨o, ho, heq1, h1, h2⟩
      have hcache_get : ∀ j < 8, ∀ n', sf.nd.cache.val[j]? = some n' →
          ∃ n, s1_rl.nd.cache.val[j]? = some n ∧ n' = { n with deadline := n'.deadline } ∧
            (n.address ≠ 0#u128 ∧ n.failed = false → n'.deadline.val = cacheDeadline sf.nd n') ∧
            (n.address = 0#u128 ∨ n.failed = true → n' = n) := by
        intro j hj n' hn'
        have hlen8 : s4.nd.cache.val.length = 8 := s4.nd.cache.property
        let n := s4.nd.cache.val[j]'(by omega)
        have hn : s4.nd.cache.val[j]? = some n := List.getElem?_eq_getElem (by omega)
        obtain ⟨n'', hn'', heq1, h1, h2⟩ := hcache_ref j hj n hn
        rw [hn'] at hn''; cases hn''
        rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hn
        exact ⟨n, hn, heq1, h1, h2⟩
      have hown_len_eq : sf.nd.own_len = s1_rl.nd.own_len := hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hown_addr_map : (sf.nd.own.val.take sf.nd.own_len.val).map nd.Own.address =
          (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).map nd.Own.address := by
        apply List.ext_getElem
        · simp [hown_len_eq, sf.nd.own.property, s1_rl.nd.own.property]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_take]
          have hi4 : i < 4 := by
            have := inv1_rl.own_len_le
            simp only [List.length_map, List.length_take, sf.nd.own.property, hown_len_eq] at h1; omega
          have ho' := List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)
          obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 _ ho'
          have ho_g := List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)
          rw [ho] at ho_g; cases ho_g
          rw [heq]
      have hown_fm : (sf.nd.own.val.take sf.nd.own_len.val).filterMap ((fun o =>
            match o.state with
            | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
            | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
            | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) =
          (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).filterMap ((fun o =>
            match o.state with
            | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
            | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
            | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) := by
        have hlen_t : (sf.nd.own.val.take sf.nd.own_len.val).length =
            (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).length := by
          simp [hown_len_eq, sf.nd.own.property, s1_rl.nd.own.property]
        have hgen : ∀ (l1 l2 : List nd.Own), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
              (l1[i]'h1).address = (l2[i]'h2).address ∧
              (l1[i]'h1).anycast = (l2[i]'h2).anycast ∧
              (l1[i]'h1).state = (l2[i]'h2).state ∧
              (l1[i]'h1).dad = (l2[i]'h2).dad) →
            l1.filterMap ((fun o =>
              match o.state with
              | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
              | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
              | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) =
            l2.filterMap ((fun o =>
              match o.state with
              | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, o.dad.received.val⟩, none, none⟩
              | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
              | .Duplicate => none) : nd.Own → Option _root_.Link.Nd.Host.OwnAddress) := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
          | cons a1 t1 ih =>
            intro l2 hl hall
            cases l2 with
            | nil => simp at hl
            | cons a2 t2 =>
              have h0 := hall 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have htl := ih t2 (by simpa using hl) (fun i h1 h2 => by
                have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                simpa only [List.getElem_cons_succ] using h)
              simp only [List.filterMap_cons, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, htl]
        apply hgen _ _ hlen_t
        intro i h1 h2
        have hi4 : i < 4 := by
          have := inv1_rl.own_len_le
          simp only [List.length_take, sf.nd.own.property, hown_len_eq] at h1; omega
        have ho' := List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)
        obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 _ ho'
        have ho_g := List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)
        rw [ho] at ho_g; cases ho_g
        simp only [List.getElem_take]; rw [heq]; exact ⟨rfl, rfl, rfl, rfl⟩
      have hcache_equiv : ∀ (f1 : nd.Neighbour6 → Bool), (∀ n d, f1 { n with deadline := d } = f1 n) →
          sf.nd.cache.val.countP f1 = s1_rl.nd.cache.val.countP f1 := by
        intro f1 hinv_d
        have hgen : ∀ (l1 l2 : List nd.Neighbour6), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length), f1 (l1[i]'h1) = f1 (l2[i]'h2)) →
            l1.countP f1 = l2.countP f1 := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
          | cons a1 t1 ih =>
            intro l2 hl hall
            cases l2 with
            | nil => simp at hl
            | cons a2 t2 =>
              have h0 := hall 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have htl := ih t2 (by simpa using hl) (fun i h1 h2 => by
                have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                simpa only [List.getElem_cons_succ] using h)
              simp only [List.countP_cons, h0, htl]
        apply hgen _ _ (by rw [sf.nd.cache.property, s1_rl.nd.cache.property])
        intro i h1 h2
        have hi8 : i < 8 := by rw [sf.nd.cache.property] at h1; exact h1
        have hn' := List.getElem?_eq_getElem h1
        obtain ⟨n, hn, heq, -, -⟩ := hcache_get i hi8 _ hn'
        have hn_g := List.getElem?_eq_getElem h2
        rw [hn] at hn_g; cases hn_g
        rw [heq, hinv_d]
      have hcache_find : ∀ a : _root_.Link.Nd.Ip6,
          (sf.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) =
          (s1_rl.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
        intro a
        have hgen : ∀ (l1 l2 : List nd.Neighbour6), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
              (l1[i]'h1).address = (l2[i]'h2).address ∧ (l1[i]'h1).entry = (l2[i]'h2).entry ∧
                (l1[i]'h1).failed = (l2[i]'h2).failed) →
            (l1.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) =
            (l2.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
          | cons a1 t1 ih =>
            intro l2 hl hall
            cases l2 with
            | nil => simp at hl
            | cons a2 t2 =>
              have h0 := hall 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              simp only [List.find?_cons, h0.1]
              split
              · simp only [Option.bind_some, h0.2.1, h0.2.2]
              · exact ih t2 (by simpa using hl) (fun i h1 h2 => by
                  have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                  simpa only [List.getElem_cons_succ] using h)
        apply hgen _ _ (by rw [sf.nd.cache.property, s1_rl.nd.cache.property])
        intro i h1 h2
        have hi8 : i < 8 := by rw [sf.nd.cache.property] at h1; exact h1
        have hn' := List.getElem?_eq_getElem h1
        obtain ⟨n, hn, heq, -, -⟩ := hcache_get i hi8 _ hn'
        have hn_g := List.getElem?_eq_getElem h2
        rw [hn] at hn_g; cases hn_g
        rw [heq]; exact ⟨rfl, rfl, rfl⟩
      have hcache_owedNs :
          (sf.nd.cache.val.filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) =
          (s1_rl.nd.cache.val.filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
        have hgen : ∀ (l1 l2 : List nd.Neighbour6), l1.length = l2.length →
            (∀ i (h1 : i < l1.length) (h2 : i < l2.length),
              (l1[i]'h1).address = (l2[i]'h2).address ∧ (l1[i]'h1).want_ns = (l2[i]'h2).want_ns) →
            (l1.filterMap fun n =>
              if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) =
            (l2.filterMap fun n =>
              if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
          intro l1
          induction l1 with
          | nil => intro l2 hl _; cases l2 <;> [rfl; simp at hl]
          | cons a1 t1 ih =>
            intro l2 hl hall
            cases l2 with
            | nil => simp at hl
            | cons a2 t2 =>
              have h0 := hall 0 (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have htl := ih t2 (by simpa using hl) (fun i h1 h2 => by
                have h := hall (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
                simpa only [List.getElem_cons_succ] using h)
              simp only [List.filterMap_cons, h0.1, h0.2, htl]
        apply hgen _ _ (by rw [sf.nd.cache.property, s1_rl.nd.cache.property])
        intro i h1 h2
        have hi8 : i < 8 := by rw [sf.nd.cache.property] at h1; exact h1
        have hn' := List.getElem?_eq_getElem h1
        obtain ⟨n, hn, heq, -, -⟩ := hcache_get i hi8 _ hn'
        have hn_g := List.getElem?_eq_getElem h2
        rw [hn] at hn_g; cases hn_g
        rw [heq]; exact ⟨rfl, rfl⟩
      have hnow_eq : sf.now = s.now := hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hs1_rl_eq]; exact hs1_f.1)
      refine
        { medium := hsf_f.1.trans inv1_rl.medium
          bareIp_false := inv1_rl.bareIp_false
          maxAddrs4_eq := inv1_rl.maxAddrs4_eq
          maxAddrs6_eq := inv1_rl.maxAddrs6_eq
          maxOwedUp_eq := inv1_rl.maxOwedUp_eq
          maxResolutionOwedUp_eq := inv1_rl.maxResolutionOwedUp_eq
          supportsLifetimes_eq := inv1_rl.supportsLifetimes_eq
          station_hrd := inv1_rl.station_hrd
          station_hw := by rw [hsf_f.2.1]; exact inv1_rl.station_hw
          station_mac := by rw [hsf_f.2.1]; exact inv1_rl.station_mac
          station_active := inv1_rl.station_active
          station_promisc := inv1_rl.station_promisc
          station_timeout := by rw [hsf_f.2.2.2.2.2.1]; exact inv1_rl.station_timeout
          keep_ms_eq := hsf_f.2.2.2.2.2.1.trans inv1_rl.keep_ms_eq
          transmits_eq := by rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.transmits_eq
          dad_one := hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans inv1_rl.dad_one
          loopback_c := inv1_rl.loopback_c
          loopback_s := hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans inv1_rl.loopback_s
          timerSlack_eq := inv1_rl.timerSlack_eq
          clock_eq := by rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.clock_eq
          addrs4_len := by rw [hsf_f.2.2.2.1]; exact inv1_rl.addrs4_len
          addrs4_nodup := by rw [hsf_f.2.2.1, hsf_f.2.2.2.1]; exact inv1_rl.addrs4_nodup
          addrs4_eq := by rw [hsf_f.2.2.1, hsf_f.2.2.2.1]; exact inv1_rl.addrs4_eq
          nb_nodup := by rw [hsf_f.2.2.2.2.1]; exact inv1_rl.nb_nodup
          nb_resolved_in_table := by
            rw [hsf_f.2.2.2.2.1, hsf_f.2.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact inv1_rl.nb_resolved_in_table
          table_in_nb := by
            rw [hsf_f.2.2.2.2.1, hsf_f.2.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact inv1_rl.table_in_nb
          table_pro := by rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.table_pro
          table_nodup := inv1_rl.table_nodup
          asked_bound := by rw [hsf_f.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.asked_bound
          asked_spacing := inv1_rl.asked_spacing
          nb_asked_le := by rw [hsf_f.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.nb_asked_le
          unheld_le := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.unheld_le
          arp_due_bound := by
            rw [hsf_f.2.2.2.1, hsf_f.2.2.2.2.1, hsf_f.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact inv1_rl.arp_due_bound
          nb_want_unicast := by rw [hsf_f.2.2.2.2.1]; exact inv1_rl.nb_want_unicast
          station_broadcasts := by
            rw [hsf_eq]; show ArpBroadcastsAgree s4 c.station; unfold ArpBroadcastsAgree; rw [hbc4]
            exact inv1_rl.station_broadcasts
          nb_arp_unresolved_wanted := by rw [hsf_f.2.2.2.2.1]; exact inv1_rl.nb_arp_unresolved_wanted
          nb_arp_attempts := by rw [hsf_f.2.2.2.2.1]; exact inv1_rl.nb_arp_attempts
          nb_arp_waiting := by rw [hsf_f.2.2.2.2.1, hsf_f.2.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.nb_arp_waiting
          nb_arp_cooldown := by rw [hsf_f.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.nb_arp_cooldown
          owed_start_lt := by rw [hsf_f.2.2.2.2.2.2.2.1]; exact inv1_rl.owed_start_lt
          owed_len_le := by rw [hsf_f.2.2.2.2.2.2.2.2.1]; exact inv1_rl.owed_len_le
          owed_arp_rel := by
            rw [hsf_f.2.1, hsf_f.2.2.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.2.1]
            exact inv1_rl.owed_arp_rel
          owed_nd_rel := by
            obtain ⟨dr, lv, hperm, hdrop, hlive_nd⟩ := inv1_rl.owed_nd_rel
            refine ⟨dr, lv, hperm, ?_, ?_⟩
            · intro x hx
              rcases hdrop x hx with hmd | hright
              · exact Or.inl (hm2_ra hmd)
              · exact Or.inr (by rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hright)
            · rw [hsf_f.2.1, hsf_f.2.2.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.2.1]
              exact hlive_nd.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h
          owed_up_start_lt := by rw [hsf_f.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.owed_up_start_lt
          owed_up_len_le := by rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs2_up_le
          owed_up_eq := by
            have hst_eq : sf.owed_up_start = s2.owed_up_start := by
              rw [hsf_f.2.2.2.2.2.2.2.2.2.1, hs1_rl_eq]; simp only [s3]; rw [hs2_eq]
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.2.2.2.2.1, hst_eq]
            exact hs2_up_ring.symm
          ipv6_enabled := inv1_rl.ipv6_enabled
          own_len_le := by rw [hown_len_eq]; exact inv1_rl.own_len_le
          own_nonzero := by
            intro i hi o' ho'
            rw [hown_len_eq] at hi
            have hi4 : i < 4 := by have := inv1_rl.own_len_le; omega
            obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 o' ho'
            rw [heq]; exact inv1_rl.own_nonzero i hi o ho
          own_nodup := by rw [hown_addr_map]; exact inv1_rl.own_nodup
          own_eq := inv1_rl.own_eq.trans hown_fm.symm
          dups_mem := by
            intro a
            rw [inv1_rl.dups_mem a]
            have hlen_t : (sf.nd.own.val.take sf.nd.own_len.val).length =
                (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).length := by
              simp [hown_len_eq, sf.nd.own.property, s1_rl.nd.own.property]
            constructor
            · rintro ⟨o, hom, hst, ha⟩
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hom
              have hi4 : i < 4 := by
                have := inv1_rl.own_len_le
                simp only [List.length_take, s1_rl.nd.own.property] at hi; omega
              have ho_g : s1_rl.nd.own.val[i]? = some ((s1_rl.nd.own.val.take s1_rl.nd.own_len.val)[i]'hi) := by
                rw [List.getElem_take, List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)]
              have hi' : i < (sf.nd.own.val.take sf.nd.own_len.val).length := by omega
              let o' := (sf.nd.own.val.take sf.nd.own_len.val)[i]'hi'
              have ho'_g : sf.nd.own.val[i]? = some o' := by
                simp only [o', List.getElem_take]
                exact List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)
              obtain ⟨o0, ho0, heq, -, -⟩ := hown_get i hi4 o' ho'_g
              rw [ho_g] at ho0; cases ho0
              exact ⟨o', List.getElem_mem hi', by rw [heq]; exact hst, by rw [heq]; exact ha⟩
            · rintro ⟨o', hom', hst', ha'⟩
              obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hom'
              have hi4 : i < 4 := by
                have := inv1_rl.own_len_le
                simp only [List.length_take, sf.nd.own.property, hown_len_eq] at hi'; omega
              have ho'_g : sf.nd.own.val[i]? = some ((sf.nd.own.val.take sf.nd.own_len.val)[i]'hi') := by
                rw [List.getElem_take, List.getElem?_eq_getElem (by rw [sf.nd.own.property]; exact hi4)]
              obtain ⟨o, ho, heq, -, -⟩ := hown_get i hi4 _ ho'_g
              have hi : i < (s1_rl.nd.own.val.take s1_rl.nd.own_len.val).length := by omega
              have ho_m : o ∈ s1_rl.nd.own.val.take s1_rl.nd.own_len.val := by
                have hteq : (s1_rl.nd.own.val.take s1_rl.nd.own_len.val)[i]'hi = o := by
                  rw [List.getElem_take]
                  exact Option.some.inj (by rw [← ho, List.getElem?_eq_getElem (by rw [s1_rl.nd.own.property]; exact hi4)])
                rw [← hteq]; exact List.getElem_mem hi
              exact ⟨o, ho_m, by rw [heq] at hst'; exact hst', by rw [heq] at ha'; exact ha'⟩
          dups_false := inv1_rl.dups_false
          own_dad_inv := (own_inv_after_refresh inv1_rl retrans_new hown_len_eq
            hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1 hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl
            hown_get).1
          own_refused_inv := (own_inv_after_refresh inv1_rl retrans_new hown_len_eq
            hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1 hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl rfl rfl
            hown_get).2
          active_count_lt := by
            unfold activeCount
            rw [hcache_equiv _ (fun _ _ => rfl)]
            exact inv1_rl.active_count_lt
          cache_nodup := by
            intro i j hi hj hij n1' n2' hn1' hn2' h1nz h2nz
            obtain ⟨n1, hn1, heq1, -, -⟩ := hcache_get i hi n1' hn1'
            obtain ⟨n2, hn2, heq2, -, -⟩ := hcache_get j hj n2' hn2'
            rw [heq1] at h1nz ⊢; rw [heq2] at h2nz ⊢
            exact inv1_rl.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
          cache_nonmcast := by
            intro n' hn' hnz
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
            have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
            obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
            rw [heq] at hnz ⊢
            exact inv1_rl.cache_nonmcast n (List.mem_of_getElem? hn) hnz
          cache_eq := by intro a; rw [hcache_find a]; exact inv1_rl.cache_eq a
          cache_fields := by
            intro n' hn' hnz
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
            have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
            obtain ⟨n, hn, heq, hdl, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
            have hnz0 : n.address ≠ 0#u128 := by rw [heq] at hnz; exact hnz
            have hcf := inv1_rl.cache_fields n (List.mem_of_getElem? hn) hnz0
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1]
            refine ⟨by rw [heq]; exact hcf.1, by rw [heq]; exact hcf.2.1,
              by rw [heq]; exact hcf.2.2.1, by rw [heq]; exact hcf.2.2.2.1,
              by rw [heq]; exact hcf.2.2.2.2.1, by rw [heq]; exact hcf.2.2.2.2.2.1,
              by rw [heq]; exact hcf.2.2.2.2.2.2.1, by rw [heq]; exact hcf.2.2.2.2.2.2.2.1,
              fun hnf => hdl ⟨hnz0, by rw [heq] at hnf; exact hnf⟩,
              by rw [heq]; exact hcf.2.2.2.2.2.2.2.2.2⟩
          cache_failed := by
            intro n' hn' hnz hfl
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
            have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
            obtain ⟨n, hn, heq, -, hsame⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
            have hfl0 : n.failed = true := by rw [heq] at hfl; exact hfl
            rw [hsame (Or.inr hfl0)] at hnz ⊢
            exact inv1_rl.cache_failed n (List.mem_of_getElem? hn) hnz hfl0
          nd_cooldown := hcool
          owedNs_perm := by rw [hcache_owedNs]; exact inv1_rl.owedNs_perm
          nsTimes_bound := by
            intro a t ht
            rcases inv1_rl.nsTimes_bound a t ht with ⟨n, hn, hnz, ha, l, hl, hle⟩ | h2
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              have hj8 : j < 8 := by rw [s1_rl.nd.cache.property] at hj; exact hj
              have hlt' : j < sf.nd.cache.val.length := by rw [sf.nd.cache.property]; exact hj8
              obtain ⟨n0, hn0, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hlt')
              have hge := List.getElem?_eq_getElem hj
              rw [hn0] at hge; cases hge
              exact Or.inl ⟨sf.nd.cache.val[j]'hlt', List.getElem_mem hlt',
                by rw [heq]; exact hnz, by rw [heq]; exact ha, l, by rw [heq]; exact hl, hle⟩
            · rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
              refine Or.inr ⟨fun n' hn' hnz' => ?_, h2.2⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
              have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
              obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
              rw [heq] at hnz' ⊢
              exact h2.1 n (List.mem_of_getElem? hn) hnz'
          ns_unheld_le := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact inv1_rl.ns_unheld_le
          cache_spaced_le_since := by
            intro n' hn' hnz l hl
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn'
            have hj8 : j < 8 := by rw [sf.nd.cache.property] at hj; exact hj
            obtain ⟨n, hn, heq, -, -⟩ := hcache_get j hj8 _ (List.getElem?_eq_getElem hj)
            rw [heq] at hnz hl ⊢
            exact inv1_rl.cache_spaced_le_since n (List.mem_of_getElem? hn) hnz l hl
          retransChangedAt_le := by
            rw [hnow_eq]
            simp only [q_final, rca_ra]
            split
            · exact le_refl _
            · exact inv.retransChangedAt_le
          routers_nodup := by rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.routers_nodup
          routers_eq := by rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.routers_eq
          routers_fields := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact inv1_rl.routers_fields
          dests_nodup := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.dests_nodup
          dests_nonmcast := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.dests_nonmcast
          dest_next_lt := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact inv1_rl.dest_next_lt
          dests_eq := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.dests_eq
          vars_eq := by
            simp only [q_final, vars']
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          mtu_bounds := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hmtu_bounds'
          retrans_bounds := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hretrans_bounds'
          reachable_bounds := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact ⟨hreach_pos, hbase_le, hreach_rok⟩
          enabled_eq := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact inv1_rl.enabled_eq
          enabled_inv := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact inv1_rl.enabled_inv
          rs_len := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnow_eq]
            refine ⟨inv1_rl.rs_len.1, inv1_rl.rs_len.2.1, ?_⟩
            intro a ha
            simp only [q_final, ras_ra] at ha
            split at ha
            · exact inv.rs_len.2.2 a ha
            · rcases List.mem_append.mp ha with h1 | h2
              · exact inv.rs_len.2.2 a h1
              · simp only [List.mem_singleton] at h2; omega
          rs_last := by
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact inv1_rl.rs_last
          rs_solicit_at := by
            intro hne
            rw [hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs4_sol] at hne
            by_cases h0 : lifetime = 0#u16
            · subst h0
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hne
              have hras_eq : q_final.nd.ras = q1_rl.nd.ras := by
                have h1 : q1_rl.nd.ras = q1.nd.ras := by
                  rw [hq1_rl_eq]; simp only [q1_rl_pre, ↓reduceIte]
                rw [h1, hq1_rd.2.2.2.1]
                simp only [q_final, ras_ra, show (0#u16).val = 0 from rfl, ↓reduceIte]
              rw [hras_eq,
                hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hsf_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
              exact inv1_rl.rs_solicit_at hne
            · exfalso
              have ht : (lifetime != 0#u16) = true := bne_iff_ne.mpr h0
              simp [ht] at hne
          due_bound := hdue_sf }
    have hs4_rs : RsFieldsPreserved s s4 := by
      simp only [RsFieldsPreserved]
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        hsols, -, -, hen_at, hrs_d, hlast, -⟩ := hs4_f
      rw [hsols, hen_at, hrs_d, hlast, hs4_sol]
      refine ⟨by rw [hs1_rl_eq, hs1_f.2.2.2.2.2.2.2.2.2.1],
        by rw [hs1_rl_eq, hs1_f.2.2.2.2.2.2.2.2.2.2.2.1],
        by rw [hs1_rl_eq, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.1],
        by rw [hs1_rl_eq, hs1_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1], ?_⟩
      split
      · exact Or.inr rfl
      · exact Or.inl (by rw [hs1_rl_eq, hs1_f.2.2.2.2.2.2.2.2.1])
    by_cases htc : (((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) || (retrans_timer != 0#u32)) = true
    · simp only [htc, ↓reduceIte]
      have hown4 : s4.nd.own_len.val ≤ 4 := by rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact inv1_rl.own_len_le
      obtain ⟨s5, href_ok, hs5_eq, hown5, hcache5⟩ := deps.refresh_deadlines_spec s4 hown4
      have hown5_le : s5.nd.own_len.val ≤ 4 := by rw [hs5_eq]; exact hown4
      obtain ⟨d_next, hnd_ok, hdue5, -⟩ := deps.next_due_spec s5 hown5_le
      have hcool5 : NdCooldownInv s5.nd.cache.val s5.now.val q_final.nd :=
        LinkLayerNdCore.refresh_deadlines_cooldown hown4 href_ok hcool4 rfl
      rw [href_ok, Std.bind_ok, hnd_ok, Std.bind_ok]
      refine ⟨{ s5 with due := d_next }, rfl, by
        unfold RsFieldsPreserved; dsimp only; rw [hs5_eq]; exact hs4_rs,
        hmk_inv { s5 with due := d_next } (by rw [hs5_eq]) ?_ ?_ hdue5 hcool5⟩
      · intro j hj o ho
        obtain ⟨o', ho', heq, h1, h2⟩ := hown5 j hj o ho
        exact ⟨o', ho', heq, by rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h1; exact h1, h2⟩
      · intro j hj n hn
        obtain ⟨n', hn', heq, h1, h2⟩ := hcache5 j hj n hn
        refine ⟨n', hn', heq, ?_, h2⟩
        intro hnz
        have hdl := h1 hnz
        have hcd_eq : cacheDeadline s4.nd n = cacheDeadline s5.nd n' := by
          rw [hs5_eq, heq]; simp [cacheDeadline]
        rw [← hcd_eq]; exact hdl
    · simp only [htc, ↓reduceIte]
      have hno_rc : ¬ (((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) = true) := by
        intro h; apply htc; simp [h]
      have hrt0 : retrans_timer = 0#u32 := by
        by_contra hne; apply htc; simp [hne]
      have hreach_eq_old : reach_new = s1_rl.nd.reachable_ms := by
        have h1 : base_new.val = s.nd.base_reachable_ms.val := by
          rw [hbase_val]
          by_cases hz : reachable_time.val = 0
          · simp [hz]
          · simp only [hz, ↓reduceIte]
            by_contra hne
            apply hno_rc
            simp only [Bool.and_eq_true, bne_iff_ne]
            exact ⟨fun e => hz (by rw [← hreach_val, e]; rfl),
                   fun e => hne (by rw [← hreach_val, e, hs1_f.2.2.1])⟩
        have := hreach_same h1
        rw [hs1_rl_eq]; exact this
      have hretrans_eq_old : retrans_new = s1_rl.nd.retrans_ms := by
        simp only [retrans_new, hrt0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        rw [hs1_rl_eq]
      refine ⟨s4, rfl, hs4_rs,
        hmk_inv s4 rfl ?_ ?_ ?_ hcool4⟩
      · intro j hj o ho
        refine ⟨o, ho, rfl, ?_, fun _ => rfl⟩
        rintro ⟨hjlt, htent⟩
        rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at ho
        rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hjlt
        rw [hretrans_eq_old]; exact inv1_rl.own_deadline hjlt ho htent
      · intro j hj n hn
        refine ⟨n, hn, rfl, ?_, fun _ => rfl⟩
        rintro ⟨hnz, hnf⟩
        rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hn
        have hcf := inv1_rl.cache_fields n (List.mem_of_getElem? hn) hnz
        have hcd_eq : cacheDeadline s4.nd n = cacheDeadline s1_rl.nd n := by
          simp [cacheDeadline, hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hreach_eq_old, hretrans_eq_old]
        rw [hcd_eq]; exact hcf.2.2.2.2.2.2.2.2.1 hnf
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs4_sol]
          split
          · rw [u64_max_val]; exact s1_rl.due.hBounds.le |> fun _ => by
              have := s1_rl.due.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
          · exact inv1_rl.due_bound.1
        · rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact inv1_rl.due_bound.2.1
        · rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hretrans_eq_old]
          exact inv1_rl.due_bound.2.2.1
        · rw [hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs4_f.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
          exact inv1_rl.due_bound.2.2.2
  obtain ⟨s_fin, hs_fin_ok, hrs_fin, inv_fin⟩ := hs_final_exists
  have hsil1 : ∀ e ∈ es1, SilentAt c s.now.val e := by
    intro e he
    rcases hkind1 e he with ⟨a, rfl⟩ | ⟨act, rfl⟩
    · exact nd_step_silent_of_collect
    · exact nd_step_silent_of_nsUnsendable
  have hsil_rl : ∀ e ∈ es_rl, SilentAt c s.now.val e := by
    intro e he
    obtain ⟨a, rfl⟩ := hkind_rl e he
    rw [hs1_f.1]
    exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
  have hsil_all := silentAt_append hsil1 hsil_rl
  let ev_nd := _root_.Link.Calls.Ev.nd b f s.now.val ip icmp
    (.accept (LinkNdValidate.bodyView rd.header) os) false
  have hrun_total : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
      ([ev_nd] ++ (es1 ++ es_rl)) q_final :=
    runs_append (runs_single hstep_nd) (runs_append hrun1_lift hrun_rl_lift')
  refine ⟨s_fin, [ev_nd] ++ (es1 ++ es_rl), q_final, ?_, hrun_total,
    by rw [List.flatMap_append, flatMap_silent_below hsil_all]; rfl,
    by rw [List.flatMap_append, flatMap_silent_above hsil_all]; rfl,
    by rw [List.flatMap_append, flatMap_silent_up hsil_all]; rfl,
    by rw [List.flatMap_append, flatMap_silent_down hsil_all]; rfl, ?_, ?_, hrs_fin, inv_fin⟩
  · unfold discovery.Link.router_advertised
    rw [hrd_hdr]
    dsimp only
    rw [hbefore_ok, Std.bind_ok, hra_ok, Std.bind_ok, happ_ok, Std.bind_ok]
    have hhop_ok : (if hop != 0#u8 then ok hop else ok s1.nd.cur_hop_limit) = ok hop_new := by
      by_cases h : (hop != 0#u8) = true <;> simp [hop_new, h]
    have hretrans_ok : (if retrans_timer != 0#u32 then ok (core.convert.num.FromU64U32.from retrans_timer) else ok s1.nd.retrans_ms) = ok retrans_new := by
      by_cases h : (retrans_timer != 0#u32) = true <;> simp [retrans_new, h]
    have hmtu_ok : (if (rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU) then ok rd.mtu else ok s1.nd.link_mtu) = ok mtu_new := by
      by_cases h : ((rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU)) = true <;>
        simp only [mtu_new, h, ↓reduceIte, Bool.false_eq_true]
    rw [hhop_ok, Std.bind_ok]
    simp only [lift, Std.bind_ok]
    rw [hreach_eq, Std.bind_ok]
    change (do
      let i15 ← if retrans_timer != 0#u32 then ok (core.convert.num.FromU64U32.from retrans_timer) else ok s1.nd.retrans_ms
      let i16 ← if (rd.mtu >= nd.MIN_LINK_MTU) && (rd.mtu <= nd.MAX_ETHERNET_MTU) then ok rd.mtu else ok s1.nd.link_mtu
      let self2 ← if (hop_new != s1.nd.cur_hop_limit) || (i16 != s1.nd.link_mtu) then do
          let lp ← discovery.Link.parameters Mem { s1 with nd := { s1.nd with base_reachable_ms := base_new, reachable_ms := reach_new, retrans_ms := i15, cur_hop_limit := hop_new, link_mtu := i16, seed := seed_new } }
          let (_, self3) ← fictionet_layer_link.Link.owe_up Mem { s1 with nd := { s1.nd with base_reachable_ms := base_new, reachable_ms := reach_new, retrans_ms := i15, cur_hop_limit := hop_new, link_mtu := i16, seed := seed_new } } (OwedUp.Parameters lp)
          ok self3
        else ok { s1 with nd := { s1.nd with base_reachable_ms := base_new, reachable_ms := reach_new, retrans_ms := i15, cur_hop_limit := hop_new, link_mtu := i16, seed := seed_new } }
      let self3 ← discovery.Link.router_lifetime Mem self2 s.now env.source lifetime
      let self4 ← if lifetime != 0#u16 then ok { self3 with nd := { self3.nd with solicit_at := core.num.U64.MAX } } else ok self3
      if ((reachable != 0#u64) && (reachable != s1.nd.base_reachable_ms)) || (retrans_timer != 0#u32) then do
        let self5 ← discovery.Link.refresh_deadlines Mem self4
        let i17 ← discovery.Link.next_due Mem self5
        ok { self5 with due := i17 }
      else ok self4) = ok s_fin
    rw [hretrans_ok, Std.bind_ok, hmtu_ok, Std.bind_ok]
    rw [hs2_ok, Std.bind_ok]
    have hnow_s2 : s.now = s2.now := by rw [hs2_eq]; exact hs1_f.1.symm
    rw [hnow_s2, hrl2_ok, Std.bind_ok, hs4_ok, Std.bind_ok]
    exact hs_fin_ok
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
    · exact (hsil_all e h2).2.2.2.2
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; rfl
    · rcases List.mem_append.mp h2 with h2a | h2b
      · rcases hkind1 e h2a with ⟨a, rfl⟩ | ⟨act, rfl⟩ <;> rfl
      · obtain ⟨a, rfl⟩ := hkind_rl e h2b; exact congrArg UScalar.val hs1_f.1

/-! ## Section 5: `solicited_spec` -/

/-- Dropping the pending advertisement `sold` (RFC 4861 section 7.2.2: the new
arrival replaces the oldest entry) while the freshly owed `sol`, appended last,
stays queued and unresolved. -/
theorem drop_step_lift {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State} {t : Nat}
    (sol sold : _root_.Link.Calls.Solicited) (pre post : List _root_.Link.Calls.Solicited) (m : Bool)
    (hclk : q.arp.clock = t) (hen : q.nd.ipv6Disabled = false)
    (hq : q.nd.owedNa = pre ++ sold :: post) (hm : _root_.Link.Calls.missedAt c q.nd t m)
    (hunsp : _root_.Link.Nd.isUnspecified sold.ip.src = false)
    (hinc : (q.nd.cache sold.ip.src).all (·.reach == .incomplete) = true)
    (hunsp' : _root_.Link.Nd.isUnspecified sol.ip.src = false)
    (hinc' : (q.nd.cache sol.ip.src).all (·.reach == .incomplete) = true)
    (hrec : sol.received = t) :
    _root_.Link.Calls.Step c { q with nd := { q.nd with owedNa := q.nd.owedNa ++ [sol] } }
      (.dropUnresolvedNa t sold)
      { q with nd := { q.nd with owedNa := (pre ++ post) ++ [sol], missedDeadline := m } } := by
  refine ⟨Nat.le_of_eq hclk, hen, pre, post ++ [sol], m, by simp [hq], ?_, hunsp, hinc,
    ⟨sol, by simp, hunsp', hinc'⟩, ?_⟩
  · simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hm
  · have hat : ({ q with nd := { q.nd with owedNa := q.nd.owedNa ++ [sol] } } : _root_.Link.Calls.State).at t =
        { q with nd := { q.nd with owedNa := q.nd.owedNa ++ [sol] } } := state_at_eq hclk
    rw [hat]; simp

/-- `drop_oldest_unresolved` for the destination of a freshly owed advertisement
`sol`: either nothing is dropped, or the model drops the matching pending
advertisement while `sol` stays owed. -/
private theorem solicited_drop_part {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s1 : ArrayLink} {q1 : _root_.Link.Calls.State} (inv1 : StateInv c s1 q1)
    (destination : U128) (sol : _root_.Link.Calls.Solicited)
    (hrec : sol.received = s1.now.val)
    (hunsp : _root_.Link.Nd.isUnspecified sol.ip.src = false)
    (hinc : (q1.nd.cache sol.ip.src).all (·.reach == .incomplete) = true) :
    ∃ s2 q2 es,
      discovery.Link.drop_oldest_unresolved Mem s1 destination = ok s2 ∧
      s2 = { s1 with owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len } ∧
      s2.owed_len.val ≤ s1.owed_len.val ∧
      q2.nd.own = q1.nd.own ∧ q2.nd.cache = q1.nd.cache ∧
      Machines.Rfc.Runs (fun x => x = { q1 with nd := { q1.nd with owedNa := q1.nd.owedNa ++ [sol] } })
        (_root_.Link.Calls.Step c) es { q2 with nd := { q2.nd with owedNa := q2.nd.owedNa ++ [sol] } } ∧
      (∀ e ∈ es, ∃ s0, e = .dropUnresolvedNa s1.now.val s0) ∧
      StateInv c s2 q2 := by
  obtain ⟨s2, hdrop, hs2_eq, hcase⟩ := deps.drop_oldest_unresolved_spec inv1 destination
  rcases hcase with hsame | ⟨hlen, sold, pre, post, m, hq, hm, hunsp_o, hinc_o, inv2⟩
  · subst hsame
    exact ⟨s2, q1, [], hdrop, hs2_eq, Nat.le_refl _, rfl, rfl, .nil rfl,
      (fun _ h => by cases h), inv1⟩
  · refine ⟨s2, { q1 with nd := { q1.nd with owedNa := pre ++ post, missedDeadline := m } },
      [.dropUnresolvedNa s1.now.val sold], hdrop, hs2_eq, by omega, rfl, rfl, ?_, ?_, inv2⟩
    · exact runs_single (drop_step_lift sol sold pre post m inv1.clock_eq inv1.ipv6_enabled hq hm
        hunsp_o hinc_o hunsp hinc hrec)
    · intro e he; simp only [List.mem_singleton] at he; exact ⟨sold, he⟩

private def withReplyQueue (s queue : ArrayLink) : ArrayLink :=
  { s with owed := queue.owed, owed_start := queue.owed_start, owed_len := queue.owed_len }

private theorem pop_owed_replyQueue {before after base : ArrayLink} {offset : Usize} {item : Owed}
    (run : Link.pop_owed Mem before offset = ok (item, after)) :
    Link.pop_owed Mem (withReplyQueue base before) offset =
      ok (item, withReplyQueue base after) := by
  unfold Link.pop_owed at run ⊢
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, withReplyQueue] at run ⊢
  obtain ⟨index, hindex, run⟩ := bind_success run
  rw [hindex, Std.bind_ok]
  obtain ⟨read, hread, run⟩ := bind_success run
  rw [hread, Std.bind_ok]
  obtain ⟨⟨owed, start⟩, hshift, run⟩ := bind_success run
  simp only [hshift, Std.bind_ok, uncurry_apply_pair]
  obtain ⟨len, hlen, run⟩ := bind_success run
  rw [hlen, Std.bind_ok, ok.injEq, Prod.mk.injEq]
  obtain ⟨hitem, hafter⟩ := Prod.mk.inj (Result.ok_injective run)
  subst after
  exact ⟨hitem, rfl⟩

/-- The oldest unresolved reply depends only on the outgoing ring. -/
private theorem drop_oldest_unresolved_replyQueue {before after base : ArrayLink} (destination : U128)
    (hfull : before.owed_len.val ≤ 8)
    (run : discovery.Link.drop_oldest_unresolved Mem before destination = ok after) :
    discovery.Link.drop_oldest_unresolved Mem (withReplyQueue base before) destination =
      ok (withReplyQueue base after) := by
  let loop (s : ArrayLink) (offset : Usize) :=
    discovery.Link.drop_oldest_unresolved_loop Mem s.medium s.address s.addresses s.addresses_len
      s.ipv4_broadcasts s.neighbours s.keep_ms s.nd s.owed s.owed_start s.owed_len s.owed_up
      s.owed_up_start s.owed_up_len s.now s.due s.unheld_since s.arp_due destination 8#usize offset
  have carry (remaining : Nat) :
      ∀ offset : Usize, before.owed_len.val - offset.val = remaining →
        offset.val ≤ before.owed_len.val →
        loop before offset = ok after →
        loop (withReplyQueue base before) offset = ok (withReplyQueue base after) := by
    induction remaining with
    | zero =>
      intro offset hz bound hrun
      have finished : ¬ offset < before.owed_len := by scalar_tac
      simp only [loop] at hrun ⊢
      rw [discovery.Link.drop_oldest_unresolved_loop.eq_1, ite_eq_right finished] at hrun
      have : before = after := Result.ok_injective hrun
      subst after
      rw [discovery.Link.drop_oldest_unresolved_loop.eq_1]
      simp only [withReplyQueue, finished, ↓reduceIte]
    | succ remaining ih =>
      intro offset hremaining bound hrun
      have scanning : offset < before.owed_len := by scalar_tac
      simp only [loop] at hrun ⊢
      rw [discovery.Link.drop_oldest_unresolved_loop.eq_1, ite_eq_left scanning] at hrun
      rw [discovery.Link.drop_oldest_unresolved_loop.eq_1]
      simp only [withReplyQueue, scanning, ↓reduceIte, mem_owed_ref, array_as_ref_eq, Std.bind_ok] at hrun ⊢
      obtain ⟨index, hindex, hrun⟩ := bind_success hrun
      simp only [hindex, Std.bind_ok, mem_owed_ref, array_as_ref_eq]
      obtain ⟨item, hitem, hrun⟩ := bind_success hrun
      rw [hitem, Std.bind_ok]
      obtain ⟨found, hfound, hrun⟩ := bind_success hrun
      rw [hfound, Std.bind_ok]
      cases found with
      | true =>
        simp only [↓reduceIte] at hrun ⊢
        obtain ⟨⟨item', next⟩, hpop, hrun⟩ := bind_success hrun
        have hnext : next = after := Result.ok_injective (by simpa only [uncurry_apply_pair] using hrun)
        subst next
        have hpop' := pop_owed_replyQueue (base := base) hpop
        simp only [withReplyQueue] at hpop'
        simp only [hpop', Std.bind_ok, uncurry_apply_pair]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        obtain ⟨next, hnext, nextVal⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := offset) (y := 1#usize) (by scalar_tac))
        rw [hnext, Std.bind_ok] at hrun ⊢
        change next.val = offset.val + 1 at nextVal
        change offset.val < before.owed_len.val at scanning
        exact ih next (by omega) (by omega) hrun
  have hsize : before.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, LinkLayerArp.owed_len_8]
  simp only [discovery.Link.drop_oldest_unresolved, mem_owed_ref, array_as_ref_eq, Std.bind_ok, hsize] at run
  have done := carry before.owed_len.val 0#usize (by simp) (by simp) run
  exact (by simpa only [loop, discovery.Link.drop_oldest_unresolved, withReplyQueue,
    mem_owed_ref, array_as_ref_eq, Std.bind_ok, hsize] using done)

/-- Clearing an observed source can delete a hidden failed row, but it
commutes with replacement of the station's reply queue. -/
private theorem apply6_clear_replyQueue {s s' : ArrayLink} (queue : ArrayLink) (source : U128)
    (run : discovery.Link.apply6 Mem s s.now source none nd.NO_ACTIONS discovery.Confirmed.No = ok s') :
    discovery.Link.apply6 Mem (withReplyQueue s queue) s.now source none nd.NO_ACTIONS
      discovery.Confirmed.No = ok (withReplyQueue s' queue) := by
  obtain ⟨index, hindex, hle, _, _⟩ := LinkLayerNdCore.place_spec s.nd source
  simp only [discovery.Link.apply6, nd.NO_ACTIONS, withReplyQueue, Std.bind_ok, Bool.false_eq_true,
    ↓reduceIte, hindex, LinkLayerNdCore.cache_len_eq] at run ⊢
  by_cases fits : index < 8#usize
  · simp only [fits, ↓reduceIte, mem_cache_ref, array_as_ref_eq] at run ⊢
    have hlt : index.val < (s.nd.cache.to_slice).length := by
      change index.val < 8 at fits
      simpa [Slice.length, Array.val_to_slice, s.nd.cache.property] using fits
    obtain ⟨row, hrow, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice index hlt)
    simp only [hrow, Std.bind_ok, LinkLayerNdCore.note_ns_evicted_spec, mem_cache_mut, array_as_mut_eq,
      uncurry_apply_pair] at run ⊢
    obtain ⟨updated, hupdate, _⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s.nd.cache.to_slice index nd.NO_NEIGHBOUR6 hlt)
    simp only [hupdate, Std.bind_ok, ok.injEq] at run ⊢
    subst s'
    rfl
  · simp only [fits, ↓reduceIte, ok.injEq] at run ⊢
    subst s'
    rfl

/-- Completing an incomplete row leaves queued replies unresolved and
commutes with replacing their queue. The assigned address keeps any pending
solicitation on the row. -/
private theorem finish_incomplete_replyQueue {s s' : ArrayLink} (queue : ArrayLink)
    (index : Usize) (row : nd.Neighbour6) (localAddress : U128)
    (inside : index.val < 8) (incomplete : row.entry.reach = .Incomplete)
    (assigned : nd.Nd.assigned_source Mem s.nd = ok localAddress) (nonzero : localAddress ≠ 0#u128)
    (run : discovery.Link.finish_apply6 Mem s s.now index row = ok s') :
    discovery.Link.finish_apply6 Mem (withReplyQueue s queue) s.now index row =
      ok (withReplyQueue s' queue) := by
  have hlt : index.val < s.nd.cache.to_slice.length := by
    simpa [Slice.length, Array.val_to_slice, s.nd.cache.property] using inside
  obtain ⟨updated, hupdate, _⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.nd.cache.to_slice index row hlt)
  obtain ⟨ready, hready, _⟩ := when_ready_at_spec row.ns_spaced_from s.nd.retrans_ms
  obtain ⟨deadline, hdeadline, _, _⟩ := active_at_val ready
  have hfalse : decide False = false := rfl
  have hnot_true : decide (¬ True) = false := rfl
  have hnot_false : decide (¬ False) = true := rfl
  cases want : row.want_ns <;>
    simp only [discovery.Link.finish_apply6, discovery.Link.resolve_owed_na, withReplyQueue,
      want, Std.bind_ok, uncurry_apply_pair, assigned, nonzero, Bool.false_eq_true, Bool.true_and,
      Bool.false_and, Bool.true_or, ↓reduceIte, mem_cache_mut, array_as_mut_eq,
      hupdate, LinkLayerNdCore.schedule_spec, discovery.Link.ns_ready_at, hready, hdeadline,
      incomplete, hfalse, hnot_true, hnot_false, ok.injEq] at run ⊢
  all_goals
    simp only [← want, hupdate, Std.bind_ok, ok.injEq] at run ⊢
    subst s'
    rfl

/-- Finishing an observed incomplete source entry commutes with the
preflight's selective reply removal. -/
private theorem apply6_incomplete_replyQueue {s s' : ArrayLink} (queue : ArrayLink)
    (source localAddress : U128) (index : Usize) (row : nd.Neighbour6)
    (place : nd.Nd.place Mem s.nd source = ok index)
    (inside : index.val < 8) (atSlot : s.nd.cache.val[index.val]? = some row)
    (same : row.address = source) (live : row.failed = false)
    (incomplete : row.entry.reach = .Incomplete)
    (assigned : nd.Nd.assigned_source Mem s.nd = ok localAddress) (nonzero : localAddress ≠ 0#u128)
    (run : discovery.Link.apply6 Mem s s.now source (some row.entry) nd.NO_ACTIONS
      discovery.Confirmed.No = ok s') :
    discovery.Link.apply6 Mem (withReplyQueue s queue) s.now source (some row.entry) nd.NO_ACTIONS
      discovery.Confirmed.No = ok (withReplyQueue s' queue) := by
  subst source
  have hslot : index ≠ 8#usize := fun h => by rw [h] at inside; exact (Nat.lt_irrefl 8) inside
  have hrow : s.nd.cache.to_slice.index_usize index = ok row := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, atSlot]
  have hfinish := finish_incomplete_replyQueue (s' := s') queue index row localAddress inside incomplete assigned nonzero
  have hfalse : decide False = false := rfl
  have htrue : decide True = true := rfl
  have hnot_true : decide (¬ True) = false := rfl
  have hnot_false : decide (¬ False) = true := rfl
  have cleaned : ({ row with failed := false } : nd.Neighbour6) = row := by cases row; simp_all
  simp only [discovery.Link.apply6, nd.NO_ACTIONS, place, LinkLayerNdCore.cache_len_eq, hslot,
    Std.bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, mem_cache_ref, array_as_ref_eq,
    hrow, LinkLayerNdCore.same_reach_spec, decide_true, live, incomplete, Bool.false_or,
    Bool.or_false, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
    hfalse, htrue, hnot_true, hnot_false, cleaned] at run
  change discovery.Link.finish_apply6 Mem s s.now index row = ok s' at run
  simpa only [discovery.Link.apply6, nd.NO_ACTIONS, place, LinkLayerNdCore.cache_len_eq, hslot,
    Std.bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, mem_cache_ref, array_as_ref_eq,
    hrow, LinkLayerNdCore.same_reach_spec, decide_true, live, incomplete, Bool.false_or,
    Bool.or_false, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false,
    hfalse, htrue, hnot_true, hnot_false, cleaned, withReplyQueue] using hfinish run

/-- A learned incomplete source entry is the original native cache entry. -/
private theorem ns_learn_incomplete {source : U128}
    {slla : Option (Std.Array U8 6#usize)} {before : Option nd.Entry} {entry : nd.Entry}
    (run : nd.ns_learn source slla before = ok (some entry))
    (incomplete : entry.reach = .Incomplete) : before = some entry := by
  unfold nd.ns_learn at run
  split at run
  · exact Result.ok_injective run
  · cases slla with
    | none => exact Result.ok_injective run
    | some link =>
      cases before with
      | none =>
        have unchanged := Option.some.inj (Result.ok_injective run)
        rw [← unchanged] at incomplete
        cases incomplete
      | some old =>
        change (do
          let holds ← nd.holds old link
          if holds then ok (some old) else ok (some { old with reach := .Stale, link })) =
          ok (some entry) at run
        obtain ⟨holds, hholds, _⟩ := LinkStationSend.ok_of_spec (LinkNdHostRfc.holds_spec old link)
        rw [hholds, Std.bind_ok] at run
        cases holds with
        | true => exact Result.ok_injective run
        | false =>
          have unchanged := Option.some.inj (Result.ok_injective run)
          rw [← unchanged] at incomplete
          cases incomplete

/-- Clearing the selected source or retaining its live incomplete entry
does not make that source reachable in the native cache. -/
private theorem unresolved_source_after_apply {c : _root_.Link.Calls.Config}
    {s applied : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (source : U128) (learned : Option nd.Entry)
    (nonzero : source ≠ 0#u128) (nonmulticast : source.val / 2 ^ 120 ≠ 0xff)
    (nonloopback : source ≠ 1#u128)
    (incomplete : ∀ en, learned = some en → en.reach = .Incomplete)
    (retained : ∀ en, learned = some en → ∃ row ∈ s.nd.cache.val,
      row.address = source ∧ row.failed = false ∧ row.entry = en)
    (run : discovery.Link.apply6 Mem s s.now source learned nd.NO_ACTIONS discovery.Confirmed.No = ok applied) :
    nd.Nd.resolved Mem applied.nd source = ok none ∧
    withReplyQueue applied s = applied := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨out, _, _, happlied, _, post, _, _, _⟩ :=
    LinkLayerNdCore.apply6_spec inv source learned nd.NO_ACTIONS .No m hm nonzero nonmulticast
      (fun _ _ _ => nonloopback)
      (by simp [nd.NO_ACTIONS])
      (by
        intro en he _ different
        obtain ⟨row, member, same, live, entry⟩ := retained en he
        exact (different row member same).elim
          (fun failed => Bool.noConfusion (live.symm.trans failed))
          (fun differentReach => (differentReach (congrArg nd.Entry.reach entry)).elim))
      (by simp [nd.NO_ACTIONS])
      (by
        intro en he _ inactive
        obtain ⟨row, member, same, live, entry⟩ := retained en he
        rcases inactive row member same with failed | reachable | stale
        · cases live.symm.trans failed
        · rw [entry, incomplete en he] at reachable
          cases reachable
        · rw [entry, incomplete en he] at stale
          cases stale)
      (by simp [nd.NO_ACTIONS])
      (by
        intro en he absent
        obtain ⟨row, member, same, _, _⟩ := retained en he
        exact (absent row member same).elim)
      true (by simp)
  have same := Result.ok_injective (happlied.symm.trans run)
  subst out
  have queue := post.2.1 (by simp [nd.NO_ACTIONS]) incomplete
  refine ⟨?_, ?_⟩
  · obtain ⟨resolved, hresolved, value⟩ := LinkLayerNdCore.resolved_spec applied.nd source
    suffices resolved = none from this ▸ hresolved
    rw [value]
    cases lookup : applied.nd.cache.val.find?
        (fun row => row.address != 0#u128 && decide (ip6Of row.address = ip6Of source)) with
    | none => rfl
    | some row =>
      have selected := List.find?_some lookup
      simp only [Bool.and_eq_true, decide_eq_true_eq] at selected
      have same := ip6Of_inj selected.2
      obtain ⟨en, he, entry, _, _⟩ := post.2.2.2.1 row (List.mem_of_find?_eq_some lookup) same
      simp [entry, incomplete en he]
  · unfold withReplyQueue
    rw [← queue.1, ← queue.2.1, ← queue.2.2]

/-- A successful full-ring admission runs the ordinary oldest-reply removal
before learning the solicitation's source. -/
theorem replace_pending_reply_drops {s admitted : ArrayLink} {source : U128}
    {learned : Option nd.Entry}
    (run : discovery.Link.replace_pending_reply Mem s source learned = ok (true, admitted))
    (hstart : s.owed_start.val < 8) (hfull : s.owed_len.val = 8) :
    discovery.Link.drop_oldest_unresolved Mem s source = ok admitted := by
  obtain ⟨removed, hdrop, _, _, _, _⟩ :=
    LinkLayerNdCore.drop_oldest_unresolved_pure s source hstart (by omega)
  obtain ⟨accepted, result, hrun, _, hyes⟩ :=
    LinkLayerNdCore.replace_pending_reply_spec s source learned hstart hfull
  rw [run, ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hb, hs⟩ := hrun
  subst accepted
  subst result
  obtain ⟨hnz, hplace, _⟩ := hyes rfl
  have hlen := LinkLayerNdCore.cache_len_eq s.nd
  have hnoLt : ¬ (8#usize < 8#usize) := by
    change ¬ (8 : Nat) < 8
    exact Nat.lt_irrefl 8
  have hsize : removed.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, LinkLayerArp.owed_len_8]
  have hresult : removed = admitted := by
    cases learned with
    | none =>
      simp only [discovery.Link.replace_pending_reply, hnz, ↓reduceIte, hdrop, Std.bind_ok,
        mem_owed_ref, array_as_ref_eq, hsize, ok.injEq, Prod.mk.injEq] at run
      exact run.2
    | some entry =>
      by_cases hi : entry.reach = .Incomplete
      · simp only [discovery.Link.replace_pending_reply, hnz, ↓reduceIte, hlen, hi, Std.bind_ok,
          hdrop, mem_owed_ref, array_as_ref_eq, hsize, ok.injEq, Prod.mk.injEq] at run
        exact run.2
      · obtain ⟨hp, hv⟩ := hplace entry rfl hi
        cases he : entry.reach <;> first | exact (hi he).elim |
          (simp only [discovery.Link.replace_pending_reply, hnz, ↓reduceIte, hlen, he, hp, hv,
            hnoLt, Bool.false_eq_true, Std.bind_ok, hdrop, mem_owed_ref,
            array_as_ref_eq, hsize, ok.injEq, Prod.mk.injEq] at run
           exact run.2)
  rwa [hresult] at hdrop

/-- A full ring can admit a solicitation with a non-incomplete learned
entry only when the entry has no native slot. In that case its attempted
cache write leaves the station from the preflight unchanged. -/
theorem replace_pending_reply_no_cache_slot {s admitted : ArrayLink} {source : U128}
    (entry : nd.Entry) (hreach : entry.reach ≠ .Incomplete)
    (run : discovery.Link.replace_pending_reply Mem s source (some entry) = ok (true, admitted))
    (hstart : s.owed_start.val < 8) (hfull : s.owed_len.val = 8) :
    discovery.Link.apply6 Mem admitted s.now source (some entry) nd.NO_ACTIONS
      discovery.Confirmed.No = ok admitted := by
  obtain ⟨accepted, result, hrun, _, hyes⟩ :=
    LinkLayerNdCore.replace_pending_reply_spec s source (some entry) hstart hfull
  rw [run, ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨hb, hs⟩ := hrun
  subst accepted
  subst result
  obtain ⟨_, hslot, hframe, _⟩ := hyes rfl
  obtain ⟨hplace, hvictim⟩ := hslot entry rfl hreach
  have hnd : admitted.nd = s.nd := by rw [hframe]
  simp [discovery.Link.apply6, nd.NO_ACTIONS, hnd, hplace, LinkLayerNdCore.cache_len_eq, hvictim]

/-- The full-ring preflight and the observed source update commute on
the admitted path. The same pending reply is removed, and the accepted source
still needs resolution when its new reply is queued. -/
private theorem replace_pending_reply_apply {c : _root_.Link.Calls.Config}
    {s admitted applied : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (source : U128) (slla : Option (Std.Array U8 6#usize)) (before learned : Option nd.Entry)
    (nonmulticast : source.val / 2 ^ 120 ≠ 0xff) (nonloopback : source ≠ 1#u128)
    (assigned : ∃ address, nd.Nd.assigned_source Mem s.nd = ok address ∧ address ≠ 0#u128)
    (full : s.owed_len.val = 8)
    (cached : nd.Nd.entry Mem s.nd source = ok before)
    (learn : nd.ns_learn source slla before = ok learned)
    (accepted : discovery.Link.replace_pending_reply Mem s source learned = ok (true, admitted))
    (apply : discovery.Link.apply6 Mem s s.now source learned nd.NO_ACTIONS discovery.Confirmed.No = ok applied) :
    source ≠ 0#u128 ∧ nd.Nd.resolved Mem applied.nd source = ok none ∧
    ∃ removed, discovery.Link.drop_oldest_unresolved Mem applied source = ok removed ∧
      removed.owed_len.val < 8 ∧ removed = withReplyQueue applied removed ∧
      discovery.Link.apply6 Mem admitted s.now source learned nd.NO_ACTIONS discovery.Confirmed.No = ok removed := by
  obtain ⟨admission, result, native, _, hyes⟩ :=
    LinkLayerNdCore.replace_pending_reply_spec s source learned inv.owed_start_lt full
  have ⟨agree, selected⟩ := Prod.mk.inj (Result.ok_injective (native.symm.trans accepted))
  subst admission
  subst result
  obtain ⟨nonzero, slots, frame, _, length, _⟩ := hyes rfl
  have dropped := replace_pending_reply_drops accepted inv.owed_start_lt full
  have applied_unchanged (resolved : nd.Nd.resolved Mem applied.nd source = ok none)
      (queue : withReplyQueue applied s = applied)
      (commutes : discovery.Link.apply6 Mem (withReplyQueue s admitted) s.now source
        learned nd.NO_ACTIONS discovery.Confirmed.No = ok (withReplyQueue applied admitted)) :
      source ≠ 0#u128 ∧ nd.Nd.resolved Mem applied.nd source = ok none ∧
      ∃ removed, discovery.Link.drop_oldest_unresolved Mem applied source = ok removed ∧
        removed.owed_len.val < 8 ∧ removed = withReplyQueue applied removed ∧
        discovery.Link.apply6 Mem admitted s.now source learned nd.NO_ACTIONS discovery.Confirmed.No = ok removed := by
    refine ⟨nonzero, resolved, withReplyQueue applied admitted, ?_, ?_, rfl, ?_⟩
    · have readback := drop_oldest_unresolved_replyQueue (base := applied) source inv.owed_len_le dropped
      simpa only [queue] using readback
    · change admitted.owed_len.val < 8
      omega
    · have same : admitted = withReplyQueue s admitted := frame
      simpa only [← same] using commutes
  cases learned with
  | none =>
    obtain ⟨resolved, queue⟩ := unresolved_source_after_apply inv source none nonzero nonmulticast nonloopback
      (by simp) (by simp) apply
    exact applied_unchanged resolved queue (apply6_clear_replyQueue admitted source apply)
  | some entry =>
    by_cases incomplete : entry.reach = .Incomplete
    · have retained := ns_learn_incomplete learn incomplete
      subst before
      obtain ⟨index, place, bound, zero, atSlot, first⟩ := LinkLayerNdCore.place_spec s.nd source
      have find := LinkLayerNdCore.cache_find_iff_place s.nd source index bound zero atSlot first
      obtain ⟨entry', nativeEntry, selectedEntry⟩ := LinkLayerNdCore.entry_spec s.nd source
      have same := Result.ok_injective (nativeEntry.symm.trans cached)
      rw [same, find] at selectedEntry
      by_cases inside : index.val < 8
      · obtain ⟨_, row, atIndex, address⟩ := atSlot inside
        simp only [inside, ↓reduceIte, atIndex, Option.bind_some] at selectedEntry
        cases failed : row.failed
        · simp only [failed, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at selectedEntry
          subst entry
          obtain ⟨localAddress, localRun, localNonzero⟩ := assigned
          have retainedRow : ∀ en, some row.entry = some en → ∃ x ∈ s.nd.cache.val,
              x.address = source ∧ x.failed = false ∧ x.entry = en := by
            intro en equal
            exact ⟨row, List.mem_of_getElem? atIndex, address, failed, Option.some.inj equal⟩
          obtain ⟨resolved, queue⟩ := unresolved_source_after_apply inv source (some row.entry)
            nonzero nonmulticast nonloopback
            (fun en h => Option.some.inj h ▸ incomplete) retainedRow apply
          exact applied_unchanged resolved queue
            (apply6_incomplete_replyQueue admitted source localAddress index row place inside atIndex
              address failed incomplete localRun localNonzero apply)
        · simp [failed] at selectedEntry
      · simp [inside] at selectedEntry
    · obtain ⟨place, victim⟩ := slots entry rfl incomplete
      have identity : discovery.Link.apply6 Mem s s.now source (some entry) nd.NO_ACTIONS
          discovery.Confirmed.No = ok s := by
        simp [discovery.Link.apply6, nd.NO_ACTIONS, place, victim, LinkLayerNdCore.cache_len_eq]
      have identical := Result.ok_injective (identity.symm.trans apply)
      subst applied
      have noEntry : nd.Nd.entry Mem s.nd source = ok none := by
        have cacheSize : s.nd.cache.to_slice.len = 8#usize := by
          apply UScalar.eq_of_val_eq
          simp [Slice.len, Slice.length, Array.val_to_slice, s.nd.cache.property]
        simp [nd.Nd.entry, place, mem_cache_ref, array_as_ref_eq, cacheSize]
      have resolved : nd.Nd.resolved Mem s.nd source = ok none := by simp [nd.Nd.resolved, noEntry]
      refine ⟨nonzero, resolved, admitted, dropped, by omega, frame, ?_⟩
      exact replace_pending_reply_no_cache_slot entry incomplete accepted inv.owed_start_lt full

/-- Refusing admission for a full ring leaves an assigned solicitation's
native station at the pruned state `s_p`. The source update has been computed
but has not run. -/
theorem solicited_full_refused {s s_p : ArrayLink} (env : ndwire.Envelope) (target : U128)
    (slla : Option (Std.Array U8 6#usize)) (index : Usize) (own : nd.Own)
    (before learned : Option nd.Entry)
    (place : nd.Nd.own_place Mem s.nd target = ok index)
    (inside : index ≠ s.nd.own_len)
    (entry : s.nd.own.val[index.val]? = some own)
    (assigned : own.state = .Assigned)
    (full : s.owed_len.val = 8)
    (pruned : discovery.Link.prune_owed Mem s s.now = ok s_p)
    (full_p : s_p.owed_len.val = 8)
    (cached : nd.Nd.entry Mem s_p.nd env.source = ok before)
    (learn : nd.ns_learn env.source slla before = ok learned)
    (guard : discovery.Link.replace_pending_reply Mem s_p env.source learned = ok (false, s_p))
    (reclaim : discovery.Link.reclaim_unready_owed Mem s_p s.now = ok (false, s_p)) :
    discovery.Link.solicited Mem s s.now env target slla = ok s_p := by
  have hindex : Slice.index_usize s.nd.own.to_slice index = ok own := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, entry]
  have hsize : ∀ x : ArrayLink, x.owed.to_slice.len = 8#usize := fun x => by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, LinkLayerArp.owed_len_8]
  have hfull : s.owed_len = 8#usize := UScalar.eq_of_val_eq full
  have hfull_p : s_p.owed_len = 8#usize := UScalar.eq_of_val_eq full_p
  simp only [discovery.Link.solicited, discovery.Link.admit_solicited, place, Std.bind_ok,
    inside, ↓reduceIte, mem_own_ref, array_as_ref_eq, hindex, assigned, bind_ok_pair,
    uncurry_apply_pair, Bool.false_eq_true, mem_owed_ref, hsize, hfull, pruned, cached,
    learn, hfull_p, guard, reclaim]

private theorem na_reply_nonzero_destination {address : Std.Array U8 6#usize}
    {source destination target : U128} {anycast : Bool} {reply : nd.Reply}
    (nonzero : source ≠ 0#u128)
    (run : nd.na_reply false address source destination target anycast false true = ok reply) :
    reply.destination = source := by
  obtain ⟨r, hr, pure⟩ := na_reply_ok false address source destination target anycast false true
  have same := Result.ok_injective (hr.symm.trans run)
  subst r
  have hdst := congrArg _root_.Link.Nd.Host.Reply.destination pure
  have sourceGiven : ip6Of source ≠ _root_.Link.Nd.unspecified :=
    fun h => nonzero (ip6Of_inj (h.trans ip6Of_zero.symm))
  apply ip6Of_inj
  simpa [_root_.Link.Nd.Host.naReply, _root_.Link.Nd.isUnspecified, beq_iff_eq, sourceGiven] using hdst

def assignedReply (s : ArrayLink) (now : U64) (env : ndwire.Envelope) (target : U128)
    (anycast dropPending : Bool) : Result ArrayLink := do
  let reply ← nd.na_reply false s.address env.source env.destination target anycast false true
  let (ready, physical, targetLink) ←
    if reply.destination = nd.ALL_NODES then do
      let physical ← nd.group_link nd.ALL_NODES
      ok (s, physical, ndwire.TargetLink.Known)
    else do
      let resolved ← nd.Nd.resolved Mem s.nd reply.destination
      match resolved with
      | none => do
        let pending ← if dropPending then discovery.Link.drop_oldest_unresolved Mem s reply.destination else ok s
        let ready ← discovery.Link.resolve6 Mem pending now reply.destination
        ok (ready, Array.repeat 6#usize 0#u8, ndwire.TargetLink.Resolve)
      | some physical => ok (s, physical, ndwire.TargetLink.Known)
  let option ← if core.option.Option.is_some reply.tlla then ok ndwire.LinkOption.Target
    else ok ndwire.LinkOption.Nothing
  if anycast then do
    let (_, queued) ← discovery.Link.owe_nd Mem ready
      { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
        source := target, destination := reply.destination, «to» := physical, option := option,
        anycast_at := .At now, target_link := targetLink }
    ok queued
  else do
    let (_, queued) ← discovery.Link.owe_nd Mem ready
      { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
        source := target, destination := reply.destination, «to» := physical, option := option,
        anycast_at := .Never, target_link := targetLink }
    ok queued

theorem solicited_assigned_branch {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (env : ndwire.Envelope) (target : U128)
    (slla : Option (Std.Array U8 6#usize)) (os : List _root_.Link.Nd.Option')
    (idx : Usize) (o : nd.Own)
    (dropPending : Bool)
    (admission : s.owed_len.val < 8 ∨
      dropPending = true ∧ s.owed_len.val = 8 ∧ ∀ (before learned : Option nd.Entry),
        nd.Nd.entry Mem s.nd env.source = ok before →
        nd.ns_learn env.source slla before = ok learned →
        ∃ initial, discovery.Link.replace_pending_reply Mem s env.source learned = ok (true, initial))
    (hquiesc : TimersQuiescent s)
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hip_src : ip.src = ip6Of env.source)
    (hip_dst : ip.dst = ip6Of env.destination)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp (.accept (.ns (ip6Of target)) os))
    (hslla : slla.map macOf = _root_.Link.Calls.slla os)
    (hlt_val : idx.val < s.nd.own_len.val)
    (ho : s.nd.own.val[idx.val]? = some o)
    (ho_addr : o.address = target)
    (host : o.state = .Assigned) :
    ∃ s' es q',
      (do
        let before ← nd.Nd.entry Mem s.nd env.source
        let after1 ← nd.ns_learn env.source slla before
        if s.owed_len = 8#usize then do
          let (accepted, initial) ← discovery.Link.replace_pending_reply Mem s env.source after1
          if accepted then do
            let applied ← discovery.Link.apply6 Mem initial s.now env.source after1 nd.NO_ACTIONS discovery.Confirmed.No
            assignedReply applied s.now env target o.anycast false
          else ok initial
        else do
          let applied ← discovery.Link.apply6 Mem s s.now env.source after1 nd.NO_ACTIONS discovery.Confirmed.No
          assignedReply applied s.now env target o.anycast dropPending) = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      (∀ e ∈ es, IsRecvCleanEv s.now.val e) ∧
      RsFieldsPreserved s s' ∧
      StateInv c s' q' := by
  obtain ⟨hns_typ, hns_cb, hns_tar, _⟩ := receives_accept_ns hrec
  obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm0_mono : q.nd.missedDeadline = true → m0 = true := fun h => hm0.mpr (Or.inl h)
  have hm0_or : (q.nd.missedDeadline || m0) = m0 := by
    cases hqm : q.nd.missedDeadline <;> simp [hm0_mono, *]
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hcond_nd : q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false :=
    ⟨inv.ipv6_enabled, hident, hnlb, hnmc⟩
  have hsrc_nlb : env.source ≠ 1#u128 := (ip6Of_not_loopback_iff env.source).mp (hip_src ▸ hnlb)
  have hsrc_nm : env.source.val / 2 ^ 120 ≠ 0xff :=
    (ip6Of_not_multicast_iff env.source).mp (hip_src ▸ hnmc)
  have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).2.1 host
  have hass_any : ∃ a, q.nd.assigned a = true := ⟨ip6Of target, hta.2⟩
  -- Step 1: `entry`, `ns_learn`, `apply6`
  obtain ⟨before, hbefore_ok, hbefore_eq⟩ := deps.entry_spec s.nd env.source
  have hbefore_map : before.map readEntry = q.nd.cache (ip6Of env.source) := by
    rw [hbefore_eq, inv.cache_eq]
    cases (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of env.source))) with
    | none => rfl
    | some nb => cases h : nb.failed <;> simp [h]
  obtain ⟨after, hns_ok, hns_eq⟩ := ns_learn_ok env.source slla before
  rw [hbefore_map, hslla] at hns_eq
  have hafter_nz : after.isSome → env.source ≠ 0#u128 ∧ env.source.val / 2 ^ 120 ≠ 0xff := by
    intro hsome
    refine ⟨?_, hsrc_nm⟩
    intro h0
    have hnone : q.nd.cache (ip6Of 0#u128) = none := by
      rw [inv.cache_eq]
      have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of 0#u128)) = none := by
        rw [List.find?_eq_none]
        intro nb _ h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
        exact h.1 (ip6Of_inj h.2)
      rw [hf]; rfl
    rw [h0, hnone, ip6Of_zero] at hns_eq
    simp only [_root_.Link.Nd.Host.nsLearn, ↓reduceIte] at hns_eq
    cases h : after <;> simp [h] at hsome hns_eq
  have hafter_reach : ∀ en, after = some en → en.reach = .Stale ∨
      ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of env.source))).bind
        (fun nb => if nb.failed then none else some nb.entry) = some en0 ∧
        en0.reach = en.reach := by
    intro en ha
    rw [ha, ← hbefore_map] at hns_eq
    have h1 : (readEntry en).reach = .stale ∨ ∃ en0, before = some en0 ∧ (readEntry en0).reach = (readEntry en).reach := by
      unfold _root_.Link.Nd.Host.nsLearn at hns_eq
      by_cases h0 : ip6Of env.source = _root_.Link.Nd.unspecified
      · simp only [h0, ↓reduceIte] at hns_eq
        cases hb : before with
        | none => rw [hb] at hns_eq; simp at hns_eq
        | some en0 => rw [hb] at hns_eq; simp at hns_eq; exact Or.inr ⟨en0, rfl, congrArg _root_.Link.Nd.Host.Entry.reach hns_eq.symm⟩
      · simp only [h0, ↓reduceIte] at hns_eq
        cases hs : _root_.Link.Calls.slla os with
        | none =>
          rw [hs] at hns_eq
          cases hb : before with
          | none => rw [hb] at hns_eq; simp at hns_eq
          | some en0 => rw [hb] at hns_eq; simp at hns_eq; exact Or.inr ⟨en0, rfl, congrArg _root_.Link.Nd.Host.Entry.reach hns_eq.symm⟩
        | some m =>
          rw [hs] at hns_eq
          cases hb : before with
          | none => rw [hb] at hns_eq; simp at hns_eq; rw [hns_eq]; exact Or.inl rfl
          | some en0 =>
            rw [hb] at hns_eq; simp only [Option.map_some] at hns_eq
            split at hns_eq
            · exact Or.inr ⟨en0, rfl, congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hns_eq).symm⟩
            · rw [Option.some.inj hns_eq]; exact Or.inl rfl
    have hreach_inj : ∀ r1 r2 : nd.Reach, readReach r1 = readReach r2 → r1 = r2 := by
      intro r1 r2 h; cases r1 <;> cases r2 <;> simp [readReach] at h <;> rfl
    rcases h1 with hst | ⟨en0, hb0, hreq⟩
    · exact Or.inl (hreach_inj en.reach .Stale hst)
    · exact Or.inr ⟨en0, by rw [← hbefore_eq, hb0], hreach_inj en0.reach en.reach hreq⟩
  have inv_m0 : StateInv c s { q with nd := { q.nd with missedDeadline := m0 } } :=
    inv.with_missedDeadline m0 hm0_mono
  obtain ⟨s1, es1, q1, happ_ok, hs1_eq, hs1_noact, hrun1, hkind1, inv1⟩ :=
    deps.apply6_spec inv_m0 (fun h => hm0.mpr (Or.inr h)) env.source after nd.NO_ACTIONS .No
      hafter_nz (fun _ _ _ => hsrc_nlb)
      (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS])
      (active_existing_of_find (fun en ha => (hafter_reach en ha).elim Or.inl (fun h => Or.inr (Or.inr h))))
      (fun _ _ _ => rfl)
  obtain ⟨-, -, -, -, -, hs1_owed_le, hs1_quiesc_fn⟩ := hs1_noact rfl
  have hquiesc1 : TimersQuiescent s1 := hs1_quiesc_fn hquiesc hafter_reach
  have hs1_f : s1.address = s.address ∧ s1.now = s.now ∧ s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len := by
    rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hq1_own : q1.nd.own = q.nd.own := by
    have haux : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
        (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act)) →
        qb.nd.own = qa.nd.own := by
      intro qa qb es hr hk
      induction hr with
      | nil h => subst h; rfl
      | snoc _ hst ih =>
        have hp := ih (fun e he => hk e (List.mem_append_left _ he))
        rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨a, rfl⟩ | ⟨act, rfl⟩
        · rcases hst with ⟨_, _, _, _, _, _, hq'⟩; subst hq'; exact hp
        · rcases hst with ⟨_, _, _, _, _, _, hq'⟩; subst hq'; exact hp
    simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
      _root_.Link.Calls.NdState.setEntry] using haux hrun1 hkind1
  -- Step 2: `na_reply`
  obtain ⟨reply, hrep_ok, hrep_eq⟩ :=
    na_reply_ok false s1.address env.source env.destination target o.anycast false true
  have splice :
      (if s.owed_len = 8#usize then do
        let (accepted, initial) ← discovery.Link.replace_pending_reply Mem s env.source after
        if accepted then do
          let applied ← discovery.Link.apply6 Mem initial s.now env.source after nd.NO_ACTIONS discovery.Confirmed.No
          assignedReply applied s.now env target o.anycast false
        else ok initial
      else do
        let applied ← discovery.Link.apply6 Mem s s.now env.source after nd.NO_ACTIONS discovery.Confirmed.No
        assignedReply applied s.now env target o.anycast dropPending) =
          assignedReply s1 s.now env target o.anycast dropPending ∧
      (s1.owed_len.val < 8 ∨
        dropPending = true ∧
        reply.destination ≠ nd.ALL_NODES ∧ nd.Nd.resolved Mem s1.nd reply.destination = ok none ∧
        ∃ removed, discovery.Link.drop_oldest_unresolved Mem s1 reply.destination = ok removed ∧
          removed.owed_len.val < 8) := by
    rcases admission with room | ⟨hdp_t, full, pending⟩
    · have notFull : s.owed_len ≠ 8#usize := by
        intro h
        have : s.owed_len.val = 8 := by rw [h]; rfl
        omega
      exact ⟨by simp only [notFull, ↓reduceIte, happ_ok, Std.bind_ok], Or.inl (by omega)⟩
    · subst hdp_t
      obtain ⟨initial, hinitial⟩ := pending before after hbefore_ok hns_ok
      have fullNative : s.owed_len = 8#usize := UScalar.eq_of_val_eq full
      obtain ⟨localAddress, localRun, _, unavailable⟩ := LinkLayerNdCore.assigned_source_spec s.nd inv.own_len_le
        (fun i inside row atIndex => (inv.own_nonzero i inside row atIndex).1)
      have localNonzero : localAddress ≠ 0#u128 := by
        intro zero
        obtain ⟨saved, lookup, member⟩ := own_take_getElem_of_lt hlt_val inv.own_len_le
        have same : saved = o := Option.some.inj (lookup.symm.trans ho)
        subst saved
        exact unavailable zero o member host
      obtain ⟨nonzero, unresolved, removed, hdrop, room, fields, happlied⟩ :=
        replace_pending_reply_apply inv env.source slla before after hsrc_nm hsrc_nlb
          ⟨localAddress, localRun, localNonzero⟩ full hbefore_ok hns_ok hinitial happ_ok
      have destination := na_reply_nonzero_destination nonzero hrep_ok
      have notGroup : reply.destination ≠ nd.ALL_NODES := by
        intro all
        have multicast : _root_.Link.Nd.isMulticast (ip6Of nd.ALL_NODES) = true := by
          rw [ip6Of_allNodes]
          decide
        rw [← all, destination, ← hip_src, hnmc] at multicast
        cases multicast
      have sourceNotGroup : env.source ≠ nd.ALL_NODES := destination ▸ notGroup
      have haddress : removed.address = s1.address := by rw [fields]; rfl
      have hnd : removed.nd = s1.nd := by rw [fields]; rfl
      refine ⟨?_, Or.inr ⟨rfl, notGroup, by rwa [destination], removed, by rwa [destination], room⟩⟩
      simp only [fullNative, ↓reduceIte, hinitial, bind_ok_pair, Std.bind_ok, uncurry_apply_pair,
        happlied, assignedReply, haddress, hrep_ok, notGroup, sourceNotGroup, hnd, destination,
        unresolved, hdrop, Bool.false_eq_true]
  rw [hbefore_ok, Std.bind_ok, hns_ok, Std.bind_ok, splice.1]
  unfold assignedReply
  rw [hrep_ok, Std.bind_ok]
  let sol : _root_.Link.Calls.Solicited := ⟨s.now.val, ip, icmp, ip6Of target⟩
  have hanyc_eq : (q.nd.own.any fun x => x.address == ip6Of target && x.anycast) = o.anycast := by
    rw [Bool.eq_iff_iff, inv.own_eq]
    simp only [List.any_eq_true, List.mem_filterMap, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨x, ⟨o2, ho2m, ho2f⟩, hxa, hxany⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho2m
      have hj' : j < s.nd.own_len.val := by
        have := inv.own_len_le
        rw [List.length_take, s.nd.own.property] at hj; omega
      have hg2 : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
        rw [List.getElem_take, List.getElem?_eq_getElem (by rw [hlen4]; have := inv.own_len_le; omega)]
      cases hst2 : ((s.nd.own.val.take s.nd.own_len.val)[j]'hj).state with
      | Duplicate => rw [hst2] at ho2f; cases ho2f
      | Tentative =>
        rw [hst2] at ho2f; cases ho2f
        have hij := own_nodup_unique inv.own_nodup inv.own_len_le hj' hlt_val hg2 ho (ip6Of_inj (hxa.trans (by rw [ho_addr])))
        subst hij; rw [ho] at hg2; cases hg2; exact hxany
      | Assigned =>
        rw [hst2] at ho2f; cases ho2f
        have hij := own_nodup_unique inv.own_nodup inv.own_len_le hj' hlt_val hg2 ho (ip6Of_inj (hxa.trans (by rw [ho_addr])))
        subst hij; rw [ho] at hg2; cases hg2; exact hxany
    · intro hoa
      obtain ⟨o', hg', hm'⟩ := own_take_getElem_of_lt hlt_val inv.own_len_le
      rw [ho] at hg'; cases hg'
      refine ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩, ⟨o, hm', by simp [host]⟩,
        by rw [ho_addr], hoa⟩
  let opt : ndwire.LinkOption := if reply.tlla.isSome then .Target else .Nothing
  let anyc_at : When := if o.anycast then .At s.now else .Never
  let mkOut : Std.Array U8 6#usize → ndwire.TargetLink → ndwire.NdOut := fun to1 tl =>
    { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
      source := target
      destination := reply.destination
      «to» := to1
      option := opt
      anycast_at := anyc_at
      target_link := tl }
  have hopt_ok : (if core.option.Option.is_some reply.tlla then ok ndwire.LinkOption.Target
      else ok ndwire.LinkOption.Nothing) = ok opt := by
    cases h : reply.tlla <;> simp [opt, h, core.option.Option.is_some]
  -- The owed advertisement and the whole run, once the state `sx` before `owe_nd` is reached.
  let q_app0 : _root_.Link.Calls.State :=
    { q with nd :=
        (({ q with nd := { q.nd with missedDeadline := m0 } }).nd.setObservedEntry s.now.val (ip6Of env.source)
          (after.map readEntry) false) }
  let lift : _root_.Link.Calls.State → _root_.Link.Calls.State := fun x =>
    { x with nd := { x.nd with owedNa := x.nd.owedNa ++ [sol] } }
  have hstep_nd : _root_.Link.Calls.Step c q
      (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) (lift q_app0) := by
    let n_nd : _root_.Link.Calls.NdState :=
      { (q.nd.setObservedEntry s.now.val ip.src (_root_.Link.Nd.Host.nsLearn ip.src (_root_.Link.Calls.slla os) (q.nd.cache ip.src)) false) with
        owedNa := q.nd.owedNa ++ [sol] }
    refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, n_nd, ?_, ?_, ?_⟩
    · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
    · simp only [_root_.Link.Calls.Accepts, hta.1, hta.2, ↓reduceIte]; rfl
    · simp [n_nd, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
    · simp only [lift, q_app0, hqat, _root_.Link.Calls.NdState.tentative, hta.1,
        Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simp [n_nd, hip_src, hns_eq, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm0_or]
  have hkind1' : ∀ e ∈ es1,
      (∃ a, e = .collect s.now.val a) ∨
      (∃ a act, e = .nsUnsendable s.now.val a act) ∨
      (∃ a, e = .resolve s.now.val a) ∨
      (∃ s0, e = .dropUnresolvedNa s.now.val s0) := by
    intro e he
    rcases hkind1 e he with ⟨a, rfl⟩ | ⟨act, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (Or.inl ⟨ip6Of env.source, act, rfl⟩)
  have hrun1_lift : Machines.Rfc.Runs (fun x => x = lift q_app0) (_root_.Link.Calls.Step c) es1 (lift q1) :=
    lift_runs_append_sol (q₁ := q_app0) (q₂ := q1) sol rfl (by simpa [q_app0, _root_.Link.Calls.NdState.act] using hrun1) hkind1'
  have hfin : ∀ (sx : ArrayLink) (qx : _root_.Link.Calls.State) (es_mid : List _root_.Link.Calls.Ev)
      (to1 : Std.Array U8 6#usize) (tl : ndwire.TargetLink),
      sx.address = s.address → sx.now = s.now → sx.owed_len.val < 8 →
      RsFieldsPreserved s1 sx → qx.nd.own = q.nd.own →
      Machines.Rfc.Runs (fun x => x = lift q1) (_root_.Link.Calls.Step c) es_mid (lift qx) →
      (∀ e ∈ es_mid,
        (∃ a, e = .collect s.now.val a) ∨ (∃ a, e = .resolve s.now.val a) ∨
        (∃ s0, e = .dropUnresolvedNa s.now.val s0)) →
      StateInv c sx qx →
      (match tl with
       | .Known =>
           if _root_.Link.Nd.isMulticast (ip6Of reply.destination) then
             macOf to1 = _root_.Link.Nd.multicastMac (ip6Of reply.destination)
           else
             ∀ en, qx.nd.cache (ip6Of reply.destination) = some en → en.reach ≠ .incomplete →
               en.linkAddr = some (macOf to1)
       | .Resolve =>
           _root_.Link.Nd.isMulticast (ip6Of reply.destination) = false ∧
           (qx.nd.cache (ip6Of reply.destination)).all (·.reach == .incomplete) = true) →
      ∃ s3, discovery.Link.owe_nd Mem sx (mkOut to1 tl) = ok (true, s3) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
          ([_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid)) (lift qx) ∧
        (([_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid)).flatMap
          (_root_.Link.Calls.rfc c).below = [.frame b]) ∧
        (([_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid)).flatMap
          (_root_.Link.Calls.rfc c).above = []) ∧
        (([_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid)).flatMap
          (_root_.Link.Calls.rfc c).up = []) ∧
        (([_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid)).flatMap
          (_root_.Link.Calls.rfc c).down = []) ∧
        (∀ e ∈ [_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid),
          (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
        (∀ e ∈ [_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid),
          IsRecvCleanEv s.now.val e) ∧
        RsFieldsPreserved s s3 ∧
        StateInv c s3 (lift qx) := by
    intro sx qx es_mid to1 tl hsx_addr hsx_now hsx_len hrs1x hqx_own hrun_mid hkind_mid invx htl_rel
    have hrep_qx : _root_.Link.Nd.Host.naReply false (macOf sx.address) sol.ip.src sol.ip.dst sol.target
          (qx.nd.own.any fun x => x.address == sol.target && x.anycast) false true =
        ⟨ip6Of reply.destination, reply.router, reply.solicited, reply.overrides, ip6Of reply.target,
          reply.tlla.map macOf⟩ := by
      rw [hqx_own, hsx_addr, ← hs1_f.1]
      simpa [sol, hip_src, hip_dst, hanyc_eq] using hrep_eq.symm
    have hna_rel : NdNaRel c qx sx.address (mkOut to1 tl) sol := by
      unfold NdNaRel
      dsimp only
      have hanycx : (qx.nd.own.any fun x => x.address == sol.target && x.anycast) = o.anycast := by
        rw [hqx_own]; exact hanyc_eq
      rw [hrep_qx, hanycx]
      have hnz_o := inv.own_nonzero idx.val hlt_val o ho
      have htar_nz : _root_.Link.Nd.isUnspecified (ip6Of target) = false :=
        (ip6Of_ne_zero_iff target).mpr (ho_addr ▸ hnz_o.1)
      have htar_nm : _root_.Link.Nd.isMulticast (ip6Of target) = false :=
        (ip6Of_not_multicast_iff target).mpr (ho_addr ▸ hnz_o.2.2)
      have hassx : qx.nd.assigned (ip6Of target) = true := by
        unfold _root_.Link.Calls.NdState.assigned; rw [hqx_own]; exact hta.2
      refine ⟨by rw [invx.clock_eq, hsx_now], ⟨target, rfl, rfl, rfl⟩, rfl, ?_, ?_, ?_,
        hassx, htar_nm, htar_nz, hnlb, hnmc, hns_typ, hns_cb, hns_tar⟩
      · cases ht : reply.tlla <;> simp [mkOut, opt, ht]
      · exact htl_rel
      · cases ho_a : o.anycast with
        | true => simp [mkOut, anyc_at, ho_a, sol]
        | false => simp [mkOut, anyc_at, ho_a]
    obtain ⟨s3, howe_nd_ok, hs3_eq, inv3⟩ := owe_nd_spec deps invx (mkOut to1 tl) sol hsx_len hna_rel
    have hkind_all : ∀ e ∈ es1 ++ es_mid,
        (∃ a, e = .collect s.now.val a) ∨
        (∃ a act, e = .nsUnsendable s.now.val a act) ∨
        (∃ a, e = .resolve s.now.val a) ∨
        (∃ s0, e = .dropUnresolvedNa s.now.val s0) := by
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hkind1' e h1
      · rcases hkind_mid e h2 with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨s0, rfl⟩
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨s0, rfl⟩))
    have hsil_all : ∀ e ∈ es1 ++ es_mid, SilentAt c s.now.val e := by
      intro e he
      rcases hkind_all e he with ⟨a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨a, rfl⟩ | ⟨s0, rfl⟩
      · exact nd_step_silent_of_collect
      · exact nd_step_silent_of_nsUnsendable
      · exact nd_step_silent_of_resolve
      · exact nd_step_silent_of_dropUnresolvedNa
    refine ⟨s3, howe_nd_ok,
      runs_append (runs_single hstep_nd) (runs_append hrun1_lift hrun_mid),
      by rw [List.flatMap_append, flatMap_silent_below hsil_all]; rfl,
      by rw [List.flatMap_append, flatMap_silent_above hsil_all]; rfl,
      by rw [List.flatMap_append, flatMap_silent_up hsil_all]; rfl,
      by rw [List.flatMap_append, flatMap_silent_down hsil_all]; rfl, ?_, ?_,
      rsFieldsPreserved_trans (by rw [hs1_eq]; exact rsFieldsPreserved_refl s)
        (rsFieldsPreserved_trans hrs1x (by rw [hs3_eq]; exact rsFieldsPreserved_refl sx)), inv3⟩
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
      · exact (hsil_all e h2).2.2.2.2
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · simp only [List.mem_singleton] at h1; subst h1; rfl
      · rcases hkind_all e h2 with ⟨a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨a, rfl⟩ | ⟨s0, rfl⟩ <;> rfl
  -- `owe_nd` on either anycast branch.
  have howe_branch : ∀ (sx s3 : ArrayLink) (to1 : Std.Array U8 6#usize) (tl : ndwire.TargetLink),
      discovery.Link.owe_nd Mem sx (mkOut to1 tl) = ok (true, s3) →
      (if o.anycast then do
          let (_, self2) ← discovery.Link.owe_nd Mem sx
            { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
              source := target, destination := reply.destination, «to» := to1, option := opt,
              anycast_at := .At s.now, target_link := tl }
          ok self2
        else do
          let (_, self2) ← discovery.Link.owe_nd Mem sx
            { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
              source := target, destination := reply.destination, «to» := to1, option := opt,
              anycast_at := .Never, target_link := tl }
          ok self2) = ok s3 := by
    intro sx s3 to1 tl howe
    cases hoa : o.anycast with
    | true =>
      simp only [↓reduceIte]
      have h1 : discovery.Link.owe_nd Mem sx
          { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
            source := target, destination := reply.destination, «to» := to1, option := opt,
            anycast_at := .At s.now, target_link := tl } = ok (true, s3) := by
        simpa [mkOut, anyc_at, hoa] using howe
      rw [h1, bind_ok_pair]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : discovery.Link.owe_nd Mem sx
          { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
            source := target, destination := reply.destination, «to» := to1, option := opt,
            anycast_at := .Never, target_link := tl } = ok (true, s3) := by
        simpa [mkOut, anyc_at, hoa] using howe
      rw [h1, bind_ok_pair]
  have afterAdmission := splice.2
  by_cases hall : reply.destination = nd.ALL_NODES
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    have hs1_len : s1.owed_len.val < 8 :=
      afterAdmission.resolve_right (fun rejected => rejected.2.1 hall)
    obtain ⟨m_grp, hm_grp, hm_mac⟩ := deps.group_link_spec nd.ALL_NODES
    simp only [hm_grp, bind_ok_triple, Std.bind_ok, uncurry_apply_pair, hopt_ok]
    have hmc_all : _root_.Link.Nd.isMulticast (ip6Of nd.ALL_NODES) = true := by
      rw [ip6Of_allNodes]; decide
    obtain ⟨s3, howe, hrun, hb, ha, hu, hd, htm, hcl, hrs, inv3⟩ :=
      hfin s1 q1 [] m_grp .Known hs1_f.1 hs1_f.2.1 hs1_len (rsFieldsPreserved_refl s1) hq1_own (.nil rfl)
        (fun _ h => by cases h) inv1 (by simp [hall, hmc_all, hm_mac])
    exact ⟨s3, _, _, howe_branch s1 s3 m_grp .Known howe, hrun, hb, ha, hu, hd, htm, hcl, hrs, inv3⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
    have hsrc_nz : ip6Of env.source ≠ _root_.Link.Nd.unspecified := by
      intro h0
      have h1 : ip6Of reply.destination =
          (_root_.Link.Nd.Host.naReply false (macOf s1.address) (ip6Of env.source)
            (ip6Of env.destination) (ip6Of target) o.anycast false true).destination :=
        congrArg _root_.Link.Nd.Host.Reply.destination hrep_eq
      unfold _root_.Link.Nd.Host.naReply at h1
      simp only [h0, _root_.Link.Nd.isUnspecified, beq_self_eq_true, ↓reduceIte] at h1
      rw [← ip6Of_allNodes] at h1
      exact hall (ip6Of_inj h1)
    have hdst_eq_src : reply.destination = env.source := by
      have h1 : ip6Of reply.destination =
          (_root_.Link.Nd.Host.naReply false (macOf s1.address) (ip6Of env.source)
            (ip6Of env.destination) (ip6Of target) o.anycast false true).destination :=
        congrArg _root_.Link.Nd.Host.Reply.destination hrep_eq
      unfold _root_.Link.Nd.Host.naReply at h1
      simp only [_root_.Link.Nd.isUnspecified, beq_iff_eq, hsrc_nz, ↓reduceIte] at h1
      exact ip6Of_inj h1
    have hdst_nm : _root_.Link.Nd.isMulticast (ip6Of reply.destination) = false := by
      rw [hdst_eq_src, ← hip_src]; exact hnmc
    obtain ⟨ores, hres_ok, hres_eq⟩ := deps.resolved_spec s1.nd reply.destination
    rw [hres_ok, Std.bind_ok]
    cases ores with
    | some link =>
      simp only [bind_ok_triple, Std.bind_ok, uncurry_apply_pair, hopt_ok]
      have hs1_len : s1.owed_len.val < 8 := afterAdmission.resolve_right (fun rejected => by
        have same := Result.ok_injective (hres_ok.symm.trans rejected.2.2.1)
        cases same)
      have hrel : ∀ en, q1.nd.cache (ip6Of reply.destination) = some en → en.reach ≠ .incomplete →
          en.linkAddr = some (macOf link) := by
        intro en hen hne_inc
        rw [inv1.cache_eq] at hen
        cases hf : s1.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of reply.destination)) with
        | none => rw [hf] at hen; cases hen
        | some nb =>
          rw [hf] at hen hres_eq
          simp only [Option.bind_some] at hen hres_eq
          cases hfl : nb.failed
          · simp only [hfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hen hres_eq
            cases hr : nb.entry.reach <;> simp [hr] at hres_eq
            all_goals (cases hres_eq; rw [← hen]; simp [readEntry, hr])
          · simp [hfl] at hen
      obtain ⟨s3, howe, hrun, hb, ha, hu, hd, htm, hcl, hrs, inv3⟩ :=
        hfin s1 q1 [] link .Known hs1_f.1 hs1_f.2.1 hs1_len (rsFieldsPreserved_refl s1) hq1_own (.nil rfl)
          (fun _ h => by cases h) inv1 (by simp only [hdst_nm, Bool.false_eq_true, ↓reduceIte]; exact hrel)
      exact ⟨s3, _, _, howe_branch s1 s3 link .Known howe, hrun, hb, ha, hu, hd, htm, hcl, hrs, inv3⟩
    | none =>
      simp only
      have hall_inc1 : (q1.nd.cache (ip6Of reply.destination)).all (·.reach == .incomplete) = true := by
        rw [inv1.cache_eq]
        cases hf : s1.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of reply.destination)) with
        | none => rfl
        | some nb =>
          rw [hf] at hres_eq; simp only [Option.bind_some] at hres_eq
          cases hfl : nb.failed
          · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hres_eq
            cases hr : nb.entry.reach <;> simp [hr] at hres_eq
            simp [hfl, readEntry, hr, readReach]
          · simp [hfl]
      have hsol_src : sol.ip.src = ip6Of reply.destination := by
        show ip.src = _; rw [hip_src, hdst_eq_src]
      have hsol_unsp : _root_.Link.Nd.isUnspecified sol.ip.src = false := by
        show _root_.Link.Nd.isUnspecified ip.src = false
        rw [hip_src]
        exact (ip6Of_ne_zero_iff env.source).mpr (fun h0 => hsrc_nz (by rw [h0, ip6Of_zero]))
      obtain ⟨s2, q2, es_d, hdrop_ok, hs2_eq, hs2_room, hq2_own, hq2_cache, hrun_d, hkind_d, inv2⟩ :
          ∃ s2 q2 es_d,
            (if dropPending = true then discovery.Link.drop_oldest_unresolved Mem s1 reply.destination else ok s1) = ok s2 ∧
            s2 = { s1 with owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len } ∧
            s2.owed_len.val < 8 ∧
            q2.nd.own = q1.nd.own ∧ q2.nd.cache = q1.nd.cache ∧
            Machines.Rfc.Runs (fun x => x = lift q1) (_root_.Link.Calls.Step c) es_d (lift q2) ∧
            (∀ e ∈ es_d, ∃ s0, e = .dropUnresolvedNa s1.now.val s0) ∧
            StateInv c s2 q2 := by
        cases dropPending with
        | false =>
          have hs1_lt8 : s1.owed_len.val < 8 := afterAdmission.resolve_right (fun r => by cases r.1)
          exact ⟨s1, q1, [], by simp, rfl, hs1_lt8, rfl, rfl, .nil rfl, by simp, inv1⟩
        | true =>
          obtain ⟨s2, q2, es_d, hdrop_ok, hs2_eq, hs2_len, hq2_own, hq2_cache, hrun_d, hkind_d, inv2⟩ :=
            solicited_drop_part deps inv1 reply.destination sol (by rw [hs1_f.2.1])
              hsol_unsp (by rw [hsol_src]; exact hall_inc1)
          have hs2_room : s2.owed_len.val < 8 := by
            rcases afterAdmission with room | ⟨_, _, _, removed, removal, room⟩
            · omega
            · have same := Result.ok_injective (hdrop_ok.symm.trans removal)
              rwa [same]
          exact ⟨s2, q2, es_d, by simpa using hdrop_ok, hs2_eq, hs2_room, hq2_own, hq2_cache, hrun_d, hkind_d, inv2⟩
      rw [hdrop_ok, Std.bind_ok]
      have hs2_f : s2.address = s.address ∧ s2.now = s.now ∧ s2.nd = s1.nd := by
        rw [hs2_eq]; exact ⟨hs1_f.1, hs1_f.2.1, rfl⟩
      have hquiesc2 : TimersQuiescent s2 := by rw [hs2_eq]; exact hquiesc1
      have hass_q2 : ∃ a, q2.nd.assigned a = true := by
        obtain ⟨a, ha⟩ := hass_any
        exact ⟨a, by unfold _root_.Link.Calls.NdState.assigned at ha ⊢; rw [hq2_own, hq1_own]; exact ha⟩
      obtain ⟨s3, es3, q3, hres6_ok, hs3_eq, hs3_sol, hrun3, hkind3, hall_inc3, inv3⟩ :=
        deps.resolve6_spec inv2 hquiesc2 hass_q2 reply.destination (by rw [hq2_cache]; exact hall_inc1)
      have hres6_ok' : discovery.Link.resolve6 Mem s2 s.now reply.destination = ok s3 :=
        hs2_f.2.1 ▸ hres6_ok
      simp only [hres6_ok', bind_ok_triple, Std.bind_ok, uncurry_apply_pair, hopt_ok]
      have hs3_f : s3.address = s.address ∧ s3.now = s.now ∧ s3.owed = s2.owed ∧
          s3.owed_start = s2.owed_start ∧ s3.owed_len = s2.owed_len := by
        rw [hs3_eq]; exact ⟨hs2_f.1, hs2_f.2.1, rfl, rfl, rfl⟩
      have hq3_own : q3.nd.own = q.nd.own := by
        have haux : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
            Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
            (∀ e ∈ es, (∃ a, e = .collect s2.now.val a) ∨ e = .resolve s2.now.val (ip6Of reply.destination)) →
            qb.nd.own = qa.nd.own := by
          intro qa qb es hr hk
          induction hr with
          | nil h => subst h; rfl
          | snoc _ hst ih =>
            have hp := ih (fun e he => hk e (List.mem_append_left _ he))
            rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨a, rfl⟩ | rfl
            · rcases hst with ⟨_, _, _, _, _, _, hq'⟩; subst hq'; exact hp
            · rcases hst with ⟨_, _, _, _, _, _, _, _, _, _, hq'⟩; subst hq'; exact hp
        exact (haux hrun3 hkind3).trans (hq2_own.trans hq1_own)
      have hkind3' : ∀ e ∈ es3,
          (∃ a, e = .collect s.now.val a) ∨
          (∃ a act, e = .nsUnsendable s.now.val a act) ∨
          (∃ a, e = .resolve s.now.val a) ∨
          (∃ s0, e = .dropUnresolvedNa s.now.val s0) := by
        intro e he
        rcases hkind3 e he with ⟨a, rfl⟩ | rfl
        · exact Or.inl ⟨a, by rw [hs2_f.2.1]⟩
        · exact Or.inr (Or.inr (Or.inl ⟨ip6Of reply.destination, by rw [hs2_f.2.1]⟩))
      have hrun3_lift : Machines.Rfc.Runs (fun x => x = lift q2) (_root_.Link.Calls.Step c) es3 (lift q3) :=
        lift_runs_append_sol (q₁ := q2) (q₂ := q3) sol rfl hrun3 hkind3'
      have hs3_len : s3.owed_len.val < 8 := by rw [hs3_f.2.2.2.2]; exact hs2_room
      obtain ⟨s4, howe, hrun, hb, ha, hu, hd, htm, hcl, hrs, inv4⟩ :=
        hfin s3 q3 (es_d ++ es3) (Array.repeat 6#usize 0#u8) .Resolve hs3_f.1 hs3_f.2.1 hs3_len
          (rsFieldsPreserved_trans (s₂ := s2) (by rw [hs2_eq]; exact rsFieldsPreserved_refl s1)
            ⟨by rw [hs3_eq], by rw [hs3_eq], by rw [hs3_eq], by rw [hs3_eq], hs3_sol⟩)
          hq3_own (runs_append hrun_d hrun3_lift)
          (by
            intro e he
            rcases List.mem_append.mp he with h1 | h2
            · obtain ⟨s0, rfl⟩ := hkind_d e h1
              exact Or.inr (Or.inr ⟨s0, by rw [hs1_f.2.1]⟩)
            · rcases hkind3 e h2 with ⟨a, rfl⟩ | rfl
              · exact Or.inl ⟨a, by rw [hs2_f.2.1]⟩
              · exact Or.inr (Or.inl ⟨ip6Of reply.destination, by rw [hs2_f.2.1]⟩))
          inv3 ⟨hdst_nm, hall_inc3⟩
      exact ⟨s4, _, _, howe_branch s3 s4 (Array.repeat 6#usize 0#u8) .Resolve howe, hrun, hb, ha, hu, hd,
        htm, hcl, hrs, inv4⟩

/-- Refinement of `discovery.Link.solicited` against
`Step.nd (.accept (.ns (ip6Of target)) os)`. -/
theorem solicited_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (env : ndwire.Envelope) (target : U128)
    (slla : Option (Std.Array U8 6#usize)) (os : List _root_.Link.Nd.Option')
    (hroom : s.owed_len.val < 8)
    (hup_len : s.owed_up_len.val ≤ 32)
    (hquiesc : TimersQuiescent s)
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hip_src : ip.src = ip6Of env.source)
    (hip_dst : ip.dst = ip6Of env.destination)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp (.accept (.ns (ip6Of target)) os))
    (hslla : slla.map macOf = _root_.Link.Calls.slla os) :
    ∃ s' es q',
      discovery.Link.solicited Mem s s.now env target slla = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      (∀ e ∈ es, IsRecvCleanEv s.now.val e) ∧
      RsFieldsPreserved s s' ∧
      StateInv c s' q' := by
  obtain ⟨hns_typ, hns_cb, hns_tar, hns_nm⟩ := receives_accept_ns hrec
  obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm0_mono : q.nd.missedDeadline = true → m0 = true := fun h => hm0.mpr (Or.inl h)
  have hm0_or : (q.nd.missedDeadline || m0) = m0 := by
    cases hqm : q.nd.missedDeadline <;> simp [hm0_mono, *]
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hcond_nd : q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false :=
    ⟨inv.ipv6_enabled, hident, hnlb, hnmc⟩
  have hsrc_nlb : env.source ≠ 1#u128 := (ip6Of_not_loopback_iff env.source).mp (hip_src ▸ hnlb)
  have hsrc_nm : env.source.val / 2 ^ 120 ≠ 0xff :=
    (ip6Of_not_multicast_iff env.source).mp (hip_src ▸ hnmc)
  unfold discovery.Link.solicited
  obtain ⟨idx, hidx_ok, hidx_le, hidx_ne, hidx_lt⟩ :=
    deps.own_place_spec s.nd target inv.own_len_le
  rw [hidx_ok, Std.bind_ok]
  by_cases heq_len : idx = s.nd.own_len
  · simp only [heq_len, ↓reduceIte]
    have hnone_both : q.nd.test (ip6Of target) = none ∧ q.nd.assigned (ip6Of target) = false := by
      apply (own_mem_iff_of_stateInv inv target).1.mpr
      intro i hi o ho ha
      have hne := hidx_ne i (by rw [heq_len]; exact hi)
      rw [ho] at hne; exact absurd ha (by simpa using hne)
    let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
    have hstep_nd : _root_.Link.Calls.Step c q
        (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) q' := by
      refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, q.nd, ?_, ?_, ?_⟩
      · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
      · simp only [_root_.Link.Calls.Accepts, hnone_both.1, hnone_both.2, Bool.false_eq_true, ↓reduceIte]
      · simp
      · simp [q', hqat, _root_.Link.Calls.NdState.tentative, hnone_both.1, hm0_or]
    refine ⟨s, [.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false], q',
      rfl, runs_single hstep_nd, rfl, rfl, rfl, rfl, ?_, ?_, rsFieldsPreserved_refl s,
      inv.with_missedDeadline m0 hm0_mono⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
    · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
  · simp only [heq_len, ↓reduceIte, mem_own_ref, array_as_ref_eq, Std.bind_ok]
    have hlt_val : idx.val < s.nd.own_len.val := by
      have hne : idx.val ≠ s.nd.own_len.val := fun e => heq_len (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨o, ho, ho_addr⟩ := hidx_lt hlt_val
    have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hidx4 : idx.val < 4 := by have := inv.own_len_le; omega
    have hidx_get : Slice.index_usize s.nd.own.to_slice idx = ok o := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, ho]
    rw [hidx_get, Std.bind_ok]
    cases host : o.state with
    | Tentative =>
      simp only [bind_ok_pair, ↓reduceIte]
      have hrz : o.dad.received = 0#u32 := (inv.own_dad_inv idx.val hlt_val o ho host).2.1
      have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).1 host
      have hmut_idx : Slice.index_mut_usize s.nd.own.to_slice idx =
          ok (o, fun v => s.nd.own.to_slice.set idx v) := by
        rw [Slice.index_mut_usize, hidx_get, Std.bind_tc_ok]
      by_cases hsrc0 : env.source = 0#u128
      · -- NS from `::` on a tentative address -> Duplicate!
        have hdad_ok : nd.dad_on_ns s.nd.loopback env.source o.dad =
            ok ({ o.dad with received := 1#u32 }, nd.Verdict.Duplicate) := by
          unfold nd.dad_on_ns
          rw [inv.loopback_s, hsrc0, hrz]
          obtain ⟨u1, hu1, hu1v⟩ := LinkStationSend.ok_of_spec
            (U32.add_spec (x := 0#u32) (y := 1#u32) (by scalar_tac))
          have hu1_eq : u1 = 1#u32 := UScalar.eq_of_val_eq (by simpa using hu1v)
          subst hu1_eq
          simp [hu1]
        rw [hdad_ok, bind_ok_pair, array_as_mut_eq, bind_ok_pair, hmut_idx, bind_ok_pair]
        simp only [Std.bind_ok, ↓reduceIte]
        let o_dad : nd.Own := { o with dad := { o.dad with received := 1#u32 } }
        let s_dad : ArrayLink :=
          { s with nd := { s.nd with own := arrayMutBack s.nd.own (s.nd.own.to_slice.set idx o_dad) } }
        have hs_dad_own : s_dad.nd.own.val = s.nd.own.val.set idx.val o_dad := by
          change (arrayMutBack s.nd.own (s.nd.own.to_slice.set idx o_dad)).val = _
          rw [arrayMutBack_val _ _ (by simp [Slice.set, Slice.setAtNat, Array.val_to_slice, hlen4])]
          simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
        have hs_dad_get : s_dad.nd.own.val[idx.val]? = some o_dad := by
          rw [hs_dad_own, List.getElem?_set_self (by omega)]
        obtain ⟨s', hfd_ok, hs'_eq, hown_val', hup_len', hup_ring'⟩ :=
          deps.found_duplicate_spec s_dad idx o_dad hidx4 hs_dad_get inv.owed_up_start_lt hup_len
        have hs'_eq_s : s' = { s with
            nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
            owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } := by
          rw [hs'_eq]
        have hown_val_s : s'.nd.own.val =
            s.nd.own.val.set idx.val { o with dad := { o.dad with received := 1#u32 }, state := .Duplicate, deadline := core.num.U64.MAX } := by
          rw [hown_val', hs_dad_own, List.set_set]
        have hup_ring_s : (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val 32).map readOwedUp =
            _root_.Link.Calls.pushOwedUp (some 16)
              ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp)
              [readOwedUp (OwedUp.Address (.Duplicate o.address false))] := by
          simpa [s_dad, o_dad] using hup_ring'
        obtain ⟨hends, hdis, ht_b, ht_a, ha_a, inv'⟩ :=
          found_duplicate_stateInv inv idx o { o.dad with received := 1#u32 } hlt_val ho host
            hs'_eq_s hown_val_s hup_len' hup_ring_s hm0
        -- Show `(q.nd.setTest (ip6Of target) r.1).Ends c (ip6Of target) .duplicate n'`
        have hdad_spec : _root_.Link.Nd.Host.dadOnNs c.loopback ip.src ⟨o.dad.sent.val, o.dad.received.val⟩ =
            (⟨o.dad.sent.val, o.dad.received.val + 1⟩, .duplicate) := by
          unfold _root_.Link.Nd.Host.dadOnNs
          rw [inv.loopback_c, hip_src, hsrc0, ip6Of_zero]
          simp
        let n' : _root_.Link.Calls.NdState :=
          { q.nd with
            own := _root_.Link.Nd.Host.without q.nd.own (ip6Of o.address)
            owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp
              [.report (.duplicate (ip6Of o.address).toList false)] }
        let q' : _root_.Link.Calls.State :=
          { q.at s.now.val with
            nd := { n' with missedDeadline := n'.missedDeadline || m0 }
            dups := if q.dups.any (fun p => p.1 == ip6Of o.address) then q.dups
              else q.dups ++ [(ip6Of o.address, false)] }
        have hends_after_setTest :
            (q.nd.setTest (ip6Of target) ⟨o.dad.sent.val, o.dad.received.val + 1⟩).Ends c (ip6Of target) .duplicate n' := by
          have hwo_set : _root_.Link.Nd.Host.without
              (q.nd.setTest (ip6Of target) ⟨o.dad.sent.val, o.dad.received.val + 1⟩).own (ip6Of target) =
              _root_.Link.Nd.Host.without q.nd.own (ip6Of target) := by
            unfold _root_.Link.Calls.NdState.setTest _root_.Link.Nd.Host.without
            simp only [List.filter_map]
            induction q.nd.own with
            | nil => rfl
            | cons x xs ih =>
              simp only [List.filter_cons, List.map_cons]
              by_cases hxa : x.address = ip6Of target
              · cases hst : x.status <;> simp [hxa, hst, ih]
              · simp [hxa, ih]
          refine ⟨_root_.Link.Nd.Host.without q.nd.own (ip6Of o.address),
            [.duplicate (ip6Of o.address).toList false],
            ⟨false, by simp, by rw [ho_addr]; rfl, by rw [ho_addr, hwo_set]⟩, ?_⟩
          simp [n', _root_.Link.Calls.NdState.setTest, inv.ipv6_enabled]
        have hstep_nd : _root_.Link.Calls.Step c q
            (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) q' := by
          refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, n', ?_, ?_, ?_⟩
          · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
          · simp only [_root_.Link.Calls.Accepts, hta.1, hdad_spec]
            exact hends_after_setTest
          · simp [n', inv.ipv6_enabled]
          · simp only [ho_addr, inv.ipv6_enabled] at ht_b ht_a ha_a ⊢
            simp [q', n', ht_b, ht_a, ha_a, hdis, ho_addr, inv.ipv6_enabled]
        refine ⟨s', [.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false], q',
          hfd_ok, runs_single hstep_nd, rfl, rfl, rfl, rfl, ?_, ?_,
          by rw [hs'_eq_s]; exact rsFieldsPreserved_refl s, inv'⟩
        · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
        · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
      · -- NS from non-zero source on a tentative address -> Pending (no-op!)
        have hdad_ok : nd.dad_on_ns s.nd.loopback env.source o.dad = ok (o.dad, nd.Verdict.Pending) := by
          unfold nd.dad_on_ns
          have hne : (env.source != 0#u128) = true := bne_iff_ne.mpr hsrc0
          simp [hne]
        rw [hdad_ok, bind_ok_pair, array_as_mut_eq, bind_ok_pair, hmut_idx, bind_ok_pair]
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        have hs_unch : { s with nd := { s.nd with own := arrayMutBack s.nd.own (s.nd.own.to_slice.set idx o) } } = s := by
          have harr : arrayMutBack s.nd.own (s.nd.own.to_slice.set idx o) = s.nd.own := by
            apply Std.Array.ext
            rw [arrayMutBack_val _ _ (by simp [Slice.set, Slice.setAtNat, Array.val_to_slice, hlen4])]
            simp only [Slice.set, Slice.setAtNat, Array.val_to_slice, Slice.from_val]
            apply List.ext_getElem (by simp)
            intro k hk1 hk2
            by_cases hk : k = idx.val
            · subst hk
              rw [List.getElem_set_self]
              rw [List.getElem?_eq_getElem hk2] at ho
              exact (Option.some.inj ho).symm
            · exact List.getElem_set_ne (Ne.symm hk) hk1
          simp [harr]
        rw [hs_unch]
        have hdad_spec : _root_.Link.Nd.Host.dadOnNs c.loopback ip.src ⟨o.dad.sent.val, o.dad.received.val⟩ =
            (⟨o.dad.sent.val, o.dad.received.val⟩, .pending) := by
          unfold _root_.Link.Nd.Host.dadOnNs
          have hunsp : ip.src ≠ _root_.Link.Nd.unspecified := by
            rw [hip_src, ← ip6Of_zero]; exact fun e => hsrc0 (ip6Of_inj e)
          simp [hunsp]
        have hsetTest_id : q.nd.setTest (ip6Of target) ⟨o.dad.sent.val, o.dad.received.val⟩ = q.nd := by
          unfold _root_.Link.Calls.NdState.setTest
          rcases q with ⟨arp, a4, dups, ndst⟩
          dsimp only
          have hmap_pt : ∀ x ∈ ndst.own, (if x.address = ip6Of target then
              match x.status with
              | .tentative _ => { x with status := .tentative ⟨o.dad.sent.val, o.dad.received.val⟩ }
              | .assigned _ => x
            else x) = x := by
            intro x hx
            split
            · rename_i hxa
              cases hxs : x.status with
              | assigned _ => rfl
              | tentative d =>
                have htest_x : ndst.test (ip6Of target) = some d := by
                  rw [inv.own_eq, List.mem_filterMap] at hx
                  obtain ⟨o2, ho2m, ho2f⟩ := hx
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho2m
                  have hj' : j < s.nd.own_len.val := by
                    have := inv.own_len_le
                    rw [List.length_take, s.nd.own.property] at hj; omega
                  have hg2 : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
                    rw [List.getElem_take, List.getElem?_eq_getElem (by rw [hlen4]; have := inv.own_len_le; omega)]
                  cases hst2 : ((s.nd.own.val.take s.nd.own_len.val)[j]'hj).state with
                  | Duplicate => rw [hst2] at ho2f; cases ho2f
                  | Assigned => rw [hst2] at ho2f; cases ho2f; simp at hxs
                  | Tentative =>
                    rw [hst2] at ho2f; cases ho2f
                    have ha2 : ((s.nd.own.val.take s.nd.own_len.val)[j]'hj).address = o.address :=
                      ip6Of_inj (hxa.trans (by rw [ho_addr]))
                    have hij := own_nodup_unique inv.own_nodup inv.own_len_le hj' hlt_val hg2 ho ha2
                    subst hij; rw [ho] at hg2; cases hg2
                    cases hxs; exact hta.1
                rw [hta.1] at htest_x; cases htest_x
                dsimp only; cases x; simp only at hxs; simp [hxs]
            · rfl
          have hmap : ∀ (l : List _root_.Link.Nd.Host.OwnAddress),
              (∀ x ∈ l, (if x.address = ip6Of target then
                match x.status with
                | .tentative _ => { x with status := .tentative ⟨o.dad.sent.val, o.dad.received.val⟩ }
                | .assigned _ => x
              else x) = x) →
              l.map (fun x => if x.address = ip6Of target then
                match x.status with
                | .tentative _ => { x with status := .tentative ⟨o.dad.sent.val, o.dad.received.val⟩ }
                | .assigned _ => x
              else x) = l := by
            intro l hl
            induction l with
            | nil => rfl
            | cons a t ih =>
              simp only [List.map_cons, hl a (List.mem_cons_self),
                ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]
          have hm := hmap ndst.own hmap_pt
          clear * - hm
          cases ndst
          simp only [_root_.Link.Calls.NdState.mk.injEq, true_and, and_true]
          exact hm
        let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
        have hstep_nd : _root_.Link.Calls.Step c q
            (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) q' := by
          refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, q.nd, ?_, ?_, ?_⟩
          · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
          · simp only [_root_.Link.Calls.Accepts, hta.1, hdad_spec, hsetTest_id]
          · simp
          · have htent_t : q.nd.tentative (ip6Of target) = true := by
              simp [_root_.Link.Calls.NdState.tentative, hta.1]
            simp [q', hqat, htent_t, hm0_or]
        refine ⟨s, [.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false], q',
          rfl, runs_single hstep_nd, rfl, rfl, rfl, rfl, ?_, ?_, rsFieldsPreserved_refl s,
          inv.with_missedDeadline m0 hm0_mono⟩
        · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
        · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
    | Assigned =>
      simp only [bind_ok_pair, Bool.false_eq_true, ↓reduceIte]
      have hsize : Slice.len s.owed.to_slice = 8#usize := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Slice.length, Array.val_to_slice, s.owed.property]
      have hne8 : s.owed_len ≠ 8#usize := fun h => by
        have hval := congrArg UScalar.val h
        have h8 : (8#usize).val = 8 := rfl
        omega
      have admitted := solicited_assigned_branch deps inv b f ip icmp env target slla os idx o
        true (Or.inl hroom) hquiesc hcarries hrecog hident hip_src hip_dst hnlb hnmc hrec hslla
        hlt_val ho ho_addr host
      obtain ⟨s', es, q', hrun, related⟩ := admitted
      obtain ⟨before, hbefore, -⟩ := deps.entry_spec s.nd env.source
      obtain ⟨after1, hafter1, -⟩ := ns_learn_ok env.source slla before
      refine ⟨s', es, q', ?_, related⟩
      simp only [hbefore, hafter1, hne8, ↓reduceIte, assignedReply, Bool.false_eq_true,
        Std.bind_ok, bind_ok_pair, uncurry_apply_pair] at hrun
      simp only [discovery.Link.admit_solicited, mem_owed_ref, array_as_ref_eq, Std.bind_ok,
        hsize, hne8, hbefore, hafter1, ↓reduceIte, bind_ok_pair, uncurry_apply_pair,
        Bool.false_eq_true]
      exact hrun
    | Duplicate =>
      simp only [bind_ok_pair, Bool.false_eq_true, ↓reduceIte]
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).2.2 host
      let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
      have hstep_nd : _root_.Link.Calls.Step c q
          (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) q' := by
        refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, q.nd, ?_, ?_, ?_⟩
        · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
        · simp only [_root_.Link.Calls.Accepts, hta.1, hta.2, Bool.false_eq_true, ↓reduceIte]
        · simp
        · simp [q', hqat, _root_.Link.Calls.NdState.tentative, hta.1, hm0_or]
      refine ⟨s, [.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false], q',
        rfl, runs_single hstep_nd, rfl, rfl, rfl, rfl, ?_, ?_, rsFieldsPreserved_refl s,
        inv.with_missedDeadline m0 hm0_mono⟩
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
      · intro e he; simp only [List.mem_singleton] at he; subst he; rfl

/-! ## Section 6: `discovery_spec` -/

/-- Shared read-and-dispatch tail of `discovery.Link.discovery` once
`owed_up_len ≤ 32` and `TimersQuiescent` hold, and a Neighbor Solicitation
finds room for its answer in the owed ring (`hroom`). -/
theorem discovery_read_dispatch_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame) (p : Slice U8) (env : ndwire.Envelope)
    (hstart : 40 ≤ env.start.val) (hlt : env.start.val < env.end.val)
    (hend : env.end.val ≤ p.val.length) (hsize : env.end.val - env.start.val ≤ 65535)
    (hroom : _root_.Link.byteAt (LinkLayerReceive.wireSlice p env.start.val env.end.val) 0 =
        _root_.Link.Nd.Kind.neighborSolicitation.type → s.owed_len.val < 8)
    (hup_len : s.owed_up_len.val ≤ 32)
    (hquiesc : TimersQuiescent s)
    (hcarries :
      let ip : _root_.Link.Nd.IpFields :=
        { src := ip6Of env.source, dst := ip6Of env.destination,
          hopLimit := env.hop_limit.val,
          extensionHeaders := LinkLayerReceive.wireSlice p 40 env.start.val,
          securityOverhead := 0, checksumDestination := none }
      let icmp := LinkLayerReceive.wireSlice p env.start.val env.end.val
      _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst) :
    ∃ s' es q',
      (do
        let b_l ← nd.Nd.listens Mem s.nd env.destination
        let b1 ← nd.is_multicast env.source
        if ((¬ b_l) || (env.source = 1#u128)) || b1 then ok (true, s)
        else do
          let s4 ← nd.Nd.owned Mem s.nd
          let s5 ← lift (Array.to_slice s.nd.dests)
          let s6 ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s.nd.cache
          let s7 ← Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref s.nd.routers
          let o1 ← ndwire.read p env s4 s5 s6 s7
          match o1 with
          | none => ok (true, s)
          | some read => do
            let self3 ← if s.owed_len > 0#usize then discovery.Link.expire_anycast_owed Mem s s.now else ok s
            match read.header with
            | .RouterSolicitation => ok (true, self3)
            | .RouterAdvertisement _ _ _ _ _ _ => do
              let self4 ← discovery.Link.router_advertised Mem self3 s.now env read
              ok (true, self4)
            | .NeighborSolicitation target => do
              let self4 ← discovery.Link.solicited Mem self3 s.now env target read.slla
              ok (true, self4)
            | .NeighborAdvertisement router solicited overrides target => do
              let self4 ← discovery.Link.advertised Mem self3 s.now target (router, solicited, overrides) read.tlla
              ok (true, self4)
            | .Redirect target destination => do
              let self4 ← discovery.Link.redirected Mem self3 s.now target destination read.tlla
              ok (true, self4)) = ok (true, s') ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
        q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
      RsFieldsPreserved s s' ∧
      StateInv c s' q' := by
  let ip : _root_.Link.Nd.IpFields :=
    { src := ip6Of env.source, dst := ip6Of env.destination,
      hopLimit := env.hop_limit.val,
      extensionHeaders := LinkLayerReceive.wireSlice p 40 env.start.val,
      securityOverhead := 0, checksumDestination := none }
  let icmp := LinkLayerReceive.wireSlice p env.start.val env.end.val
  rw [deps.listens_spec inv env.destination, Std.bind_ok, is_multicast_ok, Std.bind_ok]
  obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm0_mono : q.nd.missedDeadline = true → m0 = true := fun h => hm0.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  by_cases hdrop : (((¬ decide (_root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) (ip6Of env.destination))) ||
      (env.source = 1#u128)) || _root_.Link.Nd.isMulticast (ip6Of env.source)) = true
  · simp only [hdrop, ↓reduceIte]
    have hnot_cond : ¬ (q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
        _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false) := by
      rintro ⟨_, hident, hnlb, hnmc⟩
      have h1 : env.source ≠ 1#u128 := (ip6Of_not_loopback_iff env.source).mp hnlb
      simp [ip, hident, h1, hnmc] at hdrop
    let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
    have hstep_dis : _root_.Link.Calls.Step c q (.nd b f s.now.val ip icmp .discard false) q' := by
      refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, rfl, by rw [hqat]⟩
      simp only [hnot_cond, ↓reduceIte]
    refine ⟨s, [.nd b f s.now.val ip icmp .discard false], q', rfl, runs_single hstep_dis,
      rfl, rfl, rfl, rfl, ?_, ?_, rsFieldsPreserved_refl s, inv.with_missedDeadline m0 hm0_mono⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
    · intro hnm hnod
      have hmf : m0 = false := by
        cases h : m0 with
        | false => rfl
        | true =>
          exfalso
          rcases hm0.mp h with h1 | h2
          · rw [hnm] at h1; cases h1
          · exact hnod h2
      exact ⟨hmf, hnod⟩
  · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_not, Bool.not_eq_true] at hdrop
    have hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst := hdrop.1.1
    have hnlb : _root_.Link.Nd.isLoopback ip.src = false := (ip6Of_not_loopback_iff env.source).mpr hdrop.1.2
    have hnmc : _root_.Link.Nd.isMulticast ip.src = false := hdrop.2
    obtain ⟨ownSl, hown_ok, hown_val, -⟩ := deps.owned_spec s.nd inv.own_len_le
    rw [hown_ok, Std.bind_ok]
    simp only [lift, mem_cache_ref, mem_routers_ref, array_as_ref_eq, Std.bind_ok]
    obtain ⟨res, hread_ok, hread_spec⟩ :=
      LinkLayerReceive.read_spec inv p env hstart hlt hend hsize ownSl hown_val hquiesc.2.2
    rw [hread_ok, Std.bind_ok]
    cases res with
    | none =>
      let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
      have hstep_dis : _root_.Link.Calls.Step c q (.nd b f s.now.val ip icmp .discard false) q' := by
        refine ⟨by rw [inv.clock_eq], inv.bareIp_false, hcarries, hrecog, ?_, m0, hm0, rfl, by rw [hqat]⟩
        simp only [inv.ipv6_enabled, hident, hnlb, hnmc, and_self, ↓reduceIte]
        exact hread_spec
      refine ⟨s, [.nd b f s.now.val ip icmp .discard false], q', rfl, runs_single hstep_dis,
        rfl, rfl, rfl, rfl, ?_, ?_, rsFieldsPreserved_refl s, inv.with_missedDeadline m0 hm0_mono⟩
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
      · intro hnm hnod
        have hmf : m0 = false := by
          cases h : m0 with
          | false => rfl
          | true =>
            exfalso
            rcases hm0.mp h with h1 | h2
            · rw [hnm] at h1; cases h1
            · exact hnod h2
        exact ⟨hmf, hnod⟩
    | some rd =>
      obtain ⟨os, hrec, hslla, htlla, hmtu⟩ := hread_spec
      change _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
        (.accept (LinkNdValidate.bodyView rd.header) os) at hrec
      -- Expire any expired anycast NAs before acting on the accepted message!
      obtain ⟨s_e, es_e, q_e, hexp_ok, hs_e_eq, hs_e_len, hrun_e, hsil_e, hqe_own, hqe_cache,
        hqe_routers, hqe_dest, hqe_vars, hqe_dis, hqe_clean, inv_e, hnoexp_e⟩ :
          ∃ s_e es_e q_e,
            (if s.owed_len > 0#usize then discovery.Link.expire_anycast_owed Mem s s.now else ok s) = ok s_e ∧
            s_e = { s with owed := s_e.owed, owed_start := s_e.owed_start, owed_len := s_e.owed_len } ∧
            s_e.owed_len.val ≤ s.owed_len.val ∧
            Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_e q_e ∧
            (∀ e ∈ es_e, SilentAt c s.now.val e) ∧
            q_e.nd.own = q.nd.own ∧ q_e.nd.cache = q.nd.cache ∧ q_e.nd.routers = q.nd.routers ∧
            q_e.nd.dest = q.nd.dest ∧ q_e.nd.vars = q.nd.vars ∧ q_e.nd.ipv6Disabled = q.nd.ipv6Disabled ∧
            (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
              q_e.nd.missedDeadline = false ∧ ¬ q_e.nd.Overdue c s.now.val) ∧
            StateInv c s_e q_e ∧
            NoExpiredAnycast s_e := by
        by_cases hpos : s.owed_len > 0#usize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
          exact deps.expire_anycast_owed_spec inv
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)]
          have h0 : s.owed_len.val = 0 := by
            have : ¬ (0 < s.owed_len.val) := fun h => hpos (by scalar_tac)
            omega
          refine ⟨s, [], q, rfl, rfl, le_refl _, .nil rfl, (fun _ h => by cases h),
            rfl, rfl, rfl, rfl, rfl, rfl, (fun h1 h2 => ⟨h1, h2⟩), inv, ?_⟩
          intro out hout; rw [h0, ringElems_zero] at hout; simp [owedNds] at hout
      dsimp only
      rw [hexp_ok, Std.bind_ok]
      have hs_e_now : s_e.now = s.now := by rw [hs_e_eq]
      have hs_e_up : s_e.owed_up_len.val ≤ 32 := by rw [hs_e_eq]; exact hup_len
      have hs_e_quiesc : TimersQuiescent s_e := by
        unfold TimersQuiescent at hquiesc ⊢; rw [hs_e_eq]; exact hquiesc
      have hident_e : _root_.Link.Nd.Host.Identifies q_e.nd.own (fun _ => false) ip.dst := by
        rw [hqe_own]; exact hident
      have hrx_e : q_e.nd.rx s_e.now.val = q.nd.rx s.now.val := by
        rw [hs_e_now]
        unfold _root_.Link.Calls.NdState.rx
        have h1 : q_e.nd.firstHopRouter s.now.val = q.nd.firstHopRouter s.now.val := by
          funext a; simp only [_root_.Link.Calls.NdState.firstHopRouter, hqe_routers, hqe_cache, hqe_dest]
        have h2 : q_e.nd.assigned = q.nd.assigned := by
          funext a; simp only [_root_.Link.Calls.NdState.assigned, hqe_own]
        have h3 : q_e.nd.tentative = q.nd.tentative := by
          funext a; simp only [_root_.Link.Calls.NdState.tentative, _root_.Link.Calls.NdState.test, hqe_own]
        rw [h1, h2, h3]
      have hrec_e : _root_.Link.Nd.Receives (q_e.nd.rx s_e.now.val) ip icmp
          (.accept (LinkNdValidate.bodyView rd.header) os) := by
        rw [hrx_e]; exact hrec
      have hfinish_e : ∀ {s' : ArrayLink} {es_d : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State},
          Machines.Rfc.Runs (fun x => x = q_e) (_root_.Link.Calls.Step c) es_d q' →
          es_d.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] →
          es_d.flatMap (_root_.Link.Calls.rfc c).above = [] →
          es_d.flatMap (_root_.Link.Calls.rfc c).up = [] →
          es_d.flatMap (_root_.Link.Calls.rfc c).down = [] →
          (∀ e ∈ es_d, (_root_.Link.Calls.rfc c).time e = none ∨
            (_root_.Link.Calls.rfc c).time e = some s_e.now.val) →
          (∀ e ∈ es_d, IsRecvCleanEv s_e.now.val e) →
          RsFieldsPreserved s_e s' →
          StateInv c s' q' →
          Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (es_e ++ es_d) q' ∧
          (es_e ++ es_d).flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
          (es_e ++ es_d).flatMap (_root_.Link.Calls.rfc c).above = [] ∧
          (es_e ++ es_d).flatMap (_root_.Link.Calls.rfc c).up = [] ∧
          (es_e ++ es_d).flatMap (_root_.Link.Calls.rfc c).down = [] ∧
          (∀ e ∈ es_e ++ es_d, (_root_.Link.Calls.rfc c).time e = none ∨
            (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
          (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
            q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
          RsFieldsPreserved s s' ∧
          StateInv c s' q' := by
        intro s' es_d q' hrun_d hb_d ha_d hu_d hd_d ht_d hcl_d hrs_d inv'
        refine ⟨runs_append hrun_e hrun_d,
          by rw [List.flatMap_append, flatMap_silent_below hsil_e, List.nil_append, hb_d],
          by rw [List.flatMap_append, flatMap_silent_above hsil_e, List.nil_append, ha_d],
          by rw [List.flatMap_append, flatMap_silent_up hsil_e, List.nil_append, hu_d],
          by rw [List.flatMap_append, flatMap_silent_down hsil_e, List.nil_append, hd_d],
          fun e he => (List.mem_append.mp he).elim (fun h1 => (hsil_e e h1).2.2.2.2) (fun h2 => hs_e_now ▸ ht_d e h2),
          fun hnm hnod => by
            obtain ⟨hnm_e, hnod_e⟩ := hqe_clean hnm hnod
            have hnoexp_q := no_expired_of_clean_noExpiredAnycast inv_e hnoexp_e hnm_e (hs_e_now.symm ▸ hnod_e)
            have hcomp_e : OwedNsReachCompat q_e.nd := by
              intro a act hm
              have hm' := inv_e.owedNs_perm.mem_iff.mp hm
              rw [List.mem_filterMap] at hm'
              obtain ⟨nb, hnb, hfm⟩ := hm'
              by_cases hnz : nb.address = 0#u128
              · simp [hnz] at hfm
              · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hfm
                obtain ⟨act', hws, hax, _⟩ := hfm
                have hsome : ∃ en, q_e.nd.cache a = some en := by
                  have hwant : nb.want_ns ≠ .Nothing := by
                    intro h; rw [h] at hws; simp [readSolicit] at hws
                  rw [← hax]
                  exact ⟨_, LinkLayerNdCore.cache_of_live inv_e hnb hnz
                    (LinkLayerNdCore.live_of_want inv_e hnb hnz hwant)⟩
                obtain ⟨en, hca⟩ := hsome
                have hcompat := owedNs_reach_compat inv_e hca
                exact ⟨fun h => by subst h; simp [hca, hcompat.1 hm],
                       fun h => by subst h; simp [hca, hcompat.2 hm]⟩
            obtain ⟨h1, h2, -, -⟩ := runs_recv_clean_preserves hrun_d hcl_d hnm_e (hs_e_now.symm ▸ hnod_e) hcomp_e hnoexp_q
            exact ⟨h1, hs_e_now ▸ h2⟩,
          rsFieldsPreserved_trans (by rw [hs_e_eq]; exact rsFieldsPreserved_refl s) hrs_d, inv'⟩
      cases hhdr : rd.header with
      | RouterSolicitation =>
        dsimp only
        obtain ⟨me, hme⟩ := _root_.Link.Calls.exists_missedAt c q_e.nd s_e.now.val
        have hme_mono : q_e.nd.missedDeadline = true → me = true := fun h => hme.mpr (Or.inl h)
        have hme_or : (q_e.nd.missedDeadline || me) = me := by
          cases hqm : q_e.nd.missedDeadline <;> simp [hme_mono, *]
        have hqat_e : q_e.at s_e.now.val = q_e := state_at_eq inv_e.clock_eq
        let q' : _root_.Link.Calls.State := { q_e with nd := { q_e.nd with missedDeadline := me } }
        have hstep_rs : _root_.Link.Calls.Step c q_e (.nd b f s_e.now.val ip icmp (.accept .rs os) false) q' := by
          refine ⟨by rw [inv_e.clock_eq], inv_e.bareIp_false, hcarries, hrecog, ?_, me, hme, q_e.nd, rfl, by simp, ?_⟩
          · simp only [inv_e.ipv6_enabled, hident_e, hnlb, hnmc, and_self, ↓reduceIte]
            simpa [hhdr, LinkNdValidate.bodyView] using hrec_e
          · simp [q', hqat_e, hme_or]
        exact ⟨s_e, es_e ++ [.nd b f s_e.now.val ip icmp (.accept .rs os) false], q', rfl,
          hfinish_e (runs_single hstep_rs) rfl rfl rfl rfl
            (fun e he => by simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl)
            (fun e he => by simp only [List.mem_singleton] at he; subst he; rfl)
            (rsFieldsPreserved_refl s_e) (inv_e.with_missedDeadline me hme_mono)⟩
      | RouterAdvertisement hop managed other lifetime reachable_time retrans_timer =>
        dsimp only
        obtain ⟨s', es_d, q', hra_ok, hrun, hbel, hab, hup, hdn, htm, hcl, hrs, inv'⟩ :=
          router_advertised_spec deps inv_e b f ip icmp env rd hop managed other lifetime
            reachable_time retrans_timer os hs_e_up hs_e_quiesc.2.2 hcarries hrecog hident_e
            hnlb hnmc rfl hhdr hrec_e hslla hmtu
        rw [hs_e_now] at hra_ok
        rw [hra_ok, Std.bind_ok]
        exact ⟨s', es_e ++ es_d, q', rfl, hfinish_e hrun hbel hab hup hdn htm hcl hrs inv'⟩
      | NeighborSolicitation target =>
        dsimp only
        have hrec_ns : _root_.Link.Nd.Receives (q_e.nd.rx s_e.now.val) ip icmp (.accept (.ns (ip6Of target)) os) := by
          rw [hhdr] at hrec_e; simpa [LinkNdValidate.bodyView, ip6Of_eq_linkWire] using hrec_e
        obtain ⟨s', es_d, q', hsol_ok, hrun, hbel, hab, hup, hdn, htm, hcl, hrs, inv'⟩ :=
          solicited_spec deps inv_e b f ip icmp env target rd.slla os
            (by have h1 := hroom (receives_accept_ns hrec_ns).1; omega) hs_e_up hs_e_quiesc
            hcarries hrecog hident_e rfl rfl hnlb hnmc hrec_ns hslla
        rw [hs_e_now] at hsol_ok
        rw [hsol_ok, Std.bind_ok]
        exact ⟨s', es_e ++ es_d, q', rfl, hfinish_e hrun hbel hab hup hdn htm hcl hrs inv'⟩
      | NeighborAdvertisement router solicited overrides target =>
        dsimp only
        have hrec_na : _root_.Link.Nd.Receives (q_e.nd.rx s_e.now.val) ip icmp
            (.accept (.na router solicited overrides (ip6Of target)) os) := by
          rw [hhdr] at hrec_e; simpa [LinkNdValidate.bodyView, ip6Of_eq_linkWire] using hrec_e
        obtain ⟨s', es_d, q', hadv_ok, hrun, hbel, hab, hup, hdn, htm, hcl, hrs, inv'⟩ :=
          advertised_spec deps inv_e b f ip icmp router solicited overrides target rd.tlla os hs_e_up
            hcarries hrecog hident_e hnlb hnmc hrec_na htlla
        rw [hs_e_now] at hadv_ok
        rw [hadv_ok, Std.bind_ok]
        exact ⟨s', es_e ++ es_d, q', rfl, hfinish_e hrun hbel hab hup hdn htm hcl hrs inv'⟩
      | Redirect target destination =>
        dsimp only
        have hrec_rd : _root_.Link.Nd.Receives (q_e.nd.rx s_e.now.val) ip icmp
            (.accept (.redirect (ip6Of target) (ip6Of destination)) os) := by
          rw [hhdr] at hrec_e; simpa [LinkNdValidate.bodyView, ip6Of_eq_linkWire] using hrec_e
        obtain ⟨s', es_d, q', hred_ok, hrun, hbel, hab, hup, hdn, htm, hcl, hrs, inv'⟩ :=
          redirected_spec deps inv_e b f ip icmp target destination rd.tlla os
            hcarries hrecog hident_e hnlb hnmc hrec_rd htlla
        rw [hs_e_now] at hred_ok
        rw [hred_ok, Std.bind_ok]
        exact ⟨s', es_e ++ es_d, q', rfl, hfinish_e hrun hbel hab hup hdn htm hcl hrs inv'⟩

/-- Full refinement of `discovery.Link.discovery`:
* Returns `(false, s)` iff `ndwire.envelope p = ok none` (not an ND packet).
* Returns `(true, s')` with a run at `s.now.val` consuming the frame
  (`below = [.frame b]`, empty `above`/`up`/`down`), preserving `StateInv`,
  `CleanAt`, and `RsFieldsPreserved`. Every message is read, also with a full
  owed ring; a Neighbor Solicitation needs room for its answer (`hroom`). -/
theorem discovery_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (srcMac : Std.Array U8 6#usize) (p : Slice U8)
    (hrec_f : _root_.Link.Eth.Receives b (.ok f))
    (hrecog : c.station.recog.Recognizes f.dst) (htag : f.tag = none)
    (hf_v6 : f.payload = .typed _root_.Link.Eth.etherTypeIPv6 (p.val.map _root_.Link.ofWire))
    (hroom : ∀ s' : ArrayLink, (s' = s ∨ discovery.Link.timers Mem s s.now = ok s') →
      ∀ env, ndwire.envelope p = ok (some env) →
      _root_.Link.byteAt (LinkLayerReceive.wireSlice p env.start.val env.end.val) 0 =
        _root_.Link.Nd.Kind.neighborSolicitation.type → s'.owed_len.val < 8) :
    ∃ handled s',
      discovery.Link.discovery Mem s s.now srcMac p = ok (handled, s') ∧
      (handled = false → ndwire.envelope p = ok none ∧ s' = s) ∧
      (handled = true →
        ∃ es q',
          Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
          es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b] ∧
          es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
          es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
          es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
          (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
            (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
          (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
            q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val) ∧
          RsFieldsPreserved s s' ∧
          StateInv c s' q') := by
  unfold discovery.Link.discovery
  obtain ⟨o_env, henv_ok, henv_spec⟩ := LinkLayerReceive.envelope_spec p
  rw [henv_ok, Std.bind_ok]
  cases o_env with
  | none =>
    exact ⟨false, s, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩
  | some env =>
    obtain ⟨hstart, hlt, hend, _, hsize, hpkt, hkind_some⟩ := henv_spec
    have hcarries :
        let ip : _root_.Link.Nd.IpFields :=
          { src := ip6Of env.source, dst := ip6Of env.destination,
            hopLimit := env.hop_limit.val,
            extensionHeaders := LinkLayerReceive.wireSlice p 40 env.start.val,
            securityOverhead := 0, checksumDestination := none }
        let icmp := LinkLayerReceive.wireSlice p env.start.val env.end.val
        _root_.Link.Calls.CarriesNd b f ip icmp :=
      ⟨hrec_f, htag, p.val.map _root_.Link.ofWire, hf_v6, hpkt, hkind_some⟩
    dsimp only
    by_cases hdue : s.now ≥ s.due
    · simp only [hdue, ↓reduceIte]
      have hdue_val : s.due.val ≤ s.now.val := by scalar_tac
      obtain ⟨s2, es2, q2, htim_ok, hs2_now, hrs2_a, hrs2_b, hrs2_c, hrs2_d, hrs2_e,
        hrun2, hsil2, hcl2, inv2, hquiesc2⟩ := deps.timers_spec inv hdue_val
      rw [htim_ok, Std.bind_ok]
      obtain ⟨s4, es4, q4, hdisp_ok, hrun4, hbel4, hab4, hup4, hdn4, htm4, hcl4, hrs24, inv4⟩ :=
        discovery_read_dispatch_spec deps inv2 b f p env hstart hlt hend hsize
          (hroom s2 (Or.inr htim_ok) env henv_ok)
          inv2.owed_up_len_le hquiesc2 hcarries hrecog
      simp only [lift, mem_cache_ref, mem_routers_ref, array_as_ref_eq, Std.bind_ok] at hdisp_ok ⊢
      have hdisp_ok' := hs2_now ▸ hdisp_ok
      refine ⟨true, s4, hdisp_ok', (fun h => by cases h), fun _ => ⟨es2 ++ es4, q4,
        runs_append hrun2 hrun4,
        by rw [List.flatMap_append, flatMap_silent_below hsil2, List.nil_append, hbel4],
        by rw [List.flatMap_append, flatMap_silent_above hsil2, List.nil_append, hab4],
        by rw [List.flatMap_append, flatMap_silent_up hsil2, List.nil_append, hup4],
        by rw [List.flatMap_append, flatMap_silent_down hsil2, List.nil_append, hdn4], ?_, ?_,
        rsFieldsPreserved_trans ⟨hrs2_a, hrs2_b, hrs2_c, hrs2_d, hrs2_e⟩ hrs24, inv4⟩⟩
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact (hsil2 e h1).2.2.2.2
        · rw [← hs2_now]; exact htm4 e h2
      · intro hnm hnod
        obtain ⟨h1, h2⟩ := hcl2 hnm hnod
        obtain ⟨h3, h4⟩ := hcl4 h1 (hs2_now.symm ▸ h2)
        exact ⟨h3, hs2_now ▸ h4⟩
    · simp only [hdue, ↓reduceIte]
      have hlt_due : s.now.val < s.due.val := by scalar_tac
      have hquiesc : TimersQuiescent s := timersQuiescent_of_lt_due inv hlt_due
      obtain ⟨s4, es4, q4, hdisp_ok, hrun4, hbel4, hab4, hup4, hdn4, htm4, hcl4, hrs4, inv4⟩ :=
        discovery_read_dispatch_spec deps inv b f p env hstart hlt hend hsize
          (hroom s (Or.inl rfl) env henv_ok) inv.owed_up_len_le hquiesc hcarries hrecog
      simp only [lift, mem_cache_ref, mem_routers_ref, array_as_ref_eq, Std.bind_ok] at hdisp_ok ⊢
      exact ⟨true, s4, hdisp_ok, (fun h => by cases h), fun _ =>
        ⟨es4, q4, hrun4, hbel4, hab4, hup4, hdn4, htm4, hcl4, hrs4, inv4⟩⟩

end LinkLayerNdRecv
