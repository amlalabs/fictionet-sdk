import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Nd.NoActions

/-! # Link layer Neighbor Discovery receive path

Refinement proofs for `layers/link/src/discovery.rs`'s Neighbor Discovery
receive handlers (`nd.redirect_learn`, `discovery.Link.solicited`,
`discovery.Link.advertised`, `discovery.Link.router_advertised`,
`discovery.Link.redirected`, and `discovery.Link.discovery`) against
`Link.Calls.Step.nd` (`core/verification/rfc-form/RfcFormLinkCalls.lean`),
parameterized by the clean helper-spec bundle `NdRecvDeps`.

This file: `SilentAt`, `silentAt_append`, `flatMap_silent_below`, `flatMap_silent_above`, `flatMap_silent_up`, `flatMap_silent_down`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdRecv

theorem bind_ok_pair {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  simp [Std.bind_ok]

theorem bind_ok_triple {α β γ δ : Type _} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by
  simp [Std.bind_ok]

/-! ## Section 1: Pure helpers, predicates, and `redirect_learn_rfc` -/

/-- An event that produces no external I/O and occurs at time `t` (or untimed). -/
abbrev SilentAt := LinkLayerState.LinkSilentAt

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
    simp only [List.flatMap_cons, (hs e (List.mem_cons_self ..)).below_nil, List.nil_append]
    exact ih (fun x hx => hs x (List.mem_cons_of_mem e hx))

theorem flatMap_silent_above {c : _root_.Link.Calls.Config} {t : Nat}
    {es : List _root_.Link.Calls.Ev} (hs : ∀ e ∈ es, SilentAt c t e) :
    es.flatMap (_root_.Link.Calls.rfc c).above = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, (hs e (List.mem_cons_self ..)).above_nil, List.nil_append]
    exact ih (fun x hx => hs x (List.mem_cons_of_mem e hx))

theorem flatMap_silent_up {c : _root_.Link.Calls.Config} {t : Nat}
    {es : List _root_.Link.Calls.Ev} (hs : ∀ e ∈ es, SilentAt c t e) :
    es.flatMap (_root_.Link.Calls.rfc c).up = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, (hs e (List.mem_cons_self ..)).up_nil, List.nil_append]
    exact ih (fun x hx => hs x (List.mem_cons_of_mem e hx))

theorem flatMap_silent_down {c : _root_.Link.Calls.Config} {t : Nat}
    {es : List _root_.Link.Calls.Ev} (hs : ∀ e ∈ es, SilentAt c t e) :
    es.flatMap (_root_.Link.Calls.rfc c).down = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, (hs e (List.mem_cons_self ..)).down_nil, List.nil_append]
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
  simp [readActions, LinkEffect.no_actions_eq]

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

/-- What `na_update_ok` gives about `r`, `acts`. -/
structure NaUpdateOkPost (router : Bool) (solicited : Bool) (overrides : Bool) (tlla : Option (Std.Array U8 6#usize)) (e : Option nd.Entry) (r : Option fictionet_layer_link.nd.Entry) (acts : fictionet_layer_link.nd.Actions) : Prop where
  run : nd.na_update router solicited overrides tlla e = ok (r, acts)
  read_eq : (r.map readEntry, readActions acts) =
      _root_.Link.Nd.Host.naUpdate router solicited overrides (tlla.map macOf) (e.map readEntry)
  no_solicit : acts.solicit = .Nothing
  no_unreach : acts.queued ≠ .Unreachable

/-- Clean wrapper around `LinkNdHostRfc.na_update_rfc` using `LinkLayerState` maps. -/
theorem na_update_ok (router solicited overrides : Bool)
    (tlla : Option (Std.Array U8 6#usize)) (e : Option nd.Entry) :
    ∃ r acts, NaUpdateOkPost router solicited overrides tlla e r acts := by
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
  exact ⟨r, acts,
    { run := hr, read_eq := hrv', no_solicit := hact_props.1, no_unreach := hact_props.2 }⟩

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

/-- What `receives_accept_valid` gives about `k`. -/
structure ReceivesAcceptValidPost (rx : _root_.Link.Nd.Receiver) (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes) (body : _root_.Link.Nd.Body) (k : _root_.Link.Nd.Kind) : Prop where
  kind_of : _root_.Link.Nd.kindOf (_root_.Link.byteAt icmp 0) = some k
  broken_nil : _root_.Link.Nd.broken rx k ip icmp = []
  common_nil : _root_.Link.Nd.commonBroken k ip icmp true = []
  not_short : ¬ icmp.length < k.fixedLen
  body : _root_.Link.Nd.bodyOf k icmp = body

theorem receives_accept_valid {rx : _root_.Link.Nd.Receiver} {ip : _root_.Link.Nd.IpFields}
    {icmp : _root_.Link.Bytes} {body : _root_.Link.Nd.Body} {os : List _root_.Link.Nd.Option'}
    (hrole : rx.role = .host)
    (hrec : _root_.Link.Nd.Receives rx ip icmp (.accept body os)) :
    ∃ k, ReceivesAcceptValidPost rx ip icmp body k := by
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
          exact ⟨k, { kind_of := hk,
                      broken_nil := hbr,
                      common_nil := hcb,
                      not_short := hnotshort,
                      body := rfl }⟩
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
  obtain ⟨k, receives_accept_valid_post⟩ := receives_accept_valid rfl hrec
  have hk := receives_accept_valid_post.kind_of
  have hcb := receives_accept_valid_post.common_nil
  have hnotshort := receives_accept_valid_post.not_short
  have hbody := receives_accept_valid_post.body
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
  obtain ⟨k, receives_accept_valid_post⟩ := receives_accept_valid rfl hrec
  have hcb := receives_accept_valid_post.common_nil
  have hnotshort := receives_accept_valid_post.not_short
  have hbody := receives_accept_valid_post.body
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
  obtain ⟨k, receives_accept_valid_post⟩ := receives_accept_valid rfl hrec
  have hcb := receives_accept_valid_post.common_nil
  have hnotshort := receives_accept_valid_post.not_short
  have hbody := receives_accept_valid_post.body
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
  obtain ⟨k, receives_accept_valid_post⟩ := receives_accept_valid rfl hrec
  have hbr := receives_accept_valid_post.broken_nil
  have hcb := receives_accept_valid_post.common_nil
  have hnotshort := receives_accept_valid_post.not_short
  have hbody := receives_accept_valid_post.body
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

structure DuplicateKeptFields (s s' : ArrayLink) : Prop where
  medium : s'.medium = s.medium
  address : s'.address = s.address
  addresses : s'.addresses = s.addresses
  addresses_len : s'.addresses_len = s.addresses_len
  neighbours : s'.neighbours = s.neighbours
  keep_ms : s'.keep_ms = s.keep_ms
  owed : s'.owed = s.owed
  owed_start : s'.owed_start = s.owed_start
  owed_len : s'.owed_len = s.owed_len
  owed_up_start : s'.owed_up_start = s.owed_up_start
  now : s'.now = s.now
  due : s'.due = s.due
  unheld_since : s'.unheld_since = s.unheld_since
  arp_due : s'.arp_due = s.arp_due
  nd_own_len : s'.nd.own_len = s.nd.own_len
  nd_cache : s'.nd.cache = s.nd.cache
  nd_routers : s'.nd.routers = s.nd.routers
  nd_base_reachable_ms : s'.nd.base_reachable_ms = s.nd.base_reachable_ms
  nd_reachable_ms : s'.nd.reachable_ms = s.nd.reachable_ms
  nd_retrans_ms : s'.nd.retrans_ms = s.nd.retrans_ms
  nd_cur_hop_limit : s'.nd.cur_hop_limit = s.nd.cur_hop_limit
  nd_link_mtu : s'.nd.link_mtu = s.nd.link_mtu
  nd_dad_transmits : s'.nd.dad_transmits = s.nd.dad_transmits
  nd_loopback : s'.nd.loopback = s.nd.loopback
  nd_solicitations : s'.nd.solicitations = s.nd.solicitations
  nd_solicit_at : s'.nd.solicit_at = s.nd.solicit_at
  nd_dests : s'.nd.dests = s.nd.dests
  nd_enabled : s'.nd.enabled = s.nd.enabled
  nd_enabled_at : s'.nd.enabled_at = s.nd.enabled_at
  nd_rs_delay : s'.nd.rs_delay = s.nd.rs_delay
  nd_last_rs : s'.nd.last_rs = s.nd.last_rs
  nd_ns_unheld : s'.nd.ns_unheld = s.nd.ns_unheld
  nd_dest_next : s'.nd.dest_next = s.nd.dest_next

end LinkLayerNdRecv
