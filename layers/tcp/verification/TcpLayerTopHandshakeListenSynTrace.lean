import TcpLayerTopHandshakeArriveDispatch
import TcpLayerTopHandshakeTrace
import TcpSegment
import TcpLayerTopTimersRtoSpecs

/-! # Phase 1 (`Handshake`): `Listen + SYN → SynReceived` trace, `HostReads`, and `accept_syn_full_spec`

Pure RFC & Aeneas building blocks for `arrive_transport_listen_syn`:
* `ListenClean`: cleanliness of a `.Listen` incarnation (`inc.proto = []`, only passive-open /
  status / setting / non-open refused entries, `x.pair = none` on current incarnation's own events).
* `hostReads_snoc_listen_syn`: updates `cs nm = init ++ [inc]` to
  `init ++ [{ inc with pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }]`
  preserving `HostReads`.
* `endpointTraceUntimed_and_noPending_snoc_listen_syn`: proves `EndpointTraceUntimed` and
  `NoPendingEndpointObligations` on `entries inc.log ++ [.received rx more]`.
* `accept_syn_full_spec`: exact post-state of `user.Conn.accept_syn` on a `.Listen` row
  (`ColdMaskSound`, `RttProofs`, `CongestionWf`, `agreed`, `ts_recent`, `last_ack_sent`, `recv.edge`,
  `timers`, `idle`, and preserved settings).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeConnOps
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeTrace
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeListenSynTrace

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## `ListenClean` (aligned with Micro-Bundle 2G `RowMatchesInc.listen_sync`) -/

def ListenEntryOk {M : Type} (bound : conn.Bound) : Entry M → Prop
  | .user _ c =>
    match c with
    | .openPassive la => la = boundToAddr bound
    | .receive [] => True
    | .status => True
    | call => call.isSetting = true
  | .refused _ c _ =>
    match c with
    | .openActive .. => False
    | _ => True
  | _ => False

def ListenClean (l : List (CallsEv Msg)) (nm : Nat) (bound : conn.Bound) (inc : Inc Msg) : Prop :=
  inc.proto = [] ∧
  (∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none) ∧
  (∀ e ∈ entries inc.log, ListenEntryOk bound e) ∧
  (∀ x ∈ (subLog nm (toHostLog l)).drop ((subLog nm (toHostLog l)).length - inc.own.length),
    x.pair = none)

/-- Listener reads return no octets, including successful empty reads. -/
theorem receivedStream_nil_of_listenClean {M : Type} {bound : conn.Bound}
    {tr : List (Entry M)} (clean : ∀ e ∈ tr, ListenEntryOk bound e) :
    receivedStream tr = [] := by
  induction tr with
  | nil => rfl
  | cons e rest ih =>
    have allowed := clean e List.mem_cons_self
    have tail := ih (fun x hx => clean x (List.mem_cons_of_mem _ hx))
    cases e with
    | user t call =>
      cases call with
      | receive data =>
        cases data with
        | nil => simpa [receivedStream] using tail
        | cons _ _ => simp [ListenEntryOk, UserCall.isSetting] at allowed
      | _ => simpa only [receivedStream, List.filterMap_cons] using tail
    | _ => simpa only [receivedStream, List.filterMap_cons] using tail

/-! ## Pure list / prefix / `Follows` / `HostReads` lemmas for `Listen + SYN` -/

theorem entries_append_ev {M : Type} (a b : List (Ev M)) :
    entries (a ++ b) = entries a ++ entries b := by
  induction a with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [entries, ih]

theorem proj_append_entry {M : Type} (a b : List (Entry M)) :
    proj (a ++ b) = proj a ++ proj b := by
  unfold proj; rw [List.filterMap_append]

theorem proj_entries_take_nil {M : Type} {xs : List (Ev M)} (h : proj (entries xs) = [])
    (k : Nat) : proj (entries (xs.take k)) = [] := by
  have hsp : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  rw [hsp, entries_append_ev, proj_append_entry, List.append_eq_nil_iff] at h
  exact h.1

theorem listenCarried_of_empty_protocol {M : Type} (a : Agreed) (l : List (Ev M))
    (empty : proj (entries l) = []) : listenCarried a l = l := by
  have start : phase a (proj (entries l)) = .start := by rw [empty]; rfl
  unfold listenCarried startPrefix
  rw [List.range_succ, List.filter_append]
  simp [start]

theorem proj_take_nil {M : Type} {tr : List (Entry M)} (h : proj tr = []) (k : Nat) :
    proj (tr.take k) = [] := by
  have hsp : tr = tr.take k ++ tr.drop k := (List.take_append_drop k tr).symm
  rw [hsp, proj_append_entry, List.append_eq_nil_iff] at h
  exact h.1

private theorem proj_dropLast_of_getLast_received {M : Type} {xs : List (Ev M)} {x : Rx} {m : RecvMore}
    (h : xs.getLast? = some (.entry (.received x m))) :
    proj (entries xs.dropLast) = (proj (entries xs)).dropLast := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp h
  rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
  rw [entries_append_ev, entries, proj_append_entry]
  simp [entries, proj, Entry.event?]

private theorem actionOk_start_ne_reopen (cfg : LocalConfig) (a : Agreed) (x : Rx)
    (hact : x.d.action = .reopen) :
    ¬ ActionOk cfg a [] x := by
  unfold ActionOk
  have hph : phase a [] = .start := rfl
  have hts : tsOkNow a [] = false := by simp [tsOkNow, handshakeSeen, peerSyn, rxs]
  have hre : rstEchoAccepted cfg a [] x = true := by
    simp [rstEchoAccepted, hph, hts, ourSyns, txs]
  rw [hre]
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hph, hact]
  cases x.seg.header.flags.rst <;> simp

private theorem linked_resumed_proto_ne_nil {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {prev b inc : Inc M} {before : Option (Conn M)} {resumed : Bool}
    (hfol1 : Follows before prev.toConn b.toConn)
    (hfol2 : Follows (some prev.toConn) b.toConn inc.toConn)
    (hprev_ok : prev.Ok cfgOf secret tolPpm cfg)
    (hres : inc.start = .resumed resumed) :
    inc.proto ≠ [] := by
  obtain ⟨-, hns2, hm2⟩ := hfol2
  rw [show inc.toConn.start = .resumed resumed from hres] at hns2 hm2
  have hnext := hns2.resolve_right (fun ⟨_, hfresh⟩ => by cases hfresh)
  obtain ⟨prev', hprev_eq, hcar_inc, -⟩ := hm2
  have hprev : prev' = prev.toConn := (Option.some.inj hprev_eq).symm
  subst prev'
  have hb_reop : b.start = .reopened := by
    by_contra hnot
    have hnot' : b.toConn.start ≠ .reopened := hnot
    cases hgl : b.toConn.proto.getLast? with
    | none => simp [nextStart, hgl] at hnext
    | some event =>
      cases event with
      | received x =>
        by_cases toListen : x.d.action = .toListen
        · simp [nextStart, hgl, toListen, hnot'] at hnext
        · by_cases reopen : x.d.action = .reopen <;>
            simp [nextStart, hgl, toListen, reopen] at hnext
      | closed _ cause =>
        cases cause <;> simp [nextStart, hgl, hnot'] at hnext
        split at hnext <;> cases hnext
      | _ => simp [nextStart, hgl] at hnext
  obtain ⟨-, hfol_start, hm1⟩ := hfol1
  rw [show b.toConn.start = .reopened from hb_reop] at hfol_start hm1
  have hns1 := hfol_start.resolve_right (fun ⟨_, hfresh⟩ => by cases hfresh)
  obtain ⟨x, y, m, hgl_prev, -⟩ := hm1
  have hx_reop : x.d.action = .reopen := by
    have hgl_p : prev.toConn.proto.getLast? = some (.received x) := by
      obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hgl_prev
      unfold Conn.proto
      rw [hpre, entries_append_ev, entries, proj_append_entry]
      simp [entries, proj, Entry.event?]
    unfold nextStart at hns1
    rw [hgl_p] at hns1
    dsimp only at hns1
    by_cases htl : x.d.action = .toListen
    · simp only [htl, ↓reduceIte] at hns1
      cases hps : prev.start <;> simp [hps, Inc.toConn] at hns1
    · simp only [htl, ↓reduceIte] at hns1
      by_cases hrp : x.d.action = .reopen
      · exact hrp
      · simp [hrp] at hns1
  obtain ⟨net, -, -, htr⟩ := hprev_ok
  have hvt := htr.2.2.2.2.1
  have hpre_ne : prev.proto.dropLast ≠ [] := by
    intro hnil
    obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hgl_prev
    have hp_eq : prev.proto = [.received x] := by
      have h1 : prev.proto = proj (entries pre) ++ [.received x] := by
        show proj (entries prev.toConn.log) = _
        rw [hpre, entries_append_ev, entries, proj_append_entry]; simp [entries, proj, Entry.event?]
      have h2 : proj (entries pre) = [] := by
        have hdl := congrArg List.dropLast h1
        rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil] at hdl
        exact hdl.symm.trans hnil
      rw [h1, h2, List.nil_append]
    have hev := hvt.2.2.2.2.2.2.2.2.2.2 ([], .received x)
      (by show ([], Event.received x) ∈ withPrefix prev.proto; rw [hp_eq]; simp [withPrefix, withPrefixAux])
    have hrx : RecvOk net (cfgOf secret) prev.agreed [] x := hev.2.2.2.2.2.2
    have hact_ok := hrx.2.2.2.2.2.2.2.1
    split at hact_ok
    · rw [hx_reop] at hact_ok; cases hact_ok
    · exact actionOk_start_ne_reopen (cfgOf secret) prev.agreed x hx_reop hact_ok
  intro hinc_nil
  have h1 : proj (entries inc.carried) = [] := by
    unfold Conn.proto Conn.log at hinc_nil
    rw [entries_append_ev, proj_append_entry, List.append_eq_nil_iff] at hinc_nil
    exact hinc_nil.1
  rw [hcar_inc, resumeCarried_proj, proj_dropLast_of_getLast_received hgl_prev] at h1
  exact hpre_ne h1

theorem inc_start_fresh_or_listen {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged M)} {init : List (Inc M)} {inc : Inc M}
    (hrec : RecReads cfgOf secret tolPpm cfg log (init ++ [inc]))
    (hproto : inc.proto = []) :
    inc.start = .fresh ∨ inc.start = .listen := by
  obtain ⟨hfirst, hlink, -, -, -, -, -, -, hok⟩ := hrec
  cases init with
  | nil =>
    obtain ⟨c0, rest, heq, hst, -⟩ := hfirst
    simp only [List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact Or.inl hst
  | cons a rest =>
    have hwalk : ∀ (ds : List (Inc M)) (before : Option (Conn M)) (prev : Inc M),
        Linked before (((prev :: ds) ++ [inc]).map Inc.toConn) →
        (∀ c ∈ prev :: ds, c.Ok cfgOf secret tolPpm cfg) →
        (ds = [] → before = none) →
        inc.start = .fresh ∨ inc.start = .listen := by
      intro ds
      induction ds with
      | nil =>
        intro before prev hl _ hnil
        have hb0 := hnil rfl
        subst hb0
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Linked] at hl
        cases hst : inc.start with
        | fresh => exact Or.inl rfl
        | listen => exact Or.inr rfl
        | reopened =>
          obtain ⟨-, -, hm⟩ := hl.1
          rw [hst] at hm
          obtain ⟨_, y, m, -, ⟨_, hcar⟩⟩ := hm
          exact absurd hproto (by
            unfold Conn.proto Conn.log
            rw [hcar, Uniq.entries_append, Uniq.proj_append, reopenCarried_proj]
            simp [Entry.event?])
        | resumed =>
          obtain ⟨-, -, hm⟩ := hl.1
          rw [hst] at hm
          obtain ⟨_, hb, -⟩ := hm
          cases hb
      | cons b ds' ih =>
        intro before prev hl hok_xs _
        cases ds' with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Linked] at hl
          cases hst : inc.start with
          | fresh => exact Or.inl rfl
          | listen => exact Or.inr rfl
          | reopened =>
            obtain ⟨-, -, hm⟩ := hl.2.1
            rw [hst] at hm
            obtain ⟨_, y, m, -, ⟨_, hcar⟩⟩ := hm
            exact absurd hproto (by
              unfold Conn.proto Conn.log
              rw [hcar, Uniq.entries_append, Uniq.proj_append, reopenCarried_proj]
              simp [Entry.event?])
          | resumed =>
            exfalso
            exact linked_resumed_proto_ne_nil hl.1 hl.2.1 (hok_xs prev List.mem_cons_self) hst hproto
        | cons c ds'' =>
          simp only [List.cons_append, List.map_cons, Linked] at hl
          exact ih (some prev.toConn) b hl.2
            (fun d hd => hok_xs d (List.mem_cons_of_mem _ hd))
            (fun h => by cases h)
    exact hwalk rest none a hlink
      (fun c hc => hok c (List.mem_append_left _ hc))
      (fun _ => rfl)

/-! ## `hostReads_snoc_listen_syn` -/

private theorem linked_congr_last_listen {M : Type} (before : Option (Conn M))
    (init : List (Conn M)) (c c' : Conn M)
    (hst : c'.start = c.start) (hcar : c'.carried = c.carried)
    (hfl : c.start = .fresh ∨ c.start = .listen)
    (h : Linked before (init ++ [c])) :
    Linked before (init ++ [c']) := by
  induction init generalizing before with
  | nil => simp [Linked]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, Linked] at h ⊢
      refine ⟨?_, trivial⟩
      obtain ⟨he, hns, hm⟩ := h.1
      refine ⟨he, ?_, ?_⟩
      · rw [hst]
        exact hns
      rcases hfl with hs | hs <;> (rw [hst, hs]; rw [hs] at hm; exact hcar.trans hm)
    | cons b ds =>
      simp only [List.cons_append, Linked] at h ⊢
      exact ⟨h.1, ih (some a) h.2⟩

private theorem pairsLinked_congr_last_listen {M : Type}
    (init : List (Inc M)) (c c' : Inc M)
    (hfl : c'.start = .listen ∨ c'.start = .fresh) (hne : c'.own ≠ [])
    (h : PairsLinked (init ++ [c])) :
    PairsLinked (init ++ [c']) := by
  induction init with
  | nil => simp [PairsLinked]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, PairsLinked] at h ⊢
      exact ⟨Or.inr ⟨hfl, hne⟩, trivial⟩
    | cons b ds =>
      simp only [List.cons_append, PairsLinked] at h ⊢
      exact ⟨h.1, ih h.2⟩

private theorem incReopens_congr_last_listen {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    (init : List (Inc M)) (c c' : Inc M)
    (hfl : c.start = .fresh ∨ c.start = .listen)
    (hst : c'.start = c.start)
    (h : IncReopens cfgOf secret tolPpm (init ++ [c])) :
    IncReopens cfgOf secret tolPpm (init ++ [c']) := by
  have hnr : c'.start ≠ .reopened := by rw [hst]; rcases hfl with h1 | h1 <;> rw [h1] <;> decide
  have hns : c.start.isResumed = false := by rcases hfl with h1 | h1 <;> rw [h1] <;> decide
  have hns' : c'.start.isResumed = false := by rw [hst]; exact hns
  induction init with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at h ⊢
      exact ⟨fun hre => absurd hre hnr, trivial⟩
    | cons b ds =>
      simp only [List.cons_append, IncReopens] at h ⊢
      refine ⟨fun hre net hnet => ?_, ih h.2⟩
      have h0 := h.1 hre net hnet
      have hres : resumedOwn ((ds ++ [c']).map Inc.toConn) = resumedOwn ((ds ++ [c]).map Inc.toConn) := by
        cases ds with
        | nil => simp [resumedOwn, Inc.toConn, hns, hns']
        | cons d ds0 => rfl
      rw [hres]
      exact h0

private theorem openedActively_false_of_listenClean {M : Type} {bound : conn.Bound} {tr : List (Entry M)}
    (h : ∀ e ∈ tr, ListenEntryOk bound e) :
    openedActively tr = false := by
  unfold openedActively
  apply beq_false_of_ne
  intro htrue
  unfold lastCall at htrue
  have hmem : true ∈ (tr).reverse.filterMap (fun e => match e with
      | .user _ c => match c with
          | .openActive .. => some true
          | .openPassive _ => some false
          | _ => none
      | _ => none) := List.mem_of_head? htrue
  obtain ⟨e, he_rev, he_eq⟩ := List.mem_filterMap.mp hmem
  have hok := h e (List.mem_reverse.mp he_rev)
  cases e with
  | user _ uc => cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok he_eq
  | _ => simp at he_eq

private theorem listen_proto_take_nil {M : Type} (inc : Inc M) (empty : inc.proto = [])
    (k : Nat) : proj (entries (inc.carried ++ inc.own.take k)) = [] := by
  have parts : proj (entries inc.carried) = [] ∧ proj (entries inc.own) = [] := by
    unfold Conn.proto Conn.log at empty
    rwa [entries_append_ev, proj_append_entry, List.append_eq_nil_iff] at empty
  rw [entries_append_ev, proj_append_entry, parts.1, proj_entries_take_nil parts.2]
  rfl

private theorem stateOf_snoc_listen_le {M : Type} {bound : conn.Bound} (init : List (Inc M)) (inc : Inc M)
    (pair' : Lookup.Pair AddressesRoutes.Address) (agreed' : Agreed) (ev : Ev M)
    (hproto : inc.proto = [])
    (hent_ok : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    {k : Nat} (hk : k ≤ totalOwn (init ++ [inc]))
    (aw : Option (Lookup.Awaits AddressesRoutes.Address)) :
    stateOf (init ++ [{ inc with pair := pair', agreed := agreed', own := inc.own ++ [ev] }]) k aw =
      stateOf (init ++ [inc]) k aw := by
  let inc' : Inc M := { inc with pair := pair', agreed := agreed', own := inc.own ++ [ev] }
  by_cases hlt : k < totalOwn init
  · unfold stateOf
    rw [current_append_left init [inc'] hlt, current_append_left init [inc] hlt]
  · have hge : totalOwn init ≤ k := by omega
    have hkle : k - totalOwn init ≤ inc.own.length := by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hk; omega
    unfold stateOf
    rw [current_append_right init [inc'] (by simp) hge, current_append_right init [inc] (by simp) hge]
    simp only [current, inc', List.take_append_of_le_length hkle]
    have hp0 := listen_proto_take_nil inc hproto (k - totalOwn init)
    have hno_act : activeOpen (inc.carried ++ inc.own.take (k - totalOwn init)) = false := by
      apply openedActively_false_of_listenClean (bound := bound)
      intro e he
      apply hent_ok e
      have hsub : entries (inc.carried ++ inc.own.take (k - totalOwn init)) ⊆ entries inc.log := by
        intro x hx
        unfold Conn.log
        rw [entries_append_ev, List.mem_append] at hx ⊢
        rcases hx with h1 | h2
        · exact Or.inl h1
        · right
          have hsp : inc.own = inc.own.take (k - totalOwn init) ++ inc.own.drop (k - totalOwn init) :=
            (List.take_append_drop _ _).symm
          rw [hsp, entries_append_ev]; exact List.mem_append_left _ h2
      exact hsub he
    rw [hp0]
    simp [ended, phase, withPrefix, withPrefixAux, established, peerSyn, ourSyns, ourFinSeq, rxs, txs, hno_act]

private theorem evOk_congr_listen {M : Type} {cs1 cs2 : Nat → List (Inc M)} {pre : List (HostEv M)}
    {e : HostEv M}
    (hrec : ∀ n, recordAt cs1 pre n = recordAt cs2 pre n)
    (hts : ∀ n, tsForNewAt cs1 pre n = tsForNewAt cs2 pre n)
    (hard : ∀ n t passive, HardIcmpCloseOk cs1 pre n t passive → HardIcmpCloseOk cs2 pre n t passive) :
    EvOk cs1 pre e → EvOk cs2 pre e := by
  have hf : recordAt cs1 pre = recordAt cs2 pre := funext hrec
  have hheld : held cs1 pre = held cs2 pre := by unfold held; rw [hf]
  have hholds : Holds cs1 pre = Holds cs2 pre := by
    funext n w; cases w <;> simp [Holds, hf]
  cases e with
  | conn n x =>
    obtain ⟨pair, opened, event⟩ := x
    cases event with
    | entry entry =>
      cases entry with
      | received rx more => cases pair <;> simp only [EvOk, hheld, hholds, hts] <;> exact id
      | wire event =>
        cases event with
        | closed t cause =>
          cases cause with
          | hardIcmp passive => exact hard n t passive
          | _ => exact id
        | _ => exact id
      | _ => simp only [EvOk, hheld, hholds, hts]; exact id
    | _ => cases pair <;> simp only [EvOk, hheld, hholds, hts] <;> exact id
  | _ => simp only [EvOk, hheld, hholds, hts]; exact id

theorem hostReads_snoc_listen_syn {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (nm : Nat) (bound : conn.Bound)
    (pair' : Lookup.Pair AddressesRoutes.Address) (agreed' : Agreed)
    (rx : Rx) (more : RecvMore) (init : List (Inc Msg)) (inc : Inc Msg)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [inc])
    (hproto : inc.proto = [])
    (hno_addr : ∀ e ∈ inc.own, e.addressed = false ∧ e.ends = none)
    (hent_ok : ∀ e ∈ entries inc.log, ListenEntryOk bound e)
    (hpair_none : ∀ y ∈ (subLog nm log).drop ((subLog nm log).length - inc.own.length), y.pair = none)
    (hnot_ended' : ended (({ inc with
      pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] } : Inc Msg).proto) = false)
    (htag : TagOk pair' (⟨some pair', none, .entry (.received rx more)⟩ : Tagged Msg))
    (hok : ({ inc with
      pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] } : Inc Msg).Ok cfgOf secret tolPpm cfg)
    (hev : EvOk cs log (.conn nm ⟨some pair', none, .entry (.received rx more)⟩))
    (htime : ∀ a ∈ log, ∀ ta, a.time = some ta → ta ≤ rx.t)
    (huniq_tcb : ∀ nm', nm' ≠ nm → pair' ∉ (recordAt cs log nm').tcbs) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm ⟨some pair', none, .entry (.received rx more)⟩])
      (fun n => if n = nm then init ++ [{ inc with
        pair := pair', agreed := agreed', own := inc.own ++ [.entry (.received rx more)] }] else cs n) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlisten_all, hto_listen, hpw⟩ := hreads
  let x : Tagged Msg := ⟨some pair', none, .entry (.received rx more)⟩
  let inc' : Inc Msg := { inc with pair := pair', agreed := agreed', own := inc.own ++ [x.ev] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  have hfl : inc.start = .fresh ∨ inc.start = .listen := inc_start_fresh_or_listen hrec_nm hproto
  obtain ⟨hfirst, hlink, hplink, hreop, _, hflat, hpw_sub, htag_sub, hok_sub⟩ := hrec_nm
  have htot : (subLog nm log).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have hrec_pre : ∀ k n, recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
    intro k n
    unfold recordAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      exact stateOf_snoc_listen_le init inc pair' agreed' x.ev hproto hent_ok hle (awaitsAt nm (log.take k))
    · simp [cs', hn]
  have hle_pre (k : Nat) : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
    rw [← htot]
    exact subLog_length_take_le nm log k
  have hts_pre (k n : Nat) : tsForNewAt cs (log.take k) n = tsForNewAt cs' (log.take k) n := by
    unfold tsForNewAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      let j := (subLog nm (log.take k)).length
      by_cases early : j < totalOwn init
      · rw [current_append_left init [inc] early, current_append_left init [inc'] early]
      · have later : totalOwn init ≤ j := by omega
        have enough : j - totalOwn init ≤ inc.own.length := by
          have bound := hle_pre k
          rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at bound
          dsimp only [j]
          omega
        rw [current_append_right init [inc] (by simp) later,
          current_append_right init [inc'] (by simp) later]
        simp [current, inc', List.take_append_of_le_length enough, timestampOfferNow]
    · simp [cs', hn]
  have hhard_pre (k n t : Nat) (passive : Bool)
      (old : HardIcmpCloseOk cs (log.take k) n t passive) :
      HardIcmpCloseOk cs' (log.take k) n t passive := by
    obtain ⟨tag, error, c, es, last, tagEq, readCurrent, tcp, quote, hard, code, inflight, opened, close⟩ := old
    refine ⟨tag, error, c, es, last, tagEq, ?_, tcp, quote, hard, code, inflight, opened, close⟩
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte]
      rw [hcs_nm] at readCurrent
      let j := (subLog nm (log.take k)).length
      by_cases early : j < totalOwn init
      · rw [current_append_left init [inc'] early]
        rwa [current_append_left init [inc] early] at readCurrent
      · have later : totalOwn init ≤ j := by omega
        rw [current_append_right init [inc] (by simp) later] at readCurrent
        simp only [current, Option.some.injEq, Prod.mk.injEq] at readCurrent
        obtain ⟨rfl, rfl⟩ := readCurrent
        rw [listen_proto_take_nil inc hproto] at inflight
        simp [IcmpError.seqInFlight, sndState, withPrefix, withPrefixAux, SndState.init] at inflight
    · simpa [cs', hn] using readCurrent
  have hEv_pre (k : Nat) {e : HostEv Msg} :
      EvOk cs (log.take k) e → EvOk cs' (log.take k) e :=
    evOk_congr_listen (fun n => (hrec_pre k n).symm) (hts_pre k) (hhard_pre k)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. RecReads
  · intro n hn
    rw [TcpLayerTopHandshakeHostSpecs.names_append] at hn
    by_cases hne : n = nm
    · subst n
      simp only [cs', ↓reduceIte]
      rw [subLog_snoc_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases init with
        | nil =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨inc', [], rfl, hst, hcr⟩
        | cons a ds =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨a, ds ++ [inc'], rfl, hst, hcr⟩
      · rw [List.map_append] at hlink ⊢
        exact linked_congr_last_listen none (init.map Inc.toConn) inc.toConn inc'.toConn rfl rfl hfl hlink
      · exact pairsLinked_congr_last_listen init inc inc' (hfl.symm) (by simp [inc']) hplink
      · exact incReopens_congr_last_listen init inc inc' hfl rfl hreop
      · intro c hc
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at hc
        simp only [List.getLast?_singleton, Option.some.injEq] at hc
        subst hc
        intro he; rw [hnot_ended'] at he; cases he
      · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton,
          inc', ← List.append_assoc]
        rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hflat
        rw [hflat]
      · simp only [List.map_append, List.map_singleton]
        rw [List.pairwise_append]
        refine ⟨hpw_sub, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        have htb' : tb = rx.t := by simpa [x, Ev.time, Entry.time, Event.time] using htb.symm
        subst htb'
        exact htime (.conn nm y) (mem_conn_of_mem_subLog hy) ta (by simpa [HostEv.time] using hta)
      · intro k y hk
        by_cases hlt : k < (subLog nm log).length
        · rw [List.getElem?_append_left hlt] at hk
          obtain ⟨c, hc, ht⟩ := htag_sub k y hk
          by_cases hki : k < totalOwn init
          · rw [incAt_append_left init [inc'] hki]
            rw [incAt_append_left init [inc] hki] at hc
            exact ⟨c, hc, ht⟩
          · have hge : totalOwn init ≤ k := by omega
            rw [incAt_append_right init [inc'] hge]
            rw [incAt_append_right init [inc] hge] at hc
            have hlt_own : k - totalOwn init < inc.own.length := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hlt; omega
            simp only [incAt, hlt_own, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            have hlt_own' : k - totalOwn init < inc'.own.length := by simp [inc']; omega
            refine ⟨inc', by simp [incAt, hlt_own'], ?_⟩
            -- `y` belongs to `inc.own`, so `y.pair = none`, `y.ev.addressed = false`, `y.ev.ends = none`,
            -- and `y.ev.openCall` is either `none` or `some (.openPassive _)` (independent of `pair`)!
            have hsub_tot : (subLog nm log).length - inc.own.length = totalOwn init := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
            have hy_drop : y ∈ (subLog nm log).drop ((subLog nm log).length - inc.own.length) := by
              rw [hsub_tot]
              have hk' : k - totalOwn init < ((subLog nm log).drop (totalOwn init)).length := by
                simp; omega
              have hget : ((subLog nm log).drop (totalOwn init))[k - totalOwn init]? = some y := by
                rw [List.getElem?_drop, Nat.add_sub_of_le hge]; exact hk
              exact List.mem_of_getElem? hget
            have hyp : y.pair = none := hpair_none y hy_drop
            have hy_ev_mem : y.ev ∈ inc.own := by
              have h1 : (subLog nm log).map Tagged.ev = (init.map fun c => c.own).flatten ++ inc.own := by
                simpa [List.map_append, List.flatten_append] using hflat
              have h2 : ((subLog nm log).map Tagged.ev)[k]? = some y.ev := by
                rw [List.getElem?_map, hk]; rfl
              rw [h1, List.getElem?_append_right (by simpa [totalOwn] using hge)] at h2
              exact List.mem_of_getElem? h2
            have hy_log : y.ev ∈ inc.log := List.mem_append_right _ hy_ev_mem
            obtain ⟨haddr_f, hends_n⟩ := hno_addr y.ev hy_ev_mem
            refine ⟨(fun q hq => by rw [hyp] at hq; cases hq),
              (fun ha => by rw [haddr_f] at ha; cases ha),
              (fun lp rp la he => by rw [hends_n] at he; cases he), ?_⟩
            have hop := ht.2.2.2
            cases hye : y.ev with
            | entry ent =>
              have hent_m : ent ∈ entries inc.log := by
                have hmem_lg : Ev.entry ent ∈ inc.log := by rwa [hye] at hy_log
                generalize hlg : inc.log = lg at hmem_lg
                clear *- hmem_lg
                induction lg with
                | nil => cases hmem_lg
                | cons a rest ih =>
                  rcases List.mem_cons.mp hmem_lg with rfl | hr
                  · simp [entries]
                  · cases a <;> simp [entries]
                    · exact Or.inr (ih hr)
                    · exact ih hr
                    · exact Or.inr (ih hr)
              have hok_e := hent_ok ent hent_m
              cases ent with
              | user t0 uc =>
                cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok_e
                all_goals (cases hyo : y.opens with
                  | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
                  | some op => cases op <;> (simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢; try exact hop))
              | refused t0 uc ec =>
                cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok_e
                all_goals (cases hyo : y.opens with
                  | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
                  | some op => cases op <;> (simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢; try exact hop))
              | _ => simp [ListenEntryOk, UserCall.isSetting] at hok_e
            | _ =>
              cases hyo : y.opens with
              | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
              | some op => cases op <;> simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
        · have heq : k = (subLog nm log).length := by
            have hlen := (List.getElem?_eq_some_iff.mp hk).1
            simp only [List.length_append, List.length_singleton] at hlen; omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hk
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          have hge : totalOwn init ≤ (subLog nm log).length := by
            rw [htot, totalOwn_append]; omega
          rw [incAt_append_right init [inc'] hge]
          have hsub_eq : (subLog nm log).length - totalOwn init = inc.own.length := by
            rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
          have hlt_own' : (subLog nm log).length - totalOwn init < inc'.own.length := by
            simp [inc', hsub_eq]
          exact ⟨inc', by simp [incAt, hlt_own'], htag⟩
      · intro c hc
        rcases List.mem_append.mp hc with hci | hcl
        · exact hok_sub c (List.mem_append_left _ hci)
        · rw [List.mem_singleton] at hcl; subst hcl; exact hok
    · simp only [cs', hne, ↓reduceIte]
      rw [subLog_snoc_ne (Ne.symm hne)]
      rcases List.mem_append.mp hn with hn_old | hn_new
      · exact hrecs n hn_old
      · simp only [names, List.mem_singleton] at hn_new
        exact False.elim (hne hn_new)
  -- 2. EvOk
  · intro i e hi
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hEv_pre i (hev_all i e hi)
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have old : EvOk cs (log.take log.length) (.conn nm x) := by
        simpa only [List.take_length, x] using hev
      simpa only [List.take_length, x] using hEv_pre log.length old
  -- 3. IncHostOpenOk
  · refine ⟨?_, ?_⟩
    · intro i n y hi hpass j hji y' hj
      by_cases hilt : i < log.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left (by omega)] at hj
        exact hopen_ok.1 i n y hi hpass j hji y' hj
      · have heq : i = log.length := by
          have hlen := (List.getElem?_eq_some_iff.mp hi).1
          simp only [List.length_append, List.length_singleton] at hlen; omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq,
          HostEv.conn.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rcases hpass with ⟨_, _, heq⟩; cases heq
    · intro i t0 l la hi
      have hilt : i < log.length := by
        by_contra hge
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen
        have heq : i = log.length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      obtain ⟨n, hn, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
      by_cases hne : n = nm
      · subst n
        simp only [cs', ↓reduceIte]
        have hle : (subLog nm (log.take i)).length ≤ totalOwn (init ++ [inc]) := by
          rw [← htot]; exact subLog_length_take_le nm log i
        rw [hcs_nm] at hcur
        by_cases hlt_init : (subLog nm (log.take i)).length < totalOwn init
        · rw [current_append_left init [inc] hlt_init] at hcur
          exact ⟨nm, hn, c, evs,
            by simp only [cs', ↓reduceIte]; rw [current_append_left init [inc'] hlt_init]; exact hcur,
            hend, hns, hnr, hdisj⟩
        · have hge_init : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
          have hkle : (subLog nm (log.take i)).length - totalOwn init ≤ inc.own.length := by
            rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hle; omega
          rw [current_append_right init [inc] (by simp) hge_init] at hcur
          simp only [current, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨rfl, rfl⟩ := hcur
          have hcur' : current (init ++ [inc']) (subLog nm (log.take i)).length =
              some (inc', inc.carried ++ inc.own.take ((subLog nm (log.take i)).length - totalOwn init)) := by
            rw [current_append_right init [inc'] (by simp) hge_init]
            simp [current, inc', List.take_append_of_le_length hkle]
          have hp0 : proj (entries (inc.carried ++ inc.own.take ((subLog nm (log.take i)).length - totalOwn init))) = [] := by
            have h1 : proj (entries inc.carried) = [] ∧ proj (entries inc.own) = [] := by
              unfold Conn.proto Conn.log at hproto
              rw [entries_append_ev, proj_append_entry, List.append_eq_nil_iff] at hproto
              exact hproto
            rw [entries_append_ev, proj_append_entry, h1.1, proj_entries_take_nil h1.2]
            rfl
          have hph0 : phase agreed' [] = .start := rfl
          have hph_old : phase inc.agreed [] = .start := rfl
          refine ⟨nm, hn, inc', _, by simp only [cs', ↓reduceIte]; exact hcur',
            hend, by rw [hp0, hph0]; decide, by rw [hp0, hph0]; decide, ?_⟩
          rw [hp0, hph_old] at hdisj
          rcases hdisj with h1 | h2
          · exact Or.inl (by rw [hp0, hph0]; exact h1)
          · exact absurd rfl h2.1
      · exact ⟨n, hn, c, evs, by simpa [cs', hne] using hcur, hend, hns, hnr, hdisj⟩
  -- 4. unique_tcb
  · intro i nm₁ nm₂ p hne hp1
    by_cases hle : i ≤ log.length
    · rw [List.take_append_of_le_length hle] at hp1 ⊢
      rw [hrec_pre i nm₁] at hp1
      rw [hrec_pre i nm₂]
      exact huniq_all i nm₁ nm₂ p hne hp1
    · have hge : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at hp1 ⊢
      have hrec_nm_new : (recordAt cs' (log ++ [.conn nm x]) nm).tcbs ⊆ [pair'] := by
        intro q hq
        unfold recordAt stateOf at hq
        simp only [cs', ↓reduceIte, subLog_snoc_eq, List.length_append, List.length_singleton] at hq
        have hlen' : (subLog nm log).length + 1 = totalOwn (init ++ [inc']) := by
          rw [htot, totalOwn_append, totalOwn_append, totalOwn_cons, totalOwn_cons, totalOwn_nil]
          simp [inc']; omega
        have hcur_end : current (init ++ [inc']) (totalOwn (init ++ [inc'])) = some (inc', inc'.log) := by
          rw [totalOwn_append, current_append_right init [inc'] (by simp) (Nat.le_add_right _ _)]
          simp [totalOwn, current, List.take_length, Conn.log]
        rw [hlen', hcur_end] at hq
        dsimp only at hq
        split at hq
        · cases hq
        · split at hq
          · split at hq
            · cases haw : awaitsAt nm (log ++ [.conn nm x]) <;> simp [haw] at hq
            · split at hq
              · simpa [inc'] using hq
              · simp at hq
          · simpa [inc'] using hq
      by_cases h1 : nm₁ = nm
      · subst nm₁
        have hne2 : nm₂ ≠ nm := Ne.symm hne
        have hp_eq : p = pair' := List.mem_singleton.mp (hrec_nm_new hp1)
        subst hp_eq
        have hr2 : recordAt cs' (log ++ [.conn nm x]) nm₂ = recordAt cs log nm₂ := by
          simp [recordAt, cs', hne2, subLog_snoc_ne (Ne.symm hne2), awaitsAt_snoc_ne (Ne.symm hne2)]
        rw [hr2]
        exact huniq_tcb nm₂ hne2
      · by_cases h2 : nm₂ = nm
        · subst nm₂
          have hr1 : recordAt cs' (log ++ [.conn nm x]) nm₁ = recordAt cs log nm₁ := by
            simp [recordAt, cs', h1, subLog_snoc_ne (Ne.symm h1), awaitsAt_snoc_ne (Ne.symm h1)]
          rw [hr1] at hp1
          intro hp2
          have hp_eq : p = pair' := List.mem_singleton.mp (hrec_nm_new hp2)
          subst hp_eq
          exact huniq_tcb nm₁ h1 hp1
        · have hr1 : recordAt cs' (log ++ [.conn nm x]) nm₁ = recordAt cs log nm₁ := by
            simp [recordAt, cs', h1, subLog_snoc_ne (Ne.symm h1), awaitsAt_snoc_ne (Ne.symm h1)]
          have hr2 : recordAt cs' (log ++ [.conn nm x]) nm₂ = recordAt cs log nm₂ := by
            simp [recordAt, cs', h2, subLog_snoc_ne (Ne.symm h2), awaitsAt_snoc_ne (Ne.symm h2)]
          rw [hr1] at hp1; rw [hr2]
          have := huniq_all log.length nm₁ nm₂ p hne
          simpa using this (by simpa using hp1)
  -- 5. active open collision freedom
  · intro i n y t0 l b r p hi hy hp nm' hne
    by_cases hlt : i < log.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hp ⊢
      rw [hrec_pre i nm']
      have hp' : y.pair = some p ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
        rcases hp with hx | ⟨c, hc, hcp⟩
        · exact Or.inl hx
        · right
          by_cases hn : n = nm
          · subst n
            simp only [cs', ↓reduceIte] at hc
            rw [hcs_nm]
            have hlt_sub : (subLog nm (log.take i)).length < (subLog nm log).length := by
              have hsp : log = log.take i ++ log.drop i := (List.take_append_drop i log).symm
              have hy_in_drop : HostEv.conn nm y ∈ log.drop i := by
                have hget : (log.drop i)[0]? = some (.conn nm y) := by rw [List.getElem?_drop, Nat.add_zero]; exact hi
                exact List.mem_of_getElem? hget
              have hpos : 0 < (subLog nm (log.drop i)).length :=
                List.length_pos_of_mem (mem_subLog_of_mem_conn hy_in_drop)
              have heql : (subLog nm log).length = (subLog nm (log.take i)).length + (subLog nm (log.drop i)).length := by
                conv_lhs => rw [hsp, TcpLayerTopHandshakeHostSpecs.subLog_append, List.length_append]
              omega
            by_cases hki : (subLog nm (log.take i)).length < totalOwn init
            · rw [incAt_append_left init [inc'] hki] at hc
              rw [incAt_append_left init [inc] hki]
              exact ⟨c, hc, hcp⟩
            · -- Impossible: `y.ev = .entry (.user t0 (.openActive l b r))` cannot lie in `inc.own`!
              exfalso
              have hge : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
              have hy_get : (subLog nm log)[(subLog nm (log.take i)).length]? = some y := by
                have hsp : log = log.take i ++ (.conn nm y :: log.drop (i + 1)) := by
                  have h1 : log = log.take i ++ log.drop i := (List.take_append_drop i log).symm
                  have h2 : log.drop i = .conn nm y :: log.drop (i + 1) := by
                    have hdi := List.getElem?_eq_some_iff.mp hi
                    rw [List.drop_eq_getElem_cons hdi.1]
                    congr 1
                    exact Option.some.inj (by rw [← List.getElem?_eq_getElem hdi.1]; exact hi)
                  rwa [h2] at h1
                conv_lhs => arg 1; rw [hsp, TcpLayerTopHandshakeHostSpecs.subLog_append]
                simp [subLog]
              have hy_ev_mem : y.ev ∈ inc.own := by
                have h1 : (subLog nm log).map Tagged.ev = (init.map fun c => c.own).flatten ++ inc.own := by
                  simpa [List.map_append, List.flatten_append] using hflat
                have h2 : ((subLog nm log).map Tagged.ev)[(subLog nm (log.take i)).length]? = some y.ev := by
                  rw [List.getElem?_map, hy_get]; rfl
                rw [h1, List.getElem?_append_right (by simpa [totalOwn] using hge)] at h2
                exact List.mem_of_getElem? h2
              have hy_log : y.ev ∈ inc.log := List.mem_append_right _ hy_ev_mem
              have hent_m : Entry.user t0 (.openActive l b r) ∈ entries inc.log := by
                have hmem_lg : Ev.entry (Entry.user t0 (.openActive l b r)) ∈ inc.log := by rwa [hy] at hy_log
                generalize hlg : inc.log = lg at hmem_lg
                clear *- hmem_lg
                induction lg with
                | nil => cases hmem_lg
                | cons a rest ih =>
                  rcases List.mem_cons.mp hmem_lg with rfl | hr
                  · simp [entries]
                  · cases a <;> simp [entries]
                    · exact Or.inr (ih hr)
                    · exact ih hr
                    · exact ih hr
              have hbad := hent_ok _ hent_m
              simp [ListenEntryOk, UserCall.isSetting] at hbad
          · simp only [cs', hn, ↓reduceIte] at hc
            exact ⟨c, hc, hcp⟩
      exact hact_all i n y t0 l b r p hi hy hp' nm' hne
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, HostEv.conn.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      simp [x] at hy
  -- A received segment cannot introduce a new listening bound.
  · intro i n₁ n₂ aw₁ aw₂ different first second
    by_cases oldPrefix : i ≤ log.length
    · rw [List.take_append_of_le_length oldPrefix, hrec_pre i n₁] at first
      rw [List.take_append_of_le_length oldPrefix, hrec_pre i n₂] at second
      exact hlisten_all i n₁ n₂ aw₁ aw₂ different first second
    · have after : (log ++ [HostEv.conn nm x]).length ≤ i := by simp; omega
      rw [List.take_of_length_le after] at first second
      have existing : ∀ n aw, aw ∈ (recordAt cs' (log ++ [.conn nm x]) n).listening →
          aw ∈ (recordAt cs log n).listening := by
        intro n aw member
        by_cases sameName : n = nm
        · subst n
          have awaits : awaitsAt nm (log ++ [.conn nm x]) = awaitsAt nm log :=
            awaitsAt_snoc_non_open nm log x rfl
          have length' : (subLog nm log).length + 1 = totalOwn (init ++ [inc']) := by
            rw [htot, totalOwn_append, totalOwn_append, totalOwn_cons, totalOwn_cons, totalOwn_nil]
            simp [inc']; omega
          have atEnd (last : Inc Msg) :
              current (init ++ [last]) (totalOwn (init ++ [last])) = some (last, last.log) := by
            rw [totalOwn_append, current_append_right init [last] (by simp) (Nat.le_add_right _ _)]
            simp [totalOwn, current, List.take_length, Conn.log]
          have passive : listens inc'.log = listens inc.log := by
            have logs : inc'.log = inc.log ++ [x.ev] := by
              simp [inc', Conn.log, List.append_assoc]
            rw [logs, listens, listens, entries_append_ev]
            change (lastCall (entries inc.log ++ [.received rx more]) _ == _) = _
            unfold lastCall
            rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.filterMap_cons]
          have suffixSize : (subLog nm (log ++ [.conn nm x])).length =
              totalOwn (init ++ [inc']) := by
            simpa only [subLog_snoc_eq, List.length_append, List.length_singleton] using length'
          simp only [recordAt, cs', ite_eq_left rfl] at member
          change aw ∈ (stateOf (cs nm) (subLog nm log).length (awaitsAt nm log)).listening
          rw [suffixSize, awaits] at member
          rw [hcs_nm, htot]
          unfold stateOf at member ⊢
          rw [atEnd] at member ⊢
          have protocol : proj (entries inc.log) = [] := hproto
          simp only [protocol, show ended [] = false from rfl,
            show phase inc.agreed [] = .start from rfl, BEq.rfl, ↓reduceIte]
          have notEnded : ended (proj (entries inc'.log)) = false := hnot_ended'
          simp only [notEnded, Bool.false_eq_true, ↓reduceIte, passive] at member
          split at member
          · by_cases listening : listens inc.log = true
            · simpa only [listening, Bool.false_eq_true, ↓reduceIte] using member
            · cases active : activeOpen inc'.log <;> simp [listening, active] at member
          · cases member
        · simpa [recordAt, cs', sameName, subLog_snoc_ne (Ne.symm sameName),
            awaitsAt_snoc_ne (Ne.symm sameName)] using member
      apply hlisten_all log.length n₁ n₂ aw₁ aw₂ different
      · simpa using existing n₁ aw₁ first
      · simpa using existing n₂ aw₂ second
  -- Deterministic return to listen
  · have blocked_old : ∀ n k, 1 ≤ k → k ≤ (subLog n log).length →
        ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [HostEv.conn nm x]) k) = some aw ∧
          otherListenerAt cs' (hostPrefixAt n (log ++ [HostEv.conn nm x]) k) n aw) ↔
         (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
          otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
      intro n k positive bounded
      rw [hostPrefixAt_append_left n log [HostEv.conn nm x] k positive bounded]
      obtain ⟨m, _, historyPrefix⟩ := hostPrefixAt_eq_take n log k
      rw [historyPrefix]
      constructor
      · rintro ⟨aw, awaited, other, named, different, otherAw, member, overlap⟩
        exact ⟨aw, awaited, other, named, different, otherAw,
          by rwa [← hrec_pre m other], overlap⟩
      · rintro ⟨aw, awaited, other, named, different, otherAw, member, overlap⟩
        exact ⟨aw, awaited, other, named, different, otherAw,
          by rwa [hrec_pre m other], overlap⟩
    change ToListenOk (log ++ [HostEv.conn nm x]) cs'
    intro n named idx current member ended next
    change (cs' n)[idx]? = some current at member
    have oldNamed : n ∈ names log := by
      rw [TcpLayerTopHandshakeHostSpecs.names_append] at named
      rcases List.mem_append.mp named with original | appended
      · exact original
      · have same : n = nm := by simpa [names] using appended
        exact same.symm ▸ hmem
    have oldReads := hrecs n oldNamed
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte] at member ⊢
      by_cases previous : idx < init.length
      · have oldMember : (init ++ [inc])[idx]? = some current := by
          rw [List.getElem?_append_left previous]
          rwa [List.getElem?_append_left previous] at member
        have takeSame : (init ++ [inc']).take (idx + 1) =
            (init ++ [inc]).take (idx + 1) := by
          rw [List.take_append_of_le_length (by omega),
            List.take_append_of_le_length (by omega)]
        obtain ⟨positive, bounded⟩ := toListen_k_bounds (subLog nm log) (init ++ [inc])
          idx current hfirst hlink hflat oldMember ended
        have blocked := blocked_old nm _ positive bounded
        have original := hto_listen nm hmem idx current
          (by rw [hcs_nm]; exact oldMember) ended next
        rw [hcs_nm] at original
        rw [takeSame]
        dsimp only at original ⊢
        by_cases successor : idx + 1 < init.length
        · rw [List.getElem?_append_left successor] at original ⊢
          cases following : init[idx + 1]? with
          | none => rw [following] at original; exact blocked.mpr original
          | some followingInc =>
            rw [following] at original
            exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
        · have boundary : idx + 1 = init.length := by omega
          have oldLast : (init ++ [inc])[idx + 1]? = some inc := by
            rw [boundary, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          have newLast : (init ++ [inc'])[idx + 1]? = some inc' := by
            rw [boundary, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          rw [oldLast] at original
          rw [newLast]
          exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
      · have boundary : idx = init.length := by
          have shorter := (List.getElem?_eq_some_iff.mp member).1
          simp only [List.length_append, List.length_singleton] at shorter
          omega
        subst idx
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at member
        simp only [List.getElem?_cons_zero, Option.some.injEq] at member
        subst current
        exact Bool.noConfusion (hnot_ended'.symm.trans ended)
    · have sameRows : cs' n = cs n := by simp [cs', same]
      rw [sameRows] at member ⊢
      obtain ⟨positive, bounded⟩ := toListen_k_bounds (subLog n log) (cs n) idx current
        oldReads.1 oldReads.2.1 oldReads.2.2.2.2.2.1 member ended
      have blocked := blocked_old n _ positive bounded
      have original := hto_listen n oldNamed idx current member ended next
      dsimp only at original ⊢
      cases following : (cs n)[idx + 1]? with
      | none => rw [following] at original; exact blocked.mpr original
      | some followingInc =>
        rw [following] at original
        exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
  -- Pairwise timestamps
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    have htb' : tb = rx.t := by simpa [HostEv.time, x, Ev.time, Entry.time, Event.time] using htb.symm
    subst htb'
    exact htime a ha ta hta

/-! ## Pure `TcpProtoSpec` lemmas for `Listen + SYN` (`EndpointTraceUntimed`, `NoPending`, `receiveState`) -/

theorem sendMss_of_decode (v : IpVersion) (seg : Segment) (mss : Option U16)
    (hsyn : seg.isSyn = true)
    (hoc : OptionChoice seg.mssValues (mss.map (·.val))) :
    SendMss v seg (match mss with | none => defaultSendMss v | some m => m.val) := by
  refine ⟨hsyn, ?_⟩
  cases mss with
  | none =>
    dsimp only at hoc ⊢
    cases hvs : seg.mssValues with
    | nil => rfl
    | cons a rest => rw [hvs] at hoc; simp [OptionChoice] at hoc
  | some m =>
    dsimp only at hoc ⊢
    cases hvs : seg.mssValues with
    | nil => rw [hvs] at hoc; simp [OptionChoice] at hoc
    | cons a rest => rw [hvs] at hoc; simpa [OptionChoice] using hoc

theorem optionChoice_tsVal_of_decode (seg : Segment)
    (ts : Option fictionet_proto_tcp.segment.Timestamps)
    (hoc : OptionChoice seg.tsValues (ts.map fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val))) :
    OptionChoice (seg.tsValues.map Prod.fst) (ts.map fun t => UInt32.ofNat t.value.val) := by
  cases ts with
  | none =>
    cases hvs : seg.tsValues with
    | nil => simp [OptionChoice]
    | cons a rest => rw [hvs] at hoc; simp [OptionChoice] at hoc
  | some t =>
    cases hvs : seg.tsValues with
    | nil => rw [hvs] at hoc; simp [OptionChoice] at hoc
    | cons a rest =>
      rw [hvs] at hoc
      simp only [OptionChoice, Option.map_some, List.map_cons] at hoc ⊢
      exact List.mem_map.mpr ⟨(UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val), hoc, rfl⟩

theorem receiveState_listen_syn (a : Agreed) (rx : Rx)
    (hact : rx.d.action = .process) (hver : rx.d.verdict = .accept) (hq : rx.d.queued = [])
    (hsyn : rx.seg.header.flags.syn = true) (_hrst : rx.seg.header.flags.rst = false)
    (_hack : rx.seg.header.flags.ack = false) (hlen : rx.seg.data.length < 65536) :
    receiveState a [.received rx] =
      some { next := rx.seg.header.seq + 1, queued := [], fin := none, finDone := false } := by
  have htaken : rx.taken = true := by simp [Rx.taken, hact, hver]
  have hest : established a [.received rx] = false := by
    simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
  have hlt_f : ∀ (len : Nat), len < 65536 →
      lt32 (rx.seg.header.seq + UInt32.ofNat (len + 1)) (rx.seg.header.seq + 1) = false := by
    intro len hlt
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32
    have hdiff : (rx.seg.header.seq + 1) - (rx.seg.header.seq + UInt32.ofNat (len + 1)) =
        0 - UInt32.ofNat len := by
      apply UInt32.toNat.inj
      simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat]
      have hs := rx.seg.header.seq.toNat_lt
      have hu : UInt32.size = 4294967296 := rfl
      have hl1 : (UInt32.ofNat (len + 1)).toNat = len + 1 := UInt32.toNat_ofNat_of_lt' (by omega)
      have hl0 : (UInt32.ofNat len).toNat = len := UInt32.toNat_ofNat_of_lt' (by omega)
      rw [hl1, hl0]
      omega
    rw [hdiff]
    cases len with
    | zero => decide
    | succ k =>
      have hsub : ((0 : UInt32) - UInt32.ofNat (k + 1)).toNat = 4294967296 - (k + 1) := by
        rw [UInt32.toNat_sub]
        have hu : UInt32.size = 4294967296 := rfl
        have h0 : (0 : UInt32).toNat = 0 := rfl
        have hk : (UInt32.ofNat (k + 1)).toNat = k + 1 := UInt32.toNat_ofNat_of_lt' (by omega)
        rw [h0, hk]; omega
      rw [hsub]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
  have hfin_done :
      (if rx.seg.header.flags.fin &&
          (receivePositions a [] rx).contains (rx.seg.header.seq + UInt32.ofNat (rx.seg.segLen - 1))
       then some (rx.seg.header.seq + UInt32.ofNat (rx.seg.segLen - 1))
       else none).any (fun f => lt32 f (rx.seg.header.seq + 1)) = false := by
    cases hf : rx.seg.header.flags.fin with
    | false => simp
    | true =>
      have hseglen : rx.seg.segLen - 1 = rx.seg.data.length + 1 := by
        unfold Segment.segLen; simp [hsyn, hf]
      split
      · simp only [Option.any_some, hseglen]
        exact hlt_f rx.seg.data.length hlen
      · rfl
  unfold receiveState withPrefix
  simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, receiveStep, receiveArrival, htaken,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_none, List.nil_append, hest,
    show (ourFinSeq ([] : List Event)).isSome = false from rfl, Bool.and_false, Bool.or_false, Option.map_some, hq]
  rw [hfin_done]
  simp

theorem needsAck_listen_syn (a : Agreed) (rx : Rx)
    (hact : rx.d.action = .process) (hver : rx.d.verdict = .accept) :
    needsAck a [] rx = false := by
  have htaken : rx.taken = true := by simp [Rx.taken, hact, hver]
  have hest : established a [.received rx] = false := by
    simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
  have hlt_self : lt32 (rx.seg.header.seq + 1) (rx.seg.header.seq + 1) = false := by
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32
    simp
  unfold needsAck
  have hrs : receiveState a [] = none := rfl
  rw [hrs]
  simp only [htaken, Bool.true_and, receiveArrival, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.getD_none, List.nil_append, hest, show (ourFinSeq ([] : List Event)).isSome = false from rfl, Bool.and_false, Bool.or_false, Option.map_none, hlt_self]

theorem validTraceUntimed_listen_syn
    (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) (rx : Rx)
    (hact : rx.d.action = .process) (hq : rx.d.queued = [])
    (hver : rx.d.verdict = .accept) (hinv : rx.d.invalidate = false)
    (hiw : rx.d.inWindow = true) (hrtt : rx.d.rttSampleTicks = none)
    (hre : rx.d.rstEcho = none) (hce : rx.d.ceHonored = false)
    (hsyn : rx.seg.header.flags.syn = true) (hrst : rx.seg.header.flags.rst = false)
    (hack : rx.seg.header.flags.ack = false)
    (hrec : Received net rx.bytes (.accept rx.seg))
    (hdisc : discardsSyn rx.arrival = false)
    (hloc_grp : net.localGroup = false)
    (hmss : SendMss net.version rx.seg a.sendMss)
    (hts_opt : OptionChoice (rx.seg.tsValues.map Prod.fst) rx.d.tsVal) :
    ValidTraceUntimed (tcpLocalConfigOf receiveBytes) key net 0 a [.received rx] := by
  have hmax : (tcpLocalConfigOf receiveBytes key).mmsR ≤ maxSegmentLen net := by
    cases net <;> simp [tcpLocalConfigOf, maxSegmentLen]
  have hip : fixedHeaderLen ≤ ((tcpLocalConfigOf receiveBytes key).pathVersion net.version).initialPathLimit ∧
      ((tcpLocalConfigOf receiveBytes key).pathVersion net.version).initialPathLimit ≤ maxSegmentLen net := by
    cases net <;> simp [tcpLocalConfigOf, LocalConfig.pathVersion, Network.version,
      LocalConfig.initialPathLimit, fixedHeaderLen, maxSegmentLen]
  refine ⟨?_, ?_, hmax, ?_, hip.1, hip.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy; simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hx hy
    rw [hx, hy]
  · simp [tcpLocalConfigOf, fixedHeaderLen]
  · intro cap h; simp [tcpLocalConfigOf] at h
  · simp [TimesOk]
  · intro _ h; simp [txs, Event.tx?] at h
  · intro h; simp [ourSyns, txs, Event.tx?] at h
  · refine ⟨fun n => ?_, fun pe hpe => ?_⟩
    · cases n <;> simp [acksSpent, withPrefix, withPrefixAux, rxs, Event.rx?]
    · rcases pe with ⟨p, e⟩
      simp only [withPrefix, withPrefixAux, List.mem_singleton, Prod.mk.injEq] at hpe
      rcases hpe with ⟨rfl, rfl⟩; trivial
  · intro pe hpe
    rcases pe with ⟨p, e⟩
    simp only [withPrefix, withPrefixAux, List.mem_singleton, Prod.mk.injEq] at hpe
    rcases hpe with ⟨rfl, rfl⟩
    refine ⟨?_, rfl,
      fun h => by simp [awaitingRstClose, lastRxTx] at h,
      fun h => by simp [pendingAbort, withPrefix, withPrefixAux] at h,
      fun h => by simp [lastAck, ourFinSeq, peerFinSeq, receiveState, withPrefix, withPrefixAux, rxs, txs] at h,
      fun h => by simp [timeWait, ourFinSeq, peerFinSeq, receiveState, withPrefix, withPrefixAux, rxs, txs] at h, ?_⟩
    · refine ⟨fun ps hps => ?_, fun hhs => by simp [handshakeSeen, ourSyns, txs, Event.tx?] at hhs⟩
      have hps_eq : ps = rx := by
        simp [peerSyn, rxs, Event.rx?, Rx.taken, hact, hver, Segment.isSyn, hsyn, hrst] at hps
        exact hps.symm
      subst hps_eq; exact hmss
    · refine ⟨hrec, (by simp [hrst, hre]), ?_, ?_, ?_, ?_, ?_, ?_,
        (fun h => by rw [hce] at h; cases h),
        (fun _ => by simp [hiw, Segment.isSyn, hsyn, hrst]),
        (fun h => by simp [synced, phase, established, handshakeSeen, peerSyn, ourSyns, rxs, txs] at h)⟩
      · have hih : isHandshakeSyn [] rx = true := by
          simp [isHandshakeSyn, peerSyns, rxs, withPrefix, withPrefixAux, Segment.isInitialSyn,
            hsyn, hack, hrst, hact]
        simp [hih, hts_opt]
      · left
        simp [rxEffect, peerSyn, rxs, Segment.isSyn, hsyn, hrst, hact, hver]
      · simp [InvalidateOk, tsState, withPrefix, withPrefixAux, hinv]
      · unfold ReceiveQueueOk; split <;> simp [hq]
      · simp [RttmOk, hrtt]
      · have hnd : (discardsSyn rx.arrival || (rx.seg.header.flags.syn && net.localGroup)) = false := by
          simp [hdisc, hloc_grp]
        rw [hnd]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold ActionOk
        have hph : phase a [] = .start := rfl
        have hts : tsOkNow a [] = false := by simp [tsOkNow, handshakeSeen, peerSyn, rxs]
        have hre_t : rstEchoAccepted (tcpLocalConfigOf receiveBytes key) a [] rx = true := by
          simp [rstEchoAccepted, hph, hts, ourSyns, txs]
        rw [hre_t]
        simp [hph, hrst, hack, hsyn, hact, Segment.isInitialSyn]

private theorem mem_prefixes_snoc {α : Type} {xs : List α} {x : α} {pe : List α × α}
    (h : pe ∈ prefixes (xs ++ [x])) :
    pe ∈ prefixes xs ∨ pe = (xs, x) := by
  have hp : prefixes (xs ++ [x]) = prefixes xs ++ [(xs, x)] := by
    have h1 := TcpLayerTopHandshakeUserTrace.prefixes_snoc xs x
    exact h1
  rw [hp, List.mem_append, List.mem_singleton] at h
  exact h

private theorem prefixes_take_sub {α : Type} {xs : List α} {p : List α} {e : α}
    (h : (p, e) ∈ prefixes xs) :
    ∃ k < xs.length, p = xs.take k ∧ xs[k]? = some e := by
  have haux : ∀ (acc rest : List α), (p, e) ∈ prefixesAux acc rest →
      ∃ k < rest.length, p = acc ++ rest.take k ∧ rest[k]? = some e := by
    intro acc rest
    induction rest generalizing acc with
    | nil => simp [prefixesAux]
    | cons a rs ih =>
      simp only [prefixesAux, List.mem_cons]
      rintro (heq | hr)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨0, by simp, by simp, rfl⟩
      · obtain ⟨k, hk, hp, hget⟩ := ih (acc ++ [a]) hr
        exact ⟨k + 1, by simp; omega, by simpa [List.append_assoc] using hp, by simpa using hget⟩
  obtain ⟨k, hk, hp, hget⟩ := haux [] xs h
  exact ⟨k, hk, by simpa using hp, hget⟩

private theorem recoveryRoundOk_of_noSend {M : Type} (a : Agreed) (tr : List (Entry M))
    (rto : RtoProfile) (noSend : ∀ (i : Nat) (x : Tx) (m : SendMore), tr[i]? ≠ some (Entry.sent x m)) :
    RecoveryRoundOk a tr rto := by
  apply List.all_eq_true.mpr
  intro i _
  unfold recoveryRoundBound
  cases present : tr[i]? with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    exact (noSend _ _ _ present).elim

/-- A checked listener prefix can be interpreted with a different local
configuration, network and agreement when its empty protocol trace is
valid there and the endpoint timestamp policy still matches. -/
theorem endpointTraceUntimed_and_noPending_of_listen_prefix
    {OldSecret Secret M : Type}
    (oldCfgOf : OldSecret → LocalConfig) (oldSecret : OldSecret)
    (cfgOf : Secret → LocalConfig) (secret : Secret)
    (oldNet net : TcpProtoSpec.Network) (oldAgreed a : Agreed)
    (cfg : EndpointConfig) (bound : conn.Bound) (tr : List (Entry M))
    (checked : EndpointTraceUntimed oldCfgOf oldSecret oldNet 0 cfg oldAgreed tr false)
    (emptyProto : proj tr = [])
    (clean : ∀ e ∈ tr, ListenEntryOk bound e)
    (valid : ValidTraceUntimed cfgOf secret net 0 a [])
    (timestamps : (cfgOf secret).timestampsForNew = cfg.timestampsForNew)
    (localBound : ∀ address, boundToAddr bound = some address → net.localAddress = address) :
    EndpointTraceUntimed cfgOf secret net 0 cfg a tr false ∧
    NoPendingEndpointObligations cfg a tr false := by
  have allowedAt : ∀ (i : Nat) (e : Entry M), tr[i]? = some e → ListenEntryOk bound e :=
    fun _ e present => clean e (List.mem_of_getElem? present)
  have allowedPrefix : ∀ pe ∈ prefixes tr, ListenEntryOk bound pe.2 := by
    intro pe member
    obtain ⟨_, _, _, present⟩ := prefixes_take_sub member
    exact allowedAt _ _ present
  have emptyPrefix : ∀ pe ∈ prefixes tr, proj pe.1 = [] := by
    intro pe member
    obtain ⟨k, _, prefixEq, _⟩ := prefixes_take_sub member
    rw [prefixEq]
    exact proj_take_nil emptyProto k
  have readPrefix : ∀ pe ∈ prefixes tr, receivedStream pe.1 = [] := by
    intro pe member
    obtain ⟨_, _, prefixEq, _⟩ := prefixes_take_sub member
    apply receivedStream_nil_of_listenClean
    rw [prefixEq]
    exact fun e present => clean e (List.mem_of_mem_take present)
  have noReceived : ∀ (i : Nat) (x : Rx) (m : RecvMore),
      tr[i]? ≠ some (Entry.received x m : Entry M) := by
    intro i x m present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noSent : ∀ (i : Nat) (x : Tx) (m : SendMore),
      tr[i]? ≠ some (Entry.sent x m : Entry M) := by
    intro i x m present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noRtt : ∀ (i : Nat) t r, tr[i]? ≠ some (Entry.rtt t r : Entry M) := by
    intro i t r present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noTimer : ∀ (i : Nat) t, tr[i]? ≠ some (Entry.timerExpired t : Entry M) := by
    intro i t present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noWire : ∀ (i : Nat) w, tr[i]? ≠ some (Entry.wire w : Entry M) := by
    intro i w present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noReport : ∀ (i : Nat) t r, tr[i]? ≠ some (Entry.report t r : Entry M) := by
    intro i t r present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noIcmp : ∀ (i : Nat) t problem, tr[i]? ≠ some (Entry.icmp t problem : Entry M) := by
    intro i t problem present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noLoss : ∀ (i : Nat) t y, tr[i]? ≠ some (Entry.lossDetected t y : Entry M) := by
    intro i t y present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noCongestion : ∀ (i : Nat) t c, tr[i]? ≠ some (Entry.congestion t c : Entry M) := by
    intro i t c present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noClose : ∀ (i : Nat) t, tr[i]? ≠ some (Entry.user t .close : Entry M) := by
    intro i t present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have noRefusedActive : ∀ (i : Nat) t l b r why,
      tr[i]? ≠ some (Entry.refused t (.openActive l b r) why : Entry M) := by
    intro i t l b r why present
    have bad := allowedAt i _ present
    simp [ListenEntryOk, UserCall.isSetting] at bad
  have oldCalls := checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have oldRefusals := checked.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  constructor
  · refine ⟨checked.1, checked.2.1, checked.2.2.1, timestamps,
      by rw [emptyProto]; exact valid,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · intro i j t _ present; exact absurd present (noTimer i t)
    · intro i t r present; exact absurd present (noRtt i t r)
    · intro i j s n x m _ _ present; exact absurd present (noSent i s n)
    · intro i j x m z n y _ present; exact absurd present (noSent i x m)
    · exact ⟨fun i s n present => absurd present (noSent i s n),
        fun i t present => absurd present (noTimer i t)⟩
    · intro i t c _ present; exact absurd present (noWire i (.closed t c))
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · refine ⟨?_, fun i t present => absurd present (noTimer i t),
        fun i x m _ _ _ _ _ _ j s n _ present => absurd present (noSent j s n),
        fun i t n present => absurd present (noWire i (.pathMtuReduced t n))⟩
      rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · intro i j s n x m _ present; exact absurd present (noSent i s n)
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · exact ⟨fun i x m present => absurd present (noReceived i x m),
        fun i x m present => absurd present (noReceived i x m)⟩
    · intro i x m pc present; exact absurd present (noReceived i x m)
    · exact ⟨fun i t c pc present => absurd present (noCongestion i t c),
        fun i t present => absurd present (noTimer i t),
        fun i x m pc present => absurd present (noReceived i x m),
        fun i t present => absurd present (noWire i (.cwndReduced t))⟩
    · intro i _
      exact ⟨fun x m present => absurd present (noReceived i x m),
        fun t c present => absurd present (noWire i (.closed t c))⟩
    · intro i x m present; exact absurd present (noReceived i x m)
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · intro i x m present; exact absurd present (noSent i x m)
    · intro pe member
      have previous := oldCalls pe member
      have allowed := allowedPrefix pe member
      have empty := emptyPrefix pe member
      have live : connectionLive a pe.1 false = connectionLive oldAgreed pe.1 false := by
        simp [connectionLive, empty]
      cases entryEq : pe.2 with
      | user t call =>
        rw [entryEq] at previous allowed
        dsimp only at previous ⊢
        rw [live]
        simp only [empty, peerFinSeq, receiveState, withPrefix, withPrefixAux] at previous ⊢
        cases call <;> simp [ListenEntryOk, UserCall.isSetting] at allowed <;> exact previous
      | _ => trivial
    · refine ⟨?_, fun i t c why present l b r callEq =>
        absurd (callEq ▸ present) (noRefusedActive i t l b r why)⟩
      intro i t call present
      have allowed := allowedAt i _ present
      refine ⟨?_, ?_, ?_⟩
      · intro address addressEq
        rcases addressEq with ⟨_, _, activeEq⟩ | passiveEq
        · rw [activeEq] at allowed; simp [ListenEntryOk, UserCall.isSetting] at allowed
        · rw [passiveEq] at allowed
          simp only [ListenEntryOk, UserCall.isSetting] at allowed
          refine ⟨localBound address allowed.symm, ?_, ?_⟩
          · intro x m member
            have bad := clean _ member
            simp [ListenEntryOk, UserCall.isSetting] at bad
          · intro x m member
            have bad := clean _ member
            simp [ListenEntryOk, UserCall.isSetting] at bad
      · intro b r activeEq; rw [activeEq] at allowed; simp [ListenEntryOk, UserCall.isSetting] at allowed
      · intro address b r activeEq; rw [activeEq] at allowed; simp [ListenEntryOk, UserCall.isSetting] at allowed
    · rintro _ ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · exact ⟨⟨fun i t c present => absurd present (noReport i t (.icmp false 4 c)),
        fun i t problem present => absurd present (noIcmp i t problem)⟩,
        fun i t problem present => absurd present (noIcmp i t problem)⟩
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · exact ⟨fun i t y present => absurd present (noLoss i t y),
        recoveryRoundOk_of_noSend a tr cfg.rto noSent,
        fun i x m present => absurd present (noReceived i x m),
        fun i x m present => absurd present (noReceived i x m),
        fun i j s n x m _ _ i' _ _ present => absurd present (noSent i' s n),
        fun i t y present => absurd present (noLoss i t y),
        fun i s n e r present => absurd present (noSent i s n)⟩
    · intro i j x m _ present; exact absurd present (noSent j x m)
    · intro x m member
      have bad := clean _ member
      simp [ListenEntryOk, UserCall.isSetting] at bad
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e with
      | user _ call => cases call <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
      | _ => simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · intro pe member abort
      obtain ⟨e, inPrefix, calledAbort⟩ := List.any_eq_true.mp abort
      obtain ⟨_, _, prefixEq, _⟩ := prefixes_take_sub member
      rw [prefixEq] at inPrefix
      have allowed := clean e (List.mem_of_mem_take inPrefix)
      cases e with
      | user _ call => cases call <;> simp [Entry.abortCall, ListenEntryOk, UserCall.isSetting] at calledAbort allowed
      | _ => simp [Entry.abortCall, ListenEntryOk, UserCall.isSetting] at calledAbort allowed
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      have unread := readPrefix (p, e) member
      cases e with
      | user _ call =>
        cases call with
        | receive data =>
          cases data with
          | nil => simp [unread]
          | cons _ _ => simp [ListenEntryOk, UserCall.isSetting] at allowed
        | _ => trivial
      | _ => trivial
    · intro i t present; exact absurd present (noWire i (.closed t .abort))
    · intro pe member
      have previous := oldRefusals pe member
      have allowed := allowedPrefix pe member
      have empty := emptyPrefix pe member
      have live : connectionLive a pe.1 false = connectionLive oldAgreed pe.1 false := by
        simp [connectionLive, empty]
      cases entryEq : pe.2 with
      | refused t call reason =>
        rw [entryEq] at previous allowed
        dsimp only at previous ⊢
        rw [live]
        rw [empty] at previous ⊢
        cases reason <;> cases call <;> simp [ListenEntryOk, UserCall.isSetting] at allowed <;>
          (simp [peerFinSeq, receiveState, rcvdData, withPrefix, withPrefixAux] at previous ⊢;
            try exact previous)
      | _ => trivial
    · exact ⟨fun i t present => absurd present (noWire i (.closed t .userClose)),
        fun i t present => absurd present (noClose i t)⟩
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · rintro ⟨p, e⟩ member
      have allowed := allowedPrefix (p, e) member
      cases e <;> simp [ListenEntryOk, UserCall.isSetting] at allowed ⊢
    · exact ⟨fun i t present => absurd present (noTimer i t),
        fun i t present => absurd present (noWire i (.closed t .timeout))⟩
    · intro i t r present; exact absurd present (noReport i t r)
    · exact ⟨fun i x m present => absurd present (noSent i x m),
        fun i x m present => absurd present (noReceived i x m)⟩
    · intro i x m present; exact absurd present (noReceived i x m)
    · intro _ pe member
      have allowed := allowedPrefix pe member
      cases event : pe.2 <;> simp [event, ListenEntryOk] at allowed ⊢
  · exact ⟨fun i x m present => absurd present (noReceived i x m),
      fun i t c present => absurd present (noWire i (.closed t c)),
      fun i x m present => absurd present (noReceived i x m),
      fun i t problem present => absurd present (noIcmp i t problem),
      fun i t present => absurd present (noClose i t),
      fun i t present => absurd present (noTimer i t),
      fun i t y present => absurd present (noLoss i t y),
      fun i x m present => absurd present (noReceived i x m),
      fun i t y present => absurd present (noLoss i t y),
      fun i j s n x m _ present => absurd present (noSent i s n),
      fun i t present => absurd present (noTimer i t),
      fun i t present => absurd present (noWire i (.closed t .timeout))⟩

#print axioms endpointTraceUntimed_and_noPending_of_listen_prefix

theorem endpointTraceUntimed_and_noPending_snoc_listen_syn
    (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net_old net' : TcpProtoSpec.Network) (a_old a' : Agreed)
    (bound : conn.Bound) (tr : List (Entry Msg)) (rx : Rx) (more : RecvMore)
    (htr_old : EndpointTraceUntimed (tcpLocalConfigOf receiveBytes) key net_old 0 tcpEndpointConfig a_old tr false)
    (hproj : proj tr = [])
    (hlisten : listening tr = true)
    (hent_ok : ∀ e ∈ tr, ListenEntryOk bound e)
    (ht_le : ∀ e ∈ tr, e.time ≤ rx.t)
    (hloc_bound : ∀ l, boundToAddr bound = some l → net'.localAddress = l)
    (hmore_loc : more.localAddress = net'.localAddress)
    (hret_route : rx.arrival.returnRoute = none)
    (hact : rx.d.action = .process) (hq : rx.d.queued = [])
    (hver : rx.d.verdict = .accept) (hinv : rx.d.invalidate = false)
    (hiw : rx.d.inWindow = true) (hrtt : rx.d.rttSampleTicks = none)
    (hre : rx.d.rstEcho = none) (hce : rx.d.ceHonored = false)
    (hpassive : rx.d.activeOpen = false)
    (hsyn : rx.seg.header.flags.syn = true) (hrst : rx.seg.header.flags.rst = false)
    (hack : rx.seg.header.flags.ack = false)
    (hrec : Received net' rx.bytes (.accept rx.seg))
    (hdisc : discardsSyn rx.arrival = false)
    (hloc_grp : net'.localGroup = false)
    (hmss : SendMss net'.version rx.seg a'.sendMss)
    (hts_opt : OptionChoice (rx.seg.tsValues.map Prod.fst) rx.d.tsVal)
    (challenge : ChallengeArrivalOk (tcpLocalConfigOf receiveBytes key) tcpEndpointConfig a' tr rx) :
    EndpointTraceUntimed (tcpLocalConfigOf receiveBytes) key net' 0 tcpEndpointConfig a'
      (tr ++ [.received rx more]) false ∧
    NoPendingEndpointObligations tcpEndpointConfig a' (tr ++ [.received rx more]) false := by
  let tr' : List (Entry Msg) := tr ++ [.received rx more]
  have hproj' : proj tr' = [.received rx] := by
    dsimp only [tr']; rw [proj_append_entry, hproj, List.nil_append]; rfl
  have hvt' := validTraceUntimed_listen_syn receiveBytes key net' a' rx
    hact hq hver hinv hiw hrtt hre hce hsyn hrst hack hrec hdisc hloc_grp hmss hts_opt
  -- Listener entries exclude protocol activity and nonempty user reads.
  have hno_in_tr : ∀ e ∈ tr, ListenEntryOk bound e := hent_ok
  have hget_tr' : ∀ i e, tr'[i]? = some e → (i < tr.length ∧ tr[i]? = some e ∧ ListenEntryOk bound e) ∨ (i = tr.length ∧ e = .received rx more) := by
    intro i e hi
    by_cases hlt : i < tr.length
    · rw [List.getElem?_append_left hlt] at hi
      exact Or.inl ⟨hlt, hi, hno_in_tr e (List.mem_of_getElem? hi)⟩
    · have heq : i = tr.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [tr', List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
      exact Or.inr ⟨rfl, hi.symm⟩
  have hno_sent : ∀ i (x : Tx) (m : SendMore), tr'[i]? ≠ some (Entry.sent x m) := fun i x m hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_sent_mem : ∀ (x : Tx) (m : SendMore), Entry.sent x m ∉ tr' := fun x m hm => by
    obtain ⟨i, hi_lt, hi⟩ := List.getElem_of_mem hm
    exact hno_sent i x m (by rw [List.getElem?_eq_getElem hi_lt]; exact congrArg some hi)
  have hno_rtt : ∀ i t r, tr'[i]? ≠ some (Entry.rtt t r) := fun i t r hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_cong : ∀ i t c, tr'[i]? ≠ some (Entry.congestion t c) := fun i t c hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_rep : ∀ i t r, tr'[i]? ≠ some (Entry.report t r) := fun i t r hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_tmr : ∀ i t, tr'[i]? ≠ some (Entry.timerExpired t) := fun i t hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_loss : ∀ i t y, tr'[i]? ≠ some (Entry.lossDetected t y) := fun i t y hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_icmp : ∀ i t e, tr'[i]? ≠ some (Entry.icmp t e) := fun i t e hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_wire : ∀ i w, tr'[i]? ≠ some (Entry.wire w) := fun i w hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_close : ∀ i t, tr'[i]? ≠ some (Entry.user t .close) := fun i t hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_abort : ∀ i t, tr'[i]? ≠ some (Entry.user t .abort) := fun i t hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_openAct : ∀ i t l b r, tr'[i]? ≠ some (Entry.user t (.openActive l b r)) := fun i t l b r hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hno_refOpenAct : ∀ i t l b r e, tr'[i]? ≠ some (Entry.refused t (.openActive l b r) e) := fun i t l b r e hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk, UserCall.isSetting] at h
  have hrx_only : ∀ i x m, tr'[i]? = some (Entry.received x m) → i = tr.length ∧ x = rx ∧ m = more := by
    intro i x m hi
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨hi_eq, heq⟩
    · simp [ListenEntryOk, UserCall.isSetting] at h
    · cases heq; exact ⟨hi_eq, rfl, rfl⟩
  have hest_f : established a' [.received rx] = false := by
    simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
  have hloss_ep_none : ∀ k, k ≤ tr.length → (lossEpisode a' (tr.take k)).1 = none := by
    intro k _
    have hps_ok : ∀ pe ∈ prefixes (tr.take k), ListenEntryOk bound pe.2 := by
      intro pe hpe
      obtain ⟨j, _, -, hgj⟩ := prefixes_take_sub hpe
      exact hent_ok pe.2 (List.mem_of_mem_take (List.mem_of_getElem? hgj))
    unfold lossEpisode
    generalize prefixes (tr.take k) = ps at hps_ok ⊢
    induction ps with
    | nil => rfl
    | cons pe rest ih =>
      have hpe := hps_ok pe (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, ListenEntryOk bound q.2 := fun q hq => hps_ok q (List.mem_cons_of_mem _ hq)
      simp only [List.foldl_cons]
      cases hpe2 : pe.2 with
      | user _ _ => exact ih hrest
      | refused _ _ _ => exact ih hrest
      | _ => rw [hpe2] at hpe; simp [ListenEntryOk, UserCall.isSetting] at hpe
  -- Helper: any prefix `pe ∈ prefixes tr'` has `pe.2` in `tr` (satisfying `ListenEntryOk`) or `pe = (tr, .received rx more)`!
  have hpe_cases : ∀ pe ∈ prefixes tr', (pe ∈ prefixes tr ∧ ListenEntryOk bound pe.2) ∨ pe = (tr, .received rx more) := by
    intro pe hpe
    rcases mem_prefixes_snoc hpe with h1 | h2
    · obtain ⟨k, _, -, hgk⟩ := prefixes_take_sub h1
      exact Or.inl ⟨h1, hent_ok pe.2 (List.mem_of_getElem? hgk)⟩
    · exact Or.inr h2
  -- Extract `UserCallsStateOk` and `RefusedOk` from `htr_old` (unchanged when `proj pe.1 = []` and `reopened = false`!)
  have huc_old := htr_old.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have href_old := htr_old.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  constructor
  -- Part 1: `EndpointTraceUntimed`
  · refine ⟨?_, ?_, tcpEndpointConfig_valid, rfl, by rw [hproj']; exact hvt',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    -- ShapeOk
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact htr_old.1 e h1
      · rw [List.mem_singleton] at h2; subst h2; trivial
    -- EntryTimesOk
    · intro i j hij x y hx hy
      rcases hget_tr' i x hx with ⟨hi_lt, hx', _⟩ | ⟨hi_eq, rfl⟩
      · rcases hget_tr' j y hy with ⟨hj_lt, hy', _⟩ | ⟨_, rfl⟩
        · exact htr_old.2.1 i j hij x y hx' hy'
        · exact ht_le x (List.mem_of_getElem? hx')
      · rcases hget_tr' j y hy with ⟨hj_lt, _, _⟩ | ⟨hj_eq, _⟩ <;> omega
    -- 1. RttClearOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 2. RetransmitTimingOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 3. TimeoutResendOk
    · intro i j t0 _ hi; exact absurd hi (hno_tmr i t0)
    -- 4. RttSamplesOk
    · intro k t0 r hk; exact absurd hk (hno_rtt k t0 r)
    -- 5. RttPerRttOk
    · intro i j s n x m _ _ hi; exact absurd hi (hno_sent i s n)
    -- 6. R1Ok
    · intro i j x m z n y _ hi; exact absurd hi (hno_sent i x m)
    -- 7. R2Ok
    · refine ⟨fun j z n hj => absurd hj (hno_sent j z n), fun i t0 hi => absurd hi (hno_tmr i t0)⟩
    -- 8. TimeoutCloseOk
    · intro i t0 c _ hi; exact absurd hi (hno_wire i (.closed t0 c))
    -- 9. KeepAliveOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 10. CongestionRecordsOk
    · refine ⟨fun pe hpe => by
          rcases pe with ⟨p, e⟩
          rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
          · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
          · cases h; trivial,
        fun i t0 hi => absurd hi (hno_tmr i t0),
        fun i x m _ _ _ _ _ _ j s n _ hj => absurd hj (hno_sent j s n),
        fun i t n present => absurd present (hno_wire i (.pathMtuReduced t n))⟩
    -- 11. CaPerRttOk
    · intro i j s n x m _ hi; exact absurd hi (hno_sent i s n)
    -- 12. CwndBoundOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 13. EceTimerOk
    · refine ⟨fun i x m _ _ _ _ _ _ _ _ j s n _ hj => absurd hj (hno_sent j s n),
        fun _ _ _ _ _ _ _ _ _ _ _ k t0 _ hk => ?_⟩
      obtain ⟨e, he, expiry⟩ := Option.bind_eq_some_iff.mp hk
      rcases hget_tr' k e he with ⟨_, _, allowed⟩ | ⟨_, rfl⟩
      · cases e <;> simp [Entry.ecnHoldExpiry?, ListenEntryOk, UserCall.isSetting] at expiry allowed
      · cases expiry
    -- 14. EcnResponseOk
    · intro i x m pc _ _ _ _ _ _ _ j s n _ hj; exact absurd hj (hno_sent j s n)
    -- 15. CwndReducedOk
    · refine ⟨fun i t0 c pc hi => absurd hi (hno_cong i t0 c),
        fun i t0 hi => absurd hi (hno_tmr i t0),
        fun i x m pc _ _ _ _ _ _ _ _ _ j s n _ hj => absurd hj (hno_sent j s n),
        fun i t0 hi => absurd hi (hno_wire i (.cwndReduced t0))⟩
    -- 16. CloseReportOk
    · intro i hi
      refine ⟨fun x m hx => ?_, fun t0 c hc => absurd hc (hno_wire i (.closed t0 c))⟩
      obtain ⟨_, rfl, _⟩ := hrx_only i x m hx
      intro hreset; rw [hact] at hreset; cases hreset
    -- 17. UrgentReportOk
    · intro i x m hx _ _ p hest
      obtain ⟨hi_eq, rfl, rfl⟩ := hrx_only i x m hx
      subst hi_eq
      simp only [p, List.take_append_of_le_length (Nat.le_refl _), List.take_length, hproj,
        List.nil_append] at hest
      exact (phase_ne_synchronized_of_no_fin hest_f rfl hest).elim
    -- 18. SendUrgentOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 19. WindowUpdateBackedOk
    · intro i x m hi; exact absurd hi (hno_sent i x m)
    -- 20. UserCallsStateOk
    · intro pe hpe
      rcases hpe_cases pe hpe with ⟨h1, hok⟩ | h2
      · have h0 := huc_old pe h1
        obtain ⟨k, _, hp_eq, _⟩ := prefixes_take_sub h1
        have hp_nil : proj pe.1 = [] := by rw [hp_eq]; exact proj_take_nil hproj k
        have hcl_eq : connectionLive a' pe.1 false = connectionLive a_old pe.1 false := by
          simp [connectionLive, hp_nil]
        cases hpe2 : pe.2 with
        | user t0 uc =>
          rw [hpe2] at h0 hok
          dsimp only at h0 ⊢
          rw [hcl_eq]
          simp only [hp_nil, peerFinSeq, receiveState, withPrefix, withPrefixAux] at h0 ⊢
          cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok <;> exact h0
        | _ => trivial
      · rw [h2]; trivial
    -- 21. OpenOk
    · refine ⟨fun i t0 c hi => ?_, fun i t0 c e hi l b r hca => absurd (hca ▸ hi) (hno_refOpenAct i t0 l b r e)⟩
      rcases hget_tr' i _ hi with ⟨_, _, hok⟩ | ⟨_, h⟩
      · refine ⟨fun l hl => ?_, fun b r hca => by rw [hca] at hok; simp [ListenEntryOk, UserCall.isSetting] at hok,
          fun l b r hca => by rw [hca] at hok; simp [ListenEntryOk, UserCall.isSetting] at hok⟩
        rcases hl with ⟨_, _, hca⟩ | hcp
        · rw [hca] at hok; simp [ListenEntryOk, UserCall.isSetting] at hok
        · rw [hcp] at hok; simp only [ListenEntryOk, UserCall.isSetting] at hok
          refine ⟨hloc_bound l hok.symm, fun x m hm => absurd hm (hno_sent_mem x m), fun x m hm => ?_⟩
          rcases List.mem_append.mp hm with h1 | h2
          · exact False.elim (by have := hent_ok _ h1; simp [ListenEntryOk, UserCall.isSetting] at this)
          · rw [List.mem_singleton] at h2; cases h2; rw [hmore_loc, hloc_bound l hok.symm]
      · cases h
    -- 22. PushOk
    · rintro _ ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 23. IcmpOk
    · exact ⟨⟨fun i t0 c hi => absurd hi (hno_rep i t0 (.icmp false 4 c)),
        fun i t0 e hi => absurd hi (hno_icmp i t0 e)⟩,
        fun i t0 e hi => absurd hi (hno_icmp i t0 e)⟩
    -- 24. IpFieldsOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 25. LossRecoveryOk
    · refine ⟨fun i t0 y hi => absurd hi (hno_loss i t0 y),
        recoveryRoundOk_of_noSend a' tr' tcpEndpointConfig.rto hno_sent,
        fun i x m hi hrep => ?_,
        fun i x m hi hrep => ?_,
        fun i j s n x m _ _ i' _ _ hi' => absurd hi' (hno_sent i' s n),
        fun i t0 y hi => absurd hi (hno_loss i t0 y),
        fun i s n e r hi => absurd hi (hno_sent i s n)⟩
      · obtain ⟨hi_eq, rfl, rfl⟩ := hrx_only i x m hi
        rw [hi_eq, List.take_append_of_le_length (Nat.le_refl _)] at hrep
        unfold repairs at hrep
        rw [show (lossEpisode a' (tr.take tr.length)).1 = none from hloss_ep_none tr.length (Nat.le_refl _)] at hrep
        cases hrep
      · obtain ⟨hi_eq, rfl, rfl⟩ := hrx_only i x m hi
        rw [hi_eq, List.take_append_of_le_length (Nat.le_refl _)] at hrep
        unfold repairs at hrep
        rw [show (lossEpisode a' (tr.take tr.length)).1 = none from hloss_ep_none tr.length (Nat.le_refl _)] at hrep
        cases hrep
    -- 26. LocalAddressOk
    · intro i j x m _ hj; exact absurd hj (hno_sent j x m)
    -- 27. ReturnRouteFromOptionOk
    · intro x m hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact False.elim (by have := hent_ok _ h1; simp [ListenEntryOk, UserCall.isSetting] at this)
      · rw [List.mem_singleton] at h2; cases h2; simp [hret_route]
    -- 28. SendDataOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 29. SendAfterCloseOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e with
        | user _ uc => cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
        | _ => simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 30. FinAfterCloseOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 31. AbortCallOk
    · intro pe hpe hab
      obtain ⟨e, he_mem, he_ab⟩ := List.any_eq_true.mp hab
      have he_in_tr : e ∈ tr := by
        rcases hpe_cases pe hpe with ⟨h1, _⟩ | h2
        · obtain ⟨k, _, hp_eq, _⟩ := prefixes_take_sub h1
          rw [hp_eq] at he_mem; exact List.mem_of_mem_take he_mem
        · rw [h2] at he_mem; exact he_mem
      have hok := hent_ok e he_in_tr
      cases e with
      | user _ uc => cases uc <;> simp [Entry.abortCall, ListenEntryOk, UserCall.isSetting] at he_ab hok
      | _ => simp [Entry.abortCall, ListenEntryOk, UserCall.isSetting] at he_ab hok
    -- 32. ReceiveDataOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨oldPrefix, h⟩ | h
      · cases e with
        | user t uc =>
          cases uc with
          | receive data =>
            cases data with
            | nil =>
              obtain ⟨k, _, prefixEq, _⟩ := prefixes_take_sub oldPrefix
              have cleanPrefix : ∀ x ∈ p, ListenEntryOk bound x := by
                rw [prefixEq]
                intro x member
                exact hent_ok x (List.mem_of_mem_take member)
              have noRead := receivedStream_nil_of_listenClean cleanPrefix
              simp [noRead]
            | cons _ _ => simp [ListenEntryOk, UserCall.isSetting] at h
          | _ => trivial
        | _ => simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 33. AbortCloseOk
    · intro i t0 hi; exact absurd hi (hno_wire i (.closed t0 .abort))
    -- 34. RefusedOk
    · intro pe hpe
      rcases hpe_cases pe hpe with ⟨h1, hok⟩ | h2
      · have h0 := href_old pe h1
        obtain ⟨k, _, hp_eq, _⟩ := prefixes_take_sub h1
        have hp_nil : proj pe.1 = [] := by rw [hp_eq]; exact proj_take_nil hproj k
        have hcl_eq : connectionLive a' pe.1 false = connectionLive a_old pe.1 false := by
          simp [connectionLive, hp_nil]
        cases hpe2 : pe.2 with
        | refused t0 uc ec =>
          rw [hpe2] at h0 hok
          dsimp only at h0 ⊢
          rw [hcl_eq]
          rw [hp_nil] at h0 ⊢
          cases ec <;> cases uc <;> simp [ListenEntryOk, UserCall.isSetting] at hok <;>
            (simp [peerFinSeq, receiveState, rcvdData, withPrefix, withPrefixAux] at h0 ⊢; try exact h0)
        | _ => trivial
      · rw [h2]; trivial
    -- 35. CloseCallOk
    · refine ⟨fun i t0 hi => absurd hi (hno_wire i (.closed t0 .userClose)),
        fun i t0 hi => absurd hi (hno_close i t0)⟩
    -- 36. LossDetectedOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h; trivial
    -- 37. SynRequiresOpenOk
    · rintro ⟨p, e⟩ hpe
      rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk, UserCall.isSetting] at h ⊢
      · cases h
        refine ⟨fun _ _ => Or.inl hlisten, ?_⟩
        intro _ _ _
        rw [hpassive, openedActively_false_of_listenClean hent_ok]
    -- 38. UserTimeoutOk
    · refine ⟨fun i t0 hi => absurd hi (hno_tmr i t0),
        fun i t0 hi => absurd hi (hno_wire i (.closed t0 .timeout))⟩
    -- 39. ReportSoundOk
    · intro i t0 r hi; exact absurd hi (hno_rep i t0 r)
    · refine ⟨fun i x m present => absurd present (hno_sent i x m), ?_⟩
      intro i x m present inTimeWait
      obtain ⟨rfl, rfl, rfl⟩ := hrx_only i x m present
      simp [tr', List.take_append_of_le_length, hproj, timeWait, ourFinSeq, peerFinSeq,
        receiveState, withPrefix, withPrefixAux, rxs, txs, hact] at inTimeWait
    · apply ChallengeThrottleOk.snoc
      · intro i x m present
        have allowed := hent_ok _ (List.mem_of_getElem? present)
        simp [ListenEntryOk] at allowed
      · intro x m same
        obtain ⟨rfl, rfl⟩ := Entry.received.inj same
        exact challenge
    · intro _ pe member
      rcases hpe_cases pe member with ⟨_, allowed⟩ | rfl
      · cases event : pe.2 <;> simp [event, ListenEntryOk] at allowed ⊢
      · trivial
  -- Part 2: `NoPendingEndpointObligations`
  · refine ⟨?_, fun i t0 c hi => absurd hi (hno_wire i (.closed t0 c)), ?_,
      fun i t0 e hi => absurd hi (hno_icmp i t0 e),
      fun i t0 hi => absurd hi (hno_close i t0),
      fun i t0 hi => absurd hi (hno_tmr i t0),
      fun i t0 y hi => absurd hi (hno_loss i t0 y),
      ?_,
      fun i t0 y hi => absurd hi (hno_loss i t0 y),
      fun i j s n x m _ hi => absurd hi (hno_sent i s n),
      fun i t0 hi => absurd hi (hno_tmr i t0),
      fun i t0 hi => absurd hi (hno_wire i (.closed t0 .timeout))⟩
    · intro i x m hx hreset
      obtain ⟨_, rfl, _⟩ := hrx_only i x m hx
      rw [hact] at hreset; cases hreset
    · intro i x m hx _ p hest
      obtain ⟨hi_eq, rfl, rfl⟩ := hrx_only i x m hx
      subst hi_eq
      simp only [p, List.take_append_of_le_length (Nat.le_refl _), List.take_length, hproj,
        List.nil_append] at hest
      exact (phase_ne_synchronized_of_no_fin hest_f rfl hest).elim
    · intro i x m hx hrep
      obtain ⟨hi_eq, rfl, rfl⟩ := hrx_only i x m hx
      rw [hi_eq, List.take_append_of_le_length (Nat.le_refl _)] at hrep
      unfold repairs at hrep
      rw [show (lossEpisode a' (tr.take tr.length)).1 = none from hloss_ep_none tr.length (Nat.le_refl _)] at hrep
      cases hrep

/-! ## `agree_full_spec` and `accept_syn_full_spec` -/

private def optPeerMss (net : fictionet_proto_tcp.segment.Network) (mss : Option U16) : Nat :=
  match mss with
  | none => match net with | .V4 _ _ => 536 | .V6 _ _ => 1220
  | some m => m.val

private def netMaxMss (net : fictionet_proto_tcp.segment.Network) : Nat :=
  match net with | .V4 _ _ => 1460 | .V6 _ _ => 1220

private def stampsOptLen (st : conn.Stamps) : Nat :=
  match st with | .On => 12 | .Off => 0

/-- `agree` sets the send shift with the scaling flag: without the peer's Window
Scale option scaling is off and the shift zero (RFC 7323 section 2.2). -/
theorem agree_shift_off {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack shift = ok c') :
    c'.agreed.scaling = .Off → c'.agreed.send_shift.val = 0 := by
  unfold arrive.Conn.agree at h
  obtain ⟨ours, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨i, i1, s⟩, hws, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b0, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨i2, s1, kr, rc, stamps1⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b1, -, h⟩ := bind_ok_inv h
  obtain ⟨s2, -, h⟩ := bind_ok_inv h
  obtain ⟨i3, -, h⟩ := bind_ok_inv h
  obtain ⟨b3, -, h⟩ := bind_ok_inv h
  obtain ⟨repair, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s3, b4⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b5, -, h⟩ := bind_ok_inv h
  obtain ⟨cg, -, h⟩ := bind_ok_inv h
  obtain ⟨cg1, -, h⟩ := bind_ok_inv h
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ c' h
  intro off
  cases ws with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at hws
    obtain ⟨rfl, rfl, rfl⟩ := hws
    rfl
  | some sh =>
    dsimp only at hws
    obtain ⟨i4, -, hws⟩ := bind_ok_inv hws
    simp only [ok.injEq, Prod.mk.injEq] at hws
    obtain ⟨rfl, rfl, rfl⟩ := hws
    cases off

/-- `agree` turns scaling on only with the peer's Window Scale option, and the send shift is
that option clamped to 14 (RFC 7323 sections 2.2, 2.3). -/
theorem agree_shift_on {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack shift = ok c') :
    c'.agreed.scaling = .On → ∃ sh : U8, ws = some sh ∧ c'.agreed.send_shift.val = min sh.val 14 := by
  unfold arrive.Conn.agree at h
  obtain ⟨ours, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨i, i1, s⟩, hws, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b0, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨i2, s1, kr, rc, stamps1⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b1, -, h⟩ := bind_ok_inv h
  obtain ⟨s2, -, h⟩ := bind_ok_inv h
  obtain ⟨i3, -, h⟩ := bind_ok_inv h
  obtain ⟨b3, -, h⟩ := bind_ok_inv h
  obtain ⟨repair, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s3, b4⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b5, -, h⟩ := bind_ok_inv h
  obtain ⟨cg, -, h⟩ := bind_ok_inv h
  obtain ⟨cg1, -, h⟩ := bind_ok_inv h
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ c' h
  intro on
  cases ws with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at hws
    obtain ⟨rfl, rfl, rfl⟩ := hws
    cases on
  | some sh =>
    dsimp only at hws
    obtain ⟨i4, hi4, hws⟩ := bind_ok_inv hws
    simp only [ok.injEq, Prod.mk.injEq] at hws
    obtain ⟨rfl, rfl, rfl⟩ := hws
    refine ⟨sh, rfl, ?_⟩
    show i4.val = min sh.val 14
    split at hi4
    · rename_i hgt
      obtain rfl := ok_inj hi4
      have : (14 : Nat) < sh.val := hgt
      have h14 : (14#u8 : U8).val = 14 := rfl
      rw [h14]; omega
    · rename_i hle
      obtain rfl := ok_inj hi4
      have : ¬ (14 : Nat) < sh.val := hle
      rw [Nat.min_eq_left (by omega)]

private theorem agree_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (receive_shift : U8)
    (hiss : c.send.iss = seq.CYCLE)
    (hsh : receive_shift.val ≤ 14)
    (hkarn : c.karn.active = false)
    (hurg : c.recv_cold.urgent_signaled = false)
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack_perm receive_shift = ok c') :
    c'.rtt_config = c.rtt_config ∧ c'.rtt = c.rtt ∧
    c'.send = c.send ∧ c'.recv = c.recv ∧ c'.last_ack_sent = c.last_ack_sent ∧
    c'.keep_alive_from = c.keep_alive_from ∧ c'.retrans = c.retrans ∧
    c'.outstanding_since = c.outstanding_since ∧ c'.last_heard = c.last_heard ∧
    c'.timers = c.timers ∧ c'.keep_alive_at = c.keep_alive_at ∧
    c'.user_timeout_at = c.user_timeout_at ∧ c'.keep_alive_owed = c.keep_alive_owed ∧
    c'.probes_unanswered = c.probes_unanswered ∧
    c'.opened = c.opened ∧ c'.reopen = c.reopen ∧ c'.nagle = c.nagle ∧
    c'.idle = c.idle ∧ c'.ack_delay_ms = c.ack_delay_ms ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧ c'.challenge = c.challenge ∧
    c'.cc = c.cc ∧ c'.ecn = c.ecn ∧ c'.karn.active = false ∧
    c'.recv_cold.urgent_signaled = false ∧
    c'.agreed.receive_shift.val ≤ 14 ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    c'.agreed.send_mss.val ≤
      min (optPeerMss c.ends.network mss) (netMaxMss c.ends.network) - stampsOptLen c'.agreed.stamps ∧
    (c'.agreed.stamps = .On →
      ∃ v e, stamps = some (v, e) ∧ c'.ts_recent = v ∧ c'.recv_cold.ts_recent_at = c.now) ∧
    c'.send_cold = c.send_cold ∧
    c'.probe_answered = c.probe_answered ∧
    c'.has_rx_ack_window = c.has_rx_ack_window ∧
    (c'.agreed.scaling = conn.Scaling.On ↔ ws.isSome = true) ∧
    c'.agreed.receive_mss.val = netMaxMss c.ends.network ∧
    c'.agreed.ecn = c.agreed.ecn ∧
    c'.agreed.receive_shift =
      conn.Scaling.casesOn (motive := fun _ => U8) c'.agreed.scaling 0#u8 receive_shift ∧
    c'.settings = c.settings ∧ c'.recv_buffer = c.recv_buffer ∧
    c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
    c'.recv_cold.early_fin = c.recv_cold.early_fin ∧
    c'.agreed.sack =
      (match (generalizing := false) sack_perm with
       | .Yes => conn.Sack.On
       | .No => conn.Sack.Off) := by
  unfold arrive.Conn.agree at h
  obtain ⟨ours, receiveMss, h⟩ := bind_ok_inv h
  have oursVal : ours.val = netMaxMss c.ends.network := by
    unfold arrive.Conn.receive_mss at receiveMss
    cases network : c.incarnation.ends.network <;>
      simp only [network, bind_ok, Bool.false_eq_true, ↓reduceIte] at receiveMss <;>
      obtain rfl := Result.ok_injective receiveMss <;>
      simp [netMaxMss, conn.MSS_V4, conn.MSS_V6]
  obtain ⟨⟨ss, rs, sc⟩, hws, h⟩ := bind_ok_inv h
  have hrs_le : rs.val ≤ 14 ∧ (sc = conn.Scaling.On ↔ ws.isSome = true) ∧
      rs = conn.Scaling.casesOn (motive := fun _ => U8) sc 0#u8 receive_shift := by
    cases ws with
    | none =>
      obtain ⟨firstEq, restEq⟩ := Prod.mk.inj (ok_inj hws)
      obtain ⟨shiftEq, scalingEq⟩ := Prod.mk.inj restEq
      cases firstEq
      cases shiftEq
      cases scalingEq
      exact ⟨by decide, by simp, rfl⟩
    | some sh =>
      obtain ⟨i2', _, hws2⟩ := bind_ok_inv hws
      obtain ⟨firstEq, restEq⟩ := Prod.mk.inj (ok_inj hws2)
      obtain ⟨shiftEq, scalingEq⟩ := Prod.mk.inj restEq
      cases firstEq
      cases shiftEq
      cases scalingEq
      exact ⟨hsh, by simp, rfl⟩
  simp only [uncurry_apply_pair] at h
  have offer : conn.Conn.syn_timestamp_offer bR bM eR eM
      { c with incarnation.agreed := { c.incarnation.agreed with
          receive_mss := ours
          send_shift := ss
          receive_shift := rs
          scaling := sc } } = ok (TcpLayerUser.connSynTimestampOffer c) :=
    TcpLayerUser.syn_timestamp_offer_readback bR bM eR eM _
  rw [offer, bind_ok] at h
  obtain ⟨⟨tsRecent, stampsOn, karn, receive, stampsRead⟩, stampsResult, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have stampsFacts : karn.active = false ∧ receive.urgent_signaled = false ∧
      (if TcpLayerUser.connSynTimestampOffer c && stamps.isSome then 12 else 0) = stampsOptLen stampsOn ∧
      (stampsOn = .On → ∃ v e, stamps = some (v, e) ∧ tsRecent = v ∧ receive.ts_recent_at = c.now) ∧
      core.option.Option.is_some stampsRead = stamps.isSome ∧
      receive.early_fin = c.recv_cold.early_fin := by
    by_cases offered : TcpLayerUser.connSynTimestampOffer c = true
    · rw [offered] at stampsResult
      simp only [↓reduceIte] at stampsResult
      cases stamp : stamps with
      | none =>
        rw [stamp] at stampsResult
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective stampsResult)
        refine ⟨hkarn, hurg, by simp [offered, stampsOptLen], ?_, rfl, rfl⟩
        intro on
        cases on
      | some pair =>
        rw [stamp] at stampsResult
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective stampsResult)
        exact ⟨rfl, hurg, by simp [offered, stampsOptLen], (fun _ => ⟨pair.1, pair.2, rfl, rfl, rfl⟩), rfl, rfl⟩
    · have disabled := Bool.eq_false_of_not_eq_true offered
      rw [disabled] at stampsResult
      simp only [Bool.false_eq_true, ↓reduceIte] at stampsResult
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective stampsResult)
      refine ⟨hkarn, hurg, by simp [disabled, stampsOptLen], ?_, rfl, rfl⟩
      intro on
      cases on
  obtain ⟨sackOn, sackRead, h⟩ := bind_ok_inv h
  obtain ⟨sackMode, sackSet, h⟩ := bind_ok_inv h
  have sackFact : sackMode =
      (match (generalizing := false) sack_perm with
       | .Yes => conn.Sack.On
       | .No => conn.Sack.Off) := by
    cases sack_perm
    · have e1 := ok_inj sackRead
      subst e1
      exact (ok_inj sackSet).symm
    · have e1 := ok_inj sackRead
      subst e1
      exact (ok_inj sackSet).symm
  obtain ⟨sendMss, readMss, h⟩ := bind_ok_inv h
  rw [stampsFacts.2.2.2.2.1] at readMss
  have mssRead : arrive.Conn.send_mss_for bR bM eR eM c mss stamps.isSome = ok sendMss := by
    unfold arrive.Conn.send_mss_for arrive.Conn.receive_mss at readMss ⊢
    exact readMss
  have mssVal := TcpLayerTier1.send_mss_for_val bR bM eR eM c mss stamps.isSome sendMss mssRead
  have rawMss : sendMss.val ≤
      min (optPeerMss c.ends.network mss) (netMaxMss c.ends.network) - stampsOptLen stampsOn := by
    rw [mssVal, stampsFacts.2.2.1]
    apply Nat.sub_le_sub_right
    have peer : TcpLayerTier1.peerSendMss c.ends.network mss = optPeerMss c.ends.network mss := by
      cases c.ends.network <;> cases mss <;>
        simp [TcpLayerTier1.peerSendMss, optPeerMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]
    have own : TcpLayerTier1.ownMss c.ends.network = netMaxMss c.ends.network := by
      cases c.ends.network <;> simp [TcpLayerTier1.ownMss, netMaxMss, conn.MSS_V4, conn.MSS_V6]
    rw [← peer, ← own]
    exact Nat.min_le_left _ _
  have mssBound : sendMss.val ≤ 1460 := by
    have networkBound : netMaxMss c.ends.network ≤ 1460 := by
      cases c.ends.network <;> simp [netMaxMss]
    exact rawMss.trans ((Nat.sub_le ..).trans ((Nat.min_le_right ..).trans networkBound))
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨repair, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cg, hcg, hcg_mss, _, _, hcg_rec, _, _, _⟩ :=
    congestion_opened_spec sendMss c.send.iss repair (by omega)
  rw [hcg, bind_ok] at h
  obtain ⟨cg1, hcg1, h⟩ := bind_ok_inv h
  have hcg1_eq : cg1.mss = cg.mss ∧ cg1.recover = cg.recover := by
    split at hcg1 <;> (obtain rfl := ok_inj hcg1; exact ⟨rfl, rfl⟩)
  obtain ⟨_, hm2, -⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm2] at h
  obtain rfl := ok_inj h
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, stampsFacts.1, stampsFacts.2.1, hrs_le.1, ?_,
    rawMss, stampsFacts.2.2.2.1, rfl, rfl, rfl, hrs_le.2.1, oursVal, rfl, hrs_le.2.2,
    rfl, rfl, rfl, stampsFacts.2.2.2.2.2, sackFact⟩
  refine ⟨by rw [hcg1_eq.1, hcg_mss]; omega, by rw [hcg1_eq.2, hcg_rec, hiss],
    by rw [hcg1_eq.2, hcg_rec, hiss]; simp [seq.CYCLE, seq.LIMIT]⟩

/-- `start_sending` keeps the recorded persist probe position. -/
private theorem start_sending_probe_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c s1 : conn.Conn B E)
    (hlis : c.state = .Listen) (hs1 : user.Conn.start_sending bR bM eR eM c = ok s1) :
    s1.retrans.probe_at = c.retrans.probe_at := by
  unfold user.Conn.start_sending at hs1
  obtain ⟨start, urg, hseat, hstartv, -⟩ := seat_iss_spec bR bM eR eM _ 0#u32
  have hstart_eq : start = seq.CYCLE :=
    UScalar.eq_of_val_eq (by have hz : (0#u32 : U32).val = 0 := rfl; rw [hstartv, hz, Nat.add_zero])
  rw [hseat, bind_ok] at hs1
  unfold assemble.Runs.clear ring.Ring.clear ring.Ring.capacity at hs1
  simp only [bind_ok, lw.as_ref] at hs1
  obtain ⟨sh, hsh, hsh_le, -⟩ := shift_for_spec (Slice.len (lw.view c.recv_buffer.storage))
  rw [hsh, bind_ok] at hs1
  obtain ⟨tc, htc, htc_cfg⟩ := ok_of_spec RttProofs.config_default_spec
  have htc_val : (RttProofs.config tc).Valid := by rw [htc_cfg]; simp [RttSpec.Tcp.Config.Valid]
  have htc_eq : tc = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } := by
    unfold fictionet_core.rtt.TcpConfig.Insts.CoreDefaultDefault.default at htc
    exact (ok_inj htc).symm
  have htc_min : 1000 ≤ tc.minimum.val := by
    have : (RttProofs.config tc).minimum = 1000 := by rw [htc_cfg]
    simpa [RttProofs.config] using this.ge
  obtain ⟨rt, hrt, hrt_eq⟩ := ok_of_spec (RttProofs.tcp_new_spec tc htc_val)
  have hrt_sst : rt.short_syn_timeout = false := by
    unfold fictionet_core.rtt.Tcp.new at hrt; simp only [lift, bind_ok] at hrt
    exact (congrArg fictionet_core.rtt.Tcp.short_syn_timeout (ok_inj hrt)).symm
  rw [htc, bind_ok, hrt, bind_ok] at hs1
  obtain ⟨cg0, hcg0, -, -, -, -, -, -, -⟩ := congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
    (by simp [conn.DEFAULT_MSS_V4])
  rw [hcg0, bind_ok] at hs1
  simp only [lift, bind_ok] at hs1
  have settle (row : conn.Conn B E) :
      alive.Conn.settle_idle bR bM eR eM row =
        ok { row with incarnation.idle :=
          if (row.keep_alive_ms &&& row.user_timeout_ms) = seq.FAR then .Off else .On } := by
    unfold alive.Conn.settle_idle
    simp only [lift, bind_ok]
    split <;> rename_i h <;> simp only [h, ↓reduceIte]
  rw [settle, bind_ok] at hs1
  unfold alive.Conn.start_idle at hs1
  obtain ⟨_, _, _, _, harm, -, -, hcl_far, -, -⟩ := arm_idle_spec bR bM eR eM _
  rw [harm, bind_ok] at hs1
  obtain ⟨hka, hut, hidle⟩ := hcl_far (Or.inr hlis)
  obtain ⟨m1, hm1, -⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm1] at hs1
  have hrto_val : rt.rto.val = 1000 := by
    have hr : (RttProofs.tcp rt).rto = (RttProofs.config tc).initialRto := by rw [hrt_eq]; rfl
    have hinit : (RttProofs.config tc).initialRto = 1000 := by rw [htc_cfg]
    exact hr.trans hinit
  have htc_repr : (RttProofs.config tc).Representable := by
    rw [htc_cfg]; simp [RttSpec.Tcp.Config.Representable, RttSpec.clockLimit]
  have hrbnd : (RttProofs.tcp rt).Bounded := by
    rw [hrt_eq]; exact RttSpec.FiniteTcp.initial_bounded ⟨RttProofs.config tc, htc_val⟩ htc_repr
  have hge1000 : 1000 ≤ rt.rto.val := by omega
  have hle60000 : rt.rto.val ≤ 60000 := by omega
  obtain rfl := ok_inj hs1
  rfl

private theorem start_sending_listen_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c s1 : conn.Conn B E)
    (hlis : c.state = .Listen) (hs1 : user.Conn.start_sending bR bM eR eM c = ok s1) :
    ((RttProofs.config s1.rtt_config).Valid ∧
    (RttProofs.tcp s1.rtt).Bounded ∧
    1000 ≤ s1.rtt.rto.val ∧ s1.rtt.rto.val ≤ 60000 ∧
    1000 ≤ s1.rtt_config.minimum.val ∧
    s1.send.iss = seq.CYCLE ∧ s1.ends = c.ends ∧ s1.now = c.now ∧
    s1.agreed.receive_shift.val ≤ 14 ∧
    s1.recv_buffer.storage = c.recv_buffer.storage ∧ s1.recv_buffer.len = 0#usize ∧
    s1.keep_alive_from = c.now ∧ s1.retrans.una_since = c.now ∧
    s1.outstanding_since = c.now ∧ s1.last_heard = c.now ∧
    s1.timers.idle = seq.FAR ∧ s1.keep_alive_at = seq.FAR ∧ s1.user_timeout_at = seq.FAR ∧
    s1.keep_alive_owed = conn.KeepAlive.No ∧ s1.probes_unanswered = 0#u8 ∧
    s1.opened = c.opened ∧ s1.reopen = c.reopen ∧ s1.nagle = c.nagle ∧
    s1.idle = (if (c.keep_alive_ms &&& c.user_timeout_ms) = seq.FAR then .Off else .On) ∧ s1.ack_delay_ms = c.ack_delay_ms ∧
    s1.keep_alive_ms = c.keep_alive_ms ∧ s1.user_timeout_ms = c.user_timeout_ms ∧
    s1.settings.r2_ms = c.settings.r2_ms ∧ s1.tos = c.tos ∧ s1.hop_limit = c.hop_limit ∧
    s1.challenge = c.challenge ∧ s1.settings.algorithm = c.settings.algorithm ∧
    s1.ecn.ece_owed = false ∧ s1.ecn.cwr_owed = false ∧ s1.ecn.timer_hold = false ∧
    s1.ecn.reduced_until = 0#u64 ∧ s1.karn.active = false ∧
    s1.recv_cold.urgent_signaled = false ∧
    s1.retrans.probe_since = seq.FAR ∧
    s1.retrans.negative_advice_owed = false ∧
    s1.probe_answered = conn.Answered.No ∧
    s1.has_rx_ack_window = false ∧
    s1.recv.unacknowledged = 0#u8 ∧
    s1.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
    s1.rtt.rto.val = 1000 ∧
    s1.rtt.short_syn_timeout = false ∧
    s1.send_cold.ts_bytes = 0#u32 ∧
    s1.send_cold.ts_bytes_at = 0#u64 ∧
    s1.send_cold.urgent_active = false ∧
    s1.retrans.retransmissions = 0#u8 ∧ s1.agreed.ecn = conn.Ecn.Off ∧
    s1.retrans.r2_syn_ms = c.retrans.r2_syn_ms) ∧ s1.settings = c.settings ∧
    s1.incarnation.tw_at_far = c.incarnation.tw_at_far ∧ s1.send_cold.active_ts_offer = .Current ∧
    s1.recv_cold.early_fin = seq.FAR ∧ s1.retrans.probe_seen = false ∧
    s1.retrans.first_handoff = c.retrans.first_handoff ∧
    s1.cc.cubic.epoch_active = false ∧ s1.retrans.probe_at = seq.FAR := by
  unfold user.Conn.start_sending at hs1
  obtain ⟨start, urg, hseat, hstartv, -⟩ := seat_iss_spec bR bM eR eM _ 0#u32
  have hstart_eq : start = seq.CYCLE :=
    UScalar.eq_of_val_eq (by have hz : (0#u32 : U32).val = 0 := rfl; rw [hstartv, hz, Nat.add_zero])
  rw [hseat, bind_ok] at hs1
  unfold assemble.Runs.clear ring.Ring.clear ring.Ring.capacity at hs1
  simp only [bind_ok, lw.as_ref] at hs1
  obtain ⟨sh, hsh, hsh_le, -⟩ := shift_for_spec (Slice.len (lw.view c.recv_buffer.storage))
  rw [hsh, bind_ok] at hs1
  obtain ⟨tc, htc, htc_cfg⟩ := ok_of_spec RttProofs.config_default_spec
  have htc_val : (RttProofs.config tc).Valid := by rw [htc_cfg]; simp [RttSpec.Tcp.Config.Valid]
  have htc_eq : tc = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } := by
    unfold fictionet_core.rtt.TcpConfig.Insts.CoreDefaultDefault.default at htc
    exact (ok_inj htc).symm
  have htc_min : 1000 ≤ tc.minimum.val := by
    have : (RttProofs.config tc).minimum = 1000 := by rw [htc_cfg]
    simpa [RttProofs.config] using this.ge
  obtain ⟨rt, hrt, hrt_eq⟩ := ok_of_spec (RttProofs.tcp_new_spec tc htc_val)
  have hrt_sst : rt.short_syn_timeout = false := by
    unfold fictionet_core.rtt.Tcp.new at hrt; simp only [lift, bind_ok] at hrt
    exact (congrArg fictionet_core.rtt.Tcp.short_syn_timeout (ok_inj hrt)).symm
  rw [htc, bind_ok, hrt, bind_ok] at hs1
  obtain ⟨cg0, hcg0, -, -, -, -, -, -, -⟩ := congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
    (by simp [conn.DEFAULT_MSS_V4])
  rw [hcg0, bind_ok] at hs1
  simp only [lift, bind_ok] at hs1
  have settle (row : conn.Conn B E) :
      alive.Conn.settle_idle bR bM eR eM row =
        ok { row with incarnation.idle :=
          if (row.keep_alive_ms &&& row.user_timeout_ms) = seq.FAR then .Off else .On } := by
    unfold alive.Conn.settle_idle
    simp only [lift, bind_ok]
    split <;> rename_i h <;> simp only [h, ↓reduceIte]
  rw [settle, bind_ok] at hs1
  unfold alive.Conn.start_idle at hs1
  obtain ⟨_, _, _, _, harm, -, -, hcl_far, -, -⟩ := arm_idle_spec bR bM eR eM _
  rw [harm, bind_ok] at hs1
  obtain ⟨hka, hut, hidle⟩ := hcl_far (Or.inr hlis)
  obtain ⟨m1, hm1, -⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm1] at hs1
  have hrto_val : rt.rto.val = 1000 := by
    have hr : (RttProofs.tcp rt).rto = (RttProofs.config tc).initialRto := by rw [hrt_eq]; rfl
    have hinit : (RttProofs.config tc).initialRto = 1000 := by rw [htc_cfg]
    exact hr.trans hinit
  have htc_repr : (RttProofs.config tc).Representable := by
    rw [htc_cfg]; simp [RttSpec.Tcp.Config.Representable, RttSpec.clockLimit]
  have hrbnd : (RttProofs.tcp rt).Bounded := by
    rw [hrt_eq]; exact RttSpec.FiniteTcp.initial_bounded ⟨RttProofs.config tc, htc_val⟩ htc_repr
  have hge1000 : 1000 ≤ rt.rto.val := by omega
  have hle60000 : rt.rto.val ≤ 60000 := by omega
  obtain rfl := ok_inj hs1
  refine ⟨⟨htc_val, hrbnd, hge1000, hle60000, htc_min, hstart_eq, rfl, rfl, hsh_le, rfl, rfl,
    rfl, rfl, rfl, rfl, hidle, hka, hut, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, (by simp [conn.EcnState.OFF]), (by simp [conn.EcnState.OFF]),
    (by simp [conn.EcnState.OFF]), (by simp [conn.EcnState.OFF]), rfl,
    (by simp [conn.RecvCold.EMPTY]), rfl, rfl, rfl, rfl, rfl, htc_eq, hrto_val, hrt_sst,
    (by simp [conn.SendCold.EMPTY]), (by simp [conn.SendCold.EMPTY]), (by simp [conn.SendCold.EMPTY]), rfl, rfl, rfl⟩, rfl, rfl, by simp [conn.SendCold.EMPTY],
    by simp [conn.RecvCold.EMPTY], rfl, rfl, by
      change congestion.Cubic.INITIAL.epoch_active = false
      rw [congestion.Cubic.INITIAL], rfl⟩

theorem accept_syn_with_estimator_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (hlis : c.state = .Listen)
    (h : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    (ColdMaskSound c' ∧
    (RttProofs.config c'.rtt_config).Valid ∧
    (RttProofs.tcp c'.rtt).Bounded ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    c'.send.max_window.val ≤ 1073725440 ∧
    c'.send.window.val ≤ 1073741824 ∧
    c'.recv.edge.val - c'.recv.next.val ≤ 1073741824 ∧
    c'.recv.edge.val < seq.LIMIT.val - 1 ∧
    c'.keep_alive_from = now ∧
    c'.retrans.una_since = now ∧
    c'.outstanding_since = now ∧
    c'.last_heard = now ∧
    c'.timers.idle = seq.FAR ∧
    c'.keep_alive_at = seq.FAR ∧
    c'.user_timeout_at = seq.FAR ∧
    c'.keep_alive_owed = conn.KeepAlive.No ∧
    c'.probes_unanswered = 0#u8 ∧
    c'.opened = c.opened ∧
    c'.reopen = c.reopen ∧
    c'.nagle = c.nagle ∧
    c'.idle = (if (c.keep_alive_ms &&& c.user_timeout_ms) = seq.FAR then .Off else .On) ∧
    c'.ack_delay_ms = c.ack_delay_ms ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧
    c'.user_timeout_ms = c.user_timeout_ms ∧
    c'.settings.r2_ms = c.settings.r2_ms ∧
    c'.tos = c.tos ∧
    c'.hop_limit = c.hop_limit ∧
    c'.challenge = conn.ChallengeLimit.DEFAULT ∧
    c'.settings.algorithm = c.settings.algorithm ∧
    c'.ecn.ece_owed = false ∧
    c'.ecn.cwr_owed = false ∧
    c'.ecn.timer_hold = false ∧
    c'.ecn.reduced_until = 0#u64 ∧
    c'.karn.active = false ∧
    c'.recv_cold.urgent_signaled = false ∧
    c'.last_ack_sent = c'.recv.next ∧
    c'.agreed.send_mss.val ≤
      min (match mss with | none => (match ends.network with | .V4 _ _ => 536 | .V6 _ _ => 1220) | some m => m.val)
          (match ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match c'.agreed.stamps with | .On => 12 | .Off => 0) ∧
    (c'.agreed.stamps = .On →
      ∃ v e, seg.stamps = some (v, e) ∧ c'.ts_recent = v ∧ c'.recv_cold.ts_recent_at = now) ∧
    1000 ≤ c'.rtt_config.minimum.val ∧
    c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ c'.agreed.receive_shift.val ∧
    c'.recv.edge.val - c'.recv.next.val ≤ (lw.view c'.recv_buffer.storage).length - c'.recv_buffer.len.val ∧
    c'.retrans.probe_since = seq.FAR ∧
    c'.retrans.negative_advice_owed = false ∧
    c'.probe_answered = conn.Answered.No ∧
    c'.has_rx_ack_window = false ∧
    c'.recv.unacknowledged = 0#u8 ∧
    c'.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
    c'.rtt.rto.val = 1000 ∧
    c'.rtt.short_syn_timeout = false ∧
    c'.send_cold.ts_bytes = 0#u32 ∧
    c'.send_cold.ts_bytes_at = 0#u64 ∧
    c'.send_cold.urgent_active = false ∧
    c'.recv.urgent = c'.recv.next ∧
    (c'.agreed.scaling = conn.Scaling.On ↔ ws.isSome = true) ∧
    c'.retrans.retransmissions = 0#u8 ∧
    c'.agreed.receive_mss.val + 20 ≤ 1480 ∧
    (c'.agreed.ecn = conn.Ecn.On →
      arrive.has seg.flags arrive.ECE = ok true ∧ arrive.has seg.flags arrive.CWR = ok true) ∧
    c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
    c'.agreed.receive_shift.val =
      (match c'.agreed.scaling with
       | .On => tcpShiftFor (lw.view c'.recv_buffer.storage).length
       | .Off => 0) ∧
    c'.agreed.sack =
      (match (generalizing := false) sack_perm with
       | .Yes => conn.Sack.On
       | .No => conn.Sack.Off)) ∧ c'.rtt.estimate = none ∧
    c'.settings = c.settings ∧ c'.incarnation.tw_at_far = c.incarnation.tw_at_far ∧
    c'.recv_cold.early_fin = seq.FAR ∧
    (c'.agreed.scaling = .Off → c'.agreed.send_shift.val = 0) ∧
    -- RFC 5681 section 3.1: the window the accepted row opens with is the initial window of
    -- its SMSS, which is the send MSS, with no recovery
    (c'.congestion.mss = c'.agreed.send_mss ∧ c'.congestion.recovery = .None ∧
      c'.congestion.cwnd.val = TcpProtoSpec.initialWindow c'.congestion.mss.val ∧
      c'.congestion.ssthresh.val = 65535 * 2 ^ 14) ∧
    c'.cc.cubic.epoch_active = false := by
  unfold user.Conn.accept_syn at h
  obtain ⟨pc, hpc, -⟩ := pseudo_const_spec ends.network
  rw [hpc, bind_ok] at h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  obtain ⟨ml, hml, -⟩ := max_segment_len_spec ends.network
  rw [hml, bind_ok] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  let prepared : conn.Conn B E :=
    { c with owes := true, now := now, incarnation.ends := ends, incarnation.tx_base_sum := i4, incarnation.tx_max_len := ml }
  have initialEmpty : s1.rtt.estimate = none := by
    obtain ⟨actual, ⟨run, _⟩, empty⟩ := start_sending_full_spec bR bM eR eM lw
      prepared
    rw [hs1] at run
    have same := ok_inj run
    subst actual
    exact empty
  obtain ⟨hs1_facts, s1_settings, s1_far, _, initialMarker, _, _, initialEpoch, _⟩ :=
    start_sending_listen_readback bR bM eR eM lw prepared s1 hlis hs1
  obtain ⟨s1_rv, s1_rb, s1_rlo, s1_rhi, s1_rmin, s1_iss, s1_ends, s1_now, _,
      s1_rbs, s1_rbl, s1_kaf, s1_unas, s1_outs, s1_lh, s1_idl, s1_kaa, s1_uta, s1_kao, s1_prb,
      s1_op, s1_ro, s1_nag, s1_id, s1_ad, s1_kam, s1_utm, s1_r2m, s1_tos, s1_hl, s1_ch, s1_alg,
      s1_ece, s1_cwr, s1_th, s1_red, s1_karn, s1_urg, s1_ps, s1_nega, s1_pa, s1_hraw, s1_unack,
      s1_rcfg, s1_rto, s1_sst, s1_tsb, s1_tsba, s1_urga, s1_r1m, s1_ecn_off, s1_r2syn⟩ := hs1_facts
  obtain ⟨capacity, capacityRead, h⟩ := bind_ok_inv h
  have capacityEq : capacity = Slice.len (lw.view s1.recv_buffer.storage) := by
    unfold ring.Ring.capacity at capacityRead
    rw [lw.as_ref, bind_ok] at capacityRead
    exact (ok_inj capacityRead).symm
  obtain ⟨shift, shiftOk, shiftBound, shiftValue⟩ := shift_for_spec capacity
  rw [shiftOk, bind_ok] at h
  have hsq := fromU64U32_val seg.seq
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.seq) (by scalar_tac))
  rw [hi7, bind_ok] at h
  obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (UScalar.add_spec (x := i7) (y := 1#u64) (by scalar_tac))
  rw [hi8, bind_ok] at h
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  -- Unpack `agree` on `s1_pre` via `agree_full_spec`
  let s1_pre : conn.Conn B E :=
    { s1 with
      incarnation.last_ack_sent := i8,
      incarnation.retrans := { s1.retrans with first_handoff := .None },
      incarnation.challenge := conn.ChallengeLimit.DEFAULT,
      incarnation.recv := { s1.recv with next := i8, edge := i8, irs := i7, urgent := i8 },
      incarnation.recv_cold := { s1.recv_cold with consumed := i8 } }
  have hs2_facts := agree_full_spec bR bM eR eM s1_pre s2 mss ws seg.stamps sack_perm shift
    s1_iss shiftBound s1_karn s1_urg hs2
  have hends1 : s1_pre.ends = ends := s1_ends
  have hnow1 : s1_pre.now = now := s1_now
  rw [hends1, hnow1] at hs2_facts
  obtain ⟨s2_rcfg, s2_rtt, s2_snd, s2_rcv, s2_las, s2_kaf, s2_ret, s2_outs, s2_lh,
      s2_tm, s2_kaa, s2_uta, s2_kao, s2_prb, s2_op, s2_ro, s2_nag, s2_id, s2_ad, s2_kam, s2_utm,
      s2_tos, s2_hl, s2_ch, s2_cc, s2_ecn, s2_karn, s2_urg, s2_rs, s2_cgwf, s2_smss, s2_stamps,
      s2_sc, s2_pa, s2_hraw, s2_scaling, s2_receive_mss, s2_agreed_ecn, s2_receive_shift, s2_settings, s2_buffer, s2_far, agreedMarker,
      s2_sack⟩ := hs2_facts
  -- Unpack ECN + `refresh_cold_mask` + `offer_window`!
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  obtain ⟨b1, hb1⟩ : ∃ b1 : Bool, arrive.has seg.flags arrive.ECE = ok b1 :=
    ⟨_, by unfold arrive.has; simp only [lift, bind_ok]; rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b2 : Bool, arrive.has seg.flags arrive.CWR = ok b2 :=
    ⟨_, by unfold arrive.has; simp only [lift, bind_ok]; rfl⟩
  rw [hb1, bind_ok, hb2, bind_ok] at h
  let a : conn.Agreed := if (b && b1) && b2 then { s2.agreed with ecn := .On } else s2.agreed
  have ha_step : (if (b && b1) && b2 then ok { s2.agreed with ecn := .On } else ok s2.agreed) = ok a := by
    dsimp only [a]; split <;> rfl
  rw [ha_step, bind_ok] at h
  have ha_mss : a.send_mss = s2.agreed.send_mss := by dsimp only [a]; split <;> rfl
  have ha_rs : a.receive_shift = s2.agreed.receive_shift := by dsimp only [a]; split <;> rfl
  have shiftBoundA : a.receive_shift.val ≤ 14 := by rw [ha_rs]; exact s2_rs
  have ha_st : a.stamps = s2.agreed.stamps := by dsimp only [a]; split <;> rfl
  have ha_sc : a.scaling = s2.agreed.scaling := by dsimp only [a]; split <;> rfl
  have ha_sk : a.sack = s2.agreed.sack := by dsimp only [a]; split <;> rfl
  have receiveMss : a.receive_mss = s2.agreed.receive_mss := by
    dsimp only [a]
    split <;> rfl
  have negotiated (enabled : a.ecn = conn.Ecn.On) : b1 = true ∧ b2 = true := by
    dsimp only [a] at enabled
    split at enabled
    · rename_i flags
      simp only [Bool.and_eq_true] at flags
      exact ⟨flags.1.2, flags.2⟩
    · have ecnOff : s2.agreed.ecn = conn.Ecn.Off := s2_agreed_ecn.trans s1_ecn_off
      rw [ecnOff] at enabled
      cases enabled
  let i9 := core.convert.num.FromU64U16.from seg.window
  have hi9 : i9.val = seg.window.val := fromU64U16_val seg.window
  let accepted : conn.Conn B E :=
    { s2 with
      incarnation.agreed := a, incarnation.state := .SynReceived,
      incarnation.send := { s2.send with window := i9, wl1 := s2.recv.irs, max_window := i9 } }
  obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM accepted
  have hcms_m := refresh_cold_mask_sound bR bM eR eM accepted m hm
  rw [hm, bind_ok] at h
  have hbuf0 : s2.recv_buffer.len.val ≤ (lw.view s2.recv_buffer.storage).length := by
    rw [s2_buffer]
    change s1.recv_buffer.len.val ≤ _
    rw [s1_rbl]
    exact Nat.zero_le _
  have nextBound : i8.val ≤ 8589934592 := by
    have one : (1#u64 : U64).val = 1 := rfl
    have seqBound : seg.seq.val < 2 ^ 32 := seg.seq.hBounds
    clear * - hi8v hi7v hsq hcyc seqBound one
    omega
  have hnxt0 : s2.recv.next.val + 65535 ≤ U64.max := by
    rw [s2_rcv]
    change i8.val + 65535 ≤ U64.max
    rw [U64.max_eq]
    omega
  let s3 : conn.Conn B E := { accepted with incarnation.cold_mask := m }
  obtain ⟨edge', hoff, _, hedge, room⟩ := offer_syn_window_bounds bR bM eR eM lw s3 hbuf0 hnxt0
  have hed_room : edge'.val - i8.val ≤ (lw.view s1.recv_buffer.storage).length := by
    change edge'.val - s2.recv.next.val ≤
      (lw.view s2.recv_buffer.storage).length - s2.recv_buffer.len.val at room
    rw [s2_rcv, s2_buffer] at room
    exact room.trans (Nat.sub_le _ _)
  have edgeBound : edge'.val ≤ i8.val + 65535 := by
    change edge'.val ≤ s2.recv.next.val + 65535 at hedge
    rw [s2_rcv] at hedge
    exact hedge
  have hedge_diff_raw : edge'.val - i8.val ≤ 65535 := by
    clear * - edgeBound
    omega
  have hedge_diff_sh : edge'.val - i8.val ≤ 65535 * 2 ^ a.receive_shift.val := by
    have positive : 1 ≤ 2 ^ a.receive_shift.val := Nat.pow_pos (by decide)
    have bound := Nat.mul_le_mul_left 65535 positive
    rw [Nat.mul_one] at bound
    exact hedge_diff_raw.trans bound
  have hedge_diff : edge'.val - i8.val ≤ 1073741824 := by
    omega
  have hedge_lim : edge'.val < seq.LIMIT.val - 1 := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
    clear * - edgeBound nextBound hlim
    omega
  rw [hoff, bind_ok] at h
  obtain rfl := ok_inj h
  have hwnd_le : seg.window.val < 65536 := seg.window.hBounds
  refine ⟨⟨hcms_m,
    by rw [s2_rcfg]; exact s1_rv,
    by rw [s2_rtt]; exact s1_rb,
    by rw [s2_rtt]; exact s1_rlo,
    by rw [s2_rtt]; exact s1_rhi,
    s2_cgwf,
    by show i9.val ≤ 1073725440; omega,
    by show i9.val ≤ 1073741824; omega,
    by show edge'.val - s2.recv.next.val ≤ 1073741824; rw [s2_rcv]; exact hedge_diff,
    hedge_lim,
    by rw [s2_kaf]; exact s1_kaf,
    by rw [s2_ret]; exact s1_unas,
    by rw [s2_outs]; exact s1_outs,
    by rw [s2_lh]; exact s1_lh,
    by rw [s2_tm]; exact s1_idl,
    by rw [s2_kaa]; exact s1_kaa,
    by rw [s2_uta]; exact s1_uta,
    by rw [s2_kao]; exact s1_kao,
    by rw [s2_prb]; exact s1_prb,
    by rw [s2_op]; exact s1_op,
    by rw [s2_ro]; exact s1_ro,
    by rw [s2_nag]; exact s1_nag,
    by rw [s2_id]; exact s1_id,
    by rw [s2_ad]; exact s1_ad,
    by rw [s2_kam]; exact s1_kam,
    by rw [s2_utm]; exact s1_utm,
    by rw [s2_settings]; exact s1_r2m,
    by rw [s2_tos]; exact s1_tos,
    by rw [s2_hl]; exact s1_hl,
    s2_ch,
    by rw [s2_settings]; exact s1_alg,
    by rw [s2_ecn]; exact s1_ece,
    by rw [s2_ecn]; exact s1_cwr,
    by rw [s2_ecn]; exact s1_th,
    by rw [s2_ecn]; exact s1_red,
    s2_karn,
    s2_urg,
    by show s2.last_ack_sent = s2.recv.next; rw [s2_las, s2_rcv],
    by
      show a.send_mss.val ≤ _
      rw [ha_mss, ha_st]
      clear *- s2_smss
      cases mss <;> cases hn : ends.network <;> cases hs : s2.agreed.stamps <;>
        simpa [hn, hs, optPeerMss, netMaxMss, stampsOptLen] using s2_smss,
    fun hon => s2_stamps (by rwa [← ha_st]),
    by rw [s2_rcfg]; exact s1_rmin,
    by show edge'.val - s2.recv.next.val ≤ 65535 * 2 ^ a.receive_shift.val; rw [s2_rcv]; exact hedge_diff_sh,
    by show edge'.val - s2.recv.next.val ≤ (lw.view s2.recv_buffer.storage).length - s2.recv_buffer.len.val
       rw [s2_rcv, s2_buffer]; dsimp only [s1_pre]; rw [s1_rbl]
       have hz : (0#usize : Usize).val = 0 := rfl
       rw [hz, Nat.sub_zero]; exact hed_room,
    by rw [s2_ret]; exact s1_ps,
    by rw [s2_ret]; exact s1_nega,
    by rw [s2_pa]; exact s1_pa,
    by rw [s2_hraw]; exact s1_hraw,
    by show s2.recv.unacknowledged = 0#u8; rw [s2_rcv]; exact s1_unack,
    by rw [s2_rcfg]; exact s1_rcfg,
    by rw [s2_rtt]; exact s1_rto,
    by rw [s2_rtt]; exact s1_sst,
    by rw [s2_sc]; exact s1_tsb,
    by rw [s2_sc]; exact s1_tsba,
    by rw [s2_sc]; exact s1_urga,
    by show s2.recv.urgent = s2.recv.next; rw [s2_rcv],
    by show a.scaling = conn.Scaling.On ↔ ws.isSome = true; rw [ha_sc]; exact s2_scaling,
    by rw [s2_ret]; exact s1_r1m,
    by
      change a.receive_mss.val + 20 ≤ 1480
      rw [receiveMss, s2_receive_mss]
      have bound (net : fictionet_proto_tcp.segment.Network) : netMaxMss net + 20 ≤ 1480 := by
        cases net <;> simp [netMaxMss]
      exact bound ends.network,
    fun enabled => by
      obtain ⟨ece, cwr⟩ := negotiated enabled
      refine ⟨?_, ?_⟩
      · rwa [ece] at hb1
      · rwa [cwr] at hb2,
    by rw [s2_ret]; exact s1_r2syn,
    by
      change a.receive_shift.val =
        (match a.scaling with
         | .On => tcpShiftFor (lw.view s2.recv_buffer.storage).length
         | .Off => 0)
      rw [ha_rs, ha_sc, s2_receive_shift, s2_buffer]
      dsimp only [s1_pre]
      cases scaling : s2.agreed.scaling <;>
        simp [scaling, shiftValue, capacityEq, Slice.len_val],
    by show a.sack = _; rw [ha_sk]; exact s2_sack⟩, ?_⟩
  have ha_ss : a.send_shift = s2.agreed.send_shift := by dsimp only [a]; split <;> rfl
  refine ⟨?_, s2_settings.trans s1_settings, s2_far.trans s1_far, agreedMarker.trans initialMarker,
    fun off => ?_, ?_, ?_⟩
  · change s2.rtt.estimate = none
    rw [s2_rtt]
    exact initialEmpty
  · change a.scaling = .Off at off
    change a.send_shift.val = 0
    rw [ha_ss]
    rw [ha_sc] at off
    exact agree_shift_off bR bM eR eM s1_pre s2 mss ws seg.stamps sack_perm shift hs2 off
  · -- `agree` opens the congestion state with the send MSS and the initial window; the
    -- writes after it touch neither the congestion state nor the send MSS
    obtain ⟨s2', ⟨agreeRun, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        congMss, -, congRecovery, -, -, -, -⟩, -, ⟨-, -, congWindow⟩, -, congSs, -⟩ :=
      TcpLayerTopHandshakeConnOps.agree_full_spec bR bM eR eM s1_pre mss ws seg.stamps sack_perm
        shift shiftBound
    have same : s2' = s2 := ok_inj (agreeRun.symm.trans hs2)
    rw [same] at congMss congRecovery congWindow congSs
    -- `agree` runs before the row leaves LISTEN (user.rs `accept_syn`), so not on a SYN-SENT
    -- row whose SYN was resent: the window opens at the initial window
    obtain ⟨s1', s1Run, s1State, -⟩ :=
      TcpLayerTopHandshakeConnOps.start_sending_spec bR bM eR eM lw prepared
    obtain rfl := ok_inj (s1Run.symm.trans hs1)
    have notResent : ¬ (s1_pre.incarnation.state = .SynSent ∧
        s1_pre.incarnation.congestion.recovery = .Timeout) := by
      intro h0
      have st : s1'.state = .SynSent := h0.1
      rw [s1State] at st
      change c.state = .SynSent at st
      rw [hlis] at st
      cases st
    show s2.congestion.mss = a.send_mss ∧ s2.congestion.recovery = .None ∧
      s2.congestion.cwnd.val = TcpProtoSpec.initialWindow s2.congestion.mss.val ∧
      s2.congestion.ssthresh.val = 65535 * 2 ^ 14
    exact ⟨congMss.trans ha_mss.symm, congRecovery, congWindow notResent, congSs⟩
  · change s2.cc.cubic.epoch_active = false
    rw [s2_cc]
    exact initialEpoch

theorem accept_syn_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (hlis : c.state = .Listen)
    (h : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    ColdMaskSound c' ∧
    (RttProofs.config c'.rtt_config).Valid ∧
    (RttProofs.tcp c'.rtt).Bounded ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    c'.send.max_window.val ≤ 1073725440 ∧
    c'.send.window.val ≤ 1073741824 ∧
    c'.recv.edge.val - c'.recv.next.val ≤ 1073741824 ∧
    c'.recv.edge.val < seq.LIMIT.val - 1 ∧
    c'.keep_alive_from = now ∧
    c'.retrans.una_since = now ∧
    c'.outstanding_since = now ∧
    c'.last_heard = now ∧
    c'.timers.idle = seq.FAR ∧
    c'.keep_alive_at = seq.FAR ∧
    c'.user_timeout_at = seq.FAR ∧
    c'.keep_alive_owed = conn.KeepAlive.No ∧
    c'.probes_unanswered = 0#u8 ∧
    c'.opened = c.opened ∧
    c'.reopen = c.reopen ∧
    c'.nagle = c.nagle ∧
    c'.idle = (if (c.keep_alive_ms &&& c.user_timeout_ms) = seq.FAR then .Off else .On) ∧
    c'.ack_delay_ms = c.ack_delay_ms ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧
    c'.user_timeout_ms = c.user_timeout_ms ∧
    c'.settings.r2_ms = c.settings.r2_ms ∧
    c'.tos = c.tos ∧
    c'.hop_limit = c.hop_limit ∧
    c'.challenge = conn.ChallengeLimit.DEFAULT ∧
    c'.settings.algorithm = c.settings.algorithm ∧
    c'.ecn.ece_owed = false ∧
    c'.ecn.cwr_owed = false ∧
    c'.ecn.timer_hold = false ∧
    c'.ecn.reduced_until = 0#u64 ∧
    c'.karn.active = false ∧
    c'.recv_cold.urgent_signaled = false ∧
    c'.last_ack_sent = c'.recv.next ∧
    c'.agreed.send_mss.val ≤
      min (match mss with | none => (match ends.network with | .V4 _ _ => 536 | .V6 _ _ => 1220) | some m => m.val)
          (match ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
        (match c'.agreed.stamps with | .On => 12 | .Off => 0) ∧
    (c'.agreed.stamps = .On →
      ∃ v e, seg.stamps = some (v, e) ∧ c'.ts_recent = v ∧ c'.recv_cold.ts_recent_at = now) ∧
    1000 ≤ c'.rtt_config.minimum.val ∧
    c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ c'.agreed.receive_shift.val ∧
    c'.recv.edge.val - c'.recv.next.val ≤ (lw.view c'.recv_buffer.storage).length - c'.recv_buffer.len.val ∧
    c'.retrans.probe_since = seq.FAR ∧
    c'.retrans.negative_advice_owed = false ∧
    c'.probe_answered = conn.Answered.No ∧
    c'.has_rx_ack_window = false ∧
    c'.recv.unacknowledged = 0#u8 ∧
    c'.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
    c'.rtt.rto.val = 1000 ∧
    c'.rtt.short_syn_timeout = false ∧
    c'.send_cold.ts_bytes = 0#u32 ∧
    c'.send_cold.ts_bytes_at = 0#u64 ∧
    c'.send_cold.urgent_active = false ∧
    c'.recv.urgent = c'.recv.next ∧
    (c'.agreed.scaling = conn.Scaling.On ↔ ws.isSome = true) ∧
    c'.retrans.retransmissions = 0#u8 ∧
    c'.agreed.receive_mss.val + 20 ≤ 1480 ∧
    (c'.agreed.ecn = conn.Ecn.On →
      arrive.has seg.flags arrive.ECE = ok true ∧ arrive.has seg.flags arrive.CWR = ok true) ∧
    c'.retrans.r2_syn_ms = c.retrans.r2_syn_ms ∧
    c'.agreed.receive_shift.val =
      (match c'.agreed.scaling with
       | .On => tcpShiftFor (lw.view c'.recv_buffer.storage).length
       | .Off => 0) ∧
    c'.agreed.sack =
      (match (generalizing := false) sack_perm with
       | .Yes => conn.Sack.On
       | .No => conn.Sack.Off) := by
  exact (accept_syn_with_estimator_spec bR bM eR eM lw c c' mss ws sack_perm seg ends now hlis h).1

/-- An accepted SYN starts without a probe mark or first handoff and uses
SACK repair only when SACK was negotiated. -/
theorem accept_syn_retrans_and_repair {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (listen : c.state = .Listen)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack seg ends now = ok c') :
    c'.retrans.probe_seen = false ∧ c'.retrans.probe_at = seq.FAR ∧ c'.retrans.first_handoff = .None ∧
    (c'.congestion.repair = .Sack → c'.agreed.sack = .On) := by
  unfold user.Conn.accept_syn at run
  iterate 6 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨initial, initialRun, run⟩ := bind_ok_inv run
  obtain ⟨facts, _, _, _, _, cleared, handoff, _, probeAt⟩ :=
    start_sending_listen_readback bR bM eR eM lw _ initial (by exact listen) initialRun
  obtain ⟨_, _, _, _, _, iss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, karn, urgent, _⟩ := facts
  obtain ⟨capacity, _, run⟩ := bind_ok_inv run
  obtain ⟨shift, shiftRead, shiftBound, _⟩ := shift_for_spec capacity
  rw [shiftRead, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨irs, _, run⟩ := bind_ok_inv run
  obtain ⟨next, _, run⟩ := bind_ok_inv run
  obtain ⟨agreed, agreeRun, run⟩ := bind_ok_inv run
  let beforeAgree : conn.Conn B E :=
    { initial with
      incarnation.last_ack_sent := next,
      incarnation.retrans := { initial.retrans with first_handoff := .None },
      incarnation.challenge := conn.ChallengeLimit.DEFAULT,
      incarnation.recv := { initial.recv with next, edge := next, irs, urgent := next },
      incarnation.recv_cold := { initial.recv_cold with consumed := next } }
  obtain ⟨_, _, _, _, _, _, retrans, _⟩ :=
    agree_full_spec bR bM eR eM beforeAgree agreed mss ws seg.stamps sack shift iss shiftBound karn urgent agreeRun
  have repair := TcpLayerTopHandshakeConnOps.agree_repair_sack_sync bR bM eR eM shiftBound agreeRun
  obtain ⟨ecn, _, run⟩ := bind_ok_inv run
  obtain ⟨ece, _, run⟩ := bind_ok_inv run
  obtain ⟨cwr, _, run⟩ := bind_ok_inv run
  let negotiated : conn.Agreed :=
    if (ecn && ece) && cwr then { agreed.agreed with ecn := .On } else agreed.agreed
  have hnegotiated :
      (if (ecn && ece) && cwr then ok { agreed.agreed with ecn := .On } else ok agreed.agreed) =
        ok negotiated := by
    dsimp only [negotiated]; split <;> rfl
  rw [hnegotiated, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨masked, maskRun, run⟩ := bind_ok_inv run
  obtain ⟨offered, offerRun, run⟩ := bind_ok_inv run
  obtain rfl := ok_inj run
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ masked maskRun
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ offered offerRun
  change agreed.retrans.probe_seen = false ∧ agreed.retrans.probe_at = seq.FAR ∧
    agreed.retrans.first_handoff = .None ∧
    (agreed.congestion.repair = .Sack → negotiated.sack = .On)
  have sackKept : negotiated.sack = agreed.agreed.sack := by
    dsimp only [negotiated]; split <;> rfl
  rw [sackKept]
  exact ⟨by rw [retrans]; exact cleared, by rw [retrans]; exact probeAt, by rw [retrans], repair⟩

/-- `accept_syn` keeps the LISTEN row's recorded persist probe position. -/
theorem accept_syn_probe_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (listen : c.state = .Listen)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack seg ends now = ok c') :
    c'.retrans.probe_at = c.retrans.probe_at := by
  unfold user.Conn.accept_syn at run
  iterate 6 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨initial, initialRun, run⟩ := bind_ok_inv run
  have kept := start_sending_probe_at bR bM eR eM lw _ initial (by exact listen) initialRun
  obtain ⟨facts, _, _, _, _, _, _, _⟩ :=
    start_sending_listen_readback bR bM eR eM lw _ initial (by exact listen) initialRun
  obtain ⟨_, _, _, _, _, iss, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, karn, urgent, _⟩ := facts
  obtain ⟨capacity, _, run⟩ := bind_ok_inv run
  obtain ⟨shift, shiftRead, shiftBound, _⟩ := shift_for_spec capacity
  rw [shiftRead, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨irs, _, run⟩ := bind_ok_inv run
  obtain ⟨next, _, run⟩ := bind_ok_inv run
  obtain ⟨agreed, agreeRun, run⟩ := bind_ok_inv run
  let beforeAgree : conn.Conn B E :=
    { initial with
      incarnation.last_ack_sent := next,
      incarnation.retrans := { initial.retrans with first_handoff := .None },
      incarnation.challenge := conn.ChallengeLimit.DEFAULT,
      incarnation.recv := { initial.recv with next, edge := next, irs, urgent := next },
      incarnation.recv_cold := { initial.recv_cold with consumed := next } }
  obtain ⟨_, _, _, _, _, _, retrans, _⟩ :=
    agree_full_spec bR bM eR eM beforeAgree agreed mss ws seg.stamps sack shift iss shiftBound karn urgent agreeRun
  obtain ⟨ecn, _, run⟩ := bind_ok_inv run
  obtain ⟨ece, _, run⟩ := bind_ok_inv run
  obtain ⟨cwr, _, run⟩ := bind_ok_inv run
  let negotiated : conn.Agreed :=
    if (ecn && ece) && cwr then { agreed.agreed with ecn := .On } else agreed.agreed
  have hnegotiated :
      (if (ecn && ece) && cwr then ok { agreed.agreed with ecn := .On } else ok agreed.agreed) =
        ok negotiated := by
    dsimp only [negotiated]; split <;> rfl
  rw [hnegotiated, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨masked, maskRun, run⟩ := bind_ok_inv run
  obtain ⟨offered, offerRun, run⟩ := bind_ok_inv run
  obtain rfl := ok_inj run
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ masked maskRun
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ offered offerRun
  change agreed.retrans.probe_at = c.retrans.probe_at
  rw [retrans]; exact kept

/-- An accepted SYN turns scaling on only with the peer's Window Scale option, and then the
send shift is that option clamped to 14 (RFC 7323 sections 2.2, 2.3). -/
theorem accept_syn_shift_on {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (_lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (_listen : c.state = .Listen)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack seg ends now = ok c') :
    c'.agreed.scaling = .On → ∃ sh : U8, ws = some sh ∧ c'.agreed.send_shift.val = min sh.val 14 := by
  unfold user.Conn.accept_syn at run
  iterate 6 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨initial, initialRun, run⟩ := bind_ok_inv run
  obtain ⟨capacity, _, run⟩ := bind_ok_inv run
  obtain ⟨shift, shiftRead, shiftBound, _⟩ := shift_for_spec capacity
  rw [shiftRead, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨irs, _, run⟩ := bind_ok_inv run
  obtain ⟨next, _, run⟩ := bind_ok_inv run
  obtain ⟨agreed, agreeRun, run⟩ := bind_ok_inv run
  have hon := agree_shift_on bR bM eR eM _ agreed mss ws seg.stamps sack shift agreeRun
  obtain ⟨ecn, _, run⟩ := bind_ok_inv run
  obtain ⟨ece, _, run⟩ := bind_ok_inv run
  obtain ⟨cwr, _, run⟩ := bind_ok_inv run
  let negotiated : conn.Agreed :=
    if (ecn && ece) && cwr then { agreed.agreed with ecn := .On } else agreed.agreed
  have hnegotiated :
      (if (ecn && ece) && cwr then ok { agreed.agreed with ecn := .On } else ok agreed.agreed) =
        ok negotiated := by
    dsimp only [negotiated]; split <;> rfl
  rw [hnegotiated, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨masked, maskRun, run⟩ := bind_ok_inv run
  obtain ⟨offered, offerRun, run⟩ := bind_ok_inv run
  obtain rfl := ok_inj run
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ masked maskRun
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ offered offerRun
  change negotiated.scaling = .On → ∃ sh : U8, ws = some sh ∧ negotiated.send_shift.val = min sh.val 14
  have hsc : negotiated.scaling = agreed.agreed.scaling := by dsimp only [negotiated]; split <;> rfl
  have hss : negotiated.send_shift = agreed.agreed.send_shift := by
    dsimp only [negotiated]; split <;> rfl
  rw [hsc, hss]
  exact hon

/-- The native accepted row has zero send MSS when its incoming MSS cannot
cover the header and the listener's negotiated Timestamp options. -/
theorem accept_syn_zero_of_header {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (listen : c.state = .Listen)
    (small : mss.val + 20 ≤ synHdrSize (c.settings.offer_timestamps && seg.stamps.isSome))
    (run : user.Conn.accept_syn bR bM eR eM c (some mss) ws sack seg ends now = ok c') :
    c'.agreed.send_mss = 0#u64 := by
  unfold user.Conn.accept_syn at run
  iterate 6 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨initial, initialRun, run⟩ := bind_ok_inv run
  obtain ⟨_, settings, _, current, _, _, _⟩ := start_sending_listen_readback bR bM eR eM lw _ initial (by exact listen) initialRun
  have offer : TcpLayerUser.connSynTimestampOffer initial = c.settings.offer_timestamps := by
    unfold TcpLayerUser.connSynTimestampOffer
    rw [current]
    exact congrArg conn.Settings.offer_timestamps settings
  iterate 5 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨agreed, agreeRun, run⟩ := bind_ok_inv run
  have readMss := (TcpLayerTier1.agree_parts bR bM eR eM _ _ _ _ _ _ agreed agreeRun).1
  have exactMss := TcpLayerTier1.send_mss_for_val bR bM eR eM _ _ _ _ readMss
  change agreed.agreed.send_mss.val = min (min mss.val _) initial.send_cold.path_mss.val -
    (if TcpLayerUser.connSynTimestampOffer initial && seg.stamps.isSome then 12 else 0) at exactMss
  rw [offer] at exactMss
  have noMss : agreed.agreed.send_mss = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [exactMss]
    have cap (limit path : Nat) : min (min mss.val limit) path ≤ mss.val :=
      (Nat.min_le_left _ _).trans (Nat.min_le_left _ _)
    have capped := cap (TcpLayerTier1.ownMss initial.ends.network) initial.send_cold.path_mss.val
    cases stamp : c.settings.offer_timestamps && seg.stamps.isSome <;>
      simp only [stamp, synHdrSize, fixedHeaderLen, Bool.false_eq_true, ↓reduceIte] at small ⊢
    all_goals exact Nat.sub_eq_zero_of_le (by clear * - capped small; omega)
  iterate 4 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  rename_i finalAgreement finalAgreementRun
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨armed, armRun, run⟩ := bind_ok_inv run
  obtain ⟨offered, offerRun, run⟩ := bind_ok_inv run
  obtain rfl := ok_inj run
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ armed armRun
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ _ offerRun
  change finalAgreement.send_mss = 0#u64
  split at finalAgreementRun <;> obtain rfl := ok_inj finalAgreementRun <;> exact noMss

/-- An accepted SYN agrees Timestamps exactly when the listener's setting offers them and the
SYN carried the option (RFC 7323 section 3.2; `agree` reads `syn_timestamp_offer`, the
setting, since `start_sending` leaves the offer `Current`). -/
theorem accept_syn_stamps {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (listen : c.state = .Listen)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack seg ends now = ok c') :
    (match c'.agreed.stamps with | .On => true | .Off => false) =
      (c.settings.offer_timestamps && seg.stamps.isSome) := by
  unfold user.Conn.accept_syn at run
  iterate 6 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨initial, initialRun, run⟩ := bind_ok_inv run
  obtain ⟨_, settings, _, current, _, _, _⟩ := start_sending_listen_readback bR bM eR eM lw _ initial (by exact listen) initialRun
  have offer : TcpLayerUser.connSynTimestampOffer initial = c.settings.offer_timestamps := by
    unfold TcpLayerUser.connSynTimestampOffer
    rw [current]
    exact congrArg conn.Settings.offer_timestamps settings
  iterate 5 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨agreed, agreeRun, run⟩ := bind_ok_inv run
  obtain ⟨-, hoff, hon⟩ := TcpLayerTier1.agree_parts bR bM eR eM _ _ _ _ _ _ agreed agreeRun
  have hst : (match agreed.agreed.stamps with | .On => true | .Off => false) =
      (c.settings.offer_timestamps && seg.stamps.isSome) := by
    cases ho : c.settings.offer_timestamps
    · have h := (hoff (by rw [← ho, ← offer]; rfl)).1
      change agreed.incarnation.agreed.stamps = .Off at h
      change (match agreed.incarnation.agreed.stamps with | .On => true | .Off => false) = _
      rw [h]; rfl
    · obtain ⟨hn, hs⟩ := hon (by rw [← ho, ← offer]; rfl)
      change (match agreed.incarnation.agreed.stamps with | .On => true | .Off => false) = _
      cases hss : seg.stamps with
      | none => rw [hn hss]; rfl
      | some p => rw [(hs p.1 p.2 hss).1]; rfl
  iterate 4 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  rename_i finalAgreement finalAgreementRun
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨armed, armRun, run⟩ := bind_ok_inv run
  obtain ⟨offered, offerRun, run⟩ := bind_ok_inv run
  obtain rfl := ok_inj run
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ armed armRun
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ _ offerRun
  change (match finalAgreement.stamps with | .On => true | .Off => false) = _
  split at finalAgreementRun <;> obtain rfl := ok_inj finalAgreementRun <;> exact hst

/-- A rejected MSS on an ordinary passive SYN returns the provisional
connection to the listener and uses the segment's native reset reply. -/
theorem listen_zero_mss_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row accepted : conn.Conn B E) (key : Array U8 32#usize)
    (mss : Option U16) (ws : Option U8) (sack : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) (offset : U32) (reply : arrive.Reply)
    (rst : (seg.flags &&& arrive.RST) = 0#u8)
    (ack : (seg.flags &&& arrive.ACK) = 0#u8)
    (syn : (seg.flags &&& arrive.SYN) != 0#u8)
    (timestampOffset : ts_offset key ends = ok offset)
    (acceptedRun : user.Conn.accept_syn bR bM eR eM row mss ws sack seg ends now = ok accepted)
    (state : accepted.incarnation.state = .SynReceived)
    (passive : accepted.incarnation.opened = .Passive)
    (ordinary : accepted.reopen.from_tw = false)
    (zero : accepted.agreed.send_mss = 0#u64)
    (emptySend : accepted.send_buffer.len = 0#usize)
    (replyRun : arrive.reset_for seg = ok reply) :
    ∃ final : conn.Conn B E,
      listen bR bM eR eM row key mss ws sack seg ends now = ok (reply, final) ∧
      final.incarnation.state = .Listen ∧ final.settings = accepted.settings ∧
      final.now = accepted.now ∧ final.generation = accepted.generation ∧
      final.bound = accepted.bound ∧ final.reports = accepted.reports ∧
      final.incarnation.ends = accepted.incarnation.ends ∧ final.changed = true ∧
      final.incarnation.timers.wake = seq.FAR ∧ ColdMaskSound final ∧
      final.reopen.from_tw = false ∧ final.reopen.saved = none ∧
      ∃ restored : conn.Conn B E, ∃ mask : U8,
        arrive.Conn.listen_again bR bM eR eM
          { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } } = ok restored ∧
        final = { restored with incarnation.cold_mask := mask, changed := true } ∧
        (mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  let stamped : conn.Conn B E :=
    { accepted with incarnation.send_cold := { accepted.send_cold with ts_offset := offset } }
  have stampedState : stamped.incarnation.state = .SynReceived := state
  have stampedPassive : stamped.incarnation.opened = .Passive := passive
  have sameState : ({ stamped with incarnation.state := .SynReceived, incarnation.opened := .Passive } : conn.Conn B E) = stamped := by
    rw [← stampedState, ← stampedPassive]
  have stampedOrdinary : stamped.reopen.from_tw = false := ordinary
  obtain ⟨rs, listener, _, returned, shape, clearDeferred, wake, ordinaryAfter, noSaved⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM stamped
  obtain ⟨mask, refreshed, sameDeferred⟩ :=
    TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM listener
  let final : conn.Conn B E := { listener with incarnation.cold_mask := mask, changed := true }
  have runReset : arrive.Conn.reset bR bM eR eM stamped = ok final := by
    unfold arrive.Conn.reset
    simp only [stampedState, TcpLayerTier1.reopen_has_saved_eq, stampedOrdinary,
      bind_ok, uncurry_apply_pair, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      stampedPassive, sameState]
    have stampedEmpty : stamped.send_buffer.len = 0#usize := emptySend
    have noQueue : ¬ (UScalar.cast .U64 stamped.send_buffer.len > 0#u64) := by
      have hv : (UScalar.cast .U64 stamped.send_buffer.len).val = 0 := by
        rw [UScalar.cast_val_eq, stampedEmpty]; simp
      intro hgt
      scalar_tac
    rw [returned]
    simp only [lift, bind_ok, noQueue, ↓reduceIte]
    rw [refreshed, bind_ok]
  have native : listen bR bM eR eM row key mss ws sack seg ends now = ok (reply, final) := by
    rw [(listen_spec bR bM eR eM row key mss ws sack seg ends now).2.2.1 rst ack syn,
      timestampOffset, bind_ok, acceptedRun, bind_ok]
    simp only [zero, ↓reduceIte]
    change (do let updated ← arrive.Conn.reset bR bM eR eM stamped
               let response ← arrive.reset_for seg
               ok (response, updated)) = ok (reply, final)
    rw [runReset, bind_ok, replyRun, bind_ok]
  have sound := refresh_cold_mask_sound bR bM eR eM listener mask refreshed
  have noDeferred : (mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    simpa only [UScalar.val_and, clearDeferred] using congrArg UScalar.val sameDeferred
  refine ⟨final, native, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, wake, sound, ?_, ?_,
    listener, mask, returned, rfl, noDeferred⟩ <;> dsimp only [final]
  all_goals rw [shape]
  all_goals first | exact ordinaryAfter | exact noSaved

#print axioms accept_syn_with_estimator_spec
#print axioms accept_syn_retrans_and_repair
#print axioms accept_syn_zero_of_header
#print axioms listen_zero_mss_readback

end TcpLayerTopHandshakeListenSynTrace
