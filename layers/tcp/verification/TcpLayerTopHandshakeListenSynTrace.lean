import TcpLayerTopHandshakeArriveDispatch
import TcpLayerTopHandshakeArriveIcmp
import TcpLayerTopHandshakeTrace
import TcpSegment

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
open TcpLayerTopHandshakeArriveIcmp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeListenSynTrace

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## `ListenClean` (aligned with Micro-Bundle 2G `RowMatchesInc.listen_sync`) -/

def ListenEntryOk {M : Type} (bound : conn.Bound) : Entry M → Prop
  | .user _ c =>
    match c with
    | .openPassive la => la = boundToAddr bound
    | .status | .setNagle _ | .setCubic _ | .setR2 _ | .setUserTimeout _
    | .setKeepAlive _ _ | .setReports _ | .setDiffserv _ | .setTtl _ => True
    | _ => False
  | .refused _ c _ =>
    match c with
    | .openActive .. | .openPassive .. => False
    | _ => True
  | _ => False

def ListenClean (l : List (CallsEv Msg)) (nm : Nat) (bound : conn.Bound) (inc : Inc Msg) : Prop :=
  inc.proto = [] ∧
  (∀ e ∈ inc.log, e.addressed = false ∧ e.ends = none) ∧
  (∀ e ∈ entries inc.log, ListenEntryOk bound e) ∧
  (∀ x ∈ (subLog nm (toHostLog l)).drop ((subLog nm (toHostLog l)).length - inc.own.length),
    x.pair = none)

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
    {prev b inc : Inc M}
    (hfol1 : Follows none prev.toConn b.toConn ∨ ∃ p0, Follows (some p0) prev.toConn b.toConn)
    (hfol2 : Follows (some prev.toConn) b.toConn inc.toConn)
    (hprev_ok : prev.Ok cfgOf secret tolPpm cfg)
    (hres : inc.start = .resumed) :
    inc.proto ≠ [] := by
  obtain ⟨-, hns2, hm2⟩ := hfol2
  rw [show inc.toConn.start = .resumed from hres] at hns2 hm2
  obtain ⟨prev', hprev_eq, hcar_inc, -⟩ := hm2
  obtain rfl := Option.some.inj hprev_eq
  have hb_reop : b.start = .reopened := by
    unfold nextStart at hns2
    cases hgl : b.toConn.proto.getLast? with
    | none => rw [hgl] at hns2; cases hns2
    | some e =>
      rw [hgl] at hns2
      cases e with
      | received x =>
        dsimp only at hns2
        by_cases htl : x.d.action = .toListen
        · simp only [htl, ↓reduceIte] at hns2
          cases hbs : b.start <;> simp [hbs, Inc.toConn] at hns2
          rfl
        · simp only [htl, ↓reduceIte] at hns2
          by_cases hrp : x.d.action = .reopen <;> simp [hrp] at hns2
      | _ => cases hns2
  have hfol1' : b.toConn.start = nextStart prev.toConn ∧
      ∃ x y m, prev.toConn.log.getLast? = some (.entry (.received x m)) ∧
        b.toConn.carried = [.entry (.received y m)] := by
    rcases hfol1 with h1 | ⟨_, h1⟩
    · obtain ⟨-, hns1, hm1⟩ := h1
      have hst1 : b.toConn.start = .reopened := hb_reop
      rw [hst1] at hm1
      exact ⟨hns1, hm1⟩
    · obtain ⟨-, hns1, hm1⟩ := h1
      have hst1 : b.toConn.start = .reopened := hb_reop
      rw [hst1] at hm1
      exact ⟨hns1, hm1⟩
  obtain ⟨hns1, x, y, m, hgl_prev, -⟩ := hfol1'
  have hx_reop : x.d.action = .reopen := by
    have hgl_p : prev.toConn.proto.getLast? = some (.received x) := by
      obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hgl_prev
      unfold Conn.proto
      rw [hpre, entries_append_ev, entries, proj_append_entry]
      simp [entries, proj, Entry.event?]
    rw [show b.toConn.start = .reopened from hb_reop] at hns1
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
  rw [hcar_inc, proj_dropLast_of_getLast_received hgl_prev] at h1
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
          obtain ⟨_, y, m, -, hcar⟩ := hm
          exact absurd hproto (by
            unfold Conn.proto Conn.log
            rw [hcar, List.cons_append, entries, proj, List.filterMap_cons]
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
            obtain ⟨_, y, m, -, hcar⟩ := hm
            exact absurd hproto (by
              unfold Conn.proto Conn.log
              rw [hcar, List.cons_append, entries, proj, List.filterMap_cons]
              simp [Entry.event?])
          | resumed =>
            exfalso
            have hfol1 : Follows none prev.toConn b.toConn ∨ ∃ p0, Follows (some p0) prev.toConn b.toConn := by
              cases before with
              | none => exact Or.inl hl.1
              | some p0 => exact Or.inr ⟨p0, hl.1⟩
            exact linked_resumed_proto_ne_nil hfol1 hl.2.1 (hok_xs prev List.mem_cons_self) hst hproto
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
      refine ⟨he, hst.trans hns, ?_⟩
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
  have hns : c.start ≠ .resumed := by rcases hfl with h1 | h1 <;> rw [h1] <;> decide
  have hns' : c'.start ≠ .resumed := by rw [hst]; exact hns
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

private theorem stateOf_snoc_listen_le {M : Type} (init : List (Inc M)) (inc : Inc M)
    (pair' : Lookup.Pair AddressesRoutes.Address) (agreed' : Agreed) (ev : Ev M)
    (hproto : inc.proto = [])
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
    have hp0 : proj (entries (inc.carried ++ inc.own.take (k - totalOwn init))) = [] := by
      have h1 : proj (entries inc.carried) = [] ∧ proj (entries inc.own) = [] := by
        unfold Conn.proto Conn.log at hproto
        rw [entries_append_ev, proj_append_entry, List.append_eq_nil_iff] at hproto
        exact hproto
      rw [entries_append_ev, proj_append_entry, h1.1, proj_entries_take_nil h1.2]
      rfl
    rw [hp0]
    simp [ended, phase, withPrefix, withPrefixAux, established, peerSyn, ourSyns, ourFinSeq, rxs, txs]

private theorem evOk_congr_listen {M : Type} {cs1 cs2 : Nat → List (Inc M)} {pre : List (HostEv M)}
    {e : HostEv M}
    (hrec : ∀ n, recordAt cs1 pre n = recordAt cs2 pre n) :
    EvOk cs1 pre e → EvOk cs2 pre e := by
  have hf : recordAt cs1 pre = recordAt cs2 pre := funext hrec
  have hheld : held cs1 pre = held cs2 pre := by unfold held; rw [hf]
  have hholds : Holds cs1 pre = Holds cs2 pre := by
    funext n w; cases w <;> simp [Holds, hf]
  cases e <;> simp only [EvOk, hheld, hholds] <;> exact id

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
    (hno_addr : ∀ e ∈ inc.log, e.addressed = false ∧ e.ends = none)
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
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hpw⟩ := hreads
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
      exact stateOf_snoc_listen_le init inc pair' agreed' x.ev hproto hle (awaitsAt nm (log.take k))
    · simp [cs', hn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
            obtain ⟨haddr_f, hends_n⟩ := hno_addr y.ev hy_log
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
                cases uc <;> simp [ListenEntryOk] at hok_e
                all_goals (cases hyo : y.opens with
                  | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
                  | some op => cases op <;> (simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢; try exact hop))
              | refused t0 uc ec =>
                cases uc <;> simp [ListenEntryOk] at hok_e
                all_goals (cases hyo : y.opens with
                  | none => simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢
                  | some op => cases op <;> simp [hyo, hye, Ev.openCall, OpensOk] at hop ⊢)
              | _ => simp [ListenEntryOk] at hok_e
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
      exact evOk_congr_listen (fun n => (hrec_pre i n).symm) (hev_all i e hi)
    · have heq : i = log.length := by
        have hlen := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at hlen; omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact evOk_congr_listen (fun n => by simpa using (hrec_pre log.length n).symm) hev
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
          · cases haw : awaitsAt nm (log ++ [.conn nm x]) with
            | none => rw [haw] at hq; cases hq
            | some _ => rw [haw] at hq; dsimp only at hq; split at hq <;> cases hq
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
              simp [ListenEntryOk] at hbad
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
  -- 6. Pairwise timestamps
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
    Option.map_some, hq]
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
    Option.getD_none, List.nil_append, hest, Option.map_none, hlt_self]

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
  have hmax : 1460 ≤ maxSegmentLen net := by cases net <;> simp [maxSegmentLen]
  have hip : fixedHeaderLen ≤ (tcpLocalConfigOf receiveBytes key).initialPathLimit ∧
      (tcpLocalConfigOf receiveBytes key).initialPathLimit ≤ maxSegmentLen net := by
    cases net <;> simp [tcpLocalConfigOf, LocalConfig.initialPathLimit, fixedHeaderLen, maxSegmentLen]
  refine ⟨?_, ?_, hmax, ?_, hip.1, hip.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy; simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hx hy
    rw [hx, hy]
  · simp [tcpLocalConfigOf, fixedHeaderLen]
  · intro cap h; simp [tcpLocalConfigOf] at h
  · simp [TimesOk]
  · intro h; simp [txs, Event.tx?] at h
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
    (hsyn : rx.seg.header.flags.syn = true) (hrst : rx.seg.header.flags.rst = false)
    (hack : rx.seg.header.flags.ack = false)
    (hrec : Received net' rx.bytes (.accept rx.seg))
    (hdisc : discardsSyn rx.arrival = false)
    (hloc_grp : net'.localGroup = false)
    (hmss : SendMss net'.version rx.seg a'.sendMss)
    (hts_opt : OptionChoice (rx.seg.tsValues.map Prod.fst) rx.d.tsVal) :
    EndpointTraceUntimed (tcpLocalConfigOf receiveBytes) key net' 0 tcpEndpointConfig a'
      (tr ++ [.received rx more]) false ∧
    NoPendingEndpointObligations tcpEndpointConfig a' (tr ++ [.received rx more]) false := by
  let tr' : List (Entry Msg) := tr ++ [.received rx more]
  have hproj' : proj tr' = [.received rx] := by
    dsimp only [tr']; rw [proj_append_entry, hproj, List.nil_append]; rfl
  have hvt' := validTraceUntimed_listen_syn receiveBytes key net' a' rx
    hact hq hver hinv hiw hrtt hre hce hsyn hrst hack hrec hdisc hloc_grp hmss hts_opt
  -- Helpers showing no `.sent`, `.rtt`, `.congestion`, `.report`, `.timerExpired`, `.lossDetected`, `.icmp`, `.wire`, `.user (.close/.abort/.send/.receive/.openActive)` occur in `tr'`!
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
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk] at h
  have hno_sent_mem : ∀ (x : Tx) (m : SendMore), Entry.sent x m ∉ tr' := fun x m hm => by
    obtain ⟨i, hi_lt, hi⟩ := List.getElem_of_mem hm
    exact hno_sent i x m (by rw [List.getElem?_eq_getElem hi_lt]; exact congrArg some hi)
  have hno_rtt : ∀ i t r, tr'[i]? ≠ some (Entry.rtt t r) := fun i t r hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk] at h
  have hno_cong : ∀ i t c, tr'[i]? ≠ some (Entry.congestion t c) := fun i t c hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk] at h
  have hno_rep : ∀ i t r, tr'[i]? ≠ some (Entry.report t r) := fun i t r hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk] at h
  have hno_tmr : ∀ i t, tr'[i]? ≠ some (Entry.timerExpired t) := fun i t hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk] at h
  have hno_loss : ∀ i t y, tr'[i]? ≠ some (Entry.lossDetected t y) := fun i t y hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk] at h
  have hno_icmp : ∀ i t e, tr'[i]? ≠ some (Entry.icmp t e) := fun i t e hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk] at h
  have hno_wire : ∀ i w, tr'[i]? ≠ some (Entry.wire w) := fun i w hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk] at h
  have hno_close : ∀ i t, tr'[i]? ≠ some (Entry.user t .close) := fun i t hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk] at h
  have hno_abort : ∀ i t, tr'[i]? ≠ some (Entry.user t .abort) := fun i t hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk] at h
  have hno_openAct : ∀ i t l b r, tr'[i]? ≠ some (Entry.user t (.openActive l b r)) := fun i t l b r hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk] at h
  have hno_refOpenAct : ∀ i t l b r e, tr'[i]? ≠ some (Entry.refused t (.openActive l b r) e) := fun i t l b r e hi => by
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [ListenEntryOk] at h
  have hrx_only : ∀ i x m, tr'[i]? = some (Entry.received x m) → i = tr.length ∧ x = rx ∧ m = more := by
    intro i x m hi
    rcases hget_tr' i _ hi with ⟨_, _, h⟩ | ⟨hi_eq, heq⟩
    · simp [ListenEntryOk] at h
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
      | _ => rw [hpe2] at hpe; simp [ListenEntryOk] at hpe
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
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      · cases e <;> simp [ListenEntryOk] at h ⊢
      · cases h; trivial
    -- 2. RetransmitTimingOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk] at h ⊢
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
    · intro i t0 hi; exact absurd hi (hno_wire i (.closed t0 .timeout))
    -- 9. KeepAliveOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk] at h ⊢
      · cases h; trivial
    -- 10. CongestionRecordsOk
    · refine ⟨fun pe hpe => by
          rcases pe with ⟨p, e⟩
          rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
          · cases e <;> simp [ListenEntryOk] at h ⊢
          · cases h; trivial,
        fun i t0 hi => absurd hi (hno_tmr i t0),
        fun i x m _ _ _ _ _ _ j s n _ hj => absurd hj (hno_sent j s n)⟩
    -- 11. CaPerRttOk
    · intro i j s n x m _ hi; exact absurd hi (hno_sent i s n)
    -- 12. CwndBoundOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk] at h ⊢
      · cases h; trivial
    -- 13. EceTimerOk
    · refine ⟨fun i x m _ _ _ _ _ _ _ j s n _ hj => absurd hj (hno_sent j s n),
        fun i x m _ _ _ _ _ _ _ k t0 _ hk => absurd hk (hno_tmr k t0)⟩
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
        List.nil_append, hest_f] at hest
      cases hest
    -- 18. SendUrgentOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk] at h ⊢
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
          cases uc <;> simp [ListenEntryOk] at hok <;> exact h0
        | _ => trivial
      · rw [h2]; trivial
    -- 21. OpenOk
    · refine ⟨fun i t0 c hi => ?_, fun i t0 c e hi l b r hca => absurd (hca ▸ hi) (hno_refOpenAct i t0 l b r e)⟩
      rcases hget_tr' i _ hi with ⟨_, _, hok⟩ | ⟨_, h⟩
      · refine ⟨fun l hl => ?_, fun b r hca => by rw [hca] at hok; simp [ListenEntryOk] at hok,
          fun l b r hca => by rw [hca] at hok; simp [ListenEntryOk] at hok⟩
        rcases hl with ⟨_, _, hca⟩ | hcp
        · rw [hca] at hok; simp [ListenEntryOk] at hok
        · rw [hcp] at hok; simp only [ListenEntryOk] at hok
          refine ⟨hloc_bound l hok.symm, fun x m hm => absurd hm (hno_sent_mem x m), fun x m hm => ?_⟩
          rcases List.mem_append.mp hm with h1 | h2
          · exact False.elim (by have := hent_ok _ h1; simp [ListenEntryOk] at this)
          · rw [List.mem_singleton] at h2; cases h2; rw [hmore_loc, hloc_bound l hok.symm]
      · cases h
    -- 22. PushOk
    · rintro _ ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk] at h ⊢
      · cases h; trivial
    -- 23. IcmpOk
    · refine ⟨fun i t0 c hi => absurd hi (hno_rep i t0 (.icmp false 4 c)),
        fun i t0 e hi => absurd hi (hno_icmp i t0 e)⟩
    -- 24. IpFieldsOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk] at h ⊢
      · cases h; trivial
    -- 25. LossRecoveryOk
    · refine ⟨fun i t0 y hi => absurd hi (hno_loss i t0 y),
        fun i j s n x m e _ hi => absurd hi (hno_sent i s n),
        fun i x m hi hrep => ?_,
        fun i x m hi hrep => ?_,
        fun i j s n x m _ _ i' _ _ hi' => absurd hi' (hno_sent i' s n),
        fun i t0 y hi => absurd hi (hno_loss i t0 y)⟩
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
      · exact False.elim (by have := hent_ok _ h1; simp [ListenEntryOk] at this)
      · rw [List.mem_singleton] at h2; cases h2; simp [hret_route]
    -- 28. SendDataOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk] at h ⊢
      · cases h; trivial
    -- 29. SendAfterCloseOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e with
        | user _ uc => cases uc <;> simp [ListenEntryOk] at h ⊢
        | _ => simp [ListenEntryOk] at h ⊢
      · cases h; trivial
    -- 30. FinAfterCloseOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk] at h ⊢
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
      | user _ uc => cases uc <;> simp [Entry.abortCall, ListenEntryOk] at he_ab hok
      | _ => simp [Entry.abortCall, ListenEntryOk] at he_ab hok
    -- 32. ReceiveDataOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e with
        | user _ uc => cases uc <;> simp [ListenEntryOk] at h ⊢
        | _ => simp [ListenEntryOk] at h ⊢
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
          cases ec <;> cases uc <;> simp [ListenEntryOk] at hok <;>
            (simp [peerFinSeq, receiveState, rcvdData, withPrefix, withPrefixAux] at h0 ⊢; try exact h0)
        | _ => trivial
      · rw [h2]; trivial
    -- 35. CloseCallOk
    · refine ⟨fun i t0 hi => absurd hi (hno_wire i (.closed t0 .userClose)),
        fun i t0 hi => absurd hi (hno_close i t0)⟩
    -- 36. LossDetectedOk
    · rintro ⟨p, e⟩ hpe; rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk] at h ⊢
      · cases h; trivial
    -- 37. SynRequiresOpenOk
    · rintro ⟨p, e⟩ hpe
      rcases hpe_cases (p, e) hpe with ⟨_, h⟩ | h
      · cases e <;> simp [ListenEntryOk] at h ⊢
      · cases h; dsimp only; intro _ _; exact Or.inl hlisten
    -- 38. UserTimeoutOk
    · refine ⟨fun i t0 hi => absurd hi (hno_tmr i t0),
        fun i t0 hi => absurd hi (hno_wire i (.closed t0 .timeout))⟩
    -- 39. ReportSoundOk
    · intro i t0 r hi; exact absurd hi (hno_rep i t0 r)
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
        List.nil_append, hest_f] at hest
      cases hest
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
  match net with | .V4 _ _ => 1460 | .V6 _ _ => 1440

private def stampsOptLen (st : conn.Stamps) : Nat :=
  match st with | .On => 12 | .Off => 0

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
      ∃ v e, stamps = some (v, e) ∧ c'.ts_recent = v ∧ c'.recv_cold.ts_recent_at = c.now) := by
  unfold arrive.Conn.agree at h
  obtain ⟨⟨n, v6⟩, hv6, h⟩ := bind_ok_inv h
  have hv6_eq : n = c.ends.network ∧
      v6 = (match c.ends.network with | .V4 _ _ => false | .V6 _ _ => true) := by
    cases hnet : c.ends.network <;> rw [hnet] at hv6 <;>
      exact ⟨(Prod.mk.inj (ok_inj hv6)).1.symm, (Prod.mk.inj (ok_inj hv6)).2.symm⟩
  obtain ⟨rfl, hv6_def⟩ := hv6_eq
  obtain ⟨⟨d, o⟩, hdo, h⟩ := bind_ok_inv h
  have hdo_eq : d = (if v6 then conn.DEFAULT_MSS_V6 else conn.DEFAULT_MSS_V4) ∧
      o = (if v6 then conn.MSS_V6 else conn.MSS_V4) := by
    cases hv : v6 <;> rw [hv] at hdo <;>
      exact ⟨(Prod.mk.inj (ok_inj hdo)).1.symm, (Prod.mk.inj (ok_inj hdo)).2.symm⟩
  obtain ⟨rfl, rfl⟩ := hdo_eq
  obtain ⟨peer, hpeer, h⟩ := bind_ok_inv h
  have hpeer_val : peer.val = optPeerMss c.ends.network mss := by
    revert hpeer
    cases mss with
    | none =>
      intro hpeer
      rw [← ok_inj hpeer, hv6_def]
      cases c.ends.network <;> simp [optPeerMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]
    | some m =>
      intro hpeer
      rw [← ok_inj hpeer, UScalar.cast_val_eq]
      simp only [optPeerMss]
      exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; have := m.hBounds; scalar_tac)
  obtain ⟨⟨ss, rs, sc⟩, hws, h⟩ := bind_ok_inv h
  have hrs_le : rs.val ≤ 14 := by
    revert hws
    cases ws with
    | none =>
      intro hws
      have := (Prod.mk.inj (Prod.mk.inj (ok_inj hws)).2).1
      rw [← this]; decide
    | some sh =>
      intro hws
      obtain ⟨i2', _, hws2⟩ := bind_ok_inv hws
      have := (Prod.mk.inj (Prod.mk.inj (ok_inj hws2)).2).1
      rw [← this]; exact hsh
  obtain ⟨⟨ts_rec, st, kr, rc, opts⟩, hts, h⟩ := bind_ok_inv h
  have hts_facts : kr.active = false ∧ rc.urgent_signaled = false ∧
      opts.val = stampsOptLen st ∧
      (st = .On → ∃ v e, stamps = some (v, e) ∧ ts_rec = v ∧ rc.ts_recent_at = c.now) := by
    by_cases hot : c.offer_timestamps = true
    · simp only [hot, ↓reduceIte] at hts
      revert hts
      cases stamps with
      | none =>
        intro hts
        have heq := ok_inj hts
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
            ts_rec = c.ts_recent ∧ st = conn.Stamps.Off ∧ kr = c.karn ∧
            rc = c.recv_cold ∧ opts = 0#u64 :=
          ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj (Prod.mk.inj heq).2).1.symm,
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1.symm,
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2).1.symm,
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2).2.symm⟩
        exact ⟨hkarn, hurg, rfl, fun hc => by cases hc⟩
      | some p =>
        intro hts
        have heq := ok_inj hts
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
            ts_rec = p.1 ∧ st = conn.Stamps.On ∧
            kr = { c.karn with active := false } ∧
            rc = { c.recv_cold with ts_recent_at := c.now } ∧
            opts = arrive.TIMESTAMPS_LEN :=
          ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj (Prod.mk.inj heq).2).1.symm,
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1.symm,
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2).1.symm,
            (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2).2.symm⟩
        exact ⟨rfl, hurg, by simp [stampsOptLen, arrive.TIMESTAMPS_LEN], fun _ => ⟨p.1, p.2, rfl, rfl, rfl⟩⟩
    · simp only [hot, ↓reduceIte] at hts
      have heq := ok_inj hts
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :
          ts_rec = c.ts_recent ∧ st = conn.Stamps.Off ∧ kr = c.karn ∧
          rc = c.recv_cold ∧ opts = 0#u64 :=
        ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj (Prod.mk.inj heq).2).1.symm,
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1.symm,
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2).1.symm,
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2).2.symm⟩
      exact ⟨hkarn, hurg, rfl, fun hc => by cases hc⟩
  obtain ⟨bs1, _, h⟩ := bind_ok_inv h
  obtain ⟨sk, _, h⟩ := bind_ok_inv h
  let o := if v6 then conn.MSS_V6 else conn.MSS_V4
  obtain ⟨i3, hi3, hi3v⟩ := min64_spec peer o
  rw [hi3, bind_ok] at h
  unfold seq.sub0 at h; simp only [bind_ok] at h
  obtain ⟨bs2, _, h⟩ := bind_ok_inv h
  obtain ⟨rep, _, h⟩ := bind_ok_inv h
  have ho_val : o.val = netMaxMss c.ends.network := by
    dsimp only [o]; rw [hv6_def]; cases c.ends.network <;> simp [netMaxMss, conn.MSS_V4, conn.MSS_V6]
  have ho_le : o.val ≤ 1460 := by rw [ho_val]; cases c.ends.network <;> simp [netMaxMss]
  have hi4_le : (core.num.U64.saturating_sub i3 opts).val ≤ 1460 := by
    rw [TcpLayerScoreboard.sat_val]; omega
  obtain ⟨cg, hcg, hcg_mss, -, -, hcg_rec, -, -, -⟩ :=
    congestion_opened_spec (core.num.U64.saturating_sub i3 opts) c.send.iss rep (by omega)
  rw [hcg, bind_ok] at h
  obtain ⟨m2, hm2, -⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm2] at h
  obtain rfl := ok_inj h
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hts_facts.1, hts_facts.2.1, hrs_le, ?_, ?_, hts_facts.2.2.2⟩
  · refine ⟨by rw [hcg_mss]; omega, by rw [hcg_rec, hiss], by rw [hcg_rec, hiss]; simp [seq.CYCLE, seq.LIMIT]⟩
  · rw [TcpLayerScoreboard.sat_val, hi3v, hpeer_val, ho_val, hts_facts.2.2.1]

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
    c'.idle = c.idle ∧
    c'.ack_delay_ms = c.ack_delay_ms ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧
    c'.user_timeout_ms = c.user_timeout_ms ∧
    c'.retrans.r2_ms = c.retrans.r2_ms ∧
    c'.tos = c.tos ∧
    c'.hop_limit = c.hop_limit ∧
    c'.challenge = c.challenge ∧
    c'.cc.algorithm = c.cc.algorithm ∧
    c'.ecn.ece_owed = false ∧
    c'.ecn.cwr_owed = false ∧
    c'.ecn.timer_hold = false ∧
    c'.ecn.reduced_until = seq.CYCLE ∧
    c'.karn.active = false ∧
    c'.recv_cold.urgent_signaled = false ∧
    c'.last_ack_sent = c'.recv.next ∧
    c'.agreed.send_mss.val ≤
      min (match mss with | none => (match ends.network with | .V4 _ _ => 536 | .V6 _ _ => 1220) | some m => m.val)
          (match ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1440) -
        (match c'.agreed.stamps with | .On => 12 | .Off => 0) ∧
    (c'.agreed.stamps = .On →
      ∃ v e, seg.stamps = some (v, e) ∧ c'.ts_recent = v ∧ c'.recv_cold.ts_recent_at = now) ∧
    1000 ≤ c'.rtt_config.minimum.val := by
  unfold user.Conn.accept_syn at h
  obtain ⟨pc, hpc, -⟩ := pseudo_const_spec ends.network
  rw [hpc, bind_ok] at h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  obtain ⟨ml, hml, -⟩ := max_segment_len_spec ends.network
  rw [hml, bind_ok] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  -- Unpack `start_sending` on `{ c with owes := true, now := now, ends := ends, tx_base_sum := i4, tx_max_len := ml }`
  have hs1_facts :
      (RttProofs.config s1.rtt_config).Valid ∧
      (RttProofs.tcp s1.rtt).Bounded ∧
      1000 ≤ s1.rtt.rto.val ∧ s1.rtt.rto.val ≤ 60000 ∧
      1000 ≤ s1.rtt_config.minimum.val ∧
      s1.send.iss = seq.CYCLE ∧ s1.ends = ends ∧ s1.now = now ∧
      s1.agreed.receive_shift.val ≤ 14 ∧
      s1.recv.buffer.storage = c.recv.buffer.storage ∧ s1.recv.buffer.len = 0#usize ∧
      s1.keep_alive_from = now ∧ s1.retrans.una_since = now ∧
      s1.outstanding_since = now ∧ s1.last_heard = now ∧
      s1.timers.idle = seq.FAR ∧ s1.keep_alive_at = seq.FAR ∧ s1.user_timeout_at = seq.FAR ∧
      s1.keep_alive_owed = conn.KeepAlive.No ∧ s1.probes_unanswered = 0#u8 ∧
      s1.opened = c.opened ∧ s1.reopen = c.reopen ∧ s1.nagle = c.nagle ∧
      s1.idle = c.idle ∧ s1.ack_delay_ms = c.ack_delay_ms ∧
      s1.keep_alive_ms = c.keep_alive_ms ∧ s1.user_timeout_ms = c.user_timeout_ms ∧
      s1.retrans.r2_ms = c.retrans.r2_ms ∧ s1.tos = c.tos ∧ s1.hop_limit = c.hop_limit ∧
      s1.challenge = c.challenge ∧ s1.cc.algorithm = c.cc.algorithm ∧
      s1.ecn.ece_owed = false ∧ s1.ecn.cwr_owed = false ∧ s1.ecn.timer_hold = false ∧
      s1.ecn.reduced_until = seq.CYCLE ∧ s1.karn.active = false ∧
      s1.recv_cold.urgent_signaled = false := by
    unfold user.Conn.start_sending at hs1
    obtain ⟨start, hseat, hstartv⟩ := seat_iss_spec bR bM eR eM _ 0#u32
    have hstart_eq : start = seq.CYCLE :=
      UScalar.eq_of_val_eq (by have hz : (0#u32 : U32).val = 0 := rfl; rw [hstartv, hz, Nat.add_zero])
    rw [hseat, bind_ok] at hs1
    unfold assemble.Runs.clear ring.Ring.clear ring.Ring.capacity at hs1
    simp only [bind_ok, lw.as_ref] at hs1
    obtain ⟨sh, hsh, hsh_le, -⟩ := shift_for_spec (Slice.len (lw.view c.recv.buffer.storage))
    rw [hsh, bind_ok] at hs1
    obtain ⟨tc, htc, htc_cfg⟩ := ok_of_spec RttProofs.config_default_spec
    have htc_val : (RttProofs.config tc).Valid := by rw [htc_cfg]; simp [RttSpec.Tcp.Config.Valid]
    have htc_min : 1000 ≤ tc.minimum.val := by
      have : (RttProofs.config tc).minimum = 1000 := by rw [htc_cfg]
      simpa [RttProofs.config] using this.ge
    obtain ⟨rt, hrt, hrt_eq⟩ := ok_of_spec (RttProofs.tcp_new_spec tc htc_val)
    rw [htc, bind_ok, hrt, bind_ok] at hs1
    obtain ⟨cg0, hcg0, -, -, -, -, -, -, -⟩ := congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
      (by simp [conn.DEFAULT_MSS_V4])
    rw [hcg0, bind_ok] at hs1
    simp only [lift, bind_ok] at hs1
    unfold alive.Conn.start_idle at hs1
    obtain ⟨ka, ut, idle1, w, harm, -, -, hcl_far, -, -⟩ := arm_idle_spec bR bM eR eM _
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
    refine ⟨htc_val, hrbnd, hge1000, hle60000, htc_min, hstart_eq, rfl, rfl, hsh_le, rfl, rfl,
      rfl, rfl, rfl, rfl, hidle, hka, hut, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, (by simp [conn.EcnState.OFF]), (by simp [conn.EcnState.OFF]),
      (by simp [conn.EcnState.OFF]), (by simp [conn.EcnState.OFF]), rfl,
      (by simp [conn.RecvCold.EMPTY])⟩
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
      last_ack_sent := i8,
      recv := { s1.recv with next := i8, edge := i8, irs := i7, urgent := i8 },
      recv_cold := { s1.recv_cold with consumed := i8 } }
  have hs2_facts := agree_full_spec bR bM eR eM s1_pre s2 mss ws seg.stamps sack_perm s1.agreed.receive_shift
    hs1_facts.2.2.2.2.2.1
    hs1_facts.2.2.2.2.2.2.2.2.1
    hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hs2
  have hends1 : s1_pre.ends = ends := hs1_facts.2.2.2.2.2.2.1
  have hnow1 : s1_pre.now = now := hs1_facts.2.2.2.2.2.2.2.1
  rw [hends1, hnow1] at hs2_facts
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
  have ha_st : a.stamps = s2.agreed.stamps := by dsimp only [a]; split <;> rfl
  obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM { s2 with agreed := a }
  have hcms_m := refresh_cold_mask_sound bR bM eR eM { s2 with agreed := a } m hm
  rw [hm, bind_ok] at h
  simp only [lift, bind_ok] at h
  let i9 := core.convert.num.FromU64U16.from seg.window
  have hi9 : i9.val = seg.window.val := fromU64U16_val seg.window
  have hbuf0 : s2.recv.buffer.len.val ≤ (lw.view s2.recv.buffer.storage).length := by
    rw [hs2_facts.2.2.2.1]; dsimp only [s1_pre]; rw [hs1_facts.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.zero_le _
  have hkept0 : (s2.recv.edge.val - s2.recv.next.val) + a.send_mss.val ≤ U64.max := by
    rw [hs2_facts.2.2.2.1]; dsimp only [s1_pre]; rw [ha_mss]
    have hsm : s2.agreed.send_mss.val ≤ 1460 := by
      have h1 := hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h2 : netMaxMss ends.network ≤ 1460 := by cases ends.network <;> simp [netMaxMss]
      omega
    have : U64.max = 18446744073709551615 := by rw [U64.max_eq]
    omega
  have h1u64 : (1#u64).val = 1 := rfl
  have hnxt0 : s2.recv.next.val + 65535 * 2 ^ 14 ≤ U64.max := by
    rw [hs2_facts.2.2.2.1]; dsimp only [s1_pre]
    have : U64.max = 18446744073709551615 := by rw [U64.max_eq]
    have : seg.seq.val < 2 ^ 32 := by scalar_tac
    omega
  obtain ⟨edge', hoff, -, hnxt_le_ed, hed_le⟩ :=
    offer_window_spec bR bM eR eM lw
      { s2 with
        agreed := a, cold_mask := m, state := .SynReceived,
        send := { s2.send with window := i9, wl1 := s2.recv.irs, max_window := i9 } }
      hbuf0 (by rw [ha_rs]; exact hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      hkept0 hnxt0
  rw [hoff, bind_ok] at h
  obtain rfl := ok_inj h
  have hpow : 2 ^ a.receive_shift.val ≤ 2 ^ 14 :=
    Nat.pow_le_pow_right (by omega) (by rw [ha_rs]; exact hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hedge_diff : edge'.val - i8.val ≤ 1073741824 := by
    have h1 : edge'.val ≤ max i8.val (i8.val + 65535 * 2 ^ a.receive_shift.val) := by
      simpa [hs2_facts.2.2.2.1, s1_pre] using hed_le
    have h2 : 65535 * 2 ^ a.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul_left 65535 hpow
    omega
  have hedge_lim : edge'.val < seq.LIMIT.val - 1 := by
    have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
    have : seg.seq.val < 2 ^ 32 := by scalar_tac
    omega
  have hwnd_le : seg.window.val < 65536 := by scalar_tac
  refine ⟨hcms_m,
    by rw [hs2_facts.1]; exact hs1_facts.1,
    by rw [hs2_facts.2.1]; exact hs1_facts.2.1,
    by rw [hs2_facts.2.1]; exact hs1_facts.2.2.1,
    by rw [hs2_facts.2.1]; exact hs1_facts.2.2.2.1,
    hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by dsimp only; omega,
    by dsimp only; omega,
    by dsimp only; rw [hs2_facts.2.2.2.1]; exact hedge_diff,
    hedge_lim,
    by rw [hs2_facts.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hs1_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by dsimp only; rw [hs2_facts.2.2.2.2.1, hs2_facts.2.2.2.1],
    by
      dsimp only; rw [ha_mss, ha_st]
      have h1 := hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      clear *- h1
      cases mss <;> cases hn : ends.network <;> cases hs : s2.agreed.stamps <;>
        simpa [hn, hs, optPeerMss, netMaxMss, stampsOptLen] using h1,
    fun hon => hs2_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by rwa [← ha_st]),
    by rw [hs2_facts.1]; exact hs1_facts.2.2.2.2.1⟩

end TcpLayerTopHandshakeListenSynTrace
