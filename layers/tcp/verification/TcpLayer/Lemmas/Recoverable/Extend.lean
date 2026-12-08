import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry

/-! # TcpLayerTopRecoverable: IncReopens, ports and the local address for extending the last incarnation -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

/-! ## `IncReopens`, ports, and local address for extending the last incarnation -/

section ExtendHelpers

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

theorem network_localAddress {p : Pair Address} {net : Network} (h : network p = some net) :
    net.localAddress = p.localSocket.address := by
  unfold network at h
  cases hl : p.localSocket.address <;> cases hr : p.remoteSocket.address <;> simp [hl, hr] at h
  all_goals subst h; rfl

theorem proto_extendLast_eq (c : Inc Message) (e : Ev Message) :
    (extendLast c e).toConn.proto = c.toConn.proto ++ proj (entries [e]) := by
  unfold Conn.proto Conn.log extendLast
  simp [← List.append_assoc, entries_append, proj, List.filterMap_append]

theorem proj_entries_reclaimed (t : Nat) :
    proj (entries ([Ev.entry (Entry.reclaimed t)] : List (Ev Message))) = [] := rfl

theorem proj_entries_report (t : Nat) (r : Report) :
    proj (entries ([Ev.entry (Entry.report t r)] : List (Ev Message))) = [] := rfl

theorem proj_entries_sent (x : Tx) (m : SendMore) :
    proj (entries ([Ev.entry (Entry.sent x m)] : List (Ev Message))) = [.sent x] := rfl

theorem proj_entries_closed (t : Nat) (cause : CloseCause) :
    proj (entries ([Ev.entry (Entry.wire (.closed t cause))] : List (Ev Message))) = [.closed t cause] := rfl

/-- Generic `IncReopens` preservation when extending the last incarnation `c`
of `pre ++ [c]` with a single event `e` (using `ReopenOkUntimed` from
`RfcFormTcp.lean`). -/
theorem incReopens_extendLast {pre : List (Inc Message)} {c : Inc Message} {e : Ev Message}
    {net : Network} (hnet : network c.pair = some net)
    (hL : Linked none ((pre ++ [c]).map Inc.toConn))
    (hP : PairsLinked (pre ++ [c]))
    (hRe : IncReopens cfgOf secret tolPpm (pre ++ [c]))
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm c.agreed (extendLast c e).proto)
    (hiss : (sndState c.agreed (extendLast c e).proto).iss = (sndState c.agreed c.proto).iss)
    (hno_tl : ∀ z, (extendLast c e).proto.getLast? = some (.received z) → z.d.action ≠ .toListen)
    (hno_tlt : ∀ t, (extendLast c e).proto.getLast? ≠ some (.closed t .toListenTimeout))
    (ht_ge : ∀ r : Inc Message, r ∈ pre → ∀ last, r.proto.getLast? = some last →
      ∀ ev ∈ proj (entries [e]), last.time ≤ ev.time) :
    IncReopens cfgOf secret tolPpm (pre ++ [extendLast c e]) := by
  set c' := extendLast c e with hc'
  have hgo : ∀ (b? : Option (Inc Message)) (xs : List (Inc Message)),
      Linked (b?.map Inc.toConn) ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [c]) →
      (∀ r ∈ xs, ∀ last, r.proto.getLast? = some last →
        ∀ ev ∈ proj (entries [e]), last.time ≤ ev.time) →
      IncReopens cfgOf secret tolPpm (xs ++ [c']) := by
    intro b? xs
    induction xs generalizing b? with
    | nil =>
      intro _ _ _ _
      trivial
    | cons a rest ih =>
      intro hLx hPx hRex htx
      cases rest with
      | nil =>
        -- `a :: [c']`: check `c'.start = .reopened`
        simp only [List.cons_append, List.nil_append, IncReopens] at hRex ⊢
        refine ⟨fun hreop net_a hnet_a => ?_, trivial⟩
        have hpair : c.pair = a.pair := by
          simp only [List.cons_append, List.nil_append, PairsLinked] at hPx
          rcases hPx.1 with h | ⟨h | h, _⟩
          · exact h
          · rw [show c.start = c'.start from rfl, hreop] at h; cases h
          · rw [show c.start = c'.start from rfl, hreop] at h; cases h
        have hnet_eq : net_a = net := by
          rw [← hpair, hnet] at hnet_a; exact (Option.some.inj hnet_a).symm
        subst hnet_eq
        obtain ⟨h1, -, ⟨x, y, tail, hx, hxreop, hop, ht1, hbs, har⟩, hisn, -, hTie⟩ :=
          hRex.1 hreop net_a hnet_a
        refine ⟨h1, hvalid', ?_, ?_, ?_, hTie⟩
        · refine ⟨x, y, tail ++ proj (entries [e]), hx, hxreop, ?_, ht1, hbs, har⟩
          rw [show c'.proto = c'.toConn.proto from rfl, hc', proto_extendLast_eq,
            show c.toConn.proto = c.proto from rfl, hop, List.cons_append]
        · intro iss hss
          rw [show c'.agreed = c.agreed from rfl, hiss] at hss
          exact hisn iss hss
        · rintro (⟨z, hz, htl⟩ | ⟨t, ht⟩)
          · exact absurd htl (hno_tl z hz)
          · exact absurd ht (hno_tlt t)
      | cons d rest' =>
        simp only [List.cons_append, IncReopens] at hRex ⊢
        constructor
        · intro hreop net_a hnet_a
          cases rest' with
          | nil =>
            -- `a :: d :: [c']`: `resumedOwn` looks at `c'`!
            have hres0 := hRex.1 hreop net_a hnet_a
            simp only [List.nil_append, List.map_cons, List.map_nil, resumedOwn] at hres0 ⊢
            by_cases hres : c.start.isResumed = true
            · have hres' : c'.toConn.start.isResumed = true := hres
              have hres_c : c.toConn.start.isResumed = true := hres
              simp only [hres', ↓reduceIte]
              simp only [hres_c, ↓reduceIte] at hres0
              obtain ⟨h1, h2, h3, h4, h5, hTie⟩ := hres0
              refine ⟨h1, h2, h3, h4, fun htl => ?_, hTie⟩
              obtain ⟨-, h5t⟩ := h5 htl
              have hpair_da : d.pair = a.pair := by
                simp only [List.cons_append, List.nil_append, PairsLinked] at hPx
                rcases hPx.1 with h | ⟨h | h, _⟩
                · exact h
                · rw [hreop] at h; cases h
                · rw [hreop] at h; cases h
              have hpair_cd : c.pair = d.pair := by
                simp only [List.cons_append, List.nil_append, PairsLinked] at hPx
                rcases hPx.2.1 with h | ⟨h | h, _⟩
                · exact h
                · rw [h] at hres; cases hres
                · rw [h] at hres; cases hres
              have hnet_eq : net_a = net := by
                rw [← hpair_da, ← hpair_cd, hnet] at hnet_a
                exact (Option.some.inj hnet_a).symm
              subst hnet_eq
              have hfol_c : Follows (some a.toConn) d.toConn c.toConn := by
                simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                  Linked] at hLx
                exact hLx.2.1
              have hfol_car := hfol_c.2.2
              rw [show c.toConn.start = c.start from rfl] at hfol_car
              cases hcst : c.start with
              | fresh | listen | reopened => rw [hcst] at hres; cases hres
              | resumed r =>
                rw [hcst] at hfol_car
                obtain ⟨b, hb, hcar, hag, -⟩ := hfol_car
                cases hb
                have hproto_eq : a.proto.dropLast ++ proj (entries c'.own) = c'.proto := by
                  have ha_last : ∃ x0 m0, a.log.getLast? = some (.entry (.received x0 m0)) := by
                    have hfol_d : Follows (b?.map Inc.toConn) a.toConn d.toConn := by
                      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
                        Linked] at hLx
                      exact hLx.1
                    have hfd := hfol_d.2.2
                    rw [show d.toConn.start = d.start from rfl, hreop] at hfd
                    obtain ⟨x0, _, m0, hx0, -⟩ := hfd
                    exact ⟨x0, m0, hx0⟩
                  obtain ⟨x0, m0, ha_gl⟩ := ha_last
                  have hcar_proj : proj (entries c.carried) = a.proto.dropLast := by
                    rw [hcar, resumeCarried_proj]
                    have hne : a.log ≠ [] := by intro h0; rw [h0] at ha_gl; cases ha_gl
                    have hsp : a.log = a.log.dropLast ++ [.entry (.received x0 m0)] := by
                      have h1 := List.dropLast_append_getLast hne
                      have h2 : a.log.getLast? = some (a.log.getLast hne) := List.getLast?_eq_getLast_of_ne_nil hne
                      have h3 : a.log.getLast hne = .entry (.received x0 m0) :=
                        Option.some.inj (h2.symm.trans ha_gl)
                      rw [← h3]; exact h1.symm
                    have hap : a.proto = proj (entries a.log.dropLast) ++ [.received x0] := by
                      unfold Conn.proto
                      conv_lhs => rw [hsp]
                      simp [entries_append, entries, proj, List.filterMap_append, Entry.event?]
                    rw [hap, List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton,
                      List.append_nil]
                  show a.proto.dropLast ++ proj (entries c'.own) = proj (entries (c'.carried ++ c'.own))
                  rw [entries_append, show proj (entries c'.carried ++ entries c'.own) =
                    proj (entries c'.carried) ++ proj (entries c'.own) from by
                      simp [proj, List.filterMap_append]]
                  rw [show c'.carried = c.carried from rfl, hcar_proj]
                constructor
                · rw [hproto_eq, ← hag]
                  exact hvalid'
                · intro last hlast ev hev
                  rw [show c'.own = c.own ++ [e] from rfl, entries_append] at hev
                  have hev' : ev ∈ proj (entries c.own) ∨ ev ∈ proj (entries [e]) := by
                    simpa [proj, List.filterMap_append] using hev
                  rcases hev' with h_old | h_new
                  · exact h5t last hlast ev h_old
                  · exact htx d (List.mem_cons_of_mem _ List.mem_cons_self) last hlast ev h_new
            · have hres' : c'.toConn.start.isResumed ≠ true := hres
              have hres_c : c.toConn.start.isResumed ≠ true := hres
              simp only [hres', ↓reduceIte]
              simp only [hres_c, ↓reduceIte] at hres0
              exact hres0
          | cons f rest'' =>
            -- `a :: d :: f :: ...`: `resumedOwn` only reads `f`, unchanged!
            exact hRex.1 hreop net_a hnet_a
        · exact ih (some a)
            (by
              simp only [List.cons_append, List.map_cons, Linked] at hLx
              exact hLx.2)
            (by
              simp only [List.cons_append, PairsLinked] at hPx
              exact hPx.2)
            hRex.2
            (fun r hr => htx r (List.mem_cons_of_mem _ hr))
  exact hgo none pre hL hP hRe ht_ge

private theorem lastCall_snoc {Message α : Type} (es : List (Entry Message)) (e : Entry Message)
    (f : UserCall → Option α) :
    lastCall (es ++ [e]) f = match e with
      | .user _ c => match f c with | some v => some v | none => lastCall es f
      | _ => lastCall es f := by
  unfold lastCall
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
  cases e with
  | user _ c => cases hfc : f c <;> simp [hfc]
  | _ => rfl

private theorem lastCall_some_open {Message : Type} (es : List (Entry Message))
    (h : lastCall es (fun | .openActive .. => some true | .openPassive _ => some false | _ => none) = some true) :
    es.any Entry.openCall = true := by
  induction es using List.reverseRecOn with
  | nil => simp [lastCall] at h
  | append_singleton xs x ih =>
    rw [lastCall_snoc] at h
    cases x with
    | user _ c =>
      cases c with
      | openActive _ _ _ => simp [List.any_append, Entry.openCall]
      | openPassive _ => simp at h
      | _ => simp [List.any_append, ih h]
    | _ => simp [List.any_append, ih h]

private theorem activeOpen_false_of_passive {Message : Type} (l : List (Ev Message))
    (passive : openedPassively (entries l) = true) : activeOpen l = false := by
  have hp := beq_iff_eq.mp passive
  have hgo_ne : ∀ (es : List (Entry Message)),
      lastCall es (fun | .openPassive _ => some true | .openActive .. => some false | _ => none) = some true →
      lastCall es (fun | .openActive .. => some true | .openPassive _ => some false | _ => none) ≠ some true := by
    intro es
    induction es using List.reverseRecOn with
    | nil => intro h0; simp [lastCall] at h0
    | append_singleton xs x ih =>
      rw [lastCall_snoc, lastCall_snoc]
      cases x with
      | user _ c =>
        cases c <;> intro h0
        · cases h0
        · simp
        all_goals exact ih h0
      | _ => exact ih
  unfold activeOpen
  exact beq_false_of_ne (hgo_ne (entries l) hp)

theorem ended_prefix_false (p1 p2 : List Event) (h : ended (p1 ++ p2) = false) :
    ended p1 = false := by
  induction p2 using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton xs x ih =>
    rw [← List.append_assoc, Uniq.ended_snoc] at h
    simp only [Bool.or_eq_false_iff] at h
    exact ih h.1

private theorem mem_prefixes_split {Message : Type} (p1 p2 : List (Entry Message)) (x : Entry Message) :
    (p1, x) ∈ prefixes (p1 ++ [x] ++ p2) := by
  have haux : ∀ (acc xs : List (Entry Message)),
      (acc ++ xs, x) ∈ prefixesAux acc (xs ++ x :: p2) := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp [prefixesAux]
    | cons u v ihv =>
      simp only [List.cons_append, prefixesAux, List.mem_cons]
      right; simpa [List.append_assoc] using ihv (acc ++ [u])
  simpa [prefixes] using haux [] p1

theorem activeOpen_prefix_false {Message : Type} {a : Agreed} {reopened : Bool}
    {l : List (Ev Message)}
    (hUserState : UserCallsStateOk a (entries l) reopened)
    {k : Nat} (hnao_k : activeOpen (l.take k) = false)
    (hne_k : ended (proj (entries (l.take k))) = false)
    {m : Nat} (hm : m ≤ k) :
    activeOpen (l.take m) = false := by
  have hended_pre : ∀ n, n ≤ k → ended (proj (entries (l.take n))) = false := by
    intro n hn
    have hsp_n : l.take k = l.take n ++ (l.take k).drop n := by
      conv_lhs => rw [← List.take_append_drop n (l.take k)]
      rw [List.take_take, Nat.min_eq_left hn]
    rw [hsp_n, entries_append, proj, List.filterMap_append] at hne_k
    exact ended_prefix_false _ _ hne_k
  by_contra hmt
  have hmt' : activeOpen (l.take m) = true := by
    cases hb0 : activeOpen (l.take m) <;> simp_all
  have hprop : ∀ d, m + d ≤ k → activeOpen (l.take (m + d)) = true := by
    intro d
    induction d with
    | zero => intro _; simpa using hmt'
    | succ d ihd =>
      intro hmd
      have hprev := ihd (by omega)
      by_cases hlt_len : m + d < l.length
      · have hev : l[m + d]? = some l[m + d] := List.getElem?_eq_getElem hlt_len
        have htk1 : l.take (m + d + 1) = l.take (m + d) ++ [l[m + d]] := by
          rw [List.take_add_one, hev, Option.toList_some]
        rw [show m + (d + 1) = m + d + 1 by omega, htk1]
        generalize l[m + d] = ev at htk1 ⊢
        cases ev with
        | entry ent =>
          cases ent with
          | user t c =>
            cases c with
            | openPassive loc =>
              have hpref : (entries (l.take (m + d)), Entry.user t (.openPassive loc)) ∈
                  prefixes (entries l) := by
                have hsp_l : entries l = entries (l.take (m + d)) ++ [Entry.user t (.openPassive loc)] ++
                    entries (l.drop (m + d + 1)) := by
                  conv_lhs => rw [← List.take_append_drop (m + d + 1) l, htk1, entries_append, entries_append]
                  rfl
                rw [hsp_l]
                exact mem_prefixes_split _ _ _
              have hus := hUserState _ hpref
              dsimp only at hus
              have hopen : (entries (l.take (m + d))).any Entry.openCall = true :=
                lastCall_some_open _ (beq_iff_eq.mp hprev)
              have hlive : connectionLive a (entries (l.take (m + d))) reopened = true := by
                unfold connectionLive
                rw [hopen, hended_pre (m + d) (by omega)]; rfl
              exact absurd hlive hus
            | openActive _ _ _ =>
              unfold activeOpen
              rw [entries_append, show entries [.entry (.user t _)] = [.user t _] from rfl, lastCall_snoc]
              rfl
            | _ =>
              unfold activeOpen at hprev ⊢
              rw [entries_append, show entries [.entry (.user t _)] = [.user t _] from rfl, lastCall_snoc]
              exact hprev
          | _ =>
            unfold activeOpen at hprev ⊢
            rw [entries_append, show entries [.entry _] = [_] from rfl, lastCall_snoc]
            exact hprev
        | dropped _ _ _ =>
          unfold activeOpen at hprev ⊢
          rw [entries_append, show entries [.dropped _ _ _] = [] from rfl, List.append_nil]
          exact hprev
        | reset t s e =>
          unfold activeOpen at hprev ⊢
          rw [entries_append, show entries [.reset t s e] = [.optionReset t s.bytes e] from rfl, lastCall_snoc]
          exact hprev
      · have heq_t : l.take (m + (d + 1)) = l.take (m + d) := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [heq_t]; exact hprev
  have hkt := hprop (k - m) (by omega)
  rw [Nat.add_sub_of_le hm] at hkt
  rw [hkt] at hnao_k; cases hnao_k

private theorem syncedActionOk_toListen {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (h : SyncedActionOk cfg a p x .toListen) :
    phase a p = .synReceived ∧ passiveOpen p = true := by
  unfold SyncedActionOk at h
  have hpr : relistens a p = true := by
    by_contra hnf
    have hbf : relistens a p = false := by
      cases hb : relistens a p <;> simp_all
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, ChallengeOk, ackAction] at h
    split_ifs at h <;> simp at h
  unfold relistens at hpr
  simp only [Bool.and_eq_true, beq_iff_eq] at hpr
  exact hpr.1

private theorem actionOk_toListen {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (h : ActionOk cfg a p x) (htl : x.d.action = .toListen) :
    phase a p = .synReceived ∧ passiveOpen p = true := by
  suffices hsync : SyncedActionOk cfg a p x .toListen from syncedActionOk_toListen hsync
  unfold ActionOk at h
  by_cases hre : (phase a p != .start && x.seg.header.flags.rst && !rstEchoAccepted cfg a p x) = true
  · simp only [hre, ↓reduceIte, htl] at h; cases h
  · simp only [hre, Bool.false_eq_true, ↓reduceIte] at h
    cases hph : phase a p with
    | start => simp only [hph, htl] at h; split_ifs at h; simp at h
    | synSent =>
      simp only [hph, htl] at h
      split_ifs at h; simp at h
    | synReceived | synchronized =>
      simp only [hph] at h
      rcases h with ⟨_, _, _, htw⟩ | hrest
      · rcases htw with ⟨_, _, _, hr⟩ | ⟨_, hr⟩
        · simp [twReopenOk, htl] at hr
        · split_ifs at hr <;> simp [twReopenOk, htl] at hr
      · rw [htl] at hrest
        split_ifs at hrest <;>
          first
          | exact hrest
          | (simp at hrest; done)
          | (rcases hrest with hr | ⟨_, _, _, _, hc⟩ | ⟨_, _, _, hs⟩;
             · simp at hr
             · unfold ChallengeOk at hc; simp at hc
             · exact hs)

theorem actionOk_reopen_facts {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}
    (h : ActionOk cfg a p x) (hre : x.d.action = .reopen) :
    timeWait a p = true ∧ (peerSyn p).isSome = true ∧
    x.seg.isInitialSyn = true ∧ x.seg.header.flags.rst = false := by
  have hnc : ∀ (act : RxAction), ChallengeOk cfg x.d.throttled act → act ≠ .reopen := by
    intro act hc h0; subst h0; unfold ChallengeOk at hc; rcases hc with h1 | ⟨-, -, h1⟩ <;> cases h1
  have hns : ∀ (act : RxAction), SyncedActionOk cfg a p x act → act ≠ .reopen := by
    intro act hs h0; subst h0; dsimp only [SyncedActionOk] at hs
    repeat (first | split at hs
                  | (exact absurd rfl (hnc _ hs))
                  | (rcases hs with hs | hs)
                  | cases hs
                  | (unfold ackAction at hs; split_ifs at hs))
  dsimp only [ActionOk] at h
  split at h
  · rw [hre] at h; cases h
  · cases hph : phase a p with
    | start => rw [hph] at h; dsimp only at h; split_ifs at h <;> simp [hre] at h
    | synSent => rw [hph] at h; dsimp only at h; split_ifs at h <;> simp [hre] at h
    | synReceived | synchronized =>
      have hps : (peerSyn p).isSome = true := by
        unfold phase at hph
        cases hp' : (peerSyn p).isSome with
        | true => rfl
        | false =>
          simp only [hp', established, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hph
          split at hph <;> cases hph
      rw [hph] at h; dsimp only at h
      rcases h with ⟨htw, hinit, hrst, -⟩ | hrest
      · exact ⟨htw, hps, hinit, hrst⟩
      · exfalso
        split at hrest
        · split at hrest <;> (rw [hre] at hrest; cases hrest)
        · split at hrest
          · rw [hre] at hrest; cases hrest
          · split at hrest
            · exact hns _ hrest hre
            · split at hrest
              · exact hns _ hrest hre
              · split at hrest
                · exact hns _ hrest hre
                · rcases hrest with h1 | ⟨-, -, -, -, h2⟩ | ⟨-, -, -, h3⟩
                  · split at h1 <;> (try split at h1) <;> (rw [hre] at h1; cases h1)
                  · exact hnc _ h2 hre
                  · exact hns _ h3 hre

theorem startPrefix_passive_of_toListen {Message Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {l : List (Ev Message)} {reopened : Bool}
    (hShape : ShapeOk (entries l))
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a (proj (entries l)))
    (hSynReq : SynRequiresOpenOk a (entries l) reopened)
    (calls : UserCallsStateOk a (entries l) reopened)
    (hlast_tl : (∃ x_last, (proj (entries l)).getLast? = some (.received x_last) ∧ x_last.d.action = .toListen) ∨
      (∃ t0, (proj (entries l)).getLast? = some (.closed t0 .toListenTimeout))) :
    let n0 := ((List.range (l.length + 1)).filter fun n =>
      phase a (proj (entries (l.take n))) == .start).getLast?.getD 0
    phase a (proj (entries (l.take n0))) = .start ∧
    activeOpen (l.take n0) = false ∧
    ended (proj (entries (l.take n0))) = false := by
  set p := proj (entries l)
  have hne_p : p ≠ [] := by
    intro h0
    rcases hlast_tl with ⟨_, hx, _⟩ | ⟨_, ht⟩
    · rw [h0] at hx; cases hx
    · rw [h0] at ht; cases ht
  obtain ⟨init_p, last_p, hsp_p⟩ := (List.eq_nil_or_concat p).resolve_left hne_p
  rw [List.concat_eq_append] at hsp_p
  have hlast_is : p.getLast? = some last_p := by rw [hsp_p]; simp
  have ⟨hph_sr, hpass_init⟩ :
      phase a init_p = .synReceived ∧ passiveOpen init_p = true := by
    rcases hlast_tl with ⟨x_last, hx_last, hact_tl⟩ | ⟨t0, ht0⟩
    · have hlast_eq : last_p = .received x_last := Option.some.inj (hlast_is.symm.trans hx_last)
      subst hlast_eq
      have hev_last := hv.2.2.2.2.2.2.2.2.2.2 (init_p, .received x_last)
        (by rw [hsp_p, Uniq.withPrefix_snoc]; simp)
      have hact_last := hev_last.received_action
      have hsp_ok : phase a init_p = .synReceived ∧ passiveOpen init_p = true := by
        by_cases hdisc : (discardsSyn x_last.arrival || (x_last.seg.header.flags.syn && net.localGroup)) = true
        · simp only [hdisc, ↓reduceIte, hact_tl] at hact_last; cases hact_last
        · simp only [hdisc, Bool.false_eq_true, ↓reduceIte] at hact_last
          exact actionOk_toListen hact_last hact_tl
      exact hsp_ok
    · have hlast_eq : last_p = .closed t0 .toListenTimeout := Option.some.inj (hlast_is.symm.trans ht0)
      subst hlast_eq
      have hev_last := hv.2.2.2.2.2.2.2.2.2.2 (init_p, .closed t0 .toListenTimeout)
        (by rw [hsp_p, Uniq.withPrefix_snoc]; simp)
      have hrel : relistens a init_p = true := hev_last.2.2.2.2.2.2
      simp only [relistens, Bool.and_eq_true, beq_iff_eq] at hrel
      exact hrel.1
  have hps_init_some : (peerSyn init_p).isSome = true := by
    unfold phase at hph_sr
    cases hps : (peerSyn init_p).isSome with
    | true => rfl
    | false => simp [hps, established] at hph_sr; split at hph_sr <;> cases hph_sr
  set filt := (List.range (l.length + 1)).filter fun n =>
    phase a (proj (entries (l.take n))) == .start
  set n0 := filt.getLast?.getD 0
  have h0m : 0 ∈ filt := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr (Nat.succ_pos _), by
      simp [phase, established, peerSyn, rxs, ourSyns, txs, ourFinSeq, entries, proj]⟩
  have hn0_phase : phase a (proj (entries (l.take n0))) = .start := by
    rcases hgl : filt.getLast? with _ | m
    · exact absurd (List.getLast?_eq_none_iff.mp hgl) (List.ne_nil_of_mem h0m)
    · have hm := (List.mem_filter.mp (List.mem_of_getLast? hgl)).2
      have hn0_eq : n0 = m := by simp [n0, hgl]
      rw [hn0_eq]; exact eq_of_beq hm
  obtain ⟨peer, peerInit⟩ := Option.isSome_iff_exists.mp hps_init_some
  have peerAppend {x : Rx} {trace : List Event} (tail : List Event)
      (seen : peerSyn trace = some x) : peerSyn (trace ++ tail) = some x := by
    unfold peerSyn at seen ⊢
    rw [show rxs (trace ++ tail) = rxs trace ++ rxs tail by simp [rxs, List.filterMap_append],
      List.find?_append, seen]
    rfl
  have peerLog : peerSyn p = some peer := by
    rw [hsp_p]
    exact peerAppend _ peerInit
  have passive : peer.d.activeOpen = false := by
    simpa [passiveOpen, peerInit] using hpass_init
  have existsPeer : ∃ k, (peerSyn (proj (entries (l.take k)))).isSome = true := by
    refine ⟨l.length, ?_⟩
    rw [List.take_length]
    change (peerSyn p).isSome = true
    rw [peerLog]
    rfl
  have firstPos : Nat.find existsPeer ≠ 0 := by
    intro zero
    have found := Nat.find_spec existsPeer
    rw [zero] at found
    simp [entries, proj, peerSyn, rxs] at found
  obtain ⟨i, first⟩ := Nat.exists_eq_succ_of_ne_zero firstPos
  have firstBound : Nat.find existsPeer ≤ l.length :=
    Nat.find_min' existsPeer (by
      rw [List.take_length]
      change (peerSyn p).isSome = true
      rw [peerLog]
      rfl)
  have inRange : i < l.length := by omega
  let before := proj (entries (l.take i))
  have noPeer : peerSyn before = none := by
    cases seen : peerSyn before with
    | none => rfl
    | some x =>
      have found : (peerSyn (proj (entries (l.take i)))).isSome = true := by
        change (peerSyn before).isSome = true
        rw [seen]
        rfl
      have minimum := Nat.find_min' existsPeer found
      omega
  have step : l.take (i + 1) = l.take i ++ [l[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem inRange, Option.toList_some]
  have splitLog : l = l.take (i + 1) ++ l.drop (i + 1) := (List.take_append_drop _ _).symm
  have prefixPeer : peerSyn (proj (entries (l.take (i + 1)))) = some peer := by
    have found := Nat.find_spec existsPeer
    rw [first] at found
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp found
    have atEnd := peerAppend (proj (entries (l.drop (i + 1)))) hx
    have splitProj : p = proj (entries (l.take (i + 1))) ++ proj (entries (l.drop (i + 1))) := by
      dsimp only [p]
      conv_lhs => rw [splitLog, entries_append, Uniq.proj_append]
    rw [← splitProj, peerLog] at atEnd
    exact hx.trans atEnd.symm
  have nextRx : peer ∈ rxs (proj (entries [l[i]])) := by
    rw [step, entries_append, Uniq.proj_append] at prefixPeer
    change peerSyn (before ++ proj (entries [l[i]])) = some peer at prefixPeer
    unfold peerSyn at noPeer prefixPeer
    rw [show rxs (before ++ proj (entries [l[i]])) = rxs before ++ rxs (proj (entries [l[i]])) by
      simp [rxs, List.filterMap_append], List.find?_append, noPeer] at prefixPeer
    exact List.mem_of_find?_eq_some prefixPeer
  obtain ⟨event, eventMem, receive⟩ := List.mem_filterMap.mp nextRx
  have eventEq : event = .received peer := by
    cases event <;> simp [Event.rx?] at receive ⊢
    exact receive
  subst event
  obtain ⟨ent, entMem, observation⟩ := List.mem_filterMap.mp eventMem
  have eventShape : l[i] = Ev.entry ent := by
    cases found : l[i] <;> simp [found, entries] at entMem ⊢
    · exact entMem.symm
    · subst ent
      cases observation
  have entInLog : ent ∈ entries l := by
    conv_lhs => rw [splitLog, step, eventShape, entries_append, entries_append]
    simp [entries]
  obtain ⟨m, entEq⟩ : ∃ m, ent = Entry.received peer m := by
    cases ent <;> simp [Entry.event?] at observation ⊢
    case wire e =>
      subst e
      exact (hShape _ entInLog).elim
    case received x m =>
      exact observation
    case user t u =>
      cases u <;> cases observation
  subst ent
  have atPeer : proj (entries (l.take (i + 1))) = before ++ [.received peer] := by
    rw [step, eventShape, entries_append, Uniq.proj_append]
    rfl
  have prefixEntry : (entries (l.take i), Entry.received peer m) ∈ prefixes (entries l) := by
    have entrySplit : entries l = entries (l.take i) ++ [Entry.received peer m] ++
        entries (l.drop (i + 1)) := by
      conv_lhs => rw [splitLog, step, eventShape, entries_append, entries_append]
      rfl
    rw [entrySplit]
    exact mem_prefixes_split _ _ _
  have peerFacts : peer.seg.isSyn = true ∧ peer.d.action = .process := by
    have selected := List.find?_some peerLog
    simpa only [Bool.and_eq_true, beq_iff_eq] using selected
  have marker := (hSynReq _ prefixEntry).2 (by
    change (peerSyn before).isNone = true
    rw [noPeer]
    rfl) peerFacts.1 peerFacts.2
  have inactive : activeOpen (l.take i) = false := by
    change openedActively (entries (l.take i)) = false
    exact marker.1.symm.trans passive
  have traceSplit : p = before ++ [.received peer] ++ proj (entries (l.drop (i + 1))) := by
    dsimp only [p]
    conv_lhs => rw [splitLog, entries_append, Uniq.proj_append, atPeer]
  have beforeOpen : ended before = false := by
    have found : p[before.length]? = some (.received peer) := by
      rw [traceSplit, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have prefixWitness := Uniq.mem_withPrefix_of_getElem? p found
    rw [traceSplit, List.append_assoc, List.take_left] at prefixWitness
    exact (hv.2.2.2.2.2.2.2.2.2.2 _ (by simpa only [traceSplit, List.append_assoc] using prefixWitness)).2.1
  have beforeFirst : n0 ≤ i := by
    by_contra! past
    have ge : i + 1 ≤ n0 := by omega
    have hsplit : proj (entries (l.take n0)) =
        proj (entries (l.take (i + 1))) ++ proj (entries ((l.take n0).drop (i + 1))) := by
      conv_lhs => rw [← List.take_append_drop (i + 1) (l.take n0), List.take_take,
        Nat.min_eq_left ge, entries_append, Uniq.proj_append]
    have found := peerAppend (proj (entries ((l.take n0).drop (i + 1)))) prefixPeer
    rw [← hsplit] at found
    unfold phase at hn0_phase
    rw [found] at hn0_phase
    split at hn0_phase <;> simp at hn0_phase
  have beforeSplit : before = proj (entries (l.take n0)) ++ proj (entries ((l.take i).drop n0)) := by
    unfold before
    conv_lhs => rw [← List.take_append_drop n0 (l.take i), List.take_take,
      Nat.min_eq_left beforeFirst, entries_append, Uniq.proj_append]
  exact ⟨hn0_phase, activeOpen_prefix_false calls inactive beforeOpen beforeFirst,
    ended_prefix_false _ _ (beforeSplit ▸ beforeOpen)⟩

theorem hardPassive_startPrefix {Message Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {a : Agreed} {l : List (Ev Message)} {reopened : Bool}
    (valid : ValidTraceUntimed cfgOf secret net tolPpm a (proj (entries l)))
    (calls : UserCallsStateOk a (entries l) reopened)
    {k t : Nat} (hard : l[k]? = some (.entry (.wire (.closed t (.hardIcmp true)))))
    (passive : openedPassively (entries (l.take k)) = true) :
    let n := ((List.range (l.length + 1)).filter fun n =>
      phase a (proj (entries (l.take n))) == .start).getLast?.getD 0
    phase a (proj (entries (l.take n))) = .start ∧
    activeOpen (l.take n) = false ∧ ended (proj (entries (l.take n))) = false := by
  let pr := proj (entries (l.take k))
  let finish := Event.closed t (.hardIcmp true)
  have atClose : proj (entries (l.take (k + 1))) = pr ++ [finish] := by
    rw [List.take_add_one, hard, Option.toList_some, entries_append, Uniq.proj_append]
    rfl
  have decomp {j i : Nat} (hle : j ≤ i) :
      proj (entries (l.take i)) =
        proj (entries (l.take j)) ++ proj (entries ((l.take i).drop j)) := by
    conv_lhs => rw [← List.take_append_drop j (l.take i), List.take_take, Nat.min_eq_left hle,
      entries_append, Uniq.proj_append]
  have splitTrace : proj (entries l) = pr ++ [finish] ++ proj (entries (l.drop (k + 1))) := by
    conv_lhs => rw [← List.take_append_drop (k + 1) l, entries_append, Uniq.proj_append, atClose]
  have eventOk := valid.2.2.2.2.2.2.2.2.2.2 (pr, finish) (by
    have indexed : (proj (entries l))[pr.length]? = some finish := by
      rw [splitTrace, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have witness := Uniq.mem_withPrefix_of_getElem? (proj (entries l)) indexed
    rw [splitTrace, List.append_assoc]
    simpa only [splitTrace, List.append_assoc, List.take_left] using witness)
  have prevNotEnded : ended pr = false := eventOk.2.1
  have prevPhase : phase a pr = .synSent ∨ phase a pr = .synReceived :=
    eventOk.2.2.2.2.2.2
  have noStart (tail : List Event) : phase a (pr ++ tail) ≠ .start := by
    by_cases hp : (peerSyn pr).isSome = true
    · have keep := Uniq.peerSyn_isSome_mono pr tail hp
      unfold phase
      rw [keep]
      split <;> simp
    · have hps : (peerSyn pr).isSome = false := Bool.eq_false_iff.mpr hp
      have hs : (ourSyns pr).isEmpty = false := by
        cases h : (ourSyns pr).isEmpty
        · rfl
        · have other : phase a pr ≠ .synSent ∧ phase a pr ≠ .synReceived := by
            simp only [phase, hps, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, h]
            split <;> simp
          exact (prevPhase.elim other.1 other.2).elim
      have keep : (ourSyns (pr ++ tail)).isEmpty = false := by
        have joined : ourSyns (pr ++ tail) = ourSyns pr ++ ourSyns tail := by
          simp [ourSyns, txs, List.filterMap_append]
        have nonempty : ourSyns pr ≠ [] := by simpa using hs
        simp [joined, nonempty]
      simp only [phase, keep, Bool.false_eq_true, ↓reduceIte]
      split
      · simp
      · split <;> simp
  let filt := (List.range (l.length + 1)).filter fun n =>
    phase a (proj (entries (l.take n))) == .start
  let n := filt.getLast?.getD 0
  have hstart : phase a (proj (entries (l.take n))) = .start := by
    cases hl : filt.getLast? with
    | none =>
      have hzero : 0 ∈ filt := by simp [filt, entries, proj, phase, established, peerSyn, ourSyns, rxs, txs, ourFinSeq]
      exact (List.ne_nil_of_mem hzero (List.getLast?_eq_none_iff.mp hl)).elim
    | some m =>
      have hm := (List.mem_filter.mp (List.mem_of_getLast? hl)).2
      simpa only [n, hl, Option.getD_some] using (eq_of_beq hm)
  have hk : n ≤ k := by
    by_contra! hkn
    have hmore := decomp (Nat.succ_le_of_lt hkn)
    rw [atClose, List.append_assoc] at hmore
    rw [hmore] at hstart
    exact noStart _ hstart
  refine ⟨hstart, activeOpen_prefix_false calls (activeOpen_false_of_passive _ passive) prevNotEnded hk, ?_⟩
  have hpre := decomp hk
  change ended (proj (entries (l.take k))) = false at prevNotEnded
  rw [hpre] at prevNotEnded
  exact ended_prefix_false _ _ prevNotEnded

end ExtendHelpers

end TcpLayerTopRecoverable
