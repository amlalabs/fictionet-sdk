import RfcFormTcpHeldListen

/-! # An active OPEN record never reads as a passive one -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-- After an active OPEN, the first processed peer `SYN` of any non-reopened
incarnation carries `r.d.activeOpen = true` (`SynRequiresOpenOk`). -/
theorem start_rx_active_of_active {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {x₀ : Tagged Message} {t₀ : Nat} {la₀ : Option Address} {b₀ : Bool} {r₀ : Option (List Nat)}
    (active : tl[0]? = some x₀) (call : x₀.ev = .entry (.user t₀ (.openActive la₀ b₀ r₀)))
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) (notReopened : z.start.isReopened = false) :
    ∀ q r rest, z.proto = q ++ .received r :: rest → peerSyn q = none →
      r.seg.isSyn = true → r.d.action = .process → r.d.activeOpen = true := by
  obtain ⟨net, -, -, trace⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  have hv : ValidTraceUntimed cfgOf secret net tolPpm z.agreed z.proto := trace.2.2.2.2.1
  have sro : SynRequiresOpenOk z.agreed (entries z.log) z.start.isReopened := trace.syn_requires_open
  have noPassive : ∀ t lp, Entry.user t (.openPassive lp) ∉ entries z.log := by
    intro t lp inLog
    obtain ⟨x, firstX, eq⟩ := open_events_first reads openFirst passiveFirst k z atZ _
      (user_entry_mem (rebuilt_call_not_mem reads atZ) inLog) rfl
    rw [active] at firstX
    obtain rfl := Option.some.inj firstX
    rw [call] at eq
    cases eq
  intro q r rest hz peerNone isSyn process
  have hz' := hz
  unfold Conn.proto proj at hz
  obtain ⟨E₁, E₂, split, first, second⟩ := List.filterMap_eq_append_iff.mp hz
  obtain ⟨l₁, e, l₂, split₂, quiet, read, -⟩ := List.filterMap_eq_cons_iff.mp second
  have eMember : e ∈ entries z.log := by rw [split, split₂]; simp
  obtain ⟨m, rfl⟩ : ∃ m, e = .received r m := by
    cases e <;> simp [Entry.event?] at read
    case received r' m => exact ⟨m, by rw [read]⟩
    case user t c => cases c <;> simp [Entry.event?] at read
    case wire ev =>
      subst read
      exact (trace.1 _ eMember).elim
  have whole : entries z.log = (E₁ ++ l₁) ++ Entry.received r m :: l₂ := by
    rw [split, split₂, List.append_assoc]
  have before : proj (E₁ ++ l₁) = q := by
    unfold proj
    rw [List.filterMap_append, first, List.filterMap_eq_nil_iff.mpr quiet, List.append_nil]
  have rule := sro (E₁ ++ l₁, .received r m) (by rw [whole]; exact mem_prefixes_split _ _ _)
  simp only at rule
  have hact_eq := rule.2 (by rw [before, peerNone]; rfl) isSyn process
  rw [hact_eq.1]
  by_cases empty : ourSyns q = []
  · have start : phase z.agreed q = .start := by
      unfold phase
      simp [established, peerNone, empty]
    rcases rule.1 (by rw [before]; exact start) process with listen | ⟨reopened, -⟩ | actOpen
    · exfalso
      unfold listening at listen
      simp only [Bool.and_eq_true, beq_iff_eq] at listen
      obtain ⟨t, c, member, read'⟩ := lastCall_some listen.1.1.1
      cases c <;> simp at read'
      case openPassive lp =>
        exact noPassive t lp (by rw [whole]; exact List.mem_append_left _ member)
    · rw [notReopened] at reopened
      cases reopened
    · unfold activeOpening at actOpen
      simp only [Bool.and_eq_true] at actOpen
      exact actOpen.1.1.1
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ empty
    have hinit : s.isInitialSyn = true :=
      ourSyns_initial_of_peerSyn_none hv q (.received r :: rest) hz' peerNone s hs
    unfold ourSyns txs at hs
    rw [List.mem_filter] at hs
    obtain ⟨s0, hs0_mem, rfl⟩ := List.mem_map.mp hs.1
    obtain ⟨ev0, hev0_mem, hev0_tx⟩ := List.mem_filterMap.mp hs0_mem
    have sent : Event.sent s0 ∈ q := by
      cases ev0 <;> simp [Event.tx?] at hev0_tx
      rw [← hev0_tx]
      exact hev0_mem
    rw [← before] at sent
    obtain ⟨en0, hen0_mem, hen0_proj⟩ := List.mem_filterMap.mp sent
    obtain ⟨ms, rfl⟩ : ∃ ms, en0 = .sent s0 ms := by
      cases en0 <;> simp [Entry.event?] at hen0_proj
      case sent s' ms => exact ⟨ms, by rw [hen0_proj]⟩
      case user t c => cases c <;> simp [Entry.event?] at hen0_proj
      case wire ev =>
        have member : Entry.wire ev ∈ entries z.log := by
          rw [whole]
          exact List.mem_append_left _ hen0_mem
        have impossible := trace.1 (.wire ev) member
        rw [hen0_proj] at impossible
        exact False.elim impossible
    obtain ⟨preS, mid, hsplitS⟩ := List.append_of_mem hen0_mem
    have wholeS : entries z.log = preS ++ Entry.sent s0 ms :: (mid ++ Entry.received r m :: l₂) := by
      rw [whole, hsplitS, List.append_assoc]; rfl
    have hactS : openedActively preS = true :=
      sro (preS, .sent s0 ms) (by rw [wholeS]; exact mem_prefixes_split _ _ _) hinit
    rw [hsplitS]
    unfold openedActively at hactS ⊢
    rw [lastCall_append]
    cases hlc : lastCall (Entry.sent s0 ms :: mid) (fun c => match c with
      | .openActive .. => some true
      | .openPassive _ => some false
      | _ => none) with
    | none => exact hactS
    | some b =>
      cases b with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨t, c, hmem, hread⟩ := lastCall_some hlc
        cases c <;> simp at hread
        case openPassive lp =>
          exact noPassive t lp (by
            rw [whole, hsplitS]
            exact List.mem_append_left _ (List.mem_append_right _ hmem))


/-- A record whose first event is an active OPEN has no hard ICMP close of a
passive OPEN (`CloseCause.hardIcmp true`). -/
def ActiveNoPassiveIcmp {Message : Type} (tl : List (Tagged Message)) : Prop :=
  ∀ (x₀ : Tagged Message) (t₀ : Nat) (la₀ : Option Address) (b₀ : Bool) (r₀ : Option (List Nat)),
    tl[0]? = some x₀ → x₀.ev = .entry (.user t₀ (.openActive la₀ b₀ r₀)) →
    ∀ x ∈ tl, ∀ t, x.ev ≠ .entry (.wire (.closed t (.hardIcmp true)))

/-- How a log can end so that the next returns to LISTEN. -/
theorem nextStart_listen_cases {Message : Type} (c : Conn Message) (b? : Option (Conn Message))
    (h : nextStart c b? = .listen) :
    (∃ p x, c.proto = p ++ [.received x] ∧ x.d.action = .toListen) ∨
    (∃ p t, c.proto = p ++ [.closed t .toListenTimeout]) ∨
    (∃ p t, c.proto = p ++ [.closed t (.hardIcmp true)]) := by
  unfold nextStart at h
  cases hg : c.proto.getLast? with
  | none => rw [hg] at h; cases h
  | some ev =>
    rw [hg] at h
    obtain ⟨p, hp⟩ := List.getLast?_eq_some_iff.mp hg
    cases ev with
    | received x =>
      simp only at h
      by_cases htl : x.d.action = .toListen
      · exact Or.inl ⟨p, x, hp, htl⟩
      · simp only [htl, ↓reduceIte] at h
        split at h <;> cases h
    | closed t c0 =>
      cases c0 with
      | toListenTimeout => exact Or.inr (Or.inl ⟨p, t, hp⟩)
      | hardIcmp passive =>
        cases passive
        · simp at h
        · exact Or.inr (Or.inr ⟨p, t, hp⟩)
      | _ => simp at h
    | _ => simp at h

/-- Since `.resumed` cannot follow another log (`Follows`), no reading contains
a `.resumed` incarnation (`resumed_shape` holds vacuously). -/
theorem resumed_shape {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    {k : Nat} {z : Inc Message} {r : Bool} (atZ : zs[k]? = some z) (hs : z.start = .resumed r) :
    ∃ (j : Nat) (b : Inc Message) (B : List Event) (x : Rx), zs[j]? = some b ∧
      b.proto = B ++ [.received x] ∧ x.d.action = .reopen ∧ z.proto = B ++ pevs z ∧
      z.agreed = b.agreed ∧ (peerSyn B).isSome = true ∧ (ourFinSeq B).isSome = true := by
  cases k with
  | zero => rw [(first_of_recReads reads atZ).1] at hs; cases hs
  | succ m =>
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    have atM : zs[m]? = some zs[m] := List.getElem?_eq_getElem (by omega)
    obtain ⟨b, ⟨-, -, carried⟩, -, -⟩ := follows_at none zs m zs[m] z reads.2.1 atM atZ
    change (match z.start with
      | .fresh => _ | .listen => _ | .reopened => _ | .resumed _ => False) at carried
    rw [hs] at carried
    cases carried

/-- With OPEN calls first, an OPEN event of the record is its first event. -/
theorem open_index_zero {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {i : Nat} {x : Tagged Message} (atI : tl[i]? = some x) (isOpen : x.ev.isOpen = true) : i = 0 := by
  obtain ⟨c, -, tag⟩ := reads.2.2.2.2.2.2.2.1 i x atI
  have fits := tag.2.2.2
  cases hev : x.ev with
  | entry en =>
    rw [hev] at isOpen fits
    cases en with
    | user t call =>
      cases call with
      | openActive la b r =>
        cases hop : x.opens with
        | none => rw [hop] at fits; simp [OpensOk, Ev.openCall] at fits
        | some op => exact openFirst i x t la b r op atI hev hop
      | openPassive la => exact passiveFirst i x t la atI hev
      | _ => simp [Ev.isOpen] at isOpen
    | _ => simp [Ev.isOpen] at isOpen
  | _ => rw [hev] at isOpen; simp [Ev.isOpen] at isOpen

/-- A log of a reading after the first owns no OPEN event. -/
theorem no_open_in_later_own {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) (later : 1 ≤ k) :
    ∀ e ∈ z.own, e.isOpen = false := by
  intro e member
  cases hopen : e.isOpen
  · rfl
  · exfalso
    obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp member
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    have split : zs = zs.take k ++ z :: zs.drop (k + 1) := by
      obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atZ
      conv_lhs => rw [← List.take_append_drop k zs, List.drop_eq_getElem_cons inside, eq]
    let before := ((zs.take k).map fun z => z.own).flatten
    have flat : tl.map Tagged.ev = before ++ z.own ++ ((zs.drop (k + 1)).map fun z => z.own).flatten := by
      rw [reads.2.2.2.2.2.1]
      conv_lhs => rw [split]
      simp [before, List.flatten_append, List.append_assoc]
    have atIdx : (tl.map Tagged.ev)[before.length + j]? = some e := by
      rw [flat, List.append_assoc, List.getElem?_append_right (by omega)]
      simpa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atJ).1] using atJ
    rw [List.getElem?_map] at atIdx
    cases atT : tl[before.length + j]? with
    | none => rw [atT] at atIdx; cases atIdx
    | some x =>
      rw [atT] at atIdx
      have same : x.ev = e := Option.some.inj atIdx
      have zero := open_index_zero reads openFirst passiveFirst atT (by rw [same]; exact hopen)
      have at0 : zs[0]? = some zs[0] := List.getElem?_eq_getElem (by omega)
      have closed := ended_of_lt_pred reads.2.1 at0 (by omega)
      have nonempty : zs[0].own ≠ [] := by
        intro empty
        have proto : zs[0].proto = [] := by
          rw [proto_eq_carried_append_pevs, (first_of_recReads reads at0).2]
          simp [pevs, empty, entries, proj]
        rw [proto] at closed
        cases closed
      have takeHead : (zs.take k).head? = some zs[0] := by
        have hk : 0 < k := by omega
        rw [List.head?_eq_getElem?]
        simp [List.getElem?_take, hk, at0]
      have beforePos : 0 < before.length := by
        obtain ⟨rest, eq⟩ : ∃ rest, zs.take k = zs[0] :: rest := by
          cases ht : zs.take k with
          | nil => rw [ht] at takeHead; cases takeHead
          | cons h t =>
            rw [ht] at takeHead
            simp only [List.head?_cons, Option.some.injEq] at takeHead
            exact ⟨t, by rw [takeHead]⟩
        simp only [before, eq, List.map_cons, List.flatten_cons, List.length_append]
        exact Nat.lt_of_lt_of_le (List.length_pos_of_ne_nil nonempty) (Nat.le_add_right _ _)
      omega

/-- On a record whose first event is an active OPEN and which has no hard ICMP
close of a passive OPEN, an active `openActive` entry never appears in any
incarnation after the first. -/
theorem no_openActive_in_later {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {x₀ : Tagged Message} {t₀ : Nat} {la₀ : Option Address} {b₀ : Bool} {r₀ : Option (List Nat)}
    (active : tl[0]? = some x₀) (call : x₀.ev = .entry (.user t₀ (.openActive la₀ b₀ r₀)))
    (noPassiveIcmp : ∀ x ∈ tl, ∀ t, x.ev ≠ .entry (.wire (.closed t (.hardIcmp true)))) :
    ∀ (k : Nat) (z : Inc Message), zs[k]? = some z → 1 ≤ k →
      ∀ t la b r, Entry.user t (.openActive la b r) ∉ entries z.log := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro z atZ later t la b r memLog
  cases k with
  | zero => omega
  | succ m =>
    have inLog := user_entry_mem (rebuilt_call_not_mem reads atZ) memLog
    rcases List.mem_append.mp inLog with inCarried | inOwn
    · have inside := (List.getElem?_eq_some_iff.mp atZ).1
      have atM : zs[m]? = some zs[m] := List.getElem?_eq_getElem (by omega)
      obtain ⟨b', ⟨-, how, carried⟩, -, -⟩ := follows_at none zs m zs[m] z reads.2.1 atM atZ
      change (match z.start with
        | .fresh => z.carried = []
        | .listen => z.carried = listenCarried zs[m].agreed zs[m].toConn.log
        | .reopened => ∃ x y m', zs[m].toConn.log.getLast? = some (.entry (.received x m')) ∧
            y.d.action = .process ∧ z.carried = reopenCarried zs[m].toConn.log y m'
        | .resumed _ => False) at carried
      cases hs : z.start with
      | fresh => rw [hs] at carried; rw [carried] at inCarried; cases inCarried
      | resumed _ => rw [hs] at carried; cases carried
      | reopened =>
        rw [hs] at carried
        obtain ⟨-, y, m', -, -, eq⟩ := carried
        rw [eq] at inCarried
        unfold reopenCarried settingsCarried at inCarried
        rcases List.mem_append.mp inCarried with h | h
        · have := (List.mem_filter.mp h).2
          simp [Ev.setting, Entry.setting, UserCall.isSetting] at this
        · simp at h
      | listen =>
        rw [hs] at carried
        rw [carried] at inCarried
        have inPrev := mem_listenCarried inCarried
        cases m with
        | succ m' =>
          have inPrevEntries : Entry.user t (.openActive la b r) ∈ entries zs[m' + 1].log := by
            generalize zs[m' + 1].log = lg at inPrev ⊢
            clear * - inPrev
            induction lg with
            | nil => cases inPrev
            | cons e rest ihL =>
              cases e with
              | entry en =>
                rcases List.mem_cons.mp inPrev with h | h
                · cases h; exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (ihL h)
              | rebuilt en =>
                rcases List.mem_cons.mp inPrev with h | h
                · cases h
                · exact List.mem_cons_of_mem _ (ihL h)
              | dropped => exact ihL (by simpa [entries] using inPrev)
              | reset _ _ _ =>
                rcases List.mem_cons.mp inPrev with h | h
                · cases h
                · exact List.mem_cons_of_mem _ (ihL h)
          exact ih (m' + 1) (by omega) zs[m' + 1] atM (by omega) t la b r inPrevEntries
        | zero =>
          have startFresh : zs[0].start = .fresh := (first_of_recReads reads atM).1
          have next : nextStart zs[0].toConn b' = .listen := by
            rcases how with h | ⟨h, _⟩
            · exact (show z.start = _ from h) ▸ hs
            · exact h
          obtain ⟨net, -, -, trace⟩ := reads.2.2.2.2.2.2.2.2 zs[0] (List.mem_of_getElem? atM)
          have hv : ValidTraceUntimed cfgOf secret net tolPpm zs[0].agreed zs[0].proto :=
            trace.2.2.2.2.1
          have passive : ∀ p e, zs[0].proto = p ++ [e] → ended (p ++ [e]) = true →
              phase zs[0].agreed p = .synReceived → passiveOpen p = true → False := by
            intro p e split _ synRcvd passiveP
            have startAct := start_rx_active_of_active reads openFirst passiveFirst active call atM
              (by simp [startFresh, Start.isReopened])
            have notPassive := active_open_not_passive startAct p [e] split
              (peerSyn_of_phase (Or.inl synRcvd))
            rw [notPassive] at passiveP
            cases passiveP
          rcases nextStart_listen_cases zs[0].toConn b' next with
            ⟨p, x, split, toListen⟩ | ⟨p, t', split⟩ | ⟨p, t', split⟩
          · have hev := hv.2.2.2.2.2.2.2.2.2.2 (p, .received x)
              (by rw [show zs[0].proto = _ from split]; exact mem_withPrefix_split p _ [])
            have hrecv : RecvOk net (cfgOf secret) zs[0].agreed p x := hev.2.2.2.2.2.2
            have hif := hrecv.2.2.2.2.2.2.2.1
            have hact : ActionOk net (cfgOf secret) zs[0].agreed p x := by
              split at hif
              · rw [toListen] at hif; cases hif
              · exact hif
            obtain ⟨syn, pas⟩ := actionOk_toListen _ _ _ _ hact toListen
            exact passive p _ split (by rw [ended_snoc]; simp [toListen]) syn pas
          · have hev := hv.2.2.2.2.2.2.2.2.2.2 (p, .closed t' .toListenTimeout)
              (by rw [show zs[0].proto = _ from split]; exact mem_withPrefix_split p _ [])
            have close : CloseOk zs[0].agreed p t' .toListenTimeout := hev.2.2.2.2.2.2
            obtain ⟨syn, pas⟩ := relistens_phase_passive close
            exact passive p _ split (by rw [ended_snoc]; simp) syn pas
          · have member : Event.closed t' (.hardIcmp true) ∈ zs[0].proto := by
              rw [show zs[0].proto = _ from split]; simp
            obtain inTl | ⟨y, m', bad⟩ := events_of_tl reads 0 zs[0] atM _
              (closed_mem (rebuilt_wire_not_mem reads atM) member)
            · obtain ⟨x, xIn, xEv⟩ := List.mem_map.mp inTl
              exact noPassiveIcmp x xIn t' xEv
            · cases bad
    · have := no_open_in_later_own reads openFirst passiveFirst atZ later _ inOwn
      simp [Ev.isOpen] at this

end Uniq
end HostCalls
end TcpProtoSpec
