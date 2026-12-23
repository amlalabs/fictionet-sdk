import RfcFormTcpHeldListenAgain

/-! # The readback of the last connection log -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## The readback -/

theorem carried_nil_of_fresh {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) {k : Nat} {z : Inc Message}
    (atZ : zs[k]? = some z) (fresh : z.start = .fresh) : z.carried = [] := by
  cases k with
  | zero => exact (first_of_recReads reads atZ).2
  | succ m =>
    have inside := (List.getElem?_eq_some_iff.mp atZ).1
    have atM : zs[m]? = some zs[m] := List.getElem?_eq_getElem (by omega)
    obtain ⟨b, ⟨-, -, carried⟩, -, -⟩ := follows_at none zs m zs[m] z reads.2.1 atM atZ
    change (match z.start with
      | .fresh => z.carried = [] | .listen => _ | .reopened => _ | .resumed _ => _) at carried
    rw [fresh] at carried
    exact carried

theorem flatten_split_at {Message : Type} {zs : List (Inc Message)} {k : Nat} {z : Inc Message}
    (atZ : zs[k]? = some z) :
    (zs.map pevs).flatten = ((zs.take k).map pevs).flatten ++ pevs z ++ ((zs.drop (k + 1)).map pevs).flatten := by
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atZ
  conv_lhs => rw [← List.take_append_drop k zs, List.drop_eq_getElem_cons inside, eq]
  simp [List.flatten_append, List.append_assoc]

/-- An active OPEN in a reading's log makes the record's first event an
active OPEN. -/
theorem active_first_of_activeOpen {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) (active : activeOpen z.log = true) :
    ∃ x₀ t₀ la₀ b₀ r₀, tl[0]? = some x₀ ∧ x₀.ev = .entry (.user t₀ (.openActive la₀ b₀ r₀)) := by
  by_contra no
  push Not at no
  have := activeOpen_false reads openFirst passiveFirst (fun x t la b r h e => no x t la b r h e) atZ
  rw [active] at this
  cases this

/-- An active OPEN in the log of a log of a reading after the first is
carried: such a log neither starts afresh nor reopened, nor in LISTEN for an
actively opened record, and one that resumes TIME-WAIT is synchronized. -/
theorem later_activeOpen {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) (later : 1 ≤ k)
    (active : activeOpen z.log = true) : phase z.agreed z.proto ≠ .start := by
  obtain ⟨x₀, t₀, la₀, b₀, r₀, first, call⟩ := active_first_of_activeOpen reads openFirst passiveFirst atZ active
  unfold activeOpen at active
  obtain ⟨t, c, member, read⟩ := lastCall_some (beq_iff_eq.mp active)
  cases c <;> simp at read
  case openActive la b r =>
  exact (no_openActive_in_later reads openFirst passiveFirst first call
    (noPassiveIcmp x₀ t₀ la₀ b₀ r₀ first call) k z atZ later t la b r member).elim


/-- The log is in LISTEN: it has not ended, no connection began, and its
latest OPEN is passive (`stateOf`). -/
def inListen {Message : Type} (z : Inc Message) : Bool :=
  !ended z.proto && phase z.agreed z.proto == .start && listens z.log

/-- What a record in LISTEN awaits after the whole log is read off its
reading's last connection log. -/
theorem recordAt_listening {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {nm : Nat} {c : Inc Message}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg (subLog nm log) (cs nm) s h₀)
    (last : (cs nm).getLast? = some c) :
    (recordAt cs log nm).listening = if inListen c then (awaitsAt nm log).toList else [] := by
  have length : (subLog nm log).length = ((cs nm).map fun z => z.own).flatten.length := by
    have := congrArg List.length reads.2.2.2.2.2.1
    simpa using this
  unfold recordAt stateOf
  rw [length, current_last (cs nm) c last]
  unfold inListen Conn.proto
  dsimp only
  cases ended (proj (entries c.log)) <;> cases phase c.agreed (proj (entries c.log)) == .start <;>
    cases listens c.log <;> cases activeOpen c.log <;> cases awaitsAt nm log <;> simp

/-- A log with no protocol event and no OPEN holds nothing. -/
theorem holds_nothing {Message : Type} {z : Inc Message} (quiet : z.proto = [])
    (noOpen : ∀ t c, Entry.user t c ∈ entries z.log → (Ev.entry (.user t c) : Ev Message).isOpen = false) :
    tcbsOf z = [] ∧ inListen z = false := by
  have listens : listens z.log = false := by
    cases h : listens z.log
    · rfl
    · obtain ⟨t, c, member, read⟩ := lastCall_some (beq_iff_eq.mp h)
      have := noOpen t c member
      cases c <;> simp [Ev.isOpen] at read this
  have active : activeOpen z.log = false := by
    cases h : activeOpen z.log
    · rfl
    · obtain ⟨t, c, member, read⟩ := lastCall_some (beq_iff_eq.mp h)
      have := noOpen t c member
      cases c <;> simp [Ev.isOpen] at read this
  have start : (phase z.agreed z.proto == .start) = true := by rw [quiet]; rfl
  simp only [tcbsOf, inListen, listens, active, start, Bool.and_false, ↓reduceIte, Bool.false_eq_true,
    ite_self, and_self]

/-- An ended log holds nothing. -/
theorem ended_holds_nothing {Message : Type} {z : Inc Message} (closed : ended z.proto = true) :
    tcbsOf z = [] ∧ inListen z = false := by
  simp [tcbsOf, inListen, closed]

/-- A log past its start is not in LISTEN. -/
theorem inListen_of_tcbs {Message : Type} {z : Inc Message} {p : Lookup.Pair Address}
    (tcb : tcbsOf z = [p]) : inListen z = false := by
  unfold tcbsOf at tcb
  unfold inListen
  cases h₁ : ended z.proto <;> cases h₂ : phase z.agreed z.proto == .start <;>
    cases h₃ : listens z.log <;> simp_all

/-- A log after the first that starts afresh has no OPEN. -/
theorem fresh_no_open {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k + 1]? = some z) (fresh : z.start = .fresh)
    {t : Nat} {c : UserCall} (member : Entry.user t c ∈ entries z.log) :
    (Ev.entry (.user t c) : Ev Message).isOpen = false := by
  have inLog := user_entry_mem (rebuilt_call_not_mem reads atZ) member
  unfold Conn.log at inLog
  rw [carried_nil_of_fresh reads atZ fresh, List.nil_append] at inLog
  exact no_open_in_later_own reads openFirst passiveFirst atZ (by omega) _ inLog

/-- A log after the first that starts afresh holds nothing before its first
protocol event. -/
theorem fresh_holds_nothing {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k + 1]? = some z) (fresh : z.start = .fresh)
    (quiet : z.proto = []) : tcbsOf z = [] ∧ inListen z = false :=
  holds_nothing quiet fun _ _ => fresh_no_open reads openFirst passiveFirst atZ fresh

/-- A log whose events hold the record's passive OPEN has it as its latest
OPEN. -/
theorem listens_of_passive {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) {t : Nat} {la : Option Address}
    (member : Ev.entry (.user t (.openPassive la)) ∈ z.log) : listens z.log = true := by
  obtain ⟨x, first, eq⟩ := open_events_first reads openFirst passiveFirst k z atZ _ member rfl
  unfold listens
  rw [beq_iff_eq]
  cases h : lastCall (entries z.log) (fun c => match c with
      | .openPassive _ => some true
      | .openActive .. => some false
      | _ => none) with
  | none =>
    unfold lastCall at h
    rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
    obtain ⟨a, b, split⟩ := List.append_of_mem member
    have := h (.user t (.openPassive la)) (by rw [split, entries_append]; simp [entries])
    cases this
  | some b =>
    cases b with
    | true => rfl
    | false =>
      obtain ⟨t', c, inLog, read⟩ := lastCall_some h
      cases c <;> simp at read
      case openActive la' b r =>
        obtain ⟨x', first', eq'⟩ := open_events_first reads openFirst passiveFirst k z atZ _
          (user_entry_mem (rebuilt_call_not_mem reads atZ) inLog) rfl
        rw [first] at first'
        obtain rfl := Option.some.inj first'
        rw [← eq] at eq'
        cases eq'

/-- For one record with protocol events, the last log of every reading holds
the same TCB and is in LISTEN alike, when the first reading's last log has
ended, is in LISTEN with no protocol event, or holds its own pair as a TCB. -/
theorem last_holds_eq {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (backX : ReturnsToListen xs) (backY : ReturnsToListen ys)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    (readLocal : ∀ x ∈ tl, ∀ t la b r op,
      x.ev = .entry (.user t (.openActive la b r)) → x.opens = some op → ∃ a, la = some a)
    (protocol : proj (entries (tl.map Tagged.ev)) ≠ [])
    {c d : Inc Message} (lastC : xs.getLast? = some c) (lastD : ys.getLast? = some d)
    (canon : ended c.proto = true ∨ (c.proto = [] ∧ listens c.log = true) ∨ tcbsOf c = [c.pair]) :
    tcbsOf d = tcbsOf c ∧ inListen d = inListen c := by
  have atC : xs[xs.length - 1]? = some c := by rwa [← List.getLast?_eq_getElem?]
  have atD : ys[ys.length - 1]? = some d := by rwa [← List.getLast?_eq_getElem?]
  have insideC := (List.getElem?_eq_some_iff.mp atC).1
  have insideD := (List.getElem?_eq_some_iff.mp atD).1
  have flatEq : (xs.map pevs).flatten = (ys.map pevs).flatten := by
    rw [← proj_entries_flatten, ← proj_entries_flatten, ← left.2.2.2.2.2.1, ← right.2.2.2.2.2.1]
  by_cases liveC : c.proto ≠ [] ∧ ended c.proto = false
  · obtain ⟨nonempty, live⟩ := liveC
    by_cases synced : phase c.agreed c.proto = .start
    · rcases canon with closed | ⟨empty, -⟩ | tcb
      · rw [live] at closed; cases closed
      · exact (nonempty empty).elim
      have startC : (phase c.agreed c.proto == .start) = true := by simp [synced]
      have activeC : activeOpen c.log = true := by
        unfold tcbsOf at tcb
        rw [live, startC] at tcb
        simp only [Bool.false_eq_true, ↓reduceIte] at tcb
        split at tcb
        · cases tcb
        · split at tcb
          · assumption
          · cases tcb
      cases hn : xs.length - 1 with
      | succ n' =>
        rw [hn] at atC
        exact ((later_activeOpen left openFirst passiveFirst noPassiveIcmp atC (by omega) activeC) synced).elim
      | zero =>
        rw [hn] at atC
        have singleX : xs = [c] := by
          match xs, atC, insideC with
          | [x], at₀, _ => simp only [List.getElem?_cons_zero, Option.some.injEq] at at₀; rw [at₀]
          | x :: y :: rest, _, _ => simp at hn
        obtain ⟨d', atD', -, rel, same⟩ := align_same left right cleanReopen cleanListen atC nonempty
        have liveD : ended d'.proto = false := (ended_protoRel rel).symm.trans live
        have lastD' := getLast_of_live right.2.1 atD' liveD
        rw [lastD] at lastD'
        obtain rfl := Option.some.inj lastD'
        have singleY : ys = [d] := by
          have := (List.getElem?_eq_some_iff.mp atD').1
          match ys, atD', this, lastD with
          | [y], at₀, _, _ => simp only [List.getElem?_cons_zero, Option.some.injEq] at at₀; rw [at₀]
          | y :: z :: rest, at₀, _, last =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at at₀
            subst at₀
            have := ended_of_lt_pred right.2.1 (List.getElem?_cons_zero) (by simp)
            rw [liveD] at this; cases this
        subst singleX singleY
        have ownC : c.own = tl.map Tagged.ev := by simpa using left.2.2.2.2.2.1.symm
        have ownD : d.own = tl.map Tagged.ev := by simpa using right.2.2.2.2.2.1.symm
        have carriedC := (first_of_recReads left atC).2
        have carriedD := (first_of_recReads right atD').2
        have logEq : c.log = d.log := by
          unfold Conn.log; rw [carriedC, carriedD, ownC, ownD]
        obtain ⟨x₀, t₀, la₀, b₀, r₀, first, call⟩ :=
          active_first_of_activeOpen left openFirst passiveFirst atC activeC
        have tagOf {z : Inc Message} {sz : Inc Message → Nat → List (Option Bool)} {hz : Inc Message → Bool}
            (reads : RecReads cfgOf secret tolPpm cfg tl [z] sz hz)
            (own : z.own = tl.map Tagged.ev) : TagOk z.pair x₀ := by
          obtain ⟨w, inc, tag⟩ := reads.2.2.2.2.2.2.2.1 0 x₀ first
          have nonemptyOwn : 0 < z.own.length := by
            rw [own]; simp [(List.getElem?_eq_some_iff.mp first).1]
          simp only [incAt, nonemptyOwn, ↓reduceIte, Option.some.injEq] at inc
          cases inc; exact tag
        have tagC := tagOf left ownC
        have tagD := tagOf right ownD
        obtain ⟨op, opens⟩ : ∃ op, x₀.opens = some op := by
          have fits := tagC.2.2.2
          rw [call] at fits
          cases h : x₀.opens with
          | none => rw [h] at fits; simp [OpensOk, Ev.openCall] at fits
          | some op => exact ⟨op, rfl⟩
        obtain ⟨lp, remote, rfl⟩ : ∃ lp remote, op = .active lp remote := by
          have fits := tagC.2.2.2
          rw [call, opens] at fits
          cases op with
          | active lp remote => exact ⟨lp, remote, rfl⟩
          | passive w => simp [OpensOk, Ev.openCall] at fits
        obtain ⟨addr, rfl⟩ := readLocal x₀ (List.mem_of_getElem? first) t₀ la₀ b₀ r₀ _ call opens
        have memberC : x₀.ev ∈ c.own := by rw [ownC]; exact List.mem_map_of_mem (List.mem_of_getElem? first)
        have memberD : x₀.ev ∈ d.own := by rw [ownD]; exact List.mem_map_of_mem (List.mem_of_getElem? first)
        have pairC := activeOpen_pair (left.2.2.2.2.2.2.2.2 c List.mem_cons_self) memberC tagC call opens
        have pairD := activeOpen_pair (right.2.2.2.2.2.2.2.2 d List.mem_cons_self) memberD tagD call opens
        have protoEq : c.proto = d.proto := by unfold Conn.proto; rw [logEq]
        constructor
        · unfold tcbsOf
          rw [← protoEq, ← logEq, phase_eq_start_iff d.agreed, ← phase_eq_start_iff c.agreed, pairC, pairD]
        · unfold inListen
          rw [← protoEq, ← logEq, phase_eq_start_iff d.agreed, ← phase_eq_start_iff c.agreed]
    · obtain ⟨d', lastD', eq⟩ :=
        tcbsOf_last_synced left right cleanReopen cleanListen lastC live synced
      rw [lastD] at lastD'
      obtain rfl := Option.some.inj lastD'
      have tcbC : tcbsOf c = [c.pair] := by simp [tcbsOf, live, synced]
      exact ⟨eq, (inListen_of_tcbs (eq.trans tcbC)).trans (inListen_of_tcbs tcbC).symm⟩
  · -- The first reading's last log has ended, or has no protocol event.
    have closedOrEmpty : ended c.proto = true ∨ c.proto = [] := by
      by_cases empty : c.proto = []
      · exact Or.inr empty
      · left
        cases h : ended c.proto
        · exact (liveC ⟨empty, h⟩).elim
        · rfl
    -- The last log of the first reading with protocol events, which has ended.
    obtain ⟨K, x, atK, closedX, lastPart⟩ : ∃ K x, xs[K]? = some x ∧ ended x.proto = true ∧
        ((K = xs.length - 1 ∧ x = c) ∨ (K + 1 = xs.length - 1 ∧ c.proto = [])) := by
      rcases closedOrEmpty with closed | empty
      · exact ⟨_, c, atC, closed, Or.inl ⟨rfl, rfl⟩⟩
      · cases hn : xs.length - 1 with
        | zero =>
          rw [hn] at atC
          have : (xs.map pevs).flatten = pevs c := by
            match xs, atC, insideC with
            | [x], at₀, _ => simp only [List.getElem?_cons_zero, Option.some.injEq] at at₀; simp [at₀]
            | x :: y :: rest, _, _ => simp at hn
          have pevsNil : pevs c = [] := by
            rw [proto_eq_carried_append_pevs] at empty
            exact (List.append_eq_nil_iff.mp empty).2
          exact (protocol (by rw [left.2.2.2.2.2.1, proj_entries_flatten, this, pevsNil])).elim
        | succ n' =>
          have atN : xs[n']? = some xs[n'] := List.getElem?_eq_getElem (by omega)
          exact ⟨n', xs[n'], atN, ended_of_lt_pred left.2.1 atN (by omega), Or.inr ⟨rfl, empty⟩⟩
    have insideK := (List.getElem?_eq_some_iff.mp atK).1
    obtain ⟨y, atY, startXY, rel, sameP⟩ :=
      align_same left right cleanReopen cleanListen atK (proto_ne_nil_of_ended closedX)
    have insideY := (List.getElem?_eq_some_iff.mp atY).1
    have closedY : ended y.proto = true := (ended_protoRel rel).symm.trans closedX
    have next : nextStart y.toConn = nextStart x.toConn :=
      (nextStart_protoRel (b₁? := none) (b₂? := none) startXY.reopened_iff rel closedX rfl).symm
    -- A log of the second reading after `y` is its last and has no protocol event.
    have after (w : Inc Message) (atW : ys[K + 1]? = some w) (quiet : proj (entries w.carried) = []) :
        w = d ∧ d.proto = [] := by
      have pevsW : pevs w = [] := by
        have xSplit := flatten_split_at atK
        have ySplit := flatten_split_at atY
        have restX : ((xs.drop (K + 1)).map pevs).flatten = [] := by
          rcases lastPart with ⟨hK, -⟩ | ⟨hK, empty⟩
          · rw [List.drop_eq_nil_of_le (by omega)]; rfl
          · have atK1 : xs[K + 1]? = some c := by rw [hK]; exact atC
            have dropC : xs.drop (K + 1) = [c] := by
              obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atK1
              rw [List.drop_eq_getElem_cons inside, eq, List.drop_eq_nil_of_le (by omega)]
            rw [dropC]
            rw [proto_eq_carried_append_pevs] at empty
            simpa using (List.append_eq_nil_iff.mp empty).2
        have prefixEq := prefix_pevs_eq left right cleanReopen cleanListen K insideK
        rw [xSplit, restX, List.append_nil, ySplit, prefixEq, sameP] at flatEq
        have restNil : ((ys.drop (K + 1)).map pevs).flatten = [] := by
          have := congrArg List.length flatEq
          simp only [List.length_append] at this
          exact List.length_eq_zero_iff.mp (by omega)
        obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atW
        rw [List.drop_eq_getElem_cons inside, eq, List.map_cons, List.flatten_cons,
          List.append_eq_nil_iff] at restNil
        exact restNil.1
      have protoW : w.proto = [] := by rw [proto_eq_carried_append_pevs, quiet, pevsW]; rfl
      have lastW := getLast_of_live right.2.1 atW (by rw [protoW]; rfl)
      rw [lastD] at lastW
      obtain rfl := Option.some.inj lastW
      exact ⟨rfl, protoW⟩
    -- Where the first reading does not return to LISTEN, neither does the second, and neither holds
    -- anything.
    have nothingD (fresh : nextStart x.toConn = .fresh) : tcbsOf d = [] ∧ inListen d = false := by
      cases atW : ys[K + 1]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp atW
        rw [show ys.length - 1 = K by omega, atY] at atD
        obtain rfl := Option.some.inj atD
        exact ended_holds_nothing closedY
      | some w =>
        obtain ⟨b, ⟨-, how, -⟩, -, -⟩ := follows_at none ys K y w right.2.1 atY atW
        have startW : w.start = .fresh := by
          rcases how with h | ⟨h, _⟩
          · exact h.trans (next.trans fresh)
          · cases (h : nextStart y.toConn = .listen).symm.trans (next.trans fresh)
        obtain ⟨rfl, protoD⟩ := after w atW (by rw [carried_nil_of_fresh right atW startW]; rfl)
        exact fresh_holds_nothing right openFirst passiveFirst atW startW protoD
    rcases lastPart with ⟨rfl, rfl⟩ | ⟨succ, empty⟩
    · have fresh : nextStart x.toConn = .fresh := by
        rcases left.2.2.2.2.1 x lastC closedX with h | h
        · exact h
        · obtain ⟨w, atW, -⟩ := backX _ x atK closedX h
          have := (List.getElem?_eq_some_iff.mp atW).1
          omega
      have := nothingD fresh
      have := ended_holds_nothing closedX
      simp_all
    · have atNext : xs[K + 1]? = some c := by rw [succ]; exact atC
      have startC : nextStart x.toConn = .listen ∨ (nextStart x.toConn = .fresh ∧ c.start = .fresh) := by
        obtain ⟨b, ⟨-, how, carried⟩, -, -⟩ := follows_at none xs K x c left.2.1 atK atNext
        rcases how with h | ⟨h, _⟩
        · have h : c.start = nextStart x.toConn := h
          cases hs : c.start with
          | fresh => exact Or.inr ⟨h.symm.trans hs, rfl⟩
          | listen => exact Or.inl (h.symm.trans hs)
          | reopened =>
            change (match c.start with
              | .fresh => _ | .listen => _
              | .reopened => ∃ x' y' m', x.toConn.log.getLast? = some (.entry (.received x' m')) ∧
                  y'.d.action = .process ∧ c.carried = reopenCarried x.toConn.log y' m'
              | .resumed _ => _) at carried
            rw [hs] at carried
            obtain ⟨-, y', m', -, -, eq⟩ := carried
            rw [proto_eq_carried_append_pevs, eq, reopenCarried_proj] at empty
            cases empty
          | resumed r =>
            change (match c.start with
              | .fresh => _ | .listen => _ | .reopened => _ | .resumed _ => False) at carried
            rw [hs] at carried
            cases carried
        · exact Or.inl h
      rcases startC with goesBack | ⟨fresh, startC⟩
      · -- Both readings return to LISTEN with the record's passive OPEN.
        obtain ⟨w, atW, -, quiet, keeps⟩ :=
          listen_next left right cleanReopen cleanListen backY atK atY closedX goesBack
        obtain ⟨rfl, protoD⟩ := after w atW quiet
        have listensC : listens c.log = true := by
          rcases canon with closed | ⟨-, h⟩ | tcb
          · rw [empty] at closed; cases closed
          · exact h
          · have startPhase : phase c.agreed c.proto = .start := by rw [empty]; rfl
            have active : activeOpen c.log = true := by
              by_contra no
              simp [tcbsOf, empty, no] at tcb
              cases h : listens c.log <;> simp_all
            exact (later_activeOpen left openFirst passiveFirst noPassiveIcmp atNext (by omega) active
              startPhase).elim
        obtain ⟨t, call, member, read⟩ := lastCall_some (beq_iff_eq.mp listensC)
        cases call <;> simp at read
        case openPassive la =>
          have inLog := user_entry_mem (rebuilt_call_not_mem left atNext) member
          have inCarried : Ev.entry (.user t (.openPassive la)) ∈ c.carried := by
            rcases List.mem_append.mp inLog with h | h
            · exact h
            · cases no_open_in_later_own left openFirst passiveFirst atNext (by omega) _ h
          have front := open_inFront left right cleanReopen cleanListen backY openFirst passiveFirst
            (by rfl) K x y atK atY closedX (open_carried left atK atNext (by rfl) inCarried).2
          have listensD := listens_of_passive right openFirst passiveFirst atW
            (List.mem_append_left _ (keeps _ front))
          have startPhase (a : Agreed) : (phase a [] == .start) = true := rfl
          simp only [tcbsOf, inListen, empty, protoD, listensC, listensD, startPhase, ended_nil,
            ↓reduceIte, Bool.false_eq_true, and_self]
      · have holdsC := fresh_holds_nothing left openFirst passiveFirst atNext startC empty
        have holdsD := nothingD fresh
        rw [holdsC.1, holdsC.2]
        exact holdsD

end Uniq
end HostCalls
end TcpProtoSpec
