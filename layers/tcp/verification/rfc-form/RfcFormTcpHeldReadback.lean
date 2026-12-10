import RfcFormTcpHeldActiveOpen

/-! # The readback of the last connection log -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-! ## The readback -/

theorem nextStart_of_none_fresh_listen {Message : Type} (c : Conn Message) (b? : Option (Conn Message))
    (_noneFreshListen : nextStart c none = .fresh ∨ nextStart c none = .listen) :
    nextStart c b? = nextStart c none :=
  rfl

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


/-- RFC 9293 §3.9.2.2 (MUST-54) readback for one record with protocol
events: every TCB the last log of any reading holds, the first reading's
last log holds too, when the first reading's last log has ended, is in
LISTEN with no protocol event, or holds its own pair as a TCB. -/
theorem tcbsOf_last_sub {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {xs ys : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (left : RecReads cfgOf secret tolPpm cfg tl xs s₁ h₁)
    (right : RecReads cfgOf secret tolPpm cfg tl ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    (noPassiveIcmp : ActiveNoPassiveIcmp tl)
    (readLocal : ∀ x ∈ tl, ∀ t la b r op,
      x.ev = .entry (.user t (.openActive la b r)) → x.opens = some op → ∃ a, la = some a)
    (protocol : proj (entries (tl.map Tagged.ev)) ≠ [])
    {c d : Inc Message} (lastC : xs.getLast? = some c) (lastD : ys.getLast? = some d)
    (canon : ended c.proto = true ∨ (c.proto = [] ∧ listens c.log = true) ∨ tcbsOf c = [c.pair]) :
    ∀ p ∈ tcbsOf d, p ∈ tcbsOf c := by
  intro p member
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
        have same : tcbsOf d = tcbsOf c := by
          unfold tcbsOf
          rw [← protoEq, ← logEq, phase_eq_start_iff d.agreed, ← phase_eq_start_iff c.agreed, pairC, pairD]
        rwa [same] at member
    · obtain ⟨d', lastD', eq⟩ :=
        tcbsOf_last_synced left right cleanReopen cleanListen lastC live synced
      rw [lastD] at lastD'
      obtain rfl := Option.some.inj lastD'
      rwa [eq] at member
  · -- The first reading's last log has ended, or has no protocol event.
    exfalso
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
    -- What the next log of each reading starts as.
    let bOf (zs : List (Inc Message)) : Option (Conn Message) :=
      if K = 0 then none else zs[K - 1]?.map Inc.toConn
    have beforeRel : (bOf xs).map (·.start.isReopened) = (bOf ys).map (·.start.isReopened) := by
      simp only [bOf]
      split
      · rfl
      · have atX₁ : xs[K - 1]? = some xs[K - 1] := List.getElem?_eq_getElem (by omega)
        obtain ⟨y₁, atY₁, start₁, -, -⟩ := align_same left right cleanReopen cleanListen atX₁
          (proto_ne_nil_of_ended (ended_of_lt_pred left.2.1 atX₁ (by omega)))
        rw [atX₁, atY₁]
        simp [Conn.start, start₁.isReopened_eq]
    have nextEq : nextStart y.toConn (bOf ys) = nextStart x.toConn (bOf xs) :=
      (nextStart_protoRel startXY.reopened_iff rel closedX beforeRel).symm
    have nextX : nextStart x.toConn (bOf xs) = .fresh ∨ nextStart x.toConn (bOf xs) = .listen := by
      rcases lastPart with ⟨rfl, rfl⟩ | ⟨succ, empty⟩
      · have none := left.2.2.2.2.1 x lastC closedX
        rw [nextStart_of_none_fresh_listen x.toConn (bOf xs) none]
        exact none
      · have atNext : xs[K + 1]? = some c := by rw [succ]; exact atC
        obtain ⟨b, ⟨-, how, carried⟩, first, later⟩ := follows_at none xs K x c left.2.1 atK atNext
        have bIs : b = bOf xs := by
          simp only [bOf]
          split
          · rename_i h; exact first h
          · rename_i h; exact later (K - 1) (by omega)
        rw [← bIs]
        rcases how with h | ⟨h, _⟩
        · rw [← show c.start = _ from h]
          cases hs : c.start with
          | fresh => exact Or.inl rfl
          | listen => exact Or.inr rfl
          | reopened =>
            exfalso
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
            exfalso
            obtain ⟨-, -, B, -, -, -, -, protoC, -, peer, -⟩ := resumed_shape left atNext hs
            rw [protoC] at empty
            rw [(List.append_eq_nil_iff.mp empty).1] at peer
            simp [peerSyn, rxs] at peer
        · exact Or.inr h
    cases hw : ys[K + 1]? with
    | none =>
      have lengthY : ys.length = K + 1 := by
        have := List.getElem?_eq_none_iff.mp hw
        omega
      rw [lengthY, show K + 1 - 1 = K by omega, atY] at atD
      obtain rfl := Option.some.inj atD
      unfold tcbsOf at member
      rw [closedY] at member
      cases member
    | some w =>
      obtain ⟨b, ⟨-, how, carried⟩, first, later⟩ := follows_at none ys K y w right.2.1 atY hw
      have bIs : b = bOf ys := by
        simp only [bOf]
        split
        · rename_i h; exact first h
        · rename_i h; exact later (K - 1) (by omega)
      rw [bIs, nextEq] at how
      have startW : w.start = .fresh ∨ w.start = .listen := by
        rcases how with h | ⟨_, h⟩
        · rw [h]; exact nextX
        · exact Or.inl h
      have carriedW : proj (entries w.carried) = [] := by
        change (match w.start with
          | .fresh => w.carried = []
          | .listen => w.carried = listenCarried y.agreed y.toConn.log
          | .reopened => _ | .resumed _ => _) at carried
        rcases startW with fresh | listen
        · rw [fresh] at carried; rw [carried]; rfl
        · rw [listen] at carried
          rw [carried, proj_listenCarried,
            ← startPrefix_proj_protoRel (a₁ := x.agreed) (l₁ := x.log) rel]
          have nextL : nextStart x.toConn (bOf xs) = .listen := by
            rcases how with h | ⟨h, _⟩
            · rw [← h]; exact listen
            · exact h
          exact cleanListen x (List.mem_of_getElem? atK) (nextStart_listen_none _ _ nextL)
      have pevsW : pevs w = [] := by
        have xSplit := flatten_split_at atK
        have ySplit := flatten_split_at atY
        have wSplit := flatten_split_at hw
        have restX : ((xs.drop (K + 1)).map pevs).flatten = [] := by
          rcases lastPart with ⟨hK, -⟩ | ⟨hK, empty⟩
          · rw [List.drop_eq_nil_of_le (by omega)]; rfl
          · have dropC : xs.drop (K + 1) = [c] := by
              have atK1 : xs[K + 1]? = some c := by rw [hK]; exact atC
              obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp atK1
              rw [List.drop_eq_getElem_cons inside, eq, List.drop_eq_nil_of_le (by omega)]
            rw [dropC]
            rw [proto_eq_carried_append_pevs] at empty
            simpa using (List.append_eq_nil_iff.mp empty).2
        have prefixEq := prefix_pevs_eq left right cleanReopen cleanListen K insideK
        rw [xSplit, restX, List.append_nil, ySplit, prefixEq, sameP, List.append_assoc] at flatEq
        have tail := (List.append_cancel_left flatEq).symm
        have restNil : ((ys.drop (K + 1)).map pevs).flatten = [] := by
          have := congrArg List.length tail
          simp only [List.length_append] at this
          exact List.length_eq_zero_iff.mp (by omega)
        have dropW : ys.drop (K + 1) = w :: ys.drop (K + 2) := by
          obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp hw
          rw [List.drop_eq_getElem_cons inside, eq]
        rw [dropW, List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at restNil
        exact restNil.1
      have protoW : w.proto = [] := by rw [proto_eq_carried_append_pevs, carriedW, pevsW]; rfl
      have lastW := getLast_of_live right.2.1 hw (by rw [protoW]; rfl)
      rw [lastD] at lastW
      obtain rfl := Option.some.inj lastW
      unfold tcbsOf at member
      rw [protoW] at member
      have e0 : ended ([] : List Event) = false := rfl
      have p0 : (phase d.agreed ([] : List Event) == .start) = true := by
        rw [phase_eq_start_iff]; rfl
      simp only [e0, p0, Bool.false_eq_true, ↓reduceIte] at member
      split at member
      · cases member
      · split at member
        · rename_i _ active
          have := later_activeOpen right openFirst passiveFirst noPassiveIcmp hw (by omega) active
          rw [protoW] at this
          exact this (by simpa using p0)
        · cases member

end Uniq
end HostCalls
end TcpProtoSpec
