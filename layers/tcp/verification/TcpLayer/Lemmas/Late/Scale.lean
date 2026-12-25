import TcpLayer.Inv.TopInv.FirstValues
import TcpLayer.Inv.TopInv.OurSynsWs
import TcpLayer.Lemmas.PeerFirstSyn
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Lemmas.TsSynAckPrefix

/-! # Two readings of a log shift the window alike

Two readings may agree on different values for a connection. Once both sides offered a Window Scale (RFC 7323
2.2), the shift is one when both have the scale the host took from the peer's SYN (`TookScale`), whatever the
peer sent. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerLetGo

/-- `a` has the scale a host that always takes the value `option` picks took from the peer's first SYN, or none
because a SYN of this side had no Window Scale (RFC 7323 2.3). -/
def TookScale (option : List Nat → Nat) (a : Agreed) (p : List Event) : Prop :=
  ∀ syn rest, peerSyns p = syn :: rest → syn.wsValues ≠ [] →
    a.sndShift = effectiveShift (option syn.wsValues) ∨
      (a.sndShift = 0 ∧ (ourSyns p).any (·.wsValues.isEmpty) = true)

variable {a b : Agreed} {p : List Event} {net : Network} {cfg : LocalConfig} {c : Agreed} {option : List Nat → Nat}

/-- When the peer's first SYN has no Window Scale and both sides sent one, the SYNs crossed: a SYN,ACK of this
side has the option only after an initial SYN of the peer with it. -/
theorem crossed_of_late_scale (events : ∀ pe ∈ withPrefix p, EventOk net cfg c pe)
    (seen : windowScaleSeen p = true) {syn : Segment} {rest : List Segment} (syns : peerSyns p = syn :: rest)
    (none_ : syn.wsValues = []) : peerInitialSyn p = some syn ∧ crossingSyns p = true := by
  unfold windowScaleSeen at seen
  obtain ⟨ours, theirs⟩ := (Bool.and_eq_true _ _).mp seen
  have first : peerInitialSyn p = some syn := by
    rw [TcpLayerOldSyn.peerSyns_eq] at syns theirs
    cases known : peerInitialSyn p with
    | some s => rw [known] at syns; simpa using congrArg List.head? syns
    | none =>
      rw [known] at syns theirs
      cases answer : TcpLayerOldSyn.firstSynAck p with
      | none => rw [answer] at syns; simp at syns
      | some s =>
        rw [answer] at syns theirs
        obtain rfl : s = syn := by simpa using congrArg List.head? syns
        simp [none_] at theirs
  refine ⟨first, ?_⟩
  obtain ⟨s, inside, has⟩ := List.any_eq_true.mp ours
  have isSyn : s.header.flags.syn = true := (List.mem_filter.mp inside).2
  have initial : s.isInitialSyn = true := by
    unfold Segment.isInitialSyn
    rw [isSyn, Bool.true_and, Bool.not_eq_true']
    cases ack : s.header.flags.ack with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨l, r, x, split_, rfl⟩ := TcpLayerTopTsSynAckPrefix.sent_of_mem_ourSyns inside
      have went := (events (l, .sent x) (by
        rw [split_]; exact TcpLayerTopTsSynAckPrefix.mem_withPrefix_mid l r _)).2.2.2.2.2.2
      obtain ⟨-, ⟨-, -, -, -, -, -, -, -, scale, -⟩, -⟩ := went
      obtain ⟨v, value⟩ := List.exists_mem_of_ne_nil x.seg.wsValues (by
        intro nil_; rw [nil_] at has; cases has)
      have had := TcpLayerTopTsSynAckPrefix.peerInitialSynHas_append (q := Event.sent x :: r)
        ((scale v value).2.1 ack)
      rw [← split_] at had
      unfold peerInitialSynHas at had
      rw [first] at had
      simp [none_] at had
  unfold crossingSyns
  rw [Bool.and_eq_true]
  refine ⟨List.any_eq_true.mpr ⟨s, inside, initial⟩, List.any_eq_true.mpr ?_⟩
  unfold peerInitialSyn at first
  obtain ⟨x, found, -⟩ := Option.map_eq_some_iff.mp first
  exact ⟨x, List.mem_of_find?_eq_some found,
    List.find?_some (p := fun r : Rx => r.seg.isInitialSyn && r.d.action == .process) found⟩

/-- Once a window scale is in force, `TookScale` leaves one value for it. -/
theorem TookScale.shift {v : IpVersion} {r : Nat} (took : TookScale option a p)
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg c pe) (ours : TcpLayerTopInv.OurSynsWs p)
    (allowed : AgreedOk v r p a) (seen : windowScaleSeen p = true)
    {syn : Segment} {rest : List Segment} (syns : peerSyns p = syn :: rest) :
    a.sndShift = if syn.wsValues = [] then 0 else effectiveShift (option syn.wsValues) := by
  by_cases none_ : syn.wsValues = []
  · rw [ite_eq_left none_]
    obtain ⟨first, crossed⟩ := crossed_of_late_scale events seen syns none_
    have hands : handshakeSeen p = true := by
      unfold handshakeSeen
      cases known : peerSyn p with
      | none =>
        rw [TcpLayerOldSyn.peerSyns_eq, TcpLayerPeerFirstSyn.firstSynAck_none known,
          TcpLayerPeerFirstSyn.no_initial_of_none known] at syns
        cases syns
      | some _ =>
        cases mine : ourSyns p with
        | nil => unfold windowScaleSeen at seen; rw [mine] at seen; simp at seen
        | cons => rfl
    have scale := (allowed.2 hands).1
    have lacks : (peerSyns p).any (fun o => o.isInitialSyn && !o.wsValues.isEmpty) = false := by
      rw [List.any_eq_false]
      intro o member has
      obtain ⟨initial, some_⟩ := (Bool.and_eq_true _ _).mp has
      have same := TcpLayerTopPeerWsOffered.peerInitialSyn_of_mem member initial
      rw [first] at same
      cases same
      simp [none_] at some_
    simp only [crossed, seen, lacks, ↓reduceIte, Bool.false_eq_true] at scale
    exact scale.2
  · rw [ite_eq_right none_]
    rcases took syn rest syns none_ with is | ⟨-, lacking⟩
    · exact is
    · exfalso
      obtain ⟨s, inside, empty⟩ := List.any_eq_true.mp lacking
      obtain ⟨syn', first, lacked⟩ := ours.2.1 s inside empty
      rw [TcpLayerOldSyn.peerSyns_eq, first] at syns
      obtain rfl : syn' = syn := by simpa using congrArg List.head? syns
      exact none_ (List.isEmpty_iff.mp lacked)

/-- Two agreements on the same events, when both have the scale the host took. -/
theorem TookScale.same {v w : IpVersion} {r : Nat} (events : ∀ pe ∈ withPrefix p, EventOk net cfg c pe)
    (ours : TcpLayerTopInv.OurSynsWs p) (left : AgreedOk v r p a) (right : AgreedOk w r p b)
    (tookA : TookScale option a p) (tookB : TookScale option b p) (seen : windowScaleSeen p = true) :
    a.sndShift = b.sndShift := by
  cases syns : peerSyns p with
  | nil => unfold windowScaleSeen at seen; rw [syns] at seen; simp at seen
  | cons syn others => rw [tookA.shift events ours left seen syns, tookB.shift events ours right seen syns]

/-- The host's own agreement has the first value (`TakesFirst`), so it has the scale the host took. -/
theorem TookScale.of_first (events : ∀ pe ∈ withPrefix p, EventOk net cfg c pe)
    (values : TcpLayerTopInv.TakesFirst a p) (first : ∀ v vs, option (v :: vs) = v) : TookScale option a p := by
  intro syn rest syns some_
  obtain ⟨v, vs, is⟩ := List.exists_cons_of_ne_nil some_
  cases seen : peerSyn p with
  | none =>
    rw [TcpLayerOldSyn.peerSyns_eq, TcpLayerPeerFirstSyn.firstSynAck_none seen,
      TcpLayerPeerFirstSyn.no_initial_of_none seen] at syns
    cases syns
  | some r =>
    have head := TcpLayerPeerFirstSyn.peerSyns_head events seen
    rw [syns] at head
    cases head
    rw [is, first]
    exact .inl ((values r seen).2.1 v (by rw [is]; rfl))

end TcpLayerLetGo
