import Router.Witnesses.Fixtures.AuditR3

/-!
# A router drops a packet to an interface-local group in silence

RFC Editor erratum 3480 on RFC 4291 2.7 (Verified): a packet of interface-local
scope from another node must be discarded. A router that forwards such a packet,
delivers it or reports an error of it breaks the rules, whatever groups it is
in; the one that drops it and sends nothing keeps them.
-/

namespace FictionetSpec.Router.InterfaceLocal

open FictionetSpec.Ip FictionetSpec.Router.AuditR3Witnesses

/-- A packet to a group of scope 1. -/
def ToInterfaceLocal (b : Bytes) : Prop :=
  40 ≤ b.length ∧ v6Version b = 6 ∧
    v6IsMulticast (BitVec.ofNat 128 (v6Dst b)).toNat = true ∧
    v6MulticastScope (BitVec.ofNat 128 (v6Dst b)).toNat = 1

/-- The rules allow the silent drop and nothing else. -/
theorem rules_iff (cfg : Config) (st : State) (a : Arrival) (dec : Decision) (p : Nat)
    (wires : List (Nat × Bytes)) (near : ToInterfaceLocal a.octets) :
    Ipv6Rules cfg st a dec p wires ↔
      dec.fate = .discard .address ∧ dec.origin = .nothing ∧ dec.originated = [] := by
  obtain ⟨long, _, group, scope⟩ := near
  have short : ¬ a.octets.length < 40 := by omega
  have away : ¬ Ipv6DestinedForNode (nodeAddrs cfg a.port) true (BitVec.ofNat 128 (v6Dst a.octets)) :=
    fun mine => mine.2.2.2.1 ⟨rfl, id, group, scope⟩
  unfold Ipv6Rules Forward6
  dsimp only
  simp only [short, false_and, false_or, long, true_and, away, not_false_eq_true]
  rw [ite_eq_left (.inr (.inr ⟨group, .inr scope⟩))]

/-- A router that keeps the rules puts no packet of its own or of another on any port for it. -/
theorem dropped {cfg : Config} {st st' : State} {a : Arrival} {dec : Decision}
    (near : ToInterfaceLocal a.octets) (arrives : Arrives cfg st a dec st') :
    dec.fate = .discard .address ∧ dec.forwarded = [] ∧ dec.origin = .nothing ∧
      dec.originated = [] := by
  obtain ⟨-, -, -, -, ⟨p, wires, decides, forwarded⟩, -⟩ := arrives
  have rules {d : Decision} (h : Decides cfg st a d p wires) : Ipv6Rules cfg st a d p wires := by
    have some_ : a.octets ≠ [] := fun none_ => by have := near.1; rw [none_] at this; simp at this
    have six := near.2.1
    have not4 : ¬ (a.octets ≠ [] ∧ v4Version a.octets = 4) := fun four => by
      have := four.2; unfold v4Version at this; unfold v6Version at six; omega
    unfold Decides at h
    dsimp only at h
    rwa [ite_eq_right not4, ite_eq_left ⟨some_, six⟩] at h
  rcases decides with ⟨-, h⟩ | ⟨-, h, -⟩
  · obtain ⟨fate, origin, originated⟩ := (rules_iff cfg st a dec p wires near).1 (rules h)
    exact ⟨fate, by rw [forwarded, fate]; rfl, origin, originated⟩
  · cases ((rules_iff cfg st a _ p wires near).1 (rules h)).1

theorem forward_refused {cfg : Config} {st st' : State} {a : Arrival} {dec : Decision}
    (near : ToInterfaceLocal a.octets) (forwards : dec.fate = .forward) :
    ¬ Arrives cfg st a dec st' := fun h => by
  cases forwards.symm.trans (dropped near h).1

theorem deliver_refused {cfg : Config} {st st' : State} {a : Arrival} {dec : Decision}
    (near : ToInterfaceLocal a.octets) (delivers : dec.fate = .deliver) :
    ¬ Arrives cfg st a dec st' := fun h => by
  cases delivers.symm.trans (dropped near h).1

theorem header_report_refused {cfg : Config} {st st' : State} {a : Arrival} {dec : Decision}
    (near : ToInterfaceLocal a.octets) {report : Bytes} (reports : dec.origin = .error6 report) :
    ¬ Arrives cfg st a dec st' := fun h => by
  cases reports.symm.trans (dropped near h).2.2.1

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
/-- `mcHbhPkt` sent to `ff01::1`: its Hop-by-Hop header holds an option that a
transit router reports for any other group. -/
def nearPkt : Bytes :=
  [0x60, 0, 0, 0, 0, 8, 0, 64] ++ natBytes 16 hostGlobal.toNat ++
    natBytes 16 (0xff01 * 2 ^ 112 + 1) ++ [59, 0, 0x9F, 0, 1, 2, 0, 0]

/- RFC text (verbatim):
  None: this definition states no RFC rule (test value of the witnesses).
-/
def nearArrival : Arrival := ⟨0, 0, nearPkt, .multicast, true⟩

theorem nearPkt_to : ToInterfaceLocal nearPkt := by
  unfold ToInterfaceLocal v6IsMulticast v6MulticastScope
  decide +kernel

theorem nearPkt_transitErrors :
    ipv6TransitErrors r3Cfg.v6 r3Cfg.inspectHopByHop nearPkt = [.optionUnrecognized 42 2] := by
  decide +kernel

/-- The router that drops it and sends nothing keeps the rules. -/
theorem silent_drop_allowed : Arrives r3Cfg r3St0 nearArrival mcSilentAddrDec r3St0 := by
  refine ⟨by decide, by simp [r3St0, State.initial], by simp [r3St0, State.initial],
    by simp [r3St0, State.initial], ⟨0, [], Or.inl ⟨by simp [mcSilentAddrDec], ?_⟩,
    by simp [mcSilentAddrDec]⟩, by decide, ?_, by simp [mcSilentAddrDec], rfl, ?_, rfl, rfl, rfl⟩
  · unfold Decides
    dsimp only
    rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
    exact (rules_iff _ _ _ _ _ _ nearPkt_to).2 ⟨rfl, rfl, rfl⟩
  · intro p hp
    match p, hp with
    | 0, _ =>
      exact ⟨_, rfl, by simp [onPort, mcSilentAddrDec], by simp [onPort, mcSilentAddrDec],
        by decide +kernel⟩
  · intro p hp
    match p, hp with
    | 0, _ => decide +kernel

end FictionetSpec.Router.InterfaceLocal
