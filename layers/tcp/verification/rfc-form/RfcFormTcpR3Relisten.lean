import RfcFormTcpR3Reopened

/-! # Witnesses: return to LISTEN beside another listener -/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

/-! ## Return to LISTEN beside another listener -/

def evOpenPassiveTag (addr : Option AddressesRoutes.Address) (t : Nat) : Tagged Unit :=
  ⟨none, some (.passive ⟨addr, 12345, none⟩), .entry (.user t (.openPassive addr))⟩

private def evSynRecvPeerTag : Tagged Unit := ⟨some p1, none, peerSynEv⟩
private def evToListenTimeoutTag (t : Nat) : Tagged Unit :=
  ⟨some p1, none, .entry (.wire (.closed t .toListenTimeout))⟩

private def incPassiveSynRecvTimeout : Inc Unit :=
  ⟨⟨.fresh, exWireAgreed, [],
    [ (evOpenPassiveTag (some addr1) 10).ev
    , peerSynEv
    , .entry (.wire (.closed 50 .toListenTimeout)) ]⟩, p1⟩

/-- A passive incarnation ended by a hard ICMP error starts the next one in LISTEN. -/
theorem passive_hard_icmp_close_returns_to_listen :
    let c : Conn Unit :=
      { incPassiveSynRecvTimeout.toConn with
        own := incPassiveSynRecvTimeout.own.dropLast ++ [.entry (.wire (.closed 50 (.hardIcmp true)))] }
    nextStart c = .listen := by
  exact rfl

private def incListenReturn : Inc Unit :=
  ⟨⟨.listen, exWireAgreed,
    listenCarried exWireAgreed incPassiveSynRecvTimeout.log, []⟩, p1⟩

private def incFreshAfter : Inc Unit :=
  ⟨⟨.fresh, exWireAgreed, [], []⟩, p1⟩

private def incOtherListener : Inc Unit :=
  ⟨⟨.fresh, exWireAgreed, [], [(evOpenPassiveTag none 20).ev]⟩, p2⟩

/-- **Return to LISTEN beside another listener:** passive `SYN-RECEIVED`
record `1` ends with `.toListenTimeout` while record `2` listens on port 12345
of every address. `ToListenOk` takes record `1` back to LISTEN, and rejects
closing it instead (no next incarnation, or one that starts afresh). -/
theorem toListen_returns_beside_another_listener :
    let log : List (HostEv Unit) :=
      [ .conn 1 (evOpenPassiveTag (some addr1) 10)
      , .conn 1 evSynRecvPeerTag
      , .conn 2 (evOpenPassiveTag none 20)
      , .conn 1 (evToListenTimeoutTag 50) ]
    let other : List (Inc Unit) → Nat → List (Inc Unit) := fun one n =>
      if n = 1 then one else if n = 2 then [incOtherListener] else []
    Follows none incPassiveSynRecvTimeout.toConn incListenReturn.toConn ∧
    ToListenOk log (other [incPassiveSynRecvTimeout, incListenReturn]) ∧
    ¬ ToListenOk log (other [incPassiveSynRecvTimeout]) ∧
    ¬ ToListenOk log (other [incPassiveSynRecvTimeout, incFreshAfter]) := by
  intro log other
  have hend : ended incPassiveSynRecvTimeout.proto = true := by decide +kernel
  have hns : nextStart incPassiveSynRecvTimeout.toConn = .listen := by decide +kernel
  have hnot_end2 : ended incOtherListener.proto = false := rfl
  have hnot_endL : ended incListenReturn.proto = false := by decide +kernel
  refine ⟨⟨hend, Or.inl hns.symm, rfl⟩, ?_, ?_, ?_⟩
  · intro nm hnm idx c hget hc_end hc_ns
    simp only [log, names, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    all_goals
      simp only [other, show ¬ (2 = 1) by decide, ↓reduceIte] at hget ⊢
      match idx with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        first
          | exact ⟨incListenReturn, rfl, rfl⟩
          | (rw [hnot_end2] at hc_end; cases hc_end)
      | 1 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
        first
          | (subst hget; rw [hnot_endL] at hc_end; cases hc_end)
          | simp at hget
      | idx + 2 => simp at hget
  · intro h
    obtain ⟨d, hd, -⟩ := h 1 (by simp [log, names]) 0 incPassiveSynRecvTimeout rfl hend hns
    simp [other] at hd
  · intro h
    obtain ⟨d, hd, hs⟩ := h 1 (by simp [log, names]) 0 incPassiveSynRecvTimeout rfl hend hns
    simp only [other, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hd
    subst hd; cases hs

end R3Witnesses
end TcpProtoSpec
