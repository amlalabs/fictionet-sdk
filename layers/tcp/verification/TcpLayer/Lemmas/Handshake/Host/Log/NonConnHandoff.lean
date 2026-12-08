import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopFrameToListen
open TcpLayerTopHandshakeHostSpecs TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeHostLog



/-- Reads used by both host rules and the recipient's observation of a handoff. -/
private structure Position (cs : Nat → List (Inc Msg))
    (source target : List (HostEv Msg)) (i j : Nat) : Prop where
  close : source[i]? = target[j]?
  received : source[i + 1]? = target[j + 1]?
  hasNext : i + 1 < source.length ↔ j + 1 < target.length
  sourceLog : ∀ nm, subLog nm (source.take i) = subLog nm (target.take j)
  recipientLog : ∀ nm, subLog nm (source.take (i + 1)) = subLog nm (target.take (j + 1))
  heldRows : held cs (source.take i) = held cs (target.take j)
  listener : ∀ pair, firstMatchingListener cs (source.take i) pair = firstMatchingListener cs (target.take j) pair

private theorem Position.symm {cs : Nat → List (Inc Msg)}
    {source target : List (HostEv Msg)} {i j : Nat} (h : Position cs source target i j) :
    Position cs target source j i :=
  ⟨h.close.symm, h.received.symm, h.hasNext.symm, fun nm => (h.sourceLog nm).symm,
    fun nm => (h.recipientLog nm).symm, h.heldRows.symm,
    fun pair => (h.listener pair).symm⟩

private theorem position_insert (cs : Nat → List (Inc Msg))
    (pre post : List (HostEv Msg)) (he : HostEv Msg)
    (hnc : ∀ nm x, he ≠ .conn nm x) (complete : HandOffsComplete pre)
    {i nm : Nat} {x : Tagged Msg} {t : Nat}
    (atClose : (pre ++ post)[i]? = some (.conn nm x))
    (closes : x.ev = .entry (.wire (.closed t .handOff))) :
    Position cs (pre ++ post) (pre ++ [he] ++ post) i
      (if i < pre.length then i else i + 1) := by
  by_cases before : i < pre.length
  · have closePre := atClose
    rw [List.getElem?_append_left before] at closePre
    have nextBefore := complete i nm x t closePre closes
    have iInserted : i < (pre ++ [he]).length := by simp; omega
    have nextInserted : i + 1 < (pre ++ [he]).length := by simp; omega
    have sourcePre := take_before_host_insert pre post he before.le
    have recipientPre := take_before_host_insert pre post he nextBefore.le
    simp only [before, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_left before, List.getElem?_append_left iInserted, List.getElem?_append_left before]
    · rw [List.getElem?_append_left nextBefore, List.getElem?_append_left nextInserted,
        List.getElem?_append_left nextBefore]
    · simp only [List.length_append, List.length_singleton]; omega
    · intro n; rw [sourcePre]
    · intro n; rw [recipientPre]
    · rw [sourcePre]
    · intro pair; rw [sourcePre]
  · have after := Nat.le_of_not_lt before
    have atInserted : (pre ++ [he]).length ≤ i + 1 := by simp; omega
    have nextInserted : (pre ++ [he]).length ≤ i + 1 + 1 := by omega
    obtain ⟨newSource, oldSource⟩ := take_after_host_insert pre post he after
    obtain ⟨newNext, oldNext⟩ := take_after_host_insert pre post he (show pre.length ≤ i + 1 by omega)
    simp only [before, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_right after, List.getElem?_append_right atInserted]
      simp
    · rw [List.getElem?_append_right (show pre.length ≤ i + 1 by omega),
        List.getElem?_append_right nextInserted]
      simp
    · simp only [List.length_append, List.length_singleton]; omega
    · intro n; rw [oldSource, newSource, subLog_insert_non_conn n pre _ he hnc]
    · intro n; rw [oldNext, newNext, subLog_insert_non_conn n pre _ he hnc]
    · rw [oldSource, newSource, held_insert_non_conn cs pre _ he hnc]
    · intro pair; rw [oldSource, newSource, firstMatchingListener_insert_non_conn cs pre _ he hnc]

private theorem position_remove (cs : Nat → List (Inc Msg))
    (pre post : List (HostEv Msg)) (he : HostEv Msg)
    (hnc : ∀ nm x, he ≠ .conn nm x) (complete : HandOffsComplete pre)
    {j nm : Nat} {x : Tagged Msg} {t : Nat}
    (atClose : (pre ++ [he] ++ post)[j]? = some (.conn nm x))
    (closes : x.ev = .entry (.wire (.closed t .handOff))) :
    ∃ i, Position cs (pre ++ [he] ++ post) (pre ++ post) j i := by
  by_cases before : j < pre.length
  · have inserted : j < (pre ++ [he]).length := by simp; omega
    have closeOld : (pre ++ post)[j]? = some (.conn nm x) := by
      rw [List.getElem?_append_left inserted, List.getElem?_append_left before] at atClose
      rwa [List.getElem?_append_left before]
    exact ⟨j, by simpa only [before, ↓reduceIte] using
      (position_insert cs pre post he hnc complete closeOld closes).symm⟩
  · have notAt : j ≠ pre.length := by
      intro atInsertion
      subst j
      have point : pre.length < (pre ++ [he]).length := by simp
      rw [List.getElem?_append_left point, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at atClose
      exact hnc nm x (Option.some.inj atClose)
    have after : pre.length ≤ j - 1 := by omega
    have atInserted : (pre ++ [he]).length ≤ j := by simp; omega
    have lower : j - 1 + 1 = j := by omega
    have closeOld : (pre ++ post)[j - 1]? = some (.conn nm x) := by
      rw [List.getElem?_append_right after, show j - 1 - pre.length = j - (pre ++ [he]).length by simp; omega]
      rwa [List.getElem?_append_right atInserted] at atClose
    exact ⟨j - 1, by simpa only [Nat.not_lt_of_ge after, ↓reduceIte, lower] using
      (position_insert cs pre post he hnc complete closeOld closes).symm⟩

private abbrev HandOffPositions (cs : Nat → List (Inc Msg))
    (source target : List (HostEv Msg)) : Prop :=
  ∀ i nm x t, source[i]? = some (.conn nm x) → x.ev = .entry (.wire (.closed t .handOff)) →
    ∃ j, Position cs source target i j

private theorem positions_insert (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ nm x, he ≠ .conn nm x) (complete : HandOffsComplete pre) :
    HandOffPositions cs (pre ++ post) (pre ++ [he] ++ post) :=
  fun _ _ _ _ atClose closes => ⟨_, position_insert cs pre post he hnc complete atClose closes⟩

private theorem positions_remove (cs : Nat → List (Inc Msg)) (pre post : List (HostEv Msg))
    (he : HostEv Msg) (hnc : ∀ nm x, he ≠ .conn nm x) (complete : HandOffsComplete pre) :
    HandOffPositions cs (pre ++ [he] ++ post) (pre ++ post) :=
  fun _ _ _ _ atClose closes => position_remove cs pre post he hnc complete atClose closes

private theorem handOffsOk_of_positions {cs : Nat → List (Inc Msg)} {source target : List (HostEv Msg)}
    (positions : HandOffPositions cs source target) (rules : HandOffsOk target cs) :
    HandOffsOk source cs := by
  intro i nm x t atClose closes
  obtain ⟨j, frame⟩ := positions i nm x t atClose closes
  have atTarget : target[j]? = some (.conn nm x) := frame.close.symm.trans atClose
  obtain ⟨c, evs, active, listens, next⟩ := rules j nm x t atTarget closes
  refine ⟨c, evs, by rwa [frame.sourceLog nm], by rwa [frame.heldRows], fun more => ?_⟩
  obtain ⟨nm', y, r, m, other, atReceive, receives, pair, time, eligible, iss⟩ :=
    next (frame.hasNext.mp more)
  refine ⟨nm', y, r, m, other, frame.received.trans atReceive, receives, pair, time, eligible, ?_⟩
  intro c' atInc seq chosen
  rw [frame.recipientLog nm'] at atInc
  exact iss c' atInc seq chosen

theorem handOffsOk_insert_non_conn_iff (pre post : List (HostEv Msg)) (cs : Nat → List (Inc Msg))
    (he : HostEv Msg) (hnc : ∀ nm x, he ≠ .conn nm x) (complete : HandOffsComplete pre) :
    HandOffsOk (pre ++ [he] ++ post) cs ↔ HandOffsOk (pre ++ post) cs :=
  ⟨handOffsOk_of_positions (positions_insert cs pre post he hnc complete),
    handOffsOk_of_positions (positions_remove cs pre post he hnc complete)⟩

private theorem observed_of_positions {cs : Nat → List (Inc Msg)} {source target : List (HostEv Msg)}
    {nm prior : Nat} {c : Inc Msg} (positions : HandOffPositions cs source target)
    (observed : hostHandedOffAtOffset source cs nm prior c = true) :
    hostHandedOffAtOffset target cs nm prior c = true := by
  obtain ⟨i, old, x, t, c0, evs, y, r, m, k, different, hasNext, atClose, closes, active,
    listener, atReceive, receives, yPair, cPair, time, process, eligible, offset, ownBound,
    ownEvent, preEvs, preActive, preEnded, prePhase, preListens⟩ := hostHandedOffAtOffset_eq_true_iff.mp observed
  obtain ⟨j, frame⟩ := positions i old x t atClose closes
  rw [frame.sourceLog old] at active
  rw [frame.listener c0.pair] at listener
  rw [frame.recipientLog nm] at offset
  exact hostHandedOffAtOffset_eq_true_iff.mpr
    ⟨j, old, x, t, c0, evs, y, r, m, k, different, frame.hasNext.mp hasNext,
      frame.close.symm.trans atClose, closes, active, listener, frame.received.symm.trans atReceive,
      receives, yPair, cPair, time, process, eligible, offset, ownBound, ownEvent, preEvs,
      preActive, preEnded, prePhase, preListens⟩

theorem hostHandedOff_insert_non_conn (pre post : List (HostEv Msg)) (cs : Nat → List (Inc Msg))
    (he : HostEv Msg) (hnc : ∀ nm x, he ≠ .conn nm x) (complete : HandOffsComplete pre) (nm : Nat) :
    hostHandedOff (pre ++ [he] ++ post) cs nm = hostHandedOff (pre ++ post) cs nm := by
  funext c
  unfold hostHandedOff
  congr 1
  apply List.all_congr rfl
  intro prior _
  exact Bool.eq_iff_iff.mpr
    ⟨observed_of_positions (positions_remove cs pre post he hnc complete),
      observed_of_positions (positions_insert cs pre post he hnc complete)⟩

end TcpLayerTopHandshakeHostLog
