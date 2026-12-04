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
import TcpLayer.Inv.TopInv.OfFrame

/-! # Our SYNs and the peer's SYNs across a longer log

A SYN of ours is a `.sent` event of the log, so it has its own prefix in `withPrefix`; and the
peer's initial SYN carrying an option, crossing SYNs, and a SYN of ours with a property all stay
once a log is extended. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopTsSynAckPrefix

theorem withPrefixAux_mid (acc l r : List Event) (e : Event) :
    (acc ++ l, e) ∈ withPrefixAux acc (l ++ e :: r) := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x l ih =>
    simp only [List.cons_append, withPrefixAux]
    apply List.mem_cons_of_mem
    have h := ih (acc ++ [x])
    simpa only [List.append_assoc, List.singleton_append] using h

theorem mem_withPrefix_mid (l r : List Event) (e : Event) :
    (l, e) ∈ withPrefix (l ++ e :: r) := by
  unfold withPrefix
  simpa only [List.nil_append] using withPrefixAux_mid [] l r e

/-- A SYN of ours was sent by a `.sent` event of the log. -/
theorem sent_of_mem_ourSyns {p : List Event} {s : Segment} (h : s ∈ ourSyns p) :
    ∃ l r x, p = l ++ Event.sent x :: r ∧ x.seg = s := by
  unfold ourSyns at h
  have h1 := (List.mem_filter.mp h).1
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1
  unfold txs at hx
  obtain ⟨e, he, hex⟩ := List.mem_filterMap.mp hx
  cases e with
  | sent x' =>
    simp only [Event.tx?, Option.some.injEq] at hex
    subst hex
    obtain ⟨l, r, hlr⟩ := List.append_of_mem he
    exact ⟨l, r, x', hlr, rfl⟩
  | _ => simp [Event.tx?] at hex

theorem txs_append (p q : List Event) : txs (p ++ q) = txs p ++ txs q := by
  unfold txs; exact List.filterMap_append

theorem rxs_append (p q : List Event) : rxs (p ++ q) = rxs p ++ rxs q := by
  unfold rxs; exact List.filterMap_append

theorem ourSyns_append (p q : List Event) : ourSyns (p ++ q) = ourSyns p ++ ourSyns q := by
  unfold ourSyns; rw [txs_append, List.map_append, List.filter_append]

theorem ourSyns_any_append {p q : List Event} {f : Segment → Bool}
    (h : (ourSyns p).any f = true) : (ourSyns (p ++ q)).any f = true := by
  rw [ourSyns_append, List.any_append, h, Bool.true_or]

theorem crossingSyns_append {p q : List Event} (h : crossingSyns p = true) :
    crossingSyns (p ++ q) = true := by
  unfold crossingSyns at h ⊢
  have h' := (Bool.and_eq_true _ _).mp h
  rw [Bool.and_eq_true]
  refine ⟨ourSyns_any_append h'.1, ?_⟩
  rw [rxs_append, List.any_append, h'.2, Bool.true_or]

theorem peerInitialSynHas_append {p q : List Event} {f : Segment → Bool}
    (h : peerInitialSynHas p f = true) : peerInitialSynHas (p ++ q) f = true := by
  unfold peerInitialSynHas at h ⊢
  cases hp : peerInitialSyn p with
  | none => rw [hp] at h; cases h
  | some s =>
    rw [hp] at h
    rw [TcpLayerTopInv.peerInitialSyn_append_of_some hp]
    exact h

end TcpLayerTopTsSynAckPrefix
