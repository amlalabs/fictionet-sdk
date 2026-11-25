import TcpLayerTopDataRfcRx
import TcpLayerTopDataGeneralGoLog

/-! # The protocol log after an ACK's burst (`TcpLayerTopDataGeneralGoAckObs`)

A `.process` arrival appends to the record's last log the `.received x m`
entry and then its reaction (`ReactEntry`): an RTT sample, an urgent report,
a congestion record, a `cwndReduced` and a loss detection. Of these only
`cwndReduced` is a protocol event, so the protocol log grows by
`.received x` and some `cwndReduced` events (`CwndOnly`), which no send-side
observer reads.

* `proto_procInc`: the protocol log of the record's new last log.
* `observers_after`: SND.UNA/SND.NXT/SND.WND (`sndState`), our SYNs and FIN,
  the octets sent and the segments received after it.
-/

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataGeneralGoLog

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoAckObs

/-- An entry of the reaction a `.process` arrival's burst adds after its
`.received` entry. -/
def ReactEntry (e : Entry Msg) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t n, e = .report t (.urgent n)) ∨
  (∃ t c, e = .congestion t c) ∨ (∃ t, e = .wire (.cwndReduced t)) ∨
  (∃ t y, e = .lossDetected t y)

/-- Protocol events that are all `cwndReduced`. -/
def CwndOnly (ws : List Event) : Prop := ∀ e ∈ ws, ∃ t, e = .cwndReduced t

theorem burstEntry_of_react {e : Entry Msg} (h : ReactEntry e) : BurstEntry e := by
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem cwndOnly_proj {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e) :
    CwndOnly (proj es) := by
  intro ev hev
  unfold proj at hev
  obtain ⟨e, he, hev⟩ := List.mem_filterMap.mp hev
  rcases hes e he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩
  · cases hev
  · cases hev
  · cases hev
  · simp only [Entry.event?, Option.some.injEq] at hev
    exact ⟨t, hev.symm⟩
  · cases hev

/-- The protocol log of `inc` with the `.received x m` entry and the reaction
`es` appended. -/
theorem proto_procInc (inc : Inc Msg) (x : Rx) (m : RecvMore) (es : List (Entry Msg)) :
    (procInc inc (.received x m :: es)).proto = inc.proto ++ [.received x] ++ proj es := by
  show proj (entries (procInc inc (.received x m :: es)).log) = proj (entries inc.log) ++ _ ++ _
  rw [procInc_entries, proj_append, List.append_assoc]
  rfl

theorem txs_cwnd (p ws : List Event) (hws : CwndOnly ws) : txs (p ++ ws) = txs p := by
  rw [txs_append]
  have : txs ws = [] := by
    unfold txs
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    obtain ⟨t, rfl⟩ := hws e he
    rfl
  rw [this, List.append_nil]

theorem rxs_cwnd (p ws : List Event) (hws : CwndOnly ws) : rxs (p ++ ws) = rxs p := by
  rw [rxs_append]
  have : rxs ws = [] := by
    unfold rxs
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    obtain ⟨t, rfl⟩ := hws e he
    rfl
  rw [this, List.append_nil]

theorem sndState_cwnd (a : Agreed) (p ws : List Event) (hws : CwndOnly ws) :
    sndState a (p ++ ws) = sndState a p := by
  induction ws using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    have hw : CwndOnly w := fun e' he' => hws e' (List.mem_append_left _ he')
    obtain ⟨t, rfl⟩ := hws e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc]
    unfold sndState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change sndStep a (sndState a (p ++ w)) (p ++ w, .cwndReduced t) = sndState a p
    rw [ih hw]
    rfl

/-- The send-side observers of the protocol log after `.received x` and
`cwndReduced` events. -/
theorem observers_after (a : Agreed) (p : List Event) (x : Rx) (ws : List Event)
    (hws : CwndOnly ws) :
    sndState a (p ++ [.received x] ++ ws) = sndStep a (sndState a p) (p, .received x) ∧
    ourSyns (p ++ [.received x] ++ ws) = ourSyns p ∧
    ourFinSeq (p ++ [.received x] ++ ws) = ourFinSeq p ∧
    (∀ t, bytesSent (p ++ [.received x] ++ ws) t = bytesSent p t) ∧
    rxs (p ++ [.received x] ++ ws) = rxs p ++ [x] := by
  have htxs : txs (p ++ [.received x] ++ ws) = txs p := by
    rw [txs_cwnd _ _ hws, txs_snoc_received]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sndState_cwnd a _ ws hws]
    unfold sndState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  · unfold ourSyns; rw [htxs]
  · unfold ourFinSeq; rw [htxs]
  · intro t; unfold bytesSent; rw [htxs]
  · rw [rxs_cwnd _ _ hws, rxs_snoc_received]

end TcpLayerTopDataGeneralGoAckObs
