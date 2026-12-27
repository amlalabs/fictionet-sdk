import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList

/-! # The positions above `recover` were sent after every timeout (`RecoverCover`)

At every retransmission timeout with data outstanding the native code sets `recover` to
SND.MAX - 1 (`congestion::timeout`, `cubic_timeout`, the closed-window branch of
`retransmit_timeout`; RFC 6582 section 3.2 step 4). Fast retransmit and SACK loss entry set it
to SND.MAX - 1 too, and only from a SND.UNA past it; an open or a seat sets it to the ISS with
SND.UNA at SND.MAX. So every position at or above SND.UNA, above `recover` and below SND.MAX
lies above everything sent before such a timeout, and was first sent by a stream send after it.
The native check is `Tcp::assert_flights` (test builds). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-- For every retransmission timeout with data outstanding, every lifted position at or above
SND.UNA, above `recover` and below SND.MAX was taken by a stream send after it. -/
def RecoverCover {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state →
    ∀ i t, (entries inc.log)[i]? = some (.timerExpired t) →
      earliestOutstanding inc.agreed (proj ((entries inc.log).take i)) ≠ none →
      ∀ z, row.congestion.recover.val < z → row.send.una.val ≤ z → z < row.send.max.val →
        ∃ k s n, i < k ∧ (entries inc.log)[k]? = some (.sent s n) ∧
          streamSend inc.agreed (proj ((entries inc.log).take k)) s.seg = true ∧
          occupies s.seg (UInt32.ofNat z) = true

section
variable {Bf Rn : Type}

/-- No position at or above SND.UNA and above `recover` is below SND.MAX: nothing to cover. -/
theorem RecoverCover.of_empty {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : HasFourTuple row.state →
      row.send.max.val ≤ row.congestion.recover.val + 1 ∨ row.send.max.val ≤ row.send.una.val) :
    RecoverCover row inc := by
  intro hf _ _ _ _ z hr hu hm
  rcases h hf with e | e <;> omega

/-- Nothing outstanding (SND.MAX at or below SND.UNA): nothing to cover. -/
theorem RecoverCover.of_idle {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.max.val ≤ row.send.una.val) : RecoverCover row inc :=
  RecoverCover.of_empty fun _ => Or.inr h

/-- `recover` at SND.MAX - 1 or above (a timeout, fast retransmit, SACK loss entry): nothing to
cover. -/
theorem RecoverCover.of_recover {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : row.send.max.val ≤ row.congestion.recover.val + 1) : RecoverCover row inc :=
  RecoverCover.of_empty fun _ => Or.inl h

/-- **The frame.** The log grows, a new timeout has nothing outstanding, and every position of
the new range was in the old one. -/
theorem RecoverCover.of_step {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RecoverCover row inc)
    (range : HasFourTuple row'.state → ∀ z, row'.congestion.recover.val < z →
      row'.send.una.val ≤ z → z < row'.send.max.val →
      HasFourTuple row.state ∧ row.congestion.recover.val < z ∧ row.send.una.val ≤ z ∧
        z < row.send.max.val)
    (agreed : inc'.agreed = inc.agreed)
    (log : ∃ es, entries inc'.log = entries inc.log ++ es)
    (fresh : ∀ j t, (entries inc.log).length ≤ j → (entries inc'.log)[j]? = some (.timerExpired t) →
      earliestOutstanding inc'.agreed (proj ((entries inc'.log).take j)) = none) :
    RecoverCover row' inc' := by
  intro hf i t hi hout z hz1 hz2 hz3
  obtain ⟨es, hlog⟩ := log
  obtain ⟨hf0, h1, h2, h3⟩ := range hf z hz1 hz2 hz3
  have hilt : i < (entries inc.log).length := by
    by_contra hge
    exact hout (fresh i t (Nat.le_of_not_lt hge) hi)
  have htake : ∀ j, j ≤ (entries inc.log).length →
      (entries inc'.log).take j = (entries inc.log).take j := by
    intro j hj; rw [hlog, List.take_append_of_le_length hj]
  have hget : ∀ j, j < (entries inc.log).length →
      (entries inc'.log)[j]? = (entries inc.log)[j]? := by
    intro j hj; rw [hlog, List.getElem?_append_left hj]
  rw [hget i hilt] at hi
  rw [htake i (Nat.le_of_lt hilt), agreed] at hout
  obtain ⟨k, s, n, hik, hk, hstream, hocc⟩ := h hf0 i t hi hout z h1 h2 h3
  have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hk).1
  exact ⟨k, s, n, hik, by rw [hget k hklt]; exact hk,
    by rw [agreed, htake k (Nat.le_of_lt hklt)]; exact hstream, hocc⟩

/-- The frame with no timeout among the new entries. -/
theorem RecoverCover.of_step_quiet {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RecoverCover row inc)
    (range : HasFourTuple row'.state → ∀ z, row'.congestion.recover.val < z →
      row'.send.una.val ≤ z → z < row'.send.max.val →
      HasFourTuple row.state ∧ row.congestion.recover.val < z ∧ row.send.una.val ≤ z ∧
        z < row.send.max.val)
    (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t) :
    RecoverCover row' inc' :=
  h.of_step range agreed ⟨es, log⟩ (fun j t hj hjt => by
    exfalso
    rw [log, List.getElem?_append_right hj] at hjt
    exact quiet _ (List.mem_of_getElem? hjt) t rfl)

/-- The log reading across entries with no timeout, for any row. -/
theorem RecoverCover.append {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RecoverCover row inc)
    (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t) :
    RecoverCover row inc' :=
  h.of_step_quiet (fun hf _ h1 h2 h3 => ⟨hf, h1, h2, h3⟩) agreed es log quiet

/-- The frame with SND.UNA, SND.MAX, `recover` and the four-tuple kept, and no timeout among the
new entries. -/
theorem RecoverCover.of_same {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RecoverCover row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (recover : row'.congestion.recover = row.congestion.recover)
    (agreed : inc'.agreed = inc.agreed) (es : List (Entry Msg))
    (log : entries inc'.log = entries inc.log ++ es)
    (quiet : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t) :
    RecoverCover row' inc' :=
  h.of_step_quiet (fun hf z h1 h2 h3 => ⟨four hf, by rw [← recover]; exact h1,
    by rw [← una]; exact h2, by rw [← smax]; exact h3⟩) agreed es log quiet

/-- **A send.** Every position of the new range was in the old range, or the send takes it as a
stream send. -/
theorem RecoverCover.of_sent {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {tx : Tx} {more : SendMore}
    (h : RecoverCover row inc)
    (range : HasFourTuple row'.state → ∀ z, row'.congestion.recover.val < z →
      row'.send.una.val ≤ z → z < row'.send.max.val →
      (HasFourTuple row.state ∧ row.congestion.recover.val < z ∧ row.send.una.val ≤ z ∧
        z < row.send.max.val) ∨
      (streamSend inc.agreed (proj (entries inc.log)) tx.seg = true ∧
        occupies tx.seg (UInt32.ofNat z) = true))
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.sent tx more]) :
    RecoverCover row' inc' := by
  intro hf i t hi hout z hz1 hz2 hz3
  have hget : ∀ j, j < (entries inc.log).length →
      (entries inc'.log)[j]? = (entries inc.log)[j]? := by
    intro j hj; rw [log, List.getElem?_append_left hj]
  have htake : ∀ j, j ≤ (entries inc.log).length →
      (entries inc'.log).take j = (entries inc.log).take j := by
    intro j hj; rw [log, List.take_append_of_le_length hj]
  have hilt : i < (entries inc.log).length := by
    have hlen : i < (entries inc'.log).length := (List.getElem?_eq_some_iff.mp hi).1
    rw [log, List.length_append, List.length_singleton] at hlen
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlen with h' | h'
    · exact h'
    · subst h'
      rw [log, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
      cases hi
  rw [hget i hilt] at hi
  rw [htake i (Nat.le_of_lt hilt), agreed] at hout
  rcases range hf z hz1 hz2 hz3 with ⟨hf0, h1, h2, h3⟩ | ⟨hstream, hocc⟩
  · obtain ⟨k, s, n, hik, hk, hstream, hocc⟩ := h hf0 i t hi hout z h1 h2 h3
    have hklt : k < (entries inc.log).length := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨k, s, n, hik, by rw [hget k hklt]; exact hk,
      by rw [agreed, htake k (Nat.le_of_lt hklt)]; exact hstream, hocc⟩
  · refine ⟨(entries inc.log).length, tx, more, hilt, ?_, ?_, hocc⟩
    · rw [log]; simp
    · rw [agreed, htake _ (Nat.le_refl _), List.take_length]; exact hstream

end

end TcpLayerTopRowRecovery
