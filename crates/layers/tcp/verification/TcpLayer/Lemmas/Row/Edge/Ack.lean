import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Row.Edge.Offer
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq

/-! # A processed ACK on the log's window and highest edge

`EdgeSync.ack`: the ACK check moves SND.UNA to SEG.ACK when that is higher, takes the window when
the segment acknowledges our SYN or is newer than the last update (RFC 9293 section 3.10.7.4), and
raises the highest edge also when it is older. The log does the same. An ACK below SND.UNA offers
nothing. -/

open Aeneas Aeneas.Std
open TcpProtoSpec
open TcpLayerAcceptable (lifted)
open TcpLayerTopDataGeneralGoAckSeq (lifted_ack_cmp)

set_option autoImplicit false

namespace TcpLayerTopInv

/-- The log and the row agree on whether a segment is newer than the last window update, also
before the first one. -/
theorem newer_log {st : SndState} {ps : Option Rx} {iss wl1 wl2 irs : U64} {seq ack : UInt32}
    (issLog : st.iss = some (UInt32.ofNat iss.val)) (peer : ps.isSome = true)
    (last : ∀ s k w, st.wnd = some (s, k, w) →
      s = UInt32.ofNat wl1.val ∧ k = UInt32.ofNat wl2.val)
    (unset : WndUnsetSync wl1 irs wl2 iss ps st.wnd) :
    (match st.wnd with
      | none => initialNewer ps st.iss seq ack
      | some (s, k, _) => lt32 s seq || (s == seq && le32 k ack)) =
      (lt32 (UInt32.ofNat wl1.val) seq ||
        (UInt32.ofNat wl1.val == seq && le32 (UInt32.ofNat wl2.val) ack)) := by
  cases h : st.wnd with
  | none =>
    obtain ⟨p, same⟩ := Option.isSome_iff_exists.mp peer
    obtain ⟨first, second, third⟩ := unset p same h
    simp only [same, issLog, initialNewer]
    rw [third, ← second, first]
  | some w =>
    obtain ⟨s, k, width⟩ := w
    obtain ⟨rfl, rfl⟩ := last s k width h
    rfl

theorem EdgeSync.ack {a : Agreed} {p : List Event} {x : Rx} {aw offered : Nat}
    {iss una nxt wl1 wl2 irs window taken edge ack una' wl2' window' taken' edge' : U64}
    (old : EdgeSync iss una wl2 window taken edge (sndState a p).wnd (maxOfferedEdge a p))
    (issLog : (sndState a p).iss = some (UInt32.ofNat iss.val))
    (unaLog : (sndState a p).una = UInt32.ofNat una.val)
    (nxtLog : (sndState a p).nxt = UInt32.ofNat nxt.val)
    (synLog : (sndState a p).synAcked = decide (iss.val < una.val))
    (last : ∀ s k w, (sndState a p).wnd = some (s, k, w) →
      s = UInt32.ofNat wl1.val ∧ k = UInt32.ofNat wl2.val)
    (unset : WndUnsetSync wl1 irs wl2 iss (peerSyn p) (sndState a p).wnd)
    (peer : (peerSyn p).isSome = true)
    (order : iss.val ≤ una.val) (cycle : 4294967296 ≤ una.val) (ahead : una.val ≤ nxt.val)
    (flight : nxt.val - una.val ≤ 1073741826) {mostWindow : Nat} (most : mostWindow ≤ 1073725440)
    (processed : x.d.action = .process) (ackFlag : x.seg.header.flags.ack = true)
    (wire : x.seg.header.ack = UInt32.ofNat aw) (wireBound : aw < 4294967296)
    (value : ack.val = lifted una.val aw)
    (low : una.val - mostWindow ≤ ack.val) (high : ack.val ≤ nxt.val)
    (width : peerWindow x.seg (sndShiftNow a p) = offered) (small : offered ≤ 1073725440)
    (una_ : una'.val = if una.val < ack.val then ack.val else una.val)
    (above : una.val ≤ ack.val →
      edge'.val = max edge.val (ack.val + offered) ∧
      ((una = iss ∧ una.val < ack.val) ∨
          (lt32 (UInt32.ofNat wl1.val) x.seg.header.seq ||
            (UInt32.ofNat wl1.val == x.seg.header.seq &&
              le32 (UInt32.ofNat wl2.val) x.seg.header.ack)) = true →
        (wl2' = ack ∧ window'.val = offered) ∧ taken'.val = offered) ∧
      (¬ (una = iss ∧ una.val < ack.val) →
          (lt32 (UInt32.ofNat wl1.val) x.seg.header.seq ||
            (UInt32.ofNat wl1.val == x.seg.header.seq &&
              le32 (UInt32.ofNat wl2.val) x.seg.header.ack)) = false →
        (wl2' = wl2 ∧ window'.val = window.val - (ack.val - una.val)) ∧ taken' = taken))
    (below : ack.val < una.val →
      (wl2' = wl2 ∧ window' = window) ∧ taken' = taken ∧ edge' = edge) :
    EdgeSync iss una' wl2' window' taken' edge' (sndState a (p ++ [.received x])).wnd
      (maxOfferedEdge a (p ++ [.received x])) := by
  obtain ⟨wireLift, ltLog, leLog, nxtLe, -⟩ := lifted_ack_cmp una.val nxt.val mostWindow aw cycle ahead
    (by omega) most wireBound (value ▸ low) (value ▸ high)
  rw [← value] at wireLift ltLog leLog
  have some_ : (sndState a p).iss.isSome = true := by rw [issLog]; rfl
  have go : (x.d.action == .process && x.seg.header.flags.ack && (sndState a p).iss.isSome) = true := by
    rw [processed, ackFlag, some_]; rfl
  rw [ZeroWindow.sndState_append, TcpLayerTopEmitOfferedEdgeInv.maxOfferedEdge_append,
    TcpLayerTopEmitOfferedEdgeInv.offeredEdge_received, ite_eq_left go]
  have test := newer_log (seq := x.seg.header.seq) (ack := x.seg.header.ack) issLog peer last unset
  have adopt : (sndStep a (sndState a p) (p, .received x)).wnd =
      if (decide (una.val ≤ ack.val) && ((!decide (iss.val < una.val) && decide (una.val < ack.val)) ||
          (lt32 (UInt32.ofNat wl1.val) x.seg.header.seq ||
            (UInt32.ofNat wl1.val == x.seg.header.seq &&
              le32 (UInt32.ofNat wl2.val) x.seg.header.ack)))) = true then
        some (x.seg.header.seq, x.seg.header.ack, offered) else (sndState a p).wnd := by
    rw [← test]
    unfold sndStep
    dsimp only
    rw [ite_eq_left go]
    dsimp only
    rw [width, unaLog, nxtLog, synLog, wire, ltLog, leLog, nxtLe]
    simp only [Bool.and_true]
    rfl
  rw [adopt, unaLog, nxtLog, width, wire, leLog, nxtLe, Bool.and_true]
  by_cases up : una.val ≤ ack.val
  · have unaIs : una' = ack := UScalar.eq_of_val_eq (by rw [una_]; split <;> omega)
    subst unaIs
    obtain ⟨raised, took, left⟩ := above up
    rw [decide_eq_true up, ite_eq_left rfl, ← wireLift, Bool.true_and]
    refine old.offer order cycle up (by omega) small raised ?_
    by_cases syn : una = iss ∧ una.val < una'.val
    · obtain ⟨f, t⟩ := took (.inl syn)
      refine .inl ⟨fun _ => f, t, _, _, ite_eq_left ?_⟩
      rw [syn.1, decide_eq_false (Nat.lt_irrefl _), decide_eq_true (syn.1 ▸ syn.2)]
      rfl
    · have quiet : (!decide (iss.val < una.val) && decide (una.val < una'.val)) = false := by
        by_cases h : iss.val < una.val
        · rw [decide_eq_true h]; rfl
        · have same : una = iss := UScalar.eq_of_val_eq (by omega)
          rw [decide_eq_false (fun more => syn ⟨same, more⟩), Bool.and_false]
      rw [quiet, Bool.false_or]
      rw [wire, ← wireLift] at took left
      cases newer : (lt32 (UInt32.ofNat wl1.val) x.seg.header.seq ||
            (UInt32.ofNat wl1.val == x.seg.header.seq &&
              le32 (UInt32.ofNat wl2.val) (UInt32.ofNat una'.val))) with
      | true =>
        obtain ⟨f, t⟩ := took (.inr newer)
        exact .inl ⟨fun _ => f, t, _, _, ite_eq_left rfl⟩
      | false =>
        obtain ⟨⟨w, v⟩, t⟩ := left syn newer
        refine .inr ⟨?_, ite_eq_right Bool.false_ne_true, w, t, v⟩
        by_cases h : iss.val < una.val
        · exact .inl h
        · have same : una = iss := UScalar.eq_of_val_eq (by omega)
          exact .inr (UScalar.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_not_lt fun more => syn ⟨same, more⟩) up))
  · obtain ⟨⟨w, v⟩, t, e⟩ := below (by omega)
    have unaIs : una' = una := UScalar.eq_of_val_eq (by rw [una_, ite_eq_right (by omega)])
    rw [decide_eq_false up, Bool.false_and, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      TcpLayerTopEmitOfferedEdgeInv.laterEdge_none, unaIs, w, v, t, e]
    exact old

end TcpLayerTopInv
