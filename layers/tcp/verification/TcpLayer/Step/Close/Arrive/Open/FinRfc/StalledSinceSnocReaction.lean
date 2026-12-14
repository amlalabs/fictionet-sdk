import TcpSerialEquivalence
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveOpenFinRfc

theorem proj_snoc_rtt {M : Type} (tr : List (Entry M)) (t r : Nat) :
    proj (tr ++ [.rtt t r]) = proj tr :=
  proj_snoc_none tr (.rtt t r) rfl

theorem proj_snoc_congestion {M : Type} (tr : List (Entry M)) (t : Nat) (c : CongestionVars) :
    proj (tr ++ [.congestion t c]) = proj tr :=
  proj_snoc_none tr (.congestion t c) rfl

theorem proj_snoc_report {M : Type} (tr : List (Entry M)) (t : Nat) (rep : Report) :
    proj (tr ++ [.report t rep]) = proj tr :=
  proj_snoc_none tr (.report t rep) rfl

theorem inRecovery_snoc_received {M : Type} (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) :
    inRecovery a (tr ++ [.received x m]) =
      if acksNew a (proj tr) x then false else inRecovery a tr := by
  unfold inRecovery
  rw [prefixes_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem sndState_snoc_received_no_ack (a : Agreed) (p : List Event) (x : Rx)
    (hno : x.d.action ≠ .process ∨ x.seg.header.flags.ack = false)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    sndState a (p ++ [.received x]) = sndState a p := by
  conv_lhs => unfold sndState
  rw [withPrefix_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change sndStep a (sndState a p) (p, .received x) = _
  unfold sndStep
  have h1 : (x.d.action == .process && x.seg.header.flags.ack && (sndState a p).iss.isSome) = false := by
    rcases hno with hne | hf
    · have : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr hne
      simp [this]
    · simp [hf]
  have h2 : (x.d.action == .process && x.seg.isInitialSyn && (sndState a p).iss.isSome &&
      (sndState a p).wnd.isNone) = false := by
    rcases hnsyn with hf | hne
    · simp [hf]
    · have : (x.d.action == .process) = false := beq_eq_false_iff_ne.mpr hne
      simp [this]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

theorem sndState_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    sndState a (p ++ [.cwndReduced t]) = sndState a p := by
  unfold sndState
  rw [withPrefix_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem acksNew_false_of_no_ack (a : Agreed) (p : List Event) (x : Rx)
    (hno : x.d.action ≠ .process ∨ x.seg.header.flags.ack = false)
    (hnsyn : x.seg.isInitialSyn = false ∨ x.d.action ≠ .process) :
    acksNew a p x = false := by
  unfold acksNew
  rw [sndState_snoc_received_no_ack a p x hno hnsyn]
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  simp [UInt32.sub_self]

theorem ectEver_snoc_cwndReduced (p : List Event) (t : Nat) :
    ectEver (p ++ [.cwndReduced t]) = ectEver p := by
  unfold ectEver txs
  rw [List.filterMap_append]; simp [Event.tx?]

theorem eceOn_snoc_cwndReduced (p : List Event) (t : Nat) :
    eceOn (p ++ [.cwndReduced t]) = eceOn p := by
  unfold eceOn
  have hrxs : rxs (p ++ [.cwndReduced t]) = rxs p := by
    simp [rxs, List.filterMap_append, Event.rx?]
  rw [hrxs]

theorem ourSyns_snoc_cwndReduced (p : List Event) (t : Nat) :
    ourSyns (p ++ [.cwndReduced t]) = ourSyns p := by
  unfold ourSyns txs
  rw [List.filterMap_append]; simp [Event.tx?]

theorem ourFinSeq_snoc_cwndReduced (p : List Event) (t : Nat) :
    ourFinSeq (p ++ [.cwndReduced t]) = ourFinSeq p := by
  unfold ourFinSeq txs
  rw [List.filterMap_append]; simp [Event.tx?]

theorem activeClose_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    activeClose a (p ++ [.cwndReduced t]) = activeClose a p := by
  unfold activeClose
  rw [withPrefix_snoc_of, List.find?_append]
  cases List.find? (fun pe => match pe.2 with | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst | _ => false) (withPrefix p) <;>
    simp

theorem finWait2_snoc_reaction {M : Type} (a : Agreed) (tr : List (Entry M))
    {e : Entry M} (reaction : e.isReaction = true) :
    finWait2 a (proj (tr ++ [e])) = finWait2 a (proj tr) := by
  cases e with
  | wire ev =>
    cases ev <;> simp only [Entry.isReaction, Bool.false_eq_true] at reaction
    rename_i t
    rw [proj_snoc_cwndReduced]
    have recv : receiveState a (proj tr ++ [.cwndReduced t]) = receiveState a (proj tr) := by
      unfold receiveState
      rw [withPrefix_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    simp only [finWait2, activeClose_snoc_cwndReduced, ourFinAcked,
      ourFinSeq_snoc_cwndReduced, sndState_snoc_cwndReduced, peerFinSeq, recv]
  | rtt t r => rw [proj_snoc_rtt]
  | congestion t c => rw [proj_snoc_congestion]
  | idleRestart t cw => rw [proj_snoc_none tr (.idleRestart t cw) rfl]
  | report t r => rw [proj_snoc_report]
  | _ => simp [Entry.isReaction] at reaction

theorem finWait2_append_reactions {M : Type} (a : Agreed) (tr rs : List (Entry M))
    (reactions : ∀ e ∈ rs, e.isReaction = true) :
    finWait2 a (proj (tr ++ rs)) = finWait2 a (proj tr) := by
  induction rs using List.reverseRecOn with
  | nil => simp
  | append_singleton rs e ih =>
    rw [← List.append_assoc, finWait2_snoc_reaction a (tr ++ rs)
      (reactions e (by simp))]
    exact ih (fun x hx => reactions x (List.mem_append_left _ hx))

theorem finWait2_take_reactions {M : Type} (a : Agreed) (tr : List (Entry M))
    (e : Entry M) (rs : List (Entry M)) (reactions : ∀ r ∈ rs, r.isReaction = true)
    {m : Nat} (entered : tr.length < m) :
    finWait2 a (proj ((tr ++ e :: rs).take m)) = finWait2 a (proj (tr ++ e :: rs)) := by
  have pos : m - tr.length ≠ 0 := by omega
  have cut : (tr ++ e :: rs).take m = (tr ++ [e]) ++ rs.take (m - tr.length - 1) := by
    rw [List.take_append, List.take_of_length_le (Nat.le_of_lt entered)]
    cases eq : m - tr.length with
    | zero => exact (pos eq).elim
    | succ k => simp [List.append_assoc]
  rw [cut, finWait2_append_reactions a _ _ (fun r hr => reactions r (List.mem_of_mem_take hr))]
  rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp [List.append_assoc]]
  exact (finWait2_append_reactions a _ _ reactions).symm

theorem stalledSince_snoc_reaction {M : Type} (a : Agreed) (tr : List (Entry M))
    (e : Entry M) (y : UInt32)
    (he : (∃ t r, e = .rtt t r) ∨ (∃ t c, e = .congestion t c) ∨
          (∃ t rep, e = .report t rep) ∨ (∃ t, e = .wire (.cwndReduced t)))
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [e]) y = stalledSince a tr y := by
  unfold stalledSince
  rw [prefixes_snoc_of, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases he with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, rfl⟩
  · simp [proj_snoc_rtt, hout]
  · simp [proj_snoc_congestion, hout]
  · simp [proj_snoc_report, hout]
  · simp [proj_snoc_cwndReduced, sndState_snoc_cwndReduced, hout]

#print axioms TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_received
end TcpLayerTopCloseArriveOpenFinRfc
